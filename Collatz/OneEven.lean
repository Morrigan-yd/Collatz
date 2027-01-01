/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.AllOdd
public import Collatz.Circuit

/-!
# Parity patterns with exactly one even term

The family of parity patterns in which exactly one of the first `j` shortcut terms is even
(`q = j - 1`), studied by Rozier (2017, Section 6; 2023, Sections 2 and 4).

* `shortOdd_add_one_eq_iff`: exactly one of the first `j` terms of `n` is even exactly when
  `2 ^ j` divides `3 ^ k * (n + 1) + 2 ^ k` for some `k < j` (Rozier's congruence: 2019,
  Example 2, quoted as congruence (7) of his 2023 paper).
* `two_pow_mul_le_of_shortOdd_add_one_eq`: Rozier's Lemma 6.1 (2017),
  `n ≥ 2 ^ (j / (1 + log₂ 3)) - 2`, as `2 ^ (a * j) ≤ (n + 2) ^ (a + c)` whenever `3 ^ a ≤ 2 ^ c`.
* `two_pow_succ_lt_or_isMuHit`: Rozier's Theorem 4.1 (2023), `n > 2 ^ (j + 1) / (3 * j ^ 2) - 1`
  unless `(1, b, b + 1)` is a `μ`-hit, `b` the even term plus 1.
* `entropyBound_one_or_isMuHit`: hence `EntropyBound 1 n j` on this family, unless there is such
  a `μ`-hit.

The first two are statements of `Challenge.lean`, with `^` written out with its instance; the
last two, and the definitions `rozierMu` and `IsMuHit`, are in `Challenge/Analytic.lean`. The
characterization is formalized in O. J. Said Duran's public repository (2026, no license;
`CasoRozier.patron` and `UnParRozier.terna`, in the form `n + 1 = 2 ^ k * a`,
`3 ^ k * a + 1 = 2 ^ l * b`); read in source, not built or checked here. We found no earlier
formal statement of the other three results in the sources we searched. His repository also
derives Rozier's Theorem 2.1, a far stronger bound on this family with no explicit constant, for
`j ≥ 2` and `0 < n < 2 ^ j` (`UnParRozier.un_par`), in Lean from openai/math's Lean proof of
`abc` in the form "for every `ε > 0` some `K > 0`", which names no value of `K` (that
repository says that its "manuscripts and supporting proof artifacts" were produced by an
unnamed internal OpenAI model; we know of no refereed version), and has a number of the family
at which `EntropyBound 1` fails (`ContraejemploRozier.falso`); none of this was built or checked
here. The step "along a run of `a` odd terms, `2 ^ a` divides `n + 1`" is also in
rwst/lean-code (`Paradoxical.two_pow_dvd_succ_of_odd_run`) and in `Collatz/Bursts.lean`.

This family is far from the patterns that matter for the conjecture: its members grow, since for
`j ≥ 3`, `3 ^ (j - 1)` is above `2 ^ j`, and far above as `j` grows.
-/

@[expose] public section

namespace Collatz

namespace OneEven

theorem shortOdd_succ' (j n : ℕ) :
    shortOdd (j + 1) n = (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n) := rfl

theorem shortStep_of_even {n : ℕ} (h : n % 2 = 0) : shortStep n = n / 2 := by
  simp [shortStep, h]

/-- An odd step sends `n + 1` to `3 * (n + 1) / 2`. -/
theorem two_mul_shortStep_add_one {n : ℕ} (h : n % 2 = 1) :
    2 * (shortStep n + 1) = 3 * (n + 1) := by
  have : ¬ n % 2 = 0 := by omega
  simp only [shortStep, ite_eq_right this]
  omega

/-- The converse of `two_pow_dvd_of_shortOdd_eq`: if `2 ^ j` divides `n + 1`, the first `j`
shortcut terms of `n` are odd. -/
theorem shortOdd_eq_of_two_pow_dvd : ∀ j n, 2 ^ j ∣ n + 1 → shortOdd j n = j
  | 0, _, _ => rfl
  | j + 1, n, h => by
    obtain ⟨c, hc⟩ := h
    have hc' : n + 1 = 2 * (2 ^ j * c) := by rw [hc, pow_succ]; ring
    have hodd : n % 2 = 1 := by omega
    have hs := two_mul_shortStep_add_one hodd
    have ih : shortOdd j (shortStep n) = j := by
      apply shortOdd_eq_of_two_pow_dvd j (shortStep n)
      refine ⟨3 * c, ?_⟩
      have : 2 * (shortStep n + 1) = 2 * (2 ^ j * (3 * c)) := by rw [hs, hc']; ring
      omega
    rw [shortOdd_succ', ite_eq_right (by omega), ih]
    omega

/-- The identity behind one odd step: `3 ^ (k + 1) * (n + 1) + 2 ^ (k + 1)` is twice
`3 ^ k * (T n + 1) + 2 ^ k`. -/
theorem key_identity {n : ℕ} (h : n % 2 = 1) (k : ℕ) :
    3 ^ (k + 1) * (n + 1) + 2 ^ (k + 1) = 2 * (3 ^ k * (shortStep n + 1) + 2 ^ k) := by
  have hs := two_mul_shortStep_add_one h
  calc 3 ^ (k + 1) * (n + 1) + 2 ^ (k + 1) = 3 ^ k * (3 * (n + 1)) + 2 * 2 ^ k := by ring
    _ = 3 ^ k * (2 * (shortStep n + 1)) + 2 * 2 ^ k := by rw [hs]
    _ = 2 * (3 ^ k * (shortStep n + 1) + 2 ^ k) := by ring

/-- One direction of the characterization: a pattern with exactly one even term among the first
`j` has the congruence, with `k` the position of the even term. -/
theorem exists_dvd_of_shortOdd_add_one_eq : ∀ j n, shortOdd j n + 1 = j →
    ∃ k, k < j ∧ 2 ^ j ∣ 3 ^ k * (n + 1) + 2 ^ k
  | 0, n, h => by simp [shortOdd] at h
  | j + 1, n, h => by
    rw [shortOdd_succ'] at h
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he] at h
      obtain ⟨c, hc⟩ := two_pow_dvd_of_shortOdd_eq j (shortStep n) (by omega)
      rw [shortStep_of_even he] at hc
      refine ⟨0, by omega, c, ?_⟩
      rw [pow_succ, show 2 ^ j * 2 * c = 2 * (2 ^ j * c) by ring]
      simp only [pow_zero, one_mul]
      omega
    · have hodd : n % 2 = 1 := by omega
      rw [ite_eq_right he] at h
      obtain ⟨k, hk, c, hc⟩ := exists_dvd_of_shortOdd_add_one_eq j (shortStep n) (by omega)
      refine ⟨k + 1, by omega, c, ?_⟩
      rw [key_identity hodd, hc, pow_succ]
      ring

/-- The other direction of the characterization. -/
theorem shortOdd_add_one_eq_of_dvd : ∀ j n k, k < j → 2 ^ j ∣ 3 ^ k * (n + 1) + 2 ^ k →
    shortOdd j n + 1 = j
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | j + 1, n, 0, _, h => by
    obtain ⟨c, hc⟩ := h
    simp only [pow_zero, one_mul] at hc
    have hc' : n + 1 + 1 = 2 * (2 ^ j * c) := by rw [hc, pow_succ]; ring
    have he : n % 2 = 0 := by omega
    have ih : shortOdd j (shortStep n) = j := by
      apply shortOdd_eq_of_two_pow_dvd j (shortStep n)
      refine ⟨c, ?_⟩
      rw [shortStep_of_even he]
      omega
    rw [shortOdd_succ', ite_eq_left he, ih]
    omega
  | j + 1, n, k + 1, hk, h => by
    have h2 : 2 ∣ 3 ^ (k + 1) * (n + 1) + 2 ^ (k + 1) :=
      Nat.dvd_trans (Dvd.intro_left _ (pow_succ 2 j).symm) h
    have h2' : 2 ∣ 3 ^ (k + 1) * (n + 1) :=
      (Nat.dvd_add_left (Dvd.intro_left _ (pow_succ 2 k).symm)).mp h2
    have h3 : 2 ∣ n + 1 :=
      (Nat.Coprime.pow_right (k + 1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2'
    have hodd : n % 2 = 1 := by omega
    rw [key_identity hodd, pow_succ, mul_comm (2 ^ j) 2] at h
    have h4 : 2 ^ j ∣ 3 ^ k * (shortStep n + 1) + 2 ^ k :=
      Nat.dvd_of_mul_dvd_mul_left (by decide) h
    have ih := shortOdd_add_one_eq_of_dvd j (shortStep n) k (by omega) h4
    rw [shortOdd_succ', ite_eq_right (by omega)]
    omega

/-- The characterization, with divisibility. -/
theorem shortOdd_add_one_eq_iff_dvd (j n : ℕ) :
    shortOdd j n + 1 = j ↔ ∃ k, k < j ∧ 2 ^ j ∣ 3 ^ k * (n + 1) + 2 ^ k :=
  ⟨exists_dvd_of_shortOdd_add_one_eq j n,
    fun ⟨k, hk, h⟩ => shortOdd_add_one_eq_of_dvd j n k hk h⟩

/-- The two inequalities in Rozier's proof of his Lemma 6.1: with `k` the position of the even
term, `2 ^ k ≤ n + 1` and `2 ^ j ≤ 3 ^ k * (n + 1) + 2 ^ k`. -/
theorem exists_bounds_of_shortOdd_add_one_eq {j n : ℕ} (h : shortOdd j n + 1 = j) :
    ∃ k, k < j ∧ 2 ^ k ∣ n + 1 ∧ 2 ^ j ≤ 3 ^ k * (n + 1) + 2 ^ k := by
  obtain ⟨k, hk, hd⟩ := exists_dvd_of_shortOdd_add_one_eq j n h
  have h1 : 2 ^ k ∣ 3 ^ k * (n + 1) + 2 ^ k :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk.le) hd
  have h2 : 2 ^ k ∣ 3 ^ k * (n + 1) := (Nat.dvd_add_left (dvd_refl _)).mp h1
  have h3 : 2 ^ k ∣ n + 1 :=
    (Nat.Coprime.pow k k (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2
  exact ⟨k, hk, h3, Nat.le_of_dvd (by positivity) hd⟩

/-- Rozier's bound `n ≥ 2 ^ (j / (1 + log₂ 3)) - 2`, in whole numbers: for every `a` and `c`
with `3 ^ a ≤ 2 ^ c`, `2 ^ (a * j) ≤ (n + 2) ^ (a + c)`. -/
theorem two_pow_mul_le' {n j a c : ℕ} (h : shortOdd j n + 1 = j) (hac : 3 ^ a ≤ 2 ^ c) :
    2 ^ (a * j) ≤ (n + 2) ^ (a + c) := by
  obtain ⟨k, _, hd, h2⟩ := exists_bounds_of_shortOdd_add_one_eq h
  have h1 : 2 ^ k ≤ n + 1 := Nat.le_of_dvd (by omega) hd
  have h3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h4 : 2 ^ j ≤ 3 ^ k * (n + 2) := by
    calc 2 ^ j ≤ 3 ^ k * (n + 1) + 2 ^ k := h2
      _ ≤ 3 ^ k * (n + 1) + 3 ^ k := Nat.add_le_add_left h3 _
      _ = 3 ^ k * (n + 2) := by ring
  calc 2 ^ (a * j) = (2 ^ j) ^ a := by rw [mul_comm, pow_mul]
    _ ≤ (3 ^ k * (n + 2)) ^ a := Nat.pow_le_pow_left h4 a
    _ = (3 ^ a) ^ k * (n + 2) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a k]
    _ ≤ (2 ^ c) ^ k * (n + 2) ^ a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hac k)
    _ = (2 ^ k) ^ c * (n + 2) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm c k]
    _ ≤ (n + 2) ^ c * (n + 2) ^ a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) c)
    _ = (n + 2) ^ (a + c) := by rw [← pow_add, add_comm c a]

/-! ## The position of the even term -/

/-- If all of the first `m` shortcut terms of `x` are counted as odd, each of them is odd. -/
theorem odd_of_shortOdd_eq : ∀ m x, shortOdd m x = m → ∀ i, i < m → shortIter i x % 2 = 1
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, x, h, i, hi => by
    rw [shortOdd_succ'] at h
    have hle := shortOdd_le m (shortStep x)
    have hx : x % 2 = 1 := by
      by_contra hx'
      rw [ite_eq_left (by omega)] at h
      omega
    rw [ite_eq_right (by omega)] at h
    cases i with
    | zero => exact hx
    | succ i => exact odd_of_shortOdd_eq m (shortStep x) (by omega) i (by omega)

/-- In a pattern with exactly one even term among the first `j`, at position `k`, the terms
before position `k` are odd, and so are the `j - (k + 1)` terms after it. -/
theorem odd_around : ∀ k j n, shortOdd j n + 1 = j → k < j → shortIter k n % 2 = 0 →
    (∀ i, i < k → shortIter i n % 2 = 1) ∧
      shortOdd (j - (k + 1)) (shortIter (k + 1) n) = j - (k + 1)
  | _, 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | 0, j + 1, n, h, _, he => by
    have he0 : n % 2 = 0 := he
    rw [shortOdd_succ', ite_eq_left he0] at h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    show shortOdd j (shortStep n) = j
    omega
  | k + 1, j + 1, n, h, hk, he => by
    rw [shortOdd_succ'] at h
    have hle := shortOdd_le j (shortStep n)
    have hn : n % 2 = 1 := by
      by_contra hn'
      rw [ite_eq_left (by omega)] at h
      have := odd_of_shortOdd_eq j (shortStep n) (by omega) k (by omega)
      have he' : shortIter k (shortStep n) % 2 = 0 := he
      omega
    rw [ite_eq_right (by omega)] at h
    obtain ⟨h1, h2⟩ := odd_around k j (shortStep n) (by omega) (by omega) he
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact hn
      | succ i => exact h1 i (by omega)
    · have e : j + 1 - (k + 1 + 1) = j - (k + 1) := by omega
      rw [e]
      exact h2

/-- Along a run of `a` odd terms, `2 ^ a` divides `n + 1`. -/
theorem two_pow_dvd_of_odd {a n : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1) :
    2 ^ a ∣ n + 1 := by
  have h := odd_run hodd
  have h3 : 2 ^ a ∣ 3 ^ a * (n + 1) := ⟨shortIter a n + 1, h.symm⟩
  exact (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3

/-- Rozier's equation (2023, proof of Lemma 2.2 and of Theorem 4.1): with `k` the position of
the even term, `n + 1 = 2 ^ k * A`, `shortIter k n + 1 = 3 ^ k * A` and
`shortIter k n + 2 = 2 ^ (j - k) * B`, for positive `A` and `B`. -/
theorem exists_A_B {n j k : ℕ} (h : shortOdd j n + 1 = j) (hk : k < j)
    (he : shortIter k n % 2 = 0) :
    ∃ A B, 0 < A ∧ 0 < B ∧ n + 1 = 2 ^ k * A ∧ shortIter k n + 1 = 3 ^ k * A ∧
      shortIter k n + 2 = 2 ^ (j - k) * B := by
  obtain ⟨h1, h2⟩ := odd_around k j n h hk he
  obtain ⟨A, hA⟩ := two_pow_dvd_of_odd h1
  have hrun := odd_run h1
  have hApos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0] at hA; omega
    · exact h0
  have hb : shortIter k n + 1 = 3 ^ k * A := by
    have h2k : 0 < 2 ^ k := by positivity
    apply Nat.eq_of_mul_eq_mul_left h2k
    rw [hrun, hA]
    ring
  obtain ⟨B, hB⟩ := two_pow_dvd_of_shortOdd_eq _ _ h2
  have hs : shortIter (k + 1) n = shortStep (shortIter k n) := by
    rw [shortIter_add k 1 n]
    rfl
  have h2s := two_mul_shortStep_of_even he
  rw [← hs] at h2s
  have hBpos : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0] at hB; omega
    · exact h0
  refine ⟨A, B, hApos, hBpos, hA, hb, ?_⟩
  have e : j - k = (j - (k + 1)) + 1 := by omega
  rw [e, pow_succ]
  calc shortIter k n + 2 = 2 * (shortIter (k + 1) n + 1) := by omega
    _ = 2 ^ (j - (k + 1)) * 2 * B := by rw [hB]; ring

/-! ## Rozier's function `μ` -/

/-- The factor of `p ^ e` in `∏ p * e`, with `1` for `e = 0`. -/
def muFactor (p e : ℕ) : ℕ := if e = 0 then 1 else p * e

/-- `muProd m = ∏ p * e` over the prime powers `p ^ e` that exactly divide `m`; so
`rozierMu m = log (muProd m)`. -/
noncomputable def muProd (m : ℕ) : ℕ := m.factorization.prod muFactor

theorem muProd_eq (m : ℕ) : muProd m = ∏ p ∈ m.primeFactors, p * m.factorization p := by
  unfold muProd Finsupp.prod
  rw [Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have : m.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  simp [muFactor, this]

theorem muProd_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    muProd (x * y) ≤ muProd x * muProd y := by
  unfold muProd
  rw [Nat.factorization_mul hx hy]
  have h0 : ∀ p ∈ x.primeFactors ∪ y.primeFactors, muFactor p 0 = 1 := fun _ _ => rfl
  have sx : x.factorization.support ⊆ x.primeFactors ∪ y.primeFactors := by
    rw [Nat.support_factorization]; exact Finset.subset_union_left
  have sy : y.factorization.support ⊆ x.primeFactors ∪ y.primeFactors := by
    rw [Nat.support_factorization]; exact Finset.subset_union_right
  have sxy : (x.factorization + y.factorization).support ⊆ x.primeFactors ∪ y.primeFactors :=
    Finset.Subset.trans Finsupp.support_add (Finset.union_subset sx sy)
  rw [Finsupp.prod_of_support_subset _ sxy _ h0, Finsupp.prod_of_support_subset _ sx _ h0,
    Finsupp.prod_of_support_subset _ sy _ h0, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have hp2 : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.prime_of_mem_primeFactors h).two_le
    · exact (Nat.prime_of_mem_primeFactors h).two_le
  simp only [FunLike.coe_add, Pi.add_apply]
  generalize x.factorization p = e
  generalize y.factorization p = e'
  unfold muFactor
  by_cases he : e = 0
  · subst he; simp
  by_cases he' : e' = 0
  · subst he'; simp
  rw [ite_eq_right (by omega), ite_eq_right he, ite_eq_right he']
  have h1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
  have h2 : 1 ≤ e' := Nat.one_le_iff_ne_zero.mpr he'
  have h3 : e + e' ≤ 2 * (e * e') := by nlinarith
  calc p * (e + e') ≤ p * (2 * (e * e')) := Nat.mul_le_mul_left p h3
    _ ≤ p * (p * (e * e')) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hp2)
    _ = p * e * (p * e') := by ring

theorem muProd_le {x : ℕ} (hx : x ≠ 0) : muProd x ≤ x := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx]
  unfold muProd Finsupp.prod
  apply Finset.prod_le_prod
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors
    (by rw [Nat.support_factorization] at hp; exact hp)).two_le
  generalize x.factorization p = e
  unfold muFactor
  rcases e with _ | d
  · simp
  · show p * (d + 1) ≤ p ^ (d + 1)
    rw [pow_succ, mul_comm p]
    apply Nat.mul_le_mul_right
    calc d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      _ ≤ p ^ d := Nat.pow_le_pow_left hp2 d

theorem muProd_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : muProd (p ^ e) = p * e := by
  unfold muProd
  rw [hp.factorization_pow, Finsupp.prod_single_index rfl]
  simp [muFactor, he]

theorem muProd_pos (m : ℕ) : 0 < muProd m := by
  unfold muProd Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  unfold muFactor
  split
  · exact Nat.one_pos
  · have : 0 < p := (Nat.prime_of_mem_primeFactors
      (by rw [Nat.support_factorization] at hp; exact hp)).pos
    positivity

end OneEven

/-- Rozier's function `μ` (2023, Section 3): `μ (p₁ ^ n₁ * ⋯ * p_k ^ n_k)` is
`log (p₁ * ⋯ * p_k) + log (n₁ * ⋯ * n_k)` for distinct primes `p₁, …, p_k` and positive exponents,
a sum over the prime factors of `m`. So `μ 1 = 0`, and `log (rad m) ≤ μ m ≤ log m` for `m ≥ 1`
(Rozier's (10)). Rozier defines it on positive numbers; here `rozierMu 0 = 0`, a value that no
statement uses. -/
noncomputable def rozierMu (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, (Real.log p + Real.log (m.factorization p))

/-- `(a, b, c)` is a `μ`-hit in the sense of Rozier (2023, Section 3): `a` and `b` are positive
and coprime, `a + b = c`, and `log c > μ (a * b * c)`. As `μ` is at least the logarithm of the
radical, every `μ`-hit is an `abc`-hit (`c > rad (a * b * c)`); Rozier reports 464 `μ`-hits among
the 14,482,065 `abc`-hits below `10 ^ 18`, and the smallest is `(1, 239 ^ 2, 2 * 13 ^ 4)`
(`isMuHit_one_57121`). -/
def IsMuHit (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧ rozierMu (a * b * c) < Real.log c

namespace OneEven

theorem rozierMu_eq_log (m : ℕ) : rozierMu m = Real.log (muProd m) := by
  rw [muProd_eq, Nat.cast_prod, Real.log_prod]
  · unfold rozierMu
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    have he : (m.factorization p : ℝ) ≠ 0 := by
      have : m.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      exact_mod_cast this
    rw [Nat.cast_mul, Real.log_mul hp0 he]
  · intro p hp
    have h1 := (Nat.prime_of_mem_primeFactors hp).pos
    have : m.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    have h2 : 0 < m.factorization p := Nat.pos_of_ne_zero this
    positivity

/-- If `(1, b, b + 1)` is not a `μ`-hit and `b > 0`, then `b + 1 ≤ muProd (b * (b + 1))`. -/
theorem le_muProd_of_not_isMuHit {b : ℕ} (hb : 0 < b) (h : ¬ IsMuHit 1 b (b + 1)) :
    b + 1 ≤ muProd (b * (b + 1)) := by
  unfold IsMuHit at h
  have h' : ¬ rozierMu (1 * b * (b + 1)) < Real.log ((b + 1 : ℕ) : ℝ) := fun hlt =>
    h ⟨Nat.one_pos, hb, by omega, Nat.coprime_one_left b, hlt⟩
  rw [not_lt, one_mul, rozierMu_eq_log] at h'
  have hpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hpos' : (0 : ℝ) < (muProd (b * (b + 1)) : ℝ) := by exact_mod_cast muProd_pos _
  exact_mod_cast (Real.log_le_log_iff hpos hpos').mp h'

theorem not_three_dvd_two_pow (m : ℕ) : ¬ 3 ∣ 2 ^ m := by
  intro h
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

/-- `4 * k * (j - k) ≤ j ^ 2`. -/
theorem four_mul_le_sq {k j : ℕ} (hk : k ≤ j) : 4 * (k * (j - k)) ≤ j ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
  rw [show k + m - k = m by omega]
  have : ((4 * (k * m) : ℕ) : ℤ) ≤ ((k + m) ^ 2 : ℕ) := by
    push_cast
    nlinarith [sq_nonneg ((k : ℤ) - m)]
  exact_mod_cast this

/-- Rozier (2023), Theorem 4.1, in whole numbers. -/
theorem dichotomy {n j k : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j) (hk : k < j)
    (he : shortIter k n % 2 = 0) :
    2 ^ (j + 1) < 3 * j ^ 2 * (n + 1) ∨ IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2) := by
  obtain ⟨A, B, hA, hB, hnA, hbA, hbB⟩ := exists_A_B h hk he
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- The even term is the first one: `n + 2` is a multiple of `2 ^ j`.
    subst hk0
    left
    have hbB' : n + 2 = 2 ^ j * B := hbB
    have h2j : 2 ^ j ≤ n + 2 := hbB' ▸ Nat.le_mul_of_pos_right _ hB
    rcases Nat.lt_or_ge j 2 with hj | hj
    · have : j = 1 := by omega
      subst this
      norm_num
      omega
    · have h4 : 4 ≤ 2 ^ j :=
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have hj2 : 4 ≤ j ^ 2 := by nlinarith
      rw [pow_succ]
      nlinarith
  · by_cases hmu : IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2)
    · exact Or.inr hmu
    left
    have hle := le_muProd_of_not_isMuHit (b := shortIter k n + 1) (by omega) hmu
    rw [show shortIter k n + 1 + 1 = shortIter k n + 2 by ring, hbA, hbB] at hle
    have hjk : 0 < j - k := by omega
    have hM : muProd (3 ^ k * A * (2 ^ (j - k) * B)) ≤ 3 * k * A * (2 * (j - k) * B) := by
      calc muProd (3 ^ k * A * (2 ^ (j - k) * B))
          ≤ muProd (3 ^ k * A) * muProd (2 ^ (j - k) * B) :=
            muProd_mul_le (by positivity) (by positivity)
        _ ≤ (muProd (3 ^ k) * muProd A) * (muProd (2 ^ (j - k)) * muProd B) :=
            Nat.mul_le_mul (muProd_mul_le (by positivity) (by omega))
              (muProd_mul_le (by positivity) (by omega))
        _ ≤ (3 * k * A) * (2 * (j - k) * B) := by
            rw [muProd_prime_pow Nat.prime_three (by omega),
              muProd_prime_pow Nat.prime_two (by omega)]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (muProd_le (by omega)))
              (Nat.mul_le_mul_left _ (muProd_le (by omega)))
    have h1 : 2 ^ (j - k) * B ≤ (6 * k * (j - k) * A) * B := by
      calc 2 ^ (j - k) * B ≤ 3 * k * A * (2 * (j - k) * B) := le_trans hle hM
        _ = (6 * k * (j - k) * A) * B := by ring
    have h2 : 2 ^ (j - k) ≤ 6 * k * (j - k) * A := Nat.le_of_mul_le_mul_right h1 hB
    have h3 : 2 ^ j ≤ 6 * (k * (j - k)) * (n + 1) := by
      have e : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
      rw [e, hnA]
      calc 2 ^ k * 2 ^ (j - k) ≤ 2 ^ k * (6 * k * (j - k) * A) := Nat.mul_le_mul_left _ h2
        _ = 6 * (k * (j - k)) * (2 ^ k * A) := by ring
    have h4 := four_mul_le_sq hk.le
    have h5 : 2 ^ (j + 1) ≤ 3 * j ^ 2 * (n + 1) := by
      calc 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        _ ≤ 2 * (6 * (k * (j - k)) * (n + 1)) := Nat.mul_le_mul_left _ h3
        _ = 3 * (4 * (k * (j - k))) * (n + 1) := by ring
        _ ≤ 3 * j ^ 2 * (n + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    rcases lt_or_eq_of_le h5 with h6 | h6
    · exact h6
    · exact absurd ⟨j ^ 2 * (n + 1), by rw [h6]; ring⟩ (not_three_dvd_two_pow (j + 1))

/-- Bernoulli's inequality in whole numbers: `(d + 1) * m ^ d + m ^ (d + 1) ≤ (m + 1) ^ (d + 1)`. -/
theorem bernoulli : ∀ d m : ℕ, (d + 1) * m ^ d + m ^ (d + 1) ≤ (m + 1) ^ (d + 1)
  | 0, m => by simp; omega
  | d + 1, m => by
    have ih := bernoulli d m
    have e : (m + 1) * ((d + 1) * m ^ d + m ^ (d + 1)) =
        ((d + 1 + 1) * m ^ (d + 1) + m ^ (d + 1 + 1)) + (d + 1) * m ^ d := by ring
    calc (d + 1 + 1) * m ^ (d + 1) + m ^ (d + 1 + 1)
        ≤ (m + 1) * ((d + 1) * m ^ d + m ^ (d + 1)) := e ▸ Nat.le_add_right _ _
      _ ≤ (m + 1) * (m + 1) ^ (d + 1) := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (d + 1 + 1) := by ring

/-- The pairs with `n < 3` and `j < 7`, checked one by one. -/
theorem entropy_small : ∀ n, n < 3 → ∀ j, j < 7 → shortOdd j n + 1 = j → 0 < n →
    2 ^ j * (j - 1) ^ (j - 1) ≤ n * j * j ^ j := by
  decide +kernel

/-- The bound `2 ^ (j + 1) < 3 * j ^ 2 * (n + 1)` gives `EntropyBound 1 n j` on this family. -/
theorem entropyBound_one_of_lt {n j : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j)
    (ha : 2 ^ (j + 1) < 3 * j ^ 2 * (n + 1)) : EntropyBound 1 n j := by
  unfold EntropyBound
  have hq : shortOdd j n = j - 1 := by omega
  rw [hq, show j - (j - 1) = 1 by omega, one_pow, mul_one, pow_one]
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · have hb := two_pow_mul_le' (a := 1) (c := 2) h (by norm_num)
    have hj6 : j < 7 := by
      by_contra hc
      have h7 : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : (n + 2) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      rw [one_mul, show 1 + 2 = 3 by rfl] at hb
      have : (2 : ℕ) ^ 7 = 128 := rfl
      have : (4 : ℕ) ^ 3 = 64 := rfl
      omega
    exact entropy_small n hn3 j hj6 h hn
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 1 := by omega
      subst this
      norm_num
      omega
    · obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
      have hB := bernoulli d (d + 1)
      have hB' : 2 * (d + 1) ^ (d + 1) ≤ (d + 2) ^ (d + 1) := by
        have e : (d + 1) * (d + 1) ^ d + (d + 1) ^ (d + 1) = 2 * (d + 1) ^ (d + 1) := by ring
        rw [e] at hB
        exact hB
      rw [show d + 2 - 1 = d + 1 by omega]
      have h1 : 2 ^ (d + 1) ≤ n * (d + 2) ^ 2 := by
        have e : 2 ^ (d + 2 + 1) = 4 * 2 ^ (d + 1) := by ring
        rw [e] at ha
        have h3 : 3 * (d + 2) ^ 2 ≤ n * (d + 2) ^ 2 := Nat.mul_le_mul_right _ hn3
        generalize 2 ^ (d + 1) = P at ha ⊢
        generalize (d + 2) ^ 2 = Q at ha h3 ⊢
        nlinarith
      calc 2 ^ (d + 2) * (d + 1) ^ (d + 1) = 2 ^ (d + 1) * (2 * (d + 1) ^ (d + 1)) := by ring
        _ ≤ 2 ^ (d + 1) * (d + 2) ^ (d + 1) := Nat.mul_le_mul_left _ hB'
        _ ≤ n * (d + 2) ^ 2 * (d + 2) ^ (d + 1) := Nat.mul_le_mul_right _ h1
        _ = n * (d + 2) * (d + 2) ^ (d + 2) := by ring

end OneEven


/-! ## The statements of the lists -/

/-- `OneEven.shortOdd_add_one_eq_iff_dvd`, with the divisibility written as a remainder and `^`
written out with its instance: this is what `^` means in `Challenge.lean`, which imports
nothing. -/
theorem shortOdd_add_one_eq_iff (j n : Nat) :
    shortOdd j n + 1 = j ↔ ∃ k, k < j ∧
      (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3 k * (n + 1) +
          @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 k) %
        @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 j = 0 := by
  rw [OneEven.shortOdd_add_one_eq_iff_dvd]
  exact exists_congr fun _ => and_congr_right fun _ => Nat.dvd_iff_mod_eq_zero

/-- `OneEven.two_pow_mul_le'`, with `^` written out with its instance. -/
theorem two_pow_mul_le_of_shortOdd_add_one_eq (n j a c : Nat) (h : shortOdd j n + 1 = j)
    (hac : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3 a ≤
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 c) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (a * j) ≤
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (n + 2)
        (a + c) :=
  OneEven.two_pow_mul_le' h hac

/-- Rozier (2023), Theorem 4.1: the statement of `Challenge/Analytic.lean`. -/
theorem two_pow_succ_lt_or_isMuHit {n j k : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j)
    (hk : k < j) (he : shortIter k n % 2 = 0) :
    2 ^ (j + 1) < 3 * j ^ 2 * (n + 1) ∨ IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2) :=
  OneEven.dichotomy hn h hk he

/-- `EntropyBound 1` on this family, unless there is a `μ`-hit: the statement of
`Challenge/Analytic.lean`. -/
theorem entropyBound_one_or_isMuHit {n j k : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j)
    (hk : k < j) (he : shortIter k n % 2 = 0) :
    EntropyBound 1 n j ∨ IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2) :=
  (OneEven.dichotomy hn h hk he).imp (OneEven.entropyBound_one_of_lt hn h) id

/-- The smallest `μ`-hit, `(1, 239 ^ 2, 2 * 13 ^ 4)` (Rozier 2023, Table 1): a witness that
`IsMuHit` is not empty. Here `μ (239 ^ 2 * 2 * 13 ^ 4) = log (239 * 2 * 2 * 1 * 13 * 4)`, and
`239 * 2 * 2 * 13 * 4 = 49712 < 57122`. -/
theorem isMuHit_one_57121 : IsMuHit 1 57121 57122 := by
  refine ⟨by norm_num, by norm_num, by norm_num, Nat.coprime_one_left _, ?_⟩
  rw [OneEven.rozierMu_eq_log]
  have h239 : Nat.Prime 239 := by decide +kernel
  have h13 : Nat.Prime 13 := by decide +kernel
  have e : 1 * 57121 * 57122 = 239 ^ 2 * (2 ^ 1 * 13 ^ 4) := by norm_num
  have hle : OneEven.muProd (1 * 57121 * 57122) ≤ 49712 := by
    rw [e]
    calc OneEven.muProd (239 ^ 2 * (2 ^ 1 * 13 ^ 4))
        ≤ OneEven.muProd (239 ^ 2) * OneEven.muProd (2 ^ 1 * 13 ^ 4) :=
          OneEven.muProd_mul_le (by norm_num) (by norm_num)
      _ ≤ OneEven.muProd (239 ^ 2) * (OneEven.muProd (2 ^ 1) * OneEven.muProd (13 ^ 4)) :=
          Nat.mul_le_mul_left _ (OneEven.muProd_mul_le (by norm_num) (by norm_num))
      _ = 49712 := by
          rw [OneEven.muProd_prime_pow h239 (by norm_num),
            OneEven.muProd_prime_pow Nat.prime_two (by norm_num),
            OneEven.muProd_prime_pow h13 (by norm_num)]
  have hpos : (0 : ℝ) < (OneEven.muProd (1 * 57121 * 57122) : ℝ) := by
    exact_mod_cast OneEven.muProd_pos _
  apply Real.log_lt_log hpos
  have : (OneEven.muProd (1 * 57121 * 57122) : ℝ) ≤ 49712 := by exact_mod_cast hle
  push_cast
  linarith

/-- `(1, 1, 2)` is not a `μ`-hit: `μ 2 = log 2`, which is not below `log 2`. -/
theorem not_isMuHit_one_one : ¬ IsMuHit 1 1 2 := by
  rintro ⟨-, -, -, -, h⟩
  rw [OneEven.rozierMu_eq_log, show 1 * 1 * 2 = 2 ^ 1 by norm_num,
    OneEven.muProd_prime_pow Nat.prime_two (by norm_num)] at h
  norm_num at h

end Collatz
