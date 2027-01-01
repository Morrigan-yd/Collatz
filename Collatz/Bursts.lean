/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Circuit
public import Collatz.StoppingTime
public import Collatz.HalfOdd

/-!
# Bursts: runs of odd terms, and how far a window with few of them can rise

A *burst* is a maximal run of consecutive odd terms of a shortcut trajectory; `shortBursts j n`
counts the bursts among the first `j` terms. Along a burst of `a` odd terms from `x`, `2 ^ a`
divides `x + 1` and the term after the burst is `3 ^ a * (x + 1) / 2 ^ a - 1`; with
`3 ^ 5 ≤ 2 ^ 8` this gives `(x' + 1) ^ 5 ≤ (x + 1) ^ 8` for every term `x'` of the burst and the
term after it (`run_growth`). Even terms only halve. So over a stretch that meets `b` bursts,
`y + 1` grows at most to the power `(8 / 5) ^ b` (`growth`).

This is the method of Simons and de Weger (2005) for cycles with a given number of local minima;
Rozier and Terracol (Remark 5.5) propose, following a suggestion of J. Simons, to approach the
coefficient stopping time conjecture through sequences with a fixed number of local maxima. The
inequality `(x' + 1) ^ 5 ≤ (x + 1) ^ 8` is a step of M. Musson's `runs_growth` (mmusson/collatz,
`papers-lean/simons-de-weger-2005/RunGrowth.lean`), which bounds the odd steps of any stretch that
starts at a run of odd terms and which he uses for cycles and attributes to Simons and de Weger
and to C. Hercher (2023, Lemma 14). It is also Lemma 3.1 of O. J. Said Duran's preprint (2026)
raised to the fifth power, as he does in his "binary sieve"; he states the lemma up to the
coefficient stopping time and notes that it holds along any orbit. For paradoxical sequences,
the public repository Polik9000/Collatz-conjecture (Phase 3, December 2026, Theorem 5.2; on
paper, not refereed, no license, not formalized; read in source) splits the sequence at a small
interior term in the same way, with the better exponent `(log₂ 3) ^ k` for `k` bursts. What is
done here is the application to a window that ends at or above its start, whose least term may
lie inside it:

* the least of the first `j` terms is never preceded by an odd term, so no burst is split at it
  (for the least term of a cycle this is Musson's `pred_even_of_min`);
* `growth_of_shortBursts_le`: if `n ≤ shortIter j n` and there are at most `R` bursts among the
  first `j` terms, then `(shortIter k n + 1) ^ 5 ^ R ≤ (shortIter i n + 1) ^ 8 ^ R` for all
  `i, k ≤ j`: every term is bounded by every other one;
* `two_pow_le_of_shortBursts_le'`: the `j` terms fall into at most `2 * R + 1` runs of odd and
  of even terms, a run of length `L` from `y` has `2 ^ L ≤ y + 1`, so
  `2 ^ (j * 5 ^ R) ≤ (shortIter i n + 1) ^ ((2 * R + 1) * 8 ^ R)`.

The two theorems of `Challenge.lean` are restated at the end with `^` written out with its
instance, as in `Collatz/Paradox.lean`.
-/

@[expose] public section

namespace Collatz

namespace Bursts

/-! ## The count -/

theorem shortBursts_succ (j n : ℕ) :
    shortBursts (j + 1) n =
      (if n % 2 = 1 ∧ (j = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
        shortBursts j (shortStep n) := rfl

theorem shortBursts_succ_of_even {j n : ℕ} (h : n % 2 = 0) :
    shortBursts (j + 1) n = shortBursts j (shortStep n) := by
  rw [shortBursts_succ, ite_eq_right (by omega), Nat.zero_add]

private theorem shortIter_succ_eq (j n : ℕ) : shortIter (j + 1) n = shortStep (shortIter j n) := by
  rw [shortIter_add]
  rfl

theorem lt_shortStep_of_odd {y : ℕ} (h : y % 2 = 1) : y < shortStep y := by
  unfold shortStep
  split <;> omega

theorem shortStep_le_of_even {y : ℕ} (h : y % 2 = 0) : shortStep y ≤ y := by
  unfold shortStep
  split <;> omega

/-- The paradoxical sequence of 8 steps from 7 (`7, 11, 17, 26, 13, 20, 10, 5`) has 3 bursts. -/
theorem shortBursts_eight_seven : shortBursts 8 7 = 3 := by decide

/-- At most `j` of the first `j` terms end a burst. -/
theorem shortBursts_le : ∀ j n, shortBursts j n ≤ j
  | 0, _ => Nat.le_refl 0
  | j + 1, n => by
    rw [shortBursts_succ]
    have := shortBursts_le j (shortStep n)
    split <;> omega

/-- One more term never lowers the count. -/
theorem shortBursts_le_succ : ∀ k n, shortBursts k n ≤ shortBursts (k + 1) n
  | 0, _ => Nat.zero_le _
  | 1, n => by
    rw [shortBursts_succ, shortBursts_succ 1, shortBursts_succ 0]
    have e1 : shortBursts 0 (shortStep n) = 0 := rfl
    have e2 : shortBursts 0 (shortStep (shortStep n)) = 0 := rfl
    rw [e1, e2]
    split <;> split <;> split <;> omega
  | k + 2, n => by
    rw [shortBursts_succ (k + 1), shortBursts_succ (k + 2)]
    have : shortBursts (k + 1) (shortStep n) ≤ shortBursts (k + 2) (shortStep n) :=
      shortBursts_le_succ (k + 1) (shortStep n)
    split <;> split <;> omega

theorem shortBursts_mono {k k' : ℕ} (h : k ≤ k') (n : ℕ) : shortBursts k n ≤ shortBursts k' n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (shortBursts_le_succ _ _)

/-- A run of even terms at the start adds no burst. -/
theorem shortBursts_even_run : ∀ e m n, (∀ i, i < e → shortIter i n % 2 = 0) →
    shortBursts (e + m) n = shortBursts m (shortIter e n)
  | 0, m, n, _ => by rw [Nat.zero_add]; rfl
  | e + 1, m, n, h => by
    rw [show e + 1 + m = (e + m) + 1 by omega, shortBursts_succ_of_even (n := n) (h 0 (by omega))]
    exact shortBursts_even_run e m (shortStep n) (fun i hi => h (i + 1) (by omega))

/-- A burst of `a > 0` odd terms at the start, followed by an even term or by the end of the
window, adds one burst. -/
theorem shortBursts_odd_run : ∀ a m n, 0 < a → (∀ i, i < a → shortIter i n % 2 = 1) →
    (m = 0 ∨ shortIter a n % 2 = 0) → shortBursts (a + m) n = shortBursts m (shortIter a n) + 1
  | 0, _, _, h, _, _ => absurd h (Nat.lt_irrefl 0)
  | 1, m, n, _, hodd, hend => by
    have h0 : n % 2 = 1 := hodd 0 (by omega)
    have hend' : m = 0 ∨ shortStep n % 2 = 0 := hend
    rw [show 1 + m = m + 1 by omega, shortBursts_succ, ite_eq_left ⟨h0, hend'⟩]
    exact Nat.add_comm _ _
  | a + 2, m, n, _, hodd, hend => by
    have h1 : shortStep n % 2 = 1 := hodd 1 (by omega)
    rw [show a + 2 + m = (a + 1 + m) + 1 by omega, shortBursts_succ, ite_eq_right (by omega),
      Nat.zero_add]
    exact shortBursts_odd_run (a + 1) m (shortStep n) (by omega)
      (fun i hi => hodd (i + 1) (by omega)) hend

/-- Splitting the window after an even term counts every burst once. -/
theorem shortBursts_split : ∀ p m n, shortIter p n % 2 = 0 →
    shortBursts (p + 1 + m) n = shortBursts (p + 1) n + shortBursts m (shortIter (p + 1) n)
  | 0, m, n, h => by
    have h' : n % 2 = 0 := h
    rw [show 0 + 1 + m = m + 1 by omega, shortBursts_succ_of_even h',
      shortBursts_succ_of_even h']
    exact (Nat.zero_add _).symm
  | p + 1, m, n, h => by
    rw [show p + 1 + 1 + m = (p + 1 + m) + 1 by omega, shortBursts_succ,
      shortBursts_succ (p + 1), shortBursts_split p m (shortStep n) h]
    show _ = _ + shortBursts m (shortIter (p + 1) (shortStep n))
    split <;> split <;> omega

/-- From an odd or an even term, the run of terms of the same parity, cut off at `k`. -/
theorem exists_run : ∀ k n, 0 < k → ∃ a, 0 < a ∧ a ≤ k ∧
    (∀ i, i < a → shortIter i n % 2 = n % 2) ∧ (a = k ∨ shortIter a n % 2 ≠ n % 2)
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, n, _ => by
    by_cases hk : k = 0
    · subst hk
      exact ⟨1, by omega, le_rfl, fun i hi => by rw [show i = 0 by omega]; rfl, Or.inl rfl⟩
    by_cases hs : shortStep n % 2 = n % 2
    · obtain ⟨a, ha0, hak, hrun, hend⟩ := exists_run k (shortStep n) (by omega)
      refine ⟨a + 1, by omega, by omega, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · rfl
        · show shortIter i (shortStep n) % 2 = n % 2
          rw [← hs]
          exact hrun i (by omega)
      · rcases hend with h | h
        · exact Or.inl (by omega)
        · right
          show shortIter a (shortStep n) % 2 ≠ n % 2
          rw [← hs]
          exact h
    · exact ⟨1, by omega, by omega, fun i hi => by rw [show i = 0 by omega]; rfl, Or.inr hs⟩

/-! ## Growth along a burst, and over several -/

/-- Along a burst of `a` odd terms from `n`, `2 ^ a` divides `n + 1`. -/
theorem two_pow_dvd_of_odd_run {a n : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1) :
    2 ^ a ∣ n + 1 := by
  have h := odd_run hodd
  have h3 : 2 ^ a ∣ 3 ^ a * (n + 1) := ⟨shortIter a n + 1, h.symm⟩
  exact (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3

/-- The key inequality: `(x' + 1) ^ 5 ≤ (x + 1) ^ 8` for the term `x'` reached from `x` by odd
steps alone (Simons and de Weger's method; a step inside M. Musson's `runs_growth`). -/
theorem run_growth {a n : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1) :
    (shortIter a n + 1) ^ 5 ≤ (n + 1) ^ 8 := by
  have h := odd_run hodd
  have hle : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) (two_pow_dvd_of_odd_run hodd)
  have e : (3 ^ a) ^ 5 ≤ (2 ^ a) ^ 8 := by
    rw [← pow_mul, ← pow_mul, mul_comm a 5, mul_comm a 8, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) a
  have hA : 0 < (2 ^ a) ^ 5 := by positivity
  generalize 2 ^ a = A at h hle e hA
  generalize 3 ^ a = B at h e
  generalize shortIter a n = y at h
  have key : A ^ 5 * (y + 1) ^ 5 ≤ A ^ 5 * ((n + 1) ^ 3 * (n + 1) ^ 5) := by
    calc A ^ 5 * (y + 1) ^ 5 = (A * (y + 1)) ^ 5 := by ring
      _ = B ^ 5 * (n + 1) ^ 5 := by rw [h]; ring
      _ ≤ A ^ 8 * (n + 1) ^ 5 := Nat.mul_le_mul_right _ e
      _ = A ^ 5 * (A ^ 3 * (n + 1) ^ 5) := by ring
      _ ≤ A ^ 5 * ((n + 1) ^ 3 * (n + 1) ^ 5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 3))
  calc (y + 1) ^ 5 ≤ (n + 1) ^ 3 * (n + 1) ^ 5 := Nat.le_of_mul_le_mul_left key hA
    _ = (n + 1) ^ 8 := by ring

/-- Over the first `k` terms, with `b` bursts among them, `y + 1` grows at most to the power
`(8 / 5) ^ b`: `(shortIter k n + 1) ^ 5 ^ b ≤ (n + 1) ^ 8 ^ b`. -/
theorem growth : ∀ k n,
    (shortIter k n + 1) ^ 5 ^ shortBursts k n ≤ (n + 1) ^ 8 ^ shortBursts k n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n
  rcases k with _ | k
  · exact le_rfl
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [shortBursts_succ_of_even h]
    calc (shortIter (k + 1) n + 1) ^ 5 ^ shortBursts k (shortStep n)
        = (shortIter k (shortStep n) + 1) ^ 5 ^ shortBursts k (shortStep n) := rfl
      _ ≤ (shortStep n + 1) ^ 8 ^ shortBursts k (shortStep n) := ih k (by omega) _
      _ ≤ (n + 1) ^ 8 ^ shortBursts k (shortStep n) :=
        Nat.pow_le_pow_left (by have := shortStep_le_of_even h; omega) _
  · obtain ⟨a, ha0, hak, hrun, hend⟩ := exists_run (k + 1) n (by omega)
    have hodd : ∀ i, i < a → shortIter i n % 2 = 1 := fun i hi => (hrun i hi).trans h
    have hk : k + 1 = a + (k + 1 - a) := by omega
    have hend' : k + 1 - a = 0 ∨ shortIter a n % 2 = 0 := by
      rcases hend with h' | h'
      · left; omega
      · right; omega
    rw [hk, shortBursts_odd_run a _ n ha0 hodd hend', shortIter_add]
    have ih' := ih (k + 1 - a) (by omega) (shortIter a n)
    generalize shortBursts (k + 1 - a) (shortIter a n) = b at ih' ⊢
    calc (shortIter (k + 1 - a) (shortIter a n) + 1) ^ 5 ^ (b + 1)
        = ((shortIter (k + 1 - a) (shortIter a n) + 1) ^ 5 ^ b) ^ 5 := by
          rw [Nat.pow_succ, pow_mul]
      _ ≤ ((shortIter a n + 1) ^ 8 ^ b) ^ 5 := Nat.pow_le_pow_left ih' 5
      _ = ((shortIter a n + 1) ^ 5) ^ 8 ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((n + 1) ^ 8) ^ 8 ^ b := Nat.pow_le_pow_left (run_growth hodd) _
      _ = (n + 1) ^ 8 ^ (b + 1) := by rw [← pow_mul, pow_succ' 8 b]

/-- A bound with `r` bursts gives the bound with any `R ≥ r`. -/
theorem pow_mono {x y r R : ℕ} (h : x ^ 5 ^ r ≤ y ^ 8 ^ r) (hy : 1 ≤ y) (hr : r ≤ R) :
    x ^ 5 ^ R ≤ y ^ 8 ^ R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  calc x ^ 5 ^ (r + d) = (x ^ 5 ^ r) ^ 5 ^ d := by rw [pow_add, pow_mul]
    _ ≤ (y ^ 8 ^ r) ^ 5 ^ d := Nat.pow_le_pow_left h _
    _ = y ^ (8 ^ r * 5 ^ d) := by rw [pow_mul]
    _ ≤ y ^ (8 ^ r * 8 ^ d) :=
        Nat.pow_le_pow_right hy (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d))
    _ = y ^ 8 ^ (r + d) := by rw [pow_add]

/-! ## Windows that end at or above their start -/

/-- If the first `j` terms end at or above their start and have at most `R` bursts, each of the
terms `0, …, j` is bounded by each other one: `(shortIter k n + 1) ^ 5 ^ R ≤
(shortIter i n + 1) ^ 8 ^ R`. The proof splits the window at its least term `m` among the first
`j`, which is `n` or follows an even term (an odd term is followed by a larger one), so the
bursts before and after it add up to at most `R`. The terms from `m` on are bounded by `m`
directly; a term before `m` is bounded by `n`, and `n` is at most the last term, which is bounded
by `m`. -/
theorem growth_of_shortBursts_le {n j R i k : ℕ} (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) (hk : k ≤ j) :
    (shortIter k n + 1) ^ 5 ^ R ≤ (shortIter i n + 1) ^ 8 ^ R := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [show i = 0 by omega, show k = 0 by omega]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by norm_num) R)
  obtain ⟨p, hp, hmin⟩ := StoppingTime.exists_min_lt (fun i => shortIter i n) j hj
  -- The bursts before and after the least term add up to at most `R`.
  have hsplit : shortBursts p n + shortBursts (j - p) (shortIter p n) ≤ R := by
    rcases p with _ | p'
    · show 0 + shortBursts (j - 0) n ≤ R
      rw [Nat.zero_add, Nat.sub_zero]
      exact hR
    · have heven : shortIter p' n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (shortIter p' n) with h | h
        · exact h
        · have h1 := lt_shortStep_of_odd h
          rw [← shortIter_succ_eq] at h1
          have h2 := hmin p' (by omega)
          omega
      have := shortBursts_split p' (j - (p' + 1)) n heven
      rw [show p' + 1 + (j - (p' + 1)) = j by omega] at this
      omega
  generalize hm : shortIter p n = m at hsplit
  have hmn : m ≤ n := hm ▸ hmin 0 hj
  have htail : ∀ t, t ≤ j - p →
      (shortIter t m + 1) ^ 5 ^ shortBursts (j - p) m ≤ (m + 1) ^ 8 ^ shortBursts (j - p) m :=
    fun t ht => pow_mono (growth t m) (by omega) (shortBursts_mono ht m)
  have hhead : ∀ t, t ≤ p →
      (shortIter t n + 1) ^ 5 ^ shortBursts p n ≤ (n + 1) ^ 8 ^ shortBursts p n :=
    fun t ht => pow_mono (growth t n) (by omega) (shortBursts_mono ht n)
  have hall : ∀ k, k ≤ j → (shortIter k n + 1) ^ 5 ^ R ≤ (m + 1) ^ 8 ^ R := by
    intro k hk
    rcases le_or_gt p k with hpk | hkp
    · have e : shortIter k n = shortIter (k - p) m := by
        rw [← hm, ← shortIter_add, Nat.add_sub_cancel' hpk]
      rw [e]
      exact pow_mono (htail (k - p) (by omega)) (by omega) (by omega)
    · generalize hRh : shortBursts p n = Rh at hsplit hhead
      generalize hRt : shortBursts (j - p) m = Rt at hsplit htail
      have h1 := hhead k hkp.le
      have ej : shortIter j n = shortIter (j - p) m := by
        rw [← hm, ← shortIter_add, Nat.add_sub_cancel' hp.le]
      have h2 : (shortIter j n + 1) ^ 5 ^ Rt ≤ (m + 1) ^ 8 ^ Rt := by
        rw [ej]
        exact htail (j - p) le_rfl
      have h3 : (n + 1) ^ 5 ^ Rt ≤ (shortIter j n + 1) ^ 5 ^ Rt :=
        Nat.pow_le_pow_left (by omega) _
      have h4 : (shortIter k n + 1) ^ 5 ^ (Rh + Rt) ≤ (m + 1) ^ 8 ^ (Rh + Rt) := by
        calc (shortIter k n + 1) ^ 5 ^ (Rh + Rt)
            = ((shortIter k n + 1) ^ 5 ^ Rh) ^ 5 ^ Rt := by rw [pow_add, pow_mul]
          _ ≤ ((n + 1) ^ 8 ^ Rh) ^ 5 ^ Rt := Nat.pow_le_pow_left h1 _
          _ = ((n + 1) ^ 5 ^ Rt) ^ 8 ^ Rh := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((m + 1) ^ 8 ^ Rt) ^ 8 ^ Rh := Nat.pow_le_pow_left (h3.trans h2) _
          _ = (m + 1) ^ 8 ^ (Rh + Rt) := by rw [← pow_mul, pow_add, mul_comm]
      exact pow_mono h4 (by omega) hsplit
  have hmi : m ≤ shortIter i n := by
    rcases Nat.lt_or_ge i j with h | h
    · exact hm ▸ hmin i h
    · rw [show i = j by omega]
      exact hmn.trans hle
  exact (hall k hk).trans (Nat.pow_le_pow_left (by omega) _)

/-- The product over the runs: if every one of the first `k` terms satisfies
`(shortIter s n + 1) ^ e ≤ Q`, then `2 ^ (k * e) ≤ Q ^ (2 * b + 1)`, with `b` bursts, and
`Q ^ (2 * b)` if `n` is odd. Each run of odd terms from `x` has length `L` with `2 ^ L ≤ x + 1`,
each run of even terms from `z` has `2 ^ L ≤ z`, and there are at most `2 * b + 1` runs. -/
theorem two_pow_le_of_runs : ∀ k n e Q, 0 < n → 1 ≤ Q →
    (∀ s, s < k → (shortIter s n + 1) ^ e ≤ Q) →
    2 ^ (k * e) ≤ Q ^ (2 * shortBursts k n + (if n % 2 = 0 then 1 else 0)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n e Q hn hQ hs
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [Nat.zero_mul, Nat.pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨a, ha0, hak, hrun, hend⟩ := exists_run k n hk
  have hk' : k = a + (k - a) := by omega
  have hsa : ∀ s, s < k - a → (shortIter s (shortIter a n) + 1) ^ e ≤ Q := by
    intro s hs'
    rw [← shortIter_add]
    exact hs (a + s) (by omega)
  have hya : 0 < shortIter a n := Collatz.shortIter_pos hn a
  have ih' := ih (k - a) (by omega) (shortIter a n) e Q hya hQ hsa
  have hsplit : 2 ^ (k * e) = 2 ^ (a * e) * 2 ^ ((k - a) * e) := by
    rw [← pow_add, ← Nat.add_mul, ← hk']
  have h0 := hs 0 hk
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · -- A run of `a` even terms: `2 ^ a` divides `n`.
    have heven : ∀ i, i < a → shortIter i n % 2 = 0 := fun i hi => (hrun i hi).trans h
    have hdiv := even_run heven
    have h2a : 2 ^ (a * e) ≤ Q := by
      calc 2 ^ (a * e) = (2 ^ a) ^ e := pow_mul 2 a e
        _ ≤ (n + 1) ^ e := by
          apply Nat.pow_le_pow_left
          have : 2 ^ a ≤ 2 ^ a * shortIter a n := Nat.le_mul_of_pos_right _ hya
          omega
        _ ≤ Q := h0
    rw [ite_eq_left h, hk', shortBursts_even_run a _ n heven, ← hk', hsplit]
    rcases hend with hend | hend
    · have : k - a = 0 := by omega
      rw [this, Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
      calc 2 ^ (a * e) ≤ Q := h2a
        _ = Q ^ 1 := (Nat.pow_one Q).symm
        _ ≤ Q ^ (2 * shortBursts 0 (shortIter a n) + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    · have hodd' : shortIter a n % 2 = 1 := by omega
      rw [ite_eq_right (by omega), Nat.add_zero] at ih'
      calc 2 ^ (a * e) * 2 ^ ((k - a) * e)
          ≤ Q * Q ^ (2 * shortBursts (k - a) (shortIter a n)) := Nat.mul_le_mul h2a ih'
        _ = Q ^ (2 * shortBursts (k - a) (shortIter a n) + 1) := by rw [pow_succ, mul_comm]
  · -- A burst of `a` odd terms: `2 ^ a` divides `n + 1`.
    have hodd : ∀ i, i < a → shortIter i n % 2 = 1 := fun i hi => (hrun i hi).trans h
    have h2a : 2 ^ (a * e) ≤ Q := by
      calc 2 ^ (a * e) = (2 ^ a) ^ e := pow_mul 2 a e
        _ ≤ (n + 1) ^ e :=
          Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (two_pow_dvd_of_odd_run hodd)) _
        _ ≤ Q := h0
    have hend' : k - a = 0 ∨ shortIter a n % 2 = 0 := by
      rcases hend with h' | h'
      · left; omega
      · right; omega
    rw [ite_eq_right (by omega), Nat.add_zero, hk', shortBursts_odd_run a _ n ha0 hodd hend', ← hk',
      hsplit]
    have hc : (if shortIter a n % 2 = 0 then 1 else 0) ≤ 1 := by split <;> omega
    calc 2 ^ (a * e) * 2 ^ ((k - a) * e)
        ≤ Q * Q ^ (2 * shortBursts (k - a) (shortIter a n) +
            (if shortIter a n % 2 = 0 then 1 else 0)) := Nat.mul_le_mul h2a ih'
      _ = Q ^ (2 * shortBursts (k - a) (shortIter a n) +
            (if shortIter a n % 2 = 0 then 1 else 0) + 1) := by rw [pow_succ, mul_comm]
      _ ≤ Q ^ (2 * (shortBursts (k - a) (shortIter a n) + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)

/-- If `0 < n ≤ shortIter j n` and there are at most `R` bursts among the first `j` terms, then
`2 ^ (j * 5 ^ R) ≤ (shortIter i n + 1) ^ ((2 * R + 1) * 8 ^ R)` for every `i ≤ j`. -/
theorem two_pow_le_of_shortBursts_le' {n j R i : ℕ} (hn : 0 < n) (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) :
    2 ^ (j * 5 ^ R) ≤ (shortIter i n + 1) ^ ((2 * R + 1) * 8 ^ R) := by
  have hQ : 1 ≤ (shortIter i n + 1) ^ 8 ^ R := Nat.one_le_pow _ _ (by omega)
  have h := two_pow_le_of_runs j n (5 ^ R) _ hn hQ
    (fun s hs => growth_of_shortBursts_le hle hR hi (by omega))
  have hc : (if n % 2 = 0 then 1 else 0) ≤ 1 := by split <;> omega
  calc 2 ^ (j * 5 ^ R)
      ≤ ((shortIter i n + 1) ^ 8 ^ R) ^ (2 * shortBursts j n + (if n % 2 = 0 then 1 else 0)) := h
    _ ≤ ((shortIter i n + 1) ^ 8 ^ R) ^ (2 * R + 1) := Nat.pow_le_pow_right hQ (by omega)
    _ = (shortIter i n + 1) ^ ((2 * R + 1) * 8 ^ R) := by rw [← pow_mul, mul_comm]

end Bursts

/-! ## The statements of `Challenge.lean` -/

/-- `Bursts.growth_of_shortBursts_le`, with `^` written out with its instance: this is what `^`
means in `Challenge.lean`, which imports nothing. -/
theorem shortIter_growth_of_shortBursts_le {n j R i k : Nat} (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) (hk : k ≤ j) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (shortIter k n + 1)
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 5 R) ≤
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
        (shortIter i n + 1)
        (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 8 R) :=
  Bursts.growth_of_shortBursts_le hle hR hi hk

/-- `Bursts.two_pow_le_of_shortBursts_le'`, with `^` written out with its instance. -/
theorem two_pow_le_of_shortBursts_le {n j R i : Nat} (hn : 0 < n) (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2
        (j * @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 5 R) ≤
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
        (shortIter i n + 1)
        ((2 * R + 1) *
          @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 8 R) :=
  Bursts.two_pow_le_of_shortBursts_le' hn hle hR hi

end Collatz
