/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Bursts
public import Collatz.BurstsLeast
public import Collatz.ParadoxCensus

/-!
# Paradoxical sequences with at most three bursts: the three computations and why they suffice

A paradoxical sequence of length `j` with at most three bursts, `q` odd terms among its first `j`
and least term `m` among them satisfies

* `2 ^ (j * 125) ≤ (m + 1) ^ 3584` (`Bursts.two_pow_le_of_shortBursts_le'` with `R = 3`), so
  `2 ^ ⌊125 j / 3584⌋ ≤ m + 1`;
* `(m + 1) * (2 ^ j - 3 ^ q) ≤ 4 * 2 ^ j` (`succ_mul_sub_le_of_shortBursts`), with `3 ^ q < 2 ^ j`;
* `n ≤ T^s m` for some `s` such that no term `T^t m` with `t ≤ s` is below `m`
  (`exists_le_shortIter_of_min`).

**Lengths.** The first two exclude every length up to 3,423 except those where `m ≤ 549`
(`cert_sound`, checked length by length by `certRun`, with `q* ≥ q` the largest exponent with
`3 ^ q* < 2 ^ j`). Longer sequences are excluded by `isParadoxical_length_of_shortBursts_le` (in
`Heavy/FewBursts.lean`).

**Start.** From every `m` with `3 ≤ m ≤ 550`, the trajectory stays at most `tailBound = 19682`
until it first falls below `m` (`tailRange`, `tailRange_sound`); so `n ≤ 19682` by the third
inequality. (A least term `m ≤ 2` is impossible: the trajectory of such an `m` stays at most 2.)

**Census.** Every trajectory from `3 ≤ n ≤ 19682` is followed, with its number of odd terms, its
power of 2 and its bursts, until it reaches 1 or 2 or a fourth burst begins (`census`,
`censusRange_sound`); at every step where `n ≤ T^j n` and `3 ^ q < 2 ^ j`, `(n, j)` must be one
of the five pairs of `listed`.
-/

@[expose] public section

namespace Collatz

namespace FewBursts

/-! ## Arithmetic -/

/-- `(x + 1) ^ k * x ≤ x ^ k * (x + 2 * k)` when `2 * k ≤ x + 2`: the bound
`(1 + 1 / x) ^ k ≤ 1 + 2 * k / x`, cleared of denominators. -/
theorem bernoulli : ∀ k x : ℕ, 2 * k ≤ x + 2 → (x + 1) ^ k * x ≤ x ^ k * (x + 2 * k)
  | 0, x, _ => by simp
  | k + 1, x, h => by
    have ih := bernoulli k x (by omega)
    have h2 : (x + 1) * (x + 2 * k) ≤ x * (x + 2 * (k + 1)) := by nlinarith
    calc (x + 1) ^ (k + 1) * x = (x + 1) * ((x + 1) ^ k * x) := by ring
      _ ≤ (x + 1) * (x ^ k * (x + 2 * k)) := Nat.mul_le_mul_left _ ih
      _ = x ^ k * ((x + 1) * (x + 2 * k)) := by ring
      _ ≤ x ^ k * (x * (x + 2 * (k + 1))) := Nat.mul_le_mul_left _ h2
      _ = x ^ (k + 1) * (x + 2 * (k + 1)) := by ring

/-! ## The certificates for the lengths -/

set_option exponentiation.threshold 4000 in
/-- `2 ^ (j * 125) ≤ (m + 1) ^ 3584` gives `2 ^ ⌊125 j / 3584⌋ ≤ m + 1`. -/
theorem two_pow_le_of_pow {j m : ℕ} (h : 2 ^ (j * 125) ≤ (m + 1) ^ 3584) :
    2 ^ (125 * j / 3584) ≤ m + 1 := by
  have h3 : (2 ^ (125 * j / 3584)) ^ 3584 ≤ 2 ^ (j * 125) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm j 125]; exact Nat.div_mul_le_self _ _)
  exact (Nat.pow_le_pow_iff_left (by norm_num : (3584 : ℕ) ≠ 0)).mp (h3.trans h)

/-- The certificate for a length `j`, with `p2 = 2 ^ j` and `p3 = 3 ^ q*`, where `q*` is the
largest `q` with `3 ^ q < 2 ^ j`: either `4 * 2 ^ j < 2 ^ ⌊125 j / 3584⌋ * (2 ^ j - 3 ^ q*)`, and
the length is excluded, or `4 * 2 ^ j < 551 * (2 ^ j - 3 ^ q*)`, and the least term is at most
549. -/
def certOk (j p2 p3 : ℕ) : Bool :=
  Nat.blt (4 * p2) (2 ^ (125 * j / 3584) * (p2 - p3)) || Nat.blt (4 * p2) (551 * (p2 - p3))

theorem cert_sound {j qs q m : ℕ} (hc : certOk j (2 ^ j) (3 ^ qs) = true)
    (hqs2 : 2 ^ j ≤ 3 ^ (qs + 1)) (hq : 3 ^ q < 2 ^ j)
    (hg : 2 ^ (j * 125) ≤ (m + 1) ^ 3584) (hI : (m + 1) * (2 ^ j - 3 ^ q) ≤ 4 * 2 ^ j) :
    m ≤ 549 := by
  have hqq : q ≤ qs := by
    by_contra h
    have : 3 ^ (qs + 1) ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : 3 ^ q ≤ 3 ^ qs := Nat.pow_le_pow_right (by norm_num) hqq
  have hlow := two_pow_le_of_pow hg
  -- the gap `2 ^ j - 3 ^ q*` is at most the gap `2 ^ j - 3 ^ q`
  have hI' : (m + 1) * (2 ^ j - 3 ^ qs) ≤ 4 * 2 ^ j :=
    (Nat.mul_le_mul_left _ (by omega)).trans hI
  unfold certOk at hc
  simp only [Bool.or_eq_true, Nat.blt_eq] at hc
  generalize 2 ^ j - 3 ^ qs = d at hc hI'
  rcases hc with hc | hc
  · exfalso
    have := Nat.mul_le_mul_right d hlow
    omega
  · by_contra hm
    have := Nat.mul_le_mul_right d (show 551 ≤ m + 1 by omega)
    omega

/-- The certificates of the lengths `j, j + 1, …, j + f - 1`, with `q*`, `2 ^ j` and `3 ^ q*`
carried along: `q*` goes up by one exactly when `3 ^ (q* + 1) < 2 ^ (j + 1)`. -/
def certRun : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, j, q, p2, p3 =>
    Nat.blt p3 p2 && Nat.ble p2 (3 * p3) && certOk j p2 p3 &&
      (if Nat.blt (3 * p3) (2 * p2) then certRun f (j + 1) (q + 1) (2 * p2) (3 * p3)
       else certRun f (j + 1) q (2 * p2) p3)

theorem certRun_sound : ∀ f j q, certRun f j q (2 ^ j) (3 ^ q) = true →
    ∀ j', j ≤ j' → j' < j + f →
      ∃ qs, 3 ^ qs < 2 ^ j' ∧ 2 ^ j' ≤ 3 ^ (qs + 1) ∧ certOk j' (2 ^ j') (3 ^ qs) = true
  | 0, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | f + 1, j, q, h, j', h1, h2 => by
    simp only [certRun, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨q, ha, by rw [pow_succ]; omega, hc⟩
    · have e2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have e3 : 3 * 3 ^ q = 3 ^ (q + 1) := by rw [pow_succ]; ring
      split at hd
      · rw [e2, e3] at hd
        exact certRun_sound f (j + 1) (q + 1) hd j' (by omega) (by omega)
      · rw [e2] at hd
        exact certRun_sound f (j + 1) q hd j' (by omega) (by omega)

/-! ## The excursion of the least term -/

/-- Every term of the trajectory of a least term `3 ≤ m ≤ 550` before it first falls below `m`
is at most this bound (attained from `m = 447`). -/
def tailBound : ℕ := 19682

/-- `tailOk m fuel y` is `true` if, within `fuel` terms from `y`, the trajectory reaches a term
below `m`, and every term before that one is at most `tailBound`. -/
def tailOk (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, y => decide (y < m) || (decide (y ≤ tailBound) && tailOk m fuel (shortStep y))

theorem tailOk_sound {m : ℕ} : ∀ fuel y, tailOk m fuel y = true →
    ∀ s, (∀ t, t ≤ s → m ≤ shortIter t y) → shortIter s y ≤ tailBound
  | 0, _, h => by simp [tailOk] at h
  | fuel + 1, y, h => by
    intro s hs
    simp only [tailOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hy : m ≤ y := hs 0 (Nat.zero_le _)
    rcases h with h | ⟨h1, h2⟩
    · omega
    · rcases s with _ | s
      · exact h1
      · exact tailOk_sound fuel (shortStep y) h2 s (fun t ht => hs (t + 1) (by omega))

/-- `tailRange fuel lo c` is `true` if `tailOk m fuel m` holds for the `c` numbers
`m = lo, …, lo + c - 1`. -/
def tailRange (fuel lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => tailOk (lo + c) fuel (lo + c) && tailRange fuel lo c

theorem tailRange_sound {fuel lo : ℕ} : ∀ c, tailRange fuel lo c = true →
    ∀ m s, lo ≤ m → m < lo + c → (∀ t, t ≤ s → m ≤ shortIter t m) → shortIter s m ≤ tailBound
  | 0, _, m, _, h1, h2, _ => by omega
  | c + 1, h, m, s, h1, h2, hs => by
    simp only [tailRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (lo + c) with h3 | h3
    · exact tailRange_sound c h.2 m s h1 h3 hs
    · have h4 : m = lo + c := by omega
      subst h4
      exact tailOk_sound fuel _ h.1 s hs

/-! ## The census -/

/-- The five pairs `(n, j)`: `j = 8` and `n` is 7, 9, 18, 19 or 25. -/
def listed (n j : ℕ) : Bool :=
  decide (j = 8) && (decide (n = 7) || decide (n = 9) || decide (n = 18) || decide (n = 19) ||
    decide (n = 25))

theorem shortBursts_one (n : ℕ) : shortBursts 1 n = if n % 2 = 1 then 1 else 0 := by
  show (if n % 2 = 1 ∧ (0 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) + 0 = _
  by_cases h : n % 2 = 1 <;> simp [h]

theorem shortBursts_snoc : ∀ k n, shortBursts (k + 2) n = shortBursts (k + 1) n +
    (if shortIter (k + 1) n % 2 = 1 ∧ shortIter k n % 2 = 0 then 1 else 0)
  | 0, n => by
    rw [Bursts.shortBursts_succ 1, shortBursts_one, shortBursts_one]
    show _ + _ = _ + (if shortStep n % 2 = 1 ∧ n % 2 = 0 then 1 else 0)
    split <;> split <;> split <;> split <;> omega
  | k + 1, n => by
    have e1 : shortBursts (k + 1 + 2) n =
        (if n % 2 = 1 ∧ (k + 2 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 2) (shortStep n) := rfl
    have e2 : shortBursts (k + 1 + 1) n =
        (if n % 2 = 1 ∧ (k + 1 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 1) (shortStep n) := rfl
    have e3 : shortIter (k + 1 + 1) n = shortIter (k + 1) (shortStep n) := rfl
    have e4 : shortIter (k + 1) n = shortIter k (shortStep n) := rfl
    rw [e1, e2, e3, e4, shortBursts_snoc k (shortStep n)]
    clear e1 e2 e3 e4
    split_ifs <;> omega

/-- The burst count one term further on, with `l` the parity of the term before the `j`-th (0
if `j = 0`): a burst begins at an odd term whose predecessor is even. -/
theorem shortBursts_succ_eq {n j l : ℕ}
    (hl : (j = 0 ∧ l = 0) ∨ ∃ i, j = i + 1 ∧ l = shortIter i n % 2) :
    shortBursts (j + 1) n = shortBursts j n + shortIter j n % 2 * (1 - l) := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · rw [shortBursts_one]
    show _ = 0 + n % 2 * (1 - 0)
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  · rw [shortBursts_snoc]
    rcases Nat.mod_two_eq_zero_or_one (shortIter (i + 1) n) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (shortIter i n) with h' | h' <;> simp [h, h']

/-- `census n fuel j x p3 p2 b l`, called with `x = T^j n`, `p3 = 3 ^ q` for the number `q` of
odd terms before `x`, `p2 = 2 ^ j`, `b = shortBursts j n` and `l` the parity of the term before
`x` (0 if `j = 0`), is `true` if, at this term and at every later one before the trajectory
reaches 1 or 2 or a fourth burst begins, the pair `(n, j)` is either not paradoxical or one of
the five of `listed`, all within `fuel` terms. -/
def census (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, j, x, p3, p2, b, l =>
    (!(decide (n ≤ x) && decide (p3 < p2)) || listed n j) &&
      (decide (x ≤ 2) || decide (3 < b + x % 2 * (1 - l)) ||
        census n fuel (j + 1) (shortStep x) (if x % 2 = 0 then p3 else 3 * p3) (2 * p2)
          (b + x % 2 * (1 - l)) (x % 2))

theorem census_sound {n : ℕ} (hn : 2 < n) : ∀ fuel j l,
    ((j = 0 ∧ l = 0) ∨ ∃ i, j = i + 1 ∧ l = shortIter i n % 2) →
    census n fuel j (shortIter j n) (3 ^ shortOdd j n) (2 ^ j) (shortBursts j n) l = true →
    ∀ j', j ≤ j' → shortBursts j' n ≤ 3 → 3 ^ shortOdd j' n < 2 ^ j' → n ≤ shortIter j' n →
      listed n j' = true
  | 0, _, _, _, h => by simp [census] at h
  | fuel + 1, j, l, hl, h => by
    intro j' hjj' hR hlt hle
    simp only [census, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨h1, h2⟩ := h
    have hb := shortBursts_succ_eq hl
    rcases Nat.eq_or_lt_of_le hjj' with heq | hgt
    · subst heq
      rcases h1 with (h1 | h1) | h1
      · exact absurd hle h1
      · exact absurd hlt h1
      · exact h1
    · rcases h2 with (h2 | h2) | h2
      · -- The trajectory is at 1 or 2 and stays there, below `n`.
        exfalso
        have e : shortIter j' n = shortIter (j' - j) (shortIter j n) := by
          rw [← BurstsLeast.shortIter_add, Nat.add_sub_cancel' hjj']
        have h3 := shortIter_le_two (j' - j) (shortIter j n) h2
        omega
      · -- A fourth burst begins at the `j`-th term.
        exfalso
        have := Bursts.shortBursts_mono (show j + 1 ≤ j' by omega) n
        omega
      · have e1 : shortStep (shortIter j n) = shortIter (j + 1) n := (shortIter_succ' j n).symm
        have e2 : (if shortIter j n % 2 = 0 then 3 ^ shortOdd j n else 3 * 3 ^ shortOdd j n)
            = 3 ^ shortOdd (j + 1) n := by
          rw [shortOdd_succ']
          split
          · rfl
          · rw [Nat.pow_succ, Nat.mul_comm]
        have e3 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [e1, e2, e3, ← hb] at h2
        exact census_sound hn fuel (j + 1) _ (Or.inr ⟨j, rfl, rfl⟩) h2 j' hgt hR hlt hle

/-- `censusRange fuel lo c` is `true` if the census holds from `j = 0` for the `c` numbers
`lo, …, lo + c - 1`. -/
def censusRange (fuel lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => census (lo + c) fuel 0 (lo + c) 1 1 0 0 && censusRange fuel lo c

theorem censusRange_sound {fuel lo : ℕ} : ∀ c, censusRange fuel lo c = true →
    ∀ n j, lo ≤ n → n < lo + c → IsParadoxical n j → shortBursts j n ≤ 3 → listed n j = true
  | 0, _, n, _, h1, h2, _, _ => by omega
  | c + 1, h, n, j, h1, h2, hp, hR => by
    simp only [censusRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + c) with h3 | h3
    · exact censusRange_sound c h.2 n j h1 h3 hp hR
    · have h4 : n = lo + c := by omega
      subst h4
      exact census_sound hp.1 fuel 0 0 (Or.inl ⟨rfl, rfl⟩) h.1 j (Nat.zero_le j) hR hp.2.1
        hp.2.2

/-- What the census shows for the starts `lo, …, hi - 1`. -/
def Census (lo hi : ℕ) : Prop :=
  ∀ n j, lo ≤ n → n < hi → IsParadoxical n j → shortBursts j n ≤ 3 → listed n j = true

theorem census_nil (lo : ℕ) : Census lo lo := fun _ _ h1 h2 => absurd h2 (by omega)

/-- One run of the census, followed by the rest. -/
theorem census_cons {fuel lo c hi : ℕ} (h : censusRange fuel lo c = true)
    (h' : Census (lo + c) hi) : Census lo hi := by
  intro n j h1 h2 hp hR
  rcases Nat.lt_or_ge n (lo + c) with h3 | h3
  · exact censusRange_sound c h n j h1 h3 hp hR
  · exact h' n j h3 h2 hp hR

end FewBursts

end Collatz
