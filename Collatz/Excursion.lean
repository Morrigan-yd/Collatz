/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.StoppingTime

/-!
# The highest point of the trajectories that start in the verified range

No trajectory that starts at or below `10 ^ 5` ever exceeds 1,570,824,736, and no shortcut
trajectory 785,412,368. Both values are reached by the trajectory of 77671, the record holder of
the range (its ordinary trajectory reaches 1,570,824,736 after 71 steps, its shortcut trajectory
half of it after 39).

The proof follows the shortcut trajectory of each number `n` of the range until it first falls
below `n` (a kernel computation for the numbers `3 mod 4`; the others fall below themselves after
one or two steps), checks every term on the way against the bound, and continues by strong
induction from the smaller number reached. A term of the ordinary trajectory is a term of the
shortcut trajectory or `3 * x + 1 = 2 * T(x)` for an odd shortcut term `x`, which gives the bound
for the ordinary map.

Core Lean and the vendored `Numlogic` library only.
-/

@[expose] public section

namespace Collatz

namespace Excursion

open StoppingTime (shortIter_add shortIter_eq_iter_shortOdd exists_shortcut_time)

/-- The record: the highest shortcut term of a trajectory that starts at or below `10 ^ 5`. -/
def record : Nat := 785412368

/-! ## The checker -/

/-- `excursionOK n fuel x` is `true` if, within `fuel` terms of the shortcut trajectory from `x`,
one is below `n`, and every term up to and including that one is at most `record`. -/
def excursionOK (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, x => decide (x ≤ record) && (decide (x < n) || excursionOK n fuel (shortStep x))

theorem exists_of_excursionOK {n : Nat} :
    ∀ (fuel x : Nat), excursionOK n fuel x = true →
      ∃ d, shortIter d x < n ∧ ∀ i, i ≤ d → shortIter i x ≤ record
  | 0, _, h => by simp [excursionOK] at h
  | fuel + 1, x, h => by
    simp only [excursionOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hB, hlt | hrec⟩ := h
    · refine ⟨0, hlt, fun i hi => ?_⟩
      have e : i = 0 := by omega
      subst e
      exact hB
    · obtain ⟨d, hd, hall⟩ := exists_of_excursionOK fuel (shortStep x) hrec
      refine ⟨d + 1, hd, fun i hi => ?_⟩
      rcases i with _ | i
      · exact hB
      · exact hall i (by omega)

/-- `excursionRange fuel lo c` is `true` if `excursionOK` succeeds for each of the `c` numbers
`lo, lo + 4, …, lo + 4 * (c - 1)`, started at the number itself. -/
def excursionRange (fuel lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => excursionOK (lo + 4 * c) fuel (lo + 4 * c) && excursionRange fuel lo c

theorem exists_of_excursionRange {fuel lo : Nat} :
    ∀ c, excursionRange fuel lo c = true →
      ∀ n, lo ≤ n → n < lo + 4 * c → n % 4 = lo % 4 →
        ∃ d, shortIter d n < n ∧ ∀ i, i ≤ d → shortIter i n ≤ record
  | 0, _, n, h1, h2, _ => by omega
  | c + 1, h, n, h1, h2, h3 => by
    simp only [excursionRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + 4 * c) with h4 | h4
    · exact exists_of_excursionRange c h.2 n h1 h4 h3
    · have h5 : n = lo + 4 * c := by omega
      subst h5
      exact exists_of_excursionOK fuel _ h.1

/-! Twenty-five runs of a thousand numbers `3 mod 4` each, from 3 to 99,999: about 272,000
recursive steps of `excursionOK` in all, some 11,000 per run. The fuel 200 is ample: below
`10 ^ 5` no number needs more than 135 shortcut steps to fall below itself. -/

theorem excursionRange_0 : excursionRange 200 3 1000 = true := by
  decide +kernel
theorem excursionRange_1 : excursionRange 200 4003 1000 = true := by
  decide +kernel
theorem excursionRange_2 : excursionRange 200 8003 1000 = true := by
  decide +kernel
theorem excursionRange_3 : excursionRange 200 12003 1000 = true := by
  decide +kernel
theorem excursionRange_4 : excursionRange 200 16003 1000 = true := by
  decide +kernel
theorem excursionRange_5 : excursionRange 200 20003 1000 = true := by
  decide +kernel
theorem excursionRange_6 : excursionRange 200 24003 1000 = true := by
  decide +kernel
theorem excursionRange_7 : excursionRange 200 28003 1000 = true := by
  decide +kernel
theorem excursionRange_8 : excursionRange 200 32003 1000 = true := by
  decide +kernel
theorem excursionRange_9 : excursionRange 200 36003 1000 = true := by
  decide +kernel
theorem excursionRange_10 : excursionRange 200 40003 1000 = true := by
  decide +kernel
theorem excursionRange_11 : excursionRange 200 44003 1000 = true := by
  decide +kernel
theorem excursionRange_12 : excursionRange 200 48003 1000 = true := by
  decide +kernel
theorem excursionRange_13 : excursionRange 200 52003 1000 = true := by
  decide +kernel
theorem excursionRange_14 : excursionRange 200 56003 1000 = true := by
  decide +kernel
theorem excursionRange_15 : excursionRange 200 60003 1000 = true := by
  decide +kernel
theorem excursionRange_16 : excursionRange 200 64003 1000 = true := by
  decide +kernel
theorem excursionRange_17 : excursionRange 200 68003 1000 = true := by
  decide +kernel
theorem excursionRange_18 : excursionRange 200 72003 1000 = true := by
  decide +kernel
theorem excursionRange_19 : excursionRange 200 76003 1000 = true := by
  decide +kernel
theorem excursionRange_20 : excursionRange 200 80003 1000 = true := by
  decide +kernel
theorem excursionRange_21 : excursionRange 200 84003 1000 = true := by
  decide +kernel
theorem excursionRange_22 : excursionRange 200 88003 1000 = true := by
  decide +kernel
theorem excursionRange_23 : excursionRange 200 92003 1000 = true := by
  decide +kernel
theorem excursionRange_24 : excursionRange 200 96003 1000 = true := by
  decide +kernel

theorem excursionRange_ok :
    ∀ r, r < 25 → excursionRange 200 (3 + 4000 * r) 1000 = true
  | 0, _ => excursionRange_0
  | 1, _ => excursionRange_1
  | 2, _ => excursionRange_2
  | 3, _ => excursionRange_3
  | 4, _ => excursionRange_4
  | 5, _ => excursionRange_5
  | 6, _ => excursionRange_6
  | 7, _ => excursionRange_7
  | 8, _ => excursionRange_8
  | 9, _ => excursionRange_9
  | 10, _ => excursionRange_10
  | 11, _ => excursionRange_11
  | 12, _ => excursionRange_12
  | 13, _ => excursionRange_13
  | 14, _ => excursionRange_14
  | 15, _ => excursionRange_15
  | 16, _ => excursionRange_16
  | 17, _ => excursionRange_17
  | 18, _ => excursionRange_18
  | 19, _ => excursionRange_19
  | 20, _ => excursionRange_20
  | 21, _ => excursionRange_21
  | 22, _ => excursionRange_22
  | 23, _ => excursionRange_23
  | 24, _ => excursionRange_24
  | r + 25, h => absurd h (by omega)

/-! ## From the runs to every trajectory of the range -/

/-- Every number from 2 to `10 ^ 5` falls below itself with every shortcut term on the way at
most `record`. An even number falls below itself after one step and a number `1 mod 4` after two,
through `(3 * n + 1) / 2 ≤ 150001`; the numbers `3 mod 4` are the kernel runs. -/
theorem exists_descent_le_record {n : Nat} (hn : 1 < n) (hle : n ≤ 100000) :
    ∃ d, shortIter d n < n ∧ ∀ i, i ≤ d → shortIter i n ≤ record := by
  have hB : 150001 ≤ record := by decide
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hs : shortIter 1 n = n / 2 := by
      show shortStep n = n / 2
      unfold shortStep
      rw [ite_eq_left he]
    refine ⟨1, by rw [hs]; omega, fun i hi => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with e | e <;> subst e
    · show n ≤ record
      omega
    · rw [hs]
      omega
  · have hn' : ¬ n % 2 = 0 := by omega
    have hs : shortStep n = (3 * n + 1) / 2 := by
      unfold shortStep
      rw [ite_eq_right hn']
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
    · have hev : (3 * n + 1) / 2 % 2 = 0 := by omega
      have hs1 : shortIter 1 n = (3 * n + 1) / 2 := hs
      have hs2 : shortIter 2 n = (3 * n + 1) / 2 / 2 := by
        show shortStep (shortStep n) = (3 * n + 1) / 2 / 2
        rw [hs]
        unfold shortStep
        rw [ite_eq_left hev]
      refine ⟨2, by rw [hs2]; omega, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with e | e | e <;> subst e
      · show n ≤ record
        omega
      · rw [hs1]
        omega
      · rw [hs2]
        omega
    · have hr := excursionRange_ok ((n - 3) / 4000) (by omega)
      exact exists_of_excursionRange 1000 hr n (by omega) (by omega) (by omega)

/-- From 0 the shortcut trajectory stays at 0. -/
theorem shortIter_zero_right (k : Nat) : shortIter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- From 1 or 2 the shortcut trajectory stays among 1 and 2. -/
theorem shortIter_le_two (k : Nat) : ∀ m, m = 1 ∨ m = 2 → shortIter k m ≤ 2 := by
  induction k with
  | zero =>
    intro m hm
    show m ≤ 2
    omega
  | succ k ih =>
    intro m hm
    apply ih (shortStep m)
    rcases hm with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem shortIter_le_record (N : Nat) :
    ∀ n, n < N → n ≤ 100000 → ∀ k, shortIter k n ≤ record := by
  induction N with
  | zero => intro n h; exact absurd h (Nat.not_lt_zero n)
  | succ N ih =>
    intro n hN hle k
    rcases (by omega : n = 0 ∨ n = 1 ∨ 1 < n) with h0 | h1 | h2
    · subst h0
      rw [shortIter_zero_right]
      decide
    · subst h1
      exact Nat.le_trans (shortIter_le_two k 1 (Or.inl rfl)) (by decide)
    · obtain ⟨d, hd, hall⟩ := exists_descent_le_record h2 hle
      rcases Nat.lt_or_ge d k with hk | hk
      · have e : k = d + (k - d) := by omega
        rw [e, shortIter_add]
        exact ih _ (by omega) (by omega) (k - d)
      · exact hall k hk

end Excursion

open Excursion

/-! ## The statements of `Challenge.lean` -/

/-- No shortcut trajectory that starts at or below `10 ^ 5` ever exceeds 785,412,368. -/
theorem shortIter_le_of_le (n k : Nat) (hn : n ≤ 100000) : shortIter k n ≤ 785412368 :=
  shortIter_le_record (n + 1) n (Nat.lt_succ_self n) hn k

/-- No trajectory that starts at or below `10 ^ 5` ever exceeds 1,570,824,736. Each term is a
term `x` of the shortcut trajectory or, right after an odd one, `3 * x + 1`, which is twice the
next shortcut term. -/
theorem iter_le_of_le (n k : Nat) (hn : n ≤ 100000) : iter k n ≤ 1570824736 := by
  obtain ⟨j, hj | ⟨hj, hodd⟩⟩ := StoppingTime.exists_shortcut_time n k
  · rw [hj, ← StoppingTime.shortIter_eq_iter_shortOdd]
    exact Nat.le_trans (shortIter_le_of_le n j hn) (by decide)
  · have h1 : iter k n = 3 * shortIter j n + 1 := by
      rw [hj, iter_succ', ← StoppingTime.shortIter_eq_iter_shortOdd, step_odd hodd]
    have h2 : shortIter (j + 1) n = (3 * shortIter j n + 1) / 2 := by
      rw [StoppingTime.shortIter_succ]
      unfold shortStep
      rw [ite_eq_right (by omega)]
    have h3 := shortIter_le_of_le n (j + 1) hn
    rw [h2] at h3
    omega

/-- The bounds are attained, by 77671. -/
theorem shortIter_77671 : shortIter 39 77671 = 785412368 := by decide +kernel

theorem iter_77671 : iter 71 77671 = 1570824736 := by decide +kernel

end Collatz
