/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsRuns

/-!
# The paradoxical sequences with at most five bursts

`isParadoxical_and_shortBursts_le_five_iff`: a paradoxical sequence has at most five bursts
exactly when it is one of the five sequences of 8 steps from 7, 9, 18, 19 and 25.

A sequence of 16,379 steps or more with at most five bursts is not paradoxical by
`isParadoxical_length_of_shortBursts_le` and `FewBursts.poly_lt`. Up to 16,378 steps the chain
inequality (`BurstsChain.two_pow_shortOdd_le_of_min`) and the certificates of
`Heavy/FewBurstsRuns.lean` leave only least terms `m ≤ 825`; the tail check bounds the start by
38,546, and the census finds the five (`FewBursts.listed_of_shortBursts_le`).

Corollaries: the same list for at most four and at most three bursts
(`isParadoxical_and_shortBursts_le_three_iff` was the statement of the third list before), each
of the five has exactly three bursts, none has one, two, four or five
(`not_isParadoxical_of_shortBursts_le_two`), and the coefficient stopping time conjecture for
stretches with at most five bursts (`coefficientStoppingTime_of_shortBursts_le_five`).
-/

@[expose] public section

namespace Collatz

/-- A paradoxical sequence has at most five bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25. -/
theorem isParadoxical_and_shortBursts_le_five_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 5 ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) := by
  constructor
  · rintro ⟨hp, h⟩
    simpa [FewBursts.listed, or_assoc] using FewBursts.listed_of_shortBursts_le hp h
  · rintro ⟨rfl, h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold IsParadoxical; decide, by decide⟩

/-- Five bursts cannot be replaced by six in `isParadoxical_and_shortBursts_le_five_iff`: the 27
steps from 432 form a paradoxical sequence with exactly six bursts. -/
theorem isParadoxical_432_27 : IsParadoxical 432 27 ∧ shortBursts 27 432 = 6 :=
  ⟨by unfold IsParadoxical; decide, by decide⟩

/-- The same list for any bound `R` on the bursts from 3 to 5: each of the five has exactly
three. -/
theorem isParadoxical_and_shortBursts_le_iff_of_le_five {n j R : ℕ} (h3 : 3 ≤ R) (h5 : R ≤ 5) :
    IsParadoxical n j ∧ shortBursts j n ≤ R ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) :=
  ⟨fun ⟨hp, h⟩ => isParadoxical_and_shortBursts_le_five_iff.mp ⟨hp, by omega⟩,
   fun h => ⟨(isParadoxical_and_shortBursts_le_five_iff.mpr h).1, by
     obtain ⟨rfl, h⟩ := h
     have : shortBursts 8 n = 3 := by rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
     omega⟩⟩

/-- A paradoxical sequence has at most four bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25. -/
theorem isParadoxical_and_shortBursts_le_four_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 4 ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) :=
  isParadoxical_and_shortBursts_le_iff_of_le_five (by omega) (by omega)

/-- A paradoxical sequence has at most three bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25 (the statement of the third list before the five-burst
one replaced it). -/
theorem isParadoxical_and_shortBursts_le_three_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 3 ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) :=
  isParadoxical_and_shortBursts_le_iff_of_le_five (by omega) (by omega)

/-- Each of the five paradoxical sequences with at most five bursts has exactly three. -/
theorem shortBursts_eq_three_of_isParadoxical_of_le_five {n j : ℕ} (hp : IsParadoxical n j)
    (h : shortBursts j n ≤ 5) : shortBursts j n = 3 := by
  obtain ⟨rfl, hn⟩ := isParadoxical_and_shortBursts_le_five_iff.mp ⟨hp, h⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Each of the five paradoxical sequences with at most three bursts has exactly three. -/
theorem shortBursts_eq_three_of_isParadoxical_of_le {n j : ℕ} (hp : IsParadoxical n j)
    (h : shortBursts j n ≤ 3) : shortBursts j n = 3 :=
  shortBursts_eq_three_of_isParadoxical_of_le_five hp (by omega)

/-- No paradoxical sequence has at most two bursts: by `isParadoxical_and_shortBursts_le_five_iff`,
each paradoxical sequence with at most five bursts has exactly three. -/
theorem not_isParadoxical_of_shortBursts_le_two {n j : ℕ} (h : shortBursts j n ≤ 2) :
    ¬ IsParadoxical n j := fun hp =>
  absurd (shortBursts_eq_three_of_isParadoxical_of_le_five hp (by omega)) (by omega)

/-- The coefficient stopping time conjecture for stretches with at most five bursts: if `n > 1`,
`3 ^ q < 2 ^ j` for the `q` odd terms among the first `j` and there are at most five bursts
among them, the trajectory falls below `n` within those `j` steps. Otherwise the `j` steps from
`n` would be paradoxical (or `n = 2`, which falls at once), hence one of the five, and each of
the five falls below its start within 7 steps (9, 18, 19 and 25 after 2, 1, 4 and 2 steps). -/
theorem coefficientStoppingTime_of_shortBursts_le_five {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 5) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  by_contra hc'
  have hc : ∀ i, i ≤ j → n ≤ shortIter i n := fun i hi =>
    Nat.le_of_not_lt (fun h' => hc' ⟨i, hi, h'⟩)
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · have := hc 1 hj1
    rw [show n = 2 by omega] at this
    exact absurd this (by decide)
  obtain ⟨rfl, hn'⟩ := isParadoxical_and_shortBursts_le_five_iff.mp ⟨⟨h3, hlt, hc j le_rfl⟩, h⟩
  rcases hn' with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hc 7 (by omega)) (by decide)
  · exact absurd (hc 2 (by omega)) (by decide)
  · exact absurd (hc 1 (by omega)) (by decide)
  · exact absurd (hc 4 (by omega)) (by decide)
  · exact absurd (hc 2 (by omega)) (by decide)

/-- The coefficient stopping time conjecture for stretches with at most three bursts
(`coefficientStoppingTime_of_shortBursts_le_five`). -/
theorem coefficientStoppingTime_of_shortBursts_le_three {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 3) :
    ∃ i, i ≤ j ∧ shortIter i n < n :=
  coefficientStoppingTime_of_shortBursts_le_five hn hlt (by omega)

end Collatz
