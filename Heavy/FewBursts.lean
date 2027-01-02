/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsRuns

/-!
# The paradoxical sequences with at most six bursts

`isParadoxical_and_shortBursts_le_six_iff`: a paradoxical sequence has at most six bursts
exactly when it is one of the five sequences of 8 steps from 7, 9, 18, 19 and 25, or one of the
four sequences of 27 steps from 432, 440, 864 and 880.

A sequence of 33,370 steps or more with at most six bursts is not paradoxical by
`isParadoxical_length_of_shortBursts_le` and `FewBursts.poly_lt`. Up to 33,369 steps the chain
inequality (`BurstsChain.two_pow_shortOdd_le_of_min`) and the certificates of
`Heavy/FewBurstsRuns.lean` leave only least terms `m ≤ 637`, except at five lengths, where, for
the largest `q` with `3 ^ q < 2 ^ j`, the search over the runs of the window
(`Heavy/FewBurstsSearch.lean`, on the facts of `Heavy/FewBurstsBudget.lean`) excludes the larger
least terms that the chain inequality leaves; the tail check bounds the start by 19,682, and the
census finds the nine (`FewBursts.listedSix_of_shortBursts_le`).

Corollaries: each of the nine has exactly three or exactly six bursts
(`shortBursts_eq_three_or_six_of_isParadoxical_of_le_six`); the list of the five of 8 steps for
at most five, four and three bursts (`isParadoxical_and_shortBursts_le_five_iff` was the
statement of the third list before, and `isParadoxical_and_shortBursts_le_three_iff` before
that), none has one, two, four or five (`not_isParadoxical_of_shortBursts_le_two`), and the
coefficient stopping time conjecture for stretches with at most six bursts
(`coefficientStoppingTime_of_shortBursts_le_six`). Six cannot be replaced by seven: the 27 steps
from 164 are paradoxical with exactly seven bursts (`isParadoxical_164_27`).
-/

@[expose] public section

namespace Collatz

/-- A paradoxical sequence has at most six bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25, or one of the four sequences of 27 steps from 432, 440, 864
and 880. -/
theorem isParadoxical_and_shortBursts_le_six_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 6 ↔
      (j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25)) ∨
      (j = 27 ∧ (n = 432 ∨ n = 440 ∨ n = 864 ∨ n = 880)) := by
  constructor
  · rintro ⟨hp, h⟩
    simpa [FewBursts.listedSix, FewBursts.listed, or_assoc] using
      FewBursts.listedSix_of_shortBursts_le hp h
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rcases h with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by unfold IsParadoxical; decide, by decide⟩
    · rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by unfold IsParadoxical; decide, by decide⟩

/-- Each of the nine paradoxical sequences with at most six bursts has exactly three (the five
of 8 steps) or exactly six (the four of 27 steps). -/
theorem shortBursts_eq_three_or_six_of_isParadoxical_of_le_six {n j : ℕ} (hp : IsParadoxical n j)
    (h : shortBursts j n ≤ 6) : shortBursts j n = 3 ∨ shortBursts j n = 6 := by
  rcases isParadoxical_and_shortBursts_le_six_iff.mp ⟨hp, h⟩ with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · left
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  · right
    rcases hn with rfl | rfl | rfl | rfl <;> decide

/-- Six bursts cannot be replaced by seven in `isParadoxical_and_shortBursts_le_six_iff`: the 27
steps from 164 form a paradoxical sequence with exactly seven bursts. -/
theorem isParadoxical_164_27 : IsParadoxical 164 27 ∧ shortBursts 27 164 = 7 :=
  ⟨by unfold IsParadoxical; decide, by decide⟩

/-- The 27 steps from 432, one of the four sequences of 27 steps in
`isParadoxical_and_shortBursts_le_six_iff`, form a paradoxical sequence with exactly six bursts;
so five cannot be replaced by six in `isParadoxical_and_shortBursts_le_five_iff`. -/
theorem isParadoxical_432_27 : IsParadoxical 432 27 ∧ shortBursts 27 432 = 6 :=
  ⟨by unfold IsParadoxical; decide, by decide⟩

/-- A paradoxical sequence has at most five bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25 (the statement of the third list before the six-burst one
replaced it): the four sequences of 27 steps of `isParadoxical_and_shortBursts_le_six_iff` have
six bursts. -/
theorem isParadoxical_and_shortBursts_le_five_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 5 ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) := by
  constructor
  · rintro ⟨hp, h⟩
    rcases isParadoxical_and_shortBursts_le_six_iff.mp ⟨hp, by omega⟩ with h8 | ⟨rfl, h27⟩
    · exact h8
    · have : shortBursts 27 n = 6 := by rcases h27 with rfl | rfl | rfl | rfl <;> decide
      omega
  · intro h
    refine ⟨(isParadoxical_and_shortBursts_le_six_iff.mpr (Or.inl h)).1, ?_⟩
    obtain ⟨rfl, h⟩ := h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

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

/-- The coefficient stopping time conjecture for stretches with at most six bursts: if `n > 1`,
`3 ^ q < 2 ^ j` for the `q` odd terms among the first `j` and there are at most six bursts
among them, the trajectory falls below `n` within those `j` steps. Otherwise the `j` steps from
`n` would be paradoxical (or `n = 2`, which falls at once), hence one of the nine, and each of
the nine falls below its start within 7 steps (9, 18, 19 and 25 after 2, 1, 4 and 2 steps, and
the four of 27 steps, from even numbers, after one). -/
theorem coefficientStoppingTime_of_shortBursts_le_six {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 6) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  by_contra hc'
  have hc : ∀ i, i ≤ j → n ≤ shortIter i n := fun i hi =>
    Nat.le_of_not_lt (fun h' => hc' ⟨i, hi, h'⟩)
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · have := hc 1 hj1
    rw [show n = 2 by omega] at this
    exact absurd this (by decide)
  rcases isParadoxical_and_shortBursts_le_six_iff.mp ⟨⟨h3, hlt, hc j le_rfl⟩, h⟩ with
    ⟨rfl, hn'⟩ | ⟨rfl, hn'⟩
  · rcases hn' with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hc 7 (by omega)) (by decide)
    · exact absurd (hc 2 (by omega)) (by decide)
    · exact absurd (hc 1 (by omega)) (by decide)
    · exact absurd (hc 4 (by omega)) (by decide)
    · exact absurd (hc 2 (by omega)) (by decide)
  · rcases hn' with rfl | rfl | rfl | rfl <;> exact absurd (hc 1 (by omega)) (by decide)

/-- The coefficient stopping time conjecture for stretches with at most five bursts
(`coefficientStoppingTime_of_shortBursts_le_six`). -/
theorem coefficientStoppingTime_of_shortBursts_le_five {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 5) :
    ∃ i, i ≤ j ∧ shortIter i n < n :=
  coefficientStoppingTime_of_shortBursts_le_six hn hlt (by omega)

/-- The coefficient stopping time conjecture for stretches with at most three bursts
(`coefficientStoppingTime_of_shortBursts_le_six`). -/
theorem coefficientStoppingTime_of_shortBursts_le_three {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 3) :
    ∃ i, i ≤ j ∧ shortIter i n < n :=
  coefficientStoppingTime_of_shortBursts_le_six hn hlt (by omega)

end Collatz
