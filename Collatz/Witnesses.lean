/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Interval.Set.Nat
public import Collatz.Dichotomy
public import Collatz.LogGap

/-!
# Witnesses for the definitions of the statement lists

A definition that nothing satisfies makes every theorem that assumes it true for no reason, and
a definition that everything satisfies makes every theorem that concludes it say nothing. For
each property defined in the statement lists, this file (or the file where it is noted) has a
theorem showing that something satisfies it, and where it is cheap, one showing that something
does not. `scripts/check_traps.py` requires the first kind for every property and checks both.

Each property, with what satisfies it and what does not:

* `ReachesOne`: `reachesOne_one` (in `Basic`); not `not_reachesOne_zero`.
* `LogGap`: `logGap_nine` (in `Heavy/LogGapNine.lean`); not `not_logGap_one_zero`.
* `HasPositiveLowerDensity`: `hasPositiveLowerDensity_univ`; not
  `not_hasPositiveLowerDensity_empty`.
* `HasDensityOne`: `hasDensityOne_univ`; not `not_hasDensityOne_even` (both in `TerrasDensity`).
* `IsMCycle`: `isMCycle_one_one` (in `Heavy/MCycles.lean`).
* `IsParadoxical`: `isParadoxical_seven_eight`, and the two that attain the bounds of the census;
  not `not_isParadoxical_seven_seven`.
* `EntropyBound`: `entropyBound_zero_one_two`; not `not_entropyBound_zero_three_two`, and
  `not_entropyBound_one_one` for every constant.
* `IsMuHit`: `isMuHit_one_57121`; not `not_isMuHit_one_one` (both in `OneEven`).

Nothing elementary satisfies `LogGap`: any instance of it is a theorem about how well
`log 3 / log 2` can be approximated. So its witness is in the `Heavy` library, with the results
it comes from.

`LowerBoundHypothesis` is Rozier's open hypothesis, a proposition without arguments, so it has no
witness here (no proof of it is known); `not_forall_entropyBound_zero` shows that it fails with
the constant `C = 0`, and `not_entropyBound_one_one` that the exception `n = j = 1` in it is
needed whatever the constant.
-/

@[expose] public section

namespace Collatz

/-- Zero never reaches 1: it is a fixed point of the map. -/
theorem not_reachesOne_zero : ¬ ReachesOne 0 := by
  rintro ⟨k, hk⟩
  rw [iter_zero_right] at hk
  omega

/-- The set of all numbers has positive lower density. -/
theorem hasPositiveLowerDensity_univ : HasPositiveLowerDensity Set.univ := by
  refine ⟨1, one_pos, 0, fun N _ => ?_⟩
  rw [Set.univ_inter, Set.ncard_Iio_nat]
  simp

/-- The empty set does not have positive lower density. -/
theorem not_hasPositiveLowerDensity_empty : ¬ HasPositiveLowerDensity ∅ := by
  rintro ⟨δ, hδ, N₀, h⟩
  have h1 := h (N₀ + 1) (by omega)
  rw [Set.empty_inter, Set.ncard_empty] at h1
  have h2 : (0 : ℝ) < δ * ((N₀ + 1 : ℕ) : ℝ) := by positivity
  have h3 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  linarith

/-- The gap hypothesis is not true of every pair of constants: it fails for `c = 1`, `μ = 0`,
because `2 * log 2 - log 3 = log (4 / 3)` is less than 1. -/
theorem not_logGap_one_zero : ¬ LogGap 1 0 := by
  intro h
  have h1 := h 1 2 (by norm_num) (by norm_num)
  have h2 : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  norm_num at h1
  linarith

/-- The first paradoxical sequence: `7, 11, 17, 26, 13, 20, 10, 5, 8`. Five of its eight steps
are odd, `3 ^ 5 = 243 < 256 = 2 ^ 8`, and it ends at 8, above 7. -/
theorem isParadoxical_seven_eight : IsParadoxical 7 8 := by
  unfold IsParadoxical
  decide +kernel

/-- One step earlier the same sequence is at 5, below 7. -/
theorem not_isParadoxical_seven_seven : ¬ IsParadoxical 7 7 := by
  unfold IsParadoxical
  decide +kernel

/-- The largest known starting number of a paradoxical sequence. -/
theorem isParadoxical_4614 : IsParadoxical 4614 73 := by
  unfold IsParadoxical
  decide +kernel

/-- A paradoxical sequence of the greatest known length. -/
theorem isParadoxical_3567 : IsParadoxical 3567 92 := by
  unfold IsParadoxical
  decide +kernel

/-- The same sequence has 25 bursts, the most that any paradoxical sequence starting at a number
up to `10 ^ 4` has (`shortBursts_le_of_isParadoxical_of_le`). -/
theorem shortBursts_3567 : shortBursts 92 3567 = 25 := by
  decide +kernel

/-- From `n = 1` the first two shortcut terms are `1, 2`: one odd term out of two, where Rozier's
bound is attained with `C = 0` (`2 ^ 2 * 1 * 1 = 1 * 1 * 2 ^ 2`). -/
theorem entropyBound_zero_one_two : EntropyBound 0 1 2 := by
  unfold EntropyBound
  decide +kernel

/-- From `n = 3` the first two shortcut terms are `3, 5`, both odd, and Rozier's bound with
`C = 0` would need `3 ≥ 4`. -/
theorem not_entropyBound_zero_three_two : ¬ EntropyBound 0 3 2 := by
  unfold EntropyBound
  decide +kernel

/-- For `n = j = 1` the bound fails whatever the constant `C`: it would need `1 ≥ 2`, since
`1 ^ C = 1`. This is why Rozier's hypothesis leaves that pair out. -/
theorem not_entropyBound_one_one (C : Nat) : ¬ EntropyBound C 1 1 := by
  unfold EntropyBound
  rw [Nat.one_pow]
  decide +kernel

/-- Rozier's hypothesis fails with the constant `C = 0`. -/
theorem not_forall_entropyBound_zero :
    ¬ ∀ n j, 0 < n → 0 < j → ¬ (n = 1 ∧ j = 1) → EntropyBound 0 n j :=
  fun h => not_entropyBound_zero_three_two (h 3 2 (by decide) (by decide) (by decide))

end Collatz
