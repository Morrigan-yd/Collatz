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

| Property | Satisfied by | Not satisfied by |
|---|---|---|
| `ReachesOne` | `reachesOne_one` (in `Basic`) | `not_reachesOne_zero` |
| `LogGap` | `logGap_pade` (in `Heavy/MCycles.lean`) | `not_logGap_one_zero` |
| `HasPositiveLowerDensity` | `hasPositiveLowerDensity_univ` | `not_hasPositiveLowerDensity_empty` |
| `IsMCycle` | `isMCycle_one_one` (in `Heavy/MCycles.lean`) | |
| `IsParadoxical` | `isParadoxical_seven_eight`, and the two that attain the bounds of the census | `not_isParadoxical_seven_seven` |

Nothing elementary satisfies `LogGap`: any instance of it is a theorem about how well `log 3 / log 2`
can be approximated. So its witness is in the `Heavy` library, with the results it comes from.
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

end Collatz
