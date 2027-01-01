/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.LowerBoundDelay
public import Collatz.ParadoxFiniteSet

/-!
# The lower bound hypothesis leaves finitely many paradoxical sequences

`isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` (`Collatz/LowerBoundDelay.lean`) with
the gap hypothesis supplied by `logGap_nine`: under Rozier's lower bound hypothesis alone, the
lengths of the paradoxical sequences are bounded (`isParadoxical_bounded_of_lowerBoundHypothesis`),
so there are only finitely many of them (`finite_isParadoxical_of_lowerBoundHypothesis`).
-/

@[expose] public section

namespace Collatz

/-- Under Rozier's lower bound hypothesis, the lengths of the paradoxical sequences are
bounded. -/
theorem isParadoxical_bounded_of_lowerBoundHypothesis (hL : LowerBoundHypothesis) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B :=
  isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis (Real.log_pos (by norm_num))
    (by norm_num) logGap_nine hL

/-- Under Rozier's lower bound hypothesis, there are only finitely many paradoxical
sequences. -/
theorem finite_isParadoxical_of_lowerBoundHypothesis (hL : LowerBoundHypothesis) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite :=
  finite_isParadoxical_iff.mpr (isParadoxical_bounded_of_lowerBoundHypothesis hL)

end Collatz
