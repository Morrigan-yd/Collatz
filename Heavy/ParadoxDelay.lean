/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.ParadoxDelay
public import Collatz.ParadoxFiniteSet

/-!
# A logarithmic bound on the delay leaves finitely many paradoxical sequences

`isParadoxical_bounded_of_logGap_of_delay` (`Collatz/ParadoxDelay.lean`) with the gap hypothesis
supplied by `logGap_nine`: under Rozier and Terracol's Conjecture 6.2 alone, the lengths of the
paradoxical sequences are bounded (`isParadoxical_bounded_of_delay`), so there are only finitely
many of them (`finite_isParadoxical_of_delay`).
-/

@[expose] public section

namespace Collatz

/-- If every `n ≥ 2` reaches 1 within `α * log n` shortcut steps, the lengths of the paradoxical
sequences are bounded. -/
theorem isParadoxical_bounded_of_delay {α : ℝ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B :=
  isParadoxical_bounded_of_logGap_of_delay (Real.log_pos (by norm_num)) (by norm_num)
    logGap_nine hd

/-- If every `n ≥ 2` reaches 1 within `α * log n` shortcut steps, there are only finitely many
paradoxical sequences. -/
theorem finite_isParadoxical_of_delay {α : ℝ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite :=
  finite_isParadoxical_iff.mpr (isParadoxical_bounded_of_delay hd)

end Collatz
