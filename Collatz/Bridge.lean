/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Logic.Function.Iterate
public import Collatz.Basic

/-!
# Bridges to other statements of the conjecture

`Challenge.lean` states the conjecture with its own three-line definitions so that it can be read
without Mathlib. This file proves that the statement agrees with the usual Mathlib forms:

* `iter k n` is Mathlib's `step^[k] n`;
* the conjecture as stated here is equivalent to the statement in Google DeepMind's
  `formal-conjectures` (`FormalConjectures/Wikipedia/CollatzConjecture.lean`, Apache 2.0), whose
  step function `fcStep` below restates.
-/

@[expose] public section

namespace Collatz

theorem iter_eq_iterate (k n : ℕ) : iter k n = step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, Function.iterate_succ_apply]

/-- The step function as `formal-conjectures` writes it (`CollatzConjecture.collatzStep`). -/
def fcStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

theorem fcStep_eq_step : fcStep = step := by
  funext n
  simp [fcStep, step, Nat.even_iff]

/-- The conjecture as stated in `Challenge.lean` is equivalent to the conjecture as stated in
`formal-conjectures` (`CollatzConjecture.collatz_conjecture`). -/
theorem conjecture_iff_formalConjectures :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ n : ℕ, n > 0 → ∃ m, fcStep^[m] n = 1 := by
  simp only [ReachesOne, iter_eq_iterate, fcStep_eq_step, gt_iff_lt]

end Collatz
