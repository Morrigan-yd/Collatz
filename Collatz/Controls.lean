/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Collatz.Basic

/-!
# Negative controls

Two close relatives of the Collatz map for which the analogous conjecture is false: `5 * n + 1` and
`3 * n - 1` each have a cycle that never meets 1. A proof idea for the Collatz conjecture that
would work just as well for one of these maps cannot be right, so every idea is checked against
them before any work on it.
-/

@[expose] public section

namespace Collatz

/-- The `5 * n + 1` map: an even number is halved, an odd number `n` goes to `5 * n + 1`. -/
def step5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

/-- The `3 * n - 1` map: an even number is halved, an odd number `n` goes to `3 * n - 1`. On the
positive numbers this is the Collatz map on the negative integers, with signs dropped. -/
def stepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `13 → 66 → 33 → 166 → 83 → 416 → 208 → 104 → 52 → 26 → 13` under `5 * n + 1`. -/
theorem step5_cycle : Function.IsPeriodicPt step5 10 13 := by
  decide

/-- Under `5 * n + 1`, the number 13 never reaches 1. -/
theorem step5_never_one (k : ℕ) : step5^[k] 13 ≠ 1 := by
  have h : ∀ r, r < 10 → step5^[r] 13 ≠ 1 := by decide
  rw [← step5_cycle.iterate_mod_apply k]
  exact h _ (Nat.mod_lt _ (by decide))

/-- `5 → 14 → 7 → 20 → 10 → 5` under `3 * n - 1`. -/
theorem stepMinus_cycle : Function.IsPeriodicPt stepMinus 5 5 := by
  decide

/-- Under `3 * n - 1`, the number 5 never reaches 1. -/
theorem stepMinus_never_one (k : ℕ) : stepMinus^[k] 5 ≠ 1 := by
  have h : ∀ r, r < 5 → stepMinus^[r] 5 ≠ 1 := by decide
  rw [← stepMinus_cycle.iterate_mod_apply k]
  exact h _ (Nat.mod_lt _ (by decide))

end Collatz
