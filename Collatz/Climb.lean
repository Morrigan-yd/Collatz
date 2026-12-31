/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Basic

/-!
# Trajectories that climb

The number `2 ^ k * m - 1` reaches `3 ^ k * m - 1` after `2 * k` steps. So there is no bound on how
far a trajectory rises above its starting point, which is why the problem is not settled by a
simple size argument.

Core Lean only.
-/

@[expose] public section

namespace Collatz

/-- Two steps from an odd number `2 * a - 1`: up to `6 * a - 2`, then down to `3 * a - 1`. -/
theorem iter_two_two_mul_sub_one {a : Nat} (ha : 0 < a) : iter 2 (2 * a - 1) = 3 * a - 1 := by
  have h1 : step (2 * a - 1) = 6 * a - 2 := by
    rw [step_odd (by omega)]
    omega
  have h2 : step (6 * a - 2) = 3 * a - 1 := by
    rw [step_even (by omega)]
    omega
  show step (step (2 * a - 1)) = 3 * a - 1
  rw [h1, h2]

/-- `2 ^ k * m - 1` reaches `3 ^ k * m - 1` after `2 * k` steps. -/
theorem iter_two_pow_mul_sub_one (k m : Nat) (hm : 0 < m) :
    iter (2 * k) (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have ha : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) hm
    have e1 : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m) - 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have e3 : 3 * (2 ^ k * m) = 2 ^ k * (3 * m) := Nat.mul_left_comm 3 (2 ^ k) m
    have e4 : 3 ^ k * (3 * m) = 3 ^ (k + 1) * m := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1, e2, iter_add, iter_two_two_mul_sub_one ha, e3, ih (3 * m) (by omega), e4]

end Collatz
