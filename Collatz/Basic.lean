/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Defs

/-!
# Basic facts about `step`, `iter` and `ReachesOne`

Core Lean only.
-/

@[expose] public section

namespace Collatz

theorem step_even {n : Nat} (h : n % 2 = 0) : step n = n / 2 := by
  simp [step, h]

theorem step_odd {n : Nat} (h : n % 2 = 1) : step n = 3 * n + 1 := by
  simp [step, h]

theorem step_pos {n : Nat} (h : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

@[simp] theorem iter_zero (n : Nat) : iter 0 n = n := rfl

theorem iter_succ (k n : Nat) : iter (k + 1) n = iter k (step n) := rfl

@[simp] theorem iter_one (n : Nat) : iter 1 n = step n := rfl

theorem iter_add (j k n : Nat) : iter (j + k) n = iter j (iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, iter_succ, ih, iter_succ]

theorem iter_succ' (k n : Nat) : iter (k + 1) n = step (iter k n) := by
  rw [Nat.add_comm, iter_add, iter_one]

theorem iter_pos {n : Nat} (h : 0 < n) (k : Nat) : 0 < iter k n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ih (step_pos h)

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

/-- If some iterate of `n` reaches 1, so does `n`. -/
theorem ReachesOne.of_iter {n k : Nat} (h : ReachesOne (iter k n)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + k, by rw [iter_add, hj]⟩

end Collatz
