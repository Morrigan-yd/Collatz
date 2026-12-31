/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Collatz.Basic

/-!
# The two halves of the conjecture

The Collatz conjecture holds if and only if no trajectory is unbounded (`NoDivergence`) and the
only cycle of positive numbers is `1 → 4 → 2 → 1` (`NoNontrivialCycle`). A bounded trajectory
repeats a value by the pigeonhole principle, so it runs into a cycle.
-/

@[expose] public section

namespace Collatz

theorem iter_zero_right (k : Nat) : iter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The trajectory of 1 stays on `1 → 4 → 2 → 1`. -/
theorem iter_one_mem (k : Nat) : iter k 1 = 1 ∨ iter k 1 = 4 ∨ iter k 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iter_succ']
    rcases ih with h | h | h <;> rw [h] <;> decide

theorem reachesOne_of_mem {m : Nat} (h : m = 1 ∨ m = 2 ∨ m = 4) : ReachesOne m := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- A number on a cycle of length `k` returns to itself after every multiple of `k` steps. -/
theorem iter_mul_of_iter_eq {n k : Nat} (h : iter k n = n) (t : Nat) : iter (k * t) n = n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show iter (k * t + k) n = n
    rw [iter_add, h, ih]

/-- Finitely many values of a sequence have a common bound. -/
theorem exists_bound_lt (f : Nat → Nat) : ∀ m, ∃ B, ∀ k, k < m → f k ≤ B
  | 0 => ⟨0, fun k hk => by omega⟩
  | m + 1 => by
    obtain ⟨B, hB⟩ := exists_bound_lt f m
    refine ⟨max B (f m), fun k hk => ?_⟩
    rcases Nat.lt_or_ge k m with h | h
    · exact Nat.le_trans (hB k h) (Nat.le_max_left _ _)
    · have h2 : k = m := by omega
      subst h2
      exact Nat.le_max_right _ _

theorem noDivergence_of_conjecture (h : ∀ n, 0 < n → ReachesOne n) : NoDivergence := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun k => Nat.le_of_eq (iter_zero_right k)⟩
  · obtain ⟨k0, hk0⟩ := h n hn
    obtain ⟨B, hB⟩ := exists_bound_lt (fun j => iter j n) k0
    refine ⟨max B 4, fun k => ?_⟩
    rcases Nat.lt_or_ge k k0 with hk | hk
    · exact Nat.le_trans (hB k hk) (Nat.le_max_left _ _)
    · have h1 : iter k n = iter (k - k0) 1 := by
        rw [← hk0, ← iter_add, Nat.sub_add_cancel hk]
      have h2 : iter (k - k0) 1 ≤ 4 := by
        rcases iter_one_mem (k - k0) with h | h | h <;> omega
      rw [h1]
      exact Nat.le_trans h2 (Nat.le_max_right _ _)

/-- A number on a cycle that reaches 1 is 1, 2 or 4. -/
theorem mem_of_iter_eq_of_reachesOne {n k : Nat} (hk : 0 < k) (hcyc : iter k n = n)
    (h : ReachesOne n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj⟩ := h
  have hle : j ≤ k * j := Nat.le_mul_of_pos_left j hk
  have h1 : iter (k * j) n = iter (k * j - j) 1 := by
    rw [← hj, ← iter_add, Nat.sub_add_cancel hle]
  rw [iter_mul_of_iter_eq hcyc j] at h1
  rcases iter_one_mem (k * j - j) with h | h | h <;> omega

theorem noNontrivialCycle_of_conjecture (h : ∀ n, 0 < n → ReachesOne n) :
    NoNontrivialCycle :=
  fun n _ hn hk hcyc => mem_of_iter_eq_of_reachesOne hk hcyc (h n hn)

theorem conjecture_of_noDivergence_of_noNontrivialCycle (hB : NoDivergence)
    (hC : NoNontrivialCycle) : ∀ n, 0 < n → ReachesOne n := by
  intro n hn
  obtain ⟨B, hB⟩ := hB n
  -- Two equal values among the first `B + 2` terms give a cycle.
  have key : ∀ a b : Nat, a < b → iter a n = iter b n → ReachesOne n := by
    intro a b hab h
    have hper : iter (b - a) (iter a n) = iter a n := by
      rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hab)]
      exact h.symm
    exact ReachesOne.of_iter (reachesOne_of_mem (hC _ _ (iter_pos hn a) (by omega) hper))
  let f : Fin (B + 2) → Fin (B + 1) := fun i => ⟨iter i n, Nat.lt_succ_of_le (hB i)⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval : iter i n = iter j n := congrArg Fin.val hf
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact key i j h hval
  · exact key j i h hval.symm

/-- The Collatz conjecture is equivalent to its two halves together: no trajectory is unbounded,
and `1 → 4 → 2 → 1` is the only cycle of positive numbers. -/
theorem conjecture_iff_noDivergence_and_noNontrivialCycle :
    (∀ n, 0 < n → ReachesOne n) ↔ NoDivergence ∧ NoNontrivialCycle :=
  ⟨fun h => ⟨noDivergence_of_conjecture h, noNontrivialCycle_of_conjecture h⟩,
    fun h => conjecture_of_noDivergence_of_noNontrivialCycle h.1 h.2⟩

end Collatz
