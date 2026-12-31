/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Collatz.Cycle

/-!
# The density dichotomy, with its hypothesis named

In 2026 it was claimed, with a formal proof by its author, that every positive number not
divisible by 3 is reached from a positive lower density of starting numbers (L. Mazur,
"Positive lower density of Collatz predecessors"). That statement is
`PredecessorsHavePositiveDensity` below. It is not proved in this repository.

Taking it as a hypothesis, this file proves what follows from it in a few lines: one number that
never reaches 1 forces a positive lower density of such numbers, and one unbounded trajectory
forces a positive lower density of unbounded ones. So "almost every number reaches 1" would
already be the conjecture itself.

The argument: every trajectory passes through a number not divisible by 3 (the value right after
an odd step), and whether a number reaches 1, or has a bounded trajectory, does not change along
its trajectory.
-/

@[expose] public section

namespace Collatz

/-- `S` has positive lower density: from some point on, at least a fixed positive proportion of
the numbers below `N` lie in `S`. -/
def HasPositiveLowerDensity (S : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → δ * N ≤ ((S ∩ Set.Iio N).ncard : ℝ)

/-- Every positive number that is not divisible by 3 is reached from a positive lower density of
starting numbers. -/
def PredecessorsHavePositiveDensity : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → HasPositiveLowerDensity {n | ∃ k, iter k n = a}

theorem HasPositiveLowerDensity.mono {S T : Set ℕ} (hST : S ⊆ T)
    (h : HasPositiveLowerDensity S) : HasPositiveLowerDensity T := by
  obtain ⟨δ, hδ, N₀, hN⟩ := h
  refine ⟨δ, hδ, N₀, fun N hle => le_trans (hN N hle) ?_⟩
  have hfin : (T ∩ Set.Iio N).Finite := (Set.finite_Iio_nat N).subset Set.inter_subset_right
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST) hfin

/-- Every trajectory of a positive number meets an odd number. -/
theorem exists_iter_odd : ∀ n, 0 < n → ∃ j, iter j n % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hs : step n = n / 2 := step_even h
      obtain ⟨j, hj⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨j + 1, by rw [iter_succ, hs]; exact hj⟩
    · exact ⟨0, h⟩

/-- Every trajectory of a positive number meets a positive number that is not divisible by 3:
the value right after an odd step. -/
theorem exists_iter_not_three_dvd {n : ℕ} (hn : 0 < n) :
    ∃ j, 0 < iter j n ∧ iter j n % 3 ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_iter_odd n hn
  refine ⟨j + 1, iter_pos hn _, ?_⟩
  rw [iter_succ', step_odd hj]
  omega

/-- A number that reaches 1 keeps reaching 1 from every later point of its trajectory. -/
theorem ReachesOne.iter {m : ℕ} (h : ReachesOne m) (k : ℕ) : ReachesOne (iter k m) := by
  obtain ⟨t, ht⟩ := h
  rcases Nat.lt_or_ge t k with hlt | hge
  · have e : Collatz.iter k m = Collatz.iter (k - t) 1 := by
      rw [← ht, ← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [e]
    rcases iter_one_mem (k - t) with h1 | h1 | h1
    · exact reachesOne_of_mem (Or.inl h1)
    · exact reachesOne_of_mem (Or.inr (Or.inr h1))
    · exact reachesOne_of_mem (Or.inr (Or.inl h1))
  · exact ⟨t - k, by rw [← iter_add, Nat.sub_add_cancel hge]; exact ht⟩

/-- **Conditional on `PredecessorsHavePositiveDensity`.** If one positive number never reaches 1,
then the numbers that never reach 1 have positive lower density. -/
theorem positiveDensity_of_not_reachesOne (h : PredecessorsHavePositiveDensity) {n : ℕ}
    (hn : 0 < n) (hnot : ¬ ReachesOne n) :
    HasPositiveLowerDensity {m | 0 < m ∧ ¬ ReachesOne m} := by
  obtain ⟨j, hpos, hmod⟩ := exists_iter_not_three_dvd hn
  have ha : ¬ ReachesOne (iter j n) := fun hr => hnot (ReachesOne.of_iter hr)
  refine (h (iter j n) hpos hmod).mono ?_
  rintro m ⟨k, hk⟩
  refine ⟨Nat.pos_of_ne_zero (fun h0 => ?_), fun hm => ha (hk ▸ hm.iter k)⟩
  subst h0
  rw [iter_zero_right] at hk
  omega

/-- **Conditional on `PredecessorsHavePositiveDensity`.** If one trajectory is unbounded, then
the numbers with an unbounded trajectory have positive lower density. -/
theorem positiveDensity_of_unbounded (h : PredecessorsHavePositiveDensity) {n : ℕ}
    (hunb : ∀ B, ∃ k, B < iter k n) :
    HasPositiveLowerDensity {m | ∀ B, ∃ k, B < iter k m} := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      obtain ⟨k, hk⟩ := hunb 0
      rw [iter_zero_right] at hk
      omega
    · exact h0
  obtain ⟨j, hpos, hmod⟩ := exists_iter_not_three_dvd hn
  -- The trajectory from `iter j n` is unbounded too.
  have ha : ∀ B, ∃ k, B < iter k (iter j n) := by
    intro B
    obtain ⟨B₀, hB₀⟩ := exists_bound_lt (fun t => iter t n) j
    obtain ⟨t, ht⟩ := hunb (max B B₀)
    have htj : j ≤ t := by
      by_contra hlt
      have := hB₀ t (by omega)
      have := Nat.le_max_right B B₀
      omega
    refine ⟨t - j, ?_⟩
    rw [← iter_add, Nat.sub_add_cancel htj]
    have := Nat.le_max_left B B₀
    omega
  refine (h (iter j n) hpos hmod).mono ?_
  rintro m ⟨k, hk⟩ B
  obtain ⟨t, ht⟩ := ha B
  exact ⟨t + k, by rw [iter_add, hk]; exact ht⟩

end Collatz
