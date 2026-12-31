/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Basic
public import Numlogic.CollatzUniversalReturn

/-!
# The shortcut map, and what the vendored library proves about it

`Numlogic/` is a port of the Collatz core of smangano/numlogic. It works with the shortcut map,
which takes an odd step and the halving after it as one step (`CollatzDescent.step`), and writes
iteration with the starting value first (`CollatzDescent.iterate n r`). This file translates
between that map and `step`/`iter`:

* `r` shortcut steps are `r + oddCount n r` ordinary steps (`iterate_eq_iter`), of which
  `oddCount n r` are odd and `r` are halvings (`steps_of_shortcut`);
* reaching 1 means the same for both maps (`reachesOne_iff_exists_iterate`).

It then restates one of the vendored results in the terms of `Challenge.lean`:
`conjecture_iff_odd_fraction`.

Core Lean and the vendored library only.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

/-- On an even number, numlogic's shortcut step is one ordinary step. -/
theorem shortcut_step_even {n : Nat} (h : n % 2 = 0) : CollatzDescent.step n = step n := by
  simp [CollatzDescent.step, step, h]

/-- On an odd number, numlogic's shortcut step is two ordinary steps. -/
theorem shortcut_step_odd {n : Nat} (h : n % 2 = 1) : CollatzDescent.step n = step (step n) := by
  have h1 : step n = 3 * n + 1 := step_odd h
  have h2 : (3 * n + 1) % 2 = 0 := by omega
  have h3 : ¬ n % 2 = 0 := by omega
  rw [h1, step_even h2]
  simp [CollatzDescent.step, h3]

/-- `r` shortcut steps are `r + oddCount n r` ordinary steps. -/
theorem iterate_eq_iter (n r : Nat) : iterate n r = iter (r + oddCount n r) n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [CollatzDescent.iterate_succ, CollatzDescent.oddCount_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [shortcut_step_even h, ite_eq_left h]
      show iter (r + oddCount (step n) r) (step n) = iter (r + 1 + (0 + oddCount (step n) r)) n
      have e : r + 1 + (0 + oddCount (step n) r) = (r + oddCount (step n) r) + 1 := by omega
      rw [e, iter_succ]
    · have h3 : ¬ n % 2 = 0 := by omega
      rw [shortcut_step_odd h, ite_eq_right h3]
      have e : r + 1 + (1 + oddCount (step (step n)) r)
          = (r + oddCount (step (step n)) r) + 1 + 1 := by omega
      rw [e, iter_succ, iter_succ]

/-- Along the first `r` shortcut steps, the ordinary map makes `oddCount n r` odd steps and `r`
halvings. -/
theorem steps_of_shortcut (n r : Nat) :
    oddSteps (r + oddCount n r) n = oddCount n r ∧ evenSteps (r + oddCount n r) n = r := by
  induction r generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [CollatzDescent.oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨h1, h2⟩ := ih (step n)
      rw [shortcut_step_even h, ite_eq_left h]
      have e : r + 1 + (0 + oddCount (step n) r) = (r + oddCount (step n) r) + 1 := by omega
      rw [e]
      simp only [oddSteps, evenSteps, ite_eq_left h]
      omega
    · have h3 : ¬ n % 2 = 0 := by omega
      have h4 : step n % 2 = 0 := by rw [step_odd h]; omega
      obtain ⟨h1, h2⟩ := ih (step (step n))
      rw [shortcut_step_odd h, ite_eq_right h3]
      have e : r + 1 + (1 + oddCount (step (step n)) r)
          = (r + oddCount (step (step n)) r) + 1 + 1 := by omega
      rw [e]
      simp only [oddSteps, evenSteps, ite_eq_right h3, ite_eq_left h4]
      omega

/-- The shortcut map makes no more odd steps in its first `evenSteps k n` steps than the ordinary
map makes in its first `k`. -/
theorem oddCount_evenSteps_le (k : Nat) : ∀ n, oddCount n (evenSteps k n) ≤ oddSteps k n := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n
    rcases k with _ | k
    · exact Nat.le_refl 0
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h1 := ih k (by omega) (step n)
        simp only [oddSteps, evenSteps, ite_eq_left h]
        have e : 1 + evenSteps k (step n) = evenSteps k (step n) + 1 := by omega
        rw [e, CollatzDescent.oddCount_succ, shortcut_step_even h, ite_eq_left h]
        omega
      · have h3 : ¬ n % 2 = 0 := by omega
        have h4 : step n % 2 = 0 := by rw [step_odd h]; omega
        simp only [oddSteps, evenSteps, ite_eq_right h3]
        rcases k with _ | k
        · simp [oddSteps, evenSteps]
        · have h1 := ih k (by omega) (step (step n))
          simp only [oddSteps, evenSteps, ite_eq_left h4]
          have e : 0 + (1 + evenSteps k (step (step n))) = evenSteps k (step (step n)) + 1 := by
            omega
          rw [e, CollatzDescent.oddCount_succ, shortcut_step_odd h, ite_eq_right h3]
          omega

/-- If the ordinary trajectory of a positive number reaches 1, so does its shortcut trajectory. -/
theorem exists_iterate_eq_one (k : Nat) : ∀ n, 0 < n → iter k n = 1 → ∃ t, iterate n t = 1 := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n hn h
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rcases k with _ | k
        · have : n = 1 := h
          omega
        · rw [iter_succ] at h
          obtain ⟨t, ht⟩ := ih k (by omega) (step n) (step_pos hn) h
          exact ⟨t + 1, by rw [CollatzDescent.iterate_succ, shortcut_step_even he]; exact ht⟩
      · have hs : step n = 3 * n + 1 := step_odd ho
        rcases k with _ | k
        · have : n = 1 := h
          omega
        · rcases k with _ | k
          · have : step n = 1 := h
            omega
          · rw [iter_succ, iter_succ] at h
            obtain ⟨t, ht⟩ := ih k (by omega) (step (step n)) (step_pos (step_pos hn)) h
            exact ⟨t + 1, by rw [CollatzDescent.iterate_succ, shortcut_step_odd ho]; exact ht⟩
    · have h2 : n = 1 := by omega
      exact ⟨0, by rw [h2]; rfl⟩

/-- Reaching 1 means the same for the ordinary map and for numlogic's shortcut map. -/
theorem reachesOne_iff_exists_iterate {n : Nat} (hn : 0 < n) :
    ReachesOne n ↔ ∃ t, iterate n t = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact exists_iterate_eq_one k n hn hk
  · rintro ⟨t, ht⟩
    exact ⟨t + oddCount n t, by rw [← iterate_eq_iter]; exact ht⟩

/-- The conjecture holds exactly when every number above 1 reaches a moment at which its odd steps
are at most 7/13 of its halvings. From numlogic's `unrestricted_return_iff_collatz`. -/
theorem conjecture_iff_odd_fraction :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ n, 1 < n → ∃ k, 0 < evenSteps k n ∧ 13 * oddSteps k n ≤ 7 * evenSteps k n := by
  have key := CollatzUniversalReturn.unrestricted_return_iff_collatz
  constructor
  · intro h n hn
    have h1 : ∀ m : Nat, 0 < m → ∃ t, iterate m t = 1 :=
      fun m hm => (reachesOne_iff_exists_iterate hm).mp (h m hm)
    obtain ⟨j, hj, hle⟩ := key.mpr h1 n hn
    obtain ⟨e1, e2⟩ := steps_of_shortcut n j
    exact ⟨j + oddCount n j, by rw [e2]; exact hj, by rw [e1, e2]; exact hle⟩
  · intro h n hn
    refine (reachesOne_iff_exists_iterate hn).mpr (key.mp (fun m hm => ?_) n hn)
    obtain ⟨k, hk, hle⟩ := h m hm
    exact ⟨evenSteps k m, hk, Nat.le_trans (Nat.mul_le_mul_left 13 (oddCount_evenSteps_le k m)) hle⟩

end Collatz
