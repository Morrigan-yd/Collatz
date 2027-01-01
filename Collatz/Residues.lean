/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Basic

/-!
# Residue classes that a trajectory must visit

Yolcu, Aaronson and Heule (2023, Section 4.5) ask, for a power of two `m` and a class `r` modulo
`m`, whether every trajectory that never reaches 1 must contain a number `≡ r (mod m)`. Here that
is stated the other way round: a trajectory of a positive number that avoids the class reaches 1.
Their Theorem 4.9 answers it for every class modulo 4 and their Theorem 4.10 for the classes
2, 3, 4 and 6 modulo 8; both are proved in this file, and so are the two pairs of classes modulo
8 that they say they proved without giving the proof, 1 and 5 (which is the class 1 modulo 4)
and 1 and 7. The classes 1, 5 and 7 modulo 8 and the pair 5 and 7 are open (their Conjectures
4.11 to 4.14).

## The method

The transition graph of `step` modulo 8 says which classes can follow which:

| class of `x` | `step x`  | class of `step x` |
|--------------|-----------|-------------------|
| 0            | `x / 2`   | 0 or 4            |
| 1            | `3x + 1`  | 4                 |
| 2            | `x / 2`   | 1 or 5            |
| 3            | `3x + 1`  | 2                 |
| 4            | `x / 2`   | 2 or 6            |
| 5            | `3x + 1`  | 0                 |
| 6            | `x / 2`   | 3 or 7            |
| 7            | `3x + 1`  | 6                 |

A trajectory that avoids a class walks in this graph with that class's node removed. Each
remaining walk is handled in one of two ways.

* **It descends within a few steps.** An even `x > 0` is followed by `x / 2 < x`. An odd
  `x ≡ 1 (mod 4)` above 1 is followed by `3x + 1`, `(3x + 1) / 2` and `(3x + 1) / 4 < x`
  (`iter_three_lt`).
* **It is impossible by divisibility.** Two walks can go on for a long time without descending,
  and neither can go on forever.
  - The *climbing run* `7 → 6 → 7 → 6 → …`: an odd `x ≡ 3 (mod 4)` is followed two steps later
    by the odd number `(3x + 1) / 2`, and `x + 1` becomes `3 (x + 1) / 2`. If all the odd terms
    stayed `≡ 3 (mod 4)`, `x + 1` would be divisible by every power of 2. So the run ends, and
    the only way out of it is `3 → 2 → (1 or 5)`: some later term is `≡ 3 (mod 8)`
    (`exists_iter_mod_eight_eq_three`), and two steps after that term the trajectory is at an
    odd number `≡ 1 (mod 4)` (`climb_exit`).
  - The *halving run* `0 → 0 → …`: a positive multiple of 8 is halved until it is `≡ 4 (mod 8)`
    (`exists_iter_mod_eight_eq_four`).

The bookkeeping is a strong induction along the trajectory, `reachesOne_of_descends`: if a
property passes from each number to the next term of its trajectory, and every number above 1
that has it is followed by a smaller number, then every positive number that has it reaches 1.
The property used is "the trajectory avoids the class", which passes along the trajectory by
`avoids_step`. For each class it remains to show, for a term `x > 1` of an avoiding trajectory,
either a descent of `x` or a contradiction with the avoidance; `reachesOne_of_avoids_three_mod_four`
is the model. A walk that neither descends quickly nor is impossible can still be handled if it
can only occur at the start of the trajectory: for the class 6 modulo 8 the class 3 can only be
entered from 6, so from the second term on the trajectory avoids 3 modulo 4, and the case for 3
modulo 4 applies to it (`mod_eight_eq_six_of_step_mod_four_eq_three`).

Core Lean only.
-/

@[expose] public section

namespace Collatz

/-! ### Single steps -/

theorem step_lt {x : Nat} (hx : 0 < x) (h : x % 2 = 0) : step x < x := by
  rw [step_even h]
  omega

/-- The next term of the trajectory of `x` modulo 8 is determined by `x` modulo 16; the classes
listed here are the edges of the transition graph in the head of the file. -/
theorem step_mod_eight (x : Nat) :
    (x % 8 = 0 → step x % 8 = 0 ∨ step x % 8 = 4) ∧
    (x % 8 = 1 → step x % 8 = 4) ∧
    (x % 8 = 2 → step x % 8 = 1 ∨ step x % 8 = 5) ∧
    (x % 8 = 3 → step x % 8 = 2) ∧
    (x % 8 = 4 → step x % 8 = 2 ∨ step x % 8 = 6) ∧
    (x % 8 = 5 → step x % 8 = 0) ∧
    (x % 8 = 6 → step x % 8 = 3 ∨ step x % 8 = 7) ∧
    (x % 8 = 7 → step x % 8 = 6) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [step_even h]
    omega
  · rw [step_odd h]
    omega

/-- Only a number `≡ 6 (mod 8)` is followed by a number `≡ 3 (mod 4)`. -/
theorem mod_eight_eq_six_of_step_mod_four_eq_three {x : Nat} (h : step x % 4 = 3) :
    x % 8 = 6 := by
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
  · rw [step_even h2] at h
    omega
  · rw [step_odd h2] at h
    omega

/-- Three steps from an odd `x ≡ 1 (mod 4)`: `3x + 1`, then `(3x + 1) / 2`, then `(3x + 1) / 4`. -/
theorem iter_three_of_mod_four_eq_one {x : Nat} (h : x % 4 = 1) :
    iter 3 x = (3 * x + 1) / 4 := by
  have h1 : step x = 3 * x + 1 := step_odd (by omega)
  have h2 : step (3 * x + 1) = (3 * x + 1) / 2 := step_even (by omega)
  have h3 : step ((3 * x + 1) / 2) = (3 * x + 1) / 2 / 2 := step_even (by omega)
  show step (step (step x)) = (3 * x + 1) / 4
  rw [h1, h2, h3]
  omega

/-- An odd `x ≡ 1 (mod 4)` above 1 is below itself after three steps. -/
theorem iter_three_lt {x : Nat} (h : x % 4 = 1) (h1 : 1 < x) : iter 3 x < x := by
  rw [iter_three_of_mod_four_eq_one h]
  omega

/-- Two steps from an odd `x`: `3x + 1`, then `(3x + 1) / 2`. -/
theorem iter_two_of_odd {x : Nat} (h : x % 2 = 1) : iter 2 x = (3 * x + 1) / 2 := by
  have h2 : step (3 * x + 1) = (3 * x + 1) / 2 := step_even (by omega)
  show step (step x) = (3 * x + 1) / 2
  rw [step_odd h, h2]

/-! ### Two runs that cannot go on forever -/

/-- The climbing run, with a bound: an odd `x ≡ 3 (mod 4)` such that `2 ^ (i + 2)` does not
divide `x + 1` has a term `≡ 3 (mod 8)` in its trajectory. Each pass through `7 → 6` replaces
`x` by `(3x + 1) / 2` and `x + 1` by `3 (x + 1) / 2`, which has one factor 2 fewer. -/
theorem exists_iter_mod_eight_eq_three_aux (i : Nat) :
    ∀ x, x % 4 = 3 → ¬ 2 ^ (i + 2) ∣ x + 1 → ∃ j, iter j x % 8 = 3 := by
  induction i with
  | zero =>
    intro x hx hd
    have h4 : (x + 1) % 4 = 0 := by omega
    exact absurd (Nat.dvd_of_mod_eq_zero h4) hd
  | succ i ih =>
    intro x hx hd
    by_cases h8 : x % 8 = 3
    · exact ⟨0, h8⟩
    · have hy : iter 2 x = (3 * x + 1) / 2 := iter_two_of_odd (by omega)
      have hy4 : iter 2 x % 4 = 3 := by rw [hy]; omega
      have hyd : ¬ 2 ^ (i + 2) ∣ iter 2 x + 1 := by
        intro hdy
        have e : iter 2 x + 1 = 3 * ((x + 1) / 2) := by rw [hy]; omega
        rw [e] at hdy
        have hc : Nat.Coprime (2 ^ (i + 2)) 3 := Nat.Coprime.pow_left _ (by decide)
        have h2 : 2 ^ (i + 2) ∣ (x + 1) / 2 := hc.dvd_of_dvd_mul_left hdy
        have h3 : 2 * 2 ^ (i + 2) ∣ 2 * ((x + 1) / 2) := Nat.mul_dvd_mul_left 2 h2
        have e1 : 2 * 2 ^ (i + 2) = 2 ^ (i + 1 + 2) := by
          have e : 2 ^ (i + 1 + 2) = 2 ^ (i + 2) * 2 := Nat.pow_succ 2 (i + 2)
          rw [e, Nat.mul_comm]
        have e2 : 2 * ((x + 1) / 2) = x + 1 := by omega
        rw [e1, e2] at h3
        exact hd h3
      obtain ⟨j, hj⟩ := ih (iter 2 x) hy4 hyd
      exact ⟨j + 2, by rw [iter_add]; exact hj⟩

/-- **The climbing run ends.** An odd `x ≡ 3 (mod 4)` has a term `≡ 3 (mod 8)` in its
trajectory. -/
theorem exists_iter_mod_eight_eq_three {x : Nat} (hx : x % 4 = 3) : ∃ j, iter j x % 8 = 3 :=
  exists_iter_mod_eight_eq_three_aux x x hx fun hd => by
    have h1 := Nat.le_of_dvd (by omega) hd
    have h2 : x + 2 < 2 ^ (x + 2) := Nat.lt_two_pow_self
    omega

/-- The way out of the climbing run: a term `≡ 3 (mod 8)` is followed by a term `≡ 2 (mod 8)`,
and that by an odd term `≡ 1 (mod 4)`. -/
theorem climb_exit {y : Nat} (hy : y % 8 = 3) : step y % 8 = 2 ∧ iter 2 y % 4 = 1 := by
  refine ⟨(step_mod_eight y).2.2.2.1 hy, ?_⟩
  rw [iter_two_of_odd (by omega)]
  omega

/-- **The halving run ends.** A positive multiple of 8 has a term `≡ 4 (mod 8)` in its
trajectory. -/
theorem exists_iter_mod_eight_eq_four {x : Nat} (hx : 0 < x) (h : x % 8 = 0) :
    ∃ j, iter j x % 8 = 4 := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    have hs : step x = x / 2 := step_even (by omega)
    by_cases h4 : x / 2 % 8 = 4
    · exact ⟨1, by rw [iter_one, hs]; exact h4⟩
    · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega) (by omega)
      exact ⟨j + 1, by rw [iter_succ, hs]; exact hj⟩

/-! ### Induction along a trajectory -/

/-- A trajectory that avoids a class avoids it from its second term on. -/
theorem avoids_step {m r x : Nat} (h : ∀ k, iter k x % m ≠ r) : ∀ k, iter k (step x) % m ≠ r :=
  fun k => h (k + 1)

/-- A trajectory that avoids a class avoids it from any term on. -/
theorem avoids_iter {m r x : Nat} (h : ∀ k, iter k x % m ≠ r) (j : Nat) :
    ∀ k, iter k (iter j x) % m ≠ r :=
  fun k => by rw [← iter_add]; exact h (k + j)

/-- Strong induction along a trajectory. If a property passes from each number to the next term
of its trajectory, and every number above 1 that has it is followed, some steps later, by a
smaller number, then every positive number that has it reaches 1. -/
theorem reachesOne_of_descends (P : Nat → Prop) (hstep : ∀ x, P x → P (step x))
    (hdesc : ∀ x, P x → 1 < x → ∃ j, iter j x < x) : ∀ n, 0 < n → P n → ReachesOne n := by
  have hiter : ∀ j x, P x → P (iter j x) := by
    intro j
    induction j with
    | zero => intro x hx; exact hx
    | succ j ih => intro x hx; exact ih (step x) (hstep x hx)
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn hP
    by_cases h1 : n = 1
    · subst h1
      exact reachesOne_one
    · obtain ⟨j, hj⟩ := hdesc n hP (by omega)
      exact ReachesOne.of_iter (ih _ hj (iter_pos hn j) (hiter j n hP))

/-! ### Modulo 4 -/

/-- A trajectory that avoids the class 3 modulo 4 reaches 1: every odd term above 1 is
`≡ 1 (mod 4)` and is below itself three steps later, and every even term is halved. -/
theorem reachesOne_of_avoids_three_mod_four (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 4 ≠ 3) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 4 ≠ 3) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · have h3 := hx 0
    simp only [iter_zero] at h3
    exact ⟨3, iter_three_lt (by omega) h1⟩

/-- No trajectory of a positive number avoids the class 1 modulo 4: an odd term `≡ 3 (mod 4)`
starts a climbing run, which ends in an odd term `≡ 1 (mod 4)`. Stated in the form of the
others. -/
theorem reachesOne_of_avoids_one_mod_four (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 4 ≠ 1) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 4 ≠ 1) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · have h3 := hx 0
    simp only [iter_zero] at h3
    obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_three (x := x) (by omega)
    have h4 := (climb_exit hj).2
    rw [← iter_add] at h4
    exact absurd h4 (hx (2 + j))

/-- No trajectory of a positive number avoids the class 0 modulo 4: an odd term `≡ 1 (mod 4)`
is followed by `3x + 1 ≡ 0 (mod 4)`, and an odd term `≡ 3 (mod 4)` starts a climbing run, which
ends in an odd term `≡ 1 (mod 4)`. -/
theorem reachesOne_of_avoids_zero_mod_four (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 4 ≠ 0) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 4 ≠ 0) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · -- An odd term `≡ 1 (mod 4)` is impossible: it is followed by `3x + 1 ≡ 0 (mod 4)`.
    have one : ∀ y, y % 4 = 1 → step y % 4 = 0 := fun y hy => by
      rw [step_odd (by omega)]
      omega
    have h3 : x % 4 ≠ 1 := fun h3 => hx 1 (one x h3)
    obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_three (x := x) (by omega)
    have h4 := one _ (climb_exit hj).2
    rw [← iter_one, ← iter_add, ← iter_add] at h4
    exact absurd h4 (hx _)

/-- No trajectory of a positive number avoids the class 2 modulo 4: an odd term `≡ 3 (mod 4)` is
followed by `3x + 1 ≡ 2 (mod 4)`, and an odd term `≡ 1 (mod 4)` above 1 is below itself three
steps later. -/
theorem reachesOne_of_avoids_two_mod_four (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 4 ≠ 2) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 4 ≠ 2) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · have h3 : x % 4 ≠ 3 := fun h3 => hx 1 (by rw [iter_one, step_odd (by omega)]; omega)
    exact ⟨3, iter_three_lt (by omega) h1⟩

/-- **A trajectory that avoids a class modulo 4 reaches 1** (Yolcu, Aaronson and Heule, 2023,
Theorem 4.9). -/
theorem reachesOne_of_forall_iter_mod_four_ne (n r : Nat) (hn : 0 < n) (hr : r < 4)
    (h : ∀ k, iter k n % 4 ≠ r) : ReachesOne n := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact reachesOne_of_avoids_zero_mod_four n hn h
  · exact reachesOne_of_avoids_one_mod_four n hn h
  · exact reachesOne_of_avoids_two_mod_four n hn h
  · exact reachesOne_of_avoids_three_mod_four n hn h

/-! ### Modulo 8

Each case follows the pattern of the cases modulo 4, except the class 6, which reduces to the
class 3 modulo 4. -/

/-- A trajectory that avoids the class 2 modulo 8 reaches 1: a climbing run would end with
`3 → 2`, so every odd term is `≡ 1 (mod 4)`. -/
theorem reachesOne_of_avoids_two_mod_eight (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 2) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 8 ≠ 2) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · by_cases h4 : x % 4 = 1
    · exact ⟨3, iter_three_lt h4 h1⟩
    · obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_three (x := x) (by omega)
      have h5 := (climb_exit hj).1
      rw [← iter_one, ← iter_add] at h5
      exact absurd h5 (hx _)

/-- A trajectory that avoids the class 3 modulo 8 reaches 1: a climbing run would pass through
3, so every odd term is `≡ 1 (mod 4)`. -/
theorem reachesOne_of_avoids_three_mod_eight (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 3) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 8 ≠ 3) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · by_cases h4 : x % 4 = 1
    · exact ⟨3, iter_three_lt h4 h1⟩
    · obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_three (x := x) (by omega)
      exact absurd hj (hx j)

/-- No trajectory of a positive number avoids the class 4 modulo 8: an odd term `≡ 1 (mod 8)` is
followed by 4, an odd term `≡ 5 (mod 8)` by a multiple of 8 and so by a halving run that ends in
4, and an odd term `≡ 3 (mod 4)` by a climbing run that ends in one of those two. Stated in the
form of the others. -/
theorem reachesOne_of_avoids_four_mod_eight (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 4) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 8 ≠ 4) (fun x hx => avoids_step hx)
    ?_ n hn h
  intro x hx h1
  -- An odd term `≡ 1 (mod 4)` other than a descending one is impossible.
  have odd1 : ∀ y, (∀ k, iter k y % 8 ≠ 4) → y % 4 = 1 → y % 8 = 5 := by
    intro y hy hy4
    by_cases h8 : y % 8 = 1
    · exact absurd ((step_mod_eight y).2.1 h8) (hy 1)
    · omega
  have odd5 : ∀ y, (∀ k, iter k y % 8 ≠ 4) → 0 < y → y % 8 = 5 → False := by
    intro y hy hpos hy8
    have hs : step y % 8 = 0 := (step_mod_eight y).2.2.2.2.2.1 hy8
    obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_four (step_pos hpos) hs
    rw [← iter_one, ← iter_add] at hj
    exact hy _ hj
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · by_cases h4 : x % 4 = 1
    · exact ⟨3, iter_three_lt h4 h1⟩
    · obtain ⟨j, hj⟩ := exists_iter_mod_eight_eq_three (x := x) (by omega)
      have hz := (climb_exit hj).2
      rw [← iter_add] at hz
      have hz5 := odd1 _ (avoids_iter hx _) hz
      exact (odd5 _ (avoids_iter hx _) (iter_pos (by omega) _) hz5).elim

/-- A trajectory that avoids the class 6 modulo 8 reaches 1: only 6 is followed by a number
`≡ 3 (mod 4)`, so from its second term on the trajectory avoids the class 3 modulo 4. -/
theorem reachesOne_of_avoids_six_mod_eight (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 6) : ReachesOne n := by
  have h3 : ∀ k, iter k (step n) % 4 ≠ 3 := by
    intro k hk
    rw [← iter_succ, iter_succ'] at hk
    exact h k (mod_eight_eq_six_of_step_mod_four_eq_three hk)
  exact ReachesOne.of_iter (k := 1) (reachesOne_of_avoids_three_mod_four _ (step_pos hn) h3)

/-- **A trajectory that avoids one of the classes 2, 3, 4 and 6 modulo 8 reaches 1** (Yolcu,
Aaronson and Heule, 2023, Theorem 4.10). -/
theorem reachesOne_of_forall_iter_mod_eight_ne (n r : Nat) (hn : 0 < n)
    (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) (h : ∀ k, iter k n % 8 ≠ r) : ReachesOne n := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact reachesOne_of_avoids_two_mod_eight n hn h
  · exact reachesOne_of_avoids_three_mod_eight n hn h
  · exact reachesOne_of_avoids_four_mod_eight n hn h
  · exact reachesOne_of_avoids_six_mod_eight n hn h

/-- **No trajectory of a positive number avoids both classes 1 and 5 modulo 8**, stated in the
form of the others. The two classes together are the class 1 modulo 4. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_one_five (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 1 ∧ iter k n % 8 ≠ 5) : ReachesOne n :=
  reachesOne_of_avoids_one_mod_four n hn fun k hk => by
    have := h k
    omega

/-- Six steps from `x ≡ 3 (mod 16)`: `3x + 1`, `(3x + 1) / 2 ≡ 5 (mod 8)`, then
`3 (3x + 1) / 2 + 1` and three halvings, down to `(9x + 5) / 16 < x`. -/
theorem iter_six_lt {x : Nat} (h : x % 16 = 3) : iter 6 x < x := by
  have a1 : step x = 3 * x + 1 := step_odd (by omega)
  have a2 : step (3 * x + 1) = (3 * x + 1) / 2 := step_even (by omega)
  have a3 : step ((3 * x + 1) / 2) = 3 * ((3 * x + 1) / 2) + 1 := step_odd (by omega)
  have a4 : step (3 * ((3 * x + 1) / 2) + 1) = (3 * ((3 * x + 1) / 2) + 1) / 2 :=
    step_even (by omega)
  have a5 : step ((3 * ((3 * x + 1) / 2) + 1) / 2) = (3 * ((3 * x + 1) / 2) + 1) / 2 / 2 :=
    step_even (by omega)
  have a6 : step ((3 * ((3 * x + 1) / 2) + 1) / 2 / 2) =
      (3 * ((3 * x + 1) / 2) + 1) / 2 / 2 / 2 := step_even (by omega)
  show step (step (step (step (step (step x))))) < x
  rw [a1, a2, a3, a4, a5, a6]
  omega

/-- **No trajectory of a positive number avoids both classes 1 and 7 modulo 8**, stated in the
form of the others. An odd term is then `≡ 3` or `≡ 5 (mod 8)`. One `≡ 5` is below itself three
steps later. One `≡ 11 (mod 16)` is followed two steps later by `(3x + 1) / 2 ≡ 1 (mod 8)`, which
is excluded, and one `≡ 3 (mod 16)` is below itself six steps later. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_one_seven (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 1 ∧ iter k n % 8 ≠ 7) : ReachesOne n := by
  refine reachesOne_of_descends (fun x => ∀ k, iter k x % 8 ≠ 1 ∧ iter k x % 8 ≠ 7)
    (fun x hx k => hx (k + 1)) ?_ n hn h
  intro x hx h1
  have h0 := hx 0
  simp only [iter_zero] at h0
  by_cases h2 : x % 2 = 0
  · exact ⟨1, step_lt (by omega) h2⟩
  · by_cases h4 : x % 4 = 1
    · exact ⟨3, iter_three_lt h4 h1⟩
    · by_cases h16 : x % 16 = 3
      · exact ⟨6, iter_six_lt h16⟩
      · have e := iter_two_of_odd (x := x) (by omega)
        have h5 := (hx 2).1
        rw [e] at h5
        omega

/-! ### Hypotheses that can be met

The trajectory of 1 is `1, 4, 2, 1, …` and that of 5 is `5, 16, 8, 4, 2, 1, …`. So the trajectory
of 5 avoids the class 3 modulo 4 and the classes 3, 6 and 7 modulo 8, and the trajectory of 1
also avoids 0 and 5 modulo 8. -/

/-- The trajectory of 1 runs through `1, 4, 2` forever. -/
theorem iter_one_eq (k : Nat) : iter k 1 = 1 ∨ iter k 1 = 4 ∨ iter k 1 = 2 := by
  have h : ∀ k, (iter k 1 = 1 ∨ iter k 1 = 4 ∨ iter k 1 = 2) ∧
      (iter k 4 = 1 ∨ iter k 4 = 4 ∨ iter k 4 = 2) ∧
      (iter k 2 = 1 ∨ iter k 2 = 4 ∨ iter k 2 = 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iter_succ, iter_succ, iter_succ]
      exact ⟨ih.2.1, ih.2.2, ih.1⟩
  exact (h k).1

/-- The trajectory of 1 avoids the classes 0, 3, 5, 6 and 7 modulo 8. -/
theorem iter_one_mod_eight (k : Nat) :
    iter k 1 % 8 ≠ 0 ∧ iter k 1 % 8 ≠ 3 ∧ iter k 1 % 8 ≠ 5 ∧ iter k 1 % 8 ≠ 6 ∧
      iter k 1 % 8 ≠ 7 := by
  rcases iter_one_eq k with h | h | h <;> rw [h] <;> decide

/-- The trajectory of 5 avoids the class 3 modulo 4 and the classes 3, 6 and 7 modulo 8. -/
theorem iter_five_mod (k : Nat) :
    iter k 5 % 4 ≠ 3 ∧ iter k 5 % 8 ≠ 3 ∧ iter k 5 % 8 ≠ 6 ∧ iter k 5 % 8 ≠ 7 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    rw [show iter (k + 4) 5 = iter (k + 2) 1 from rfl]
    rcases iter_one_eq (k + 2) with h | h | h <;> rw [h] <;> decide

end Collatz
