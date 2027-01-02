/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Residues

/-!
# The classes 5 and 7 modulo 8 and the partial map `H`

Yolcu, Aaronson and Heule (2023, Proposition 4.15) restate their Conjecture 4.14 (a trajectory of
a positive number that avoids the classes 5 and 7 modulo 8 reaches 1) as the convergence of their
partial map `H`: `v ↦ 3v/4` for `v ≡ 0 (mod 4)`, `v ↦ (9v + 1)/8` for `v ≡ 7 (mod 8)`,
undefined otherwise. Here `H` is the relation `YahHStep v w` ("`H` is defined at `v` and sends it
to `w`"), and convergence is the absence of an infinite orbit from a positive start. Their proof
is a sketch; this file proves the equivalence in full, `fiveSeven_iff_yahHStep`.

The relation is functional (`yahHStep_functional`) and defined exactly on the classes 0 modulo 4
and 7 modulo 8 (`exists_yahHStep_iff`).

## One block

Write `n = 8 * v + 1`. The next terms of the trajectory are `24 * v + 4`, `12 * v + 2` and
`6 * v + 1`, and for odd `v` then `18 * v + 4` and `9 * v + 2` (`iter_eight_mul_add_one`).
Modulo 8:

* `v ≡ 0 (mod 4)`: the classes `1, 4, 2, 1`, and `6 * v + 1 = 8 * w + 1` with `3 * v = 4 * w`;
* `v ≡ 7 (mod 8)`: the classes `1, 4, 6, 3, 2, 1`, and `9 * v + 2 = 8 * w + 1` with
  `9 * v + 1 = 8 * w`;
* otherwise the class 5 or 7 comes within five steps: `6 * v + 1 ≡ 7` for `v ≡ 1 (mod 4)`,
  `≡ 5` for `v ≡ 2 (mod 4)`, and `9 * v + 2 ≡ 5` for `v ≡ 3 (mod 8)`.

So `YahHStep v w` says that the trajectory of `8 * v + 1` arrives at `8 * w + 1` after one block
without meeting 5 or 7 (`yahHStep_block`), and where `H` is undefined the trajectory meets 5 or 7
first (`exists_iter_mod_eight_of_not_dom`).

## Entry

A trajectory of a positive number that avoids 5 and 7 has a term `≡ 1 (mod 8)`
(`exists_iter_eq_eight_mul_add_one`): it halves down to its odd part, which is `≡ 1` or
`≡ 3 (mod 8)`, and from `x ≡ 3 (mod 8)` two steps lead to `(3 * x + 1) / 2 ≡ 1 (mod 4)`, which
is then `≡ 1 (mod 8)`.

## Orbits

An infinite orbit from `v > 0` keeps the trajectory of `8 * v + 1` away from 5, 7 and 1
(`iter_of_yahHStep_orbit`). Conversely, from a `v > 0` whose trajectory avoids 5 and 7, a step of
`H` is always defined and leads to a number with the same property
(`exists_yahHStep_of_avoids`), and an orbit is chosen step by step
(`exists_seq_of_forall_exists`, a general lemma).

## Runs

The E-run and the D-run lemmas (`iter_five_mul_of_succ_eq`, `iter_three_mul_four_pow_mul`)
compose `c` blocks of one kind: with `v + 1 = 8 ^ c * y`, the trajectory of `8 * v + 1` is at
`8 * v' + 1` with `v' + 1 = 9 ^ c * y` after `5 * c` steps, and from `8 * (4 ^ c * w) + 1` it
is at `8 * (3 ^ c * w) + 1` after `3 * c` steps.

O. J. Said Duran's files (a public repository with no license; read in source, nothing copied)
define `H` in Lean as an option-valued function with its iteration, characterize its graph by the
same pair of conditions as `YahHStep` (a theorem `caracterizacion`), and prove the runs of each
branch and the affine identity of the return map with one run of each kind; they have no equivalence
with the statement for 5 and 7.

Core Lean only.
-/

@[expose] public section

namespace Collatz

/-! ### One block -/

/-- The first five steps from `8 * v + 1`; the last two hold for odd `v`. -/
theorem iter_eight_mul_add_one (v : Nat) :
    iter 1 (8 * v + 1) = 24 * v + 4 ∧ iter 2 (8 * v + 1) = 12 * v + 2 ∧
      iter 3 (8 * v + 1) = 6 * v + 1 ∧
      (v % 2 = 1 → iter 4 (8 * v + 1) = 18 * v + 4 ∧ iter 5 (8 * v + 1) = 9 * v + 2) := by
  have h1 : iter 1 (8 * v + 1) = 24 * v + 4 := by
    rw [iter_one, step_odd (by omega)]; omega
  have h2 : iter 2 (8 * v + 1) = 12 * v + 2 := by
    rw [iter_succ', h1, step_even (by omega)]; omega
  have h3 : iter 3 (8 * v + 1) = 6 * v + 1 := by
    rw [iter_succ', h2, step_even (by omega)]; omega
  refine ⟨h1, h2, h3, fun hv => ?_⟩
  have h4 : iter 4 (8 * v + 1) = 18 * v + 4 := by
    rw [iter_succ', h3, step_odd (by omega)]; omega
  have h5 : iter 5 (8 * v + 1) = 9 * v + 2 := by
    rw [iter_succ', h4, step_even (by omega)]; omega
  exact ⟨h4, h5⟩

/-! ### The relation -/

/-- `0` is a fixed point of `H`: the cycle `1 → 4 → 2 → 1` seen through `n = 8 * v + 1`. -/
theorem yahHStep_zero_zero : YahHStep 0 0 := Or.inl ⟨rfl, rfl⟩

theorem yahHStep_four_three : YahHStep 4 3 := Or.inl ⟨rfl, rfl⟩

theorem yahHStep_seven_eight : YahHStep 7 8 := Or.inr ⟨rfl, rfl⟩

theorem not_yahHStep_one_one : ¬ YahHStep 1 1 := by
  unfold YahHStep; decide

/-- `H` is a partial function. -/
theorem yahHStep_functional {v w w' : Nat} (h : YahHStep v w) (h' : YahHStep v w') : w = w' := by
  unfold YahHStep at h h'
  omega

/-- `H` is defined exactly on the classes 0 modulo 4 and 7 modulo 8. -/
theorem exists_yahHStep_iff (v : Nat) : (∃ w, YahHStep v w) ↔ v % 4 = 0 ∨ v % 8 = 7 := by
  constructor
  · rintro ⟨w, h | h⟩
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (h | h)
    · exact ⟨3 * v / 4, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨(9 * v + 1) / 8, Or.inr ⟨h, by omega⟩⟩

/-- `H` sends positive numbers to positive numbers. -/
theorem yahHStep_pos {v w : Nat} (hv : 0 < v) (h : YahHStep v w) : 0 < w := by
  unfold YahHStep at h
  omega

/-- One step of `H` is one block of the trajectory of `8 * v + 1`: if `YahHStep v w`, the
trajectory arrives at `8 * w + 1` after `t = 3` or `t = 5` steps, and the terms before it avoid 5
and 7 modulo 8 and are at least `6 * v + 1`. -/
theorem yahHStep_block {v w : Nat} (h : YahHStep v w) :
    ∃ t, 0 < t ∧ iter t (8 * v + 1) = 8 * w + 1 ∧
      ∀ j, j < t → iter j (8 * v + 1) % 8 ≠ 5 ∧ iter j (8 * v + 1) % 8 ≠ 7 ∧
        6 * v + 1 ≤ iter j (8 * v + 1) := by
  obtain ⟨h1, h2, h3, h45⟩ := iter_eight_mul_add_one v
  rcases h with ⟨h4, hw⟩ | ⟨h7, hw⟩
  · refine ⟨3, by omega, by rw [h3]; omega, ?_⟩
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [iter_zero]; omega
    · rw [h1]; omega
    · rw [h2]; omega
  · obtain ⟨h4', h5'⟩ := h45 (by omega)
    refine ⟨5, by omega, by rw [h5']; omega, ?_⟩
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [iter_zero]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rw [h4']; omega

/-- Where `H` is undefined, the trajectory of `8 * v + 1` meets 5 or 7 modulo 8. -/
theorem exists_iter_mod_eight_of_not_dom {v : Nat} (h4 : ¬ v % 4 = 0) (h7 : ¬ v % 8 = 7) :
    ∃ j, iter j (8 * v + 1) % 8 = 5 ∨ iter j (8 * v + 1) % 8 = 7 := by
  obtain ⟨-, -, h3, h45⟩ := iter_eight_mul_add_one v
  rcases (by omega : v % 8 = 3 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 5 ∨ v % 8 = 6) with
    h8 | h8 | h8 | h8 | h8
  · exact ⟨5, Or.inl (by rw [(h45 (by omega)).2]; omega)⟩
  · exact ⟨3, Or.inr (by rw [h3]; omega)⟩
  · exact ⟨3, Or.inl (by rw [h3]; omega)⟩
  · exact ⟨3, Or.inr (by rw [h3]; omega)⟩
  · exact ⟨3, Or.inl (by rw [h3]; omega)⟩

/-! ### Entry -/

/-- A trajectory of a positive number that avoids 5 and 7 modulo 8 has a term `≡ 1 (mod 8)`. -/
theorem exists_iter_eq_eight_mul_add_one (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 5 ∧ iter k n % 8 ≠ 7) : ∃ e v, iter e n = 8 * v + 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases he : n % 2 = 0
    · have hs : step n = n / 2 := step_even he
      obtain ⟨e, v, hev⟩ := ih (step n) (by rw [hs]; omega) (by rw [hs]; omega)
        (fun k => h (k + 1))
      exact ⟨e + 1, v, by rw [iter_succ]; exact hev⟩
    · have h0 := h 0
      rw [iter_zero] at h0
      by_cases h1 : n % 8 = 1
      · exact ⟨0, n / 8, by rw [iter_zero]; omega⟩
      · -- `n ≡ 3 (mod 8)`: two steps lead to `(3 * n + 1) / 2`, which is `≡ 1 (mod 4)`.
        have h2 := iter_two_of_odd (x := n) (by omega)
        have h2' := h 2
        rw [h2] at h2'
        exact ⟨2, (3 * n + 1) / 2 / 8, by rw [h2]; omega⟩

/-! ### Orbits -/

/-- Along an infinite orbit of `H` from a positive start, every trajectory `8 * f i + 1` avoids 5
and 7 modulo 8 and never reaches 1. -/
theorem iter_of_yahHStep_orbit :
    ∀ j (f : Nat → Nat) i, 0 < f i → (∀ k, YahHStep (f k) (f (k + 1))) →
      iter j (8 * f i + 1) % 8 ≠ 5 ∧ iter j (8 * f i + 1) % 8 ≠ 7 ∧ iter j (8 * f i + 1) ≠ 1 := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro f i hi hall
    obtain ⟨t, ht, hiter, hbefore⟩ := yahHStep_block (hall i)
    by_cases hj : j < t
    · obtain ⟨h5, h7, hle⟩ := hbefore j hj
      exact ⟨h5, h7, by omega⟩
    · have e : iter j (8 * f i + 1) = iter (j - t) (8 * f (i + 1) + 1) := by
        rw [← hiter, ← iter_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      exact ih (j - t) (by omega) f (i + 1) (yahHStep_pos hi (hall i)) hall

/-- If the trajectory of `8 * v + 1` avoids 5 and 7 modulo 8, `H` is defined at `v`, and the
trajectory of `8 * w + 1` for its value `w` avoids them too. -/
theorem exists_yahHStep_of_avoids {v : Nat}
    (h : ∀ j, iter j (8 * v + 1) % 8 ≠ 5 ∧ iter j (8 * v + 1) % 8 ≠ 7) :
    ∃ w, YahHStep v w ∧ ∀ j, iter j (8 * w + 1) % 8 ≠ 5 ∧ iter j (8 * w + 1) % 8 ≠ 7 := by
  have hdom : v % 4 = 0 ∨ v % 8 = 7 := by
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨j, hj⟩ := exists_iter_mod_eight_of_not_dom (v := v) (by omega) (by omega)
    rcases hj with hj | hj
    · exact (h j).1 hj
    · exact (h j).2 hj
  obtain ⟨w, hw⟩ := (exists_yahHStep_iff v).2 hdom
  obtain ⟨t, -, hiter, -⟩ := yahHStep_block hw
  exact ⟨w, hw, fun j => by rw [← hiter, ← iter_add]; exact h (j + t)⟩

/-- If every `x` with a property `P` is related by `R` to some `y` with `P`, then from every `x`
with `P` starts an infinite `R`-chain. -/
theorem exists_seq_of_forall_exists {α : Type} (P : α → Prop) (R : α → α → Prop)
    (h : ∀ x, P x → ∃ y, P y ∧ R x y) (x : α) (hx : P x) :
    ∃ f : Nat → α, f 0 = x ∧ ∀ k, R (f k) (f (k + 1)) := by
  let g : {y // P y} → {y // P y} := fun y =>
    ⟨Classical.choose (h y.1 y.2), (Classical.choose_spec (h y.1 y.2)).1⟩
  let s : Nat → {y // P y} := fun k => Nat.rec ⟨x, hx⟩ (fun _ y => g y) k
  refine ⟨fun k => (s k).1, rfl, fun k => ?_⟩
  show R (s k).1 (g (s k)).1
  exact (Classical.choose_spec (h (s k).1 (s k).2)).2

/-! ### The equivalence -/

/-- Yolcu, Aaronson and Heule (2023), Proposition 4.15: their Conjecture 4.14 holds exactly when
the partial map `H` has no infinite orbit from a positive start. -/
theorem fiveSeven_iff_yahHStep :
    (∀ n, 0 < n → (∀ k, iter k n % 8 ≠ 5 ∧ iter k n % 8 ≠ 7) → ReachesOne n) ↔
      ∀ f : Nat → Nat, 0 < f 0 → ¬ ∀ k, YahHStep (f k) (f (k + 1)) := by
  constructor
  · intro hC f hf hall
    have hav := fun j => iter_of_yahHStep_orbit j f 0 hf hall
    obtain ⟨k, hk⟩ := hC (8 * f 0 + 1) (by omega) (fun j => ⟨(hav j).1, (hav j).2.1⟩)
    exact (hav k).2.2 hk
  · intro hH n hn h
    obtain ⟨e, v, hev⟩ := exists_iter_eq_eight_mul_add_one n hn h
    have hav : ∀ j, iter j (8 * v + 1) % 8 ≠ 5 ∧ iter j (8 * v + 1) % 8 ≠ 7 := by
      intro j
      rw [← hev, ← iter_add]
      exact h (j + e)
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exact ⟨e, by rw [hev, hv]⟩
    · obtain ⟨f, hf0, hf⟩ := exists_seq_of_forall_exists
        (fun x => 0 < x ∧ ∀ j, iter j (8 * x + 1) % 8 ≠ 5 ∧ iter j (8 * x + 1) % 8 ≠ 7)
        YahHStep
        (fun x hx => by
          obtain ⟨w, hw, hwav⟩ := exists_yahHStep_of_avoids hx.2
          exact ⟨w, ⟨yahHStep_pos hx.1 hw, hwav⟩, hw⟩)
        v ⟨hv, hav⟩
      exact absurd hf (hH f (by rw [hf0]; exact hv))

/-! ### Runs -/

/-- A run of `c` blocks of the second kind (`E`, five steps each): if `v + 1 = 8 ^ c * y`, the
trajectory of `8 * v + 1` is at `8 * v' + 1` after `5 * c` steps, where `v' + 1 = 9 ^ c * y`. -/
theorem iter_five_mul_of_succ_eq :
    ∀ c y v, v + 1 = 8 ^ c * y →
      ∃ v', v' + 1 = 9 ^ c * y ∧ iter (5 * c) (8 * v + 1) = 8 * v' + 1 := by
  intro c
  induction c with
  | zero => intro y v h; exact ⟨v, by rw [h], rfl⟩
  | succ c ih =>
    intro y v h
    have hy : v + 1 = 8 * (8 ^ c * y) := by
      rw [h, Nat.pow_succ, Nat.mul_comm (8 ^ c) 8, Nat.mul_assoc]
    have h5 := (iter_eight_mul_add_one v).2.2.2 (by omega)
    have hnext : (9 * v + 1) / 8 + 1 = 8 ^ c * (9 * y) := by
      have : 8 ^ c * (9 * y) = 9 * (8 ^ c * y) := Nat.mul_left_comm _ _ _
      omega
    obtain ⟨v', hv', hit⟩ := ih (9 * y) ((9 * v + 1) / 8) hnext
    refine ⟨v', by rw [hv', Nat.pow_succ, Nat.mul_assoc], ?_⟩
    rw [show 5 * (c + 1) = 5 * c + 5 by omega, iter_add, h5.2,
      show 9 * v + 2 = 8 * ((9 * v + 1) / 8) + 1 by omega, hit]

/-- A run of `c` blocks of the first kind (`D`, three steps each): the trajectory of
`8 * (4 ^ c * w) + 1` is at `8 * (3 ^ c * w) + 1` after `3 * c` steps. -/
theorem iter_three_mul_four_pow_mul :
    ∀ c w, iter (3 * c) (8 * (4 ^ c * w) + 1) = 8 * (3 ^ c * w) + 1 := by
  intro c
  induction c with
  | zero => intro w; simp
  | succ c ih =>
    intro w
    have h3 := (iter_eight_mul_add_one (4 ^ (c + 1) * w)).2.2.1
    have e : 6 * (4 ^ (c + 1) * w) + 1 = 8 * (4 ^ c * (3 * w)) + 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ c) 4, Nat.mul_assoc, Nat.mul_left_comm (4 ^ c) 3 w]
      omega
    rw [show 3 * (c + 1) = 3 * c + 3 by omega, iter_add, h3, e, ih, Nat.pow_succ, Nat.mul_assoc]

end Collatz
