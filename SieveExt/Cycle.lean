/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Cycle.lean); changes are listed in PORTING.txt.

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Sieve.Basic

/-!
# Constraints on Collatz cycles

Let `n → step n → ⋯ → step^[p] n = n` be a cycle with `a` even steps and `b` odd steps.
Writing `xᵢ = step^[i] n`, the basic multiplicative identity is

  `2^a * ∏_{odd i} xᵢ = ∏_{odd i} (3 xᵢ + 1)`,

from which we get `3^b < 2^a` and, if every odd element is `≥ m`, `m^b * 2^a ≤ (3m+1)^b`.
Combined with the verification of all `n < 1024`, any cycle not containing `1` has at least
41 odd steps, at least 65 even steps, and length at least 106.
-/

@[expose] public section

namespace LeanPool.Collatz

open Finset

/-- `n` lies on a cycle of length `p` (not necessarily minimal). -/
def IsCycle (n p : ℕ) : Prop := 1 ≤ n ∧ 1 ≤ p ∧ step^[p] n = n

/-- Indices `i < p` where the orbit is even. -/
def evens (n p : ℕ) : Finset ℕ := (range p).filter (fun i => step^[i] n % 2 = 0)

/-- Indices `i < p` where the orbit is odd. -/
def odds (n p : ℕ) : Finset ℕ := (range p).filter (fun i => ¬ step^[i] n % 2 = 0)

lemma card_evens_add_card_odds (n p : ℕ) : (evens n p).card + (odds n p).card = p := by
  rw [evens, odds, card_filter_add_card_filter_not, card_range]

/-- Shifting the orbit by one step does not change a product around a cycle. -/
lemma prod_shift {n p : ℕ} (hp : step^[p] n = n) (f : ℕ → ℕ) :
    ∏ i ∈ range p, f (step^[i + 1] n) = ∏ i ∈ range p, f (step^[i] n) := by
  rcases p with _ | q
  · simp
  · rw [prod_range_succ, prod_range_succ' (fun i => f (step^[i] n)), hp]
    simp

/-- Per-step identity: `c(y) * step y = h(y)`. -/
lemma step_mul (y : ℕ) :
    (if y % 2 = 0 then 2 else 1) * step y = (if y % 2 = 0 then y else 3 * y + 1) := by
  unfold step
  split_ifs <;> omega

/-- **Cycle identity.** `2^a * ∏_{odd} xᵢ = ∏_{odd} (3 xᵢ + 1)`. -/
theorem cycle_identity {n p : ℕ} (hc : IsCycle n p) :
    2 ^ (evens n p).card * ∏ i ∈ odds n p, step^[i] n
      = ∏ i ∈ odds n p, (3 * step^[i] n + 1) := by
  obtain ⟨hn, -, hp⟩ := hc
  set x : ℕ → ℕ := fun i => step^[i] n with hx
  have hpos : ∀ i, 0 < x i := fun i => iterate_pos hn i
  -- product of the per-step identity
  have key : (∏ i ∈ range p, (if x i % 2 = 0 then 2 else 1)) * ∏ i ∈ range p, x (i + 1)
      = ∏ i ∈ range p, (if x i % 2 = 0 then x i else 3 * x i + 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hx, Function.iterate_succ_apply']
    exact step_mul _
  have hs : ∏ i ∈ range p, x (i + 1) = ∏ i ∈ range p, x i := prod_shift (f := id) hp
  rw [hs] at key
  -- split products into even and odd parts
  have hc2 : ∏ i ∈ range p, (if x i % 2 = 0 then 2 else 1) = 2 ^ (evens n p).card := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl
  have hh : ∏ i ∈ range p, (if x i % 2 = 0 then x i else 3 * x i + 1)
      = (∏ i ∈ evens n p, x i) * ∏ i ∈ odds n p, (3 * x i + 1) := by
    rw [prod_ite]; rfl
  have hall : ∏ i ∈ range p, x i = (∏ i ∈ evens n p, x i) * ∏ i ∈ odds n p, x i := by
    rw [evens, odds, prod_filter_mul_prod_filter_not]
  rw [hc2, hh, hall] at key
  have hE : 0 < ∏ i ∈ evens n p, x i := prod_pos fun i _ => hpos i
  apply Nat.eq_of_mul_eq_mul_left hE
  rw [← key]; ring

/-- A cycle has at least one odd step. -/
lemma odds_nonempty {n p : ℕ} (hc : IsCycle n p) : (odds n p).Nonempty := by
  rw [← ne_empty_iff_nonempty]
  intro he
  have h := cycle_identity hc
  rw [he, prod_empty, prod_empty, mul_one] at h
  have h0 : (evens n p).card = 0 := by
    rcases Nat.eq_zero_or_pos (evens n p).card with h' | h'
    · exact h'
    · have : 2 ≤ 2 ^ (evens n p).card := Nat.le_self_pow (by omega) 2
      omega
  have := card_evens_add_card_odds n p
  rw [he, card_empty] at this
  have := hc.2.1
  omega

/-- **Lower bound.** In a cycle, `3^b < 2^a`. -/
theorem three_pow_lt_two_pow {n p : ℕ} (hc : IsCycle n p) :
    3 ^ (odds n p).card < 2 ^ (evens n p).card := by
  have hpos : ∀ i, 0 < step^[i] n := fun i => iterate_pos hc.1 i
  have hO : 0 < ∏ i ∈ odds n p, step^[i] n := prod_pos fun i _ => hpos i
  have hlt : 3 ^ (odds n p).card * ∏ i ∈ odds n p, step^[i] n
      < 2 ^ (evens n p).card * ∏ i ∈ odds n p, step^[i] n := by
    rw [cycle_identity hc, ← prod_const, ← prod_mul_distrib]
    exact prod_lt_prod_of_nonempty₀ (fun i _ => by have := hpos i; positivity)
      (fun i _ => by omega) (odds_nonempty hc)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Upper bound.** If every odd element of the cycle is `≥ m`, then `m^b 2^a ≤ (3m+1)^b`. -/
theorem two_pow_le {n p m : ℕ} (hc : IsCycle n p)
    (hm : ∀ i ∈ odds n p, m ≤ step^[i] n) :
    m ^ (odds n p).card * 2 ^ (evens n p).card ≤ (3 * m + 1) ^ (odds n p).card := by
  have hpos : ∀ i, 0 < step^[i] n := fun i => iterate_pos hc.1 i
  have hO : 0 < ∏ i ∈ odds n p, step^[i] n := prod_pos fun i _ => hpos i
  have hle : m ^ (odds n p).card * 2 ^ (evens n p).card * ∏ i ∈ odds n p, step^[i] n
      ≤ (3 * m + 1) ^ (odds n p).card * ∏ i ∈ odds n p, step^[i] n := by
    rw [mul_assoc, cycle_identity hc, ← prod_const, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i hi => ?_)
    have := hm i hi
    nlinarith
  exact Nat.le_of_mul_le_mul_right hle hO

/-- If `n` lies on a cycle and does not reach `1`, then no element of its orbit reaches `1`. -/
lemma not_reachesOne_iterate {n : ℕ} (h : ¬ ReachesOne n) (i : ℕ) :
    ¬ ReachesOne (step^[i] n) := fun h' => h (ReachesOne.of_iterate h')

end LeanPool.Collatz
