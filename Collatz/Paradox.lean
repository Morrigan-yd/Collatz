/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RT.Approximation
public import Collatz.Cycle
public import Collatz.Shortcut
public import Numlogic.CollatzRunDescent

/-!
# Paradoxical sequences

O. Rozier and C. Terracol (*Paradoxical behavior in Collatz sequences*, 2026) call the `j`
shortcut steps from `n > 2` paradoxical when the odd steps among them, `q` in number, do not make
up for the halvings (`3 ^ q < 2 ^ j`) and the sequence nevertheless ends at or above `n`. This
file proves three of their results in the terms of `Challenge.lean`:

* `isParadoxical_of_cycle`: a number above 2 on a cycle starts a paradoxical sequence at every
  multiple of the period (their Section 1).
* `exists_isParadoxical_of_forall_le`: a number above 1 that never falls below itself gives
  paradoxical sequences of unbounded length, starting at numbers `2 ^ k * n` (their Theorem 3.2).
* `conjecture_of_isParadoxical_bounded`: if the lengths of the paradoxical sequences are bounded,
  as they are if there are only finitely many, every positive number reaches 1 (their Corollary
  3.3).

The one ingredient that is not elementary is that powers of 3 come arbitrarily close to powers of
2 from below in ratio (their Lemma 3.1). It is taken from R. Stephan's formalization
(`RT/Approximation.lean`, vendored from rwst/lean-code), which also contains Theorem 3.2 and
Corollary 3.3 in its own terms. The proofs below are written against the shortcut map of the
vendored `Numlogic` library (`CollatzDescent.iterate n t`, `CollatzDescent.oddCount n t`) and
translated at the end.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

/-! ## The shortcut map of `Challenge.lean` is the vendored one -/

theorem shortIter_eq_iterate (j n : Nat) : shortIter j n = iterate n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (shortStep n)

theorem shortOdd_eq_oddCount (j n : Nat) : shortOdd j n = oddCount n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    show (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)
      = (if n % 2 = 0 then 0 else 1) + oddCount (CollatzDescent.step n) j
    rw [ih]
    rfl

theorem isParadoxical_iff (n j : Nat) :
    IsParadoxical n j ↔ 2 < n ∧ 3 ^ oddCount n j < 2 ^ j ∧ n ≤ iterate n j := by
  unfold IsParadoxical
  rw [shortOdd_eq_oddCount, shortIter_eq_iterate]

/-- `j` shortcut steps are `j + shortOdd j n` ordinary steps. -/
theorem shortIter_eq_iter (j n : Nat) : shortIter j n = iter (j + shortOdd j n) n := by
  rw [shortIter_eq_iterate, shortOdd_eq_oddCount]
  exact iterate_eq_iter n j

/-! ## Elementary facts about shortcut trajectories -/

/-- The shortcut trajectory of a positive number stays positive. -/
theorem iterate_pos {n : Nat} (hn : 0 < n) (t : Nat) : 0 < iterate n t := by
  rw [iterate_eq_iter]
  exact iter_pos hn _

/-- `a + b` shortcut steps are `a` steps followed by `b` steps. -/
theorem iterate_add (n a b : Nat) : iterate n (a + b) = iterate (iterate n a) b :=
  CollatzRunDescent.iterate_add_steps n a b

/-- A number that returns to itself after `p` shortcut steps returns after every multiple of
`p`. -/
theorem iterate_mul_of_iterate_eq {n p : Nat} (h : iterate n p = n) (t : Nat) :
    iterate n (p * t) = n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, iterate_add, ih, h]

/-- On a cycle of the shortcut map with `p` steps, `q` of them odd, `3 ^ q < 2 ^ p`. -/
theorem three_pow_lt_two_pow_of_iterate_eq {n p : Nat} (hn : 0 < n) (hp : 0 < p)
    (h : iterate n p = n) : 3 ^ oddCount n p < 2 ^ p := by
  have h1 := CollatzDescent.scaled_input_le_iterate n p
  rw [h] at h1
  have h2 : 3 ^ oddCount n p ≤ 2 ^ p := Nat.le_of_mul_le_mul_right h1 hn
  have h3 : 3 ^ oddCount n p % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  have h4 : 2 ^ p % 2 = 0 := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [Nat.pow_succ]
    omega
  omega

/-- The first `e` shortcut steps from `2 ^ e * d` are all halvings. -/
theorem oddCount_two_pow_mul (d e : Nat) : oddCount (2 ^ e * d) e = 0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hfactor : 2 ^ (e + 1) * d = 2 * (2 ^ e * d) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hfactor, CollatzDescent.oddCount_succ, CollatzRunDescent.step_two_mul, ih]
    simp

/-- One more step adds at most one odd step. -/
theorem oddCount_succ_le (n j : Nat) : oddCount n (j + 1) ≤ oddCount n j + 1 := by
  rw [CollatzRunDescent.oddCount_add_steps n j 1]
  have h1 : oddCount (iterate n j) 1 ≤ 1 := CollatzDescent.oddCount_le _ 1
  omega

/-- The count of odd steps passes through every value up to any value it reaches. -/
theorem exists_oddCount_eq_of_le (n a : Nat) :
    ∀ j, a ≤ oddCount n j → ∃ j', j' ≤ j ∧ oddCount n j' = a
  | 0, h => ⟨0, Nat.le_refl 0, by
      have h0 : oddCount n 0 = 0 := rfl
      omega⟩
  | j + 1, h => by
    rcases Nat.lt_or_ge (oddCount n j) a with h1 | h1
    · have h2 := oddCount_succ_le n j
      exact ⟨j + 1, Nat.le_refl _, by omega⟩
    · obtain ⟨j', hj', he⟩ := exists_oddCount_eq_of_le n a j h1
      exact ⟨j', by omega, he⟩

/-- If the first `t` terms are all at least `m`, each odd step multiplies by at most
`(3 + 1 / m) / 2` and each even step by `1 / 2`. -/
theorem two_pow_mul_iterate_le (m t n : Nat) (hm : ∀ i, i < t → m ≤ iterate n i) :
    2 ^ t * iterate n t * m ^ oddCount n t ≤ (3 * m + 1) ^ oddCount n t * n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have hn0 : m ≤ n := hm 0 (by omega)
    have h := ih (CollatzDescent.step n) (fun i hi => hm (i + 1) (by omega))
    rw [CollatzDescent.iterate_succ, CollatzDescent.oddCount_succ]
    generalize iterate (CollatzDescent.step n) t = X at h ⊢
    generalize oddCount (CollatzDescent.step n) t = q at h ⊢
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hs : 2 * CollatzDescent.step n = n := by
        simp only [CollatzDescent.step, ite_eq_left he]
        omega
      rw [ite_eq_left he, Nat.zero_add]
      calc 2 ^ (t + 1) * X * m ^ q = 2 * (2 ^ t * X * m ^ q) := by ring
        _ ≤ 2 * ((3 * m + 1) ^ q * CollatzDescent.step n) := Nat.mul_le_mul_left 2 h
        _ = (3 * m + 1) ^ q * (2 * CollatzDescent.step n) := by ring
        _ = (3 * m + 1) ^ q * n := by rw [hs]
    · have ho' : ¬ n % 2 = 0 := by omega
      have hs : 2 * CollatzDescent.step n = 3 * n + 1 := by
        simp only [CollatzDescent.step, ite_eq_right ho']
        omega
      rw [ite_eq_right ho']
      have hmn : m * (3 * n + 1) ≤ (3 * m + 1) * n := by nlinarith [hn0]
      calc 2 ^ (t + 1) * X * m ^ (1 + q) = 2 * m * (2 ^ t * X * m ^ q) := by ring
        _ ≤ 2 * m * ((3 * m + 1) ^ q * CollatzDescent.step n) := Nat.mul_le_mul_left _ h
        _ = (3 * m + 1) ^ q * (m * (2 * CollatzDescent.step n)) := by ring
        _ = (3 * m + 1) ^ q * (m * (3 * n + 1)) := by rw [hs]
        _ ≤ (3 * m + 1) ^ q * ((3 * m + 1) * n) := Nat.mul_le_mul_left _ hmn
        _ = (3 * m + 1) ^ (1 + q) * n := by ring

/-- A sequence that ends at or above its start has at least half of its steps odd: an odd step
at most doubles, and a halving halves. -/
theorem le_two_mul_oddCount {n : Nat} (hn : 0 < n) {j : Nat} (h : n ≤ iterate n j) :
    j ≤ 2 * oddCount n j := by
  have h1 := two_pow_mul_iterate_le 1 j n (fun i _ => iterate_pos hn i)
  have e : (3 * 1 + 1 : Nat) = 2 ^ 2 := rfl
  rw [Nat.one_pow, Nat.mul_one, e, ← Nat.pow_mul] at h1
  have h2 : 2 ^ j * n ≤ 2 ^ (2 * oddCount n j) * n :=
    Nat.le_trans (Nat.mul_le_mul_left _ h) h1
  have h3 : 2 ^ j ≤ 2 ^ (2 * oddCount n j) := Nat.le_of_mul_le_mul_right h2 hn
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h3

/-! ## Bounded and unbounded trajectories -/

/-- If the value at time `a` occurs again at time `b > a`, every value of the trajectory occurs
before time `b`. -/
theorem exists_lt_iterate_eq {n a b : Nat} (hab : a < b) (h : iterate n a = iterate n b)
    (i : Nat) : ∃ i', i' < b ∧ iterate n i = iterate n i' := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rcases Nat.lt_or_ge i b with hi | hi
    · exact ⟨i, hi, rfl⟩
    · have e : iterate n i = iterate n (a + (i - b)) := by
        have e1 : i = b + (i - b) := by omega
        conv_lhs => rw [e1, iterate_add, ← h, ← iterate_add]
      obtain ⟨i', hi', he⟩ := ih (a + (i - b)) (by omega)
      exact ⟨i', hi', e.trans he⟩

/-- An unbounded shortcut trajectory tends to infinity: it is eventually above every bound. -/
theorem eventually_gt_of_unbounded {n : Nat} (hunb : ∀ C, ∃ i, C < iterate n i) (B : Nat) :
    ∃ I, ∀ i, I ≤ i → B < iterate n i := by
  -- Two equal values make the trajectory bounded.
  have key : ∀ a b, a < b → iterate n a = iterate n b → False := by
    intro a b hab heq
    obtain ⟨C, hC⟩ := exists_bound_lt (fun i => iterate n i) b
    obtain ⟨i, hi⟩ := hunb C
    obtain ⟨i', hi', he⟩ := exists_lt_iterate_eq hab heq i
    have h1 : iterate n i' ≤ C := hC i' hi'
    omega
  by_contra hcon
  have hcon' : ∀ I, ∃ i, I ≤ i ∧ iterate n i ≤ B := by
    intro I
    by_contra h
    exact hcon ⟨I, fun i hi => by
      by_contra h2
      exact h ⟨i, hi, by omega⟩⟩
  -- Otherwise infinitely many times have a value at most `B`, and two of them the same value.
  have hinf : {i | iterate n i ≤ B}.Infinite :=
    Set.infinite_of_forall_exists_gt fun I => by
      obtain ⟨i, hi, hle⟩ := hcon' (I + 1)
      exact ⟨i, hle, by omega⟩
  obtain ⟨a, _, b, _, hab, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun i => iterate n i) (t := Set.Iic B) (fun i hi => hi) (Set.finite_Iic_nat B)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h heq
  · exact key b a h heq.symm

/-- An unbounded shortcut trajectory has, above every bound, a term that no later term
undercuts. -/
theorem exists_future_min {n : Nat} (hunb : ∀ C, ∃ i, C < iterate n i) (B : Nat) :
    ∃ i, B < iterate n i ∧ ∀ j, iterate n i ≤ iterate n (i + j) := by
  obtain ⟨I, hI⟩ := eventually_gt_of_unbounded hunb B
  classical
  -- The least value taken at or after time `I`.
  have hex : ∃ v, ∃ i, I ≤ i ∧ iterate n i = v := ⟨_, I, Nat.le_refl I, rfl⟩
  obtain ⟨i, hi, hv⟩ := Nat.find_spec hex
  refine ⟨i, hI i hi, fun j => ?_⟩
  have h1 : Nat.find hex ≤ iterate n (i + j) := Nat.find_min' hex ⟨i + j, by omega, rfl⟩
  omega

/-! ## Powers of 3 just below powers of 2 -/

/-- For every `N > 0` there are `a > 0` and arbitrarily large `b` with `3 ^ a < 2 ^ b` and
`3 ^ a / 2 ^ b ≥ 3 N / (3 N + 1)`. This is Lemma 3.1 of Rozier and Terracol with
`ε = 1 / (3 N + 1)`, from the vendored `RT.exists_infinite_pairs_approx`. -/
theorem exists_pow_three_near_pow_two (N L : Nat) (hN : 0 < N) :
    ∃ a b, 0 < a ∧ L ≤ b ∧ 3 ^ a < 2 ^ b ∧ 3 * N * 2 ^ b ≤ (3 * N + 1) * 3 ^ a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hε0 : (0 : ℝ) < 1 / (3 * N + 1) := by positivity
  have hε1 : (1 : ℝ) / (3 * N + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hinf := RT.exists_infinite_pairs_approx (1 / (3 * N + 1)) hε0 hε1
  obtain ⟨⟨a, b⟩, hp, hnot⟩ := hinf.exists_notMem_finset (Finset.range L ×ˢ Finset.range L)
  obtain ⟨ha, -, hlow, hup⟩ := hp
  simp only at ha hlow hup
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hlt : 3 ^ a < 2 ^ b := by
    have h1 : (3 : ℝ) ^ a < (2 : ℝ) ^ b := by rwa [div_lt_one h2pos] at hup
    exact_mod_cast h1
  have hab : a < b := by
    by_contra h
    have h1 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    omega
  have hLb : L ≤ b := by
    by_contra h
    apply hnot
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  refine ⟨a, b, ha, hLb, hlt, ?_⟩
  have h3 : 3 * (N : ℝ) * (2 : ℝ) ^ b ≤ (3 * N + 1) * (3 : ℝ) ^ a := by
    rw [lt_div_iff₀ h2pos] at hlow
    have e : (1 - 1 / (3 * (N : ℝ) + 1)) = 3 * N / (3 * N + 1) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlow
    linarith
  exact_mod_cast h3

/-! ## Theorem 3.2 and Corollary 3.3 for the vendored shortcut map -/

/-- A number above 1 that never falls below itself gives paradoxical sequences of unbounded
length, starting at numbers `2 ^ k * n`.

Take `a` and `b` with `3 ^ a < 2 ^ b` and `3 ^ a / 2 ^ b ≥ 3 n / (3 n + 1)`, and a time `j` by
which `n` has made exactly `a` odd steps. The first step is odd and gains the factor
`(3 n + 1) / (3 n)`, so `T^j n ≥ 3 ^ a / 2 ^ j * (3 n + 1) / (3 n) * n ≥ 2 ^ (b - j) * n`. If
`j ≥ b` the sequence from `n` itself is paradoxical; otherwise the one from `2 ^ (b - j) * n` is,
whose first `b - j` steps are halvings back to `n`. -/
theorem exists_paradoxical_of_forall_le {n : Nat} (hn : 1 < n) (h : ∀ j, n ≤ iterate n j)
    (L : Nat) :
    ∃ k j, L ≤ j ∧ 2 < 2 ^ k * n ∧ 3 ^ oddCount (2 ^ k * n) j < 2 ^ j ∧
      2 ^ k * n ≤ iterate (2 ^ k * n) j := by
  have hn0 : 0 < n := by omega
  -- `n` is odd: an even number falls below itself at once.
  have hodd : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h1 := h 1
      have h2 : iterate n 1 = n / 2 := by
        show CollatzDescent.step n = n / 2
        simp [CollatzDescent.step, he]
      omega
    · exact ho
  have hodd' : ¬ n % 2 = 0 := by omega
  have hn3 : 2 < n := by omega
  obtain ⟨a, b, ha, hLb, hlt, happ⟩ := exists_pow_three_near_pow_two n L hn0
  -- A time by which exactly `a` odd steps have been made.
  obtain ⟨j, -, hj⟩ := exists_oddCount_eq_of_le n a (2 * a) (by
    have h1 := le_two_mul_oddCount hn0 (h (2 * a))
    omega)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    rcases j with _ | j'
    · exfalso
      have h0 : oddCount n 0 = 0 := rfl
      omega
    · exact ⟨j', rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hs : 2 * CollatzDescent.step n = 3 * n + 1 := by
    simp only [CollatzDescent.step, ite_eq_right hodd']
    omega
  have hq' : oddCount (CollatzDescent.step n) j' = a' := by
    rw [CollatzDescent.oddCount_succ, ite_eq_right hodd'] at hj
    omega
  -- The first step, an odd one, is worth `3 * n + 1`, not just `3 * n`.
  have hkey : 3 ^ a' * (3 * n + 1) ≤ 2 ^ (j' + 1) * iterate n (j' + 1) := by
    have h1 := CollatzDescent.scaled_input_le_iterate (CollatzDescent.step n) j'
    rw [hq'] at h1
    calc 3 ^ a' * (3 * n + 1) = 2 * (3 ^ a' * CollatzDescent.step n) := by
          rw [← hs]
          ring
      _ ≤ 2 * (2 ^ j' * iterate (CollatzDescent.step n) j') := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (j' + 1) * iterate n (j' + 1) := by
          rw [CollatzDescent.iterate_succ]
          ring
  rcases Nat.lt_or_ge (j' + 1) b with hjb | hjb
  · -- Pad with `k = b - j` halvings in front.
    obtain ⟨k, rfl⟩ : ∃ k, b = k + (j' + 1) := ⟨b - (j' + 1), by omega⟩
    have hit : iterate (2 ^ k * n) (k + (j' + 1)) = iterate n (j' + 1) := by
      rw [iterate_add, CollatzRunDescent.iterate_two_pow_mul]
    have hoc : oddCount (2 ^ k * n) (k + (j' + 1)) = a' + 1 := by
      rw [CollatzRunDescent.oddCount_add_steps, CollatzRunDescent.iterate_two_pow_mul,
        oddCount_two_pow_mul, hj, Nat.zero_add]
    refine ⟨k, k + (j' + 1), hLb, ?_, ?_, ?_⟩
    · calc 2 < n := hn3
        _ = 1 * n := (Nat.one_mul n).symm
        _ ≤ 2 ^ k * n := Nat.mul_le_mul_right n (Nat.pow_pos (by decide))
    · rw [hoc]
      exact hlt
    · rw [hit]
      have h1 : 3 * (2 ^ (j' + 1) * (2 ^ k * n)) ≤ 3 * (2 ^ (j' + 1) * iterate n (j' + 1)) :=
        calc 3 * (2 ^ (j' + 1) * (2 ^ k * n)) = 3 * n * 2 ^ (k + (j' + 1)) := by ring
          _ ≤ (3 * n + 1) * 3 ^ (a' + 1) := happ
          _ = 3 * (3 ^ a' * (3 * n + 1)) := by ring
          _ ≤ 3 * (2 ^ (j' + 1) * iterate n (j' + 1)) := Nat.mul_le_mul_left 3 hkey
      have h2 := Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 3)
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))
  · -- Already long enough: the sequence from `n` itself.
    refine ⟨0, j' + 1, by omega, ?_, ?_, ?_⟩
    · rw [Nat.pow_zero, Nat.one_mul]
      exact hn3
    · rw [Nat.pow_zero, Nat.one_mul, hj]
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hjb)
    · rw [Nat.pow_zero, Nat.one_mul]
      exact h (j' + 1)

/-- If the lengths of the paradoxical sequences are bounded, the shortcut trajectory of every
positive number reaches 1. -/
theorem exists_iterate_eq_one_of_paradoxical_bound {B : Nat}
    (hF : ∀ n j, 2 < n → 3 ^ oddCount n j < 2 ^ j → n ≤ iterate n j → j ≤ B)
    {n : Nat} (hn : 0 < n) : ∃ t, iterate n t = 1 := by
  by_cases hunb : ∀ C, ∃ i, C < iterate n i
  · -- An unbounded trajectory has a term above 1 that is never undercut, and
    -- `exists_paradoxical_of_forall_le` then gives a paradoxical sequence longer than `B`.
    exfalso
    obtain ⟨i, h1, hmin⟩ := exists_future_min hunb 1
    obtain ⟨k, j, hL, h2, hlt, hle⟩ := exists_paradoxical_of_forall_le h1
      (fun j => by rw [← iterate_add]; exact hmin j) (B + 1)
    have h3 := hF _ j h2 hlt hle
    omega
  · -- A bounded trajectory repeats a value, which lies on a cycle; a cycle through a number
    -- above 2 gives paradoxical sequences as long as one likes.
    have hbdd : ∃ C, ∀ i, iterate n i ≤ C := by
      by_contra h
      exact hunb fun C => by
        by_contra h2
        exact h ⟨C, fun i => by
          by_contra h3
          exact h2 ⟨i, by omega⟩⟩
    obtain ⟨C, hC⟩ := hbdd
    have key : ∀ a b : Nat, a < b → iterate n a = iterate n b → ∃ t, iterate n t = 1 := by
      intro a b hab h
      have hper : iterate (iterate n a) (b - a) = iterate n a := by
        rw [← iterate_add, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
        exact h.symm
      have hpos := iterate_pos hn a
      rcases Nat.lt_or_ge 2 (iterate n a) with h2 | h2
      · exfalso
        have hper' := iterate_mul_of_iterate_eq hper (B + 1)
        have hlt := three_pow_lt_two_pow_of_iterate_eq hpos
          (Nat.mul_pos (by omega) (by omega : 0 < B + 1)) hper'
        have h3 := hF _ _ h2 hlt (Nat.le_of_eq hper'.symm)
        have h4 : B + 1 ≤ (b - a) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rcases (by omega : iterate n a = 1 ∨ iterate n a = 2) with h1 | h1
        · exact ⟨a, h1⟩
        · exact ⟨a + 1, by rw [iterate_add, h1]; rfl⟩
    let f : Fin (C + 2) → Fin (C + 1) := fun i => ⟨iterate n i, Nat.lt_succ_of_le (hC i)⟩
    obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hval : iterate n a = iterate n b := congrArg Fin.val hf
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact key a b h hval
    · exact key b a h hval.symm

/-! ## The statements of `Challenge.lean` -/

/-- A number above 2 that returns to itself after `p` shortcut steps starts a paradoxical
sequence at every positive multiple of `p`. -/
theorem isParadoxical_of_cycle (n p t : Nat) (hn : 2 < n) (hp : 0 < p) (ht : 0 < t)
    (hcyc : shortIter p n = n) : IsParadoxical n (p * t) := by
  rw [shortIter_eq_iterate] at hcyc
  rw [isParadoxical_iff]
  have hper := iterate_mul_of_iterate_eq hcyc t
  exact ⟨hn, three_pow_lt_two_pow_of_iterate_eq (by omega) (Nat.mul_pos hp ht) hper,
    Nat.le_of_eq hper.symm⟩

/-- Rozier and Terracol, Theorem 3.2: a number above 1 that never falls below itself gives
paradoxical sequences of unbounded length, starting at numbers of the form `2 ^ k * n`.

The power is written out with its instance. `Challenge.lean` imports nothing, so `2 ^ k` there is
the power of Lean's core library. In a file that imports Mathlib the same text is read through
Mathlib's algebraic hierarchy, which gives an equal term that is written differently, and the
comparator asks for the same term. The long form below is what `2 ^ k` means in
`Challenge.lean`. -/
theorem exists_isParadoxical_of_forall_le (n L : Nat) (hn : 1 < n)
    (h : ∀ j, n ≤ shortIter j n) :
    ∃ k j, L ≤ j ∧ IsParadoxical
      (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 k * n) j := by
  obtain ⟨k, j, hL, h2, hlt, hle⟩ := exists_paradoxical_of_forall_le hn
    (fun j => by rw [← shortIter_eq_iterate]; exact h j) L
  exact ⟨k, j, hL, (isParadoxical_iff _ _).mpr ⟨h2, hlt, hle⟩⟩

/-- Rozier and Terracol, Corollary 3.3: if the lengths of the paradoxical sequences are bounded,
as they are if there are only finitely many, every positive number reaches 1. -/
theorem conjecture_of_isParadoxical_bounded
    (h : ∃ B, ∀ n j, IsParadoxical n j → j ≤ B) : ∀ n, 0 < n → ReachesOne n := by
  obtain ⟨B, hB⟩ := h
  intro n hn
  obtain ⟨t, ht⟩ := exists_iterate_eq_one_of_paradoxical_bound (B := B)
    (fun m j h2 hlt hle => hB m j ((isParadoxical_iff m j).mpr ⟨h2, hlt, hle⟩)) hn
  exact (reachesOne_iff_exists_iterate hn).mpr ⟨t, ht⟩

end Collatz
