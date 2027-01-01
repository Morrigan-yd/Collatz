/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Collatz.LowerBound

/-!
# Sequences whose terms are all different

Theorem 2.6 of O. Rozier (*The 3x+1 problem: a lower bound hypothesis*, 2017): if the terms
`n, T n, …, T^j n` are all different and `q` of the first `j` are odd, then
`n ≥ j ^ (-1/6) * 2 ^ j / 3 ^ q`; if moreover the ratio `q / j` is at most
`r_H = 0.6090…`, where `H (r_H) = r_H * log₂ 3`, then `n ≥ j ^ (-1/6) * 2 ^ ((1 - H (q / j)) * j)`,
which is the bound of his hypothesis with `C = 1/6`.

The proof is his. Each odd step multiplies by `(3 + 1 / m) / 2` and each even step by `1 / 2`,
so `2 ^ j * T^j n = n * 3 ^ q * ∏ (1 + 1 / (3 * m))` over the odd terms `m`. These are different
odd numbers, none of them 1 (unless every term is odd), so the `i`-th smallest is at least
`2 * i + 1` and the product is at most `∏_{i = 1}^{q} (1 + 1 / (6 * i + 3))`, whose sixth power
is at most `q + 1 ≤ j`. Rozier bounds the same product through a harmonic sum and Euler's
constant and needs `q / j ≤ 1 / log₂ 3` for it; the bound `q + 1` used here comes from the
polynomial inequality `(q + 1) * (6 * q + 10) ^ 6 ≤ (q + 2) * (6 * q + 9) ^ 6` by induction, and
needs no such condition. (Without it the bound is weaker than `n ≥ 1` anyway.)

The statements are written with the power of Lean's core library spelled out, as in
`Collatz/Paradox.lean`, because they are compared with `Challenge.lean`, which imports nothing.
-/

@[expose] public section

namespace Collatz

open Finset

/-! ## The trajectory, step by step from the end -/

private theorem shortIter_succ' (j n : ℕ) : shortIter (j + 1) n = shortStep (shortIter j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (shortStep n)

private theorem shortIter_add (a b n : ℕ) : shortIter (a + b) n = shortIter a (shortIter b n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, shortIter_succ, ih, shortIter_succ]

/-- The number of odd terms, as a sum. -/
theorem shortOdd_eq_sum (j n : ℕ) : shortOdd j n = ∑ i ∈ range j, shortIter i n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [shortOdd_succ, ih (shortStep n), Finset.sum_range_succ']
    simp only [shortIter_succ]
    have h : (if n % 2 = 0 then 0 else 1) = shortIter 0 n % 2 := by
      show _ = n % 2
      split <;> omega
    rw [h, Nat.add_comm]

/-- The only number that the shortcut map sends to 1 is 2. -/
theorem eq_two_of_shortStep_eq_one {x : ℕ} (h : shortStep x = 1) : x = 2 := by
  unfold shortStep at h
  split at h <;> omega

/-- The factor by which a step multiplies, beyond `3 / 2` for an odd term and `1 / 2` for an
even one: `1 + 1 / (3 * x)` for odd `x`, and 1 for even `x`. -/
noncomputable def oddFactor (x : ℕ) : ℝ :=
  if x % 2 = 0 then 1 else 1 + 1 / (3 * (x : ℝ))

/-- Lemma 2.5 of Rozier (2017), after Eliahou (1993): after `j` steps, `n` has been multiplied
by `3 ^ q * ∏ (1 + 1 / (3 * m)) / 2 ^ j`, the product over the odd terms `m`. -/
theorem two_pow_mul_shortIter_eq (j n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ j * shortIter j n = n * 3 ^ shortOdd j n * ∏ i ∈ range j, oddFactor (shortIter i n) := by
  induction j generalizing n with
  | zero => simp [shortIter, shortOdd]
  | succ j ih =>
    have hT := shortStep_pos hn
    rw [shortIter_succ, shortOdd_succ, Finset.prod_range_succ', pow_succ, pow_add]
    simp only [shortIter_succ]
    rw [show shortIter 0 n = n from rfl]
    have h1 := ih (shortStep n) hT
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    generalize ∏ i ∈ range j, oddFactor (shortIter i (shortStep n)) = P at h1 ⊢
    by_cases he : n % 2 = 0
    · have hs : ((shortStep n : ℕ) : ℝ) * 2 = n := by
        have : shortStep n * 2 = n := by
          simp only [shortStep, ite_eq_left he]
          omega
        exact_mod_cast this
      have hf : oddFactor n = 1 := by simp [oddFactor, he]
      rw [hf, ite_eq_left he, pow_zero, one_mul, mul_one, ← hs]
      linear_combination 2 * h1
    · have hs : ((shortStep n : ℕ) : ℝ) * 2 = 3 * n + 1 := by
        have : shortStep n * 2 = 3 * n + 1 := by
          simp only [shortStep, ite_eq_right he]
          omega
        exact_mod_cast this
      have hf : oddFactor n = 1 + 1 / (3 * (n : ℝ)) := by simp [oddFactor, he]
      rw [hf, ite_eq_right he, pow_one]
      have e : (n : ℝ) * (3 * (1 + 1 / (3 * n))) = 3 * n + 1 := by
        field_simp
      calc (2 : ℝ) ^ j * 2 * shortIter j (shortStep n)
          = 2 * ((2 : ℝ) ^ j * shortIter j (shortStep n)) := by ring
        _ = 2 * (shortStep n * 3 ^ shortOdd j (shortStep n) * P) := by rw [h1]
        _ = ((shortStep n : ℕ) : ℝ) * 2 * (3 ^ shortOdd j (shortStep n) * P) := by ring
        _ = (n : ℝ) * (3 * (1 + 1 / (3 * n))) * (3 ^ shortOdd j (shortStep n) * P) := by
            rw [hs, e]
        _ = _ := by ring

/-! ## Distinct odd numbers above 1 -/

/-- A set of odd numbers from 3 up, all below the odd number `a ≥ 3`, has fewer than
`(a - 1) / 2` elements. -/
theorem two_mul_card_add_three_le (s : Finset ℕ) (a : ℕ) (ha : a % 2 = 1) (ha3 : 3 ≤ a)
    (hs : ∀ x ∈ s, x % 2 = 1 ∧ 3 ≤ x) (hlt : ∀ x ∈ s, x < a) : 2 * s.card + 3 ≤ a := by
  have h := Finset.card_le_card_of_injOn (fun x => (x - 1) / 2) (t := Finset.Ico 1 ((a - 1) / 2))
    (fun x hx => by
      have h1 := hs x hx
      have h2 := hlt x hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega)
    (fun x hx y hy hxy => by
      have h1 := hs x hx
      have h2 := hs y hy
      simp only at hxy
      omega)
  rw [Nat.card_Ico] at h
  omega

/-- For different odd numbers `m` from 3 up, `∏ (1 + 1 / (3 * m))` is at most its value at
`3, 5, …, 2 * q + 1`. -/
theorem prod_le_prod_range (s : Finset ℕ) (hs : ∀ x ∈ s, x % 2 = 1 ∧ 3 ≤ x) :
    ∏ m ∈ s, (1 + 1 / (3 * (m : ℝ))) ≤ ∏ k ∈ range s.card, (1 + 1 / (6 * (k : ℝ) + 9)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ x ∈ s, x % 2 = 1 ∧ 3 ≤ x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hna : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard := two_mul_card_add_three_le s a ha.1 ha.2 hs' hlt
    rw [Finset.prod_insert hna, Finset.card_insert_of_notMem hna, Finset.prod_range_succ,
      mul_comm]
    have hfac : 1 + 1 / (3 * (a : ℝ)) ≤ 1 + 1 / (6 * (s.card : ℝ) + 9) := by
      have h1 : (6 * (s.card : ℝ) + 9) ≤ 3 * a := by
        have : 6 * s.card + 9 ≤ 3 * a := by omega
        exact_mod_cast this
      have h2 : (0 : ℝ) < 6 * (s.card : ℝ) + 9 := by positivity
      have h3 := one_div_le_one_div_of_le h2 h1
      linarith
    apply mul_le_mul (ih hs') hfac (by positivity)
    exact Finset.prod_nonneg (fun k _ => by positivity)

/-- `(∏_{k < q} (1 + 1 / (6 * k + 9))) ^ 6 ≤ q + 1`. -/
theorem prod_range_pow_six_le (q : ℕ) :
    (∏ k ∈ range q, (1 + 1 / (6 * (k : ℝ) + 9))) ^ 6 ≤ q + 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h9 : (0 : ℝ) < 6 * q + 9 := by positivity
    have e : (1 : ℝ) + 1 / (6 * q + 9) = (6 * q + 10) / (6 * q + 9) := by
      field_simp
      ring
    rw [e, div_pow]
    have hpoly : ((q : ℝ) + 1) * (6 * q + 10) ^ 6 ≤ ((q : ℝ) + 1 + 1) * (6 * q + 9) ^ 6 := by
      have hd : ((q : ℝ) + 1 + 1) * (6 * q + 9) ^ 6 - ((q : ℝ) + 1) * (6 * q + 10) ^ 6
          = 3888 * q ^ 5 + 34560 * q ^ 4 + 121500 * q ^ 3 + 211644 * q ^ 2 + 182969 * q
            + 62882 := by ring
      have : (0 : ℝ) ≤ 3888 * q ^ 5 + 34560 * q ^ 4 + 121500 * q ^ 3 + 211644 * q ^ 2
          + 182969 * q + 62882 := by positivity
      linarith
    have hpos : (0 : ℝ) < (6 * q + 9) ^ 6 := by positivity
    have hP : (0 : ℝ) ≤ (∏ k ∈ range q, (1 + 1 / (6 * (k : ℝ) + 9))) ^ 6 := by
      apply pow_nonneg
      exact Finset.prod_nonneg (fun k _ => by positivity)
    push_cast
    rw [mul_div_assoc', div_le_iff₀ hpos]
    calc (∏ k ∈ range q, (1 + 1 / (6 * (k : ℝ) + 9))) ^ 6 * (6 * q + 10) ^ 6
        ≤ ((q : ℝ) + 1) * (6 * q + 10) ^ 6 := by gcongr
      _ ≤ ((q : ℝ) + 1 + 1) * (6 * q + 9) ^ 6 := hpoly

/-! ## Rozier's Theorem 2.6 -/

/-- If the first `j + 1` terms are all different and not all of the first `j` are odd, none of
the odd ones among the first `j` is 1. -/
theorem three_le_of_distinct {n j i : ℕ} (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n)
    (hq : shortOdd j n < j) (hi : i < j) (hodd : shortIter i n % 2 = 1) : 3 ≤ shortIter i n := by
  by_contra hlt
  have h1 : shortIter i n = 1 := by omega
  have h2 : shortIter (i + 1) n = 2 := by rw [shortIter_succ', h1]; rfl
  rcases Nat.lt_or_ge (i + 1) j with h3 | h3
  · -- `1, 2, 1` would repeat a term.
    apply hd i (i + 2) (by omega) (by omega)
    rw [show i + 2 = (i + 1) + 1 from rfl, shortIter_succ', h2, h1]
    rfl
  · rcases i with _ | i
    · -- `j = 1` and `n = 1`, whose only term is odd.
      have hj : j = 1 := by omega
      subst hj
      have : shortOdd 1 n = 1 := by
        rw [shortOdd_succ]
        have : n % 2 = 1 := hodd
        simp [this]
        rfl
      omega
    · -- The term before 1 is 2, as is the term after it.
      have h4 : shortIter i n = 2 := by
        apply eq_two_of_shortStep_eq_one
        rw [← shortIter_succ', h1]
      exact hd i (i + 2) (by omega) (by omega) (h4.trans h2.symm)

/-- Rozier (2017), Theorem 2.6, first part, with `^` read through Mathlib; the statement of
`Challenge.lean` is `two_pow_le_of_distinct` below. -/
theorem two_pow_le_of_distinct' (n j : ℕ) (hn : 0 < n) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n) :
    2 ^ (6 * j) ≤ j * 3 ^ (6 * shortOdd j n) * n ^ 6 := by
  have hqj := shortOdd_le j n
  rcases Nat.eq_or_lt_of_le hqj with hq | hq
  · -- Every term odd: `3 ^ j` alone is enough.
    rw [hq]
    calc 2 ^ (6 * j) ≤ 3 ^ (6 * j) := Nat.pow_le_pow_left (by decide) _
      _ = 1 * 3 ^ (6 * j) * 1 := by ring
      _ ≤ j * 3 ^ (6 * j) * n ^ 6 := by
        gcongr
        · exact hj
        · exact Nat.one_le_pow _ _ hn
  -- The odd terms, as a set.
  set I := (range j).filter (fun i => ¬ shortIter i n % 2 = 0) with hI
  set S := I.image (fun i => shortIter i n) with hS
  have hinj : Set.InjOn (fun i => shortIter i n) I := by
    intro a ha b hb hab
    simp only [hI, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hd a b h (by omega) hab
    · exact hd b a h (by omega) hab.symm
  have hcard : S.card = shortOdd j n := by
    rw [hS, Finset.card_image_of_injOn hinj, hI, Finset.card_filter, shortOdd_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  have hSodd : ∀ x ∈ S, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    simp only [hS, hI, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, hodd⟩, rfl⟩ := hx
    exact ⟨by omega, three_le_of_distinct hd hq hi (by omega)⟩
  -- The product over the steps is the product over the set of odd terms.
  have hprod : ∏ i ∈ range j, oddFactor (shortIter i n) = ∏ m ∈ S, (1 + 1 / (3 * (m : ℝ))) := by
    rw [hS, Finset.prod_image hinj, hI, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : shortIter i n % 2 = 0 <;> simp [oddFactor, h]
  have hid := two_pow_mul_shortIter_eq j n hn
  rw [hprod] at hid
  have hP := prod_le_prod_range S hSodd
  rw [hcard] at hP
  have hP6 := prod_range_pow_six_le (shortOdd j n)
  have hP0 : (0 : ℝ) ≤ ∏ m ∈ S, (1 + 1 / (3 * (m : ℝ))) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  generalize hq' : shortOdd j n = q at hP hP6 hid hq ⊢
  generalize ∏ m ∈ S, (1 + 1 / (3 * (m : ℝ))) = P at hid hP hP0
  generalize ∏ k ∈ range q, (1 + 1 / (6 * (k : ℝ) + 9)) = Q at hP hP6
  have hT : (1 : ℝ) ≤ shortIter j n := by exact_mod_cast shortIter_pos hn j
  have h2 : (2 : ℝ) ^ j ≤ n * 3 ^ q * P := by
    rw [← hid]
    have : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith
  have hP6' : P ^ 6 ≤ j := by
    calc P ^ 6 ≤ Q ^ 6 := pow_le_pow_left₀ hP0 hP 6
      _ ≤ q + 1 := hP6
      _ ≤ j := by exact_mod_cast hq
  have hreal : (2 : ℝ) ^ (6 * j) ≤ j * 3 ^ (6 * q) * n ^ 6 := by
    calc (2 : ℝ) ^ (6 * j) = ((2 : ℝ) ^ j) ^ 6 := by rw [mul_comm 6 j, pow_mul]
      _ ≤ (n * 3 ^ q * P) ^ 6 := pow_le_pow_left₀ (by positivity) h2 6
      _ = P ^ 6 * (3 ^ (6 * q) * n ^ 6) := by ring
      _ ≤ j * (3 ^ (6 * q) * n ^ 6) := by gcongr
      _ = j * 3 ^ (6 * q) * n ^ 6 := by ring
  exact_mod_cast hreal

/-- A number whose first `j > 0` shortcut terms after it are all different from each other and
from it is positive: 0 is a fixed point. -/
theorem pos_of_distinct (n j : Nat) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact absurd (by decide : shortIter 0 0 = shortIter 1 0) (hd 0 1 Nat.zero_lt_one hj)
  · exact h

/-- Rozier (2017), Theorem 2.6, first part: if the terms `n, T n, …, T^j n` of `n`, `j > 0`, are
all different and `q` of the first `j` are odd, then `n ≥ j ^ (-1/6) * 2 ^ j / 3 ^ q`, in whole
numbers `2 ^ (6 * j) ≤ j * 3 ^ (6 * q) * n ^ 6`. Such an `n` is positive (`pos_of_distinct`).

The power is written out with its instance, as in `Collatz/Paradox.lean`: this is what `^`
means in `Challenge.lean`, which imports nothing. -/
theorem two_pow_le_of_distinct (n j : Nat) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (6 * j) ≤
      j * @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
        (6 * shortOdd j n) *
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) n 6 :=
  two_pow_le_of_distinct' n j (pos_of_distinct n j hj hd) hj hd

/-- Rozier (2017), Theorem 2.6, second part, with `^` read through Mathlib; the statement of
`Challenge.lean` is `entropy_le_of_distinct` below. -/
theorem entropy_le_of_distinct' (n j : Nat) (hn : 0 < n) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n)
    (hH : 3 ^ shortOdd j n * shortOdd j n ^ shortOdd j n *
      (j - shortOdd j n) ^ (j - shortOdd j n) ≤ j ^ j) :
    (2 ^ j * shortOdd j n ^ shortOdd j n * (j - shortOdd j n) ^ (j - shortOdd j n)) ^ 6
      ≤ j * (n * j ^ j) ^ 6 := by
  have h1 := two_pow_le_of_distinct' n j hn hj hd
  generalize shortOdd j n = q at h1 hH ⊢
  generalize j - q = r at hH ⊢
  have hA : (2 ^ j * q ^ q * r ^ r) ^ 6 = 2 ^ (6 * j) * (q ^ q * r ^ r) ^ 6 := by
    rw [Nat.mul_assoc, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm j 6]
  have hB : 3 ^ (6 * q) * (q ^ q * r ^ r) ^ 6 = (3 ^ q * q ^ q * r ^ r) ^ 6 := by
    rw [Nat.mul_assoc (3 ^ q), Nat.mul_pow (3 ^ q), ← Nat.pow_mul, Nat.mul_comm q 6]
  calc (2 ^ j * q ^ q * r ^ r) ^ 6 = 2 ^ (6 * j) * (q ^ q * r ^ r) ^ 6 := hA
    _ ≤ j * 3 ^ (6 * q) * n ^ 6 * (q ^ q * r ^ r) ^ 6 := Nat.mul_le_mul_right _ h1
    _ = j * n ^ 6 * (3 ^ (6 * q) * (q ^ q * r ^ r) ^ 6) := by ring
    _ = j * n ^ 6 * (3 ^ q * q ^ q * r ^ r) ^ 6 := by rw [hB]
    _ ≤ j * n ^ 6 * (j ^ j) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 6)
    _ = j * (n * j ^ j) ^ 6 := by ring

/-- Rozier (2017), Theorem 2.6, second part: if moreover
`3 ^ q * q ^ q * (j - q) ^ (j - q) ≤ j ^ j`, which says `H (q / j) ≥ (q / j) * log₂ 3` and
holds exactly when `q / j ≤ r_H = 0.6090…`, then `n ≥ j ^ (-1/6) * 2 ^ ((1 - H (q / j)) * j)`:
the bound of the lower bound hypothesis with `C = 1/6`. The powers are written out as above. -/
theorem entropy_le_of_distinct (n j : Nat) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n)
    (hH : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
        (shortOdd j n) *
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (shortOdd j n)
        (shortOdd j n) *
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
        (j - shortOdd j n) (j - shortOdd j n) ≤
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) j j) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
      (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 j *
        @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (shortOdd j n)
          (shortOdd j n) *
        @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          (j - shortOdd j n) (j - shortOdd j n)) 6 ≤
      j * @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
        (n * @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) j j) 6 :=
  entropy_le_of_distinct' n j (pos_of_distinct n j hj hd) hj hd hH
end Collatz
