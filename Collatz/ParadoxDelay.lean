/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.ParadoxGap
public import Collatz.ParadoxCensus

/-!
# A logarithmic bound on the delay bounds the paradoxical sequences

Rozier and Terracol (*Paradoxical behavior in Collatz sequences*, 2026, Section 6) conjecture
that the delay of `n`, the least `k` with `T^k(n) = 1` for the shortcut map `T`, is at most
`α * log n` for every `n ≥ 2` (their Conjecture 6.2), and show that this would leave only finitely
many paradoxical sequences. Their argument uses Rhin's lower bound for `j * log 2 - q * log 3`;
here any polynomial lower bound does, in the form of the hypothesis `LogGap c μ`.

The argument. Let the `j` steps from `n` be paradoxical. By `isParadoxical_min_le_of_logGap` one
of the first `j` terms, `x`, is at most `j ^ (μ + 1) / (3 * c)`. The last term lies on the
trajectory of `x`, above 2, so before that trajectory reaches 1 (after which it stays at 1 and
2). A shortcut step at most doubles a number, so `n ≤ 2 ^ d * x` where `d ≤ α * log x` is the
delay of `x`; that is, `log n ≤ (α * log 2 + 1) * log x`. The last term is above 2, so `j` is
below the delay of `n`, and `j ≤ α * log n`. Together, `j` is at most a constant times `log j`
plus a constant, which bounds `j`.

The paper's route is the same in substance: it takes the least odd term `m` in place of `x`,
bounds the largest term by `m ^ β` (the consequence of Conjecture 6.2 that it states), and
feeds `j < α * log n` into the gap inequality of its Corollary 4.3 before applying Rhin's bound.
No explicit bound on `j` is computed here.

* `isParadoxical_bounded_of_logGap_of_delay`: the statement of `Challenge/Analytic.lean`.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate)

/-- A shortcut step at most doubles a number. -/
private theorem shortStep_le_two_mul (n : ℕ) : shortStep n ≤ 2 * n := by
  unfold shortStep
  split <;> omega

/-- `a + b` shortcut steps are `a` steps followed by `b` steps. -/
private theorem shortIter_add (a b n : ℕ) : shortIter (a + b) n = shortIter b (shortIter a n) := by
  rw [shortIter_eq_iterate, shortIter_eq_iterate, shortIter_eq_iterate, iterate_add]

/-- `k` shortcut steps multiply a number by at most `2 ^ k`. -/
private theorem shortIter_le_two_pow_mul : ∀ (k m : ℕ), shortIter k m ≤ 2 ^ k * m
  | 0, m => by simp [shortIter]
  | k + 1, m => by
    show shortIter k (shortStep m) ≤ 2 ^ (k + 1) * m
    calc shortIter k (shortStep m) ≤ 2 ^ k * shortStep m := shortIter_le_two_pow_mul k _
      _ ≤ 2 ^ k * (2 * m) := Nat.mul_le_mul_left _ (shortStep_le_two_mul m)
      _ = 2 ^ (k + 1) * m := by ring

/-- If `x` reaches 1 after `k` shortcut steps and its `t`-th term is above 2, then `t < k`, and
that term is at most `2 ^ k * x`. -/
private theorem lt_and_le_of_shortIter_eq_one {x k t : ℕ} (hk : shortIter k x = 1)
    (ht : 2 < shortIter t x) : t < k ∧ shortIter t x ≤ 2 ^ k * x := by
  have htk : t < k := by
    by_contra hcon
    have e : shortIter t x = shortIter (t - k) (shortIter k x) := by
      rw [← shortIter_add]
      congr 1
      omega
    rw [e, hk] at ht
    have := shortIter_le_two (t - k) 1 (by norm_num)
    omega
  refine ⟨htk, le_trans (shortIter_le_two_pow_mul t x) ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) htk.le)

/-- A number that is at most a constant times its logarithm, plus a constant, is bounded:
from `t ≤ A * log t + D` with `A ≥ 0` and `t > 0` follows `t ≤ 2 * (A * log (2 * A + 1) + D)`. -/
private theorem le_of_le_mul_log_add {A D t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (h : t ≤ A * Real.log t + D) : t ≤ 2 * (A * Real.log (2 * A + 1) + D) := by
  have hs : 0 < 2 * A + 1 := by linarith
  have h1 : Real.log (t / (2 * A + 1)) ≤ t / (2 * A + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at h1
  have h2 : A * Real.log t ≤ A * (t / (2 * A + 1) + Real.log (2 * A + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have h3 : A * (t / (2 * A + 1)) ≤ t / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hs (by norm_num)]
    nlinarith
  nlinarith

/-! ## The statement of `Challenge/Analytic.lean` -/

/-- **Conditional on `LogGap c μ` and on a logarithmic bound on the delay.** If every `n ≥ 2`
reaches 1 within `α * log n` shortcut steps, then the lengths of the paradoxical sequences are
bounded. -/
theorem isParadoxical_bounded_of_logGap_of_delay {c μ α : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ)
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  -- `α > 0`, because 2 needs one step.
  obtain ⟨k₂, hk₂, hk₂1⟩ := hd 2 (by norm_num)
  have hk₂pos : 1 ≤ k₂ := by
    rcases k₂ with _ | k
    · simp [shortIter] at hk₂1
    · omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 < α := by
    have h1 : (1 : ℝ) ≤ α * Real.log 2 := by
      have : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂pos
      have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [e] at hk₂
      linarith
    by_contra hneg
    have : α * Real.log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le
    linarith
  set β := α * Real.log 2 + 1 with hβ
  have hβpos : 0 < β := by positivity
  set A := α * β * (μ + 1) with hA
  set D := α * β * (-Real.log (3 * c)) with hD
  have hA0 : 0 ≤ A := by positivity
  refine ⟨⌈2 * (A * Real.log (2 * A + 1) + D)⌉₊, ?_⟩
  intro n j hp
  obtain ⟨i, hij, hx⟩ := isParadoxical_min_le_of_logGap hc hμ h hp
  obtain ⟨hn2, hlt, hle⟩ := hp
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp at hlt
    · omega
  set x := shortIter i n with hxdef
  have hjx : shortIter (j - i) x = shortIter j n := by
    rw [hxdef, ← shortIter_add]
    congr 1
    omega
  have hlast : 2 < shortIter (j - i) x := by omega
  have hx2 : 1 < x := by
    by_contra hcon
    have := shortIter_le_two (j - i) x (by omega)
    omega
  -- The delay bounds for `x` and for `n`.
  obtain ⟨kx, hkx, hkx1⟩ := hd x hx2
  have hnx : n ≤ 2 ^ kx * x :=
    le_trans hle (hjx ▸ (lt_and_le_of_shortIter_eq_one hkx1 hlast).2)
  obtain ⟨kn, hkn, hkn1⟩ := hd n (by omega)
  have hjkn : j < kn := (lt_and_le_of_shortIter_eq_one (t := j) hkn1 (by omega)).1
  -- Logarithms.
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hlogn : Real.log n ≤ kx * Real.log 2 + Real.log x := by
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ kx * x := by exact_mod_cast hnx
    have := Real.log_le_log hnpos hcast
    rwa [Real.log_mul (by positivity) hxpos.ne', Real.log_pow] at this
  have hlogx : Real.log x ≤ (μ + 1) * Real.log j - Real.log (3 * c) := by
    have := Real.log_le_log hxpos hx
    rwa [Real.log_div (by positivity) (by positivity), Real.log_rpow hjpos] at this
  have h1 : (kx : ℝ) * Real.log 2 ≤ α * Real.log x * Real.log 2 :=
    mul_le_mul_of_nonneg_right hkx hlog2.le
  have h2 : (j : ℝ) < kn := by exact_mod_cast hjkn
  have h3 : α * Real.log n ≤ α * (β * Real.log x) := by
    apply mul_le_mul_of_nonneg_left _ hα.le
    rw [hβ]
    nlinarith
  have h4 : α * (β * Real.log x) ≤ α * (β * ((μ + 1) * Real.log j - Real.log (3 * c))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogx hβpos.le) hα.le
  have h5 : (j : ℝ) ≤ A * Real.log j + D := by
    have e : α * (β * ((μ + 1) * Real.log j - Real.log (3 * c))) = A * Real.log j + D := by
      rw [hA, hD]
      ring
    linarith
  have h6 := le_of_le_mul_log_add hA0 hjpos h5
  exact_mod_cast le_trans h6 (Nat.le_ceil _)

end Collatz
