/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.NearCycle

/-!
# Near-cycles, unconditionally: Lemma B.2 of Rozier and Terracol

A near-cycle is a shortcut trajectory with `shortIter j n = n + 1`. `Collatz/NearCycle.lean`
reduces Lemma B.2 of Rozier and Terracol (for `n ≠ 1`, such a trajectory is a paradoxical
sequence unless `j = n = 3`) to the claim that, with `q` the number of odd terms,
`2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` force `q = 2` and `j = 3`, and checks that
claim by a kernel computation for `q < 8192`. Here the rest of the claim is proved:

* `linearForm_lower_bound_neg`: for `K > 0` and `2 ^ J < 3 ^ K`, the gap `K log 3 - J log 2` is at
  least `2 ^ (-3583) / K ^ 48`. It is the weaker form (`linearForm_lower_bound_neg_of_nine`) of
  `linearForm_lower_bound_neg_nine` in `Heavy/LogGapNine.lean`, the other sign of the
  exponent-9 bound of EvanOman/collatz-lean, which bounds the absolute value of the linear form.
  It is kept in this weaker form because the kernel computation of `Collatz/NearCycle.lean` was
  sized for it.
* `three_pow_succ_le_of_near`: the two inequalities force `3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48`,
  hence `q < 8192`.
* `near_pow_eq`: the claim for every `q`.
* `isParadoxical_of_shortIter_eq_add_one`: Lemma B.2, for the third list.

Rozier and Terracol use instead the bound `|2 ^ j - 3 ^ q| > 2.56 ^ q / 2` for `q > 12` (their
Lemma B.1), which they derive from Ellison's Theorem 3 (1971) for `q > 18` and check numerically
for `13 ≤ q ≤ 18`; it is not proved here.
-/

@[expose] public section

namespace Collatz

/-- For `K > 0` and `2 ^ J < 3 ^ K`: `K log 3 − J log 2 ≥ 2⁻³⁵⁸³ / K ^ 48`. -/
theorem linearForm_lower_bound_neg (K J : ℕ) (hK : 0 < K) (h : 2 ^ J < 3 ^ K) :
    (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ K * Real.log 3 - J * Real.log 2 :=
  linearForm_lower_bound_neg_of_nine K J hK h

/-- If `0 < q`, `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q`, then
`3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48`. The gap `q log 3 - j log 2` is at most
`2 ^ q / (4 * 2 ^ j)` under these inequalities and at least `2 ^ (-3583) / q ^ 48` by
`linearForm_lower_bound_neg`. -/
theorem three_pow_succ_le_of_near {q j : ℕ} (hq : 0 < q) (h1 : 2 ^ j < 3 ^ q)
    (h2 : 4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q) : 3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48 := by
  have hlb := linearForm_lower_bound_neg q j hq h1
  -- `3 * 3 ^ q ≤ 4 * 2 ^ j`, as `2 ^ q ≤ 3 ^ q`.
  have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by norm_num) q
  have h34 : 3 ^ (q + 1) ≤ 4 * 2 ^ j := by
    rw [pow_succ]
    omega
  -- The same inequalities over the reals.
  have hP : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2r : 4 * (3 : ℝ) ^ q ≤ 4 * (2 : ℝ) ^ j + (2 : ℝ) ^ q := by exact_mod_cast h2
  set Λ := (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 with hΛ
  have hΛeq : Λ = Real.log ((3 : ℝ) ^ q / (2 : ℝ) ^ j) := by
    rw [Real.log_div (by positivity) hP.ne', Real.log_pow, Real.log_pow]
  have hlog : Λ ≤ (3 : ℝ) ^ q / (2 : ℝ) ^ j - 1 := by
    rw [hΛeq]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hΛP : 4 * (Λ * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ q := by
    have e : ((3 : ℝ) ^ q / (2 : ℝ) ^ j - 1) * (2 : ℝ) ^ j = (3 : ℝ) ^ q - (2 : ℝ) ^ j := by
      field_simp
    have : Λ * (2 : ℝ) ^ j ≤ (3 : ℝ) ^ q - (2 : ℝ) ^ j := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right hlog hP.le
    linarith
  -- Combine with the lower bound.
  have hA : (0 : ℝ) < (q : ℝ) ^ 48 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) < (2 : ℝ) ^ 3583 := by positivity
  generalize ((1 : ℝ) / 2) ^ 3583 = c at hlb e
  generalize hPdef : (2 : ℝ) ^ 3583 = P at e hp
  have h3 : 4 * (c / (q : ℝ) ^ 48 * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ q := by
    have := mul_le_mul_of_nonneg_right hlb hP.le
    linarith
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hA] at h3
  have h4 : 4 * (2 : ℝ) ^ j ≤ P * (2 : ℝ) ^ q * (q : ℝ) ^ 48 := by
    have h5 := mul_le_mul_of_nonneg_right h3 hp.le
    have e3 : 4 * (c * (2 : ℝ) ^ j) * P = 4 * (2 : ℝ) ^ j * (c * P) := by ring
    rw [e3, e, mul_one] at h5
    have e4 : (2 : ℝ) ^ q * (q : ℝ) ^ 48 * P = P * (2 : ℝ) ^ q * (q : ℝ) ^ 48 := by ring
    linarith
  rw [← hPdef, ← pow_add] at h4
  have h5 : (4 * 2 ^ j : ℕ) ≤ 2 ^ (3583 + q) * q ^ 48 := by exact_mod_cast h4
  omega

/-- For every `q`, the inequalities `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` hold only
for `q = 2` and `j = 3`. -/
theorem near_pow_eq {q j : ℕ} (h1 : 2 ^ j < 3 ^ q) (h2 : 4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q) :
    q = 2 ∧ j = 3 := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      simp at h1
    · exact h0
  exact near_pow_eq_of_lt (lt_8192_of_three_pow_succ_le (three_pow_succ_le_of_near hq h1 h2)) h1 h2

/-- Rozier and Terracol, Lemma B.2. -/
theorem isParadoxical_of_shortIter_eq_add_one {n j : ℕ} (hn : n ≠ 1)
    (h : shortIter j n = n + 1) (hex : ¬ (n = 3 ∧ j = 3)) : IsParadoxical n j :=
  isParadoxical_of_shortIter_eq_add_one_of_gap hn h hex near_pow_eq

end Collatz
