/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Collatz.CycleLength

/-!
# Cycles and the gap between powers of 2 and 3

A cycle with `K` odd steps and `L` halvings forces `L * log 2` to exceed `K * log 3` by very
little: at most `K / (3 * m)`, where `m` bounds the cycle from below. So any lower bound on that
gap bounds the least element of a cycle from above.

`LogGap c μ` names such a lower bound, `c / K ^ μ`. This file proves the implication and leaves
the hypothesis to its sources. With `μ = 13.3` it is a theorem of Rhin (1987), not proved here;
with that exponent the bound on cycles is weaker than `cycle_length_ge`. The implication is the
link through which any better bound on the gap acts: an irrationality exponent 2 for
`log 3 / log 2` would give the hypothesis for every `μ > 1`.
-/

@[expose] public section

namespace Collatz

/-- `LogGap c μ` says: whenever `3 ^ K < 2 ^ L` with `K > 0`, the gap `L * log 2 - K * log 3`
is at least `c / K ^ μ`. -/
def LogGap (c μ : ℝ) : Prop :=
  ∀ K L : ℕ, 0 < K → 3 ^ K < 2 ^ L → c / (K : ℝ) ^ μ ≤ L * Real.log 2 - K * Real.log 3

/-- Taking logarithms in the upper cycle inequality: the gap is at most `K / (3 * m)`. -/
theorem log_gap_le_of_pow_le {K L m : ℕ} (hm : 0 < m)
    (h : 2 ^ L * m ^ K ≤ (3 * m + 1) ^ K) :
    L * Real.log 2 - K * Real.log 3 ≤ K / (3 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : (2 : ℝ) ^ L * (m : ℝ) ^ K ≤ (3 * (m : ℝ) + 1) ^ K := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  have h1 : Real.log (3 * (m : ℝ) + 1) ≤ Real.log 3 + Real.log m + 1 / (3 * m) := by
    have h2 : Real.log ((3 * (m : ℝ) + 1) / (3 * m)) ≤ (3 * (m : ℝ) + 1) / (3 * m) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at h2
    have e : (3 * (m : ℝ) + 1) / (3 * m) - 1 = 1 / (3 * m) := by
      field_simp
      ring
    linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h3 := mul_le_mul_of_nonneg_left h1 hK
  have e2 : (K : ℝ) * (Real.log 3 + Real.log m + 1 / (3 * m))
      = K * Real.log 3 + K * Real.log m + K / (3 * m) := by ring
  linarith

/-- If the gap between `L * log 2` and `K * log 3` is at least `c / K ^ μ`, then every cycle of
length `k` contains a number that is at most `k ^ (μ + 1) / (3 * c)`. -/
theorem cycle_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (μ + 1) / (3 * c) := by
  by_contra hcon
  have hall : ∀ j, (k : ℝ) ^ (μ + 1) / (3 * c) < iter j n :=
    fun j => lt_of_not_ge (fun hle => hcon ⟨j, hle⟩)
  generalize hM : (k : ℝ) ^ (μ + 1) / (3 * c) = M at hall
  have hM0 : 0 ≤ M := by
    rw [← hM]
    positivity
  -- Every value on the cycle is at least `m`, the first whole number above `M`.
  have hmM : M < (⌊M⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one M
  have hm_le : ∀ j, ⌊M⌋₊ + 1 ≤ iter j n := by
    intro j
    have h1 : ⌊M⌋₊ < iter j n := (Nat.floor_lt hM0).mpr (hall j)
    omega
  generalize ⌊M⌋₊ + 1 = m at hmM hm_le
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have h1 : M < 0 := by simpa using hmM
      linarith
    · exact h0
  obtain ⟨hK, h3, h2⟩ := cycle_inequalities hn hk hcyc hm_le
  have hKL := oddSteps_add_evenSteps k n
  generalize oddSteps k n = K at hK h3 h2 hKL
  generalize evenSteps k n = L at h3 h2 hKL
  have hgap := h K L hK h3
  have hup := log_gap_le_of_pow_le hm0 h2
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hKμ : (0 : ℝ) < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hKpos μ
  have h4 : c / (K : ℝ) ^ μ ≤ K / (3 * m) := le_trans hgap hup
  have h5 : 3 * c * m ≤ (K : ℝ) ^ (μ + 1) := by
    rw [Real.rpow_add_one hKpos.ne']
    rw [div_le_div_iff₀ hKμ (by positivity)] at h4
    linarith
  have hKk : (K : ℝ) ≤ k := by exact_mod_cast (by omega : K ≤ k)
  have h6 : (K : ℝ) ^ (μ + 1) ≤ (k : ℝ) ^ (μ + 1) :=
    Real.rpow_le_rpow hKpos.le hKk (by linarith)
  have h7 : (m : ℝ) ≤ M := by
    rw [← hM, le_div_iff₀ (by positivity)]
    linarith
  linarith

end Collatz
