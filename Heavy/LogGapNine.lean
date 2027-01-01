/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EvanOman.Collatz.Theory.EffectiveLinearFormsAndPade
public import Collatz.LogGap

/-!
# The exponent-9 gap bound as `LogGap`

`two_log_power_bound_nine` of EvanOman/collatz-lean (vendored in `EvanOman/`, see
`EvanOman/PORTING.txt`) says `log (4/3) / K ^ 9 ≤ |S log 2 - K log 3|` for all natural `S` and
all `K ≥ 1`. Both signs of the linear form follow:

* `logGap_nine : LogGap (log (4/3)) 9` and `logGap_sub_nine : LogGap (log (4/3)) (179/20)`;
  the constant `log (4/3)` is the best any `LogGap c μ` can have (`le_log_four_thirds_of_logGap`,
  from `K = 1`, `L = 2`);
* `logGap_quarter_nine : LogGap (1/4) 9`, the same with a rational constant;
* `linearForm_lower_bound_neg_nine`: for `K > 0` and `2 ^ J < 3 ^ K`,
  `log (3/2) / K ^ 9 ≤ K log 3 - J log 2`, with equality at `K = J = 1`;
* `logGap_pade_of_nine` and `linearForm_lower_bound_neg_of_nine`: the new bounds imply the
  weaker ones with exponent 48 and constant `2 ^ (-3583)` that this repository proved before
  from the Padé estimate of the vendored `CollatzMCycles` library.

This file is in the `Heavy` library because the vendored files import all of Mathlib.
-/

@[expose] public section

namespace Collatz

open EvanOman.Collatz.Theory.EffectiveLinearFormsAndPade

/-- `LogGap` is monotone: a smaller constant and, since `K ≥ 1`, a larger exponent. -/
theorem LogGap.mono {c c' μ μ' : ℝ} (h : LogGap c μ) (hc : c' ≤ c) (hc' : 0 ≤ c')
    (hμ : μ ≤ μ') : LogGap c' μ' := by
  intro K L hK hKL
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < (K : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
  have hle : (K : ℝ) ^ μ ≤ (K : ℝ) ^ μ' := Real.rpow_le_rpow_of_exponent_le hK1 hμ
  calc c' / (K : ℝ) ^ μ' ≤ c' / (K : ℝ) ^ μ := div_le_div_of_nonneg_left hc' hpos hle
    _ ≤ c / (K : ℝ) ^ μ := div_le_div_of_nonneg_right hc hpos.le
    _ ≤ L * Real.log 2 - K * Real.log 3 := h K L hK hKL

/-- If `3 ^ K < 2 ^ L`, the linear form `L log 2 - K log 3` is positive. -/
theorem linearForm_pos {K L : ℕ} (h : 3 ^ K < 2 ^ L) : 0 < L * Real.log 2 - K * Real.log 3 := by
  have h' : (3 : ℝ) ^ K < (2 : ℝ) ^ L := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at this
  linarith

/-- The gap bound with exponent 9 and the best possible constant `log (4/3)`. -/
theorem logGap_nine : LogGap (Real.log (4 / 3)) 9 := by
  intro K L hK hKL
  have h := two_log_power_bound_nine L K hK
  rw [abs_of_pos (linearForm_pos hKL)] at h
  rwa [show ((9 : ℝ)) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The gap bound with exponent `179/20 = 8.95` and the constant `log (4/3)`. -/
theorem logGap_sub_nine : LogGap (Real.log (4 / 3)) (179 / 20) := by
  intro K L hK hKL
  have h := two_log_power_bound_sub_nine L K hK
  rwa [abs_of_pos (linearForm_pos hKL)] at h

/-- The gap bound with exponent 9 and the rational constant `1/4` (`log (4/3) > 1/4`). -/
theorem logGap_quarter_nine : LogGap (1 / 4) 9 := by
  refine logGap_nine.mono ?_ (by norm_num) le_rfl
  -- `log (4/3) ≥ 1 - 3/4 = 1/4`
  have h := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
  norm_num at h ⊢
  linarith

/-- No `LogGap c μ` has a constant above `log (4/3)`: take `K = 1`, `L = 2`. -/
theorem le_log_four_thirds_of_logGap {c μ : ℝ} (h : LogGap c μ) : c ≤ Real.log (4 / 3) := by
  have h1 := h 1 2 (by norm_num) (by norm_num)
  have e : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simpa [e] using h1

/-- The other sign: for `K > 0` and `2 ^ J < 3 ^ K`, `K log 3 - J log 2 ≥ log (3/2) / K ^ 9`.
The constant is attained at `K = J = 1`. -/
theorem linearForm_lower_bound_neg_nine (K J : ℕ) (hK : 0 < K) (h : 2 ^ J < 3 ^ K) :
    Real.log (3 / 2) / (K : ℝ) ^ 9 ≤ K * Real.log 3 - J * Real.log 2 := by
  have hΛ : 0 < (K : ℝ) * Real.log 3 - J * Real.log 2 := by
    have h' : (2 : ℝ) ^ J < (3 : ℝ) ^ K := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have habs : |(J : ℝ) * Real.log 2 - K * Real.log 3| = K * Real.log 3 - J * Real.log 2 := by
    rw [abs_sub_comm, abs_of_pos hΛ]
  rcases eq_or_ne K 1 with rfl | h1
  · -- `2 ^ J < 3` forces `J ≤ 1`
    have hJ : J ≤ 1 := by
      by_contra hJ
      have : 2 ^ 2 ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hJ' : (J : ℝ) ≤ 1 := by exact_mod_cast hJ
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)]
    simp only [Nat.cast_one, one_pow, div_one, one_mul]
    nlinarith
  · have hK2 : 2 ≤ K := by omega
    have h9 := two_log_power_bound_nine_of_two_le J K hK2
    rw [habs] at h9
    have hl : Real.log (3 / 2) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
    exact (div_le_div_of_nonneg_right hl hKpos.le).trans h9

/-- The new bound implies the weaker `LogGap ((1/2) ^ 3583) 48` (`logGap_pade`). -/
theorem logGap_pade_of_nine : LogGap ((1 / 2) ^ 3583) 48 := by
  refine logGap_quarter_nine.mono ?_ (by positivity) (by norm_num)
  calc ((1 / 2 : ℝ) ^ 3583) ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- The new negative-side bound implies the weaker one with `(1/2) ^ 3583 / K ^ 48`
(`linearForm_lower_bound_neg` in `Heavy/NearCycles.lean`). -/
theorem linearForm_lower_bound_neg_of_nine (K J : ℕ) (hK : 0 < K) (h : 2 ^ J < 3 ^ K) :
    (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ K * Real.log 3 - J * Real.log 2 := by
  refine le_trans ?_ (linearForm_lower_bound_neg_nine K J hK h)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
  have hle : (K : ℝ) ^ 9 ≤ (K : ℝ) ^ 48 := pow_le_pow_right₀ hK1 (by norm_num)
  have hc : (1 / 2 : ℝ) ^ 3583 ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
    calc (1 / 2 : ℝ) ^ 3583 ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 1 - (3 / 2 : ℝ)⁻¹ := by norm_num
      _ ≤ Real.log (3 / 2) := h
  calc (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ (1 / 2) ^ 3583 / (K : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left (by positivity) hpos hle
    _ ≤ Real.log (3 / 2) / (K : ℝ) ^ 9 := div_le_div_of_nonneg_right hc hpos.le

end Collatz
