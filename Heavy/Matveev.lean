/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Matveev.StatementCheck
public import Collatz.LogGap

/-!
# The gap hypothesis from Matveev's theorem

`Collatz/LogGap.lean` proves that a lower bound `c / K ^ μ` on the gap between `L * log 2` and
`K * log 3` bounds the least element of a cycle. This file supplies such a bound, from Matveev's
theorem on linear forms in logarithms (E. M. Matveev, 2000, Corollary 2.3), in the form given by
Bugeaud, Mignotte and Siksek (Ann. of Math. 163, 2006, Theorem 9.4), as formalized in
jcobosmeta/lean-matveev-theorem (`Matveev.StatementCheck.two_three`, the case of the numbers 2
and 3). The result is a bound on cycles with no hypothesis.

The constants are explicit and enormous: the exponent is about `5.9 * 10 ^ 8`. The bound is far
weaker than what the classical measure of Rhin gives on paper, and than the exponent-9 bound
`logGap_nine` in `Heavy/LogGapNine.lean`, which is machine-checked here too. It is kept because it
rests on a general theorem: the same library would serve for pairs of numbers other than 2 and 3.

This library is not part of the default build, because it compiles the Matveev development.
-/

@[expose] public section

namespace Collatz

/-- The exponent that Matveev's theorem gives for the numbers 2 and 3. -/
noncomputable def matveevExponent : ℝ :=
  1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3)

/-- The constant that goes with it. -/
noncomputable def matveevConstant : ℝ :=
  Real.exp (-(matveevExponent + 1)) / 4 ^ matveevExponent

theorem matveevExponent_pos : 0 < matveevExponent := by
  unfold matveevExponent
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

theorem matveevConstant_pos : 0 < matveevConstant := by
  unfold matveevConstant
  positivity

/-- Matveev's theorem gives the gap hypothesis, with explicit constants. -/
theorem logGap_matveev : LogGap matveevConstant matveevExponent := by
  intro K L hK h3
  have hμ := matveevExponent_pos
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpow : (3 : ℝ) ^ K < (2 : ℝ) ^ L := by exact_mod_cast h3
  have hKL : K < L := by
    have h1 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 h3)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  generalize hG : (L : ℝ) * Real.log 2 - K * Real.log 3 = G
  have hGpos : 0 < G := by
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    rw [← hG]
    linarith
  have hexp : Real.exp G = (2 : ℝ) ^ L / (3 : ℝ) ^ K := by
    rw [← hG, Real.exp_sub, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  have hexp1 : 1 < Real.exp G := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hGpos
  have hKμ : (1 : ℝ) ≤ (K : ℝ) ^ matveevExponent := Real.one_le_rpow hK1 hμ.le
  have hc1 : matveevConstant / (K : ℝ) ^ matveevExponent ≤ 1 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ matveevExponent := Real.one_le_rpow (by norm_num) hμ.le
    have hc : matveevConstant ≤ 1 := by
      unfold matveevConstant
      rw [div_le_one (by positivity)]
      exact le_trans (Real.exp_le_one_iff.mpr (by linarith)) h4
    rw [div_le_one (by positivity)]
    linarith
  rcases le_or_gt 1 G with h1 | h1
  · exact le_trans hc1 h1
  · have hne : (2 : ℚ) ^ (L : ℤ) * 3 ^ (-(K : ℤ)) ≠ 1 := by
      intro h
      rw [zpow_neg, zpow_natCast, zpow_natCast, mul_inv_eq_one₀ (by positivity)] at h
      have h2 : (2 : ℕ) ^ L = 3 ^ K := by exact_mod_cast h
      omega
    have key := Matveev.StatementCheck.two_three (L : ℤ) (-(K : ℤ)) hne
    have hmax : max |(L : ℤ)| |(-(K : ℤ))| = (L : ℤ) := by
      rw [abs_neg, Nat.abs_cast, Nat.abs_cast]
      exact max_eq_left (by exact_mod_cast hKL.le)
    rw [hmax] at key
    have hval : (2 : ℝ) ^ (L : ℤ) * 3 ^ (-(K : ℤ)) = Real.exp G := by
      rw [hexp, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [hval, abs_of_pos (by linarith)] at key
    have hkey : -(matveevExponent * (1 + Real.log L)) < Real.log (Real.exp G - 1) := by
      have e : matveevExponent * (1 + Real.log L)
          = 1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (1 + Real.log ((L : ℤ) : ℝ))
            * (Real.log 2 * Real.log 3) := by
        unfold matveevExponent
        push_cast
        ring
      rw [e]
      exact key
    have hx : Real.exp (-(matveevExponent * (1 + Real.log L))) < Real.exp G - 1 := by
      have h2 := Real.exp_lt_exp.mpr hkey
      rwa [Real.exp_log (by linarith)] at h2
    have hsplit : Real.exp (-(matveevExponent * (1 + Real.log L)))
        = Real.exp (-matveevExponent) / (L : ℝ) ^ matveevExponent := by
      rw [Real.rpow_def_of_pos hLpos, ← Real.exp_sub]
      congr 1
      ring
    have hup : Real.exp G - 1 ≤ G * Real.exp 1 := by
      have h5 := Real.add_one_le_exp (-G)
      have h6 : Real.exp G * Real.exp (-G) = 1 := by
        rw [← Real.exp_add]
        simp
      have h7 : Real.exp G ≤ Real.exp 1 := Real.exp_le_exp.mpr h1.le
      have h8 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos G).le
      have h9 := mul_le_mul_of_nonneg_left h7 hGpos.le
      nlinarith
    have he3 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hL4 : L ≤ 4 * K := by
      have h8 : Real.exp G < 3 := lt_of_le_of_lt (Real.exp_le_exp.mpr h1.le) he3
      rw [hexp, div_lt_iff₀ (by positivity)] at h8
      have h9 : (2 : ℕ) ^ L < 3 ^ (K + 1) := by
        have h10 : (2 : ℝ) ^ L < 3 ^ (K + 1) := by
          rw [pow_succ]
          linarith
        exact_mod_cast h10
      have h10 : 3 ^ (K + 1) ≤ 2 ^ (2 * (K + 1)) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by norm_num) _
      have h11 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_lt_of_le h9 h10)
      omega
    have hLμ : (L : ℝ) ^ matveevExponent
        ≤ 4 ^ matveevExponent * (K : ℝ) ^ matveevExponent := by
      rw [← Real.mul_rpow (by norm_num) hKpos.le]
      exact Real.rpow_le_rpow hLpos.le (by exact_mod_cast hL4) hμ.le
    have hLμpos : 0 < (L : ℝ) ^ matveevExponent := Real.rpow_pos_of_pos hLpos _
    have h11 : matveevConstant / (K : ℝ) ^ matveevExponent
        ≤ Real.exp (-(matveevExponent + 1)) / (L : ℝ) ^ matveevExponent := by
      unfold matveevConstant
      rw [div_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hLμpos hLμ
    have h12 : Real.exp (-(matveevExponent + 1)) / (L : ℝ) ^ matveevExponent * Real.exp 1
        = Real.exp (-matveevExponent) / (L : ℝ) ^ matveevExponent := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    have h13 : Real.exp (-(matveevExponent + 1)) / (L : ℝ) ^ matveevExponent < G := by
      have h14 : Real.exp (-(matveevExponent + 1)) / (L : ℝ) ^ matveevExponent * Real.exp 1
          < G * Real.exp 1 := by
        rw [h12, ← hsplit]
        linarith
      exact lt_of_mul_lt_mul_right h14 (Real.exp_pos 1).le
    linarith

/-- Every cycle of length `k` contains a number at most `k ^ (μ + 1) / (3 * c)`, for the explicit
`μ` and `c` above. No hypothesis. -/
theorem cycle_min_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (matveevExponent + 1) / (3 * matveevConstant) :=
  cycle_min_le_of_logGap matveevConstant_pos matveevExponent_pos.le logGap_matveev hn hk hcyc

end Collatz
