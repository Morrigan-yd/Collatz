/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecificLimits.Normed
public import Collatz.Descent
public import Collatz.Paradox
public import Collatz.HalfOdd

/-!
# Rozier's lower bound hypothesis

O. Rozier (*The 3x+1 problem: a lower bound hypothesis*, Funct. Approx. Comment. Math. 56
(2017), 7–23; arXiv:1510.01610) conjectures that a number `n` whose first `j` shortcut terms
have `q` odd ones satisfies `n ≥ j ^ (-C) * 2 ^ ((1 - H (q / j)) * j)`, with `H` the binary
entropy function and `C` a constant (`EntropyBound`, `LowerBoundHypothesis`). This file proves:

* `conjecture_of_lowerBoundHypothesis`: the hypothesis implies the Collatz conjecture (his
  Lemma 3.1);
* `entropyBound_zero_of_two_mul_shortOdd_le`: the bound holds, with `C = 0`, for every pattern
  with at most half of its terms odd (his remark before Lemma 2.4).

The proof of the first follows Rozier's. A number `m > 1` that never falls below itself is odd,
so at least 3, and every term of its trajectory is at least `m`; so each odd step multiplies by
at most `(3 + 1 / m) / 2 ≤ 5 / 3` and `2 ^ j * 3 ^ q ≤ 10 ^ q`, which puts the ratio `q / j`
above `log 2 / log (10 / 3) = 0.5757…`. There the entropy is below 1 by a fixed amount, and the
bound `j ^ (-C) * 2 ^ ((1 - H) * j)` grows without limit, while `m` stays where it is. Rozier
uses the value of `H` at that ratio; here the entropy is bounded by Gibbs' inequality against
the distribution `(3 / 5, 2 / 5)` instead (`gibbs_three_two_five`), which keeps every step an
inequality between whole numbers. What comes out is `128 ^ j ≤ 125 ^ j * (m * j ^ C) ^ 3` for
every `j ≥ 1`, which fails for large `j`.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

/-! ## Two inequalities about entropy -/

/-- Weighted AM–GM in the form used here: if `q * a + r * b = q + r` for positive `a` and `b`,
then `a ^ q * b ^ r ≤ 1`. -/
theorem pow_mul_pow_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q r : ℕ)
    (h : q * a + r * b = q + r) : a ^ q * b ^ r ≤ 1 := by
  have hpos : 0 < a ^ q * b ^ r := by positivity
  have hlog : Real.log (a ^ q * b ^ r) ≤ 0 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) (Nat.cast_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) (Nat.cast_nonneg r)
    nlinarith
  calc a ^ q * b ^ r = Real.exp (Real.log (a ^ q * b ^ r)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
    _ = 1 := Real.exp_zero

/-- Gibbs' inequality against the distribution `(3 / 5, 2 / 5)`, for whole numbers:
`(q / j) ^ q * ((j - q) / j) ^ (j - q) ≥ (3 / 5) ^ q * (2 / 5) ^ (j - q)`. In terms of entropy:
`j * H (q / j) ≤ q * log₂ (5 / 3) + (j - q) * log₂ (5 / 2)`. -/
theorem gibbs_three_two_five (j q : ℕ) (hq : q ≤ j) :
    3 ^ q * 2 ^ (j - q) * j ^ j ≤ 5 ^ j * (q ^ q * (j - q) ^ (j - q)) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = q + r := ⟨j - q, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos q with h0 | hq0
  · subst h0
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)
  rcases Nat.eq_zero_or_pos r with h0 | hr0
  · subst h0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) q)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have key := pow_mul_pow_le_one (a := 3 * (q + r) / (5 * q)) (b := 2 * (q + r) / (5 * r))
    (by positivity) (by positivity) q r (by field_simp; ring)
  rw [div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)] at key
  have hreal : (3 : ℝ) ^ q * 2 ^ r * ((q : ℝ) + r) ^ (q + r)
      ≤ 5 ^ (q + r) * ((q : ℝ) ^ q * (r : ℝ) ^ r) := by
    calc (3 : ℝ) ^ q * 2 ^ r * ((q : ℝ) + r) ^ (q + r)
        = (3 * (q + r)) ^ q * (2 * (q + r)) ^ r := by rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ (5 * q) ^ q * (5 * r) ^ r := key
      _ = 5 ^ (q + r) * ((q : ℝ) ^ q * (r : ℝ) ^ r) := by rw [mul_pow, mul_pow, pow_add]; ring
  exact_mod_cast hreal

/-- `H (x) ≥ 2 * x` on `[0, 1 / 2]` (in bits; Mathlib's `binEntropy` is in nats), because `H` is
concave, `H 0 = 0` and `H (1 / 2) = 1`. -/
theorem two_mul_log_two_le_binEntropy {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2⁻¹) :
    2 * x * Real.log 2 ≤ Real.binEntropy x := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_refl 0, zero_le_one⟩)
    (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    (show (0 : ℝ) ≤ 1 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x by linarith)
    (show (1 - 2 * x) + 2 * x = 1 by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero,
    zero_add] at hc
  have e : 2 * x * 2⁻¹ = x := by ring
  rw [e] at hc
  exact hc

/-- `q * log q + (j - q) * log (j - q) = j * log j - j * H (q / j)` (in nats), for `q ≤ j`. -/
theorem log_mul_add_log_mul_eq {j q : ℝ} (hj : 0 < j) (hq : 0 ≤ q) (hqj : q ≤ j) :
    q * Real.log q + (j - q) * Real.log (j - q)
      = j * Real.log j - j * Real.binEntropy (q / j) := by
  have hj' : j ≠ 0 := hj.ne'
  have e1 : q * Real.log q = q * Real.log (q / j) + q * Real.log j := by
    rcases hq.lt_or_eq with hq0 | hq0
    · rw [Real.log_div hq0.ne' hj']
      ring
    · rw [← hq0]
      simp
  have e2 : (j - q) * Real.log (j - q) = (j - q) * Real.log ((j - q) / j) + (j - q) * Real.log j := by
    rcases (sub_nonneg.mpr hqj).lt_or_eq with hd | hd
    · rw [Real.log_div hd.ne' hj']
      ring
    · rw [← hd]
      simp
  have e3 : 1 - q / j = (j - q) / j := by field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  rw [e3, e1, e2]
  field_simp
  ring

/-- The integer form of `H (q / j) ≥ 2 * q / j` for `2 * q ≤ j`. -/
theorem four_pow_mul_le (j q : ℕ) (h : 2 * q ≤ j) :
    4 ^ q * (q ^ q * (j - q) ^ (j - q)) ≤ j ^ j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have hq : q = 0 := by omega
    subst hj hq
    decide
  have hqj : q ≤ j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hqr : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqjr : (q : ℝ) ≤ j := by exact_mod_cast hqj
  have hsub : ((j - q : ℕ) : ℝ) = (j : ℝ) - q := Nat.cast_sub hqj
  -- Positivity of the two sides, including the cases `0 ^ 0`.
  have hpow : ∀ x : ℕ, (0 : ℝ) < (x : ℝ) ^ x := by
    intro x
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      simp
    · exact pow_pos (by exact_mod_cast hx) x
  have hL : (0 : ℝ) < 4 ^ q * ((q : ℝ) ^ q * ((j - q : ℕ) : ℝ) ^ (j - q)) := by
    have := hpow q
    have := hpow (j - q)
    positivity
  have hR : (0 : ℝ) < (j : ℝ) ^ j := hpow j
  have hent := two_mul_log_two_le_binEntropy (x := q / j) (div_nonneg hqr hjr.le) (by
    rw [div_le_iff₀ hjr]
    have : (2 : ℝ) * q ≤ j := by exact_mod_cast h
    linarith)
  have hlog := log_mul_add_log_mul_eq hjr hqr hqjr
  have hreal : (4 : ℝ) ^ q * ((q : ℝ) ^ q * ((j - q : ℕ) : ℝ) ^ (j - q)) ≤ (j : ℝ) ^ j := by
    have hprod : (0 : ℝ) < (q : ℝ) ^ q * ((j - q : ℕ) : ℝ) ^ (j - q) :=
      mul_pos (hpow q) (hpow (j - q))
    rw [← Real.log_le_log_iff hL hR, Real.log_mul (by positivity) hprod.ne',
      Real.log_mul (hpow q).ne' (hpow (j - q)).ne', Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, hsub]
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [e4]
    have : (j : ℝ) * (2 * (q / j) * Real.log 2) = 2 * q * Real.log 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hent hjr.le]
  exact_mod_cast hreal

/-! ## The hypothesis implies the conjecture -/

/-- Along a shortcut trajectory that never falls below its start `m ≥ 3`, the first `j` terms
have `q` odd ones with `2 ^ j * 3 ^ q ≤ 10 ^ q`. -/
theorem two_pow_mul_three_pow_le {m : ℕ} (hm : 3 ≤ m) (hle : ∀ j, m ≤ shortIter j m) (j : ℕ) :
    2 ^ j * 3 ^ shortOdd j m ≤ 10 ^ shortOdd j m := by
  have h1 := two_pow_mul_iterate_le m j m
    (fun i _ => by rw [← shortIter_eq_iterate]; exact hle i)
  rw [← shortIter_eq_iterate, ← shortOdd_eq_oddCount] at h1
  generalize shortOdd j m = q at h1 ⊢
  have h4 : 2 ^ j * m ^ q ≤ (3 * m + 1) ^ q := by
    have : 2 ^ j * m ^ q * m ≤ (3 * m + 1) ^ q * m :=
      calc 2 ^ j * m ^ q * m = 2 ^ j * m * m ^ q := by ring
        _ ≤ 2 ^ j * shortIter j m * m ^ q := by gcongr; exact hle j
        _ ≤ (3 * m + 1) ^ q * m := h1
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hmq : 0 < m ^ q := by positivity
  have : 2 ^ j * 3 ^ q * m ^ q ≤ 10 ^ q * m ^ q :=
    calc 2 ^ j * 3 ^ q * m ^ q = 3 ^ q * (2 ^ j * m ^ q) := by ring
      _ ≤ 3 ^ q * (3 * m + 1) ^ q := by gcongr
      _ = (3 * (3 * m + 1)) ^ q := by rw [mul_pow]
      _ ≤ (10 * m) ^ q := Nat.pow_le_pow_left (by omega) q
      _ = 10 ^ q * m ^ q := by rw [mul_pow]
  exact Nat.le_of_mul_le_mul_right this hmq

/-- Under the bound with constant `C`, a trajectory that never falls below its start `m ≥ 3`
gives `128 ^ j ≤ 125 ^ j * (m * j ^ C) ^ 3` for every `j ≥ 1`. -/
theorem pow_le_of_entropyBound {m C : ℕ} (hm : 3 ≤ m) (hle : ∀ j, m ≤ shortIter j m) {j : ℕ}
    (hb : EntropyBound C m j) : 128 ^ j ≤ 125 ^ j * (m * j ^ C) ^ 3 := by
  have h5 := two_pow_mul_three_pow_le hm hle j
  have hqj := shortOdd_le j m
  unfold EntropyBound at hb
  generalize shortOdd j m = q at h5 hqj hb
  -- `2 ^ j * 8 ^ q ≤ 27 ^ q`, from `80 ≤ 81`.
  have h6 : 2 ^ j * 8 ^ q ≤ 27 ^ q := by
    have : 2 ^ j * 8 ^ q * 3 ^ q ≤ 27 ^ q * 3 ^ q :=
      calc 2 ^ j * 8 ^ q * 3 ^ q = 8 ^ q * (2 ^ j * 3 ^ q) := by ring
        _ ≤ 8 ^ q * 10 ^ q := by gcongr
        _ = 80 ^ q := by rw [← mul_pow]; norm_num
        _ ≤ 81 ^ q := Nat.pow_le_pow_left (by decide) q
        _ = 27 ^ q * 3 ^ q := by rw [← mul_pow]; norm_num
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have h7 := gibbs_three_two_five j q hqj
  -- `4 ^ j * 3 ^ q ≤ 5 ^ j * (m * j ^ C) * 2 ^ q`.
  have hA : 4 ^ j * 3 ^ q ≤ 5 ^ j * (m * j ^ C) * 2 ^ q := by
    have hjj : 0 < j ^ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        decide
      · positivity
    have e1 : 2 ^ (j - q) * 2 ^ q = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hqj]
    have e4 : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have : 4 ^ j * 3 ^ q * j ^ j ≤ 5 ^ j * (m * j ^ C) * 2 ^ q * j ^ j :=
      calc 4 ^ j * 3 ^ q * j ^ j = 2 ^ j * 2 ^ q * (3 ^ q * 2 ^ (j - q) * j ^ j) := by
            rw [e4, ← e1]
            ring
        _ ≤ 2 ^ j * 2 ^ q * (5 ^ j * (q ^ q * (j - q) ^ (j - q))) := by gcongr
        _ = 5 ^ j * 2 ^ q * (2 ^ j * q ^ q * (j - q) ^ (j - q)) := by ring
        _ ≤ 5 ^ j * 2 ^ q * (m * j ^ C * j ^ j) := by gcongr
        _ = 5 ^ j * (m * j ^ C) * 2 ^ q * j ^ j := by ring
    exact Nat.le_of_mul_le_mul_right this hjj
  have hA3 : (4 ^ j * 3 ^ q) ^ 3 ≤ (5 ^ j * (m * j ^ C) * 2 ^ q) ^ 3 := Nat.pow_le_pow_left hA 3
  have e64 : (4 ^ j) ^ 3 = 64 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e27 : (3 ^ q) ^ 3 = 27 ^ q := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e125 : (5 ^ j) ^ 3 = 125 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e8 : (2 ^ q) ^ 3 = 8 ^ q := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e128 : 128 ^ j = 64 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have : 128 ^ j * 8 ^ q ≤ 125 ^ j * (m * j ^ C) ^ 3 * 8 ^ q :=
    calc 128 ^ j * 8 ^ q = 64 ^ j * (2 ^ j * 8 ^ q) := by rw [e128]; ring
      _ ≤ 64 ^ j * 27 ^ q := by gcongr
      _ = (4 ^ j * 3 ^ q) ^ 3 := by rw [mul_pow, e64, e27]
      _ ≤ (5 ^ j * (m * j ^ C) * 2 ^ q) ^ 3 := hA3
      _ = 125 ^ j * (m * j ^ C) ^ 3 * 8 ^ q := by rw [mul_pow, mul_pow, e125, e8]
  exact Nat.le_of_mul_le_mul_right this (by positivity)

/-- For fixed `K` and `e`, `125 ^ j * K * j ^ e < 128 ^ j` for some `j ≥ 1`. -/
theorem exists_pow_lt (K e : ℕ) : ∃ j, 1 ≤ j ∧ 125 ^ j * (K * j ^ e) < 128 ^ j := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 128 / 125)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K + 1) by positivity))
  obtain ⟨j, hj, hj1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨j, hj1, ?_⟩
  have hK : (0 : ℝ) < K + 1 := by positivity
  have h125 : (0 : ℝ) < 125 ^ j := by positivity
  rw [div_pow, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) hK] at hj
  have hreal : (125 : ℝ) ^ j * (K * (j : ℝ) ^ e) < 128 ^ j := by
    have h0 : (0 : ℝ) ≤ (j : ℝ) ^ e := by positivity
    nlinarith
  exact_mod_cast hreal

/-- Rozier (2017), Lemma 3.1: the lower bound hypothesis implies the conjecture. -/
theorem conjecture_of_lowerBoundHypothesis (h : LowerBoundHypothesis) :
    ∀ n, 0 < n → ReachesOne n := by
  obtain ⟨C, hC⟩ := h
  rw [conjecture_iff_descent]
  intro m hm
  by_contra hcon
  have hle : ∀ j, m ≤ shortIter j m := by
    intro j
    rw [shortIter_eq_iter]
    exact Nat.le_of_not_lt fun hlt => hcon ⟨_, hlt⟩
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · have h1 := hle 1
      have h2 : shortIter 1 m = m / 2 := by
        show shortStep m = m / 2
        simp [shortStep, he]
      omega
    · exact ho
  have hm3 : 3 ≤ m := by omega
  obtain ⟨j, hj, hlt⟩ := exists_pow_lt (m ^ 3) (3 * C)
  have hb := pow_le_of_entropyBound hm3 hle (hC m j (by omega) hj (by omega))
  have e : (m * j ^ C) ^ 3 = m ^ 3 * j ^ (3 * C) := by
    rw [mul_pow, ← pow_mul, mul_comm C 3]
  rw [e] at hb
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hb hlt)

/-! ## The family of patterns with at most half of their terms odd -/

/-- Rozier's bound holds with `C = 0` whenever at most half of the first `j` terms are odd. -/
theorem entropyBound_zero_of_two_mul_shortOdd_le (n j : Nat) (hn : 0 < n)
    (h : 2 * shortOdd j n ≤ j) : EntropyBound 0 n j := by
  unfold EntropyBound
  have h1 := two_pow_le_four_pow_shortOdd_mul n j hn
  have h2 := four_pow_mul_le j (shortOdd j n) h
  generalize shortOdd j n = q at h1 h2 ⊢
  calc 2 ^ j * q ^ q * (j - q) ^ (j - q) = 2 ^ j * (q ^ q * (j - q) ^ (j - q)) := by ring
    _ ≤ 4 ^ q * n * (q ^ q * (j - q) ^ (j - q)) := by gcongr
    _ = n * (4 ^ q * (q ^ q * (j - q) ^ (j - q))) := by ring
    _ ≤ n * j ^ j := by gcongr
    _ = n * j ^ 0 * j ^ j := by ring

end Collatz
