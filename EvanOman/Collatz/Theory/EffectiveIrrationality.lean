-- Ported to Lean v4.37.1 from EvanOman/collatz-lean at 7817f37 (file Collatz/Theory/EffectiveIrrationality.lean); changes are listed in PORTING.txt.
module

public import Mathlib

/-!
# Effective irrationality measures and linear forms in the logarithms of 2 and 3

The determinant criteria apply to arbitrary real numbers. Positive interval
integrals and explicit least-common-multiple bounds give all-height estimates
for individual logarithms and for integer combinations of log 2 and log 3.
The polynomial two-log bound supplies the Wave 3 linear-form interface and
implies unconditional exclusion for closed paths of up to five circuits.

The final mathematical sections contain an independent Gelfond interpolation
argument and a finite rational-approximation certificate. See
`research/theory/t5-effective-irrationality.md` for constants and provenance.
-/

@[expose] public section

namespace EvanOman

/-! ## Criteria for effective irrationality -/

namespace Collatz.Theory.EffectiveIrrationality

/-- Subtracting two residuals with opposite signs cannot cancel either one
when the multipliers are at least one. -/
theorem max_abs_le_abs_sub_of_opposite {r s m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hop : r * s ≤ 0) : max |r| |s| ≤ |m * r - n * s| := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  rcases mul_nonpos_iff.mp hop with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rw [abs_of_nonneg hr, abs_of_nonpos hs, abs_of_nonneg (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hn₀ hs).trans (mul_nonneg hm₀ hr)))]
    apply max_le <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) hr,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hs, mul_nonneg hm₀ hr,
      mul_nonpos_of_nonneg_of_nonpos hn₀ hs]
  · rw [abs_of_nonpos hr, abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hm₀ hr).trans (mul_nonneg hn₀ hs)))]
    apply max_le <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hr,
      mul_nonneg (sub_nonneg.mpr hn) hs, mul_nonneg hn₀ hs,
      mul_nonpos_of_nonneg_of_nonpos hm₀ hr]

/-- Simultaneous rational approximations with opposite residuals and an
exponential lower bound on the larger residual yield an explicit power bound
for differences of integer multiples. The two target coefficients may range
independently from `1` through `2*K`. -/
theorem effective_two_log_of_simultaneous {x y c D E ρ Q T : ℝ} {q a b : ℕ → ℤ}
    (hc : 0 < c) (hD : 0 < D) (hρ : 1 < ρ) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hcoef : ∀ i, |(q i : ℝ)| ≤ D * Q ^ i)
    (hupper : ∀ i, max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i| ≤ E / ρ ^ i)
    (hop : ∀ i, ((q i : ℝ) * x - a i) * ((q i : ℝ) * y - b i) ≤ 0)
    (hlower : ∀ i, c / T ^ i ≤ max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i|)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmK : m ≤ 2*K) (hnK : n ≤ 2*K) :
    let B := Q*T
    let μ := Real.log B / Real.log ρ
    min (1/2) c / (D*B*(max 1 (8*E))^μ) * (K : ℝ)^(-μ) ≤ |m*x - n*y| := by
  let B := Q*T
  let μ := Real.log B / Real.log ρ
  let U := max 1 (8*E)
  let v := min (1/2) c
  change v / (D*B*U^μ) * (K:ℝ)^(-μ) ≤ _
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hQ hT
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmn : (m:ℝ)+n ≤ 4*K := by exact_mod_cast (show m+n ≤ 4*K by omega)
  have hU : 1 ≤ U := le_max_left _ _
  have hE : 8*E ≤ U := le_max_right _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hKpos : (0:ℝ) < K := zero_lt_one.trans_le hK
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hB) (Real.log_nonneg hρ.le)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hU hK) hρ
  let i := j+1
  let r : ℝ := q i*x - a i
  let s : ℝ := q i*y - b i
  let z : ℤ := m * a i - n * b i
  let w : ℝ := m*r - n*s
  let L : ℝ := m*x - n*y
  have he : (z:ℝ) + w = q i * L := by dsimp [z,w,r,s,L]; push_cast; ring
  have hub : max |r| |s| ≤ E / ρ^i := hupper i
  have hnonneg : 0 ≤ E / ρ^i := (abs_nonneg r).trans ((le_max_left _ _).trans hub)
  have hw : |w| ≤ 1/2 := calc
    _ ≤ |(m:ℝ)*r| + |(n:ℝ)*s| := abs_sub _ _
    _ = m*|r| + n*|s| := by simp only [abs_mul, Nat.abs_cast]
    _ ≤ m*(E/ρ^i) + n*(E/ρ^i) := add_le_add
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hub) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hub) (Nat.cast_nonneg _))
    _ = ((m:ℝ)+n)*(E/ρ^i) := by ring
    _ ≤ (4*K)*(E/ρ^i) := mul_le_mul_of_nonneg_right hmn hnonneg
    _ ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
      have hb := (mul_le_mul_of_nonneg_right hE hKpos.le).trans hj'.le
      change 8*E*K ≤ ρ^i at hb
      linarith
  have hTi : 1 ≤ T^i := one_le_pow₀ hT
  have hTpos : 0 < T^i := zero_lt_one.trans_le hTi
  have hprod : v ≤ T^i * (|(q i : ℝ)| * |L|) := by
    rw [← abs_mul, ← he]
    by_cases hz : z = 0
    · rw [hz, Int.cast_zero, zero_add]
      have hlow := (hlower i).trans (max_abs_le_abs_sub_of_opposite hm' hn' (hop i))
      have hbig : c ≤ |w| * T ^ i := (div_le_iff₀ hTpos).mp hlow
      exact (min_le_right _ _).trans (by simpa only [mul_comm] using hbig)
    · have hunit : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have ht : |(z:ℝ)| ≤ |(z:ℝ)+w| + |w| := by
        simpa only [add_sub_cancel_right] using (abs_sub ((z:ℝ)+w) w)
      have hmarg : 1/2 ≤ |(z:ℝ)+w| := by linarith
      have hv : 0 ≤ v := le_min (by norm_num) hc.le
      exact (le_mul_of_one_le_left hv hTi).trans
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hmarg) hTpos.le)
  have hscale : (ρ ^ j) ^ μ = B ^ j := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (j : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = B from
        Real.rpow_logb hρpos hρ.ne' hBpos]
  have hjB : B ^ j ≤ U ^ μ * (K:ℝ)^μ := by
    rw [← hscale, ← Real.mul_rpow hUpos.le hKpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hj hμ
  have hb : T^i * |(q i:ℝ)| ≤ (D*B*U^μ)*(K:ℝ)^μ := calc
    _ ≤ T^i * (D*Q^i) := mul_le_mul_of_nonneg_left (hcoef i) hTpos.le
    _ = (D*B)*B^j := by rw [mul_left_comm, mul_comm (T^i), ← mul_pow]; simp [B,i,pow_succ]; ring
    _ ≤ (D*B)*(U^μ*(K:ℝ)^μ) := mul_le_mul_of_nonneg_left hjB (mul_nonneg hD.le hBpos.le)
    _ = _ := by ring
  have hfin := (mul_le_mul_of_nonneg_right hb (abs_nonneg L))
  rw [mul_assoc] at hfin
  rw [Real.rpow_neg hKpos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  change v ≤ |L| * _
  linarith only [hprod, hfin]

end Collatz.Theory.EffectiveIrrationality

/-! ## Uniform least-common-multiple estimates -/

/-! ## Integrals with affine and Laurent denominators -/

namespace Collatz.Theory.EffectiveIrrationality
open Finset Polynomial MeasureTheory
open scoped Interval

/-- At an integer endpoint, the divisibility of a negative Laurent coefficient
clears its reciprocal power. -/
private theorem scaled_power_integral_value (a c : ℤ) (m j : ℕ) (ha : 0 < a)
    (hc : a^(m-j) ∣ c) :
    ∃ u : ℤ, (c : ℝ) * (a : ℝ)^((j : ℤ)-m) = u := by
  by_cases h : m ≤ j
  · refine ⟨c * a^(j-m), ?_⟩
    rw [← Int.ofNat_sub h, zpow_natCast]
    norm_cast
  · obtain ⟨u,hu⟩ := hc
    refine ⟨u, ?_⟩
    have he : (j : ℤ)-m = -(↑(m-j) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, hu]
    push_cast
    have hne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp

private theorem cleared_power_integral {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (D c : ℤ) (v : ℤ) (hd : v ≠ 0 → v ∣ D)
    (hc₁ : ∃ u : ℤ, (c : ℝ) * (a : ℝ)^v = u)
    (hc₂ : ∃ u : ℤ, (c : ℝ) * (b : ℝ)^v = u) :
    ∃ z : ℤ, (D : ℝ) * (∫ t in (a : ℝ)..b, (c : ℝ)*t^(v-1)) =
      (if v = 0 then (D : ℝ)*c*Real.log ((b : ℝ)/a) else 0) + z := by
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  rw [intervalIntegral.integral_const_mul]
  by_cases h : v = 0
  · refine ⟨0, ?_⟩
    simp [h, integral_inv_of_pos h₁ h₂, mul_assoc]
  obtain ⟨u,hu⟩ := hc₁
  obtain ⟨w,hw⟩ := hc₂
  obtain ⟨d,hd'⟩ := hd h
  refine ⟨d*(w-u), ?_⟩
  rw [integral_zpow (Or.inr ⟨by omega, Set.notMem_uIcc_of_lt h₁ h₂⟩), ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
    sub_add_cancel, zero_add, hd']
  push_cast
  have hv : (v : ℝ) ≠ 0 := by exact_mod_cast h
  rw [sub_add_cancel]
  field_simp
  linear_combination (d : ℝ)*hw - (d : ℝ)*hu

/-- Integrate an integer Laurent polynomial against `dx/x` between positive
integer endpoints. The logarithm coefficient is common to every interval.
The two endpoint divisibilities clear the negative powers. -/
theorem laurent_integral_cleared (P : ℤ[X]) {m n : ℕ} (hm : m ≤ n)
    (hdeg : P.natDegree ≤ m+n) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (ca : ∀ j, a^(m-j) ∣ P.coeff j) (cb : ∀ j, b^(m-j) ∣ P.coeff j) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℝ) *
      (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      (Nat.lcmUpto n : ℝ) * (P.coeff m : ℝ) * Real.log ((b : ℝ)/a) + z := by
  let D : ℤ := Nat.lcmUpto n
  let I := range (m+n+1)
  let F (j : ℕ) (x : ℝ) := (P.coeff j : ℝ) * x^((j : ℤ)-m-1)
  have hax : (0 : ℝ) < a := by exact_mod_cast ha
  have hbx : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos {x : ℝ} (hx : x ∈ [[(a : ℝ),b]]) : x ≠ 0 :=
    (lt_of_lt_of_le (lt_min hax hbx) hx.1).ne'
  have hsum : (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      ∑ j ∈ I, ∫ x in (a : ℝ)..b, F j x := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [aeval_eq_sum_range' (show P.natDegree < m+n+1 by omega) x, sum_div]
      apply sum_congr rfl
      intro j _
      dsimp [F]
      rw [zpow_sub₀ (hpos hx), zpow_sub₀ (hpos hx)]
      simp only [zpow_one, zpow_natCast, zsmul_eq_mul, pow_succ]
      ring
    · intro j _
      exact (continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx ↦
        Or.inl (hpos hx)))).intervalIntegrable
  rw [hsum, Finset.mul_sum]
  have pieces (j : ℕ) (hj : j ∈ I) :
      ∃ z : ℤ, (Nat.lcmUpto n : ℝ) * (∫ x in (a : ℝ)..b, F j x) =
      (if j = m then (Nat.lcmUpto n : ℝ) * (P.coeff j : ℝ) * Real.log ((b : ℝ)/a)
        else 0) + z := by
    have hbound : j < m+n+1 := mem_range.mp hj
    have hd (hv : (j : ℤ)-m ≠ 0) : ((j : ℤ)-m) ∣ D := by
      have hn : ((j : ℤ)-m).natAbs ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) (by
        apply mem_Icc.mpr
        constructor
        · exact Int.natAbs_pos.mpr hv
        · have hle : |(j : ℤ)-m| ≤ n := abs_le.mpr ⟨by omega, by omega⟩
          rw [← Int.natCast_natAbs] at hle
          exact_mod_cast hle)
      apply Int.natAbs_dvd_natAbs.mp
      exact hn
    simpa [F, D, sub_eq_zero] using cleared_power_integral ha hb D (P.coeff j) ((j : ℤ)-m) hd
      (scaled_power_integral_value a _ m j ha (ca j)) (scaled_power_integral_value b _ m j hb (cb j))
  classical
  choose! z hz using pieces
  refine ⟨∑ j ∈ I, z j, ?_⟩
  rw [sum_congr rfl hz, sum_add_distrib]
  simp [I]
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
open Polynomial

/-- An integral change-of-variable witness propagates through powers and
arbitrary integer-polynomial factors. -/
theorem laurent_power_endpoint_dvd (P R T : ℤ[X]) {a : ℤ} (ha : a ≠ 0) {d : ℕ}
    (h : P.comp (C a * X) = C (a^d) * R) (k j : ℕ) :
    a^(d*k-j) ∣ (P^k*T).coeff j := by
  by_cases hj : j ≤ d*k
  · let U := R^k * T.comp (C a * X)
    have hpow : (P^k*T).comp (C a * X) = C (a^(d*k)) * U := by
      rw [mul_comp, pow_comp, h, mul_pow, ← C_pow, ← pow_mul, mul_assoc]
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff j) hpow
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
    refine ⟨U.coeff j, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero j ha)
    rw [hc, show a^(d*k) = a^(d*k-j) * a^j by rw [← pow_add, Nat.sub_add_cancel hj] ]
    ring
  · simp [Nat.sub_eq_zero_of_le (by omega : d*k ≤ j)]

end Collatz.Theory.EffectiveIrrationality

/-! ## Individual logarithms -/

/-! ## Simultaneous moments and the polynomial two-log bound -/

namespace Collatz.Theory.EffectiveIrrationality

open Polynomial
open scoped Polynomial

/-- Numerator of the Laurent kernel on the two adjacent intervals. -/
noncomputable def twoLogNumerator : ℤ[X] :=
  (X - C 6)^6 * (X - C 8)^4 * (X - C 9)^3 * (X - C 7)

/-- Multiplication by the sign-changing linear factor separates the two residuals. -/
noncomputable def twoLogPolynomial (n : ℕ) : ℤ[X] :=
  twoLogNumerator^(2*n) * (X - C 8)

theorem twoLogPolynomial_degree (n : ℕ) : (twoLogPolynomial n).natDegree ≤ 12*n + (16*n+1) := by
  have hn : twoLogNumerator.natDegree ≤ 14 := by
    unfold twoLogNumerator
    compute_degree
  unfold twoLogPolynomial
  refine natDegree_mul_le.trans ?_
  have hp := natDegree_pow_le (p := twoLogNumerator) (n := 2*n)
  rw [natDegree_X_sub_C]
  nlinarith only [hp, mul_le_mul_of_nonneg_left hn (Nat.zero_le (2*n))]

/-- Rescaling the variable at any of the three endpoints clears the negative powers. -/
theorem twoLogNumerator_rescale {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) :
    ∃ R : ℤ[X], twoLogNumerator.comp (C a * X) = C (a^6) * R := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨(X-1)^6 * (6*X-8)^4 * (6*X-9)^3 * (6*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(4*X-3)^6 * (X-1)^4 * (8*X-9)^3 * (8*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(3*X-2)^6 * (9*X-8)^4 * (X-1)^3 * (9*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring

private theorem coeff_mul_root_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (j : ℕ) : |(P * (X-C a)).coeff j| ≤ M * 10 := by
  rw [mul_sub, coeff_sub, coeff_mul_C]
  have hj := mul_le_mul (h j) ha (abs_nonneg a) ((abs_nonneg _).trans (h j))
  rw [← abs_mul] at hj
  cases j with
  | zero =>
    rw [coeff_mul_X_zero, zero_sub, abs_neg]
    linarith [((abs_nonneg _).trans (h 0))]
  | succ i =>
    rw [coeff_mul_X]
    linarith [abs_sub (P.coeff i) (P.coeff (i+1) * a), h i]

private theorem coeff_mul_root_pow_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (k j : ℕ) : |(P * (X-C a)^k).coeff j| ≤ M * 10^k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact coeff_mul_root_bound _ ih ha j

private theorem coeff_mul_twoLogNumerator_bound (P : ℤ[X]) {M : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (j : ℕ) : |(P * twoLogNumerator).coeff j| ≤ M * 10^14 := by
  have h₁ := coeff_mul_root_pow_bound P h (a := 6) (by decide) 6
  have h₂ := coeff_mul_root_pow_bound _ h₁ (a := 8) (by decide) 4
  have h₃ := coeff_mul_root_pow_bound _ h₂ (a := 9) (by decide) 3
  have h₄ := coeff_mul_root_bound _ h₃ (a := 7) (by decide) j
  simpa only [twoLogNumerator, mul_assoc, pow_succ, pow_zero, one_mul] using h₄

theorem twoLogPolynomial_coeff_bound (n j : ℕ) :
    |(twoLogPolynomial n).coeff j| ≤ 10 ^ (28*n+1 : ℕ) := by
  have h (k j : ℕ) : |(twoLogNumerator^k).coeff j| ≤ 10^(14*k : ℕ) := by
    induction k generalizing j with
    | zero => simp [coeff_one]; split <;> decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, pow_add]
      exact coeff_mul_twoLogNumerator_bound _ ih j
  unfold twoLogPolynomial
  rw [pow_succ, show 28*n = 14*(2*n) by omega]
  exact coeff_mul_root_bound _ (h _) (by decide) _

/-- One integer coefficient works at all three endpoints. -/
noncomputable def twoLogCoeff (n : ℕ) : ℤ :=
  (Nat.lcmUpto (16*n+1) : ℤ) * (twoLogPolynomial n).coeff (12*n)

private theorem twoLog_endpoint {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) (n j : ℕ) :
    a^(12*n-j) ∣ (twoLogPolynomial n).coeff j := by
  obtain ⟨R, hR⟩ := twoLogNumerator_rescale ha
  have h := laurent_power_endpoint_dvd twoLogNumerator R (X-C 8) (by rcases ha with rfl|rfl|rfl <;> decide) hR (2*n) j
  simpa only [twoLogPolynomial, show 6*(2*n)=12*n by omega] using h

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- A Laurent kernel common to the two adjacent logarithmic intervals. -/
def twoLogKernel (x : ℝ) : ℝ := (x-6)^6*(x-8)^4*(x-9)^3*(x-7)/x^6

def twoLogMomentIntegrand (n : ℕ) (x : ℝ) : ℝ := twoLogKernel x^(2*n)*(x-8)/x

def twoLogMomentLeft (n : ℕ) : ℝ := ∫ x in (6:ℝ)..8, twoLogMomentIntegrand n x

def twoLogMomentRight (n : ℕ) : ℝ := ∫ x in (8:ℝ)..9, twoLogMomentIntegrand n x

private def gridBound (i : ℕ) : Prop :=
  let z : ℤ := i
  10*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
    (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6

private instance (i : ℕ) : Decidable (gridBound i) := by unfold gridBound; infer_instance

private theorem gridBound_cert (i : ℕ) (hi : i ≤ 3000) : gridBound i := by
  have cert : (List.range 3001).all (fun j => decide (gridBound j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr (by omega)))

/-- A rational interval certificate bounds the kernel on all of `[6,9]`. -/
theorem twoLogKernel_abs_le {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogKernel x| ≤ (9/10)/4^8 := by
  let i : ℕ := ⌊1000*(x-6)⌋₊
  have hlo : (i:ℝ) ≤ 1000*(x-6) := Nat.floor_le (by linarith)
  have hhi : 1000*(x-6) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hmax : i ≤ 3000 := by exact_mod_cast (show (i:ℝ) ≤ 3000 by linarith)
  have hb := gridBound_cert i hmax
  dsimp only [gridBound] at hb
  let z : ℝ := i
  have hcert : (10:ℝ)*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
      (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6 := by
    dsimp only [z]
    exact_mod_cast hb
  change z ≤ _ at hlo
  change _ < z+1 at hhi
  have h8' : 1000*|x-8| ≤ max (2000-z) (z+1-2000) := by
    rw [show (1000:ℝ)*|x-8| = |1000*(x-8)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (2000-z) (z+1-2000), le_max_right (2000-z) (z+1-2000)]
  have h7' : 1000*|x-7| ≤ max (1000-z) (z+1-1000) := by
    rw [show (1000:ℝ)*|x-7| = |1000*(x-7)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1000-z) (z+1-1000), le_max_right (1000-z) (z+1-1000)]
  have h6' : 1000*|x-6| ≤ z+1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h9' : 1000*|x-9| ≤ 3000-z := by rw [abs_of_nonpos (by linarith)]; linarith
  have hx' : 6000+z ≤ 1000*x := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : 0 ≤ 3000-z := by linarith
  have H : 10*4^8*(1000*|x-6|)^6*(1000*|x-8|)^4*(1000*|x-9|)^3*(1000*|x-7|) ≤
      9*1000^8*(1000*x)^6 := by
    refine le_trans ?_ (hcert.trans ?_)
    · gcongr
    · gcongr
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ x by linarith)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [H]

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

open Polynomial MeasureTheory
open scoped Interval

private theorem twoLog_integrand_eq (n : ℕ) (x : ℝ) :
    aeval x (twoLogPolynomial n) / x^(12*n+1) = twoLogMomentIntegrand n x := by
  simp only [twoLogPolynomial, twoLogNumerator, map_pow, map_mul, map_sub, aeval_X, aeval_C,
    twoLogMomentIntegrand, twoLogKernel]
  simp only [map_ofNat]
  rw [div_pow, ← pow_mul, show 6*(2*n) = 12*n by omega, pow_succ x (12*n)]
  rw [div_mul_eq_mul_div, div_div]

private theorem twoLog_interval_integer (n : ℕ) {a b : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (ha' : a = 6 ∨ a = 8 ∨ a = 9) (hb' : b = 6 ∨ b = 8 ∨ b = 9) :
    ∃ A : ℤ, (twoLogCoeff n : ℝ) * Real.log ((b : ℝ)/a) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
  obtain ⟨z, hz⟩ := laurent_integral_cleared (twoLogPolynomial n)
    (by omega : 12*n ≤ 16*n+1) (twoLogPolynomial_degree n) ha (ha.trans_le hab)
    (twoLog_endpoint ha' n) (twoLog_endpoint hb' n)
  have hi : (∫ x in (a : ℝ)..b, aeval x (twoLogPolynomial n) / x^(12*n+1)) =
      ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
    apply intervalIntegral.integral_congr
    exact fun x _ => twoLog_integrand_eq n x
  rw [hi] at hz
  refine ⟨-z, ?_⟩
  simpa only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hz.symm

/-- The adjacent intervals give simultaneous rational approximants with exactly
the same logarithmic coefficient at each index. -/
theorem twoLog_approximants (n : ℕ) : ∃ A B : ℤ,
    (twoLogCoeff n : ℝ) * Real.log (8/6) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentLeft n ∧
    (twoLogCoeff n : ℝ) * Real.log (9/8) - B =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentRight n := by
  obtain ⟨A, hA⟩ := twoLog_interval_integer n (a:=6) (b:=8) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨B, hB⟩ := twoLog_interval_integer n (a:=8) (b:=9) (by decide) (by decide) (by decide) (by decide)
  exact ⟨A, B, by simpa only [twoLogMomentLeft, Int.cast_ofNat] using hA,
    by simpa only [twoLogMomentRight, Int.cast_ofNat] using hB⟩

end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality
noncomputable section
open MeasureTheory Set
open scoped Interval

private theorem twoLogMomentIntegrable (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (twoLogMomentIntegrand n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hp : Continuous (fun x : ℝ => (x-6)^6*(x-8)^4*(x-9)^3*(x-7)) := by fun_prop
  have hc : ContinuousOn twoLogKernel (Icc a b) :=
    hp.continuousOn.div (continuousOn_id.pow 6) (fun x hx => pow_ne_zero _ (hn x hx))
  exact ((hc.pow _).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id hn

private theorem twoLogMomentIntegrand_right_nonneg (n : ℕ) {x : ℝ} (hx : 8 ≤ x) :
    0 ≤ twoLogMomentIntegrand n x := by
  unfold twoLogMomentIntegrand
  rw [pow_mul]
  exact div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (by linarith)) (by linarith)

theorem twoLogMoment_signs (n : ℕ) :
    twoLogMomentLeft n ≤ 0 ∧ 0 ≤ twoLogMomentRight n := by
  constructor
  · unfold twoLogMomentLeft
    have h := intervalIntegral.integral_nonneg (f := fun x => -twoLogMomentIntegrand n x)
      (by norm_num : (6:ℝ) ≤ 8) (μ:=volume) (by
        intro x hx
        apply neg_nonneg.mpr
        unfold twoLogMomentIntegrand
        rw [pow_mul]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg (sq_nonneg _) _) (sub_nonpos.mpr hx.2)) (by linarith [hx.1]))
    simpa using h
  · exact intervalIntegral.integral_nonneg (by norm_num) fun _ hx =>
      twoLogMomentIntegrand_right_nonneg n hx.1

private theorem twoLogMomentIntegrand_abs_le (n : ℕ) {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogMomentIntegrand n x| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  have hpos : 0 < x := by linarith
  have hgap : |x-8| ≤ x := by rw [abs_le]; constructor <;> linarith
  simp only [twoLogMomentIntegrand, abs_div, abs_mul, abs_pow, abs_of_pos hpos]
  rw [div_le_iff₀ hpos]
  gcongr
  exact twoLogKernel_abs_le h6 h9

theorem twoLogMoment_abs_le (n : ℕ) :
    |twoLogMomentLeft n| ≤ 2*(((9/10)/4^8:ℝ)^(2*n)) ∧
    |twoLogMomentRight n| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  constructor
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (6:ℝ)) (b := 8) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n hx.1.le (by linarith [hx.2]))
    rw [show |(8:ℝ)-6| = 2 by norm_num] at h
    simpa [twoLogMomentLeft, Real.norm_eq_abs, mul_comm] using h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (8:ℝ)) (b := 9) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n (by linarith [hx.1]) hx.2)
    rw [show |(9:ℝ)-8| = 1 by norm_num, mul_one] at h
    exact h

private theorem twoLogKernel_abs_lower_right {x : ℝ} (hx : x ∈ Icc (33/4:ℝ) (17/2)) :
    (1/20000000:ℝ) ≤ |twoLogKernel x| := by
  have h₁ : 2 ≤ |x-6| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₂ : 1/4 ≤ |x-8| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₃ : 1/2 ≤ |x-9| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  have h₄ : 1 ≤ |x-7| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₅ : |x| ≤ 9 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow]
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr (by linarith [hx.1])) _)]
  calc
    _ ≤ (1/20000000:ℝ)*9^6 := by gcongr
    _ ≤ 2^6*(1/4:ℝ)^4*(1/2)^3*1 := by norm_num
    _ ≤ _ := by gcongr

/-- Positive geometric lower bound from the quarter interval `[33/4,17/2]`. -/
theorem twoLogMomentRight_lower (n : ℕ) :
    (1/144:ℝ)*(1/20000000:ℝ)^(2*n) ≤ twoLogMomentRight n := by
  let g : ℝ := (1/20000000:ℝ)^(2*n)
  calc
    _ = ∫ _x in (33/4:ℝ)..17/2, g/36 := by simp [g]; ring
    _ ≤ ∫ x in (33/4:ℝ)..17/2, twoLogMomentIntegrand n x := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (twoLogMomentIntegrable n (by norm_num) (by norm_num))
      intro x hx
      have h := pow_le_pow_left₀ (by norm_num) (twoLogKernel_abs_lower_right hx) (2*n)
      rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)] at h
      have hx' : (1/36:ℝ) ≤ (x-8)/x := by
        rw [le_div_iff₀ (by linarith [hx.1])]
        linarith [hx.1]
      calc
        _ = g*(1/36) := by ring
        _ ≤ twoLogKernel x^(2*n)*((x-8)/x) := mul_le_mul h hx' (by norm_num) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        _ = _ := by unfold twoLogMomentIntegrand; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
          twoLogMomentIntegrand_right_nonneg n hx.1.le
      · exact twoLogMomentIntegrable n (by norm_num) (by norm_num)

end
end Collatz.Theory.EffectiveIrrationality

namespace Collatz.Theory.EffectiveIrrationality

/-- Transfer a bound on the two adjacent log ratios to the `log 2, log 3`
basis. Slopes outside the wedge (3/2, 2) have a uniform elementary gap. -/
theorem two_log_power_transfer {F : ℕ → ℝ}
    (small : ∀ K, 0 < K → F K ≤ 1/100)
    (near : ∀ m n K : ℕ, 1 ≤ m → 1 ≤ n → m ≤ 2*K → n ≤ 2*K →
      F K ≤ |m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8)|)
    (S K : ℕ) (hK : 0 < K) :
    F K ≤ |(S:ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hlo : 2*S ≤ 3*K
  · have hsl : 2*(S:ℝ) ≤ 3*K := by exact_mod_cast hlo
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ Real.log 3 - (3/2)*Real.log 2 by
        linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ -((S:ℝ)*Real.log 2 - K*Real.log 3) := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (neg_le_abs _))
  by_cases hhi : 2*K ≤ S
  · have hsl : 2*(K:ℝ) ≤ S := by exact_mod_cast hhi
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ 2*Real.log 2 - Real.log 3 by
        linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ (S:ℝ)*Real.log 2 - K*Real.log 3 := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (le_abs_self _))
  let m := 2*S-3*K
  let n := 2*K-S
  have hm : (m:ℝ) = 2*(S:ℝ)-3*K := by dsimp [m]; push_cast [Nat.cast_sub (by omega : 3*K ≤ 2*S)]; ring
  have hn : (n:ℝ) = 2*(K:ℝ)-S := by dsimp [n]; push_cast [Nat.cast_sub (by omega : S ≤ 2*K)]; ring
  have hx : Real.log ((8:ℝ)/6) = 2 * Real.log 2 - Real.log 3 := by
    rw [show (8:ℝ)/6 = 2^2/3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hy : Real.log ((9:ℝ)/8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9:ℝ)/8 = 3^2/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have he : m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8) =
      (S:ℝ)*Real.log 2 - K*Real.log 3 := by rw [hm,hn,hx,hy]; ring
  rw [← he]
  exact near m n K (by dsimp [m]; omega) (by dsimp [n]; omega)
    (by dsimp [m]; omega) (by dsimp [n]; omega)

end Collatz.Theory.EffectiveIrrationality

/-! ## Consequences for one, two and five circuits -/

/-! ## Independent Gelfond and finite-range bounds -/

/-!
## Effective Gelfond estimate for the logarithms of 2 and 3

The following five sections adapt Lee Marshall’s Apache-2.0 licensed
`Collatz/Gelfond/{Basic,Analytic,Core,Params,Main}.lean` at commit
`4c5dfafd793e408578ef41d1608aee876587e40d`. The port uses a local namespace,
combines the modules and retains the independent number-theoretic endpoint.
The source link, changes and license are in the companion T5 guide.
-/

/-! ## Auxiliary exponential polynomial, integer jets and separation of the frequencies. -/

/-! ## Hermite interpolation and a higher-order Schwarz bound. -/

/-! ## Siegel short vector, doubling of the vanishing range and Vandermonde contradiction. -/

/-! ## Explicit Gelfond parameters for the large-denominator tail. -/

/-! ## The effective large-denominator estimate. -/

namespace Collatz.Theory.EffectiveIrrationality

/-- A coprime approximant to a slope excludes every smaller positive denominator.
Here `u` and `v` can be any real numbers with `u > 0`. -/
theorem finite_gap_of_coprime_approximant {P Q S K : ℤ} {u v G : ℝ}
    (hc : IsCoprime Q P) (hK : 0 < K) (hKQ : K < Q) (hu : 0 < u)
    (hcal : (Q : ℝ) * G + K * |(P : ℝ) * u - Q * v| ≤ u) :
    G ≤ |(S : ℝ) * u - K * v| := by
  have hd : Q * S - P * K ≠ 0 := by
    intro h
    have hdiv : Q ∣ P * K := ⟨S, (sub_eq_zero.mp h).symm⟩
    exact (not_le.mpr hKQ) (Int.le_of_dvd hK (hc.dvd_of_dvd_mul_left hdiv))
  have hint : (1 : ℝ) ≤ |(Q : ℝ) * S - P * K| := by exact_mod_cast Int.one_le_abs hd
  have he : ((Q : ℝ) * S - P * K) * u =
      Q * ((S : ℝ) * u - K * v) - K * ((P : ℝ) * u - Q * v) := by ring
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hK.trans hKQ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hunit : u ≤ |((Q : ℝ) * S - P * K) * u| := by
    rw [abs_mul, abs_of_pos hu]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hint hu.le
  rw [he] at hunit
  have htri := hunit.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hQpos, abs_of_pos hKpos] at htri
  exact (le_of_mul_le_mul_left (by linarith : (Q : ℝ) * G ≤ Q * |(S : ℝ) * u - K * v|) hQpos)

/-- Outward rounding for a truncated logarithm, using rational arithmetic. -/
theorem log_enclose_rational {u lo hi : ℚ} {n : ℕ} (h0 : 0 ≤ u) (h1 : u < 1)
    (cert : let t := ∑ i ∈ Finset.range n, u ^ (i+1) / (i+1)
            lo ≤ t - u^(n+1)/(1-u) ∧ t + u^(n+1)/(1-u) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (1 - (u : ℝ)) ∧ -Real.log (1 - (u : ℝ)) ≤ (hi : ℝ) := by
  have hp : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le (x := (u : ℝ)) (by rwa [abs_of_nonneg hp]) n
  rw [abs_of_nonneg hp, abs_le] at h
  let t := ∑ i ∈ Finset.range n, u ^ (i+1) / (i+1)
  change lo ≤ t - u^(n+1)/(1-u) ∧ t + u^(n+1)/(1-u) ≤ hi at cert
  have hl : (lo : ℝ) ≤ (t : ℝ) - (u : ℝ)^(n+1)/(1-u) := by exact_mod_cast cert.1
  have hr : (t : ℝ) + (u : ℝ)^(n+1)/(1-u) ≤ (hi : ℝ) := by exact_mod_cast cert.2
  simp only [t, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one] at hl hr
  constructor <;> linarith [h.1, h.2]

private def finiteScale : ℕ := 10 ^ 212
private def floorNineEighths : ℕ :=
  11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414282588164842878782628181704689939411509028749832917
private def floor256Over243 : ℕ :=
  5211600113901401836163078705278402136654828576829477429196840775967750966451289047882784190268905639616170283477615715764414075641244535099735665924422064243000672071006464562558781476932858825027394933893642603

set_option maxRecDepth 8192 in
private theorem log_nine_eighths_enclosure :
    (floorNineEighths : ℝ) / finiteScale ≤ 2 * Real.log 3 - 3 * Real.log 2 ∧
    2 * Real.log 3 - 3 * Real.log 2 ≤ (floorNineEighths + 1 : ℝ) / finiteScale := by
  have h := log_enclose_rational (u := 1/9) (n := 230)
    (lo := (floorNineEighths : ℚ) / finiteScale)
    (hi := (floorNineEighths + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((1/9 : ℚ) : ℝ) = 2^3 / 3^2 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 8192 in
private theorem log_256_243_enclosure :
    (floor256Over243 : ℝ) / finiteScale ≤ 8 * Real.log 2 - 5 * Real.log 3 ∧
    8 * Real.log 2 - 5 * Real.log 3 ≤ (floor256Over243 + 1 : ℝ) / finiteScale := by
  have h := log_enclose_rational (u := 13/256) (n := 170)
    (lo := (floor256Over243 : ℚ) / finiteScale)
    (hi := (floor256Over243 + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((13/256 : ℚ) : ℝ) = 3^5 / 2^8 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

private def finiteP : ℤ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787
private def finiteQ : ℤ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

private theorem approximant_residual_bound :
    |(finiteP : ℝ) * Real.log 2 - finiteQ * Real.log 3| ≤ 2 / 10^102 := by
  obtain ⟨a,b⟩ := log_nine_eighths_enclosure
  obtain ⟨c,d⟩ := log_256_243_enclosure
  rw [abs_le]
  norm_num [finiteP, finiteQ, finiteScale, floorNineEighths, floor256Over243] at *
  constructor <;> linarith

/-- A uniform lower bound through denominator `10^100`, for every integral
numerator of either sign. -/
theorem log_two_log_three_finite_gap (S K : ℤ) (hK : 1 ≤ K) (hmax : K ≤ 10^100) :
    1 / (10:ℝ)^101 ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  apply finite_gap_of_coprime_approximant (P := finiteP) (Q := finiteQ)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by omega)
    (lt_of_le_of_lt hmax (by decide +kernel)) (Real.log_pos (by norm_num))
  have hcap : (K : ℝ) ≤ 10^100 := by exact_mod_cast hmax
  have hcoef := mul_le_mul hcap approximant_residual_bound (abs_nonneg _) (by positivity)
  have hlog : (69 : ℝ) / 100 ≤ Real.log 2 := by
    obtain ⟨a,b⟩ := log_nine_eighths_enclosure
    obtain ⟨c,d⟩ := log_256_243_enclosure
    norm_num [floorNineEighths, floor256Over243, finiteScale] at *
    linarith
  norm_num [finiteQ] at hcoef ⊢
  linarith

/-- Natural-number version with a round margin for the circuit APIs. -/
theorem finite_two_log_bound {S K : ℕ} (hk : 0 < K) (hmax : K ≤ 10^100) :
    1 / (10:ℝ)^110 ≤ |(S:ℝ) * Real.log 2 - (K:ℝ) * Real.log 3| := by
  have h := log_two_log_three_finite_gap S K (by exact_mod_cast hk) (by exact_mod_cast hmax)
  push_cast at h
  exact le_trans (by norm_num : 1 / (10:ℝ)^110 ≤ 1 / (10:ℝ)^101) h

end Collatz.Theory.EffectiveIrrationality

/-! ## Transitive axiom audit -/

#print axioms Collatz.Theory.EffectiveIrrationality.max_abs_le_abs_sub_of_opposite
#print axioms Collatz.Theory.EffectiveIrrationality.effective_two_log_of_simultaneous
#print axioms Collatz.Theory.EffectiveIrrationality.laurent_integral_cleared
#print axioms Collatz.Theory.EffectiveIrrationality.laurent_power_endpoint_dvd
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogPolynomial_degree
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogNumerator_rescale
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogPolynomial_coeff_bound
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogKernel_abs_le
#print axioms Collatz.Theory.EffectiveIrrationality.twoLog_approximants
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMoment_signs
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMoment_abs_le
#print axioms Collatz.Theory.EffectiveIrrationality.twoLogMomentRight_lower
#print axioms Collatz.Theory.EffectiveIrrationality.two_log_power_transfer
#print axioms Collatz.Theory.EffectiveIrrationality.finite_gap_of_coprime_approximant
#print axioms Collatz.Theory.EffectiveIrrationality.log_enclose_rational
#print axioms Collatz.Theory.EffectiveIrrationality.log_two_log_three_finite_gap
#print axioms Collatz.Theory.EffectiveIrrationality.finite_two_log_bound

end EvanOman
