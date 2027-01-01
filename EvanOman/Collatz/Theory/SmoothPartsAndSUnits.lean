-- Ported to Lean v4.37.1 from EvanOman/collatz-lean at 7817f37 (file Collatz/Theory/SmoothPartsAndSUnits.lean); changes are listed in PORTING.txt.
module

public import EvanOman.Collatz.Theory.EffectiveIrrationality

/-!
# Smooth parts, rough parts and effective separation of powers of two and three

The two parts of a natural number separate its prime powers according to membership
in a finite set. For the primes two and three, this file classifies consecutive smooth
numbers, bounds the height at any fixed positive shift, and proves an optimal uniform
prefactor at exponent 48 for the logarithmic gap.
-/

@[expose] public section

namespace EvanOman

namespace Collatz.Theory.SmoothPartsAndSUnits

/-! ## Projection onto a finite set of primes

Mathlib assigns the zero factorization to zero. Accordingly the smooth part of
zero is one and its rough part is zero. Composite elements of the indexing set
have exponent zero, so a separate primality certificate for the set is unnecessary.
-/

/-! ## A uniform LCM estimate and effective two-logarithm constants -/

section TwoLogConstants

open Collatz.Theory.EffectiveIrrationality
open Finset

/-- The multinomial coefficient attached to the subdivision `6 = 3 + 2 + 1`. -/
private def sixBlock (m : ℕ) := (6*m).choose (3*m) * (3*m).choose (2*m)

private theorem sixBlock_pos (m : ℕ) : 0 < sixBlock m :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private theorem sixBlock_factorial (m : ℕ) :
    sixBlock m * (3*m).factorial * (2*m).factorial * m.factorial = (6*m).factorial := by
  have step (r s : ℕ) := Nat.choose_mul_factorial_mul_factorial
    (show r ≤ r+s by omega)
  have h := step (3*m) (3*m)
  have j := step (2*m) m
  rw [show 3*m + 3*m = 6*m by omega, show 6*m - 3*m = 3*m by omega] at h
  rw [show 2*m + m = 3*m by omega, show 3*m - 2*m = m by omega] at j
  unfold sixBlock
  rw [← h, ← j]
  ring

/-- Every prime power in `(m,6m]` contributes a carry to the multinomial. -/
private theorem sixBlock_dvd (m : ℕ) :
    Nat.lcmUpto (6*m) ∣ Nat.lcmUpto m * sixBlock m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sixBlock]
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
      (mul_ne_zero (Nat.lcmUpto_ne_zero _) (sixBlock_pos _).ne')).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (sixBlock_pos _).ne',
    add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  let s := Ico 1 (p.log (6*m)+1)
  have hf (u : ℕ) (hu : u ≤ 6*m) :
      u.factorial.factorization p = ∑ i ∈ s, u / p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt (by omega))
  have h := congrArg (fun k : ℕ ↦ k.factorization p) (sixBlock_factorial m)
  have hpos := sixBlock_pos m
  simp (disch := positivity) only [Nat.factorization_mul, add_apply] at h
  simp (disch := omega) only [hf] at h
  have carry (q : ℕ) (h0 : 0 < q) (hq : q ≤ 6*m) :
      3*m/q + 2*m/q + m/q + (if m < q then 1 else 0) ≤ 6*m/q := by
    have cv (u d : ℕ) (hd : 0 < d) (he : u*d=6) :
        u*m/q = (6*m/q)/d := by
      rw [Nat.div_div_eq_div_mul, mul_comm q d, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [← he, mul_right_comm, Nat.mul_div_cancel _ hd]
    have cv1 := cv 1 6 (by decide) (by decide)
    rw [one_mul] at cv1
    rw [cv 3 2 (by decide) (by decide), cv 2 3 (by decide) (by decide), cv1]
    split_ifs with hg
    · have hlow := Nat.div_pos hq h0
      have hlt : 6*m/q < 6 := (Nat.div_lt_iff_lt_mul h0).mpr (by omega)
      omega
    · omega
  have hs := sum_le_sum (s := s) (fun i hi ↦ carry (p^i) (pow_pos hp.pos _)
    (Nat.pow_le_of_le_log (by positivity : 6*m ≠ 0) (show i ≤ p.log (6*m) by
      have := (mem_Ico.mp hi).2
      omega)))
  simp only [sum_add_distrib, sum_boole] at hs
  have hh : s.filter (fun i ↦ m < p^i) = Ioc (p.log m) (p.log (6*m)) := by
    ext i
    simp [s, ← Nat.log_lt_iff_lt_pow hp.one_lt hm]
    omega
  rw [hh, Nat.card_Ioc, Nat.cast_id] at hs
  omega

private theorem sixBlock_le (m : ℕ) : sixBlock m ≤ 432^m := by
  have h1 : (6*m).choose (3*m) ≤ 64^m := by
    simpa only [Nat.centralBinom, show 6*m = 2*(3*m) by omega,
      pow_mul, show (4:ℕ)^3 = 64 by decide] using Nat.centralBinom_le_four_pow (3*m)
  have h2 : 4^m * (3*m).choose (2*m) ≤ 27^m := by
    have h := single_le_sum (f := fun j : ℕ ↦ 2^j * 1^(3*m-j) * (3*m).choose j)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (show 2*m < 3*m+1 by omega))
    have he := add_pow (2:ℕ) 1 (3*m)
    simp only [Nat.cast_id] at he
    rw [← he] at h
    simpa only [one_pow, mul_one, pow_mul, show (2:ℕ)^2=4 by decide,
      show (2+1 : ℕ)^3=27 by decide] using h
  unfold sixBlock
  calc
    _ ≤ 64^m * (3*m).choose (2*m) := Nat.mul_le_mul_right _ h1
    _ = 16^m * (4^m * (3*m).choose (2*m)) := by rw [← mul_assoc, ← mul_pow]; rfl
    _ ≤ 16^m * 27^m := Nat.mul_le_mul_left _ h2
    _ = 432^m := by rw [← mul_pow]; rfl

set_option maxRecDepth 16384 in
private theorem lcmUpto_small_seven_halves {n : ℕ} (hn : n ≤ 210) :
    Nat.lcmUpto n * 2^n ≤ 7^n := by
  have cert : (List.range 211).all
      (fun j => decide (Nat.lcmUpto j * 2^j ≤ 7^j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert n (List.mem_range.mpr (by omega)))

/-- A uniform denominator bound with no prefactor. Above 210 the slack between
the multinomial growth `432` and `(7/2)^5` pays for rounding to a multiple of six. -/
theorem lcmUpto_le_seven_halves_pow (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (7/2 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 210
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast lcmUpto_small_seven_halves hn
    let m := (n+5)/6
    have hm : m < n := by dsimp [m]; omega
    have hround : n ≤ 6*m := by dsimp [m]; omega
    have hexp : 6*m ≤ n+5 := by dsimp [m]; omega
    have hg : 35 ≤ m := by dsimp [m]; omega
    have step : Nat.lcmUpto n ≤ Nat.lcmUpto m * 432^m :=
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hround)).trans
        ((Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (sixBlock_pos _))
          (sixBlock_dvd m)).trans (Nat.mul_le_mul_left _ (sixBlock_le m)))
    let r := (7/2 : ℝ)
    have hslack : r^5 ≤ (r^5 / 432)^m :=
      (by norm_num [r] : r^5 ≤ (r^5 / 432)^35).trans
        (pow_le_pow_right₀ (by norm_num [r]) hg)
    have hpaid : r^5 * (432:ℝ)^m ≤ (r^5)^m := by
      rwa [div_pow (r^5) 432, le_div_iff₀ (by positivity)] at hslack
    change _ ≤ r^n
    apply le_of_mul_le_mul_left (a := r^5) _ (by positivity)
    calc
      _ ≤ r^5 * ((Nat.lcmUpto m : ℝ) * (432:ℝ)^m) := by
        gcongr
        exact_mod_cast step
      _ ≤ r^m * (r^5 * 432^m) := by rw [mul_left_comm]; gcongr; exact ih m hm
      _ ≤ r^m * (r^5)^m := by gcongr
      _ = r^(6*m) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ r^(n+5) := pow_le_pow_right₀ (by norm_num [r]) hexp
      _ = r^5 * r^n := by rw [pow_add, mul_comm]

private theorem sixBlock_moment_estimates (i : ℕ) :
    let d := (Nat.lcmUpto (16*i+1) : ℝ)
    |(twoLogCoeff i : ℝ)| ≤ 35*(6*(10:ℝ)^36)^i ∧
    d*|twoLogMomentLeft i| ≤ 7/(52/5 : ℝ)^i ∧
    d*|twoLogMomentRight i| ≤ 7/(52/5 : ℝ)^i ∧
    (1/1000:ℝ)/(7000000000:ℝ)^i ≤ d*twoLogMomentRight i := by
  let r := (7/2 : ℝ)
  let d := (Nat.lcmUpto (16*i+1) : ℝ)
  have hd : d ≤ r^(16*i+1) := lcmUpto_le_seven_halves_pow _
  have hc : |((twoLogPolynomial i).coeff (12*i) : ℝ)| ≤ 10^(28*i+1) := by
    exact_mod_cast twoLogPolynomial_coeff_bound i (12*i)
  refine ⟨?_, ?_⟩
  · simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc
      _ ≤ r^(16*i+1) * 10^(28*i+1) := mul_le_mul hd hc (abs_nonneg _) (by positivity)
      _ = 35*((r^16*10^28)^i) := by
        rw [pow_succ', pow_succ' (10:ℝ), pow_mul, pow_mul, mul_pow]
        dsimp [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num [r]) _) (by norm_num)
  have upper {z : ℝ} (h : |z| ≤ 2*(((9/10)/4^8:ℝ)^(2*i))) :
      d*|z| ≤ 7/(52/5 : ℝ)^i := by
    calc
      _ ≤ r^(16*i+1) * (2*(((9/10)/4^8:ℝ)^(2*i))) :=
        mul_le_mul hd h (abs_nonneg _) (by positivity)
      _ = 7 * (r^16 * (((9/10)/4^8:ℝ)^2))^i := by
        rw [pow_succ', pow_mul, pow_mul, mul_pow]
        dsimp [r]; ring
      _ ≤ 7 * ((52/5 : ℝ)⁻¹)^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num [r]) _) (by norm_num)
      _ = _ := by rw [inv_pow, div_eq_mul_inv 7]
  have hz : 0 ≤ (((9/10)/4^8:ℝ)^(2*i)) := by positivity
  refine ⟨upper (twoLogMoment_abs_le i).1,
    upper ((twoLogMoment_abs_le i).2.trans (by linarith only [hz])), ?_⟩
  have hdlo : (65536:ℝ)^i ≤ d := by
    change _ ≤ (Nat.lcmUpto (16*i+1):ℝ)
    exact_mod_cast (show (65536:ℕ)^i ≤ Nat.lcmUpto (16*i+1) by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Nat.lcmUpto_pos _
      · rw [show (65536:ℕ) = 2^16 by decide, ← pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans
          (Chebyshev.two_pow_le_lcmUpto (by omega)))
  calc
    _ = (1/1000:ℝ)*((1/7000000000:ℝ)^i) := by
      rw [one_div (7000000000:ℝ), inv_pow, div_eq_mul_inv]
    _ ≤ (1/144:ℝ)*(65536*(1/20000000:ℝ)^2)^i :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
        (by positivity) (by positivity)
    _ = (65536:ℝ)^i*((1/144:ℝ)*(1/20000000:ℝ)^(2*i)) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := mul_le_mul hdlo (twoLogMomentRight_lower i) (by positivity) (by dsimp [d]; positivity)

private theorem round_sixBlock_measure {K : ℕ} (hk : 0 < K) :
    let B := 6*(10:ℝ)^36*7000000000
    let μ := Real.log B / Real.log (52/5)
    1 / ((10:ℝ)^132*(K:ℝ)^46) ≤
      min (1/2) (1/1000) / (35*B*(max 1 (8*(7:ℝ)))^μ) * (K:ℝ)^(-μ) := by
  let B := 6*(10:ℝ)^36*7000000000
  let μ := Real.log B / Real.log (52/5)
  change _ ≤ min (1/2:ℝ) (1/1000) / (35*B*(max 1 (8*(7:ℝ)))^μ) * (K:ℝ)^(-μ)
  have hμ : μ ≤ 46 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 52/5))).mpr
    have hb : B ≤ (52/5 : ℝ)^46 := by norm_num [B]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by dsimp [B]; positivity) hb
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have pow46 {x : ℝ} (hx : 1 ≤ x) : x^μ ≤ x^46 := by
    rw [← Real.rpow_natCast x 46]
    exact Real.rpow_le_rpow_of_exponent_le hx hμ
  have hc : 1000 * (35*B*(56:ℝ)^μ) ≤ 10^132 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow46 (by norm_num)) (by positivity))
      (by norm_num)).trans (by norm_num [B])
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    show max 1 (8*(7:ℝ)) = 56 by norm_num, Real.rpow_neg (Nat.cast_nonneg K),
    div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hc (pow46 hk') (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

/-- Applying the signed-moment criterion with the uniform `(7/2)^n` denominator
estimate gives exponent 46 directly, before finite-denominator improvement. -/
theorem two_log_power_bound_forty_six (S K : ℕ) (hk : 0 < K) :
    1 / ((10:ℝ)^132 * (K:ℝ)^46) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  apply two_log_power_transfer (F := fun k => 1 / ((10:ℝ)^132 * (k:ℝ)^46)) _ _ S K hk
  · intro k hk'
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk'
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (100:ℝ) ≤ 10^132).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk₁))
  · intro m n k hm hn hmk hnk
    choose A B hA hB using twoLog_approximants
    apply (round_sixBlock_measure (K := k) (by omega)).trans
    apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
      (c := 1/1000) (D := 35) (E := 7) (ρ := 52/5)
      (Q := 6*10^36) (T := 7000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmk hnk
    · exact fun i => (sixBlock_moment_estimates i).1
    · intro i
      rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
      exact max_le (sixBlock_moment_estimates i).2.1 (sixBlock_moment_estimates i).2.2.1
    · intro i
      rw [hA i, hB i]
      obtain ⟨hl, hr⟩ := twoLogMoment_signs i
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
        (mul_nonneg (by positivity) hr)
    · intro i
      rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
      exact (sixBlock_moment_estimates i).2.2.2.trans (le_max_right _ _)

/-- The convergent `485/306` controls the first 200 denominators. -/
private theorem small_two_log_gap (S K : ℕ) (hk : 0 < K) (hmax : K ≤ 200) :
    1 / (1000 : ℝ) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  have hres : |(485:ℝ)*Real.log 2 - 306*Real.log 3| ≤ 1/900 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
      Real.log_three_lt_d9, Real.log_three_gt_d9]
  have h := finite_gap_of_coprime_approximant (P := 485) (Q := 306) (S := (S:ℤ))
    (K := (K:ℤ)) (u := Real.log 2) (v := Real.log 3) (G := 1/1000)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by exact_mod_cast hk)
    (by omega) (Real.log_pos (by norm_num))
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h
  apply h
  have hb := mul_le_mul (by exact_mod_cast hmax : (K:ℝ) ≤ 200) hres (abs_nonneg _) (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- Beyond denominator one, the finite certificates and the Laurent bound
give prefactor one at exponent 48. -/
theorem two_log_power_bound_of_two_le (S K : ℕ) (hK : 2 ≤ K) :
    1 / (K : ℝ)^48 ≤ |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  have hk : 0 < K := by omega
  by_cases hsmall : K ≤ 200
  · apply le_trans _ (small_two_log_gap S K hk hsmall)
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (1000 : ℝ) ≤ 2^48 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast hK
  by_cases hmed : K ≤ 10^100
  · apply le_trans _ (finite_two_log_bound hk hmed)
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (10 : ℝ)^110 ≤ 200^48 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast (show 200 ≤ K by omega)
  apply le_trans _ (two_log_power_bound_forty_six S K hk)
  apply one_div_le_one_div_of_le (by positivity)
  have hlarge : (10 : ℝ)^100 ≤ K := by exact_mod_cast le_of_lt (lt_of_not_ge hmed)
  calc
    _ ≤ ((10 : ℝ)^100)^2 * (K : ℝ)^46 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (K : ℝ)^2 * K^46 := by gcongr
    _ = _ := by ring

private theorem log_four_thirds_eq :
    Real.log (4/3) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num

/-- The uniform exponent-48 floor with its optimal prefactor, attained at
numerator two and denominator one. -/
theorem two_log_power_bound_optimal (S K : ℕ) (hk : 0 < K) :
    Real.log (4/3) / (K : ℝ)^48 ≤ |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simp only [Nat.cast_one, one_pow, div_one, one_mul, log_four_thirds_eq]
    by_cases hs : S ≤ 1
    · have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S : ℝ) ≤ 1)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      exact (by linarith [Real.log_two_lt_d9, Real.log_three_gt_d9] :
        2*Real.log 2 - Real.log 3 ≤ -((S : ℝ)*Real.log 2 - Real.log 3)).trans (neg_le_abs _)
    · have h := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 2 ≤ S by omega) : (2 : ℝ) ≤ S)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      exact (sub_le_sub_right h _).trans (le_abs_self _)
  · have hc : Real.log (4/3) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)).trans (by norm_num)
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (two_log_power_bound_of_two_le S K (by omega))

end TwoLogConstants

/-! ## Consecutive powers and consecutive smooth numbers -/

/-! ## From logarithmic gaps to integer gaps -/

/-! ## Rough parts of sums and differences of pure powers -/

/-! ## Smooth pairs at an arbitrary positive shift -/

/-! ## The case of a zero exponent in a power difference -/

/-! ## Shifted dyadic valuations -/

/-! ## Quadratic smooth-part estimates and open circuit chains -/

end Collatz.Theory.SmoothPartsAndSUnits

/-! ## Axiom audit -/

#print axioms Collatz.Theory.SmoothPartsAndSUnits.lcmUpto_le_seven_halves_pow
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_forty_six
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_of_two_le
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_optimal

end EvanOman
