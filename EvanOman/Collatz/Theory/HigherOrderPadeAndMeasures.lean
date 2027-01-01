-- Ported to Lean v4.37.1 from EvanOman/collatz-lean at 7817f37 (file Collatz/Theory/HigherOrderPadeAndMeasures.lean); changes are listed in PORTING.txt.
module

public import EvanOman.Collatz.Theory.ChebyshevAndSharpPade

/-!
# Higher-order asymmetric Padé approximants, Sylvester-2310 Chebyshev bounds,
and sharp two-logarithm irrationality measures

This module sharpens both halves of `Collatz.Theory.ChebyshevAndSharpPade` (T8):

1. **Elementary Stirling sandwich and Sylvester-2310 LCM bounds:**
   An elementary derivative-based Stirling sandwich with gap `1/12`, combined
   with the period-2310 Sylvester factorial identity
   `1 + 1/6 + 1/10 + 1/2310 = 1/2 + 1/3 + 1/5 + 1/7 + 1/11`, yields coupled
   effective bounds for all `n`:
   - `Nat.lcmUpto n ≤ (29/10)^n` (improving Hanson's `3^n`),
   - `(127/50)^n ≤ Nat.lcmUpto n` for `97 ≤ n` and `(127/50)^n ≤ 5 * Nat.lcmUpto n`
     for all `n` (improving Chebyshev-30's `(49/20)^n / 4`).
2. **Exact Kummer double-carry cancellation and asymmetric `(5 : 4)` Padé separation:**
   For arbitrary `(n, b)` we prove the exact prime-power double-carry cancellation
   criterion for `padePolyQ n b`. Balancing the `(9/8)` Padé degrees at `n : b = 5 : 4`
   yields:
   - Effective moving-shift exponent `8` (`t ≤ 2^335 * M^8`, per-circuit base `√2.4390`),
     beating T8's effective `M^14` and even T8's PNT `M^9` completely effectively.
   - Multi-interval PNT moving-shift exponent `6` (`t ≤ 2^A * M^6`, per-circuit base
     `√2.4147`).
3. **Balanced `(3, 4, 6, 5)` Laurent kernel and opposite-sign two-row criterion:**
   Eliminating the lower-bound residual factor `T` via two adjacent shifted Laurent
   integrals of the positive-root kernel `(x-3)^2 (x-4)^3 (x-6)^2 (x-5) / x^4`
   yields:
   - Effective all-height bound `|S log 2 - K log 3| ≥ 1 / (10^26 * K^(107/10))`,
   - Optimal-prefactor all-height bound `|S log 2 - K log 3| ≥ log(4/3) / K^11`
     (and `1 / K^11` for `2 ≤ K`), crushing T8's `18` down to `11`,
   - Weak-PNT all-height bound `∃ C > 0, C / K^9 ≤ |S log 2 - K log 3|`.
-/

@[expose] public section

namespace EvanOman

namespace Collatz.Theory.HigherOrderPadeAndMeasures

/-! ## Elementary Stirling sandwich and Sylvester-2310 LCM bounds -/

section SylvesterLCM

open Finset

private theorem log_ratio_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 + t := fun t ht => by linarith [ht.1]
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 - t := fun t ht => by linarith [ht.2]
  have hlogDeriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have hp := h1 t ht
    have hm := h2 t ht
    have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      convert hnum.div hden hm.ne' using 1
      field_simp [hm.ne']
      ring
    convert hq.log (div_pos hp hm).ne' using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
    field_simp [hp.ne', hm.ne', hsq]
    ring
  constructor
  · let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have hp := h1 t ht
      have hm := h2 t ht
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      convert (hlogDeriv t ht).sub h2x using 1
      field_simp [hsq]
      ring
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg t (interior_subset ht)).deriv]
        have hp := h1 t (interior_subset ht)
        have hm := h2 t (interior_subset ht)
        have hsq : 0 < 1 - t ^ 2 := by nlinarith [hp, hm]
        positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp [g] at h0
    norm_num at h0
    linarith
  · let h : ℝ → ℝ := fun x => 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - Real.log ((1 + x) / (1 - x))
    have hh : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
      intro t ht
      have hp := h1 t ht
      have hm := h2 t ht
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [hp, hm]
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).const_mul 2) using 1; ring
      have hd3 : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
        have h1' : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_sub 1
        convert h1'.const_mul 3 using 1; ring
      have hq := hd2.div hd3 (by positivity : (3 : ℝ) * (1 - t ^ 2) ≠ 0)
      convert (hd1.add hq).sub (hlogDeriv t ht) using 1
      field_simp [hsq]
      ring
    have hmono : MonotoneOn h (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh t (interior_subset ht)).deriv]
        have hp := h1 t (interior_subset ht)
        have hm := h2 t (interior_subset ht)
        have hsq : 0 < 1 - t ^ 2 := by nlinarith [hp, hm]
        positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp [h] at h0
    norm_num at h0
    linarith

/-- Elementary Stirling sandwich with uniform gap `1/12` for all positive integers,
proved purely from monotonicity of `log(m!) - ((m + 1/2) log m - m)` and its
`1/(12m)`-adjusted partner. -/
theorem stirling_log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 / 2) * Real.log m - m + 11 / 12 ≤ Real.log (m.factorial : ℝ) ∧
      Real.log (m.factorial : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log m - m + 1 := by
  let f : ℕ → ℝ := fun k => Real.log (k.factorial : ℝ) - (((k : ℝ) + 1 / 2) * Real.log k - k)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      f (k + 1) ≤ f k ∧ f k - 1 / (12 * (k : ℝ)) ≤ f (k + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hu0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by positivity
    have hu1 : (1 : ℝ) / (2 * (k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have ⟨hlo, hhi⟩ := log_ratio_bounds hu0 hu1
    have hrat : (1 + 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) + 1)) =
        ((k : ℝ) + 1) / k := by
      have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
      field_simp [hne, hk0.ne']
      ring
    rw [hrat, Real.log_div hk1.ne' hk0.ne'] at hlo hhi
    have hdiff : f (k + 1) - f k =
        1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      dsimp [f]
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      ring
    have h1 : 1 ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      have hmul := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ k + 1 / 2)
      have hEq : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * k + 1))) = 1 := by
        have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have h2 : ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤
        1 + 1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ k + 1 / 2)
      have hEq : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * k + 1)) +
          2 * (1 / (2 * k + 1)) ^ 3 / (3 * (1 - (1 / (2 * k + 1)) ^ 2))) =
          1 + 1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
        have hne : (2 : ℝ) * k + 1 ≠ 0 := by linarith
        have hsq : (1 : ℝ) - (1 / (2 * k + 1)) ^ 2 = 4 * k * (k + 1) / (2 * k + 1) ^ 2 := by
          field_simp [hne]; ring
        rw [hsq]
        field_simp [hne, hk0.ne', hk1.ne']
        ring
      linarith
    push_cast
    constructor <;> linarith
  have hind : ∀ k : ℕ, 1 ≤ k → 11 / 12 ≤ f k - 1 / (12 * (k : ℝ)) ∧ f k ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp [f]
      norm_num
    | succ k hk ih =>
      have ⟨hs1, hs2⟩ := hstep k hk
      exact ⟨ih.1.trans hs2, hs1.trans ih.2⟩
  have ⟨hL, hU⟩ := hind m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h12 : (0 : ℝ) ≤ 1 / (12 * (m : ℝ)) := by positivity
  dsimp [f] at hL hU
  constructor <;> linarith

/-! ### Rational logarithm enclosures and analytic factorial-ratio bounds -/

end SylvesterLCM

/-! ## Exact Kummer double-carry cancellation and asymmetric `(5 : 4)` Padé separation -/

/-! ## Balanced `(3, 4, 6, 5)` Laurent kernel and opposite-sign two-log measures -/

section BalancedLaurentTwoLog

open Collatz.Theory.EffectiveIrrationality
open Collatz.Theory.ChebyshevAndSharpPade
open Polynomial MeasureTheory Set Filter
open scoped Interval

/-- Two-row opposite-sign simultaneous approximation criterion: when two families of
simultaneous rational approximants to `(x, y)` share the same residual sign pattern
(`r < 0 < s`) while their denominators have strictly opposite signs (`q₁ * q₂ < 0`),
at least one integer combination `m * a_k - n * b_k` is nonzero, eliminating the
lower-bound residual penalty `T` entirely. -/
theorem effective_two_log_of_opposite_sign_rows {x y D E ρ Q : ℝ}
    {q₁ q₂ a₁ a₂ b₁ b₂ : ℕ → ℤ}
    (hD : 0 < D) (hρ : 1 < ρ) (hQ : 1 ≤ Q)
    (hcoef : ∀ i, 1 ≤ i → |(q₁ i : ℝ)| ≤ D * Q ^ i ∧ |(q₂ i : ℝ)| ≤ D * Q ^ i)
    (hupper : ∀ i, 1 ≤ i →
      max |(q₁ i : ℝ) * x - a₁ i| |(q₁ i : ℝ) * y - b₁ i| ≤ E / ρ ^ i ∧
      max |(q₂ i : ℝ) * x - a₂ i| |(q₂ i : ℝ) * y - b₂ i| ≤ E / ρ ^ i)
    (hsigns : ∀ i, 1 ≤ i →
      (q₁ i : ℝ) * x - a₁ i < 0 ∧ 0 < (q₁ i : ℝ) * y - b₁ i ∧
      (q₂ i : ℝ) * x - a₂ i < 0 ∧ 0 < (q₂ i : ℝ) * y - b₂ i)
    (hprod : ∀ i, 1 ≤ i → (q₁ i : ℝ) * (q₂ i : ℝ) < 0)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m + n ≤ K) :
    let μ := Real.log Q / Real.log ρ
    1 / (2 * D * Q * (max 1 (2 * E)) ^ μ) * (K : ℝ) ^ (-μ) ≤ |m * x - n * y| := by
  let μ := Real.log Q / Real.log ρ
  let U := max 1 (2 * E)
  change 1 / (2 * D * Q * U ^ μ) * (K : ℝ) ^ (-μ) ≤ _
  have hK1 : 1 ≤ K := by omega
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) + n ≤ K := by exact_mod_cast hmn
  have hU : 1 ≤ U := le_max_left _ _
  have hE : 2 * E ≤ U := le_max_right _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hQ) (Real.log_nonneg hρ.le)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hU hK) hρ
  let i := j + 1
  have hi : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le j)
  let r₁ : ℝ := q₁ i * x - a₁ i
  let s₁ : ℝ := q₁ i * y - b₁ i
  let r₂ : ℝ := q₂ i * x - a₂ i
  let s₂ : ℝ := q₂ i * y - b₂ i
  let z₁ : ℤ := m * a₁ i - n * b₁ i
  let z₂ : ℤ := m * a₂ i - n * b₂ i
  let w₁ : ℝ := m * r₁ - n * s₁
  let w₂ : ℝ := m * r₂ - n * s₂
  let L : ℝ := m * x - n * y
  have he₁ : (z₁ : ℝ) + w₁ = q₁ i * L := by dsimp [z₁, w₁, r₁, s₁, L]; push_cast; ring
  have he₂ : (z₂ : ℝ) + w₂ = q₂ i * L := by dsimp [z₂, w₂, r₂, s₂, L]; push_cast; ring
  have hs := hsigns i hi
  have hw₁_neg : w₁ < 0 := by
    have h1 : (m : ℝ) * r₁ < 0 := mul_neg_of_pos_of_neg (by linarith) hs.1
    have h2 : 0 < (n : ℝ) * s₁ := mul_pos (by linarith) hs.2.1
    dsimp [w₁]; linarith
  have hw₂_neg : w₂ < 0 := by
    have h1 : (m : ℝ) * r₂ < 0 := mul_neg_of_pos_of_neg (by linarith) hs.2.2.1
    have h2 : 0 < (n : ℝ) * s₂ := mul_pos (by linarith) hs.2.2.2
    dsimp [w₂]; linarith
  have hnz : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (q₁ i : ℝ) * L = w₁ := by rw [← he₁, h.1, Int.cast_zero, zero_add]
    have h2 : (q₂ i : ℝ) * L = w₂ := by rw [← he₂, h.2, Int.cast_zero, zero_add]
    have hpos_prod : 0 < ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 := by
      have heq : ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 = ((q₁ i : ℝ) * L) * ((q₂ i : ℝ) * L) := by ring
      rw [heq, h1, h2]
      exact mul_pos_of_neg_of_neg hw₁_neg hw₂_neg
    have hnonpos : ((q₁ i : ℝ) * (q₂ i : ℝ)) * L ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hprod i hi).le (sq_nonneg L)
    linarith
  have hw_bound {r s : ℝ} (hub : max |r| |s| ≤ E / ρ ^ i) : |(m : ℝ) * r - n * s| ≤ 1 / 2 := by
    have hnn : 0 ≤ E / ρ ^ i := (abs_nonneg r).trans ((le_max_left _ _).trans hub)
    calc |(m : ℝ) * r - n * s|
        ≤ |(m : ℝ) * r| + |(n : ℝ) * s| := abs_sub _ _
      _ = m * |r| + n * |s| := by simp only [abs_mul, Nat.abs_cast]
      _ ≤ m * (E / ρ ^ i) + n * (E / ρ ^ i) := add_le_add
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hub) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hub) (Nat.cast_nonneg _))
      _ = ((m : ℝ) + n) * (E / ρ ^ i) := by ring
      _ ≤ K * (E / ρ ^ i) := mul_le_mul_of_nonneg_right hmn' hnn
      _ ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
          have hb := (mul_le_mul_of_nonneg_right hE hKpos.le).trans hj'.le
          change 2 * E * K ≤ ρ ^ i at hb
          linarith
  have hhalf : 1 / 2 ≤ D * Q ^ i * |L| := by
    rcases hnz with hz | hz
    · have hunit : (1 : ℝ) ≤ |(z₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have htri : |(z₁ : ℝ)| ≤ |(z₁ : ℝ) + w₁| + |w₁| := by
        simpa only [add_sub_cancel_right] using abs_sub ((z₁ : ℝ) + w₁) w₁
      have hwm := hw_bound (hupper i hi).1
      have hmarg : 1 / 2 ≤ |(q₁ i : ℝ) * L| := by rw [← he₁]; linarith
      rw [abs_mul] at hmarg
      exact hmarg.trans (mul_le_mul_of_nonneg_right (hcoef i hi).1 (abs_nonneg L))
    · have hunit : (1 : ℝ) ≤ |(z₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have htri : |(z₂ : ℝ)| ≤ |(z₂ : ℝ) + w₂| + |w₂| := by
        simpa only [add_sub_cancel_right] using abs_sub ((z₂ : ℝ) + w₂) w₂
      have hwm := hw_bound (hupper i hi).2
      have hmarg : 1 / 2 ≤ |(q₂ i : ℝ) * L| := by rw [← he₂]; linarith
      rw [abs_mul] at hmarg
      exact hmarg.trans (mul_le_mul_of_nonneg_right (hcoef i hi).2 (abs_nonneg L))
  have hscale : (ρ ^ j) ^ μ = Q ^ j := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (j : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = Q from Real.rpow_logb hρpos hρ.ne' hQpos]
  have hjQ : Q ^ j ≤ U ^ μ * (K : ℝ) ^ μ := by
    rw [← hscale, ← Real.mul_rpow hUpos.le hKpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hj hμ
  have hQi : D * Q ^ i ≤ (D * Q * U ^ μ) * (K : ℝ) ^ μ := calc
    D * Q ^ i = (D * Q) * Q ^ j := by simp only [i, pow_succ]; ring
    _ ≤ (D * Q) * (U ^ μ * (K : ℝ) ^ μ) := mul_le_mul_of_nonneg_left hjQ (by positivity)
    _ = _ := by ring
  have hfin := hhalf.trans (mul_le_mul_of_nonneg_right hQi (abs_nonneg L))
  rw [Real.rpow_neg hKpos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  change 1 ≤ |L| * (2 * D * Q * U ^ μ * (K : ℝ) ^ μ)
  linarith only [hfin]

/-- Strict sign alternation of coefficients is preserved under multiplication by `(X - C a)` for `a > 0`. -/
theorem pos_root_alternating_mul (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a : ℤ} (ha : 0 < a) :
    (P * (X - C a)).natDegree = d + 1 ∧
    ∀ j ≤ d + 1, 0 < (-1 : ℤ) ^ (d + 1 - j) * (P * (X - C a)).coeff j := by
  have hPne : P ≠ 0 := by
    intro h0; have := hsign 0 (Nat.zero_le d); rw [h0, coeff_zero, mul_zero] at this; omega
  have hmon : (X - C a : ℤ[X]).Monic := monic_X_sub_C a
  have hdeg' : (P * (X - C a)).natDegree = d + 1 := by
    rw [mul_comm, hmon.natDegree_mul' hPne, natDegree_X_sub_C, hdeg]; omega
  refine ⟨hdeg', fun j hj => ?_⟩
  rw [mul_sub, coeff_sub, coeff_mul_C]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [coeff_mul_X_zero, zero_sub, show d + 1 - 0 = (d - 0) + 1 by omega, pow_succ]
    have h0 := hsign 0 (Nat.zero_le d)
    have heq : (-1 : ℤ) ^ (d - 0) * (-1) * -(P.coeff 0 * a) = a * ((-1 : ℤ) ^ (d - 0) * P.coeff 0) := by ring
    rw [heq]
    exact mul_pos ha h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    rw [coeff_mul_X]
    by_cases hk : k = d
    · rw [hk]
      have hzero : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, zero_mul, sub_zero, Nat.sub_self, pow_zero, one_mul]
      simpa using hsign d le_rfl
    · have hklt : k < d := by omega
      have h1 := hsign k hklt.le
      have h2 := hsign (k + 1) (by omega)
      have hpow : d - k = (d + 1 - (k + 1)) := by omega
      have hpow2 : d + 1 - (k + 1) = (d - (k + 1)) + 1 := by omega
      have heq : (-1 : ℤ) ^ (d + 1 - (k + 1)) * (P.coeff k - P.coeff (k + 1) * a) =
          (-1 : ℤ) ^ (d - k) * P.coeff k + a * ((-1 : ℤ) ^ (d - (k + 1)) * P.coeff (k + 1)) := by
        rw [← hpow]
        conv_lhs => rw [show (-1 : ℤ) ^ (d - k) * (P.coeff k - P.coeff (k + 1) * a) =
          (-1 : ℤ) ^ (d - k) * P.coeff k - a * ((-1 : ℤ) ^ (d - k) * P.coeff (k + 1)) by ring]
        rw [show d - k = (d - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [heq]
      have ha2 : 0 < a * ((-1 : ℤ) ^ (d - (k + 1)) * P.coeff (k + 1)) := mul_pos ha h2
      omega

theorem pos_root_alternating_mul_pow (P : ℤ[X]) {d : ℕ}
    (hdeg : P.natDegree = d)
    (hsign : ∀ j ≤ d, 0 < (-1 : ℤ) ^ (d - j) * P.coeff j)
    {a : ℤ} (ha : 0 < a) (k : ℕ) :
    (P * (X - C a) ^ k).natDegree = d + k ∧
    ∀ j ≤ d + k, 0 < (-1 : ℤ) ^ (d + k - j) * (P * (X - C a) ^ k).coeff j := by
  induction k with
  | zero => simpa using ⟨hdeg, hsign⟩
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact pos_root_alternating_mul _ ih.1 ih.2 ha

end BalancedLaurentTwoLog

end Collatz.Theory.HigherOrderPadeAndMeasures

/-! ## Transitive dependencies -/

#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.stirling_log_factorial_bounds
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.effective_two_log_of_opposite_sign_rows
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pos_root_alternating_mul
#print axioms Collatz.Theory.HigherOrderPadeAndMeasures.pos_root_alternating_mul_pow

end EvanOman
