-- Ported to Lean v4.37.1 from EvanOman/collatz-lean at 7817f37 (file Collatz/Theory/ChebyshevAndSharpPade.lean); changes are listed in PORTING.txt.
module

public import EvanOman.Collatz.Theory.SmoothPartsAndSUnits
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Chebyshev bounds and cancellation in integer Padé rows

A finite Sylvester decomposition gives `Nat.lcmUpto n ≤ 3^n`. A
complementary factorial quotient on blocks of thirty gives an effective
lower bound. Together they produce a common divisor growing at least as
`(51/40)^r/16` for both adjacent Padé rows at `1/9`.

This yields exponent fourteen for moving shifts and the explicit
per-circuit base `√2.4704`. The prime number theorem gives exponent
nine with a uniform leading constant. The signed Laurent moments give
the independent all-denominator two-log bound `log(4/3) / K^18`.

The Sylvester argument follows Hanson, *On the Product of the Primes*.
The Padé rows are those of Bennett, Filaseta and Trifonov,
*On the factorization of consecutive integers*, §§3 and 5.
-/

@[expose] public section

namespace EvanOman

namespace Collatz.Theory.ChebyshevAndSharpPade

/-! ## Carries and a common polynomial divisor -/

/-! ## Elementary upper and lower estimates for the LCM -/

/-! ## Effective and asymptotic moving-shift estimates -/

/-! ## Weighted Laurent coefficients and the two-logarithm bound -/

section Laurent
open Collatz.Theory.EffectiveIrrationality
open Polynomial MeasureTheory Set
open scoped Interval

private theorem weighted_coeff_mul_root (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w^j ≤ M) (a : ℤ) (j : ℕ) :
    |(P * (X-C a)).coeff j| * w^j ≤ M * (w + |a|) := by
  rw [mul_sub, coeff_sub, coeff_mul_C, mul_add]
  have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (pow_nonneg hw 0)).trans (h 0)
  cases j with
  | zero =>
    simp only [coeff_mul_X_zero, zero_sub, abs_neg, abs_mul, pow_zero, mul_one]
    have h0 := h 0
    simp only [pow_zero, mul_one] at h0
    exact (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hM hw))
  | succ j =>
    rw [coeff_mul_X]
    calc
      _ ≤ (|P.coeff j| + |P.coeff (j+1)*a|)*w^(j+1) :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hw _)
      _ = (|P.coeff j| * w^j)*w + (|P.coeff (j+1)| * w^(j+1))*|a| := by
        rw [abs_mul, pow_succ]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (h j) hw)
        (mul_le_mul_of_nonneg_right (h (j+1)) (abs_nonneg a))

/-- Multiplication by a power of a linear factor costs at most
`(w + |a|)^k` in a radius-`w` weighted coefficient bound. -/
theorem weighted_coeff_mul_root_pow (P : ℤ[X]) {M w : ℤ} (hw : 0 ≤ w)
    (h : ∀ j, |P.coeff j| * w^j ≤ M) (a : ℤ) (k j : ℕ) :
    |(P * (X - C a)^k).coeff j| * w^j ≤ M * (w + |a|)^k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ (w + |a|), ← mul_assoc]
    exact weighted_coeff_mul_root _ hw ih a j

end Laurent

end Collatz.Theory.ChebyshevAndSharpPade

/-! ## Transitive dependencies -/

#print axioms Collatz.Theory.ChebyshevAndSharpPade.weighted_coeff_mul_root_pow

end EvanOman
