/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge.Analytic

/-!
# The Collatz challenge: statements whose proofs need a large dependency or a long computation

The third list of statements. It imports the first two lists and, through them, Mathlib; it does
not import the libraries its proofs depend on. The proofs are in the `Heavy` library, which is
not part of the default build, and `lake comparator --config comparator-heavy.json` checks them
against the statements written here. As in the other lists, every theorem ends in `sorry` on
purpose.
-/

@[expose] public section

namespace Collatz

/-! ## Definitions -/

/-- The exponent that Matveev's theorem gives for the numbers 2 and 3. -/
noncomputable def matveevExponent : ℝ :=
  1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (Real.log 2 * Real.log 3)

/-- The constant that goes with it. -/
noncomputable def matveevConstant : ℝ :=
  Real.exp (-(matveevExponent + 1)) / 4 ^ matveevExponent

/-! ## Proved here -/

/-- The gap hypothesis holds, with explicit constants: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `matveevConstant / K ^ matveevExponent`. The proof applies
Matveev's theorem on linear forms in logarithms (E. M. Matveev, 2000), as formalized in
jcobosmeta/lean-matveev-theorem. The exponent is about `5.9 * 10 ^ 8`. -/
theorem logGap_matveev : LogGap matveevConstant matveevExponent := by
  sorry

/-- Every cycle of length `k` contains a number that is at most
`k ^ (matveevExponent + 1) / (3 * matveevConstant)`. No hypothesis. The bound is explicit and
enormous (an elementary bound of about `k * 3 ^ k` is smaller for `k` up to roughly `10 ^ 10`);
what it has is that it is polynomial in `k`. It is `cycle_min_le_of_logGap` with its hypothesis
supplied by `logGap_matveev`. -/
theorem cycle_min_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (matveevExponent + 1) / (3 * matveevConstant) := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
