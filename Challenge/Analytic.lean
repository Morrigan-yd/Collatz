/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Challenge

/-!
# The Collatz challenge: statements that need real numbers

The second list of statements. It imports `Challenge.lean` for `step` and `iter`, and Mathlib for
the real numbers, logarithms and real powers. Everything else is as in `Challenge.lean`: every
theorem ends in `sorry` on purpose, the proofs are in the `Collatz` library, and
`lake comparator --config comparator-analytic.json` checks the theorems of the part
"Proved here" against the statements written here.

Several statements here are **conditional**: they have a named hypothesis, and they are proved
with that hypothesis as written, not without it. The hypothesis is the point: it isolates what a
result from elsewhere would have to supply.
-/

@[expose] public section

namespace Collatz

/-! ## Definitions -/

/-- `LogGap c μ` says: whenever `3 ^ K < 2 ^ L` with `K > 0`, the gap `L * log 2 - K * log 3`
is at least `c / K ^ μ`. -/
def LogGap (c μ : ℝ) : Prop :=
  ∀ K L : ℕ, 0 < K → 3 ^ K < 2 ^ L → c / (K : ℝ) ^ μ ≤ L * Real.log 2 - K * Real.log 3

/-! ## Proved here -/

/-- **Conditional on `LogGap c μ`.** If the gap between `L * log 2` and `K * log 3` is at least
`c / K ^ μ`, then every cycle of length `k` contains a number that is at most
`k ^ (μ + 1) / (3 * c)`.

What the hypothesis is. With `μ = 13.3` it is a theorem: Rhin (1987) proved
`|u * log 2 + v * log 3| ≥ max |u| |v| ^ (-13.3)`, which gives `LogGap c 13.3` for an explicit
`c`. That theorem is not proved in this repository, which is why it stands here as a
hypothesis. With that exponent the conclusion is weak (it says less than `cycle_length_ge`), so
this theorem is a link and not a new bound: it turns any better lower bound on the gap into a
better bound on cycles. A proof that `log 3 / log 2` has irrationality exponent 2 would give the
hypothesis for every `μ > 1`, with a constant `c` that such a proof need not make explicit. -/
theorem cycle_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (μ + 1) / (3 * c) := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
