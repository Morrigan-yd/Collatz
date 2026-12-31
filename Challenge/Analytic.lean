/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Challenge

/-!
# The Collatz challenge: statements that need real numbers

The second list of statements. It imports `Challenge.lean` for `step` and `iter`, and Mathlib for
the real numbers, logarithms and real powers. Everything else is as in `Challenge.lean`: every
theorem ends in `sorry` on purpose, the proofs are in the `Collatz` library, and
`lake comparator --config comparator-analytic.json` checks the theorems of the part
"Proved here" against the statements written here.

Statements whose proofs need a large dependency are in `Challenge/Heavy.lean`.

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

/-- `S` has positive lower density: from some point on, at least a fixed positive proportion of
the numbers below `N` lie in `S`. -/
def HasPositiveLowerDensity (S : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → δ * N ≤ ((S ∩ Set.Iio N).ncard : ℝ)

/-- Every positive number that is not divisible by 3 is reached from a positive lower density of
starting numbers. -/
def PredecessorsHavePositiveDensity : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 → HasPositiveLowerDensity {n | ∃ k, iter k n = a}

/-! ## Proved here -/

/-- **Conditional on `LogGap c μ`.** If the gap between `L * log 2` and `K * log 3` is at least
`c / K ^ μ`, then every cycle of length `k` contains a number that is at most
`k ^ (μ + 1) / (3 * c)`.

What the hypothesis is. With `μ = 13.3` it is a theorem: Rhin (1987) proved
`|u * log 2 + v * log 3| ≥ max |u| |v| ^ (-13.3)`, which gives `LogGap c 13.3` for an explicit
`c`. That theorem is not proved in this repository, which is why it stands here as a
hypothesis; it is proved in the third list, `Challenge/Heavy.lean`, with exponent 48
(`logGap_pade`) and with a far larger one (`logGap_matveev`). As a bound on the length of a cycle
the conclusion says less than `cycle_length_ge`, so this theorem is a link and not a new bound: it turns any better lower bound on the gap into a
better bound on cycles. A proof that `log 3 / log 2` has irrationality exponent 2 would give the
hypothesis for every `μ > 1`, with a constant `c` that such a proof need not make explicit. -/
theorem cycle_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (μ + 1) / (3 * c) := by
  sorry

/-- **Conditional on `LogGap c μ`.** A paradoxical sequence of length `j` has, among its first
`j` terms, one that is at most `j ^ (μ + 1) / (3 * c)`.

This is the analogue of the theorem above for sequences that need not close up: a cycle of the
shortcut map through a number above 2 is a paradoxical sequence that ends exactly where it
starts. It combines the hypothesis with an inequality of Rozier and Terracol (2026, Theorem 4.2
and Corollary 4.3): the gap `j * log 2 - q * log 3` of a paradoxical sequence with `q` odd steps
is at most `q / (3 * h)`, where `h` is the harmonic mean of its odd terms. They pair that
inequality with Rhin's estimate of the gap only in the heuristic part of their paper, and they
do not state this bound. It says that a paradoxical sequence cannot stay among large numbers:
only numbers that are small against the length can get the help they need from the `+ 1` of the
odd steps. -/
theorem isParadoxical_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ (shortIter i n : ℝ) ≤ (j : ℝ) ^ (μ + 1) / (3 * c) := by
  sorry

/-- **Conditional on `LogGap c μ`.** If the first `j` shortcut steps from `n` have
`3 ^ q < 2 ^ j`, where `q` counts the odd ones, and `j ^ (μ + 1) < 3 * c * n`, then `n` falls
below itself within those `j` steps.

In the words of the literature: the stopping time of `n` equals its coefficient stopping time
whenever the latter is small against `n` (Terras, 1976, conjectured that the two are equal for
every `n ≥ 2`). It follows from the theorem above, because until a number has fallen below itself the
least term of its sequence is the number itself. It reduces the conjecture, above any verified
range, to a statement about parity patterns alone: that every large `n` gets below the line
`3 ^ q = 2 ^ j` within about `n ^ (1 / (μ + 1))` steps. That statement is open. -/
theorem exists_shortIter_lt_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j) (hsmall : (j : ℝ) ^ (μ + 1) < 3 * c * n) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  sorry

/-- **Conditional on `PredecessorsHavePositiveDensity`.** If one positive number never reaches 1,
then the numbers that never reach 1 have positive lower density.

The hypothesis is strong (for the target 1 it says that a positive proportion of all numbers
reach 1). It was claimed in 2026 with a formal proof by its author (L. Mazur, "Positive lower
density of Collatz predecessors"); it is not proved in this repository. If it holds, then "almost
every number reaches 1" is no weaker than the conjecture: a set of density zero cannot have
positive lower density. -/
theorem positiveDensity_of_not_reachesOne (h : PredecessorsHavePositiveDensity) {n : ℕ}
    (hn : 0 < n) (hnot : ¬ ReachesOne n) :
    HasPositiveLowerDensity {m | 0 < m ∧ ¬ ReachesOne m} := by
  sorry

/-- **Conditional on `PredecessorsHavePositiveDensity`.** If one trajectory is unbounded, then
the numbers with an unbounded trajectory have positive lower density. -/
theorem positiveDensity_of_unbounded (h : PredecessorsHavePositiveDensity) {n : ℕ}
    (hunb : ∀ B, ∃ k, B < iter k n) :
    HasPositiveLowerDensity {m | ∀ B, ∃ k, B < iter k m} := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
