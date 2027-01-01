/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Challenge

/-!
# The Collatz challenge: statements that need real numbers or finite sets

The second list of statements. It imports `Challenge.lean` for `step` and `iter`, and Mathlib for
the real numbers, logarithms and real powers, and for finite sets. Everything else is as in
`Challenge.lean`: every theorem ends in `sorry` on purpose, the proofs are in the `Collatz`
library, and `lake comparator --config comparator-analytic.json` checks the theorems of the part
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

/-- `S` has natural density 1: for every `ε > 0`, from some point on, at least the proportion
`1 - ε` of the numbers below `N` lie in `S`. -/
def HasDensityOne (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (1 - ε) * N ≤ ((S ∩ Set.Iio N).ncard : ℝ)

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
the conclusion says less than `cycle_length_ge`, so this theorem is a link and not a new bound:
it turns any better lower bound on the gap into a better bound on cycles. A proof that
`log 3 / log 2` has irrationality exponent 2 would give the hypothesis for every `μ > 1`, with a
constant `c` that such a proof need not make explicit. -/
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
every `n ≥ 2`). It follows from the theorem above, because until a number has fallen below
itself the least term of its sequence is the number itself. It reduces the conjecture, above
any verified range, to a statement about parity patterns alone: that every large `n` gets below
the line `3 ^ q = 2 ^ j` within about `n ^ (1 / (μ + 1))` steps. That statement is open. -/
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

/-- There are only finitely many paradoxical sequences of each length: for each `j`, only
finitely many `n` make the `j` shortcut steps from `n` a paradoxical sequence. Rozier and
Terracol (2026) note this after their Corollary 4.4, as a consequence of it. Here it follows from
`isParadoxical_lt_three_pow` in `Challenge.lean`, which bounds the start by `3 ^ j`. It says
nothing about the number of paradoxical sequences of all lengths together, which is not known to
be finite. R. Stephan's rwst/lean-code has it for its own definitions, from the bound `6 ^ j`
(`RT.finite_paradoxical_of_length`; read in source, not built or checked here). -/
theorem finite_isParadoxical_length (j : ℕ) : {n : ℕ | IsParadoxical n j}.Finite := by
  sorry

/-- The set of all paradoxical sequences, as pairs `(n, j)` of a start and a length, is finite
exactly when their lengths are bounded. One direction holds because a finite set of pairs has a
largest second coordinate, the other because a paradoxical sequence of at most `B` steps starts
below `3 ^ B` (`isParadoxical_lt_three_pow`). So the hypothesis of
`conjecture_of_isParadoxical_bounded` in `Challenge.lean` says the same as the hypothesis of the
corollary of Rozier and Terracol that it comes from. Whether either side holds is open. -/
theorem finite_isParadoxical_iff :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite ↔ ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  sorry

/-- **Conditional on there being only finitely many paradoxical sequences.** If only finitely
many pairs `(n, j)` make the `j` shortcut steps from `n` a paradoxical sequence, then every
positive number reaches 1. This is Corollary 3.3 of Rozier and Terracol (2026) as they state it:
"If there are only finitely many paradoxical sequences, then the Collatz conjecture is true",
where sequences that differ in their first term or in their length count as different, as they
do here. It is `conjecture_of_isParadoxical_bounded` combined with `finite_isParadoxical_iff`.
It has been formalized before in this form, for other definitions of paradoxical sequences, in
visvirial/collatz-conjecture-lean (`Collatz.RozierTerracol.conjecture_of_finite_paradoxical`)
and in R. Stephan's rwst/lean-code (`RT.CRoz_cor_33`); both were read in source, not built or
checked here.

The hypothesis is open. Rozier and Terracol conjecture that no paradoxical sequence starts above
4614 (their Conjecture 6.1), which together with `isParadoxical_le_of_le` would give it; they
support that conjecture by computation and heuristics, not by a proof. We know of no proof that
the hypothesis follows from the Collatz conjecture either, so this theorem reduces the conjecture
to a statement that may be harder. -/
theorem conjecture_of_finite_isParadoxical
    (h : {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite) : ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- **Conditional on `LogGap c μ` and on a logarithmic bound on the delay.** If every `n ≥ 2`
reaches 1 within `α * log n` shortcut steps (natural logarithm), then the lengths of the
paradoxical sequences are bounded; by `finite_isParadoxical_iff` there are then only finitely
many paradoxical sequences.

The delay hypothesis `hd` is Conjecture 6.2 of Rozier and Terracol (2026) for their map `T`,
which is `shortStep`: the least `k` with `T^k(n) = 1` is at most `α * log n` for every `n ≥ 2`
(a `k` as in `hd` exists exactly when that least one does and satisfies the bound). They state
it with `α > 0`; here that follows from `hd` at `n = 2`, which needs one step, so `α ≥ 1 / log 2`.
The conjecture is open, and it is stronger than the Collatz conjecture, which says only that
the delay is finite. So this theorem does not reduce the Collatz conjecture to anything weaker.
What it shows is that a logarithmic delay bound forces finitely many paradoxical sequences, a
conclusion we know of no way to derive from the Collatz conjecture alone (Rozier and Terracol
prove only the converse direction, their Corollary 3.3). Heuristics suggest the bound for large
`n` with any `α` above 41.677, and it holds with `α = 37` in the computations they cite.

Rozier and Terracol argue this at the end of their Section 6 with Rhin's lower bound
`|j * log 2 - q * log 3| ≥ j ^ (-13.3)` (their Proposition 6.3), and obtain `j < 17,397` for
`α = 42` and the exponent `β = 3` of the corresponding bound on the largest term. Here the gap
bound is the hypothesis `LogGap c μ`, which the third list supplies without hypothesis
(`logGap_pade`, `c = 2 ^ (-3583)`, `μ = 48`). The bound `B` is only claimed to exist; with those
constants the one the proof gives is astronomically larger than theirs.

R. Stephan's rwst/lean-code has this implication for its own definitions
(`RT.paradoxical_length_bounded_of_conjecture_62`), with Rhin's bound as a cited axiom and with
the bound `n ^ β` on the largest term, which Rozier and Terracol derive from the conjecture, as a
further hypothesis; it was read in source, not built or checked here. -/
theorem isParadoxical_bounded_of_logGap_of_delay {c μ α : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ)
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  sorry

/-- **Terras's density theorem.** Almost every number falls below itself: the numbers `n` with
`shortIter j n < n` for some `j` have natural density 1. (Terras, 1976, Theorems 1.11 and 1.17:
the density of the numbers whose stopping time is at least `k` exists and tends to 0 as `k`
grows. Everett, 1977, proved it independently, as Lagarias's annotated bibliography records. The
least such `j` is the stopping time of `n`, Definition 1.2 of Rozier and Terracol, 2026.)

It is far from the conjecture, which needs every number above 1 to fall below itself
(`conjecture_iff_descent`, for the map `step`): the numbers that never do form a set of density
0 here, and such a set can still be infinite. The formal proof is N. Metchev's in rwst/lean-code,
on R. Stephan's parity vectors and on density lemmas of I. A. Shaik, vendored in `Terras/`. The
theorem has also been formalized in visvirial/collatz-conjecture-lean (`Collatz.almost_all_descend`,
with an explicit tail, `Collatz.density_tail_le`) and in jtauber/collatz (`Terras.terras`); neither
was built or checked here. -/
theorem hasDensityOne_exists_shortIter_lt : HasDensityOne {n : ℕ | ∃ j, shortIter j n < n} := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
