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

/-- Rozier's function `μ` (2023, Section 3): `μ (p₁ ^ n₁ * ⋯ * p_k ^ n_k)` is
`log (p₁ * ⋯ * p_k) + log (n₁ * ⋯ * n_k)` for distinct primes `p₁, …, p_k` and positive exponents,
a sum over the prime factors of `m`. So `μ 1 = 0`, and `log (rad m) ≤ μ m ≤ log m` for `m ≥ 1`
(Rozier's (10)). Rozier defines it on positive numbers; here `rozierMu 0 = 0`, a value that no
statement uses. -/
noncomputable def rozierMu (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, (Real.log p + Real.log (m.factorization p))

/-- `(a, b, c)` is a `μ`-hit in the sense of Rozier (2023, Section 3): `a` and `b` are positive
and coprime, `a + b = c`, and `log c > μ (a * b * c)`. As `μ` is at least the logarithm of the
radical, every `μ`-hit is an `abc`-hit (`c > rad (a * b * c)`); Rozier reports 464 `μ`-hits among
the 14,482,065 `abc`-hits below `10 ^ 18`, and the smallest is `(1, 239 ^ 2, 2 * 13 ^ 4)`
(`isMuHit_one_57121`). -/
def IsMuHit (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧ rozierMu (a * b * c) < Real.log c

/-! ## Proved here -/

/-- **Conditional on `LogGap c μ`.** If the gap between `L * log 2` and `K * log 3` is at least
`c / K ^ μ`, then every cycle of length `k` contains a number that is at most
`k ^ (μ + 1) / (3 * c)`.

What the hypothesis is. With `μ = 13.3` it is a theorem: Rhin (1987) proved
`|u * log 2 + v * log 3| ≥ max |u| |v| ^ (-13.3)`, which gives `LogGap c 13.3` for an explicit
`c`. That theorem is not proved in this repository, which is why it stands here as a
hypothesis; it is proved in the third list, `Challenge/Heavy.lean`, with exponent 48
(`logGap_pade`) and with a far larger one (`logGap_matveev`). The cycle inequality behind it is
in mmusson/collatz in integer form (`Collatz.three_min_le_of_cycle`), with a gap bound of
exponent 58 (`Collatz.gap_all59`) giving the bound `2 ^ 171 * ℓ ^ 59`
(`Collatz.C_cycle_min_le_poly59`), and IgnatiusPang/collatz-lean4-verified proves a gap bound
of exponent 14 (`CollatzAnalytic.linear_form_kappa14_tight_small`). EvanOman/collatz-lean (MIT)
proves `log (4 / 3) / K ^ 9 ≤ |S * log 2 - K * log 3|` for all `S` and `K ≥ 1`
(`Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine`), which by our reading
gives `LogGap (log (4 / 3)) 9`. All three were read in source, not built or checked here. As a
bound on the length of a cycle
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
odd steps. R. Stephan's rwst/lean-code proves the instance for Rhin's exponent, for the least
odd term, with Rhin's bound as a cited axiom (`Paradoxical.least_odd_poly_bound`: at most
`j ^ 14.3 / 3`); read in source, not built or checked here. -/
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
corollary of Rozier and Terracol that it comes from. Whether either side holds is open. It is
also formalized as `bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories`
(tomato414941/truth-mines, MIT, a module merged on 12 December 2026 at commit 37a1288 and no
longer in its current tree; read in source, not built or checked here). -/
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
visvirial/collatz-conjecture-lean (`Collatz.RozierTerracol.conjecture_of_finite_paradoxical`),
in R. Stephan's rwst/lean-code (`RT.CRoz_cor_33`) and as
`collatzConjecture_of_finite_paradoxicalTrajectories` in tomato414941/truth-mines (MIT, a module
merged on 12 December 2026 at commit 37a1288 and no longer in its current tree); all three were
read in source, not built or checked here.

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

/-- **Conditional on Rozier's lower bound hypothesis.** If `LowerBoundHypothesis` holds, there
is a constant `α` such that every `n ≥ 2` reaches 1 within `α * log n` shortcut steps (natural
logarithm). The conclusion is the hypothesis `hd` of `isParadoxical_bounded_of_logGap_of_delay`,
the delay bound of Rozier and Terracol's Conjecture 6.2.

This is a weak form of Theorem 4.1 of O. Rozier (2017): under the hypothesis, the delay of `n`
(his total stopping time, the least `k` with `T^k(n) = 1`) is at most
`γ_H * log n + O(log log n)`, with `γ_H = 41.677…`. Only the existence of some `α` is claimed
here; the proof gives one that depends on the constant `C` of the hypothesis and is far larger
than `γ_H` (about 780 for `C = 1`). The proof is Rozier's in substance: the hypothesis gives the
conjecture (his Lemma 3.1, `conjecture_of_lowerBoundHypothesis`); the terms up to the first 1 are
all different, so his Theorem 2.6 applies (`two_pow_le_of_distinct`); and where he splits
between that theorem and the hypothesis at the ratio `r_H = 0.609…` of odd terms, the proof here
multiplies powers of the two inequalities, which removes the ratio. It uses the hypothesis at
every pair `(n, d)` with `n ≥ 2` and `d` the delay of `n`, besides its use in Lemma 3.1.

This has been formalized before, in a stronger form: O. J. Said Duran's public repository (Lean,
December 2026, no license; `TresNiveles.tiempo`, read in source, not built or checked here; five
generated modules it imports are not in the repository) proves that if, for one `C`, the bound
of the hypothesis holds at the lengths `654 * k`, `569 * k` and `449 * k` with exactly `412 * k`,
`378 * k` and `330 * k` odd terms, for every `k > 0` and every start not divisible by 3, then
every `x > 0` reaches 1 within `20929 * ⌊log₂ x⌋ + 20928 * (66 + C ^ 2) + 81` shortcut steps.
By our reading the hypothesis gives those bounds with the same `C`, so his theorem implies this
one; its hypothesis is weaker and its constant explicit (its coefficient of `log₂ x` is larger
than the one the proof here gives).

The hypothesis is open, and stronger than the conjecture, so this reduces nothing to anything
weaker. The conclusion implies the conjecture as well, and is not known to follow from it. -/
theorem exists_delay_le_of_lowerBoundHypothesis (h : LowerBoundHypothesis) :
    ∃ α : ℝ, ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1 := by
  sorry

/-- **Conditional on `LogGap c μ` and on Rozier's lower bound hypothesis.** The lengths of the
paradoxical sequences are bounded; by `finite_isParadoxical_iff` there are then only finitely
many paradoxical sequences.

It is the composition of two published results: Rozier's Theorem 4.1 (2017), in the weak form
`exists_delay_le_of_lowerBoundHypothesis`, gives the delay bound of Rozier and Terracol's
Conjecture 6.2, and the argument at the end of their Section 6 (2026), here
`isParadoxical_bounded_of_logGap_of_delay`, derives the bound on the lengths from that. Neither
paper states the composition: Rozier and Terracol cite Rozier (2017) among the heuristics that
support their Conjecture 6.2.

The lower bound hypothesis is open, and stronger than the Collatz conjecture (it implies it:
`conjecture_of_lowerBoundHypothesis`), so this theorem does not reduce the conjecture to anything
weaker. What it shows is that the hypothesis gives more than the conjecture: finitely many
paradoxical sequences, which we know of no way to derive from the conjecture alone. The gap
bound is supplied without hypothesis in the third list (`logGap_pade`; there the theorem is
`isParadoxical_bounded_of_lowerBoundHypothesis`). The bound `B` is only claimed to exist. -/
theorem isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis {c μ : ℝ} (hc : 0 < c)
    (hμ : 0 ≤ μ) (h : LogGap c μ) (hL : LowerBoundHypothesis) :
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
with an explicit tail, `Collatz.density_tail_le`), in jtauber/collatz (`Terras.terras`), in
lechmazur/terras_density_one (`TerrasDensity.finiteStoppingTime_natDensity_one`, July 2026, no
license), in marsgwar/collatz (`Collatz.Terras.terras_density_theorem`, MIT) and in
Polik9000/Collatz-conjecture (`Cycles.TerrasDensity.terras`); none of them was built or checked
here. -/
theorem hasDensityOne_exists_shortIter_lt : HasDensityOne {n : ℕ | ∃ j, shortIter j n < n} := by
  sorry

/-- **Conditional on `LogGap c μ`.** A paradoxical sequence of length `j` with at most `R`
bursts (maximal runs of odd terms among its first `j` terms, `shortBursts` in `Challenge.lean`)
satisfies `2 ^ (j * 5 ^ R) ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ ((2 * R + 1) * 8 ^ R)`. Taking
logarithms, `j ≤ (2 * R + 1) * (8 / 5) ^ R * log₂ (j ^ (μ + 1) / (3 * c) + 1)`, whose right side
grows only like `log j`; so for each `R` the lengths are bounded.

It is `two_pow_le_of_shortBursts_le` of `Challenge.lean` with the term supplied by
`isParadoxical_min_le_of_logGap`, which is at most `j ^ (μ + 1) / (3 * c)`. The method is that of
Simons and de Weger (2005) for cycles with a given number of local minima, with the gap bound in
the role of their linear form in logarithms; see `shortIter_growth_of_shortBursts_le` for the
sources of the key inequality.

The argument is R. Stephan's reduction for paradoxical sequences whose parity word has `R`
circuits `1 ^ a 0 ^ e` (rwst/lean-code, `finite_RCircuitSlice` with its engine
`finite_of_pigeonhole`): a pigeonhole over the runs, a polynomial bound on the least term, a bound
on the largest term by a power of the least, and an exponential against a polynomial. There
Rhin's bound is a cited axiom, and the bound on the largest term is a hypothesis (`hexc`) that the
repository does not discharge. What is added here is `shortIter_growth_of_shortBursts_le`, which
gives a bound of that kind for every stretch with at most `R` bursts, and the gap hypothesis in
place of Rhin's axiom (in the third list `logGap_pade`, proved here). By our reading the growth
bound gives `hexc` on his slice `R` with `β = 2 * (8 / 5) ^ R`, since every term of a
paradoxical sequence is at least 3; that is not proved here, as it would need a bridge between
his definitions and these (read in source, not built or checked here).

For cycles, the finiteness for each number of runs of odd terms is formalized in M. Musson's
mmusson/collatz (`finite_T_cycles_bounded_runs`), which credits it to Steiner and to Simons and
de Weger (2005). For a number whose sequence ends at or above it at its coefficient stopping time
(where the number is the least term), O. J. Said Duran (2026, Theorem D) bounds the length and
the start for each number of runs, from the bound of Laurent, Mignotte and Nesterenko, which his
Lean version takes as a hypothesis; none of the 593 known paradoxical sequences is of that kind.
For paradoxical sequences in general the bound was stated and proved on paper before, with
Rhin's bound as the one outside input and the better exponent `(log₂ 3) ^ R` in place of
`(8 / 5) ^ R`, in the public repository Polik9000/Collatz-conjecture (Phase 3, December 2026,
Corollary 6.1: every paradoxical sequence with at most `R` bursts has fewer than 160 steps for
`R = 1`, 502 for `R = 2` and 1112 for `R = 3`; not refereed, no license, not formalized; read in
source). The form here, with the gap bound as a named hypothesis that the third list proves, is
not stated there. -/
theorem isParadoxical_length_of_logGap_of_shortBursts_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ) {n j R : ℕ} (hp : IsParadoxical n j) (hR : shortBursts j n ≤ R) :
    (2 : ℝ) ^ (j * 5 ^ R) ≤ ((j : ℝ) ^ (μ + 1) / (3 * c) + 1) ^ ((2 * R + 1) * 8 ^ R) := by
  sorry

/-- **Conditional on `LogGap c μ`.** A paradoxical sequence of length `j` with at most `R`
bursts starts at a number `n` with `(n + 1) ^ 5 ^ R ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ 8 ^ R`, so
`log (n + 1)` is at most `(8 / 5) ^ R` times `log (j ^ (μ + 1) / (3 * c) + 1)`. It is
`shortIter_growth_of_shortBursts_le` of `Challenge.lean`, which bounds the start by the least
term, with `isParadoxical_min_le_of_logGap`; the sources are those of the theorem above. It
improves on `isParadoxical_lt_three_pow` (`n < 3 ^ j`) only when
`(8 / 5) ^ R * log (j ^ (μ + 1) / (3 * c) + 1) < j * log 3`. -/
theorem isParadoxical_start_of_logGap_of_shortBursts_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ) {n j R : ℕ} (hp : IsParadoxical n j) (hR : shortBursts j n ≤ R) :
    ((n : ℝ) + 1) ^ 5 ^ R ≤ ((j : ℝ) ^ (μ + 1) / (3 * c) + 1) ^ 8 ^ R := by
  sorry

/-- Rozier (2023), Theorem 4.1, an unconditional dichotomy for the parity patterns with exactly
one even term. If exactly one of the first `j` shortcut terms of a positive `n` is even, the
term at position `k`, then `n > 2 ^ (j + 1) / (3 * j ^ 2) - 1`, written here as
`2 ^ (j + 1) < 3 * j ^ 2 * (n + 1)`, or `(1, b, b + 1)` is a `μ`-hit with `b = shortIter k n + 1`.
Rozier assumes `j ≥ 2` and `n > 0`; only `n > 0` is assumed here, which adds `j = 1`. At
`n = 0`, `j = 1` both parts fail.

The proof is his. Write `n + 1 = 2 ^ k * A`, so `b = 3 ^ k * A` and `b + 1 = 2 ^ (j - k) * B`. If
`(1, b, b + 1)` is not a `μ`-hit, then
`log (b + 1) ≤ μ (b * (b + 1)) ≤ log 3 + log k + log 2 + log (j - k) + log A + log B`, which gives
`2 ^ j ≤ 6 * k * (j - k) * (n + 1)`, and `4 * k * (j - k) ≤ j ^ 2`. For `k = 0`, `n + 2` is a
multiple of `2 ^ j` and the bound holds directly. It is strict because 3 does not divide
`2 ^ (j + 1)`.

Scope. This is a dichotomy, not a lower bound: the first part fails for some members (below),
and whether there are infinitely many `μ`-hits at all is open (his Conjecture 5.3; by his
Theorem 5.2 there are if there are infinitely many Wieferich primes). Rozier's Table 2 lists 25
`μ`-hits of this form, with `j` from 19 to 28,107, at which both parts hold. Rozier found the
first part true in every case he computed (all `j ≤ 5000`, and part of the members up to
`j = 30 000`); an exact computation for this repository, outside Lean, confirms it for every
`j ≤ 2000`. The first part is not true in general: O. J. Said Duran (2026), in a search of all
`j ≤ 10 ^ 6` in his public repository (no license; read in source), finds members at which it
fails for `j = 59574` and for every `j` from 643,917 to 643,921, each with a `μ`-hit, as the
theorem requires. The eleven members he lists were checked again for this repository with exact
integers, outside Lean; his search was not rerun. The statement concerns this one family of
patterns: it does not give the lower bound hypothesis in general, and it says nothing about
cycles. Rozier's
Theorem 2.1, that the `abc` conjecture would give `n ≥ K (ε) * 2 ^ ((1 - ε) * j)` on this
family, is not stated here; he concludes that `abc` is "very unlikely to imply" the Collatz
conjecture. Said Duran derives that bound in Lean with no hypothesis (`UnParRozier.un_par`: for
every `δ > 0` some `K > 0` with `K * 2 ^ ((1 - δ) * j) ≤ n` whenever `j ≥ 2` and
`0 < n < 2 ^ j`), from openai/math's Lean proof of `abc` in the form "for every `ε > 0` some
`K > 0` with `c ≤ K * rad (a * b * c) ^ (1 + ε)`" (`OAI.NumberTheory.ABC.Conjecture`), which
names no value of `K`; so his bound has no explicit constant. That repository says that its
"manuscripts and supporting proof artifacts" were produced by an unnamed internal OpenAI model,
and calls the manuscripts "raw research data"; we know of no refereed version. It also states
`abc` with an explicit, astronomically large constant
(`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`), which has not been applied here. Neither
repository was built or checked here, and the bound concerns this one family too. -/
theorem two_pow_succ_lt_or_isMuHit {n j k : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j)
    (hk : k < j) (he : shortIter k n % 2 = 0) :
    2 ^ (j + 1) < 3 * j ^ 2 * (n + 1) ∨ IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2) := by
  sorry

/-- Rozier's bound with `C = 1` on the patterns with exactly one even term, unless there is a
`μ`-hit: under the hypotheses of the theorem above, `EntropyBound 1 n j` holds, or
`(1, b, b + 1)` is a `μ`-hit with `b = shortIter k n + 1`. This is how Rozier sums up his
Theorem 4.1 (2023, Section 1), and after it he notes that its bound is slightly stronger than the
one of the hypothesis with `C = 1`. The proof: the first part of the theorem above gives the bound
for `n ≥ 3`, with `2 * (j - 1) ^ (j - 1) ≤ j ^ (j - 1)` (Bernoulli's inequality); the pairs with
`n ≤ 2` are `(n, j) = (1, 2), (1, 3), (2, 1), (2, 2)` and are checked one by one.

With `C = 0` the bound fails on this family: Rozier (2017, Section 6.2) found 3741 failures for
`j ≤ 10 000`; the first two are `n = 1`, `j = 3` and `n = 5095423`, `j = 29` (computed here). With
`C = 1` it holds for every `j ≤ 2000` (an exact computation for this repository, outside Lean),
and Rozier (2023, Figure 1) reports it for `2 ≤ j ≤ 30 000`. It fails for larger `j`:
O. J. Said Duran (2026) gives a number `n < 2 ^ 643918`, with `n + 1 = 2 ^ 500108 * A` and
`A = (-3 ^ (-500108)) mod 2 ^ 143813`, whose first 643,921 shortcut terms have exactly one even
term, at position 500,108, and for which `EntropyBound 1 n j` fails at `j = 643918` and at
`j = 643921`, where it needs `C > 1.191` (checked by Lean's kernel in his public repository, no
license, `ContraejemploRozier.falso`; read in source, not built or checked here; checked again for
this repository with exact integers, outside Lean, the trajectory included). There the first
part of the theorem above fails, so `(1, b, b + 1)` is a `μ`-hit and the `μ`-hit alternative
cannot be dropped. Whether the hypothesis holds with some larger `C` is open. As for the theorem
above, this is one family, far from the patterns near the line `3 ^ q = 2 ^ j`; it gives neither
the hypothesis in general nor anything about cycles. -/
theorem entropyBound_one_or_isMuHit {n j k : ℕ} (hn : 0 < n) (h : shortOdd j n + 1 = j)
    (hk : k < j) (he : shortIter k n % 2 = 0) :
    EntropyBound 1 n j ∨ IsMuHit 1 (shortIter k n + 1) (shortIter k n + 2) := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
