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

/-- The shortcut map: an even number is halved, an odd number `n` goes to `(3 * n + 1) / 2`. -/
def shortcut (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- `n` lies on a cycle of the shortcut map that has exactly `m` local minima: `n` is positive,
returns to itself after some `p > 0` shortcut steps without repeating a value on the way, and
exactly `m` of the `p` values on the cycle are smaller than both their predecessor and their
successor. -/
def IsMCycle (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p > 0, shortcut^[p] n = n ∧
    ((List.range p).map (shortcut^[·] n)).Nodup ∧
    ((Finset.range p).filter fun i =>
      shortcut^[i + 1] n < shortcut^[i] n ∧
      shortcut^[i + 1] n < shortcut^[i + 2] n).card = m

/-! ## Proved here -/

/-- **Conditional on `LogGap c μ`.** If the gap between `L * log 2` and `K * log 3` is at least
`c / K ^ μ`, then every cycle of length `k` contains a number that is at most
`k ^ (μ + 1) / (3 * c)`.

What the hypothesis is. With `μ = 13.3` it is a theorem: Rhin (1987) proved
`|u * log 2 + v * log 3| ≥ max |u| |v| ^ (-13.3)`, which gives `LogGap c 13.3` for an explicit
`c`. That theorem is not proved in this repository, which is why it stands here as a
hypothesis; for a far larger exponent it is proved in the third list (`logGap_matveev` in
`Challenge/Heavy.lean`). With such exponents the conclusion is weak (it says less than
`cycle_length_ge`), so this theorem is a link and not a new bound: it turns any better lower bound on the gap into a
better bound on cycles. A proof that `log 3 / log 2` has irrationality exponent 2 would give the
hypothesis for every `μ > 1`, with a constant `c` that such a proof need not make explicit. -/
theorem cycle_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (μ + 1) / (3 * c) := by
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

/-- The gap hypothesis holds with exponent 48: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `2 ^ (-3583) / K ^ 48`. No hypothesis. The proof is the Padé
estimate `measure_bound` of hamsade-google/collatz-mcycles-lean. With it,
`cycle_min_le_of_logGap` gives `cycle_min_le_poly` in `Challenge.lean`. -/
theorem logGap_pade : LogGap ((1 / 2) ^ 3583) 48 := by
  sorry

/-- **Conditional on the computer search up to `2 ^ 71`.** If every positive number up to
`2 ^ 71` reaches 1, then no number above 2 lies on a cycle of the shortcut map with 91 or fewer
local minima.

This is a theorem of Hercher (2023); the formal proof is from
hamsade-google/collatz-mcycles-lean. The search itself (Bařina, 2025) is a computation outside
any proof assistant, which is why it stands here as a hypothesis. The definition `IsMCycle` is
not empty: the known cycle `1 → 2 → 1` of the shortcut map is a cycle with one local minimum. -/
theorem not_isMCycle_of_le_91 (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ReachesOne k) (m n : ℕ)
    (hm : m ≤ 91) (hn : 2 < n) : ¬ IsMCycle m n := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
