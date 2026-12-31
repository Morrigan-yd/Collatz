/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge.Analytic

/-!
# The Collatz challenge: statements whose proofs need a large development or a long computation

The third list of statements. It imports the first two lists and, through them, Mathlib; it does
not import the libraries its proofs depend on (the vendored `Matveev/` and `CollatzMCycles/`
folders). The proofs are in the `Heavy` library, which is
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

/-- The shortcut map: an even number is halved, an odd number `n` goes to `(3 * n + 1) / 2`. It
is the same map as `shortStep` of `Challenge.lean` (the library proves `shortcut = shortStep`);
it is written with `Even` here, as in the library that `not_isMCycle_of_le_91` comes from. -/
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

/-- The gap hypothesis holds, with explicit constants: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `matveevConstant / K ^ matveevExponent`. The proof applies
Matveev's theorem on linear forms in logarithms (E. M. Matveev, 2000), as formalized in
jcobosmeta/lean-matveev-theorem. The exponent is about `5.9 * 10 ^ 8`. -/
theorem logGap_matveev : LogGap matveevConstant matveevExponent := by
  sorry

/-- Every cycle of length `k` contains a number that is at most
`k ^ (matveevExponent + 1) / (3 * matveevConstant)`. No hypothesis. The bound is explicit and
enormous (the elementary bound, below `3 ^ k`, is smaller for `k` up to roughly `10 ^ 10`);
what it has is that it is polynomial in `k`. It is `cycle_min_le_of_logGap` with its hypothesis
supplied by `logGap_matveev`. -/
theorem cycle_min_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, (iter j n : ℝ) ≤ (k : ℝ) ^ (matveevExponent + 1) / (3 * matveevConstant) := by
  sorry

/-- The gap hypothesis holds with exponent 48: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `2 ^ (-3583) / K ^ 48`. No hypothesis. The proof is the Padé
estimate `measure_bound` of hamsade-google/collatz-mcycles-lean. With it,
`cycle_min_le_of_logGap` gives `cycle_min_le_poly` below. -/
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

/-- Every cycle of length `k` contains a number that is at most `2 ^ 3583 * k ^ 49 / 3`. There is
no hypothesis. The bound is polynomial in the length, where the elementary bound is exponential
(below `3 ^ k`); it is the smaller of the two for cycles of more than about 3400 steps. It
excludes no cycle that other results do not already exclude. The proof rests on a lower bound for
`L * log 2 - K * log 3` taken from hamsade-google/collatz-mcycles-lean (`logGap_pade` below). -/
theorem cycle_min_le_poly {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, 3 * iter j n ≤ 2 ^ 3583 * k ^ 49 := by
  sorry

/-- A paradoxical sequence of length `j` has, among its first `j` terms, one that is at most
`2 ^ 3583 * j ^ 49 / 3`. There is no hypothesis: this is `isParadoxical_min_le_of_logGap` with
the gap supplied by `logGap_pade`. With constants of this size it says nothing about a sequence
unless all of its first `j` terms exceed `2 ^ 3583 * j ^ 49 / 3`; what it has is that the bound
is polynomial in the length. -/
theorem isParadoxical_min_le_poly {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ 3 * shortIter i n ≤ 2 ^ 3583 * j ^ 49 := by
  sorry

/-- If the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j`, where `q` counts the odd ones,
and `2 ^ 3583 * j ^ 49 < 3 * n`, then `n` falls below itself within those `j` steps. There is no
hypothesis: this is `exists_shortIter_lt_of_logGap` with the gap supplied by `logGap_pade`. It
applies only to numbers above `2 ^ 3583 * j ^ 49 / 3`, so above `2 ^ 3581`, far beyond `2 ^ 71`,
up to which every number has been checked by computer search. -/
theorem exists_shortIter_lt_poly {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hsmall : 2 ^ 3583 * j ^ 49 < 3 * n) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
