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

/-- Steiner (1978): the only cycle of the shortcut map that is one run of odd terms followed by
one run of even terms (a *circuit*) is `1 → 2 → 1`. If the first `a > 0` terms from `n` are odd,
the next `b` are even, and the trajectory is back at `n` after these `a + b` steps, then `n = 1`
and `a = b = 1`. The hypothesis `a > 0` is needed: for `a = 0`, the number 0 satisfies the
others for every `b`, and every number does for `b = 0`. No hypothesis `b > 0` is needed, since
odd steps alone only increase. Davison (1977) reduced the circuits that are cycles to the
equation `(2 ^ (k + l) - 3 ^ k) * h = 2 ^ l - 1`, and Steiner showed with Baker's method that its
only solution in positive integers is `k = l = h = 1`. The source is R. P. Steiner, *A theorem on
the Syracuse problem*, Proc. 7th Manitoba Conference on Numerical Mathematics and Computing
(1977), Congressus Numerantium XX (1978), 553–559, checked here against J. C. Lagarias's annotated
bibliography (entries 48 and 158), not against the paper itself.

Steiner's theorem has been formalized before with no hypothesis: in
visvirial/collatz-conjecture-lean (`Collatz.no_circuit`, without Baker's theorem, from
EvanOman/collatz-lean's irrationality measure), in IgnatiusPang/collatz-lean4-verified
(`no_nontrivial_one_circuit_cycles`) and, as part of the exclusion of cycles with at most two runs
of odd terms, in mmusson/collatz; none of them was built or checked here. R. Stephan's formalization
of Rozier and Terracol (rwst/lean-code, `RT/LocalMaxima.lean`) takes it as an axiom
(`no_nontrivial_circuit`). The proof here rests on the gap bound already in this repository (the
Padé estimate behind `logGap_pade`, which leaves fewer than 4208 odd terms) and a kernel
computation for the rest; the library also proves Steiner's equation itself (`steiner_equation`)
and the case of one local minimum of `not_isMCycle_of_le_91` without its search hypothesis
(`not_isMCycle_one`), as lemmas in `Heavy/Circuits.lean`. The scope is one family of parity
patterns: it says nothing about cycles with two or more runs of odd terms, beyond what
`not_isMCycle_of_le_91` gives under its hypothesis. -/
theorem circuit_eq_one {n a b : ℕ} (ha : 0 < a)
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0)
    (hcyc : shortIter (a + b) n = n) : n = 1 ∧ a = 1 ∧ b = 1 := by
  sorry

/-- Rozier and Terracol, Lemma A.1 (*Paradoxical behavior in Collatz sequences*,
arXiv:2502.00948v5, Appendix A): no paradoxical sequence has the parity pattern `1 ^ a 0 ^ b`,
one run of odd terms followed by one run of even terms. They state it for `j ≥ q ≥ 1`, here
`a + b ≥ a ≥ 1`; the case `a = 0` is included here and is trivial (halvings alone end below the
start). Their proof settles the case where the sequence ends above its start by elementary
means (`eq_of_isParadoxical_circuit` in the library) and quotes the non-existence of circuits
for the case where it returns to its start, which is `circuit_eq_one` here. R. Stephan's
formalization proves the lemma from the axiom `no_nontrivial_circuit`; this one, in this
repository's definitions of paradoxical sequences, has no axiom and no hypothesis. The scope is
the sequences with a single local maximum, a thin family: it says nothing about other
paradoxical sequences. -/
theorem not_isParadoxical_of_circuit {n a b : ℕ}
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) :
    ¬ IsParadoxical n (a + b) := by
  sorry

/-- **Conditional on a logarithmic bound on the delay.** If every `n ≥ 2` reaches 1 within
`α * log n` shortcut steps (natural logarithm), then the lengths of the paradoxical sequences
are bounded. This is `isParadoxical_bounded_of_logGap_of_delay` with the gap supplied by
`logGap_pade`, so the bound on the delay is the only hypothesis.

That hypothesis is Conjecture 6.2 of Rozier and Terracol (2026). It is open, and stronger than the
Collatz conjecture (which says only that the delay is finite), so this theorem does not reduce the
conjecture to anything weaker; see the second list for what it does show. Rozier and Terracol derive
the same conclusion from Rhin's bound on the gap, with the explicit `j < 17,397` for `α = 42` and
the exponent `β = 3` of their bound on the largest term; here `B` is only claimed to exist.
R. Stephan's rwst/lean-code formalizes their argument for its own definitions
(`RT.paradoxical_length_bounded_of_conjecture_62`), with Rhin's bound as a cited axiom and the bound
on the largest term that they derive from the conjecture as a further hypothesis (read in source,
not built or checked here); here the gap bound is proved, so no axiom beyond the standard ones is
used. -/
theorem isParadoxical_bounded_of_delay {α : ℝ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  sorry

/-- **Conditional on a logarithmic bound on the delay.** If every `n ≥ 2` reaches 1 within
`α * log n` shortcut steps, then there are only finitely many paradoxical sequences, as pairs
`(n, j)` of a start and a length. This is the conclusion of Rozier and Terracol (2026, end of
Section 6) in their words: their Conjecture 6.2, "if true, implies that the number of paradoxical
sequences is finite". It is the theorem above combined with `finite_isParadoxical_iff`. The
hypothesis is open and implies the Collatz conjecture by itself. R. Stephan's rwst/lean-code
draws the same conclusion from its form of the theorem above, with a cited axiom, as described
there (`RT.finitely_many_paradoxical_of_paradoxical_length_bounded`; read in source, not built or
checked here). -/
theorem finite_isParadoxical_of_delay {α : ℝ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
