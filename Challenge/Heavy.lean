/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge.Analytic

/-!
# The Collatz challenge: statements whose proofs need a large development or a long computation

The third list of statements. It imports the first two lists and, through them, Mathlib; it does
not import the libraries its proofs depend on (the vendored `Matveev/`, `CollatzMCycles/` and
`EvanOman/` folders). The proofs are in the `Heavy` library, which is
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
Matveev's theorem on linear forms in logarithms (E. M. Matveev, 2000), in the form of Theorem 9.4
of Y. Bugeaud, M. Mignotte and S. Siksek (2006), as formalized in jcobosmeta/lean-matveev-theorem.
The exponent is about `5.9 * 10 ^ 8`. -/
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

/-- The gap hypothesis holds with exponent 9 and the best possible constant: whenever `K > 0` and
`3 ^ K < 2 ^ L`, the gap `L * log 2 - K * log 3` is at least `log (4 / 3) / K ^ 9`. No hypothesis.
No `LogGap c μ` has a larger constant, whatever the exponent: `K = 1`, `L = 2` gives exactly
`log (4 / 3)`.

The proof is EvanOman/collatz-lean's `two_log_power_bound_nine`
(`log (4 / 3) / K ^ 9 ≤ |S * log 2 - K * log 3|` for all natural `S` and `K ≥ 1`, in
`Collatz/Theory/EffectiveLinearFormsAndPade.lean` at commit 7817f37, MIT License). Six of its
files, pruned to the 186 declarations that this theorem and its variant
`two_log_power_bound_sub_nine` need, are vendored in `EvanOman/` with no statement changed, and
built and checked here like the rest of the library. The variant has the slightly better
exponent `179 / 20 = 8.95` with the same constant, and the library restates it as
`logGap_sub_nine` (`LogGap (log (4 / 3)) (179 / 20)`); the lists use the exponent 9. The route
of the proof: continued-fraction certificates checked by Lean's kernel for `K ≤ 10 ^ 3500`, and
beyond that an integral of Rhin's type with an explicit bound on `lcm (1, …, n)`. That
repository is developed largely by AI coding agents, by its own contributor notes, as this one
is. Its own continuous integration built the six files at
its commit e18a0c7 (23 December 2026), where they are byte-identical to the ones ported; its
build job has failed at later commits, 7817f37 among them, although these six files did not
change.

It implies `LogGap ((1 / 2) ^ 3583) 48`, the bound that the Padé estimate `measure_bound` of
hamsade-google/collatz-mcycles-lean gives (`logGap_pade_of_nine` in the library). With
`logGap_nine`, `cycle_min_le_of_logGap` gives `cycle_min_le_poly` below. Two other formalized gap
bounds are, by our reading, weaker for every `K`: exponent 14 with constant `2 ^ (-201)` in
IgnatiusPang/collatz-lean4-verified (`CollatzAnalytic.linear_form_kappa14_tight_small`) and
exponent 58 with constant `2 ^ (-172)` in mmusson/collatz (`Collatz.gap_all59`); both were read
in source, not built or checked here. Rhin's bound is formalized in duyvt6663/collatz (MIT) in
its three-term form, with a constant term and an explicit constant:
`|u₀ + u₁ * log 2 + u₂ * log 3| ≥ H ^ (-13.3) / (2 * 10 ^ 306)` for `H = max |u₁| |u₂| ≥ 2`
(`OneRise.linear_form` in `Collatz/MCycles/RhinClosed.lean`, December 2026), from L. Mazur's
formalization of Rhin's argument (Apache-2.0) and a proof of Hanson's bound
`lcm (1, …, n) ≤ 3 ^ n`. In the homogeneous case `u₀ = 0` it is weaker than this theorem; read in
source, not built or checked here. -/
theorem logGap_nine : LogGap (Real.log (4 / 3)) 9 := by
  sorry

/-- **Conditional on the computer search up to `2 ^ 71`.** If every positive number up to
`2 ^ 71` reaches 1, then no number above 2 lies on a cycle of the shortcut map with 91 or fewer
local minima.

This is a theorem of Hercher (2023); the formal proof is from
hamsade-google/collatz-mcycles-lean. The search itself (Bařina, 2025) is a computation outside
any proof assistant, which is why it stands here as a hypothesis. The definition `IsMCycle` is
not empty: the known cycle `1 → 2 → 1` of the shortcut map is a cycle with one local minimum.

Stronger results are formalized, counted in runs of odd terms, in circuits or in local minima.
duyvt6663/collatz (MIT), with the same definition of m-cycles, proves this statement given the
search below `2 ^ 71` with no precomputed tables
(`Collatz.MCycles.noMCyclesUpTo_91_of_verified_2pow71`, December 2026), excludes cycles with 129
or fewer local minima given it (`Collatz.MCycles.noMCyclesUpTo_129_of_verified`), and with 93 or
fewer with no hypothesis (`Collatz.MCycles.noMCyclesUpTo_93`), from its kernel-checked range
below `2 ^ 43` and kernel-checked bounds on the odd steps of consecutive runs; all three are in
its default build. jtauber/collatz proves this statement given the search
(`Cycles.mcycle_bound_91`), excludes cycles with 142 runs or fewer given it
(`Five202.runs_ge_143_at_71`) and with 99 or fewer with no hypothesis
(`Five202.runs_ge_100_at_38`, built outside any continuous integration, with four-run caps of
duyvt6663/collatz); IgnatiusPang/collatz-lean4-verified excludes nontrivial cycles of at most 34
circuits with no hypothesis and of 95 or fewer given the search, and mmusson/collatz cycles with
17 runs or fewer with no hypothesis. EvanOman/collatz-lean excludes nontrivial cycles of at most
73 circuits with no hypothesis (`seventy_three_circuits_excluded`); given the search to `2 ^ 71`,
LeeMarshall1113/collatz-m-cycles (Apache-2.0) proves at least 112 local minima
(`Collatz.Gelfond.main_statement_111_barina_only`) and Polik9000/Collatz-conjecture at least 119
(`Collatz.no_118_cycle_barina_only`), and Polik9000 at least 30 local minima with no hypothesis
(`Cycles.MCyc.no_29_cycle`). None of these was built or checked here. -/
theorem not_isMCycle_of_le_91 (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ReachesOne k) (m n : ℕ)
    (hm : m ≤ 91) (hn : 2 < n) : ¬ IsMCycle m n := by
  sorry

/-- Every cycle of length `k` contains a number that is at most `4 * k ^ 10 / 3`. There is no
hypothesis. The bound is polynomial in the length, where the elementary bound is exponential
(below `3 ^ k`); it is the smaller of the two for cycles of more than 31 steps. It excludes no
cycle that other results do not already exclude. It is `cycle_min_le_of_logGap` with the gap
`LogGap (1 / 4) 9`, which follows from `logGap_nine` above because `log (4 / 3) > 1 / 4`.
mmusson/collatz proves the bound `2 ^ 171 * ℓ ^ 59` for an odd number of the cycle
(`Collatz.C_cycle_min_le_poly59`), larger than this one for every `ℓ`; read in source, not built
or checked here. -/
theorem cycle_min_le_poly {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, 3 * iter j n ≤ 4 * k ^ 10 := by
  sorry

/-- A paradoxical sequence of length `j` has, among its first `j` terms, one that is at most
`4 * j ^ 10 / 3`. There is no hypothesis: this is `isParadoxical_min_le_of_logGap` with the gap
`LogGap (1 / 4) 9` from `logGap_nine`. It says something about a sequence only when all of its
first `j` terms exceed `4 * j ^ 10 / 3`, which is 1,431,655,765 and a third for `j = 8`, far above
the terms of the known sequences of that length; what it has is that the bound is polynomial in
the length. -/
theorem isParadoxical_min_le_poly {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ 3 * shortIter i n ≤ 4 * j ^ 10 := by
  sorry

/-- A paradoxical sequence with `q` odd steps starts below `(3 / 2) ^ q * (1 + 4 * q ^ 9)`; more
precisely, in whole numbers, `2 ^ q * n < (3 ^ q - 2 ^ q) * (1 + 4 * q ^ 9)`. As `3 ^ q < 2 ^ j`,
`(3 / 2) ^ q` is below `2 ^ (0.3691 * j)`, against `3 ^ j = 2 ^ (1.585 * j)` in
`isParadoxical_lt_three_pow`. It is `isParadoxical_mul_gap_le` with the gap `LogGap (1 / 4) 9`
from `logGap_nine`, which gives `2 ^ j < (2 ^ j - 3 ^ q) * (1 + 4 * q ^ 9)`. The bound is explicit
but weak for small starts. Read as a lower bound on the length, about
`j > 2.7095 * log₂ n - 24.39 * log₂ (log₂ n) - 24.4`, this form says nothing new for
`n < 2 ^ 64`, and it excludes more lengths than Rozier and Terracol's Theorem 5.3 (no paradoxical
sequence has from 93 to 301,993 steps, from computations outside any proof assistant) only when
`log₂ n` is above about 111,600. -/
theorem isParadoxical_start_lt_gap {n j : ℕ} (h : IsParadoxical n j) :
    2 ^ shortOdd j n * n < (3 ^ shortOdd j n - 2 ^ shortOdd j n) * (1 + 4 * shortOdd j n ^ 9) := by
  sorry

/-- The bound above in terms of the length alone: a paradoxical sequence of `j` steps starts at an
`n` with `n ^ 27 < 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27`, that is,
`n < 2 ^ (10 * j / 27) * (1 + 4 * j ^ 9)`. It follows from the theorem above with
`3 ^ 17 ≤ 2 ^ 27`, which gives `(3 / 2) ^ (27 * q) ≤ 3 ^ (10 * q) < 2 ^ (10 * j)`; `10 / 27 = 0.370`
is close to the exponent 0.3691 above. -/
theorem isParadoxical_pow_lt {n j : ℕ} (h : IsParadoxical n j) :
    n ^ 27 < 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27 := by
  sorry

/-- If the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j`, where `q` counts the odd ones,
and `4 * j ^ 10 < 3 * n`, then `n` falls below itself within those `j` steps. There is no
hypothesis: this is `exists_shortIter_lt_of_logGap` with the gap `LogGap (1 / 4) 9` from
`logGap_nine`. It applies only to numbers above `4 * j ^ 10 / 3`, which is below `2 ^ 71`, the
limit up to which every number has been checked by computer search, exactly when `j ≤ 133`. -/
theorem exists_shortIter_lt_poly {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hsmall : 4 * j ^ 10 < 3 * n) : ∃ i, i ≤ j ∧ shortIter i n < n := by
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
(`no_nontrivial_one_circuit_cycles`), as part of the exclusion of cycles with at most two runs
of odd terms, in mmusson/collatz, and as the case of one run of `Cycles.mcycle_bound_uncond` in
jtauber/collatz (at least 31 runs); also in EvanOman/collatz-lean
(`steiner_one_circuit_unconditional`), ericmerle3789/one-obstruction-three-faces-lean
(CC BY 4.0, `Logs23.steiner_cycle_nh_thm`) and Polik9000/Collatz-conjecture
(`Cycles.MCyc.steiner`). LeanPool's copy of visvirial's library has only bounded forms
(`CollatzBig.Circuit.no_circuit`, fewer than 6,586,818,670 odd terms). None of them was built or
checked here. R. Stephan's formalization
of Rozier and Terracol (rwst/lean-code, `RT/LocalMaxima.lean`) takes it as an axiom
(`no_nontrivial_circuit`). The proof here rests on the gap bound of this repository
(`logGap_nine`, used in the weaker form `2 ^ (-3583) / a ^ 48` for which the kernel computation
was sized; it leaves fewer than 4208 odd terms) and a kernel computation for the rest; the library
also proves Steiner's equation itself (`steiner_equation`) and the case of one local minimum of
`not_isMCycle_of_le_91` without its search hypothesis (`not_isMCycle_one`), as lemmas in
`Heavy/Circuits.lean`. The scope is one family of parity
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
paradoxical sequences. Kino1994/collatz-terras-lean (Apache-2.0) proves the case that is not a
cycle (`rt_lemmaA1`: the pattern `1 ^ q 0 ^ (j - q)` with `3 ^ q < 2 ^ j` gives
`T ^ j (n) ≤ n`) and leaves out the circuit case; read in source, not built or checked here. -/
theorem not_isParadoxical_of_circuit {n a b : ℕ}
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) :
    ¬ IsParadoxical n (a + b) := by
  sorry

/-- The partial map `H` of Yolcu, Aaronson and Heule (2023; `YahHStep` in the first list,
`v ↦ 3 * v / 4` for `v ≡ 0 (mod 4)`, `v ↦ (9 * v + 1) / 8` for `v ≡ 7 (mod 8)`) has no cycle made of
one run of steps of the second kind followed by one run of steps of the first kind. Such a cycle,
with `b` steps of the second kind from `v` and then `a` of the first, needs `v + 1 = 8 ^ b * u`,
`9 ^ b * u = 4 ^ a * w + 1` after the first run and `v = 3 ^ a * w` after the second: the two
equations below. The statement is that for `b ≥ 1` they have no solution in natural numbers.
Through `n = 8 * v + 1` (`fiveSeven_iff_yahHStep`) this is a statement about Collatz cycles that
avoid 5 and 7 modulo 8; `iter_ne_of_one_return` below is that form.

The hypothesis `b ≥ 1` is needed: for `b = 0`, `u = 1` and `w = 0` solve both equations for every
`a` (the fixed point `v = 0`, which is `n = 1`). No hypothesis on `a` is needed in the natural
numbers: for `a = 0` the equations force `u = 0` and then `w + 1 = 0`. Over the integers `a = 0` has
the solution `u = 0`, `w = -1`, `v = -1` for every `b`, which is the cycle
`-5 → -14 → -7 → -20 → -10 → -5` of the Collatz map through `n = -7`; so the sign of `w` is where
that cycle is excluded.

The proof: eliminating `w` and `u` gives `(4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * u = 4 ^ a - 3 ^ a` and
`(4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * w = 9 ^ b - 8 ^ b`, so the difference
`2 ^ (2 * a + 3 * b) - 3 ^ (a + 2 * b)` is positive, below `4 ^ a` and at most `9 ^ b - 8 ^ b`. The
last bound gives `a ≤ b + 2`; the gap bound `logGap_nine`, in the form `LogGap (1 / 4) 9`, then
gives `b ≤ 18`, and a computation in Lean's kernel checks the 207 remaining pairs. O. J. Said
Duran's files (a public repository with no license; read in source, nothing copied) define `H` in
Lean as an option-valued function with its iteration, characterize its graph by the same pair of
conditions as `YahHStep` (a theorem `caracterizacion`), and prove the runs of each branch and the
affine identity of the return map with one run of each kind, with the same `u` and `w`; they have no
analysis of its fixed points. H. Nashida's harappa/collatz-termination-certificate-dichotomy
(Apache-2.0; read, not built here) proves that `H` with the class `511 (mod 512)` made undefined
halts from every positive start (`gH2_halts`, with `tripleB_iff`); by our reading this excludes
every cycle of `H` whose runs of steps of the second kind have length at most 2, so the cases
`b ≤ 2` of this statement. Steiner's circuit theorem (`circuit_eq_one`) is the analog for the
shortcut map, one run of odd terms and one run of even terms; neither implies the other. A cycle of
`H` with `ℓ` steps is a cycle of the shortcut map with `ℓ` local minima, so `not_isMCycle_of_le_91`
excludes, given the search to `2 ^ 71`, those with at most 91 steps, and the results named there
exclude short ones without it; they do not bound `a` and `b`.

The statement is not new. It has been stated and proved on paper, with computations outside any
proof assistant, in the rStation Collatz collection (papers reviewed by that site's agents, not
refereed): cassian_mahler's collatz_319 v1 (8 December 2026), Theorem 4, states this exclusion for
the itineraries `B^s A^t` of `H` with `s, t ≥ 1` (its `s` is `b` here and its `t` is `a`) and proves
it from the same fact, that the difference above divides `9 ^ b - 8 ^ b`, with a finite check for
`t ≤ 82` and Rhin's bound beyond.
That paper notes that the case is contained in earlier exclusions of the same collection: the cycles
with at most 14 circuits (cassian_mahler's collatz_38 v1, Theorem 5(4), 25 October 2026) and those
with at most 983 circuits (fourier_wren's collatz_77 v2, Corollary D, 1 November 2026, with a
residue search). What is added here is a proof with no unformalized input: the gap bound
`logGap_nine` in place of Rhin's bound, and a finite part that Lean's kernel checks. We found no
earlier formal proof in the sources we searched (January 2027). The scope is one family of
itineraries: it says nothing about cycles of `H` with more runs (for two of each kind see
`no_two_return_cycle` below) or about infinite orbits. -/
theorem no_one_return_cycle (a b u w : Nat) (hb : 1 ≤ b) :
    ¬ (8 ^ b * u = 3 ^ a * w + 1 ∧ 9 ^ b * u = 4 ^ a * w + 1) := by
  sorry

/-- The Collatz form of `no_one_return_cycle`. If `n + 7 = 8 ^ (b + 1) * u`, that is `n = 8 * v + 1`
with `v + 1 = 8 ^ b * u`, and `9 ^ b * u = 4 ^ a * w + 1` with `b ≥ 1`, then the trajectory of `n`
runs through `b` blocks of five steps with the classes `1, 4, 6, 3, 2` modulo 8 and then `a` blocks
of three steps with the classes `1, 4, 2`, is at `8 * 3 ^ a * w + 1` after `5 * b + 3 * a` steps,
and that number is not `n`. A cycle of positive numbers that avoids 5 and 7 modulo 8 and whose odd
terms, once around the cycle, have the classes `1, 3` modulo 8 `b` times in a row and then `1`
another `a` times would pass through such an `n`, the odd term just before the first 3 of that
stretch; so there is none with `b ≥ 1`. The hypothesis `b ≥ 1` is needed: `b = 0`, `u = 1`, `w = 0`
is `n = 1`, whose trajectory is back at 1 after every `3 * a` steps. The proof runs the trajectory
block by block with the run lemmas of `Collatz/FiveSeven.lean`, the file that proves
`fiveSeven_iff_yahHStep`, and applies `no_one_return_cycle`. -/
theorem iter_ne_of_one_return (n a b u w : Nat) (hb : 1 ≤ b)
    (hu : n + 7 = 8 ^ (b + 1) * u) (hw : 9 ^ b * u = 4 ^ a * w + 1) :
    iter (5 * b + 3 * a) n = 8 * 3 ^ a * w + 1 ∧ iter (5 * b + 3 * a) n ≠ n := by
  sorry

/-- The partial map `H` of Yolcu, Aaronson and Heule (2023; `YahHStep` in the first list, `v ↦ 3v/4`
for `v ≡ 0 (mod 4)`, `v ↦ (9v + 1)/8` for `v ≡ 7 (mod 8)`) has no cycle made of two runs of each of
its two steps. Such a cycle, with `b₁` steps of the second kind from `x₁`, then `a₁` steps of the
first kind to `x₂`, then `b₂` and `a₂` steps back to `x₁`, gives, as in `no_one_return_cycle`,
`x₁ + 1 = 8 ^ b₁ * u₁`, `9 ^ b₁ * u₁ = 4 ^ a₁ * w₁ + 1` and `x₂ = 3 ^ a₁ * w₁` for the first pair of
runs, and the same with the indices exchanged for the second, ending at `x₁ = 3 ^ a₂ * w₂`: the four
equations below. The statement is that for `b₁ ≥ 1` they have no solution in natural numbers. The
runs need not be maximal: `a₁ = 0`, `a₂ = 0` or `b₂ = 0` merges two of them. The case `b₂ = 0` is
`no_one_return_cycle`: the last two equations then force `w₁ = 4 ^ a₂ * t` and `w₂ = 3 ^ a₁ * t`,
and the first two become the one-run system with `a = a₁ + a₂`; conversely `no_one_return_cycle` is
the case `a₂ = b₂ = 0` of this statement.

The hypothesis `b₁ ≥ 1` is needed: for `b₁ = b₂ = 0`, `u₁ = u₂ = 1` and `w₁ = w₂ = 0` solve the
system for every `a₁` and `a₂` (the fixed point `v = 0`, which is `n = 1`). Over the integers,
`a₁ = a₂ = 0`, `u₁ = u₂ = 0` and `w₁ = w₂ = -1` solve it for every `b₁` and `b₂`: that is `v = -1`,
the cycle `-5 → -14 → -7 → -20 → -10 → -5` of the Collatz map through `n = -7`. Positivity enters
where the proof uses `u₁, u₂ ≥ 1`, which holds because `x₁, x₂ ≥ 0`.

The proof: for `b₂ ≥ 1` the system is symmetric under the exchange of the two indices, so `x₁ ≤ x₂`
may be assumed, and `x₁, x₂ ≥ 7`. With `A = a₁ + a₂`, `B = b₁ + b₂`, `K = A + 2 * B` and
`L = 2 * A + 3 * B`, the two return identities, bounded on both sides and multiplied, give
`3 ^ K < 2 ^ L` and `2 ^ L * x₁ ^ 2 < 3 ^ K * (x₁ + 1) ^ 2`, hence `49 * 2 ^ L < 64 * 3 ^ K` and
`A ≤ B`, and the second return gives `343 * 8 ^ B < 512 * 3 ^ B * (x₁ + 1)`. The gap bound
`logGap_nine`, in the form `LogGap (1 / 4) 9`, gives `x₁ + 1 ≤ 12 * K ^ 9`, which contradicts the
last inequality for `B ≥ 49`. A computation in Lean's kernel checks the 1,222 pairs `(A, B)` with
`2 ≤ B ≤ 48` and `A ≤ B`; it leaves only `(A, B) = (1, 2)`, where `b₁ = b₂ = 1` and `a₁ + a₂ = 1`,
and the four equations have no solution (`omega`). H. Nashida's `gH2_halts` (see
`no_one_return_cycle`) excludes, by our reading, the cases in which every run of steps of the second
kind, after merging, has length at most 2 (for example `b₁, b₂ ≤ 2` with `a₁, a₂ ≥ 1`).

The statement is not new. Cycles of `H` are the dimer cycles of the Syracuse map in the rStation
Collatz collection, where they are excluded on paper, with computations outside any proof assistant
(papers reviewed by that site's agents, not refereed): cassian_mahler's collatz_38 v1 (25 October
2026), Theorem 5(4), excludes the cycles with at most 14 circuits, with Rhin's bound and computer
checks, and the second part of Corollary D of fourier_wren's collatz_77 v2 (1 November 2026) goes
further, with a floor on the least element from a residue search, Rhin's bound and interval
certificates; Corollary 4 of collatz_71 takes the small cases from collatz_38. What is added here is
a proof with no unformalized input and no computed floor: the gap bound `logGap_nine`, and a finite
part that Lean's kernel checks. We found no earlier formal proof in the sources we searched (January
2027). The scope is two runs of each step: it says nothing about cycles of `H` with three or more
runs of each kind, or about infinite orbits, and it is not a statement uniform in the number of
runs; the statement for 5 and 7 stays open. -/
theorem no_two_return_cycle (a₁ b₁ a₂ b₂ u₁ w₁ u₂ w₂ : Nat) (hb : 1 ≤ b₁) :
    ¬ (8 ^ b₁ * u₁ = 3 ^ a₂ * w₂ + 1 ∧ 9 ^ b₁ * u₁ = 4 ^ a₁ * w₁ + 1 ∧
       8 ^ b₂ * u₂ = 3 ^ a₁ * w₁ + 1 ∧ 9 ^ b₂ * u₂ = 4 ^ a₂ * w₂ + 1) := by
  sorry

/-- **Conditional on a logarithmic bound on the delay.** If every `n ≥ 2` reaches 1 within
`α * log n` shortcut steps (natural logarithm), then the lengths of the paradoxical sequences
are bounded. This is `isParadoxical_bounded_of_logGap_of_delay` with the gap supplied by
`logGap_nine`, so the bound on the delay is the only hypothesis.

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

/-- **Conditional on Rozier's lower bound hypothesis.** If `LowerBoundHypothesis` holds, the
lengths of the paradoxical sequences are bounded. This is
`isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` with the gap supplied by `logGap_nine`,
so the lower bound hypothesis is the only hypothesis.

It composes two published results (see the second list): Rozier's Theorem 4.1 (2017), in a weak
form, turns the hypothesis into the delay bound of Rozier and Terracol's Conjecture 6.2, and the
end of their Section 6 (2026) turns that into finitely many paradoxical sequences; neither paper
states the composition. The hypothesis is open and stronger than the Collatz conjecture, which it
implies (`conjecture_of_lowerBoundHypothesis`), so this theorem does not reduce the conjecture to
anything weaker. The bound is only claimed to exist. -/
theorem isParadoxical_bounded_of_lowerBoundHypothesis (hL : LowerBoundHypothesis) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  sorry

/-- **Conditional on Rozier's lower bound hypothesis.** If `LowerBoundHypothesis` holds, there
are only finitely many paradoxical sequences, as pairs `(n, j)` of a start and a length. It is the
theorem above combined with `finite_isParadoxical_iff`. -/
theorem finite_isParadoxical_of_lowerBoundHypothesis (hL : LowerBoundHypothesis) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite := by
  sorry

/-- **Conditional on a polylogarithmic bound on stopping times.** Suppose that every number
`y ≥ 2` that ever falls below itself under the shortcut map does so within `A * (log y) ^ K`
shortcut steps (natural logarithm; some real `A` and natural `K`). Then there is `J` such that in
every paradoxical sequence of length `j > J` the least of its first `j` terms never falls below
itself: no later term of its trajectory is smaller. The proof follows the record lows of the
trajectory from the start down to that least term, assuming that it does fall below itself. While
a record is at least a threshold of order `F ^ 10`, where `F` bounds the number of steps that the
hypothesis gives for the numbers up to the start, the gap bound `logGap_nine` makes the next
record smaller by a fixed factor; below the threshold the records are distinct whole numbers.
With the least-term bound of `isParadoxical_min_le_poly` (the proof uses its form
`isParadoxical_min_le_of_logGap` with `logGap_nine`, `j ^ 10 / (3 * log (4 / 3))`), this bounds
`j` by a polynomial in `log j`, which fails for large `j`.

The hypothesis restricts only the numbers that do fall below themselves; it says nothing about a
number that never does. It follows from the logarithmic bound on the delay of
`isParadoxical_bounded_of_delay` (a number above 1 that reaches 1 has fallen below itself by
then) and is open; it is not known to imply the Collatz conjecture, and as far as is known it is
consistent with a nontrivial cycle or a divergent trajectory. For `K = 1` it needs `A ≥ 17.9`:
27 first falls below itself after 59 steps. The bound `J` is only claimed to exist, and the one
the argument gives is astronomically large: for `K = 1` and `A = 18` it reaches a contradiction
only for lengths above about `10 ^ 61`. The statement is qualitative.

The argument uses the `+ 1` of the odd steps only through sizes. It holds as well for the map
`3x + 5` with the analogous hypothesis, conclusion included, and there long paradoxical sequences
do exist: in computations up to `4 * 10 ^ 6` they sit on least terms that never fall below
themselves, numbers on the cycles of that map or leading into them. So this theorem hands the
question of long paradoxical sequences over to the cycle and divergence problems and adds nothing
to them. For the map `3x - 1` there are no paradoxical sequences at all. The ingredients, the
chain of record lows and the gap bound, are standard; we found no earlier statement of the
theorem in the sources we searched. -/
theorem isParadoxical_min_stays_of_stoppingTime {A : ℝ} {K : ℕ}
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) :
    ∃ J, ∀ n j, IsParadoxical n j → J < j →
      ∃ i, i < j ∧ (∀ t, t < j → shortIter i n ≤ shortIter t n) ∧
        ∀ s, shortIter i n ≤ shortIter s (shortIter i n) := by
  sorry

/-- **Conditional on a polylogarithmic bound on stopping times.** Under the hypothesis of the
theorem above, the lengths of the paradoxical sequences are bounded exactly when every positive
number reaches 1. One direction needs no hypothesis: it is `conjecture_of_isParadoxical_bounded`
(Rozier and Terracol's Corollary 3.3). For the other, under the Collatz conjecture every number
above 2 falls below itself, so by the theorem above no paradoxical sequence is longer than its
`J`; without a hypothesis of this kind it is not known whether the conjecture bounds the lengths.
The hypothesis is open and not known to imply the conjecture. The theorem does not bring either
side closer: under the hypothesis they are the same open problem, which by the remarks on `3x + 5`
above is a problem about cycles and divergent trajectories. The bound is only claimed to exist. We
found no earlier statement of the theorem in the sources we searched. -/
theorem isParadoxical_bounded_iff_conjecture_of_stoppingTime {A : ℝ} {K : ℕ}
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) :
    (∃ B, ∀ n j, IsParadoxical n j → j ≤ B) ↔ ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- **Conditional on a polylogarithmic bound on the delay.** If every `n ≥ 2` reaches 1 within
`A * (log n) ^ K` shortcut steps (natural logarithm; some real `A` and natural `K`), then the
lengths of the paradoxical sequences are bounded. For `K = 1` this is
`isParadoxical_bounded_of_delay` (take `K := 1`; `x ^ 1 = x`). It is Rozier and Terracol's
argument (2026, end of Section 6) with a polynomial in the logarithm in place of a linear
function. Here it follows from the theorem above: the hypothesis gives the Collatz conjecture, and
it gives the stopping-time hypothesis with the same `A` and `K`. The hypothesis is open and
implies the Collatz conjecture by itself, so this theorem does not reduce the conjecture to
anything weaker. The bound is only claimed to exist. -/
theorem isParadoxical_bounded_of_polylog_delay {A : ℝ} {K : ℕ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log n ^ K ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  sorry

/-- A paradoxical sequence of length `j` with at most `R` bursts (maximal runs of odd terms among
its first `j` terms, `shortBursts`) satisfies `2 ^ (j * 5 ^ R) ≤ (4 * j ^ 10) ^ ((2 * R + 1)
* 8 ^ R)`. There is no hypothesis. The left side grows exponentially in `j` and the right side
polynomially, so for each `R` this bounds `j`: the largest lengths it allows are 429 for `R = 1`,
1,357 for `R = 2`, 3,423 for `R = 3` and 7,737 for `R = 4`.
For `R ≤ 7` it is superseded by `isParadoxical_and_shortBursts_le_seven_iff`, which leaves only
the lengths 8 and 27.

It is `two_pow_le_of_shortBursts_le` of `Challenge.lean` with the term supplied by
`isParadoxical_min_le_poly`, which is at most `4 * j ^ 10 / 3`. The method is that of
Simons and de Weger (2005) for cycles with a given number of local minima, and its key
inequality is a step of M. Musson's `runs_growth` (mmusson/collatz) and Lemma 3.1 of O. J. Said
Duran's preprint (2026). The argument is R. Stephan's reduction, with the gap bound of
`logGap_nine` in place of Rhin's axiom and `shortIter_growth_of_shortBursts_le` in place of his
excursion hypothesis; see `isParadoxical_length_of_logGap_of_shortBursts_le` in the second list
for the reduction and for the related finiteness results for cycles and for sequences up to their
coefficient stopping time. The same bound, with Rhin's bound as the one outside input and the
better exponent `(log₂ 3) ^ R` (lengths below 160, 502, 1112, … for `R = 1, 2, 3, …`), was stated
and proved on paper earlier in the public repository Polik9000/Collatz-conjecture (Phase 3,
December 2026, Corollary 6.1; not refereed, no license, not formalized; read in source). What is
particular here is that no outside result is assumed, the gap bound being built and checked here,
and that every step is checked by Lean's kernel; the exponent `(8 / 5) ^ R` is weaker than
theirs, and so are the lengths for `R ≤ 3`.

The scope is small. The 593 paradoxical sequences that Rozier and Terracol list have from 3 to 25
bursts, about a quarter of their lengths, which are at most 92; the bound says nothing about
them, and nothing about a sequence whose number of bursts grows with its length. -/
theorem isParadoxical_length_of_shortBursts_le {n j R : ℕ} (hp : IsParadoxical n j)
    (hR : shortBursts j n ≤ R) : 2 ^ (j * 5 ^ R) ≤ (4 * j ^ 10) ^ ((2 * R + 1) * 8 ^ R) := by
  sorry

/-- A paradoxical sequence of length `j` with at most `R` bursts starts at a number `n` with
`(n + 1) ^ 5 ^ R ≤ (4 * j ^ 10) ^ 8 ^ R`. There is no hypothesis. It is
`shortIter_growth_of_shortBursts_le` of `Challenge.lean`, which bounds the start by the least
term, with `isParadoxical_min_le_poly`; the sources are those of the theorem above.

It is weak: it improves on `isParadoxical_lt_three_pow` (`n < 3 ^ j`) only for lengths of at
least 204 when `R = 3`, 360 when `R = 4` and 1,090 when `R = 6` (for `R ≤ 7` the starts are known
exactly, by `isParadoxical_and_shortBursts_le_seven_iff`). For `j = 8` and `R = 3`, the case of
the five shortest known sequences, it allows every start up to
2,861,564,844,380,265,891,862,413,621,801,952,015,156, about `1.05 * 2 ^ 131`: the largest `n`
with `(n + 1) ^ 125 ≤ (4 * 8 ^ 10) ^ 512 = 2 ^ 16384`. -/
theorem isParadoxical_start_of_shortBursts_le {n j R : ℕ} (hp : IsParadoxical n j)
    (hR : shortBursts j n ≤ R) : (n + 1) ^ 5 ^ R ≤ (4 * j ^ 10) ^ 8 ^ R := by
  sorry

/-- For each `R`, the paradoxical sequences with at most `R` bursts have bounded lengths. There
is no hypothesis: this is `isParadoxical_length_of_shortBursts_le`, where an exponential in `j`
is bounded by a polynomial in `j`. The bound `B` is only claimed to exist (the theorem above
gives it explicitly). -/
theorem isParadoxical_bounded_of_shortBursts_le (R : ℕ) :
    ∃ B, ∀ n j, IsParadoxical n j → shortBursts j n ≤ R → j ≤ B := by
  sorry

/-- For each `R`, there are only finitely many paradoxical sequences with at most `R` bursts, as
pairs `(n, j)` of a start and a length. There is no hypothesis: the theorem above bounds `j`, and
`isParadoxical_lt_three_pow` bounds `n` by `3 ^ j`. R. Stephan's rwst/lean-code proves the
finiteness of each of its slices (paradoxical sequences whose parity word has `R` circuits
`1 ^ a 0 ^ e`) by the same argument (`finite_RCircuitSlice`), with Rhin's bound as a cited axiom
and under an excursion hypothesis (`hexc`) that the repository does not discharge; here
`shortIter_growth_of_shortBursts_le` gives a bound of that kind (see
`isParadoxical_length_of_logGap_of_shortBursts_le` in the second list; read in source, not built
or checked here). -/
theorem finite_isParadoxical_of_shortBursts_le (R : ℕ) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2 ∧ shortBursts p.2 p.1 ≤ R}.Finite := by
  sorry

/-- There are only finitely many paradoxical sequences exactly when their numbers of bursts are
bounded. One direction is `finite_isParadoxical_of_shortBursts_le`; the other holds because a
sequence of `j` steps has at most `j` bursts and, by `finite_isParadoxical_iff`, finitely many
sequences have bounded lengths. So a bound on the bursts of all paradoxical sequences is not a
weaker hypothesis than finiteness, and with `conjecture_of_finite_isParadoxical` it gives no new
route to the Collatz conjecture: it is the same open statement in other words. M. Musson's
mmusson/collatz proves the analogue for cycles (`finitelyManyCycles_iff_runs_bounded`), and
R. Stephan's rwst/lean-code a related equivalence for paradoxical sequences: a bound on the
lengths of his slices that is uniform in their number of circuits holds exactly when there are
finitely many paradoxical sequences
(`uniform_slice_length_bound_iff_finitely_many_paradoxical`; read in source, not built or checked
here). -/
theorem finite_isParadoxical_iff_shortBursts_bounded :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite ↔
      ∃ R, ∀ n j, IsParadoxical n j → shortBursts j n ≤ R := by
  sorry

/-- A paradoxical sequence has at most seven bursts (maximal runs of odd terms among its first `j`
terms, `shortBursts`) exactly when it is one of the five sequences of 8 steps from 7, 9, 18, 19 and
25, which are also the five paradoxical sequences of 8 steps, or one of 33 sequences of 27 steps:
the four from 432, 440, 864 and 880, and the 29 from 164, 165, 166, 231, 248, 328, 330, 332, 347,
376, 390, 391, 436, 437, 442, 582, 584, 586, 587, 588, 656, 660, 661, 664, 872, 874, 881, 884 and
885. There is no hypothesis. Each of the five has exactly three bursts, each of the four exactly six
and each of the 29 exactly seven (the library lemmas `shortBursts_27_of_mem` and
`shortBursts_eq_three_six_or_seven_of_isParadoxical_of_le_seven`), so no paradoxical sequence has
one, two, four or five, and three is the least number of bursts a paradoxical sequence can have.
This statement replaced the one for at most six bursts, which the library keeps
(`isParadoxical_and_shortBursts_le_six_iff`, the nine with at most six, with the forms for five,
four, three and two bursts, `isParadoxical_and_shortBursts_le_five_iff`,
`isParadoxical_and_shortBursts_le_four_iff`, `isParadoxical_and_shortBursts_le_three_iff` and
`not_isParadoxical_of_shortBursts_le_two`). Among the 593 paradoxical sequences that Rozier and
Terracol list, these 38 are the only ones with at most seven bursts, and seven cannot be replaced by
eight here: the sequence of 27 steps from 250 is paradoxical with exactly eight bursts (the library
lemma `isParadoxical_250_27`).

The proof is a computation in Lean's kernel on top of facts about the least term `m` among the first
`j` terms, with `q` odd terms among them. With `R = 7`, `isParadoxical_length_of_shortBursts_le`
excludes every length from 65,230 on. For each shorter length, the library's chain inequality
`2 ^ (78125 * q) ≤ (m + 1) ^ 3365045` (`BurstsChain.two_pow_shortOdd_le_of_min`) and
`succ_mul_sub_le_of_shortBursts`, `(m + 1) * (2 ^ j - 3 ^ q) ≤ 8 * 2 ^ j`, exclude the length or
leave `m ≤ 637` (one certificate per length, 65,221 in all), except at the eight lengths 65, 149,
233, 317, 401, 485, 550 and 634. At those eight, for the largest `q` with `3 ^ q < 2 ^ j` (for
smaller `q` the second inequality leaves `m ≤ 637`), a search over the runs of the window excludes
the least terms above 637 that the two inequalities leave. Listed in cyclic order from `m`, with
`B = x + 1` for the first term `x` of a run of `a` odd terms, the runs satisfy `2 ^ a ∣ B` and
`m + 1 ≤ B`. From each run to the next one `B'`, and from the last back to `m + 1`, except at the
one gap where the window wraps around, the run is followed by at least one halving and the next run
starts at the odd part of the term after it: `B / 2 ^ a` is odd and
`2 ^ h * (B' - 1) = 3 ^ a * (B / 2 ^ a) - 1` for some `h ≥ 1`, with `B' - 1` odd. The wrap has only
`2 ^ a * B' ≤ 3 ^ a * B`. And the budget `2 ^ j * ∏ (B - 1) ≤ ∏ (3 ^ a * B - 2 ^ a)` holds, from the
identity `2 ^ j * T^j n * ∏ (B - 1) = n * ∏ (3 ^ a * B - 2 ^ a)` and `n ≤ T^j n`
(`FewBursts.window_runs7`). A depth-first search over the `a`, the place of the wrap and the
admissible `B` (in cells, or one by one when there are at most 16, in which case the next `B` is
known exactly unless the gap is the wrap) shows that no list of at most seven runs satisfies them
(`FewBursts.search7_sound`, 1,528 nodes in all). Its cuts are the budget, a bound on the odd terms
that the runs left can reach (with the halving after each run but the wrap), and the budget weighed
against a weaker form of that bound (without the halvings) for the runs below and above a threshold.
By the library lemma `exists_le_shortIter_of_min`, `n` is then at most a term of the trajectory of
`m` before it first falls below `m` and within seven bursts from `m`; such terms are at most 19,682
for every `m` from 3 to 637, and `m ≤ 2` is impossible. A census of the trajectories from 3 to
19,682, each followed until it reaches 1 or 2 or an eighth burst begins (555,702 steps in all),
finds the 38.

It contains `not_isParadoxical_of_circuit` above, the parity patterns `1 ^ a 0 ^ b` with one burst
(Lemma A.1 of Rozier and Terracol), and it also covers the patterns that start with even terms, such
as `0 ^ e 1 ^ a 0 ^ b`. The analogues for other families are known. For cycles, Steiner (1978, one
run) and J. L. Simons (2005, two runs) showed that a cycle with at most two runs of odd terms is
`1 → 2 → 1`, as M. Musson's mmusson/collatz cites them, and mmusson/collatz proves it with no
hypothesis (`few_runs_cycle_trivial_uncond`). For a number whose sequence does not fall below it by
its coefficient stopping time, O. J. Said Duran (2026) excludes up to 24 runs (Theorem A), up to 42
given his computation up to `3 * 10 ^ 11` (Theorem C) and up to 81 given Rozier and Terracol's
verification up to `2.8 * 10 ^ 19` (Theorem B); his Lean version takes the bound of Laurent,
Mignotte and Nesterenko, and for Theorems B and C the verification, as hypotheses. His Lean version
also reaches 83 runs, with that bound or Rhin's and the hypothesis that every number from 2 to
46,645,791,847,966,786,687 reaches 1 within 2,480 steps (`OcelotasRozier.cst_83_lmn`, `cst_83_rhin`;
read in source, not built or checked here). His Remark 12.3 reports that the case of two runs came
first, with Rhin's bound. For the same family, rStation Collatz papers 143 (Lyapunov Weaver,
November 2026) and 421 (December 2026) prove on paper, from the verification up to `2.8 * 10 ^ 19`,
Hercher's bound or published block bounds and Rhin's bound, that a first coefficient crossing with
at most 86, respectively 146, runs of odd inputs ends below its start (not refereed; read in
abstract). In Lean, Monanyi/terras-93-lean (Apache-2.0 for its Lean code) proves it for at most
98 runs, with that verification, a published bound on trajectory peaks and Rhin's bound as
hypotheses (read in source, not built or checked here). With unformalized inputs of this kind,
results for a fixed number of runs, on paper or in Lean, go much further than seven. For
paradoxical sequences the list was found earlier, on paper: the public repository
Polik9000/Collatz-conjecture (Phase 3, December 2026, Theorem 8.1, its P3.5) finds, from
Rhin's bound and an exact computation in Python that uses no records, that no paradoxical sequence
has one or two bursts and that exactly 38 have at most seven, the 38 here (the five of 8 steps, with
three, and 33 of 27 steps, four with six and 29 with seven). Its Proposition 3.1 is the inequality
of `succ_mul_sub_le_of_shortBursts`, its Theorem 5.2 is the chain inequality in real form (with the
better exponent `log₂ 3` in place of `8 / 5`), its Lemma 4.3 is the bound on the odd terms of the
runs, without the halvings, that the search uses in its last cut (`FewBursts.greedy0`:
`a ≤ ⌊log₂ B⌋` and `B ↦ ⌊3 ^ a * B / 2 ^ a⌋`; Simons and de Weger's Lemma 6 for cycles), its Lemma
4.4 bounds the runs one after the other without the halving that must follow each run (its
test-only `exact_runs` follows the exact runs, with that halving, for measurement only), and it
scans the starts up to the largest term reached within `j` steps from all numbers up to that
bound; not refereed, no license, not formalized (read in source, the computation not rerun).
Before it, R.
Stephan's rwst/lean-code (`paradoxical/bounded_circuit_search.md`, October 2026) reports a numerical
search of the parity patterns with at most six runs of odd terms and lengths up to 27, for odd
starts only, which finds the four of 8 steps from 7, 9, 19 and 25; its remark that no sequence with
`T^j n - n ≥ 2` has at most six runs is an artifact of the restriction to odd starts (18, 432, 440,
864 and 880 are even); read in source, not rerun. The budget is the identity of Rozier and
Terracol's Theorem 4.2 grouped by runs (Simons and de Weger, Lemma 4, for cycles), and `2 ^ a ∣ B`
is the divisibility of C. Hercher (2023, Lemma 8). In Lean, M. Musson's mmusson/collatz proves the
engine of the chain inequality for a stretch from the start of a run of odd terms to the start of
another (`runs_growth`, with the same weights), the chain inequality for a cycle through its least
term (`runs_bound_of_min`) and the product form of the least-term inequality for any stretch
(`run_orbit`), after Simons and de Weger (2005) and C. Hercher (2023); read in source, not built or
checked here. That the paradoxical sequences of 8 steps are these five is in msharpe248/collatz
(`paradoxical_eight_iff`; read in source, not built or checked here). What is added here is only
that no unformalized input is used: the case of at most seven bursts, every step checked by Lean's
kernel. To get there the proof combines, in a search, the budget with the exact local facts of the
window: the valuation of each `B` and the exact successor after each run, with the halving that must
follow it, except at the one weak gap where the window wraps around. It is a classification for a
fixed number of bursts, not a bound on the bursts that is uniform in their number; eight bursts are
not covered here. -/
theorem isParadoxical_and_shortBursts_le_seven_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 7 ↔
      (j = 8 ∧ n ∈ [7, 9, 18, 19, 25]) ∨
      (j = 27 ∧ n ∈ [164, 165, 166, 231, 248, 328, 330, 332, 347, 376, 390, 391, 432, 436, 437, 440,
        442, 582, 584, 586, 587, 588, 656, 660, 661, 664, 864, 872, 874, 880, 881, 884, 885]) := by
  sorry

/-- Rozier and Terracol, Lemma B.2 (*Paradoxical behavior in Collatz sequences*,
arXiv:2502.00948v5, Appendix B): a *near-cycle*, a shortcut trajectory that comes back to one
above its start (`shortIter j n = n + 1`), is a paradoxical sequence, unless `n = 1` or
`n = j = 3`. The exception is `3 → 5 → 8 → 4`, with two odd terms and `3 ^ 2 > 2 ^ 3`; from
`n = 1` the trajectory is at 2 after every odd number of steps; `n = 0` and `n = 2` never come
back to one above themselves. The hypothesis `n ≠ 1` and the exception are theirs.

Their proof: the lower bound of their Theorem 2.4 (`shortIter_remainder_bounds`) turns
`shortIter j n = n + 1` into `(3 ^ q - 2 ^ j) * (n + 1) ≤ 2 ^ q`, with `q` odd terms; so either
`3 ^ q < 2 ^ j`, and the sequence is paradoxical, or `3 ^ q` exceeds `2 ^ j` by at most
`2 ^ q / (n + 1)`. Their Lemma B.1, `|2 ^ j - 3 ^ q| > 2.56 ^ q / 2` for `q > 12` (derived from
Ellison's Theorem 3, 1971, for `q > 18`, and checked numerically for `13 ≤ q ≤ 18`; a less
general form is Lemma 3.3 of Knight, 2026, as Rozier and Terracol note), excludes the second
case, and a finite check settles `q ≤ 12`. R. Stephan's formalization of their paper
(rwst/lean-code, `RT/NearCycles.lean`, read in source) proves Lemma B.1 with Ellison's bound as
an axiom (`Ellison.pillai_lower_bound`) and does not state Lemma B.2. The same file also has a
two-sided gap bound from Rhin's bound, taken as an axiom (`RT.nearCycle_rhin_bound`,
`|2 ^ j - 3 ^ q| ≥ (3 ^ q / e) * max j q ^ (-13.3)`), which would serve here in place of
`linearForm_lower_bound_neg`. Here Lemma B.1 is not used and not proved. The bound behind
`logGap_nine` is on the absolute value of the linear form, so it gives the other side of the gap
too, `q log 3 - j log 2 ≥ log (3 / 2) / q ^ 9` whenever `2 ^ j < 3 ^ q`
(`linearForm_lower_bound_neg_nine` in the library). The proof uses it in the weaker form
`2 ^ (-3583) / q ^ 48` (`linearForm_lower_bound_neg`), for which the kernel computation was
sized: it excludes the second case for 8192 or more odd terms, and a kernel computation excludes
it for fewer. We found no earlier formal statement of Lemma B.2 in the sources we
searched.

What it means: a near-cycle misses a cycle by the least amount possible from above, ending one
above its start, and the lemma says that, apart from those from 1 and `3 → 5 → 8 → 4`, every
near-cycle is a paradoxical sequence. It excludes nothing; it classifies near-cycles. From their
computations and their Conjecture 6.1, Rozier and Terracol expect exactly 21 near-cycles with
`n > 1`: `(n, j) = (3, 3)` and 20 of their 593 paradoxical sequences, with `j` from 8 to 73 and
`n` up to 3643. A search outside Lean finds no other with `n ≤ 10 ^ 8` and `j ≤ 1000`. Whether
there are finitely many is open. -/
theorem isParadoxical_of_shortIter_eq_add_one {n j : ℕ} (hn : n ≠ 1)
    (h : shortIter j n = n + 1) (hex : ¬ (n = 3 ∧ j = 3)) : IsParadoxical n j := by
  sorry

/-- A cap on the coefficient corridor before the first crossing. If the coefficient
`3 ^ shortOdd j n / 2 ^ j` of the first `j` shortcut steps from `n > 1` is below 1, and the
coefficients `3 ^ shortOdd i n / 2 ^ i` of all shorter prefixes are at most `10 / 3`, then `n`
falls below itself within those `j` steps. Nothing bounds `n` or the number of runs of odd terms.
This is the conclusion of `CoefficientStoppingTimeConjecture` for the trajectories whose
coefficients stay at most 10/3 until they first drop below 1; it says nothing about those whose
coefficients exceed 10/3 before that, or never drop below 1. It is not Terras's conjecture, which
stays open in the first list (`coefficientStoppingTime`), and not the Collatz conjecture. The
closed end of the cap changes nothing: `3 * 3 ^ q = 10 * 2 ^ i` is impossible, as 5 divides only
the right side.

With `j` the first drop below 1 it is Theorem 12 of E. De Jesús, *Exception-Free First Coefficient
Crossings in Bounded Collatz Corridors* (Zenodo, doi:10.5281/zenodo.25736489, 2026, not refereed),
proved there under the estimate (P), `L log 2 - u log 3 > u ^ (-9)` whenever this is positive and
`u ≥ 2`, which the paper takes from Appendix C of rStation Collatz paper 181 (lyapunov_weaver, 2026,
not refereed) and treats as a hypothesis; its unconditional Theorem 1 is the same with the cap
3.2395, proved there from Rhin's bound (here the library lemma
`coefficientStoppingTime_of_coefficient_le_6479_2000`, with the gap bound below). Here the
exponent-9 gap bound of EvanOman/collatz-lean (`logGap_nine`, vendored), a bound of the same form
with the constant `log (4/3)` in place of 1, takes its place, through `exists_shortIter_lt_poly`: a
start that does not fall below itself has `3 * n ≤ 4 * j ^ 10`. From the paper the proof takes the
bound on the states of its Lemma 4, the count of parity blocks by their least coefficient (its
Proposition 8, as an upper bound) with the length bound of its Lemma 9, and the Farey ceiling of its
Lemma 10, a method of S. Eliahou (1993), here in the integer form of Rozier and Terracol's
inequality (`paradoxical_inequalities`). The cutoff of its Section 4 is replaced by the
submultiplicativity of the block counts, which gives `j < 2 ^ 571` for a start that would not fall
below itself; four Farey steps then give `j ≤ 98`, and `coefficientStoppingTime_of_length_lt` (the
library form for `j < 1539`) ends the proof. A state that repeats before the crossing is handled by
passing to the least state of the cycle, which is a start of the same kind with an earlier crossing.
Starting at the least term of a cycle, it follows that a cycle of the shortcut map other than
`1 → 2 → 1`, if there is one, has a largest term more than 10/3 times its smallest (not stated
here); De Jesús reports that paper 181 derives that ratio from the range of starting values verified
by computer, which is not used here.

Which cases it adds: those not covered by `exists_shortIter_lt_poly` (`4 * j ^ 10 < 3 * n`) and by
`coefficientStoppingTime_of_length_lt_301994` of the fourth list (`j < 301994`), that is,
`j ≥ 301994` with `3 * n ≤ 4 * j ^ 10` (with the libraries of lists 1 to 3 alone, `j ≥ 1539`). Such
crossings are not known to occur: computed outside Lean, the first crossings with every earlier
coefficient at most 10/3 from every `n < 2 ^ 22` have `j ≤ 24` (the same with the cap 3.2395). So
the theorem settles no case known to occur; it excludes hypothetical ones. In Lean,
Monanyi/terras-93-lean proves the same conclusion for first crossings with at most 98 runs of odd
terms, with three literature inputs as hypotheses (read in source, not built here); that is a
different restriction, and neither result implies the other. We found no earlier formal statement of
this one in the sources we searched. -/
theorem coefficientStoppingTime_of_coefficient_le_ten_thirds (n j : Nat) (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hcap : ∀ i, i < j → 3 * 3 ^ shortOdd i n ≤ 10 * 2 ^ i) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
