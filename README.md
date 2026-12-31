# Collatz

A machine-checked ladder of results toward the Collatz conjecture, in Lean 4.

**This repository does not contain a proof of the Collatz conjecture.** The conjecture is open. What
is here is a precise statement of it, a growing list of smaller statements around it, and proofs of
the ones marked as proved below. Each proof is checked by Lean's kernel.

## The conjecture

Start from any positive whole number. If it is even, halve it; if it is odd, triple it and add one.
Repeat. The conjecture says that you always arrive at 1.

```lean
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def ReachesOne (n : Nat) : Prop :=
  ∃ k, iter k n = 1

theorem conjecture (n : Nat) (hn : 0 < n) : ReachesOne n
```

## The ladder

The statements are kept apart from their proofs, in three lists. [`Challenge.lean`](Challenge.lean)
is the first and the main one. It imports nothing, so it can be read and judged without knowing
the rest of the repository, and every theorem in it ends in `sorry`: that file says what is
claimed, and the library has to supply the proofs. The other two lists, for statements that need
real numbers and for proofs that need a large dependency, are described further down.

| Theorem | What it says | Status |
|---|---|---|
| `reachesOne_of_le` | Every positive number up to 100,000 reaches 1 | Proved here |
| `conjecture_iff_descent` | The conjecture holds exactly when every number above 1 eventually drops below itself | Proved here |
| `conjecture_iff_noDivergence_and_noNontrivialCycle` | The conjecture holds exactly when no trajectory is unbounded and 1 → 4 → 2 → 1 is the only cycle of positive numbers | Proved here |
| `iter_two_pow_mul_sub_one` | 2^k·m − 1 reaches 3^k·m − 1 after 2k steps, so trajectories can rise without bound relative to where they start | Proved here |
| `cycle_length_ge` | A cycle through a number above 4 has at least 2,510 steps, counting every halving and every 3n + 1 step | Proved here |
| `conjecture_iff_odd_fraction` | The conjecture holds exactly when every number above 1 reaches a moment at which its 3n + 1 steps number at most 7/13 of its halvings | Proved here, from numlogic |
| `shortIter_eq_iter` | j steps of the shortcut map, which takes a 3n + 1 step and the halving after it as one step, are j + q steps of the map above, q of them 3n + 1 steps | Proved here |
| `isParadoxical_of_cycle` | A number above 2 on a cycle starts a paradoxical sequence (explained below) at every multiple of the cycle's length | Proved here |
| `exists_isParadoxical_of_forall_le` | A number above 1 that never falls below itself would give paradoxical sequences of unbounded length, starting at numbers 2^k·n | Proved here |
| `conjecture_of_isParadoxical_bounded` | **If** the lengths of paradoxical sequences are bounded, as they are if there are only finitely many, every positive number reaches 1 | Proved here, with the hypothesis |
| `isParadoxical_le_of_le` | Every paradoxical sequence that starts at a number up to 10,000 starts at a number up to 4,614 and has at most 92 steps | Proved here |
| `conjecture_of_isParadoxical_le_4614` | **If** no paradoxical sequence starts above 4,614, every positive number reaches 1 | Proved here, with the hypothesis |
| `isParadoxical_lt_three_pow` | A paradoxical sequence of j steps starts below 3^j, so there are only finitely many of each length | Known, not yet proved here |
| `noDivergence` | No trajectory is unbounded | Open |
| `noNontrivialCycle` | 1 → 4 → 2 → 1 is the only cycle of positive numbers | Open |
| `conjecture` | The Collatz conjecture | Open |

"Proved here" means that `lake comparator` accepts the theorem: the library proves exactly the
statement in its list, with no axiom beyond `propext`, `Quot.sound` and `Classical.choice`. Each
list has its own file of settings for that check (`comparator.json`, `comparator-analytic.json`,
`comparator-heavy.json`).
"Open" means nobody has a proof. "Known, not yet proved here" is for results that are in the
literature or follow from a published argument and whose formal proof is still to be written;
the statement is fixed in the list first.

None of the proved results is new mathematics. They are the first rungs, and they exercise the
machinery that later rungs will rely on. The range in `reachesOne_of_le` is small next to computer
searches, which have reached 2^71 (Bařina, 2025), but those searches are not machine-checked
proofs; this one is a computation carried out inside Lean's kernel. The bound in
`cycle_length_ge` is what a classical argument (Crandall, 1978; Eliahou, 1993) gives from that
small range alone. The published bounds are far larger, because they start from the far larger
searches.

### Paradoxical sequences

The six rows about paradoxical sequences follow O. Rozier and C. Terracol (2026). Write T for the
shortcut map: T(n) = n/2 for even n and (3n + 1)/2 for odd n. After j steps of T, q of them from
odd numbers, a large number n has been multiplied by about 3^q/2^j. A sequence is *paradoxical*
when that factor is below 1 and the sequence nevertheless ends at or above its start:

```lean
def IsParadoxical (n j : Nat) : Prop :=
  2 < n ∧ 3 ^ shortOdd j n < 2 ^ j ∧ n ≤ shortIter j n
```

The smallest example is 7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8: eight steps, five of them
from odd numbers, 3^5 = 243 < 256 = 2^8, and it ends at 8. It can happen only because each odd
step adds 1 before halving, which matters for small numbers and less and less for large ones.

Rozier and Terracol list 593 paradoxical sequences, starting at numbers from 7 to 4,614, and
prove that no other starts below 2.8·10^19; that proof uses their own search up to 10^9 and
published tables of record trajectories, which are computer searches and not machine-checked.
They conjecture that there is no other at all, and they prove that finitely many would be enough
for the Collatz conjecture (their Corollary 3.3). What is machine-checked here:

- the corollary, `conjecture_of_isParadoxical_bounded`, stated with the weaker hypothesis that
  its proof uses (a bound on the lengths), and the two results it comes from: a cycle gives
  paradoxical sequences of unbounded length (`isParadoxical_of_cycle`), and so does a number
  that never falls below itself (`exists_isParadoxical_of_forall_le`, their Theorem 3.2);
- the census up to 10,000, `isParadoxical_le_of_le`, by a computation in Lean's kernel. Both of
  its bounds are attained;
- so also the implication from their conjecture, `conjecture_of_isParadoxical_le_4614`.

What is not: whether there are finitely many paradoxical sequences, which is open, and the range
between 10,000 and 2.8·10^19. The hypothesis of the corollary is not known to follow from the
Collatz conjecture, so the corollary reduces the conjecture to something that may be harder.

These results are theirs, and they were formalized before: R. Stephan's
[rwst/lean-code](https://github.com/rwst/lean-code) has Theorem 3.2 and Corollary 3.3 for its own
definitions. The proofs here are for the definitions of `Challenge.lean` and use that
repository's formalization of the one ingredient that is not elementary, that powers of 3 come
arbitrarily close to powers of 2 from below, in ratio.

### The second list: real numbers, and conditional results

[`Challenge/Analytic.lean`](Challenge/Analytic.lean) lists statements that need Mathlib: real
numbers and densities. It imports `Challenge.lean` and Mathlib, and is checked the same way
against `comparator-analytic.json`. Its statements so far are conditional: each has a named
hypothesis and is proved with that hypothesis, not without it.

| Theorem | Hypothesis | What it says | Status |
|---|---|---|---|
| `cycle_min_le_of_logGap` | `LogGap c μ`: whenever K > 0 and 3^K < 2^L, the gap L·log 2 − K·log 3 is at least c/K^μ | Every cycle of length k contains a number at most k^(μ+1)/(3c) | Proved here, with the hypothesis |
| `isParadoxical_min_le_of_logGap` | the same `LogGap c μ` | A paradoxical sequence of length j has, among its first j terms, one that is at most j^(μ+1)/(3c) | Proved here, with the hypothesis |
| `exists_shortIter_lt_of_logGap` | the same `LogGap c μ` | If the first j shortcut steps from n have 3^q < 2^j, with q the number of odd ones, and j^(μ+1) < 3cn, then n falls below itself within those j steps | Proved here, with the hypothesis |
| `positiveDensity_of_not_reachesOne` | `PredecessorsHavePositiveDensity`: every positive number not divisible by 3 is reached from a positive lower density of starting numbers | If one positive number never reaches 1, the numbers that never reach 1 have positive lower density | Proved here, with the hypothesis |
| `positiveDensity_of_unbounded` | the same | If one trajectory is unbounded, the numbers with an unbounded trajectory have positive lower density | Proved here, with the hypothesis |

The hypothesis is the point: it isolates what a result from elsewhere has to supply. With
μ = 13.3 it is a known theorem (Rhin, 1987, in the form Simons and de Weger use), which is not
proved in this repository. With exponent 48 it is proved in the third list (`logGap_pade`,
below), and that is what gives `cycle_min_le_poly` there. The theorem bounds the least number
on a cycle in terms of the cycle's length; as a bound on the length itself it says less than
`cycle_length_ge` does. It is a link: any better lower bound on the gap passes through it into
a better bound on cycles. A proof that log 3 / log 2 has irrationality exponent 2, for instance,
would give the hypothesis for every μ > 1.

The two rows about paradoxical sequences carry the same link further. A cycle through a number
above 2 is a paradoxical sequence that ends exactly where it starts, and the same kind of bound
on the least term holds for all paradoxical sequences. The inequality behind it is Rozier and
Terracol's (their Theorem 4.2 and Corollary 4.3): the gap of a paradoxical sequence is at most
q/(3h), where h is the harmonic mean of its odd terms. The bound itself, with a lower bound on
the gap as a named hypothesis, is not stated in their paper. `exists_shortIter_lt_of_logGap` is
what it means for descent: until a number has fallen below itself, the least term of its
sequence is the number itself, so a large number cannot stay up once the factor 3^q/2^j is
below 1. In the words of the literature, its stopping time equals its coefficient stopping time
(Terras, 1976, conjectured that the two are equal for every n ≥ 2). Above any verified range this leaves a statement about parity patterns alone:
that every large n gets below the line 3^q = 2^j within about n^(1/(μ+1)) steps. Trajectories
are expected to get there within a multiple of log n steps; nobody can prove it.

`PredecessorsHavePositiveDensity` is a strong statement: for the target 1 it already says that a
positive proportion of all numbers reach 1, which was open before 2026. It was claimed in 2026
with formal proofs by their authors (Mazur; and, with explicit constants, Lau, formalized by
AxiomMath). Neither has been built or checked in this repository, which is why it stands here as
a hypothesis. If it holds, the two theorems say what follows: were the numbers that never reach 1
to have density zero, there could be none of them. So, given the hypothesis, "almost every
number reaches 1" is no weaker than the conjecture itself.

### The third list: results that rest on large outside developments

[`Challenge/Heavy.lean`](Challenge/Heavy.lean) is the third list. Its proofs are in the `Heavy`
library, which is not part of the default build: it compiles the two large outside developments
in `CollatzMCycles/` and `Matveev/`, and the first of them imports all of Mathlib. It is checked
on demand, against `comparator-heavy.json` (`scripts/verify.sh --heavy`).

| Theorem | What it says | Rests on | Status |
|---|---|---|---|
| `logGap_pade` | The gap hypothesis `LogGap c μ` of the second list holds with c = 2^(−3583) and μ = 48. No hypothesis | A Padé estimate from the m-cycle library | Proved here |
| `cycle_min_le_poly` | Every cycle of length k contains a number at most 2^3583·k^49/3. No hypothesis. The bound is polynomial in k (the elementary one is exponential); it excludes no cycle that is not already excluded | `logGap_pade` and `cycle_min_le_of_logGap` | Proved here |
| `isParadoxical_min_le_poly` | A paradoxical sequence of length j has, among its first j terms, one that is at most 2^3583·j^49/3. No hypothesis | `logGap_pade` and `isParadoxical_min_le_of_logGap` | Proved here |
| `exists_shortIter_lt_poly` | If the first j shortcut steps from n have 3^q < 2^j and 2^3583·j^49 < 3n, then n falls below itself within those j steps. No hypothesis; it applies only to numbers above 2^3581, far beyond the 2^71 that computer searches have covered | `logGap_pade` and `exists_shortIter_lt_of_logGap` | Proved here |
| `not_isMCycle_of_le_91` | **If** every positive number up to 2^71 reaches 1 (a computer search, not machine-checked), no number above 2 lies on a cycle of the shortcut map with 91 or fewer local minima | The m-cycle library | Proved here, with the hypothesis |
| `logGap_matveev` | The gap hypothesis `LogGap c μ` holds for an explicit c and an explicit μ of about 5.9·10^8 | Matveev's theorem, as formalized in [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) | Proved here |
| `cycle_min_le` | Every cycle of length k contains a number at most k^(μ+1)/(3c), for that μ and c. No hypothesis | `logGap_matveev` and `cycle_min_le_of_logGap` | Proved here |

`not_isMCycle_of_le_91` is Hercher's theorem (2023) with the later verified range: his own
assumption was a search up to about 2^69.4, and the statement here assumes the search up to 2^71
(Bařina, 2025). That search was not done in a proof assistant, so the theorem carries it as an
explicit assumption and is only as good as the search. No cycle through a number above 2 is
known for any number of local minima, so the theorem rules out hypothetical cycles; the
definition it uses is not empty, because the known cycle 1 → 2 → 1 satisfies it with one local
minimum.

The constants of the two Matveev rows are enormous. The elementary bound (every number on a
cycle of length k is below 3^k) is smaller than `cycle_min_le` for every k up to roughly 10^10,
and `cycle_min_le_poly`, which comes from a different method, is far better still. The Matveev
route is kept because it rests on a general theorem: the same library would serve for other
pairs of numbers than 2 and 3.

### Built on other people's work

The aim is to build on what exists, not to redo it. So far four outside developments are used:

- [`Numlogic/`](Numlogic/) is a port of the Collatz core of
  [smangano/numlogic](https://github.com/smangano/numlogic), taken at the commit where that
  repository is in the public domain (CC0), with no statement changed
  ([`Numlogic/PORTING.txt`](Numlogic/PORTING.txt) lists what the port needed).
  [`Collatz/Shortcut.lean`](Collatz/Shortcut.lean) translates between its shortcut map and the map
  used here, and `conjecture_iff_odd_fraction` is one of its results in this repository's terms.
  The port is built, axiom-checked and kernel-replayed here like everything else.
- [`RT/`](RT/) is one file of [rwst/lean-code](https://github.com/rwst/lean-code) (CC0;
  R. Stephan, in collaboration with Claude Code, as its header says), ported with no statement
  and no proof changed ([`RT/PORTING.txt`](RT/PORTING.txt)). It proves the approximation lemma of
  Rozier and Terracol: for every ε there are infinitely many pairs with 1 − ε < 3^a/2^b < 1.
  [`Collatz/Paradox.lean`](Collatz/Paradox.lean) builds the results about paradoxical sequences
  on it.
- [`CollatzMCycles/`](CollatzMCycles/) is a port of
  [hamsade-google/collatz-mcycles-lean](https://github.com/hamsade-google/collatz-mcycles-lean)
  (Apache-2.0; H. Sadeghi, M. Firsching and G. Žužić), with no statement changed
  ([`CollatzMCycles/PORTING.txt`](CollatzMCycles/PORTING.txt)). Before taking it in, the
  maintainer ran that repository's own statement-against-proof check on the port, with all the
  bundled kernels.
  [`Heavy/MCycles.lean`](Heavy/MCycles.lean) restates two of its results in this
  repository's terms: `logGap_pade`, which gives `cycle_min_le_poly`, and
  `not_isMCycle_of_le_91`. Like `Matveev/`, it is built only for the third list.
- [`Matveev/`](Matveev/) is the library of
  [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem)
  (Apache-2.0; J. Cobos del Álamo and contributors), copied in without any change at the commit
  that the maintainer built and checked on 2026-12-31: its own statement-against-proof check
  passed through all the bundled kernels, and its whole library uses only the three standard
  axioms. [`Matveev/SHA256SUMS`](Matveev/SHA256SUMS) lists the checksum of every file, so the
  copy can be compared with the original. Only the `Heavy` library imports it.

The library also proves two things that are not on the ladder:

- [`Collatz/Bridge.lean`](Collatz/Bridge.lean): the conjecture as stated here is equivalent to the
  statements in Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and
  [formal-papers](https://github.com/google-deepmind/formal-papers) (which uses the shortcut
  map). Each definition is restated; neither library is imported.
- [`Collatz/Controls.lean`](Collatz/Controls.lean): for the closely related maps 5n + 1 and 3n − 1
  the analogous conjecture is false, because each has a cycle that never meets 1. A proof idea that
  would work just as well for those maps cannot be right.

## Checking it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the Lean version named in
`lean-toolchain`) and, for the two `lake` checkers, Linux with `bubblewrap`.

```sh
lake exe cache get             # download Mathlib's prebuilt files
lake comparator                # every proved statement matches, uses only the standard axioms,
                               # and is accepted by Lean's kernel
lake comparator --paranoid     # the same, also through the independent checkers bundled with Lean
lake comparator --paranoid --config comparator-analytic.json   # the second list of statements
lake comparator --paranoid --config comparator-heavy.json      # the third list (builds the large dependency)
lake check                     # the whole library: axioms and kernel
python3 scripts/check_ladder.py  # the files around the proofs are consistent
```

`scripts/verify.sh` runs all of these except the third list, and a warning-free build, in one
command; `scripts/verify.sh --heavy` adds the third list.

### What the comparator cannot check, and what is done about it

The comparator can tell you that a statement is proved as written. It cannot tell you that a
statement means what its description says. Three things narrow that gap.

- **Silent default values.** Lean's functions are total: `a - b` on natural numbers is 0 when
  `b > a`, `x / 0` is 0, the logarithm of a negative number is the logarithm of its absolute
  value, an infinite set has cardinality 0. A statement can be true only because one of these
  values did the work. `scripts/check_traps.py` scans the elaborated statements for every such
  construct (it sees types, so subtraction of real numbers is not reported and subtraction of
  natural numbers is), and each finding has to be answered in
  [`scripts/traps_reviewed.txt`](scripts/traps_reviewed.txt) with the reason why the default
  value cannot bite there. A new finding with no answer fails the check.
- **Empty definitions.** A property that nothing satisfies makes every theorem that assumes it
  true for no reason. Every property defined in the lists must have a witness, a theorem that
  something satisfies it ([`Collatz/Witnesses.lean`](Collatz/Witnesses.lean)); the same check
  enforces this.
- **Hidden context.** The lists may not use commands that change the meaning of what follows
  them (`variable`, `notation`, `set_option`, `open` and others), and a mistyped name in a
  statement is an error, not a new variable. `scripts/check_ladder.py` enforces this.

What remains is reading: `Challenge.lean` is short and self-contained so that it can be read.

## How the proofs are written

The proofs are written with Claude, Anthropic's AI model, directed by the maintainer. Nothing
counts as proved because a model or a person says so: a row moves to "Proved here" only when the
comparator accepts it, and `scripts/verify.sh` is run in full before a change to the ladder is
published (with `--heavy` when the third list is touched).

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | The statements. Imports nothing. |
| `comparator.json` | Which statements are proved, and the permitted axioms |
| `Challenge/Analytic.lean` | Statements that need real numbers. Imports `Challenge.lean` and Mathlib. |
| `comparator-analytic.json` | The same for the second list |
| `Challenge/Heavy.lean` | Statements whose proofs need a large outside development. Imports the first two lists. |
| `comparator-heavy.json` | The same for the third list |
| `Heavy/` | The proofs of the third list (`Heavy.lean` imports them all); not in the default build |
| `Collatz/` | The proofs (`Collatz.lean` imports them all) |
| `Numlogic/` | Vendored: the Collatz core of smangano/numlogic (CC0), ported to this Lean version |
| `RT/` | Vendored: one file of rwst/lean-code (CC0), the approximation lemma of Rozier and Terracol, ported to this Lean version |
| `CollatzMCycles/` | Vendored: hamsade-google/collatz-mcycles-lean (Apache-2.0), ported to this Lean version; built only for the third list |
| `Matveev/` | Vendored, unchanged: the library of jcobosmeta/lean-matveev-theorem (Apache-2.0); built only for the third list |
| `scripts/check_ladder.py` | Consistency checks that need no Lean build |
| `scripts/check_traps.py`, `scripts/TrapScan.lean`, `scripts/traps_reviewed.txt` | The scan for silent default values and for properties without a witness, and its answers |
| `scripts/verify.sh` | Every check in one command |
| `.github/workflows/ci.yml` | The checks of the first two lists as a GitHub workflow, run on every push and pull request |

## References

- D. Bařina, Improved verification limit for the convergence of the Collatz conjecture,
  *J. Supercomput.* 81 (2025), 810. [doi:10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0)
- R. E. Crandall, On the "3x + 1" problem, *Math. Comp.* 32 (1978), 1281–1292.
- E. M. Matveev, An explicit lower bound for a homogeneous rational linear form in logarithms of
  algebraic numbers. II, *Izv. Math.* 64 (2000), 1217–1269.
- C. Hercher, There are no Collatz m-cycles with m ≤ 91, *J. Integer Seq.* 26 (2023),
  Article 23.3.5.
- K. Lau, Explicit positive lower density for the Collatz conjecture, preprint (2026),
  hexagonmath.org/2610.00249. Cited as a source of a hypothesis; not checked here.
- L. Mazur, Positive lower density of Collatz predecessors, manuscript with a Lean formalization
  (ProofAtlas, 2026). Cited as a source of a hypothesis; not checked here.
- G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, *Séminaire de Théorie des
  Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser (1987), 155–164.
- O. Rozier and C. Terracol, Paradoxical behavior in Collatz sequences, *Discrete Math.* 349
  (2026), 115167; [arXiv:2502.00948](https://arxiv.org/abs/2502.00948). The statements here
  follow version 5 of the preprint.
- J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n + 1
  problem, *Acta Arith.* 117 (2005), 51–70.
- S. Eliahou, The 3x + 1 problem: new lower bounds on nontrivial cycle lengths,
  *Discrete Math.* 118 (1993), 45–56.

- R. Terras, A stopping time problem on the positive integers, *Acta Arith.* 30 (1976),
  241–252.

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The project builds on
[Lean 4](https://github.com/leanprover/lean4) and
[Mathlib](https://github.com/leanprover-community/mathlib4), both under the same license.
