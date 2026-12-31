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
| `noDivergence` | No trajectory is unbounded | Open |
| `noNontrivialCycle` | 1 → 4 → 2 → 1 is the only cycle of positive numbers | Open |
| `conjecture` | The Collatz conjecture | Open |

"Proved here" means that `lake comparator` accepts the theorem: the library proves exactly the
statement in its list, with no axiom beyond `propext`, `Quot.sound` and `Classical.choice`. Each
list has its own file of settings for that check (`comparator.json`, `comparator-analytic.json`,
`comparator-heavy.json`).
"Open" means nobody has a proof. `Challenge.lean` has a third part, "Known, not yet proved here",
for results that are in the literature or follow from a published argument and whose formal proof
is still to be written; it is empty at present.

None of the proved results is new mathematics. They are the first rungs, and they exercise the
machinery that later rungs will rely on. The range in `reachesOne_of_le` is small next to computer
searches, which have reached 2^71 (Bařina, 2025), but those searches are not machine-checked
proofs; this one is a computation carried out inside Lean's kernel. The bound in
`cycle_length_ge` is what a classical argument (Crandall, 1978; Eliahou, 1993) gives from that
small range alone. The published bounds are far larger, because they start from the far larger
searches.

### Conditional results

[`Challenge/Analytic.lean`](Challenge/Analytic.lean) lists statements that need real numbers. It
imports `Challenge.lean` and Mathlib, and is checked the same way against
`comparator-analytic.json`. The statements proved from it so far are conditional: each has a named
hypothesis and is proved with that hypothesis, not without it.

| Theorem | Hypothesis | What it says | Status |
|---|---|---|---|
| `cycle_min_le_of_logGap` | `LogGap c μ`: whenever K > 0 and 3^K < 2^L, the gap L·log 2 − K·log 3 is at least c/K^μ | Every cycle of length k contains a number at most k^(μ+1)/(3c) | Proved here, with the hypothesis |
| `positiveDensity_of_not_reachesOne` | `PredecessorsHavePositiveDensity`: every positive number not divisible by 3 is reached from a positive lower density of starting numbers | If one positive number never reaches 1, the numbers that never reach 1 have positive lower density | Proved here, with the hypothesis |
| `positiveDensity_of_unbounded` | the same | If one trajectory is unbounded, the numbers with an unbounded trajectory have positive lower density | Proved here, with the hypothesis |

The hypothesis is the point: it isolates what a result from elsewhere has to supply. With
μ = 13.3 it is a known theorem (Rhin, 1987, in the form Simons and de Weger use), which is not
proved in this repository; for a far larger exponent it is proved here (`logGap_matveev`,
below). With such exponents the conclusion is weak: it says less than `cycle_length_ge` does.
So this theorem is a link, not a new bound. It turns any better lower bound on the gap into a
better bound on cycles; a proof that log 3 / log 2 has irrationality exponent 2, for instance,
would give the hypothesis for every μ > 1.

`PredecessorsHavePositiveDensity` is a strong statement: for the target 1 it already says that a
positive proportion of all numbers reach 1, which was open before 2026. It was claimed in 2026
with formal proofs by their authors (Mazur; and, with explicit constants, Lau, formalized by
AxiomMath). Neither has been built or checked in this repository, which is why it stands here as
a hypothesis. If it holds, the two theorems say what follows: were the numbers that never reach 1
to have density zero, there could be none of them. So, given the hypothesis, "almost every
number reaches 1" is no weaker than the conjecture itself.

### Results that rest on a large dependency

[`Challenge/Heavy.lean`](Challenge/Heavy.lean) is the third list. Its proofs are in the `Heavy`
library, which is not part of the default build because it compiles a large outside development.
It is checked on demand, against `comparator-heavy.json`.

| Theorem | What it says | Rests on | Status |
|---|---|---|---|
| `logGap_matveev` | The gap hypothesis `LogGap c μ` holds for an explicit c and an explicit μ of about 5.9·10^8 | Matveev's theorem, as formalized in [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) | Proved here |
| `cycle_min_le` | Every cycle of length k contains a number at most k^(μ+1)/(3c), for that μ and c. No hypothesis | `logGap_matveev` and `cycle_min_le_of_logGap` | Proved here |

The constants are enormous. An elementary bound (every number on a cycle of length k is below
about k·3^k) is smaller than this one for every k up to roughly 10^10, and on paper the classical
bounds are far better than both. What Matveev's theorem adds is the shape: a bound that is
polynomial in k, which no elementary argument gives, machine-checked on this Lean version.

### Built on other people's work

The aim is to build on what exists, not to redo it. So far two outside developments are used:

- [`Numlogic/`](Numlogic/) is a port of the Collatz core of
  [smangano/numlogic](https://github.com/smangano/numlogic), taken at the commit where that
  repository is in the public domain (CC0), with no statement changed
  ([`Numlogic/PORTING.txt`](Numlogic/PORTING.txt) lists what the port needed).
  [`Collatz/Shortcut.lean`](Collatz/Shortcut.lean) translates between its shortcut map and the map
  used here, and `conjecture_iff_odd_fraction` is one of its results in this repository's terms.
  The port is built, axiom-checked and kernel-replayed here like everything else.
- [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem)
  (Apache-2.0) is a dependency of the `Heavy` library, pinned to the commit that the maintainer
  built and checked on 2026-12-31: its own statement-against-proof check passed through all the
  bundled kernels, and its whole library uses only the three standard axioms. Nothing from it is
  copied into this repository.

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

The comparator can tell you that a statement is proved as written. It cannot tell you that a
statement means what its description says. That part is on the reader, which is why
`Challenge.lean` is short and self-contained.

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
| `Challenge/Heavy.lean` | Statements whose proofs need a large dependency. Imports the first two lists. |
| `comparator-heavy.json` | The same for the third list |
| `Heavy/` | The proofs of the third list (`Heavy.lean` imports them all); not in the default build |
| `Collatz/` | The proofs (`Collatz.lean` imports them all) |
| `Numlogic/` | Vendored: the Collatz core of smangano/numlogic (CC0), ported to this Lean version |
| `scripts/check_ladder.py` | Consistency checks that need no Lean build |
| `scripts/verify.sh` | Every check in one command |
| `.github/workflows/ci.yml` | The checks of the first two lists as a GitHub workflow, started by hand |

## References

- D. Bařina, Improved verification limit for the convergence of the Collatz conjecture,
  *J. Supercomput.* 81 (2025), 810. [doi:10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0)
- R. E. Crandall, On the "3x + 1" problem, *Math. Comp.* 32 (1978), 1281–1292.
- E. M. Matveev, An explicit lower bound for a homogeneous rational linear form in logarithms of
  algebraic numbers. II, *Izv. Math.* 64 (2000), 1217–1269.
- K. Lau, Explicit positive lower density for the Collatz conjecture, preprint (2026),
  hexagonmath.org/2610.00249. Cited as a source of a hypothesis; not checked here.
- L. Mazur, Positive lower density of Collatz predecessors, manuscript with a Lean formalization
  (ProofAtlas, 2026). Cited as a source of a hypothesis; not checked here.
- G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, *Séminaire de Théorie des
  Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser (1987), 155–164.
- J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n + 1
  problem, *Acta Arith.* 117 (2005), 51–70.
- S. Eliahou, The 3x + 1 problem: new lower bounds on nontrivial cycle lengths,
  *Discrete Math.* 118 (1993), 45–56.

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The project builds on
[Lean 4](https://github.com/leanprover/lean4) and
[Mathlib](https://github.com/leanprover-community/mathlib4), both under the same license.
