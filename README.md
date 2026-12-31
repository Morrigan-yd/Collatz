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

[`Challenge.lean`](Challenge.lean) lists every statement. It imports nothing, so it can be read and
judged without knowing the rest of the repository, and every theorem in it ends in `sorry`: that
file says what is claimed, and the library has to supply the proofs.

| Theorem | What it says | Status |
|---|---|---|
| `reachesOne_of_le` | Every positive number up to 100,000 reaches 1 | Proved here |
| `conjecture_iff_descent` | The conjecture holds exactly when every number above 1 eventually drops below itself | Proved here |
| `conjecture_iff_noDivergence_and_noNontrivialCycle` | The conjecture holds exactly when no trajectory is unbounded and 1 → 4 → 2 → 1 is the only cycle | Proved here |
| `iter_two_pow_mul_sub_one` | 2^k·m − 1 reaches 3^k·m − 1 after 2k steps, so trajectories can rise without bound relative to where they start | Proved here |
| `cycle_length_ge` | A cycle through a number above 4 has at least 2,510 steps | Known, not yet proved here |
| `noDivergence` | No trajectory is unbounded | Open |
| `noNontrivialCycle` | 1 → 4 → 2 → 1 is the only cycle of positive numbers | Open |
| `conjecture` | The Collatz conjecture | Open |

"Proved here" means that `lake comparator` accepts the theorem: the library proves exactly the
statement in `Challenge.lean`, with no axiom beyond `propext`, `Quot.sound` and `Classical.choice`.
"Known" means a proof exists in the literature and the formal proof here is still to be written.
"Open" means nobody has a proof.

None of the proved results is new mathematics. They are the first rungs, and they exercise the
machinery that later rungs will rely on. The range in `reachesOne_of_le` is small next to computer
searches, which have passed 2^70, but those searches are not machine-checked proofs; this one is a
computation carried out inside Lean's kernel.

The library also proves two things that are not on the ladder:

- [`Collatz/Bridge.lean`](Collatz/Bridge.lean): the conjecture as stated here is equivalent to the
  statement in Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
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
lake check                     # the whole library: axioms and kernel
python3 scripts/check_ladder.py  # the files around the proofs are consistent
```

The comparator can tell you that a statement is proved as written. It cannot tell you that a
statement means what its description says. That part is on the reader, which is why
`Challenge.lean` is short and self-contained.

## How the proofs are written

The proofs are written with Claude, Anthropic's AI model, directed by the maintainer. Nothing
counts as proved because a model or a person says so: a row moves to "Proved here" only when the
comparator accepts it, and continuous integration reruns that check on every change.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | The statements. Imports nothing. |
| `comparator.json` | Which statements are proved, and the permitted axioms |
| `Collatz/` | The proofs (`Collatz.lean` imports them all) |
| `scripts/check_ladder.py` | Consistency checks that need no Lean build |
| `.github/workflows/ci.yml` | Build, repository checks, `lake comparator --paranoid`, `lake check` |

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The project builds on
[Lean 4](https://github.com/leanprover/lean4) and
[Mathlib](https://github.com/leanprover-community/mathlib4), both under the same license.
