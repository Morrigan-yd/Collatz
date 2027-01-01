# Contributing

Thank you for looking. This repository is a machine-checked ladder of results around the Collatz
conjecture, in Lean 4 and Mathlib: four lists of statements, most of them proved and eight open,
all named in the [README](README.md). It is not a proof of the conjecture, does not claim one,
and does not expect one soon. Most of what is proved
is known mathematics, formalized again or ported from other Lean developments and credited in the
[README](README.md). The route it follows, and where that route stops, are in
[`docs/RESEARCH_MAP.md`](docs/RESEARCH_MAP.md).

## The one rule of evidence

A statement counts as proved only when `lake comparator --paranoid`, run with the comparator file
of its list, accepts it: the proof has exactly the statement written in the list, uses no axiom
beyond `propext`, `Quot.sound` and `Classical.choice`, and is accepted by Lean's kernel and the
independent checkers bundled with it. A review does not count, a model's claim does not count, and
`#print axioms` does not count. The README's section
[What "verified" means](README.md#what-verified-means) says what the checks cover and what they
cannot see.

## Getting started

You need [elan](https://github.com/leanprover/elan), which installs the Lean version named in
`lean-toolchain`, Python 3 and, for the two `lake` checkers, Linux with `bubblewrap` and
unprivileged user namespaces allowed.

```sh
git clone https://github.com/Morrigan-yd/Collatz.git
cd Collatz
lake exe cache get                          # Mathlib's prebuilt files
python3 scripts/check_ladder.py             # consistency of lists, comparator files, README
python3 scripts/check_ladder.py --self-test # the checks catch planted faults
lake build --wfail                          # the default build, no warnings allowed
python3 scripts/check_traps.py --self-test  # the trap scanner finds the traps of its fixture
python3 scripts/check_traps.py              # silent default values answered, properties witnessed
```

The verdict for each list, with times from the README's verification record (one machine with 32
hardware threads):

| List | File | Command | Time |
|---|---|---|---|
| 1 and 2 | `Challenge.lean`, `Challenge/Analytic.lean` | `scripts/verify.sh` (or `lake comparator --paranoid`, then `--config comparator-analytic.json`, then `lake check`) | several minutes; `scripts/verify.sh --quick` skips the checkers |
| 3 | `Challenge/Heavy.lean` | `scripts/verify.sh --heavy` (adds `lake build Heavy` and `lake comparator --paranoid --config comparator-heavy.json`) | about 45 minutes for lists 1 to 3 (43 minutes in the run recorded in the README) |
| 4 | `Challenge/Range.lean` | `scripts/verify.sh --range` (adds `lake build Range` and `lake comparator --paranoid --config comparator-range.json`) | 342 minutes; the certificate alone takes about 1.3 processor-hours to compile and up to 3.3 GB per job |

GitHub's workflow runs the checks of lists 1 and 2 on every pull request. It does not check list
3, and it checks list 4 only when started by hand.

## What is welcome

You do not need to write Lean to help.

- **Independent reviews** of a statement (does it say what its doc comment and the README say?)
  or of a proof. A statement that is proved but means less than it claims is the failure the
  comparator cannot catch.
- **Prior work** that the repository missed or under-credits: an earlier or stronger result, on
  paper or formalized. Credits in doc comments and the README are corrected when this happens.
- **Counterexample searches** and other computations, with the script or method and the range.
- **Better bounds**, and **formalizations** of results on the research map.
- **Improvements to the exposition**: the README, the doc comments, the research map.
- **Independent reruns of the long checks** (lists 3 and 4) on your own machine, with the commit,
  the command and the result.

Use the [issue forms](https://github.com/Morrigan-yd/Collatz/issues/new/choose) for a specific
result, prior work, a review or a computation, and
[Discussions](https://github.com/Morrigan-yd/Collatz/discussions) for open-ended questions.

## Proposing a new statement

Open an issue with the form "Mathematical result" before writing a proof. It must give:

- the exact statement, in Lean or in precise mathematics;
- the definitions it uses, and whether the lists already have them;
- its hypotheses, and for a conditional statement whether the hypothesis is known to be true,
  open, or stronger than the conjecture;
- its sources, and the formalizations of it that you know of (a prior-work search comes before
  any proof work);
- which missing step of the [research map](docs/RESEARCH_MAP.md) it addresses, and which kind of
  work it is: a mechanism uniform in the number of bursts; a classification for a larger fixed
  number of bursts; a larger verified range, if a statement of the route needs it (larger ranges
  are already kernel-checked elsewhere); a conditional statement; an adoption of a stronger result
  from elsewhere; a correction.

Proposals that address none of the open questions of the map are not taken up for now. Adoptions
and corrections are always welcome. The number of statements is not the measure of progress.

A statement enters its list under "Known, not yet proved here" or "Open" before its proof, with a
README row. `scripts/check_traps.py` then asks for an answer in `scripts/traps_reviewed.txt` for
every construct with a silent default value (truncated subtraction, division by zero and others)
and a `WITNESS` line for every new property. A definition used by the first list goes into both
`Challenge.lean` and `Collatz/Defs.lean` with the same text. The proof goes into the matching
library under the same name; the statement then moves to "Proved here" and its name into the
list's comparator file, in list order.

## Pull requests

- **Small, one subject.** One statement, one correction or one port per pull request.
- **The checks pass**: `python3 scripts/check_ladder.py` and its `--self-test`, `lake build
  --wfail`, the trap check, and `lake comparator --paranoid` for every list your change touches.
  Say in the description which of them you ran.
- **Review before merge.** Every pull request is read before it is merged, the mathematics
  included. The maintainer runs the long checks (lists 3 and 4) and enters the result in the
  README's verification record.
- **The library stays clean**: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or
  metaprogramming commands (`scripts/check_ladder.py` refuses them). Computations go through
  `decide +kernel`. Every new file of the libraries carries the license header of the existing
  ones and is imported by its library's root file.
- **Statements in the lists are never edited**, except that a proved statement may be replaced by
  a stronger one that implies it. A reformulation is a new statement with a new name. Doc
  comments may be amended to credit earlier or stronger work or to correct a fact; definitions,
  statements and names may not change with them.
- **Nothing from another repository** is copied in or depended on before its license is recorded
  and it has been built and checked here. Copies keep their original headers, list their changes
  in a `PORTING.txt` (or a `SHA256SUMS` file if unmodified), and get an entry in
  [`NOTICE`](NOTICE) and in the README's table of vendored code. Code without a license can be
  cited, not copied.
- **Only the Markdown files listed in `scripts/check_ladder.py`** are tracked. Notes and reports
  belong in the issue or pull request, not in new files.

A pull request that claims to prove an open statement of the first list gets the most scrutiny: a
fresh clone, `--paranoid`, the statement reread against the list as first committed, and an
outside reader, before anything is said about it.

## AI-assisted work

Contributions written with AI tools are welcome. Say in the pull request or issue which tools you
used and for what, as this repository does for its own proofs (README, "How the proofs are
written"). AI-assisted work is checked exactly like everything else: nothing counts because a
model or a person says so.

## Conduct

Be courteous and precise: criticize statements and proofs, not people. Harassment of any kind is
not accepted here.

## License

The repository is under the Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)).
Contributions are accepted under the same license, as section 5 of that license provides; there
is no contributor agreement and no sign-off requirement. The vendored folders keep their own
licenses.
