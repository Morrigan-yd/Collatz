#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Trap check for the statement lists.

Lean's functions are total. `a - b` on natural numbers is `0` when `b > a`; `x / 0` is `0`;
`Real.log` of a negative number is the logarithm of its absolute value; the cardinality of an
infinite set is `0`. So a statement can be proved exactly as written and still not say what was
meant. The comparator cannot see that. This check makes every such place visible and answered.

1. `scripts/TrapScan.lean` walks the elaborated statements and definitions of the four lists
   and prints every construct with a default value. It sees types, so `-` on real numbers is
   not reported and `-` on natural numbers is.
2. Every finding must be answered in `scripts/traps_reviewed.txt`: the finding as printed,
   then ` :: ` and the reason why the default value cannot bite there. A finding with no
   answer fails the check, and so does an answer whose finding is gone.
3. Every definition in the lists that is a proposition with arguments needs a witness: a
   theorem of the library whose statement is that definition applied to something
   (`WITNESS|definition|theorem`). This is the guard against a definition that nothing
   satisfies, which makes every theorem that assumes it vacuous. A theorem that it fails
   somewhere (`COUNTER|...`) may be added, against a definition that everything satisfies.
   A proposition without arguments is listed with what it is for (`CLOSED|definition :: ...`).

The scanner reads compiled files, so the check first brings them up to date
(`lake build Challenge Challenge.Analytic Challenge.Heavy Challenge.Range Collatz`): without that
it would scan the statements as they were when they were last built. The fourth list compiles
without its proofs, so this never builds the `Range` library and its certificate (more than an
hour of processor time); none of the witnesses is a theorem of that library.

A witness that is a theorem of the `Heavy` library is marked `|heavy` in the answers file. It is
checked only with `--heavy`, which builds that library first (`lake build Heavy`); without the
flag it is counted and left unchecked.

Usage:
    python3 scripts/check_traps.py              # check the four lists
    python3 scripts/check_traps.py --heavy      # the same, with the witnesses in `Heavy` too
    python3 scripts/check_traps.py --self-test  # the scanner finds the traps planted in a fixture
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCANNER = ROOT / "scripts" / "TrapScan.lean"
REVIEWED = ROOT / "scripts" / "traps_reviewed.txt"
MIN_REASON = 20  # characters: a reason, not a tick

# A statement for every kind of trap the scanner knows how to plant by itself, and one clean
# statement that uses the same operations where they are harmless.
FIXTURE = """
namespace TrapFixture
def natSub : Prop := ∀ a b : ℕ, a - b + b = a
def natDiv : Prop := ∀ a : ℕ, a / 2 * 2 = a
def modVar : Prop := ∀ a b : ℕ, a % b < b
def divZero : Prop := ∀ x y : ℝ, x / y * y = x
def invZero : Prop := ∀ x : ℝ, x * x⁻¹ = 1
def realLog : Prop := ∀ x : ℝ, Real.exp (Real.log x) = x
def realPower : Prop := ∀ x y : ℝ, 0 ≤ x ^ y
def castSub : Prop := ∀ a b : ℕ, ((a - b : ℕ) : ℝ) = (a : ℝ) - b
def castDiv : Prop := ∀ a : ℕ, ((a / 2 : ℕ) : ℝ) = (a : ℝ) / 2
def ncard : Prop := ∀ S : Set ℕ, 0 < S.ncard
def existsImp : Prop := ∃ n : ℕ, n < 0 → n = 5
def zeroPow : Prop := ∀ a b : ℕ, a ^ b = 0 → a = 0
def clean : Prop := ∀ a b : ℕ, b ≤ a →
  b ≤ a + b ∧ (2 : ℝ) / 3 < 1 ∧ a % 2 < 2 ∧ 0 < Real.log 2 ∧ 0 < 2 ^ a ∧ (a : ℝ) - b ≤ a
end TrapFixture
"""
EXPECTED = {
    "natSub": {"nat_sub"},
    "natDiv": {"nat_div"},
    "modVar": {"mod_zero"},
    "divZero": {"div_zero"},
    "invZero": {"inv_zero"},
    "realLog": {"real_log"},
    "realPower": {"real_power"},
    "castSub": {"cast_of_nat_sub", "nat_sub"},
    "castDiv": {"cast_of_nat_div", "nat_div"},
    "ncard": {"ncard_infinite"},
    "existsImp": {"exists_implies", "nat_lt_zero"},
    "zeroPow": {"zero_pow_zero"},
    "clean": set(),
}


def run_lean(path: Path) -> tuple[int, str]:
    done = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                          capture_output=True, text=True)
    text = "\n".join(line for line in (done.stdout + done.stderr).splitlines()
                     if "failed to query latest release" not in line)
    return done.returncode, text


def scan_lines(text: str) -> list[str]:
    return [line for line in text.splitlines()
            if line.split("|", 1)[0] in ("TRAP", "DECL", "PRED", "HIDDEN")]


def read_reviewed():
    """The answers: traps, witnesses, counter-witnesses, closed propositions, the theorems
    marked heavy, and format errors."""
    traps: dict[str, str] = {}
    witnesses: dict[str, str] = {}
    counters: dict[str, str] = {}
    closed: dict[str, str] = {}
    heavy: set[str] = set()
    errors: list[str] = []
    for number, raw in enumerate(REVIEWED.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        kind = line.split("|", 1)[0]
        if kind in ("TRAP", "CLOSED"):
            if " :: " not in line:
                errors.append(f"traps_reviewed.txt:{number}: no ' :: reason'")
                continue
            finding, reason = line.split(" :: ", 1)
            if len(reason.strip()) < MIN_REASON:
                errors.append(f"traps_reviewed.txt:{number}: the reason is too short to be one")
            if kind == "TRAP":
                traps[finding.strip()] = reason.strip()
            else:
                closed[finding.strip().split("|", 1)[1]] = reason.strip()
        elif kind in ("WITNESS", "COUNTER"):
            parts = [part.strip() for part in line.split("|")]
            if len(parts) == 4 and parts[3] == "heavy":
                heavy.add(parts[2])
                parts = parts[:3]
            if len(parts) != 3:
                errors.append(f"traps_reviewed.txt:{number}: expected {kind}|definition|theorem"
                              " or the same followed by |heavy")
                continue
            (witnesses if kind == "WITNESS" else counters)[parts[1]] = parts[2]
        else:
            errors.append(f"traps_reviewed.txt:{number}: unknown kind of line")
    return traps, witnesses, counters, closed, heavy, errors


def witness_source(witnesses: dict[str, str], counters: dict[str, str], with_heavy: bool) -> str:
    calls = [f"  check `{p} `{w} false" for p, w in sorted(witnesses.items())]
    calls += [f"  check `{p} `{w} true" for p, w in sorted(counters.items())]
    return ("import Lean\nimport Collatz\n" + ("import Heavy\n" if with_heavy else "")) + """

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let check (p w : Name) (negative : Bool) : CommandElabM Unit := do
    let some info := env.find? w
      | throwError "{w}: no such declaration (named for {p})"
    unless info matches .thmInfo _ do throwError "{w}: not a theorem (named for {p})"
    let statement := info.type
    if negative then
      unless statement.isAppOfArity ``Not 1 && statement.appArg!.getAppFn.isConstOf p do
        throwError "{w}: its statement is not the negation of {p} applied to something"
    else
      unless statement.getAppFn.isConstOf p do
        throwError "{w}: its statement is not {p} applied to something"
""" + "\n".join(calls) + "\n"


def build(with_heavy: bool) -> str | None:
    """Bring the compiled lists and libraries up to date. Returns the output if that fails."""
    # Never `Range`: the fourth list compiles without it, and it takes more than an hour to build.
    targets = ["Challenge", "Challenge.Analytic", "Challenge.Heavy", "Challenge.Range", "Collatz"]
    if with_heavy:
        targets.append("Heavy")
    done = subprocess.run(["lake", "build", *targets], cwd=ROOT,
                          capture_output=True, text=True)
    if done.returncode != 0:
        return (done.stdout + done.stderr)[-4000:]
    return None


def check(with_heavy: bool) -> list[str]:
    problems: list[str] = []
    failed = build(with_heavy)
    if failed is not None:
        return [f"the lists or the library do not build:\n{failed}"]
    code, text = run_lean(SCANNER)
    if code != 0:
        return [f"scripts/TrapScan.lean did not run:\n{text}"]
    lines = scan_lines(text)
    found = [line for line in lines if line.startswith("TRAP|")]
    predicates = {line.split("|")[1]: int(line.split("|")[2])
                  for line in lines if line.startswith("PRED|")}
    for line in lines:
        if line.startswith("HIDDEN|"):
            problems.append(f"the scanner cannot see inside {line.split('|')[1]}")
    if not any(line.startswith("DECL|") for line in lines):
        problems.append("the scanner saw no declaration at all")

    traps, witnesses, counters, closed, heavy, errors = read_reviewed()
    problems += errors
    for finding in found:
        if finding not in traps:
            problems.append(f"not answered in scripts/traps_reviewed.txt:\n    {finding}")
    for finding in traps:
        if finding not in found:
            problems.append(f"answered, but no longer found (remove or correct it):\n    {finding}")

    for name, arity in sorted(predicates.items()):
        if arity == 0:
            if name not in closed and name not in witnesses:
                problems.append(f"{name} is a proposition without arguments and has no CLOSED line")
        elif name not in witnesses:
            problems.append(f"{name} is a property with no WITNESS: nothing shows that anything "
                            "satisfies it")
    for name in sorted(set(witnesses) | set(counters) | set(closed)):
        if name not in predicates:
            problems.append(f"{name} has a line in traps_reviewed.txt but is not a definition "
                            "of the lists")

    def checked(pairs: dict[str, str]) -> dict[str, str]:
        return {p: w for p, w in pairs.items() if with_heavy or w not in heavy}

    skipped = sorted(w for w in list(witnesses.values()) + list(counters.values())
                     if w in heavy and not with_heavy)
    if checked(witnesses) or checked(counters):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Witnesses.lean"
            path.write_text(witness_source(checked(witnesses), checked(counters), with_heavy),
                            encoding="utf-8")
            code, text = run_lean(path)
        if code != 0:
            problems.append(f"the witnesses do not check:\n{text}")
    if not problems:
        note = (f"; {len(skipped)} of them in the Heavy library, not checked in this run "
                "(use --heavy)" if skipped else "")
        print(f"ok: {len(found)} findings, all answered; {len(witnesses)} witnesses, "
              f"{len(counters)} counter-witnesses, {len(closed)} closed propositions{note}")
    return problems


def self_test() -> list[str]:
    source = SCANNER.read_text(encoding="utf-8")
    replacements = [
        ("import Challenge.Heavy\nimport Challenge.Range\n",
         "import Mathlib.Analysis.SpecialFunctions.Pow.Real\nimport Mathlib.Data.Set.Card\n"),
        ("def scanned : List Name := "
         "[`Challenge, `Challenge.Analytic, `Challenge.Heavy, `Challenge.Range]\n",
         "def scanned : List Name := []\n"),
        ("def extraNames : List Name := []\n",
         "def extraNames : List Name := ["
         + ", ".join(f"`TrapFixture.{name}" for name in EXPECTED) + "]\n"),
        ("open Lean Meta\n", FIXTURE + "\nopen Lean Meta\n"),
    ]
    for old, new in replacements:
        if source.count(old) != 1:
            return [f"self-test: the scanner no longer contains exactly one {old!r}"]
        source = source.replace(old, new)
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "TrapFixtureRun.lean"
        path.write_text(source, encoding="utf-8")
        code, text = run_lean(path)
    if code != 0:
        return [f"self-test: the scanner did not run on the fixture:\n{text}"]
    got: dict[str, set[str]] = {name: set() for name in EXPECTED}
    for line in scan_lines(text):
        if line.startswith("TRAP|"):
            _, kind, declaration, _ = line.split("|", 3)
            got.setdefault(declaration.removeprefix("TrapFixture."), set()).add(kind)
    failures = []
    for name, kinds in EXPECTED.items():
        if got[name] != kinds:
            failures.append(f"self-test: {name}: expected {sorted(kinds)}, got {sorted(got[name])}")
    if not failures:
        planted = sum(1 for kinds in EXPECTED.values() if kinds)
        print(f"self-test: {planted} planted traps found, 1 clean statement passed")
    return failures


def main() -> int:
    arguments = sys.argv[1:]
    problems = self_test() if "--self-test" in arguments else check("--heavy" in arguments)
    for problem in problems:
        print("PROBLEM:", problem)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
