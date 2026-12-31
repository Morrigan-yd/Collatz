#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Repository checks that need no Lean build.

`lake comparator` and `lake check` are the authority on what is proved. This script keeps the
files around them honest and runs in a second:

1. `Challenge.lean` imports nothing, has its four parts in order, and every theorem in it ends
   in `sorry`.
2. `comparator.json` names exactly the theorems of the part "Proved here", permits exactly the
   three standard axioms, and points at the right modules.
3. The definitions of `Challenge.lean` and `Collatz/Defs.lean` are the same text.
4. No library file contains `sorry`, `native_decide`, `axiom`, another way around the kernel, or
   any metaprogramming command; every library file carries the license header and is imported
   by `Collatz.lean`.
5. Every theorem of "Proved here" is declared exactly once in the library.
6. `README.md` mentions every theorem of `Challenge.lean`, and it is the only tracked `.md` file.

Usage:
    python3 scripts/check_ladder.py              # check the repository
    python3 scripts/check_ladder.py --self-test  # check that the checks catch planted faults
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PARTS = ["Definitions", "Proved here", "Known, not yet proved here", "Open"]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NAMESPACE = "Collatz"
HEADER = (
    "/-\n"
    "Copyright (c) 2026 Morrigan-yd. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "-/\n"
)
# Words that have no place in the library: unfinished proofs, new axioms, and ways of replacing
# what the kernel checks by what a compiler runs.
FORBIDDEN = [
    "sorry",
    "admit",
    "native_decide",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "ofReduceNat",
    "skipKernelTC",
    "sorryAx",
    # Metaprogramming. A proof library of elementary mathematics needs none of it, and code that
    # runs during elaboration can alter the environment that later declarations are checked
    # against (Lean issue 17305 is one such route). The kernel replay in `lake comparator` and
    # `lake check` is the real defense; refusing these commands outright is the cheap one.
    "run_meta",
    "run_cmd",
    "run_elab",
    "#eval",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "initialize",
    "builtin_initialize",
    "realizeConst",
    "addDecl",
    "setEnv",
    "modifyEnv",
]


def blank_comments(text: str) -> str:
    """Replace comments and string literals by spaces, keeping every offset and line break."""
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif two == "-/":
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif two == "/-":
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif text[i] == '"':
            out[i] = " "
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out[i] = " "
                    i += 1
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            if i < n:
                out[i] = " "
                i += 1
        else:
            i += 1
    return "".join(out)


def blocks(code: str, keyword: str) -> list[tuple[int, str, str]]:
    """Declarations starting with `keyword` at the start of a line: (offset, name, text up to the
    next blank line), read from text whose comments are already blanked."""
    found = []
    for m in re.finditer(rf"(?m)^{keyword}\s+(\S+)", code):
        end = re.search(r"\n[ \t]*\n", code[m.start() :])
        stop = m.start() + end.start() if end else len(code)
        found.append((m.start(), m.group(1), code[m.start() : stop]))
    return found


def normalize(block: str) -> str:
    return "\n".join(line.rstrip() for line in block.strip().splitlines())


def check(files: dict[str, str], tracked_md: list[str] | None) -> list[str]:
    """Return the list of problems. `files` maps repository paths to their text."""
    problems: list[str] = []
    challenge = files["Challenge.lean"]
    code = blank_comments(challenge)

    # 1. The challenge file.
    if re.search(r"(?m)^\s*(public\s+|private\s+|meta\s+)*import\b", code):
        problems.append("Challenge.lean imports something; it must import nothing")
    if re.search(r"(?m)^module\b", code):
        problems.append("Challenge.lean is a module; it must be a plain file")
    offsets = []
    for part in PARTS:
        marker = f"/-! ## {part} -/"
        if challenge.count(marker) != 1:
            problems.append(f"Challenge.lean: the heading '{marker}' must occur exactly once")
            return problems
        offsets.append(challenge.index(marker))
    if offsets != sorted(offsets):
        problems.append("Challenge.lean: the parts are out of order")
        return problems
    offsets.append(len(challenge))

    def part_of(offset: int) -> str | None:
        for i, part in enumerate(PARTS):
            if offsets[i] <= offset < offsets[i + 1]:
                return part
        return None

    by_part: dict[str, list[str]] = {part: [] for part in PARTS}
    names: list[str] = []
    for offset, name, text in blocks(code, "theorem"):
        part = part_of(offset)
        if part is None or part == "Definitions":
            problems.append(f"Challenge.lean: theorem {name} is outside the three theorem parts")
            continue
        by_part[part].append(name)
        names.append(name)
        if not re.search(r":=\s*by\s+sorry\s*$", text) or len(re.findall(r"\bsorry\b", text)) != 1:
            problems.append(f"Challenge.lean: theorem {name} must end in ':= by sorry'")
    for name in sorted(set(names)):
        if names.count(name) > 1:
            problems.append(f"Challenge.lean: theorem {name} is stated more than once")
    for keyword in ("lemma", "axiom", "opaque", "instance", "abbrev", "example"):
        if blocks(code, keyword):
            problems.append(f"Challenge.lean: '{keyword}' declarations are not expected here")
    challenge_defs = blocks(code, "def")
    for offset, name, _ in challenge_defs:
        if part_of(offset) != "Definitions":
            problems.append(f"Challenge.lean: def {name} is outside the part 'Definitions'")
    if not by_part["Open"]:
        problems.append("Challenge.lean: the part 'Open' is empty")

    # 2. The comparator configuration.
    try:
        config = json.loads(files["comparator.json"])
    except json.JSONDecodeError as error:
        problems.append(f"comparator.json is not valid JSON: {error}")
        return problems
    if config.get("challenge_module") != "Challenge":
        problems.append("comparator.json: challenge_module must be 'Challenge'")
    if config.get("solution_module") != NAMESPACE:
        problems.append(f"comparator.json: solution_module must be '{NAMESPACE}'")
    permitted = config.get("permitted_axioms")
    if not isinstance(permitted, list) or set(permitted) != STANDARD_AXIOMS or len(permitted) != 3:
        problems.append("comparator.json: permitted_axioms must be exactly the three standard axioms")
    if config.get("definition_names") not in ([], None):
        problems.append("comparator.json: definition_names must be empty")
    listed = config.get("theorem_names")
    proved = [f"{NAMESPACE}.{name}" for name in by_part["Proved here"]]
    if listed != proved:
        problems.append(
            "comparator.json: theorem_names must be the theorems of 'Proved here', in order.\n"
            f"    in Challenge.lean:  {proved}\n    in comparator.json: {listed}"
        )

    # 3. The two copies of the definitions.
    library_defs = blocks(blank_comments(files["Collatz/Defs.lean"]), "def")
    ours = [normalize(text) for _, _, text in challenge_defs]
    theirs = [normalize(text) for _, _, text in library_defs]
    if ours != theirs:
        problems.append("The definitions of Challenge.lean and Collatz/Defs.lean differ")

    # 4. The library.
    library = {path: text for path, text in files.items() if path.startswith("Collatz")}
    root = blank_comments(files["Collatz.lean"])
    imported = set(re.findall(r"(?m)^public import (Collatz\.\S+)$", root))
    for path, text in sorted(library.items()):
        if not text.startswith(HEADER):
            problems.append(f"{path}: the license header is missing or differs")
        stripped = blank_comments(text)
        if not re.search(r"(?m)^module$", stripped):
            problems.append(f"{path}: the file is not a module")
        for word in FORBIDDEN:
            for m in re.finditer(rf"(?<![\w.]){re.escape(word)}(?![\w])", stripped):
                line = stripped.count("\n", 0, m.start()) + 1
                problems.append(f"{path}:{line}: '{word}' is not allowed in the library")
        if path != "Collatz.lean":
            module = path[: -len(".lean")].replace("/", ".")
            if module not in imported:
                problems.append(f"{path}: not imported by Collatz.lean, so it is never built")
    for module in sorted(imported):
        if module.replace(".", "/") + ".lean" not in library:
            problems.append(f"Collatz.lean imports {module}, which has no file")

    # 5. Every proved theorem is declared exactly once in the library.
    declared: dict[str, int] = {}
    for path, text in library.items():
        for _, name, _ in blocks(blank_comments(text), "theorem"):
            declared[name] = declared.get(name, 0) + 1
    for name in by_part["Proved here"]:
        if declared.get(name, 0) != 1:
            problems.append(
                f"theorem {name} is in 'Proved here' and is declared {declared.get(name, 0)} "
                "times in the library (expected once)"
            )
    for name in by_part["Known, not yet proved here"] + by_part["Open"]:
        if declared.get(name, 0):
            problems.append(
                f"theorem {name} is declared in the library but is not in 'Proved here': "
                "move it there and add it to comparator.json"
            )

    # 6. The README and the tracked documents.
    readme = files["README.md"]
    for name in names:
        if f"`{name}`" not in readme:
            problems.append(f"README.md does not mention the theorem `{name}`")
    extra = sorted(set(tracked_md or []) - {"README.md"})
    if extra:
        problems.append(f"README.md must be the only tracked .md file; also tracked: {extra}")

    return problems


def read_repository() -> tuple[dict[str, str], list[str] | None]:
    paths = ["Challenge.lean", "comparator.json", "README.md", "Collatz.lean"]
    paths += sorted(str(p.relative_to(ROOT)) for p in (ROOT / "Collatz").rglob("*.lean"))
    files = {path: (ROOT / path).read_text(encoding="utf-8") for path in paths}
    try:
        out = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "*.md"],
            check=True, capture_output=True, text=True,
        ).stdout
        tracked_md: list[str] | None = out.split()
    except (OSError, subprocess.CalledProcessError):
        tracked_md = None  # not a Git checkout (a source archive, say)
    return files, tracked_md


def self_test(files: dict[str, str]) -> tuple[list[str], int]:
    """Plant one fault at a time and require that `check` reports it. Returns the failures and
    the number of faults planted."""

    def mutate(path: str, old: str, new: str) -> dict[str, str]:
        assert files[path].count(old) == 1, f"self-test: '{old}' must occur once in {path}"
        copy = dict(files)
        copy[path] = files[path].replace(old, new)
        return copy

    first_proved = json.loads(files["comparator.json"])["theorem_names"][0]
    short = first_proved.split(".", 1)[1]
    faults = {
        "a proved theorem dropped from comparator.json": (
            mutate("comparator.json", f'    "{first_proved}",\n', ""), "comparator.json"),
        "an open theorem listed as proved": (
            mutate("comparator.json", f'"{first_proved}"',
                   f'"{NAMESPACE}.conjecture",\n    "{first_proved}"'), "comparator.json"),
        "a fourth axiom permitted": (
            mutate("comparator.json", '"propext",', '"propext",\n    "Lean.ofReduceBool",'),
            "permitted_axioms"),
        "an import in the challenge file": (
            mutate("Challenge.lean", "namespace Collatz\n", "import Collatz\nnamespace Collatz\n"),
            "imports something"),
        "a challenge theorem with a proof": (
            mutate("Challenge.lean", "theorem noDivergence : NoDivergence := by\n  sorry",
                   "theorem noDivergence : NoDivergence := by\n  trivial"), "must end in"),
        "a changed definition in the challenge file": (
            mutate("Challenge.lean", "  if n % 2 = 0 then n / 2 else 3 * n + 1",
                   "  if n % 2 = 0 then n / 2 else 3 * n + 3"), "definitions"),
        "sorry in the library": (
            mutate("Collatz/Basic.lean", "theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩",
                   "theorem reachesOne_one : ReachesOne 1 := by sorry"), "'sorry' is not allowed"),
        "native_decide in the library": (
            mutate("Collatz/Controls.lean", "theorem step5_cycle : Function.IsPeriodicPt step5 10 13 := by\n  decide",
                   "theorem step5_cycle : Function.IsPeriodicPt step5 10 13 := by\n  native_decide"),
            "'native_decide' is not allowed"),
        "an axiom in the library": (
            mutate("Collatz/Basic.lean", "theorem reachesOne_one", "axiom cheat : False\n\ntheorem reachesOne_one"),
            "'axiom' is not allowed"),
        "code that runs during elaboration in the library": (
            mutate("Collatz/Basic.lean", "theorem reachesOne_one",
                   "run_meta do\n  pure ()\n\ntheorem reachesOne_one"),
            "'run_meta' is not allowed"),
        "a library file left out of Collatz.lean": (
            mutate("Collatz.lean", "public import Collatz.Climb\n", ""), "not imported"),
        "a proved theorem missing from the library": (
            mutate("Collatz/Range.lean", f"theorem {short} ", f"theorem {short}_renamed "),
            "declared 0 times"),
        "a theorem the README does not mention": (
            {**files, "README.md": files["README.md"].replace(f"`{short}`", "`something_else`")},
            "README.md does not mention"),
        "a missing license header": (
            mutate("Collatz/Climb.lean", "Copyright (c) 2026 Morrigan-yd.", "Copyright (c) 2026."),
            "license header"),
    }
    failures = []
    if check(files, ["README.md"]):
        failures.append("self-test: the unmodified repository does not pass")
    for label, (mutant, expected) in faults.items():
        report = check(mutant, ["README.md"])
        if not any(expected in problem for problem in report):
            failures.append(f"self-test: not caught: {label}")
    if not any("only tracked .md" in p for p in check(files, ["README.md", "notes/PLAN.md"])):
        failures.append("self-test: not caught: a second tracked .md file")
    word_in_comment = mutate("Collatz/Basic.lean", "Core Lean only.", "Core Lean only, no sorry.")
    if check(word_in_comment, ["README.md"]):
        failures.append("self-test: a forbidden word inside a comment was reported")
    return failures, len(faults) + 1


def main() -> int:
    files, tracked_md = read_repository()
    if "--self-test" in sys.argv[1:]:
        failures, planted = self_test(files)
        for failure in failures:
            print(failure)
        print("self-test:", "FAILED" if failures
              else f"{planted} planted faults caught, 1 harmless change passed")
        return 1 if failures else 0
    problems = check(files, tracked_md)
    for problem in problems:
        print("PROBLEM:", problem)
    if not problems:
        code = blank_comments(files["Challenge.lean"])
        print(f"ok: {len(blocks(code, 'theorem'))} statements in Challenge.lean, "
              f"{len(json.loads(files['comparator.json'])['theorem_names'])} of them proved")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
