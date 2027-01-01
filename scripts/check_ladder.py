#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Repository checks that need no Lean build.

`lake comparator` and `lake check` are the authority on what is proved. This script keeps the
files around them honest and runs in a second:

1. Each challenge file is a module with its four parts in order, imports only what it may
   (`Challenge.lean`: nothing; `Challenge/Analytic.lean`: `Challenge` and Mathlib;
   `Challenge/Heavy.lean`: those two and Mathlib; `Challenge/Range.lean`: `Challenge` only), and
   every theorem in it ends in `sorry`.
2. Each comparator file names exactly the theorems of the part "Proved here" of its challenge
   file, permits exactly the three standard axioms, and points at the right modules.
3. Every definition of a challenge file is in the library with the same text
   (`Challenge.lean` against `Collatz/Defs.lean`, in order).
4. No file of the libraries `Collatz`, `Heavy` and `Range` contains `sorry`, `native_decide`,
   `axiom`, another way around the kernel, or any metaprogramming command; every such file
   carries the license header and is imported by its library's root file.
5. Every theorem of "Proved here" is declared exactly once in the library, and no other
   challenge theorem is declared there.
6. `README.md` mentions every challenge theorem. The tracked Markdown files are exactly those of
   `TRACKED_MD` (`README.md`, `CONTRIBUTING.md`, `.github/pull_request_template.md`,
   `docs/RESEARCH_MAP.md`): another `.md` file is refused, and so is a missing one of the list.
   A file that Git would add (untracked and not ignored) counts as tracked, so a stray document
   is caught before it is committed; `.gitignore` ignores every other `.md` file.
7. Every file of the vendored libraries (`Numlogic/`, `RT/`, `Terras/`, `CollatzMCycles/`,
   `EvanOman/`, `Sieve/`, `SieveFull/`, `SieveExt/`) carries its provenance header, is a module
   and contains none of the words refused in 4. The root files of `Numlogic/`, `RT/`, `Terras/`,
   `EvanOman/` and `Sieve/` import every file of their library, and every file of `SieveFull/` and `SieveExt/` is reached
   from its root. The files that the port of LeanPool's sieve generated (`SieveFull/`) contain
   nothing but the few kinds of lines its generator writes, and so do the two certificates that
   upstream generated and the second port took over (`SieveExt/Certificate/`), with their own
   list of line forms. Every file of `Matveev/`, which is vendored unmodified, has the checksum
   recorded in `Matveev/SHA256SUMS`.
8. The lists use no command that can quietly change what a statement says (`variable`,
   `notation`, `set_option`, `open` and the like), and `lakefile.toml` keeps `autoImplicit`
   off for the package, so a mistyped name in a statement is an error and not a new variable.
   The libraries built on demand (`Heavy`, `Range` and what they import) are not default
   targets.
9. No file that Git tracks or would add contains an email address, a path into a user's home
   directory, or text with the form of an access key, a token or a private key. This covers
   every file, the vendored ones included: what is published here is public for good. An
   address in the header of a vendored file, which a copy must keep, is listed in `EMAIL_ALLOWED`.

Usage:
    python3 scripts/check_ladder.py              # check the repository
    python3 scripts/check_ladder.py --self-test  # check that the checks catch planted faults
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PARTS = ["Definitions", "Proved here", "Known, not yet proved here", "Open"]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NAMESPACE = "Collatz"
# The challenge files: what each may import, and whether its part "Open" must be non-empty.
CHALLENGES = [
    {"file": "Challenge.lean", "config": "comparator.json", "module": "Challenge",
     "solution": "Collatz", "imports": [], "open_required": True},
    {"file": "Challenge/Analytic.lean", "config": "comparator-analytic.json",
     "module": "Challenge.Analytic", "solution": "Collatz",
     "imports": ["Challenge", "Mathlib."], "open_required": False},
    {"file": "Challenge/Heavy.lean", "config": "comparator-heavy.json",
     "module": "Challenge.Heavy", "solution": "Heavy",
     "imports": ["Challenge", "Challenge.Analytic", "Mathlib."], "open_required": False},
    {"file": "Challenge/Range.lean", "config": "comparator-range.json",
     "module": "Challenge.Range", "solution": "Range",
     "imports": ["Challenge"], "open_required": False},
]
# Our own libraries: `Collatz` is the default build; `Heavy` holds the results that need a large
# dependency or a long computation, and `Range` the verified range that rests on the vendored
# certificate; both are built on demand.
LIBRARIES = ["Collatz", "Heavy", "Range"]
HEADER = (
    "/-\n"
    "Copyright (c) 2026 Morrigan-yd. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "-/\n"
)
# The first lines of a file of the port of LeanPool's sieve: the upstream header, then the port
# line.
SIEVE_PORTED = (
    r"/-\nCopyright \(c\) 2026 (?:Vis Virial|Lean Pool contributors)\. All rights reserved\.\n"
    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
    r"Authors: [^\n]+\n-/\n"
    r"-- Ported to Lean v4\.37\.1 from LeanPool/lean-pool at 9e920d20 \(file LeanPool/Collatz/"
)
# The first lines of a file that the port generated.
SIEVE_GENERATED = (
    "/-\n"
    "Copyright (c) 2026 Lean Pool contributors. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: Lean Pool contributors\n"
    "-/\n"
    "-- Generated by the port of LeanPool/lean-pool at 9e920d20 (generator "
    "LeanPool/Collatz/Certificate/ReplayGenerator.lean, sample emitter tools/SampleGen.lean); "
    "changes are listed in PORTING.txt.\n"
)
# Every line that the generator writes after that header has one of these forms (leading spaces
# removed). A generated file is data for the kernel: anything else in it, an option, a definition,
# an instance, a command, was not written by the generator.
GENERATED_LINES = re.compile("|".join(f"(?:{form})" for form in [
    r"",
    r"module",
    r"public section",
    r"namespace LeanPool\.Collatz\.Certificate",
    r"end LeanPool\.Collatz\.Certificate",
    r"public import (?:Sieve\.BoundedSieve|Sieve\.Certificate\.Interval|SieveFull\.(?:Replay|Assemble)\d+)",
    r"/-! # (?:Bounded descent for selected residue classes|Combine the checked residue classes in a"
    r" block|Kernel verification over all initial residues) -/",
    r"(?:private )?theorem class_\d+_\d+(?:\.subclass_\d+_\d+)? :",
    r"boundedSieve 434 1000 \d+ \d+ \d+ = true :=(?: by(?: decide \+kernel)?)?",
    r"as_aux_lemma =>",
    r"(?:· )?refine boundedSieve_of_children \(blocks := 434\) \(fuel := 1000\)",
    r"\(depth := \d+\) \(level := \d+\) \(residue := \d+\) \?_ \?_",
    r"(?:· )?exact class_\d+_\d+\.subclass_\d+_\d+",
    r"boundedSieve_of_children class_\d+_\d+ class_\d+_\d+",
    r"private theorem (?:singleton|range)_\d+(?:_\d+)? : "
    r"kallFrom \(boundedSieve 434 1000 14 10\) \d+ \d+ = true :=",
    r"theorem (?:block_\d+_\d+|boundedDescentReplay) : "
    r"kallFrom \(boundedSieve 434 1000 14 10\) \d+ \d+ = true := range_\d+_\d+",
    r"kallFrom_single class_\d+_\d+",
    r"kallFrom_append \(l1 := \d+\) \(l2 := \d+\) (?:singleton|range|block)_\d+(?:_\d+)? "
    r"(?:singleton|range|block)_\d+(?:_\d+)?",
]))
# The first lines of a file of the two certificates that upstream generated and checked in, which
# the second port took over (`SieveExt/Certificate/`): the Lean Pool contributors' header, then the
# port line with the file's own upstream path (group 1: the path below `Certificate/`).
SIEVE_EXT_CERTIFICATE = (
    r"/-\nCopyright \(c\) 2026 Lean Pool contributors\. All rights reserved\.\n"
    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
    r"Authors: Lean Pool contributors\n-/\n"
    r"-- Ported to Lean v4\.37\.1 from LeanPool/lean-pool at 9e920d20 \(file LeanPool/Collatz/"
    r"Certificate/((?:Coefficient|Cycle)(?:/Replay\d{3})?\.lean)\); changes are listed in "
    r"PORTING\.txt\.\n"
)
# Every line of those files after that header has one of these forms (leading spaces removed):
# the shards each check one interval with `decide +kernel`, and the two assembly files join the
# intervals. The checks and their parameters are fixed: `cstCheck 1000` for the coefficient
# stopping time, `cycCheck2 7281311744` for the cycle bound.
SIEVE_EXT_CHECK = r"kallFrom \((?:cstCheck 1000|cycCheck2 7281311744)\) \d+ \d+ = true"
SIEVE_EXT_CERTIFICATE_LINES = re.compile("|".join(f"(?:{form})" for form in [
    r"",
    r"module",
    r"public section",
    r"namespace LeanPool\.Collatz\.Certificate",
    r"end LeanPool\.Collatz\.Certificate",
    r"public import (?:Sieve\.Defs|Sieve\.Certificate\.Interval|SieveExt\.CoeffStopDefs"
    r"|SieveExt\.Certificate\.(?:Coefficient|Cycle)\.Replay\d{3})",
    r"/-! # (?:Kernel check on one finite interval|Join all finite intervals) -/",
    rf"theorem (?:coefficient|cycle)_\d+_\d+ : {SIEVE_EXT_CHECK} := by decide \+kernel",
    rf"private theorem range_\d+_\d+ : {SIEVE_EXT_CHECK} :=",
    r"kallFrom_append \(l1 := \d+\) \(l2 := \d+\) (?:coefficient|cycle|range)_\d+_\d+ "
    r"(?:coefficient|cycle|range)_\d+_\d+",
    rf"theorem (?:coefficientReplay|cycleReplay) : {SIEVE_EXT_CHECK} := range_\d+_\d+",
]))
# Vendored code, each library with the first lines its files must carry and whether its root
# file imports every other file directly.
VENDORED = {
    # The Collatz core of smangano/numlogic at its CC0 commit.
    "Numlogic": {
        "header": "/-\nPorted from smangano/numlogic, file `lean/",
        "root_header": "/-\nRoot of the port of the Collatz core of smangano/numlogic at commit 3cbc766 (CC0 1.0).",
        "flat": True,
    },
    # One file of rwst/lean-code (CC0): the approximation lemma of Rozier and Terracol.
    "RT": {
        "header": "-- Ported to Lean v4.37.1 from rwst/lean-code at a58c1a4 (file RT/",
        "root_header": "-- Root of the port of one file of rwst/lean-code at commit a58c1a4 (CC0 1.0)",
        "flat": True,
    },
    # 15 files of rwst/lean-code (CC0; four of them Apache-2.0): Terras's density theorem.
    "Terras": {
        "header": "-- Ported to Lean v4.37.1 from rwst/lean-code at a58c1a4 (file C",
        "root_header": "-- Root of the port of 15 files of rwst/lean-code at commit a58c1a4 (CC0 1.0",
        "flat": True,
    },
    # hamsade-google/collatz-mcycles-lean (Apache-2.0).
    "CollatzMCycles": {
        "header": "-- Ported to Lean v4.37.1 from hamsade-google/collatz-mcycles-lean at 7938ce2 (file CollatzMCycles/",
        "root_header": "-- Ported to Lean v4.37.1 from hamsade-google/collatz-mcycles-lean at 7938ce2 (file CollatzMCycles.lean)",
        "flat": False,
    },
    # Six files of EvanOman/collatz-lean (MIT), pruned to the closure of its exponent-9 gap bound.
    "EvanOman": {
        "header": "-- Ported to Lean v4.37.1 from EvanOman/collatz-lean at 7817f37 (file Collatz/Theory/",
        "root_header": "-- Root of the port of EvanOman/collatz-lean at 7817f37 (see PORTING.txt).",
        "flat": True,
    },
    # The soundness part of the verified-range sieve of LeanPool/lean-pool (Apache-2.0; MIT
    # origin: visvirial/collatz-conjecture-lean). Each file keeps the upstream header, and the
    # port line follows it.
    "Sieve": {
        "header_re": SIEVE_PORTED,
        "root_header": "-- Root of the port of the verified-range sieve of LeanPool/lean-pool at commit 9e920d20",
        "flat": True,
    },
    # Its certificate: the files that the port generated with upstream's planner and emitter, and
    # one hand-ported file with the final theorems. The root imports only that file, and every
    # other file must be reached from it.
    "SieveFull": {
        "header_re": rf"(?:{re.escape(SIEVE_GENERATED)}|{SIEVE_PORTED}Certificate/VerifiedRange\.lean\))",
        "root_header": "-- Root of the certificate generated by the port of LeanPool/lean-pool at commit 9e920d20",
        "flat": False,
        "reachable": True,
    },
    # The second port from the same commit: the cycle-length bound and the coefficient stopping
    # time, with the parts of eight upstream files they need and upstream's two generated
    # certificates. Every file keeps its upstream header and carries the port line; the root
    # imports only the final file, and every other file must be reached from it.
    "SieveExt": {
        "header_re": SIEVE_PORTED,
        "root_header": "-- Root of the second port of LeanPool/lean-pool at commit 9e920d20",
        "flat": False,
        "reachable": True,
        "certificate": "SieveExt/Certificate/",
    },
}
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


# Commands that can change the meaning of what follows them without appearing in it. A list of
# statements needs none: every statement there spells out its own variables and names.
LIST_FORBIDDEN = [
    "variable", "variables", "set_option", "open", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "macro", "macro_rules", "syntax", "elab", "attribute", "local", "scoped",
    "include", "omit", "universe", "private", "protected", "instance", "deriving",
]
# Libraries that are built only on demand, never by the default build.
ON_DEMAND = ["Heavy", "Range", "Sieve", "SieveFull", "SieveExt", "CollatzMCycles", "EvanOman",
             "Matveev"]
# A library that is vendored without any change: its files are checked against a checksum list
# made from the upstream commit.
UNMODIFIED = {"Matveev": "Matveev/SHA256SUMS"}
# The only Markdown files the repository tracks. Notes, plans and reports stay out of it;
# `.gitignore` ignores every other `.md` file, and check 6 refuses one that is tracked anyway.
TRACKED_MD = ["README.md", "CONTRIBUTING.md", ".github/pull_request_template.md",
              "docs/RESEARCH_MAP.md"]


@lru_cache(maxsize=None)
def blank_comments(text: str) -> str:
    """Replace comments and string literals by spaces, keeping every offset and line break.
    Cached: the self-test checks many copies of the repository that share most files."""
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


FORBIDDEN_RE = re.compile(
    r"(?<![\w.])(" + "|".join(re.escape(word) for word in FORBIDDEN) + r")(?![\w])")


@lru_cache(maxsize=None)
def forbidden_words(text: str) -> tuple[tuple[int, str], ...]:
    """The words of FORBIDDEN outside comments and strings, as (line, word)."""
    stripped = blank_comments(text)
    return tuple((stripped.count("\n", 0, m.start()) + 1, m.group(1))
                 for m in FORBIDDEN_RE.finditer(stripped))


@lru_cache(maxsize=None)
def generated_lines_refused(text: str) -> tuple[int, ...]:
    """The lines of a generated file, after its header, that are not of a form in
    GENERATED_LINES."""
    lines = text.split("\n")
    skip = SIEVE_GENERATED.count("\n")
    return tuple(number for number, line in enumerate(lines[skip:], skip + 1)
                 if not GENERATED_LINES.fullmatch(line.strip(" ")))


@lru_cache(maxsize=None)
def certificate_lines_refused(text: str) -> tuple[int, ...]:
    """The lines of a file of `SieveExt/Certificate/`, after its header, that are not of a form
    in SIEVE_EXT_CERTIFICATE_LINES."""
    lines = text.split("\n")
    skip = 6  # the five lines of the upstream header and the port line
    return tuple(number for number, line in enumerate(lines[skip:], skip + 1)
                 if not SIEVE_EXT_CERTIFICATE_LINES.fullmatch(line.strip(" ")))


@lru_cache(maxsize=None)
def imports_within(text: str, library: str) -> tuple[str, ...]:
    """The modules of `library` that a file imports."""
    return tuple(re.findall(rf"(?m)^public import ({library}\.\S+)$", blank_comments(text)))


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


def check_challenge(files: dict[str, str], spec: dict, library_defs: list[str],
                    problems: list[str]) -> dict[str, list[str]] | None:
    """Checks 1 to 3 for one challenge file. Returns its theorem names by part."""
    name, config_name = spec["file"], spec["config"]
    text = files[name]
    code = blank_comments(text)

    # 1. The challenge file.
    if not re.search(r"(?m)^module$", code):
        problems.append(f"{name} is not a module")
    imports = re.findall(r"(?m)^\s*(?:public\s+|private\s+|meta\s+)*import\s+(\S+)", code)
    if not spec["imports"] and imports:
        problems.append(f"{name} imports something; it must import nothing")
    for imported in imports:
        allowed = any(imported == a or (a.endswith(".") and imported.startswith(a))
                      for a in spec["imports"])
        if spec["imports"] and not allowed:
            problems.append(f"{name} imports {imported}; it may import only "
                            f"{' and '.join(spec['imports'])}*")
    offsets = []
    for part in PARTS:
        marker = f"/-! ## {part} -/"
        if text.count(marker) != 1:
            problems.append(f"{name}: the heading '{marker}' must occur exactly once")
            return None
        offsets.append(text.index(marker))
    if offsets != sorted(offsets):
        problems.append(f"{name}: the parts are out of order")
        return None
    offsets.append(len(text))

    def part_of(offset: int) -> str | None:
        for i, part in enumerate(PARTS):
            if offsets[i] <= offset < offsets[i + 1]:
                return part
        return None

    by_part: dict[str, list[str]] = {part: [] for part in PARTS}
    for offset, theorem, body in blocks(code, "theorem"):
        part = part_of(offset)
        if part is None or part == "Definitions":
            problems.append(f"{name}: theorem {theorem} is outside the three theorem parts")
            continue
        by_part[part].append(theorem)
        if not re.search(r":=\s*by\s+sorry\s*$", body) or len(re.findall(r"\bsorry\b", body)) != 1:
            problems.append(f"{name}: theorem {theorem} must end in ':= by sorry'")
    for keyword in ("lemma", "axiom", "opaque", "instance", "abbrev", "example"):
        if blocks(code, keyword):
            problems.append(f"{name}: '{keyword}' declarations are not expected here")
    # 8. No command that changes the meaning of the statements after it.
    for word in LIST_FORBIDDEN:
        for m in re.finditer(rf"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?{word}\b", code):
            line = code.count("\n", 0, m.start()) + 1
            problems.append(f"{name}:{line}: '{word}' is not allowed in a list of statements")
    challenge_defs = blocks(code, "def")
    for offset, definition, _ in challenge_defs:
        if part_of(offset) != "Definitions":
            problems.append(f"{name}: def {definition} is outside the part 'Definitions'")
    if spec["open_required"] and not by_part["Open"]:
        problems.append(f"{name}: the part 'Open' is empty")

    # 2. The comparator configuration.
    try:
        config = json.loads(files[config_name])
    except json.JSONDecodeError as error:
        problems.append(f"{config_name} is not valid JSON: {error}")
        return by_part
    if config.get("challenge_module") != spec["module"]:
        problems.append(f"{config_name}: challenge_module must be '{spec['module']}'")
    if config.get("solution_module") != spec["solution"]:
        problems.append(f"{config_name}: solution_module must be '{spec['solution']}'")
    permitted = config.get("permitted_axioms")
    if not isinstance(permitted, list) or set(permitted) != STANDARD_AXIOMS or len(permitted) != 3:
        problems.append(f"{config_name}: permitted_axioms must be exactly the three standard axioms")
    if config.get("definition_names") not in ([], None):
        problems.append(f"{config_name}: definition_names must be empty")
    listed = config.get("theorem_names")
    proved = [f"{NAMESPACE}.{theorem}" for theorem in by_part["Proved here"]]
    if listed != proved:
        problems.append(
            f"{config_name}: theorem_names must be the theorems of 'Proved here' in {name}, "
            f"in order.\n    in {name}: {proved}\n    in {config_name}: {listed}"
        )

    # 3. The definitions are in the library with the same text.
    ours = [normalize(body) for _, _, body in challenge_defs]
    if name == "Challenge.lean":
        core = [normalize(body) for _, _, body in
                blocks(blank_comments(files["Collatz/Defs.lean"]), "def")]
        if ours != core:
            problems.append("The definitions of Challenge.lean and Collatz/Defs.lean differ")
    else:
        for (_, definition, _), body in zip(challenge_defs, ours):
            if body not in library_defs:
                problems.append(f"{name}: def {definition} is not defined with the same text "
                                "in the library")
    return by_part


def check(files: dict[str, str], tracked_md: list[str] | None) -> list[str]:
    """Return the list of problems. `files` maps repository paths to their text."""
    problems: list[str] = []
    library = {path: text for path, text in files.items()
               if any(path == f"{lib}.lean" or path.startswith(f"{lib}/") for lib in LIBRARIES)}
    vendored = {path: text for path, text in files.items()
                if any(path == f"{v}.lean" or path.startswith(f"{v}/") for v in VENDORED)}
    library_defs = [normalize(body) for text in library.values()
                    for _, _, body in blocks(blank_comments(text), "def")]

    proved: list[str] = []
    unproved: list[str] = []
    for spec in CHALLENGES:
        by_part = check_challenge(files, spec, library_defs, problems)
        if by_part is None:
            return problems
        proved += by_part["Proved here"]
        unproved += by_part["Known, not yet proved here"] + by_part["Open"]
    names = proved + unproved
    for name in sorted(set(names)):
        if names.count(name) > 1:
            problems.append(f"theorem {name} is stated more than once in the challenge files")

    # 4. The library.
    imported: set[str] = set()
    for lib in LIBRARIES:
        root = blank_comments(files[f"{lib}.lean"])
        imported |= set(re.findall(rf"(?m)^public import ({lib}\.\S+)$", root))
    for path, text in sorted(library.items()):
        if not text.startswith(HEADER):
            problems.append(f"{path}: the license header is missing or differs")
        stripped = blank_comments(text)
        if not re.search(r"(?m)^module$", stripped):
            problems.append(f"{path}: the file is not a module")
        for line, word in forbidden_words(text):
            problems.append(f"{path}:{line}: '{word}' is not allowed in the library")
        if "/" in path:
            module = path[: -len(".lean")].replace("/", ".")
            if module not in imported:
                problems.append(f"{path}: not imported by {path.split('/')[0]}.lean, "
                                "so it is never built")
    for module in sorted(imported):
        if module.replace(".", "/") + ".lean" not in library:
            problems.append(f"{module.split('.')[0]}.lean imports {module}, which has no file")

    # 5. Every proved theorem is declared exactly once in the library.
    declared: dict[str, int] = {}
    for text in library.values():
        for _, name, _ in blocks(blank_comments(text), "theorem"):
            declared[name] = declared.get(name, 0) + 1
    for name in proved:
        if declared.get(name, 0) != 1:
            problems.append(
                f"theorem {name} is in 'Proved here' and is declared {declared.get(name, 0)} "
                "times in the library (expected once)"
            )
    for name in unproved:
        if declared.get(name, 0):
            problems.append(
                f"theorem {name} is declared in the library but is not in 'Proved here': "
                "move it there and add it to the comparator file"
            )

    # 6. The README and the tracked documents.
    readme = files["README.md"]
    for name in names:
        if f"`{name}`" not in readme:
            problems.append(f"README.md does not mention the theorem `{name}`")
    if tracked_md is not None:
        extra = sorted(set(tracked_md) - set(TRACKED_MD))
        if extra:
            problems.append(f"tracked .md files outside the list TRACKED_MD: {extra}")
        missing = [path for path in TRACKED_MD if path not in tracked_md]
        if missing:
            problems.append(f"files of the list TRACKED_MD that are not tracked: {missing}")

    # 7. The vendored libraries.
    for name, rule in VENDORED.items():
        root_path = f"{name}.lean"
        vendored_root = blank_comments(files[root_path])
        vendored_imports = set(re.findall(rf"(?m)^public import ({name}\.\S+)$", vendored_root))
        for path, text in sorted(vendored.items()):
            if not (path == root_path or path.startswith(f"{name}/")):
                continue
            is_root = path == root_path
            if is_root or "header" in rule:
                has_header = text.startswith(rule["root_header"] if is_root else rule["header"])
            else:
                has_header = re.match(rule["header_re"], text) is not None
            if not has_header:
                problems.append(f"{path}: the provenance header is missing or differs")
            if not is_root and text.startswith(SIEVE_GENERATED):
                for line in generated_lines_refused(text):
                    problems.append(f"{path}:{line}: a line of a form that the generator does "
                                    "not write")
            if not is_root and "certificate" in rule and path.startswith(rule["certificate"]):
                # A certificate file: the header names its own upstream path, and every other
                # line is one that upstream's generator writes.
                head = re.match(SIEVE_EXT_CERTIFICATE, text)
                if head is None or head.group(1) != path[len(rule["certificate"]):]:
                    problems.append(f"{path}: the header of a certificate file is missing or "
                                    "names another file")
                else:
                    for line in certificate_lines_refused(text):
                        problems.append(f"{path}:{line}: a line of a form that the certificate "
                                        "generator does not write")
            stripped = blank_comments(text)
            if not re.search(r"(?m)^module$", stripped):
                problems.append(f"{path}: the file is not a module")
            for line, word in forbidden_words(text):
                problems.append(f"{path}:{line}: '{word}' is not allowed in the vendored library")
            if rule["flat"] and not is_root:
                module = path[: -len(".lean")].replace("/", ".")
                if module not in vendored_imports:
                    problems.append(f"{path}: not imported by {root_path}, so it is never built")
        for module in sorted(vendored_imports):
            if module.replace(".", "/") + ".lean" not in vendored:
                problems.append(f"{root_path} imports {module}, which has no file")
        if rule.get("reachable"):
            # Every file must be reached from the root through the imports of the library.
            reached, todo = set(), sorted(vendored_imports)
            while todo:
                module = todo.pop()
                path = module.replace(".", "/") + ".lean"
                if module in reached or path not in vendored:
                    continue
                reached.add(module)
                todo += imports_within(vendored[path], name)
            for path in sorted(vendored):
                module = path[: -len(".lean")].replace("/", ".")
                if path.startswith(f"{name}/") and module not in reached:
                    problems.append(f"{path}: not reached from {root_path}, so it is never built")

    # 7, continued. The library that is vendored unmodified.
    for name, sums_path in UNMODIFIED.items():
        recorded = {}
        for line in files[sums_path].splitlines():
            digest, _, path = line.partition("  ")
            recorded[path] = digest
        present = {path for path in files
                   if path.endswith(".lean") and (path == f"{name}.lean" or path.startswith(f"{name}/"))}
        for path in sorted(present - set(recorded)):
            problems.append(f"{path}: not in {sums_path}, so it is not an upstream file")
        for path in sorted(set(recorded) - present):
            problems.append(f"{path}: listed in {sums_path} but missing")
        for path in sorted(present & set(recorded)):
            if hashlib.sha256(files[path].encode("utf-8")).hexdigest() != recorded[path]:
                problems.append(f"{path}: differs from the upstream file ({sums_path})")
            for line, word in forbidden_words(files[path]):
                problems.append(f"{path}:{line}: '{word}' is not allowed in the vendored library")

    # 8, continued. Auto-bound implicit variables stay off for the package.
    if not re.search(r"(?m)^\[leanOptions\]\nautoImplicit = false$", files["lakefile.toml"]):
        problems.append("lakefile.toml: the package must set `autoImplicit = false` under "
                        "[leanOptions]")
    # The libraries built on demand stay out of the default build, which must stay quick.
    default = re.search(r"(?m)^defaultTargets = \[(.*)\]$", files["lakefile.toml"])
    targets = re.findall(r'"([^"]+)"', default.group(1)) if default else []
    for lib in ON_DEMAND:
        if lib in targets:
            problems.append(f"lakefile.toml: {lib} must not be a default target; it is built on "
                            "demand")

    return problems


# 9. Nothing personal and nothing secret in what is published. The patterns are written so that
# this file does not match them itself.
EMAIL_RE = re.compile(
    r"(?<![A-Za-z0-9._%+-])[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b")
# An address that a vendored file's own header carries, and that must be kept with it, goes here
# with the file that has it. There is none so far.
EMAIL_ALLOWED: dict[str, frozenset[str]] = {}
USER_PATH_RE = re.compile(r"(?:/home|/Users)/[A-Za-z0-9_.-]+/|\b[A-Za-z]:\\Users\\[^\\\s]+")
SECRET_RES = {
    "an access key id": re.compile(r"\bAKIA[0-9A-Z]{16}\b"),
    "a GitHub token": re.compile(r"\bgh[pousr]_[A-Za-z0-9]{30,}|\bgithub_pat_[A-Za-z0-9_]{30,}"),
    "a private key": re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
    "an API key or token": re.compile(
        r"\bsk-[A-Za-z0-9_-]{20,}|\bxox[baprs]-[A-Za-z0-9-]{10,}|\bhf_[A-Za-z0-9]{30,}"
        r"|\bAIza[0-9A-Za-z_-]{30,}"),
}


def published_text_problems(texts: dict[str, str]) -> list[str]:
    """The email addresses, home directory paths and key-like strings in `texts` (path to
    content), as problems. The matched text is not repeated in full."""
    problems = []
    for path in sorted(texts):
        text = texts[path]
        allowed = EMAIL_ALLOWED.get(path, frozenset())
        found = [(m.start(), "an email address") for m in EMAIL_RE.finditer(text)
                 if m.group(0) not in allowed]
        found += [(m.start(), "a path into a home directory") for m in USER_PATH_RE.finditer(text)]
        for what, pattern in SECRET_RES.items():
            found += [(m.start(), f"text with the form of {what}") for m in pattern.finditer(text)]
        for position, what in sorted(found)[:5]:
            line = text.count("\n", 0, position) + 1
            problems.append(f"{path}:{line}: {what} must not be published")
    return problems


def read_published() -> dict[str, str] | None:
    """Every text file that Git tracks or would add, or None outside a Git checkout."""
    try:
        out = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "-z", "--cached", "--others",
             "--exclude-standard"],
            check=True, capture_output=True, text=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    texts = {}
    for path in sorted(set(out.split("\0")) - {""}):
        full = ROOT / path
        if full.is_symlink() or not full.is_file():
            continue
        try:
            texts[path] = full.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue  # not text
    return texts


def read_repository() -> tuple[dict[str, str], list[str] | None]:
    paths = ["README.md", "lakefile.toml"]
    for name, sums_path in UNMODIFIED.items():
        paths += [sums_path, f"{name}.lean"]
        paths += sorted(str(p.relative_to(ROOT)) for p in (ROOT / name).rglob("*.lean"))
    for spec in CHALLENGES:
        paths += [spec["file"], spec["config"]]
    for lib in LIBRARIES:
        paths += [f"{lib}.lean"]
        paths += sorted(str(p.relative_to(ROOT)) for p in (ROOT / lib).rglob("*.lean"))
    for name in VENDORED:
        paths += [f"{name}.lean"]
        paths += sorted(str(p.relative_to(ROOT)) for p in (ROOT / name).rglob("*.lean"))
    files = {}
    for path in paths:
        with open(ROOT / path, encoding="utf-8", newline="") as handle:  # bytes as they are
            files[path] = handle.read()
    try:
        # Tracked, or untracked and not ignored: what `git add` would take.
        out = subprocess.run(
            ["git", "-C", str(ROOT), "ls-files", "-z", "--cached", "--others",
             "--exclude-standard", "--", "*.md"],
            check=True, capture_output=True, text=True,
        ).stdout
        tracked_md: list[str] | None = sorted(set(out.split("\0")) - {""})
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

    def mutate_with_checksum(path: str, old: str, new: str, sums_path: str) -> dict[str, str]:
        """`mutate`, with the checksum recorded for `path` in `sums_path` updated to match, so
        that only a check of the file's content can notice the change."""
        copy = mutate(path, old, new)
        before = hashlib.sha256(files[path].encode("utf-8")).hexdigest()
        after = hashlib.sha256(copy[path].encode("utf-8")).hexdigest()
        assert files[sums_path].count(before) == 1, f"self-test: {path} must be in {sums_path}"
        copy[sums_path] = files[sums_path].replace(before, after)
        return copy

    def drop_first(path: str) -> dict[str, str]:
        """The comparator file `path` without its first theorem name."""
        config = json.loads(files[path])
        config["theorem_names"] = config["theorem_names"][1:]
        return {**files, path: json.dumps(config, indent=2) + "\n"}

    first_proved = json.loads(files["comparator.json"])["theorem_names"][0]
    short = first_proved.split(".", 1)[1]
    faults = {
        "a proved theorem dropped from comparator.json": (
            drop_first("comparator.json"), "comparator.json"),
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
        "the second challenge file importing the library": (
            mutate("Challenge/Analytic.lean", "public import Challenge\n",
                   "public import Challenge\npublic import Collatz.LogGap\n"), "it may import only"),
        "a changed definition in the second challenge file": (
            mutate("Challenge/Analytic.lean", "c / (K : ℝ) ^ μ ≤ L * Real.log 2",
                   "c / (K : ℝ) ^ μ < L * Real.log 2"), "not defined with the same text"),
        "a proved theorem dropped from comparator-analytic.json": (
            drop_first("comparator-analytic.json"), "comparator-analytic.json"),
        "a proved theorem dropped from comparator-heavy.json": (
            drop_first("comparator-heavy.json"), "comparator-heavy.json"),
        "the third comparator file pointing at the default library": (
            mutate("comparator-heavy.json", '"solution_module": "Heavy"',
                   '"solution_module": "Collatz"'), "solution_module must be 'Heavy'"),
        "the third challenge file importing the dependency its proofs use": (
            mutate("Challenge/Heavy.lean", "public import Challenge.Analytic\n",
                   "public import Challenge.Analytic\npublic import Matveev.StatementCheck\n"),
            "it may import only"),
        "sorry in the heavy library": (
            mutate("Heavy/Matveev.lean", "theorem matveevConstant_pos : 0 < matveevConstant := by\n  unfold matveevConstant\n  positivity",
                   "theorem matveevConstant_pos : 0 < matveevConstant := by\n  sorry"),
            "'sorry' is not allowed"),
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
        "sorry in the vendored library": (
            mutate("Numlogic/CollatzUniversalReturn.lean", "theorem unrestricted_return_iff_collatz :",
                   "theorem planted : False := by sorry\n\ntheorem unrestricted_return_iff_collatz :"),
            "not allowed in the vendored library"),
        "a vendored file without its provenance header": (
            mutate("Numlogic/CollatzDescent.lean", "Ported from smangano/numlogic, file", "From a file"),
            "provenance header"),
        "a vendored file of the second library without its provenance line": (
            mutate("CollatzMCycles/SpecDefs.lean", "-- Ported to Lean v4.37.1 from", "-- From"),
            "provenance header"),
        "a file of the gap-bound port without its provenance line": (
            mutate("EvanOman/Collatz/Theory/ChebyshevAndSharpPade.lean",
                   "-- Ported to Lean v4.37.1 from", "-- From"), "provenance header"),
        "a file of the gap-bound port left out of EvanOman.lean": (
            mutate("EvanOman.lean",
                   "public import EvanOman.Collatz.Theory.ChebyshevAndSharpPade\n", ""),
            "not imported by EvanOman.lean"),
        "native_decide in the gap-bound port": (
            mutate("EvanOman/Collatz/Theory/ChebyshevAndSharpPade.lean", "\nend EvanOman",
                   "\ntheorem planted : 1 = 1 := by native_decide\n\nend EvanOman"),
            "'native_decide' is not allowed in the vendored library"),
        "the gap-bound port made a default target": (
            mutate("lakefile.toml", 'defaultTargets = ["Collatz", "Numlogic"]',
                   'defaultTargets = ["Collatz", "Numlogic", "EvanOman"]'),
            "EvanOman must not be a default target"),
        "a changed file in the library that is vendored unmodified": (
            mutate("Matveev/StatementCheck.lean", "theorem two_three", "theorem two_three'"),
            "differs from the upstream file"),
        "native_decide in that library, with its checksum updated to match": (
            mutate_with_checksum("Matveev/StatementCheck.lean", "theorem two_three",
                                 "example : True := by native_decide\n\ntheorem two_three",
                                 "Matveev/SHA256SUMS"),
            "Matveev/StatementCheck.lean:164: 'native_decide' is not allowed in the vendored "
            "library"),
        "a variable command in a list of statements": (
            mutate("Challenge.lean", "namespace Collatz\n", "namespace Collatz\n\nvariable (n : Nat)\n"),
            "'variable' is not allowed in a list of statements"),
        "an option changed in a list of statements": (
            mutate("Challenge/Analytic.lean", "namespace Collatz\n",
                   "namespace Collatz\n\nset_option autoImplicit true\n"),
            "'set_option' is not allowed in a list of statements"),
        "auto-bound implicit variables switched on for the package": (
            mutate("lakefile.toml", "[leanOptions]\nautoImplicit = false", "[leanOptions]\nautoImplicit = true"),
            "autoImplicit = false"),
        "a vendored file left out of Numlogic.lean": (
            mutate("Numlogic.lean", "public import Numlogic.CollatzWidthGrowth\n", ""),
            "not imported by Numlogic.lean"),
        "a proved theorem dropped from comparator-range.json": (
            drop_first("comparator-range.json"), "comparator-range.json"),
        "the fourth comparator file pointing at the default library": (
            mutate("comparator-range.json", '"solution_module": "Range"',
                   '"solution_module": "Collatz"'), "solution_module must be 'Range'"),
        "the fourth challenge file importing the certificate its proof uses": (
            mutate("Challenge/Range.lean", "public import Challenge\n",
                   "public import Challenge\npublic import SieveFull\n"), "it may import only"),
        "sorry in the range library": (
            mutate("Range/VerifiedRange.lean",
                   "theorem step_eq_leanPool_step : step = LeanPool.Collatz.step := rfl",
                   "theorem step_eq_leanPool_step : step = LeanPool.Collatz.step := by sorry"),
            "'sorry' is not allowed in the library"),
        "a file of the range library left out of Range.lean": (
            mutate("Range.lean", "public import Range.VerifiedRange\n", ""), "not imported by Range.lean"),
        "a hand-ported file of the sieve without its port line": (
            mutate("Sieve/Defs.lean", "-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20",
                   "-- From LeanPool/lean-pool at 9e920d20"), "provenance header"),
        "a file of the sieve left out of Sieve.lean": (
            mutate("Sieve.lean", "public import Sieve.Terras\n", ""), "not imported by Sieve.lean"),
        "a generated file without the generator's header": (
            mutate("SieveFull/Assemble00.lean", "-- Generated by the port", "-- Written by the port"),
            "provenance header"),
        "native_decide in the generated certificate": (
            mutate("SieveFull/Replay0001.lean",
                   "boundedSieve 434 1000 14 10 0 = true := by decide +kernel",
                   "boundedSieve 434 1000 14 10 0 = true := by native_decide"),
            "'native_decide' is not allowed in the vendored library"),
        "an option set in a generated file": (
            mutate("SieveFull/Replay0001.lean", "public section\n",
                   "public section\n\nset_option maxRecDepth 100000\n"),
            "a line of a form that the generator does not write"),
        "a definition in a generated file": (
            mutate("SieveFull/Replay0001.lean", "theorem class_10_0 :\n",
                   "def planted : Nat := 0\n\ntheorem class_10_0 :\n"),
            "a line of a form that the generator does not write"),
        "the certificate made a default target": (
            mutate("lakefile.toml", 'defaultTargets = ["Collatz", "Numlogic"]',
                   'defaultTargets = ["Collatz", "Numlogic", "Range"]'),
            "Range must not be a default target"),
        "a generated file that the root of the certificate does not reach": (
            mutate("SieveFull/Sieve.lean", "public import SieveFull.Assemble63\n", ""),
            "not reached from SieveFull.lean"),
        "a file of the second port without its port line": (
            mutate("SieveExt/CycleBound.lean",
                   "-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20",
                   "-- From LeanPool/lean-pool at 9e920d20"), "provenance header"),
        "a file of the second port that its root does not reach": (
            mutate("SieveExt/Certificate/Cycle.lean",
                   "public import SieveExt.Certificate.Cycle.Replay031\n", ""),
            "not reached from SieveExt.lean"),
        "a file of the second port's certificates with the header of another file": (
            mutate("SieveExt/Certificate/Cycle/Replay005.lean",
                   "(file LeanPool/Collatz/Certificate/Cycle/Replay005.lean)",
                   "(file LeanPool/Collatz/Certificate/Cycle/Replay006.lean)"),
            "the header of a certificate file is missing or names another file"),
        "native_decide in the second port's certificates": (
            mutate("SieveExt/Certificate/Cycle/Replay005.lean",
                   "= true := by decide +kernel", "= true := by native_decide"),
            "'native_decide' is not allowed in the vendored library"),
        "an option set in a file of the second port's certificates": (
            mutate("SieveExt/Certificate/Coefficient/Replay005.lean", "public section\n",
                   "public section\n\nset_option maxRecDepth 100000\n"),
            "a line of a form that the certificate generator does not write"),
        "a certificate shard of the second port for a weaker check": (
            mutate("SieveExt/Certificate/Coefficient/Replay005.lean",
                   "kallFrom (cstCheck 1000) 10240 2048", "kallFrom (cstCheck 999) 10240 2048"),
            "a line of a form that the certificate generator does not write"),
        "the second port made a default target": (
            mutate("lakefile.toml", 'defaultTargets = ["Collatz", "Numlogic"]',
                   'defaultTargets = ["Collatz", "Numlogic", "SieveExt"]'),
            "SieveExt must not be a default target"),
        "the translation of the second port left out of Range.lean": (
            mutate("Range.lean", "public import Range.Cycles\n", ""), "not imported by Range.lean"),
        "the fourth challenge file importing the second port": (
            mutate("Challenge/Range.lean", "public import Challenge\n",
                   "public import Challenge\npublic import SieveExt\n"), "it may import only"),
    }
    # Faults in the tracked Markdown files: each is the list of tracked files given to `check`.
    md_faults = {
        "a tracked .md file outside the list": (
            TRACKED_MD + ["docs/PLAN.md"], "outside the list TRACKED_MD"),
        "a file of the list that is not tracked": (
            [path for path in TRACKED_MD if path != "docs/RESEARCH_MAP.md"],
            "not tracked: ['docs/RESEARCH_MAP.md']"),
    }
    failures = []
    if check(files, TRACKED_MD):
        failures.append("self-test: the unmodified repository does not pass")
    for label, (mutant, expected) in faults.items():
        report = check(mutant, TRACKED_MD)
        if not any(expected in problem for problem in report):
            failures.append(f"self-test: not caught: {label}")
    for label, (tracked, expected) in md_faults.items():
        if not any(expected in problem for problem in check(files, tracked)):
            failures.append(f"self-test: not caught: {label}")
    word_in_comment = mutate("Collatz/Basic.lean", "Core Lean only.", "Core Lean only, no sorry.")
    if check(word_in_comment, TRACKED_MD):
        failures.append("self-test: a forbidden word inside a comment was reported")
    at = "@"
    text_faults = {
        "an email address in the README": "Write to someone" + at + "example.org for details.",
        "a home directory path in the README": "See /ho" + "me/someone/notes.txt.",
        "a Windows user path in the README": "See C:" + chr(92) + "Users" + chr(92) + "someone.",
        "a token in the README": "token: gh" + "p_" + "a" * 36,
        "a private key in the README": "-----BEGIN RSA PRIVATE" + " KEY-----",
    }
    clean = {"README.md": files["README.md"]}
    if published_text_problems(clean):
        failures.append("self-test: the README is reported by the check of published text")
    for label, planted in text_faults.items():
        if not published_text_problems({"README.md": files["README.md"] + "\n" + planted + "\n"}):
            failures.append(f"self-test: not caught: {label}")
    return failures, len(faults) + len(md_faults) + len(text_faults)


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
    published = read_published()
    if published is not None:
        problems += published_text_problems(published)
    for problem in problems:
        print("PROBLEM:", problem)
    if not problems:
        stated = sum(len(blocks(blank_comments(files[spec["file"]]), "theorem"))
                     for spec in CHALLENGES)
        proved = sum(len(json.loads(files[spec["config"]])["theorem_names"])
                     for spec in CHALLENGES)
        print(f"ok: {stated} statements in {len(CHALLENGES)} challenge files, "
              f"{proved} of them proved")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
