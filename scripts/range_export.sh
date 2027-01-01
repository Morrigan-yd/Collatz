#!/usr/bin/env bash
# Copyright (c) 2027 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Print the SHA-256 of the two exports that a comparator check of one list of statements works
# from: the export of the solution module (the dependency closure of the list's theorems, which
# is what the kernels check) and the export of the challenge module (the statements).
#
#   scripts/range_export.sh                          the fourth list (comparator-range.json)
#   scripts/range_export.sh comparator-heavy.json    another list
#
# What it is for. Checking the fourth list with every bundled checker takes hours. If a later
# commit leaves the solution export byte-identical, the checkers would be given the same proofs
# again, so that commit needs no new run for the proof side. The challenge export must be
# compared too, and differently: it changes whenever a line of the list file moves, even if
# only a comment was edited, because Lean records the source position of each `sorry` inside
# the term. So an identical solution hash together with a challenge export that differs only in
# those position numbers means that nothing the checkers decide on has changed; any other
# difference means that the list must be checked again. The hashes compare runs of this script
# with each other (same toolchain, same arguments); they are not a verdict by themselves.
#
# Needs the list's libraries built first (for the fourth list: `lake build Range
# Challenge.Range`, see scripts/verify.sh --range). With KEEP=dir the two exports are also
# copied to that directory, for a line-by-line comparison with `diff`.
#
# The arguments given to `leanexport` follow Lake's comparator (Lake/CLI/Check.lean): the
# quotient primitives, the list's theorems and definitions, the permitted axioms, and the
# primitives of the kernel's built-in arithmetic and strings.

set -euo pipefail
cd "$(dirname "$0")/.."

cfg="${1:-comparator-range.json}"
if [ ! -f "$cfg" ]; then
  echo "usage: scripts/range_export.sh [comparator configuration file]" >&2
  exit 2
fi

field() {
  python3 -I -c "import json,sys;v=json.load(open(sys.argv[1]))[sys.argv[2]];print(v if isinstance(v,str) else ' '.join(v))" "$cfg" "$1"
}
solution=$(field solution_module)
challenge=$(field challenge_module)
names="$(field theorem_names) $(field definition_names)"
axioms=$(field permitted_axioms)
prims="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# shellcheck disable=SC2086
lake env leanexport "$solution" -- Quot Quot.mk Quot.lift Quot.ind $names $axioms $prims > "$tmp/solution.ndjson"
# shellcheck disable=SC2086
lake env leanexport "$challenge" -- Quot Quot.mk Quot.lift Quot.ind $names $axioms $prims > "$tmp/challenge.ndjson"

echo "commit     $(git rev-parse --short HEAD 2>/dev/null || echo unknown)$(git diff --quiet HEAD 2>/dev/null || echo ' (with local changes)')"
echo "toolchain  $(cat lean-toolchain)"
echo "solution   $(sha256sum < "$tmp/solution.ndjson" | cut -d' ' -f1)  $solution"
echo "challenge  $(sha256sum < "$tmp/challenge.ndjson" | cut -d' ' -f1)  $challenge"

if [ -n "${KEEP:-}" ]; then
  mkdir -p "$KEEP"
  cp "$tmp/solution.ndjson" "$tmp/challenge.ndjson" "$KEEP/"
  echo "exports kept in $KEEP"
fi
