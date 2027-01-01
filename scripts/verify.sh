#!/usr/bin/env bash
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Every check of this repository in one command, on your own machine.
#
#   scripts/verify.sh           everything: repository checks, build, lake comparator --paranoid,
#                               lake check (several minutes)
#   scripts/verify.sh --quick   repository checks and build only (under a minute once built)
#   scripts/verify.sh --heavy   everything, and then the `Heavy` library: its build (the first
#                               one compiles the vendored Matveev library, a quarter of an hour
#                               on a large machine) and its comparator check
#   scripts/verify.sh --range   everything, and then the fourth list: the `Range` library's build
#                               (the first one compiles the vendored certificate, about 1.3
#                               processor-hours: 20 to 40 minutes with four jobs) and its
#                               comparator check with every bundled checker (the range alone took
#                               5.2 hours in one measured run; the whole list takes longer). Run
#                               it overnight. The build
#                               runs at most four jobs at once, fewer if memory is short (each
#                               job takes up to 3.3 GB); RANGE_JOBS=n sets the number.
#
# The two lake checkers build inside a bubblewrap sandbox, so the full run needs Linux with
# `bwrap` installed and unprivileged user namespaces allowed.
#
# A successful full run appends one line to verify.log (git-ignored): the date, the commit, and
# whether the working tree had uncommitted changes.

set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
heavy=0
range=0
case "${1:-}" in
  "") ;;
  --quick) quick=1 ;;
  --heavy) heavy=1 ;;
  --range) range=1 ;;
  *) echo "usage: scripts/verify.sh [--quick | --heavy | --range]" >&2; exit 2 ;;
esac

step() { printf '\n== %s\n' "$1"; }

step "Repository checks: the checks catch planted faults"
python3 scripts/check_ladder.py --self-test

step "Repository checks"
python3 scripts/check_ladder.py

step "lake build (fails on any warning, so on any sorry)"
lake build --wfail

step "The challenge files compile (every theorem in them ends in sorry by design)"
lake build Challenge Challenge.Analytic Challenge.Heavy Challenge.Range > /dev/null
echo "ok"

step "Trap check: the scanner finds the traps planted in its fixture"
python3 scripts/check_traps.py --self-test

step "Trap check: every silent default value in the statements is answered, every property has a witness"
python3 scripts/check_traps.py

if [ "$quick" -eq 1 ]; then
  printf '\nQuick checks passed. Run without --quick for the verdict.\n'
  exit 0
fi

if ! command -v bwrap > /dev/null; then
  echo "bwrap (bubblewrap) is not installed; lake comparator and lake check need it." >&2
  exit 2
fi

step "lake comparator --paranoid: statements match, permitted axioms only, every bundled kernel"
lake comparator --paranoid

step "lake comparator --paranoid, the second list of statements (Challenge/Analytic.lean)"
lake comparator --paranoid --config comparator-analytic.json

step "lake check: the whole library, axioms and kernel"
lake check

what=verified
if [ "$heavy" -eq 1 ]; then
  # The vendored Matveev library is built as it is upstream and may print warnings of its own,
  # so this build does not use --wfail. Warnings and errors that name one of our files fail it.
  step "lake build Heavy (our own files must be free of warnings)"
  log=$(mktemp)
  lake build Heavy > "$log" 2>&1 || { tail -n 30 "$log"; rm -f "$log"; exit 1; }
  if grep -nE '^(warning|error): (Heavy|Collatz|Numlogic|Challenge)[/.]' "$log"; then
    rm -f "$log"
    echo "the heavy build has warnings in our own files" >&2
    exit 1
  fi
  rm -f "$log"
  echo "ok"

  step "Trap check, with the witnesses that are theorems of the Heavy library"
  python3 scripts/check_traps.py --heavy

  step "lake comparator --paranoid, the third list of statements (Challenge/Heavy.lean)"
  lake comparator --paranoid --config comparator-heavy.json
  what="verified, heavy included"
fi

if [ "$range" -eq 1 ]; then
  # Lake runs as many jobs as Lean's thread pool has threads. Each job of the certificate takes
  # up to 3.3 GB, so the number is at most 4 and at most one per 4 GB of available memory.
  jobs="${RANGE_JOBS:-}"
  if [ -z "$jobs" ]; then
    available_kb=$(awk '/^MemAvailable:/ { print $2 }' /proc/meminfo)
    jobs=$(( available_kb / (4 * 1024 * 1024) ))
    cpus=$(nproc)
    [ "$jobs" -gt 4 ] && jobs=4
    [ "$jobs" -gt "$cpus" ] && jobs=$cpus
    [ "$jobs" -lt 1 ] && jobs=1
  fi
  step "lake build Range, $jobs jobs at once (the first build compiles the certificate: about 1.3 processor-hours)"
  LEAN_NUM_THREADS="$jobs" lake build --wfail Range
  echo "ok"

  step "lake comparator --paranoid, the fourth list of statements (Challenge/Range.lean; several hours)"
  lake comparator --paranoid --config comparator-range.json
  what="verified, range included"
fi

commit=$(git rev-parse --short HEAD 2> /dev/null || echo "no-git")
state=clean
if [ "$commit" != "no-git" ] && [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  state="with uncommitted changes"
fi
printf '%s  %s  %s  %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$commit" "$state" "$what" >> verify.log
printf '\nAll checks passed at %s (%s).\n' "$commit" "$state"
