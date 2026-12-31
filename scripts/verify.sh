#!/usr/bin/env bash
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Every check of this repository in one command, on your own machine.
#
#   scripts/verify.sh           everything: repository checks, build, lake comparator --paranoid,
#                               lake check (several minutes)
#   scripts/verify.sh --quick   repository checks and build only (under a minute once built)
#
# The two lake checkers build inside a bubblewrap sandbox, so the full run needs Linux with
# `bwrap` installed and unprivileged user namespaces allowed.
#
# A successful full run appends one line to verify.log (git-ignored): the date, the commit, and
# whether the working tree had uncommitted changes.

set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
case "${1:-}" in
  "") ;;
  --quick) quick=1 ;;
  *) echo "usage: scripts/verify.sh [--quick]" >&2; exit 2 ;;
esac

step() { printf '\n== %s\n' "$1"; }

step "Repository checks: the checks catch planted faults"
python3 scripts/check_ladder.py --self-test

step "Repository checks"
python3 scripts/check_ladder.py

step "lake build (fails on any warning, so on any sorry)"
lake build --wfail

step "The challenge files compile (every theorem in them ends in sorry by design)"
lake build Challenge Challenge.Analytic > /dev/null
echo "ok"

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

commit=$(git rev-parse --short HEAD 2> /dev/null || echo "no-git")
state=clean
if [ "$commit" != "no-git" ] && [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  state="with uncommitted changes"
fi
printf '%s  %s  %s  verified\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$commit" "$state" >> verify.log
printf '\nAll checks passed at %s (%s).\n' "$commit" "$state"
