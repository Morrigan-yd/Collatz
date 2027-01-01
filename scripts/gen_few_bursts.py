#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate `Heavy/FewBurstsRuns.lean`: the kernel runs behind the classification of the
paradoxical sequences with at most R bursts. The file in the repository is the one for R = 5,
behind `isParadoxical_and_shortBursts_le_five_iff`.

The functions below mirror the definitions of `Heavy/FewBurstsCheck.lean` (`certOk`, `certRun`,
`tailOk`, `tailRange`, `census`, `censusRange`), which take R and the numbers that depend on it
as parameters. For one R the script computes those numbers:

* A = 5^R, E = 5 chainW(R) and R1 = R + 1, the constants of the certificates;
* J0, the least length from which `poly_lt_of` excludes every length: 4 J0^10 < 2^s and
  s (2R+1) 8^R <= J0 A, with s = floor(J0 A / ((2R+1) 8^R)); and its step k, c (the largest
  k <= J0 / 2 with 10 (2R+1) 8^R = k c and c <= A);
* M1, the least bound with every certificate true for the lengths 1 to J0 - 1 and 3 R1 < 2 M1,
  so that every least term is at most M1 - 2;
* tb, the largest term that the trajectory of a least term 3 <= m <= M1 - 2 reaches before it
  first falls below m or an (R+1)-th burst begins (the first term of that burst included);
* the census of the starts 3 to tb, split into runs of about CENSUS_STEPS steps.

It checks, in exact integers, that every run will succeed; Lean's kernel checks every run
itself, so a mistake here makes the build fail and cannot make it pass. The output depends on
nothing but R and this file.

Usage: python3 scripts/gen_few_bursts.py R Heavy/FewBurstsRuns.lean   (R = 5 in the repository)
"""
import sys

R = int(sys.argv[1])
OUT = sys.argv[2]
assert 3 <= R <= 5, "R = 6 is out of reach of this route (least terms up to 6,850 at j = 485)"

# One of the independent checkers that `lake comparator --paranoid` runs (lean4lean) gives up on
# a single declaration after a fixed amount of work. A census run of about 25,000 steps passed
# it in 3 seconds; the runs are kept at about half of that, as Lean's kernel costs about 90 µs
# per step. A certificate run covers CERT_RUN lengths (one step each, on numbers of up to j bits).
CENSUS_STEPS = 12500
CERT_RUN = 4096
TAIL_FUEL = 32
CENSUS_FUEL = 48
LISTED = {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8)}


def chainW(b):
    return 0 if b == 0 else 8 ** (b - 1) + 5 * chainW(b - 1)


R1 = R + 1
A = 5 ** R
E = 5 * chainW(R)
EL = (2 * R + 1) * 8 ** R   # the exponent of `isParadoxical_length_of_shortBursts_le`
assert 3 * chainW(R) == 8 ** R - 5 ** R


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def sub(a, b):
    return a - b if a > b else 0


# The length bound: the least J0 with the root base case of `poly_lt_of`, and its step.
J0 = 1
while not 4 * J0 ** 10 < 2 ** ((J0 * A) // EL):
    J0 += 1
S = (J0 * A) // EL
assert 4 * J0 ** 10 < 2 ** S and S * EL <= J0 * A
K, C = max((k, 10 * EL // k) for k in range(1, J0 // 2 + 1)
           if (10 * EL) % k == 0 and (10 * EL) // k <= A)
assert 2 * K <= J0 and 10 * EL == K * C and C <= A


# The certificates, as `certRun` walks them: the least M1 that makes every one true.
def certificates():
    p2, p3, q = 1, 1, 0
    for j in range(1, J0):
        p2 *= 2
        while 3 * p3 < p2:
            p3 *= 3
            q += 1
        assert p3 < p2 <= 3 * p3
        yield j, q, p2, p3


M1 = (3 * R1) // 2 + 1
second = []
for j, q, p2, p3 in certificates():
    d = sub(p2, p3)
    if not R1 * p2 < 2 ** ((A * q) // E) * d:
        second.append(j)
        M1 = max(M1, (R1 * p2) // d + 1)
assert 3 * R1 < 2 * M1
for j, q, p2, p3 in certificates():
    d = sub(p2, p3)
    assert R1 * p2 < 2 ** ((A * q) // E) * d or R1 * p2 < M1 * d, j
cert_runs = []   # (first length, number of lengths, q* of the first length)
for j, q, p2, p3 in certificates():
    if (j - 1) % CERT_RUN == 0:
        cert_runs.append((j, min(CERT_RUN, J0 - j), q))
MMAX = M1 - 2    # the largest least term left


# The tail, as `tailOk R m tb fuel m 0 0` walks it: the largest term looked at and the steps.
def tail_walk(m, tb):
    y, b, l, fuel, peak, k = m, 0, 0, TAIL_FUEL, 0, 0
    while fuel > 0:
        k += 1
        if y < m:
            return peak, k
        if y > tb:
            return None
        peak = max(peak, y)
        b2 = b + (y % 2) * (1 - l)
        if R < b2:
            return peak, k
        fuel -= 1
        b, l, y = b2, y % 2, T(y)
    return None


TB = max(tail_walk(m, 10 ** 30)[0] for m in range(3, MMAX + 1))
tail_terms = 0
for m in range(3, MMAX + 1):
    walk = tail_walk(m, TB)
    assert walk is not None, m
    tail_terms += walk[1]


# The census, as `census R listed n fuel 0 n 1 1 0 0` walks it: the number of steps, or None if
# it fails.
def census_steps(n, fuel):
    j, x, p3, p2, b, l, k = 0, n, 1, 1, 0, 0, 0
    while fuel > 0:
        k += 1
        if n <= x and p3 < p2 and (n, j) not in LISTED:
            return None
        b2 = b + (x % 2) * (1 - l)
        if x <= 2 or b2 > R:
            return k
        fuel -= 1
        p3 = p3 if x % 2 == 0 else 3 * p3
        p2, l, b, x, j = 2 * p2, x % 2, b2, T(x), j + 1
    return None


runs, lo, acc, total = [], 3, 0, 0
for n in range(3, TB + 1):
    k = census_steps(n, CENSUS_FUEL)
    assert k is not None, n
    acc += k
    if acc >= CENSUS_STEPS or n == TB:
        runs.append((lo, n - lo + 1, acc))
        total += acc
        lo, acc = n + 1, 0
sys.stderr.write(
    "R = %d: J0 = %d (s = %d, k = %d, c = %d); certificates: %d lengths in %d runs, %d need the "
    "second disjunct (the largest %d), M1 = %d; tail: least terms 3 to %d, %d steps, tb = %d; "
    "census: %d steps in %d runs (largest %d)\n"
    % (R, J0, S, K, C, J0 - 1, len(cert_runs), len(second), max(second), M1, MMAX, tail_terms,
       TB, total, len(runs), max(s for _, _, s in runs)))

WORDS = {3: "three", 4: "four", 5: "five"}


def num(x):
    return '{:,}'.format(x)


out = ['''/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsCheck

/-!
# Paradoxical sequences with at most %s bursts: the computations

The kernel runs of `Heavy/FewBurstsCheck.lean` for `R = %d`, with `R1 = %d`, `A = 5 ^ %d = %s`
and `E = 5 * chainW %d = %s`:

* `poly_lt`: every length from %s on is excluded (base case `4 * %s ^ 10 < 2 ^ %d`);
* `certRun_0` … `certRun_%d`: the certificates of the lengths 1 to %s; %d lengths need the
  bound `M1 = %d` on the least term, the largest of them %d;
* `tailRange_0`: the trajectories of the least terms 3 to %d until they first fall below
  themselves or a burst beyond the %s begins, %s steps, every term at most %s;
* `censusRange_0` … `censusRange_%d`: the census of the starts 3 to %s, %s steps in
  all, in runs of about %s steps.

This file is generated by `scripts/gen_few_bursts.py %d Heavy/FewBurstsRuns.lean`, which mirrors
the definitions of `Heavy/FewBurstsCheck.lean`; the kernel checks every run, so the script need
not be trusted.
-/

@[expose] public section

namespace Collatz

namespace FewBursts
''' % (WORDS[R], R, R1, R, num(A), R, num(E), num(J0), J0, S, len(cert_runs) - 1, num(J0 - 1),
       len(second), M1, max(second), MMAX, {3: "third", 4: "fourth", 5: "fifth"}[R],
       num(tail_terms), num(TB), len(runs) - 1, num(TB), num(total), num(CENSUS_STEPS), R)]

out.append('''/-- `(4 * j ^ 10) ^ ((2 * %d + 1) * 8 ^ %d) < 2 ^ (j * 5 ^ %d)` from `j = %d` on. -/
theorem poly_lt : ∀ j, %d ≤ j → (4 * j ^ 10) ^ ((2 * %d + 1) * 8 ^ %d) < 2 ^ (j * 5 ^ %d) :=
  poly_lt_of (s := %d) (k := %d) (c := %d) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
''' % (R, R, R, J0, J0, R, R, R, S, K, C))
for i, (j, f, q) in enumerate(cert_runs):
    out.append("theorem certRun_%d : certRun %d %d %d %d %d %d (2 ^ %d) (3 ^ %d) = true := by\n"
               "  decide +kernel\n" % (i, R1, A, E, M1, f, q, j, q))
lines = ['''/-- Every length from 1 to %s has its certificate. -/
theorem cert_all (j : ℕ) (h1 : 1 ≤ j) (h2 : j < %d) :
    ∃ qs, 3 ^ qs < 2 ^ j ∧ 2 ^ j ≤ 3 ^ (qs + 1) ∧
      certOk %d %d %d %d qs (2 ^ j) (3 ^ qs) = true := by'''
         % (num(J0 - 1), J0, R1, A, E, M1)]
for i, (j, f, q) in enumerate(cert_runs):
    if i + 1 < len(cert_runs):
        lines.append("  rcases Nat.lt_or_ge j %d with h | h" % (j + f))
        lines.append("  · exact certRun_sound _ _ _ certRun_%d j (by omega) (by omega)" % i)
    else:
        lines.append("  exact certRun_sound _ _ _ certRun_%d j (by omega) (by omega)" % i)
out.append("\n".join(lines) + "\n")
out.append("theorem tailRange_0 : tailRange %d %d %d 3 %d = true := by\n  decide +kernel\n"
           % (R, TB, TAIL_FUEL, MMAX - 2))
out.append('''/-- A paradoxical sequence with at most %s bursts starts at most at %s. -/
theorem start_le {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ %d) : n ≤ %d :=
  start_le_of_data (R := %d) (R1 := %d) (A := %d) (E := %d) (M1 := %d) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) poly_lt cert_all
    (fun m s h3 hm => tailRange_sound _ tailRange_0 m s h3 (by omega)) hp h
''' % (WORDS[R], num(TB), R, TB, R, R1, A, E, M1))
for i, (lo, c, steps) in enumerate(runs):
    out.append("theorem censusRange_%d : censusRange %d listed %d %d %d = true := by\n"
               "  decide +kernel\n" % (i, R, CENSUS_FUEL, lo, c))
chain = "census_nil %d listed %d" % (R, TB + 1)
for i in reversed(range(len(runs))):
    chain = "census_cons censusRange_%d\n    (%s)" % (i, chain)
out.append('''/-- The census covers every start from 3 to %s. -/
theorem census_all : Census %d listed 3 %d :=
  %s
''' % (num(TB), R, TB + 1, chain))
out.append('''/-- A paradoxical sequence with at most %s bursts is one of `listed`. -/
theorem listed_of_shortBursts_le {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ %d) :
    listed n j = true :=
  census_all n j (by have := hp.1; omega) (by have := start_le hp h; omega) hp h
''' % (WORDS[R], R))
out.append("end FewBursts\n\nend Collatz\n")
open(OUT, "w").write("\n".join(out))
