#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate `Heavy/FewBurstsRuns.lean`: the kernel runs behind the classification of the
paradoxical sequences with at most R bursts. The file in the repository is the one for R = 7,
behind `isParadoxical_and_shortBursts_le_seven_iff`.

The functions below mirror the definitions of `Heavy/FewBurstsCheck.lean` (`certOk`, `certRun`,
`tailOk`, `tailRange`, `census`, `censusRange`), of `Heavy/FewBurstsSearch.lean` (`lg`,
`budgetCut`, `rangeOk`) and of `Heavy/FewBurstsSearch7.lean` (`oddPart`, `greedyG`, `greedy0`,
`reachOk`, `bandCut`, the cells, `closes`, `cellBody`, `node7`, `search7`), which take R and the
numbers that depend on it as parameters. For one R the script computes those numbers:

* A = 5^R, E = 5 chainW(R) and R1 = R + 1, the constants of the certificates;
* J0, the least length from which `poly_lt_of` excludes every length: 4 J0^10 < 2^s and
  s (2R+1) 8^R <= J0 A, with s = floor(J0 A / ((2R+1) 8^R)); and its step k, c (the largest
  k <= J0 / 2 with 10 (2R+1) 8^R = k c and c <= A);
* with the bound M1 = M2 + 2 on the least term (M2 = 637), the lengths that the certificate
  `certOk` leaves; for each of them, the search over runs (`search7`, with K = 16 single values
  and LB = 6 bands) on the least terms max(M1 - 1, 2^floor(A q / E) - 1) to
  floor(R1 2^j / (2^j - 3^q)) - 1, split into declarations of at most NODE_BUDGET search nodes by
  a prefix of the branches: a subtree checked in a declaration of its own is in the `skip` list
  of the one above it;
* tb, the largest term that the trajectory of a least term 3 <= m <= M2 reaches before it
  first falls below m or an (R+1)-th burst begins (the first term of that burst included), and
  the least tail fuel that suffices;
* the census of the starts 3 to tb, split into runs of about CENSUS_STEPS steps, against the
  list of the paradoxical sequences with at most R bursts (LISTED), with the least census fuel
  that suffices.

It checks, in exact integers, that every run will succeed; Lean's kernel checks every run
itself, so a mistake here makes the build fail and cannot make it pass. The output depends on
nothing but R and this file.

Usage: python3 scripts/gen_few_bursts.py R Heavy/FewBurstsRuns.lean   (R = 7 in the repository,
which `Heavy/FewBursts.lean` needs; R = 5 and 6 give the runs of those forms alone, against
`listed` and `listedSix`)
"""
import sys

R = int(sys.argv[1])
OUT = sys.argv[2]
assert 5 <= R <= 7, "R = 8: the search leaves least terms standing at j = 485"

# One of the independent checkers that `lake comparator --paranoid` runs (lean4lean) gives up on
# a single declaration after a fixed amount of work. A census run of about 25,000 steps passed
# it in 3 seconds; the runs are kept at about half of that, as Lean's kernel costs about 90 µs
# per step. A certificate run covers at most CERT_RUN lengths (one step each, on numbers of up to
# j bits). A search declaration visits at most NODE_BUDGET nodes: a node of `node7` costs about
# 5.6 ms on lean4lean (1,303 nodes in one declaration took 7.3 seconds), so 400 nodes keep a
# declaration near the 2 seconds of a census run.
CENSUS_STEPS = 12500
CERT_RUN = 4096
NODE_BUDGET = 400
CELL_FUEL = 1100
K_SINGLE = 16
LB = 6
M2 = 637
M1 = M2 + 2
J27_SEVEN = [164, 165, 166, 231, 248, 328, 330, 332, 347, 376, 390, 391, 436, 437, 442, 582, 584,
             586, 587, 588, 656, 660, 661, 664, 872, 874, 881, 884, 885]
LISTED = {
    5: {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8)},
    6: {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8), (432, 27), (440, 27), (864, 27), (880, 27)},
    7: {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8), (432, 27), (440, 27), (864, 27), (880, 27)}
    | {(n, 27) for n in J27_SEVEN},
}[R]
LISTED_NAME = {5: "listed", 6: "listedSix", 7: "listedSeven"}[R]
S27 = sorted(n for n, j in LISTED if j == 27)


def chainW(b):
    return 0 if b == 0 else 8 ** (b - 1) + 5 * chainW(b - 1)


R1 = R + 1
A = 5 ** R
E = 5 * chainW(R)
EL = (2 * R + 1) * 8 ** R   # the exponent of `isParadoxical_length_of_shortBursts_le`
assert 3 * chainW(R) == 8 ** R - 5 ** R
assert 3 * R1 < 2 * M1


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def sub(a, b):
    return a - b if a > b else 0


# The length bound: the least J0 with the root base case of `poly_lt_of`, and its step.
J0 = 1
while not 4 * J0 ** 10 < 2 ** ((J0 * A) // EL):
    J0 += 1
S_BASE = (J0 * A) // EL
assert 4 * J0 ** 10 < 2 ** S_BASE and S_BASE * EL <= J0 * A
K, C = max((k, 10 * EL // k) for k in range(1, J0 // 2 + 1)
           if (10 * EL) % k == 0 and (10 * EL) // k <= A)
assert 2 * K <= J0 and 10 * EL == K * C and C <= A


def certificates():
    p2, p3, q = 1, 1, 0
    for j in range(1, J0):
        p2 *= 2
        while 3 * p3 < p2:
            p3 *= 3
            q += 1
        assert p3 < p2 <= 3 * p3
        yield j, q, p2, p3


def cert_ok(q, p2, p3):
    d = sub(p2, p3)
    return R1 * p2 < 2 ** ((A * q) // E) * d or R1 * p2 < M1 * d


# ---------------------------------------------------------------------------------------------
# The search, as `Heavy/FewBurstsSearch.lean` has it.

def lg_go(k, x, acc):
    while k > 0:
        k -= 1
        if (x >> (acc + 2 ** k)) != 0:
            acc += 2 ** k
    return acc


def lg(x):
    return lg_go(10, x, 0) if (x >> 1024) == 0 else x


assert all(lg(x) == x.bit_length() - 1 for x in [1, 2, 3, 770, 1024, 2 ** 300 + 5])


def odd_part(t):
    while t % 2 == 0 and t > 0:
        t >>= 1
    return t


def greedy_g(r, B, p):
    s = 0
    for _ in range(r):
        if B < 2:
            return s
        a = lg(B)
        s += a
        B = (3 ** a * B) >> a if p == 1 else (3 ** a * B + 2 ** a) >> (a + 1)
        p = max(p - 1, 0)
    return s


def greedy0(u, B):
    s = 0
    for _ in range(u):
        if B < 2:
            return s
        a = lg(B)
        s += a
        B = (3 ** a * B) >> a
    return s


def reach_ok(r, hi, Q, wl):
    return Q <= greedy_g(r, hi, 0) or (wl and any(Q <= greedy_g(r, hi, p) for p in range(1, r)))


def band_cut(P2, X, N, mu, Q, r, hi):
    for i in range(LB):
        L = lg(mu + 1) + i
        bh = 2 ** (L + 1)
        M = max(hi, (3 ** L * (bh - 1)) >> L)
        if not any(Q <= (r - u) * L + greedy0(u, M) and
                   P2 * X * mu ** (r - u) * (bh - 1) ** u < N * 3 ** Q * (mu + 1) ** (r - u) * bh ** u
                   for u in range(r + 1)):
            return True
    return False


def budget_cut(q, P2, mu, k, S, X, N):
    r = R - k
    aa = (q - S + r - 1) // r
    Bb = max(mu + 1, 2 ** aa)
    return N * 3 ** (q - S) * (mu + 1) ** (r - 1) * Bb < P2 * X * mu ** (r - 1) * (Bb - 1)


def cells(a, lo, hi, odd, th):
    """`cellsDo`: the cells (c, d, ex) in order"""
    step = 2 ** a
    if odd:
        t = (lo + step - 1) // step
        c0 = (t + 1 if t % 2 == 0 else t) * step
        t2 = hi // step
        d0 = (max(t2 - 1, 0) if t2 % 2 == 0 else t2) * step
        inc = 2 * step
    else:
        c0 = ((lo + step - 1) // step) * step
        d0 = (hi // step) * step
        inc = step
    if d0 < c0:
        return []
    if (d0 - c0) // inc + 1 <= K_SINGLE:
        return [(c, c, True) for c in range(c0, d0 + 1, inc)]
    out, c, fuel = [], c0, CELL_FUEL
    while c <= d0:
        assert fuel > 0, "cell fuel"
        fuel -= 1
        d = d0 if th <= c else min(d0, c + ((2 ** (lg(c) + 1) - 1 - c) // inc) * inc)
        out.append((c, d, False))
        c = d + inc
    return out


def closes(nxt, exact, wl, f):
    a1, c1, d1, w1 = f
    if wl:
        return False
    if not exact:
        return c1 <= nxt
    return (c1 <= nxt <= d1 and nxt % 2 ** a1 == 0 and (w1 or (nxt >> a1) % 2 == 1)
            and (c1 != d1 or nxt == c1))


class Search:
    """The search for one length, as `node7` runs it. `children(state)` follows one node and
    returns the states of its children in order and the number of closing tests that pass (each
    counted as a node); the tree is kept for the planning of the declarations."""

    def __init__(self, j, q, mlo, mhi):
        self.j, self.q, self.mlo, self.mhi = j, q, mlo, mhi
        self.P2 = 2 ** j
        P3 = 3 ** q
        self.th = max(2, (8 * R * P3) // (self.P2 - P3) + 1)
        self.root = (0, 0, 1, 1, mlo + 1, mhi + 1, True, mlo, (0, 0, 0, False))
        self.kids = {}

    def children(self, st):
        if st in self.kids:
            return self.kids[st]
        k, S, X, N, lo, hi, wl, mu, f = st
        q, P2 = self.q, self.P2
        assert k <= R and S < q, ("a node past the end", self.j, st)
        out, leaves = [], 0
        lo2 = max(lo, mu + 1)
        r, Q = R - k, q - S
        if not (k == R or hi < lo2 or budget_cut(q, P2, mu, k, S, X, N) or
                not reach_ok(r, hi, Q, wl) or band_cut(P2, X, N, mu, Q, r, hi)):
            for a in range(min(lg(hi), Q), 0, -1):
                for g in ((1, 0) if wl else (1,)):
                    for c, d, ex in cells(a, lo2, hi, g == 1, self.th):
                        X2, N2 = X * (c - 1), N * (3 ** a * c - 2 ** a)
                        mu2, f2 = (c - 1, (a, c, d, g == 0)) if k == 0 else (mu, f)
                        exact = ex and g == 1
                        if exact:
                            nxt = odd_part(3 ** a * (c >> a) - 1) + 1
                        else:
                            nxt = (3 ** a * d + 2 ** a * (2 ** g - 1)) >> (a + g)
                        wl2 = wl and g == 1
                        if S + a == q:
                            if closes(nxt, exact, wl2, f2):
                                leaves += 1
                                assert N2 < P2 * X2, ("a branch is not refuted", self.j, st)
                        else:
                            out.append((k + 1, S + a, X2, N2, nxt if exact else mu2 + 1, nxt, wl2,
                                        mu2, f2))
        self.kids[st] = (out, leaves)
        return out, leaves

    def count(self, root, skip):
        """the nodes that the declaration rooted at `root` visits"""
        n, stack = 0, [root]
        while stack:
            st = stack.pop()
            kids, leaves = self.children(st)
            n += 1 + leaves
            stack += [c for c in kids if c not in skip]
        return n

    def plan(self, root):
        """declarations (root, skip): offload the largest children of the root (recursively
        planned) until the root's own declaration visits at most NODE_BUDGET nodes"""
        skip, decls = [], []
        sizes = sorted(set(self.children(root)[0]), key=lambda c: -self.count(c, set()))
        while self.count(root, set(skip)) > NODE_BUDGET:
            c = sizes.pop(0)
            decls += self.plan(c)
            skip.append(c)
        return decls + [(root, skip)]


holes = []
cert_runs = []   # (first length, number of lengths, q* of the first length)
for j, q, p2, p3 in certificates():
    if not cert_ok(q, p2, p3):
        holes.append((j, q, p2, p3))
    elif cert_runs and cert_runs[-1][0] + cert_runs[-1][1] == j and cert_runs[-1][1] < CERT_RUN:
        cert_runs[-1] = (cert_runs[-1][0], cert_runs[-1][1] + 1, cert_runs[-1][2])
    else:
        cert_runs.append((j, 1, q))

searches = []    # (j, q, mlo, mhi, Search, declarations, nodes)
for j, q, p2, p3 in holes:
    d = p2 - p3
    mlo = max(M1 - 1, 2 ** ((A * q) // E) - 1)
    mhi = (R1 * p2) // d - 1
    assert mlo <= mhi
    # `rangeOk`
    assert (mlo <= M1 - 1 or mlo + 1 <= 2 ** ((A * q) // E)) and R1 * p2 < (mhi + 2) * d
    assert 1 <= mlo and mhi + 1 < 2 ** 1024
    srch = Search(j, q, mlo, mhi)
    decls = srch.plan(srch.root)
    costs = [srch.count(r, set(s)) for r, s in decls]
    assert max(costs) <= NODE_BUDGET
    searches.append((j, q, mlo, mhi, srch, decls, sum(costs), costs))
NODES = sum(s[6] for s in searches)
NDECLS = sum(len(s[5]) for s in searches)


# The tail, as `tailOk R m tb fuel m 0 0` walks it: the largest term looked at and the steps.
def tail_walk(m, tb, fuel):
    y, b, l, peak, k = m, 0, 0, 0, 0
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


walks = [tail_walk(m, 10 ** 30, 10 ** 6) for m in range(3, M2 + 1)]
TB = max(w[0] for w in walks)
TAIL_FUEL = max(w[1] for w in walks)
tail_terms = 0
for m in range(3, M2 + 1):
    walk = tail_walk(m, TB, TAIL_FUEL)
    assert walk is not None, m
    tail_terms += walk[1]


# The census, as `census R listed n fuel 0 n 1 1 0 0` walks it: the number of steps, or None if
# it fails. `found` collects the paradoxical pairs it meets.
found = set()


def census_steps(n, fuel):
    j, x, p3, p2, b, l, k = 0, n, 1, 1, 0, 0, 0
    while fuel > 0:
        k += 1
        if n <= x and p3 < p2:
            found.add((n, j))
            if (n, j) not in LISTED:
                return None
        b2 = b + (x % 2) * (1 - l)
        if x <= 2 or b2 > R:
            return k
        fuel -= 1
        p3 = p3 if x % 2 == 0 else 3 * p3
        p2, l, b, x, j = 2 * p2, x % 2, b2, T(x), j + 1
    return None


CENSUS_FUEL = max(census_steps(n, 10 ** 6) for n in range(3, TB + 1))
found = set()
runs, lo, acc, total = [], 3, 0, 0
for n in range(3, TB + 1):
    k = census_steps(n, CENSUS_FUEL)
    assert k is not None, n
    acc += k
    if acc >= CENSUS_STEPS or n == TB:
        runs.append((lo, n - lo + 1, acc))
        total += acc
        lo, acc = n + 1, 0
assert found == LISTED, found
sys.stderr.write(
    "R = %d: J0 = %d (s = %d, k = %d, c = %d); certificates: %d lengths in %d runs, M1 = %d; "
    "search: lengths %s, %d nodes in %d declarations %s; tail: least terms 3 to %d, fuel %d, "
    "%d steps, tb = %d; census: %d steps in %d runs (largest %d), fuel %d\n"
    % (R, J0, S_BASE, K, C, J0 - 1 - len(holes), len(cert_runs), M1,
       [h[0] for h in holes], NODES, NDECLS, [(s[0], s[7]) for s in searches], M2, TAIL_FUEL,
       tail_terms, TB, total, len(runs), max(s for _, _, s in runs), CENSUS_FUEL))

WORDS = {5: "five", 6: "six", 7: "seven"}
ORD = {5: "fifth", 6: "sixth", 7: "seventh"}


def num(x):
    return '{:,}'.format(x)


def state(st):
    k, S, X, N, lo, hi, wl, mu, (a1, c1, d1, w1) = st
    return "⟨%d, %d, %d, %d, %d, %d, %s, %d, ⟨%d, %d, %d, %s⟩⟩" % (
        k, S, X, N, lo, hi, "true" if wl else "false", mu, a1, c1, d1, "true" if w1 else "false")


def wrap(words, first, indent, width=100):
    """words joined by spaces, the first line after `first` characters, the others indented"""
    lines, line, room = [], "", width - first
    for w in words:
        if line and len(line) + 1 + len(w) > room:
            lines.append(line)
            line, room = w, width - indent
        else:
            line = line + " " + w if line else w
    lines.append(line)
    return ("\n" + " " * indent).join(lines)


def lst(items, indent):
    items = list(items)
    if not items:
        return "[]"
    return "[" + (",\n" + " " * (indent + 1)).join(items) + "]"


search_lines = []
for j, q, mlo, mhi, srch, decls, nodes, costs in searches:
    search_lines.append("  - `j = %d`, `q = %d`: least terms %s to %s, %s%s;"
                        % (j, q, num(mlo), num(mhi),
                           num(nodes) + (" node" if nodes == 1 else " nodes"),
                           "" if len(decls) == 1 else
                           " in %d declarations\n    (`search_%d` and `node_%d_0` … `node_%d_%d`)"
                           % (len(decls), j, j, j, len(decls) - 2)))
search_lines[-1] = search_lines[-1][:-1]

out = ['''/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsSearch7

/-!
# Paradoxical sequences with at most %s bursts: the computations

The kernel runs of `Heavy/FewBurstsCheck.lean` and `Heavy/FewBurstsSearch7.lean` for `R = %d`,
with `R1 = %d`, `A = 5 ^ %d = %s`, `E = 5 * chainW %d = %s` and the bound `M1 = %d`
on the least term:

* `poly_lt`: every length from %s on is excluded (base case `4 * %s ^ 10 < 2 ^ %d`);
* `certRun_0` … `certRun_%d`: the certificates of the lengths from 1 to %s, except the %d below;
* `search_<j>` (`len_<j>`): the search over runs (`search7`) at the lengths where the
  certificate leaves least terms above %d, for `q = q*`, with %s nodes in all:
%s
* `tailRange_0`: the trajectories of the least terms 3 to %d until they first fall below
  themselves or a burst beyond the %s begins, %s steps, every term at most %s;
* `censusRange_0` … `censusRange_%d`: the census of the starts 3 to %s, %s steps in
  all, in runs of about %s steps, with fuel %d.

This file is generated by `scripts/gen_few_bursts.py %d Heavy/FewBurstsRuns.lean`, which mirrors
the definitions of `Heavy/FewBurstsCheck.lean`, `Heavy/FewBurstsSearch.lean` and
`Heavy/FewBurstsSearch7.lean`; the kernel checks every run, so the script need not be trusted.
-/

@[expose] public section

namespace Collatz

namespace FewBursts
''' % (WORDS[R], R, R1, R, num(A), R, num(E), M1, num(J0), J0, S_BASE, len(cert_runs) - 1,
       num(J0 - 1), len(holes), M2, num(NODES), "\n".join(search_lines), M2, ORD[R],
       num(tail_terms), num(TB), len(runs) - 1, num(TB), num(total), num(CENSUS_STEPS),
       CENSUS_FUEL, R)]

if R == 6:
    out.append('''/-- The nine pairs `(n, j)`: the five of `listed`, and `j = 27` with `n` = 432, 440, 864 or
880. -/
def listedSix (n j : ℕ) : Bool :=
  listed n j || (decide (j = 27) && (decide (n = 432) || decide (n = 440) || decide (n = 864) ||
    decide (n = 880)))
''')
if R == 7:
    out.append('''/-- The 38 pairs `(n, j)`: `j = 8` with the five starts of `listed`, and `j = 27` with the 33
starts %s. -/
def listedSeven (n j : ℕ) : Bool :=
  decide (j = 8 ∧ n ∈ [7, 9, 18, 19, 25]) ||
    decide (j = 27 ∧ n ∈ [%s])
''' % (wrap([str(x) + "," for x in S27[:-2]] + [str(S27[-2]), "and", str(S27[-1])], 7, 0, 96),
       wrap([str(x) + "," for x in S27[:-1]] + [str(S27[-1]) + "])"], 27, 6)[:-2]))

out.append('''/-- `(4 * j ^ 10) ^ ((2 * %d + 1) * 8 ^ %d) < 2 ^ (j * 5 ^ %d)` from `j = %d` on. -/
theorem poly_lt : ∀ j, %d ≤ j → (4 * j ^ 10) ^ ((2 * %d + 1) * 8 ^ %d) < 2 ^ (j * 5 ^ %d) :=
  poly_lt_of (s := %d) (k := %d) (c := %d) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
''' % (R, R, R, J0, J0, R, R, R, S_BASE, K, C))
for i, (j, f, q) in enumerate(cert_runs):
    out.append("theorem certRun_%d : certRun %d %d %d %d %d %d (2 ^ %d) (3 ^ %d) = true := by\n"
               "  decide +kernel\n" % (i, R1, A, E, M1, f, q, j, q))

for j, q, mlo, mhi, srch, decls, nodes, costs in searches:
    names = {}
    th = srch.th
    pre = "%d %d (2 ^ %d) %d %d %d %d" % (R, q, j, K_SINGLE, LB, th, CELL_FUEL)
    for i, (root, skip) in enumerate(decls):
        sk = lst((state(s) for s in skip), 4)
        refs = "⟨" + ", ".join(names[s] for s in skip) + ", trivial⟩" if skip else "trivial"
        if root == srch.root:
            out.append('''theorem search_%d : search7 %s %d %d
    %s = true := by
  decide +kernel
''' % (j, pre, mlo, mhi, sk))
            out.append('''/-- The length %d: the certificate with `q < %d`, the search with `q = %d`. -/
theorem len_%d : LengthOk7 %d %d %d %d %d %d :=
  lengthOk7_of_search (qs := %d) (mlo := %d) (mhi := %d) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (fun _ L h1 h2 => search7_sound search_%d
      %s
      (by decide) h1 h2 L)
''' % (j, q, q, j, R, R1, A, E, M1, j, q, mlo, mhi, j,
       wrap(refs.replace(", ", ",\0").split("\0"), 6, 6)))
        else:
            names[root] = "ref_%d_%d" % (j, i)
            k, S, X, N, lo, hi, wl, mu, (a1, c1, d1, w1) = root
            out.append('''theorem node_%d_%d : node7 %s
    %s %d
    %d %d %d %d %d %d %s %d ⟨%d, %d, %d, %s⟩ = true := by
  decide +kernel
''' % (j, i, pre, sk, R + 1, k, S, X, N, lo, hi, "true" if wl else "false", mu, a1, c1, d1,
       "true" if w1 else "false"))
            out.append('''theorem ref_%d_%d : Refuted7 %d %d (2 ^ %d)
    %s :=
  node7_refuted (s := %s)
    node_%d_%d %s
''' % (j, i, R, q, j, state(root), state(root), j, i, refs))

# `len_all`: the lengths in order, a run of certificates or a search.
pieces = sorted([(j0, j0 + f, "cert", i) for i, (j0, f, _) in enumerate(cert_runs)] +
                [(j, j + 1, "search", j) for j, *_ in searches])
assert pieces[0][0] == 1 and pieces[-1][1] == J0
assert all(a[1] == b[0] for a, b in zip(pieces, pieces[1:]))
lines = ['''/-- Every length from 1 to %s is `LengthOk7`. -/
theorem len_all (j : ℕ) (h1 : 1 ≤ j) (h2 : j < %d) : LengthOk7 %d %d %d %d %d j := by'''
         % (num(J0 - 1), J0, R, R1, A, E, M1)]
for idx, (a, b, kind, i) in enumerate(pieces):
    if kind == "cert":
        proof = ("exact lengthOk7_of_certRun certRun_%d (by decide) (by decide) j (by omega) "
                 "(by omega)" % i)
    else:
        proof = "obtain rfl : j = %d := by omega\n    exact len_%d" % (i, i)
    if idx + 1 < len(pieces):
        lines.append("  rcases Nat.lt_or_ge j %d with h | h" % b)
        lines.append("  · " + proof)
    else:
        lines.append("  " + proof.replace("\n    ", "\n  "))
out.append("\n".join(lines) + "\n")
out.append("theorem tailRange_0 : tailRange %d %d %d 3 %d = true := by\n  decide +kernel\n"
           % (R, TB, TAIL_FUEL, M2 - 2))
out.append('''/-- A paradoxical sequence with at most %s bursts starts at most at %s. -/
theorem start_le {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ %d) : n ≤ %d :=
  start_le_of_budget7 (R := %d) (R1 := %d) (A := %d) (E := %d) (M1 := %d) (by decide)
    (by decide) (by decide +kernel) poly_lt len_all
    (fun m s h3 hm => tailRange_sound _ tailRange_0 m s h3 (by omega)) hp h
''' % (WORDS[R], num(TB), R, TB, R, R1, A, E, M1))
for i, (lo, c, steps) in enumerate(runs):
    out.append("theorem censusRange_%d : censusRange %d %s %d %d %d = true := by\n"
               "  decide +kernel\n" % (i, R, LISTED_NAME, CENSUS_FUEL, lo, c))
chain = "census_nil %d %s %d" % (R, LISTED_NAME, TB + 1)
for i in reversed(range(len(runs))):
    chain = "census_cons censusRange_%d\n    (%s)" % (i, chain)
out.append('''/-- The census covers every start from 3 to %s. -/
theorem census_all : Census %d %s 3 %d :=
  %s
''' % (num(TB), R, LISTED_NAME, TB + 1, chain))
out.append('''/-- A paradoxical sequence with at most %s bursts is one of `%s`. -/
theorem %s_of_shortBursts_le {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ %d) :
    %s n j = true :=
  census_all n j (by have := hp.1; omega) (by have := start_le hp h; omega) hp h
''' % (WORDS[R], LISTED_NAME, LISTED_NAME, R, LISTED_NAME))
out.append("end FewBursts\n\nend Collatz\n")
open(OUT, "w").write("\n".join(out))
