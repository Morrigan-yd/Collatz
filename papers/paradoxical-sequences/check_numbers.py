#!/usr/bin/env python3
"""Recompute, with exact integers, the numbers printed in the write-up.

Run with `python3 check_numbers.py` (Python 3.8 or later, standard library only). It takes a few
minutes. Every check raises an AssertionError if a number of the text is wrong. Every decision is
made with exact integers, or with the `decimal` module at 60 significant digits where logarithms
are compared; a few scans use floating point only to find a candidate, which is then checked
exactly.

This script is a cross-check of the text, not part of any proof: the statements of the write-up
are proved, where they are proved, by the Lean files it cites.
"""

import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()


def T(n):
    """The shortcut map."""
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def collatz(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1


def parities(n, j):
    out = []
    for _ in range(j):
        out.append(n % 2)
        n = T(n)
    return out


def bursts(n, j):
    """shortBursts j n: maximal runs of odd terms among the first j terms."""
    p = parities(n, j)
    return sum(1 for i in range(j) if p[i] == 1 and (i == j - 1 or p[i + 1] == 0))


def T_iter(n, j):
    for _ in range(j):
        n = T(n)
    return n


def iroot(x, k):
    """floor(x ** (1/k)) for integers x >= 0, k >= 1."""
    if x < 2:
        return x
    lo, hi = 1, 1 << (x.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def show(label, value):
    print(f"{label}: {value}")


# --- The smallest example --------------------------------------------------------------------
t = [7]
for _ in range(8):
    t.append(T(t[-1]))
assert t == [7, 11, 17, 26, 13, 20, 10, 5, 8]
q7 = sum(x % 2 for x in t[:8])
assert q7 == 5 and 3 ** 5 == 243 < 256 == 2 ** 8
assert 2 ** 8 * t[8] - 3 ** 5 * 7 == 347          # E_8(7) = 347/256
assert bursts(7, 8) == 3
assert parities(7, 8) == [1, 1, 1, 0, 1, 0, 0, 1]
show("example 7", (t, q7, "E = 347/256", "bursts 3"))

# --- The remainder identity and Theorem 2.4 on a range ----------------------------------------
for j in range(0, 15):
    for n in range(0, 2 ** 10):
        x, q = n, 0
        for _ in range(j):
            q += x % 2
            x = T(x)
        e2 = 2 ** j * x - 3 ** q * n                    # 2^j * E
        assert 3 ** q - 2 ** q <= e2                     # lower bound times 2^j
        assert 2 ** q * e2 <= 2 ** j * (3 ** q - 2 ** q)  # upper bound times 2^j 2^q
        m = 5                                             # periodicity, affine form
        y = T_iter(n + 2 ** j * m, j)
        assert y == x + 3 ** q * m
show("remainder bounds and periodicity", "checked for j < 15, n < 1024")

# --- The census of paradoxical sequences starting at n <= 10^4 --------------------------------
census = []
for n in range(3, 10 ** 4 + 1):
    x, q, j = n, 0, 0
    while True:
        q += x % 2
        x = T(x)
        j += 1
        if 3 ** q < 2 ** j and x >= n:
            census.append((n, j, q, x))
        if x == 1:
            break
assert len(census) == 593
starts = sorted({c[0] for c in census})
assert len(starts) == 550 and starts[0] == 7 and starts[-1] == 4614
assert max(c[1] for c in census) == 92
assert any(c[0] == 4614 and c[1] == 73 for c in census)
assert any(c[0] == 3567 and c[1] == 92 for c in census)
pairs = {}
for (n, j, q, x) in census:
    pairs[(j, q)] = pairs.get((j, q), 0) + 1
assert pairs == {(8, 5): 5, (27, 17): 50, (46, 29): 231, (54, 34): 2, (65, 41): 244,
                 (73, 46): 56, (92, 58): 5}
near = sorted((j, n) for (n, j, q, x) in census if x == n + 1)
assert len(near) == 20
burst_counts = [bursts(n, j) for (n, j, q, x) in census]
assert min(burst_counts) == 3 and max(burst_counts) == 25
few = sorted((n, j, b) for (n, j, q, x), b in zip(census, burst_counts) if b <= 4)
assert few == [(7, 8, 3), (9, 8, 3), (18, 8, 3), (19, 8, 3), (25, 8, 3)]
least_by_length = {}
ratio_max = Fraction(0)
ratio_min = Fraction(1)
for (n, j, q, x), b in zip(census, burst_counts):
    least_by_length[j] = min(least_by_length.get(j, 10 ** 9), b)
    ratio_max = max(ratio_max, Fraction(b, j))
    ratio_min = min(ratio_min, Fraction(b, j))
assert least_by_length == {8: 3, 27: 6, 46: 9, 54: 12, 65: 13, 73: 17, 92: 22}
assert Fraction(19, 100) <= ratio_min and ratio_max <= Fraction(38, 100)   # "between 0.19 and 0.38"
show("census", (len(census), len(starts), pairs))
show("near-cycles among them", near)
show("bursts: min, max", (min(burst_counts), max(burst_counts)))
show("least bursts by length", least_by_length)
show("bursts/length: min, max", (float(ratio_min), float(ratio_max)))
# The near-cycle that is not paradoxical
assert T_iter(3, 3) == 4 and 3 ** 2 > 2 ** 3

# --- Start bound 3^j against the census ------------------------------------------------------
assert all(n < 3 ** j for (n, j, q, x) in census)
assert all(2 ** q * n < 2 ** j * 3 ** q for (n, j, q, x) in census)

# --- Excursions from the range up to 10^5 -----------------------------------------------------
best, arg = 0, 0
for n in range(1, 10 ** 5 + 1):
    x, k = n, 0
    while x != 1:
        x = T(x)
        k += 1
        if x > best:
            best, arg = x, (n, k)
assert best == 785412368 and arg == (77671, 39)
best2, arg2 = 0, 0
for n in range(1, 10 ** 5 + 1):
    x, k = n, 0
    while x != 1:
        x = collatz(x)
        k += 1
        if x > best2:
            best2, arg2 = x, (n, k)
assert best2 == 1570824736 and arg2 == (77671, 71)
show("excursion records", (best, arg, best2, arg2))

# --- 1539 and 971: the first L with K, 3^K < 2^L and 2^L 100001^K <= 300004^K -----------------
def kmax(L):
    K = 0
    while 3 ** (K + 1) < 2 ** L:
        K += 1
    return K


first = None
for L in range(1, 2000):
    K = kmax(L)
    if K > 0 and 2 ** L * 100001 ** K <= 300004 ** K:
        first = (L, K)
        break
assert first == (1539, 971) and sum(first) == 2510
show("first (L, K)", first)

# --- The fourth list's limit -----------------------------------------------------------------
assert 2 ** 301993 < 3 ** 190537 < 2 ** 301994
show("2^301993 < 3^190537 < 2^301994", True)

# --- LogGap constants ------------------------------------------------------------------------
l43 = (Decimal(4) / 3).ln()
assert abs(l43 - (2 * LN2 - LN3)) < Decimal(10) ** -50   # K = 1, L = 2
assert l43 > Decimal(1) / 4
show("log(4/3)", str(l43)[:12])
# 4 j^10 / 3 at j = 8
assert Fraction(4 * 8 ** 10, 3) == Fraction(4294967296, 3)
show("4*8^10/3", float(Fraction(4 * 8 ** 10, 3)))
# 4 j^10 / 3 < 2^71 exactly when j <= 133
assert 4 * 133 ** 10 < 3 * 2 ** 71 <= 4 * 134 ** 10
# Least-term bound 4 j^10/3 against the trivial bound (least term < 3^j): first j where better
better = [j for j in range(1, 400) if (4 * j ** 10) // 3 < 3 ** j - 1]
assert better == [1] + list(range(32, 400))   # j = 1 has no paradoxical sequence anyway
show("4j^10/3 below 3^j - 1 from j =", better[1])
# Cycles: 3^k below 4 k^10/3 exactly for 2 <= k <= 31 (checked to k = 400)
assert [k for k in range(1, 401) if 3 * 3 ** k < 4 * k ** 10] == list(range(2, 32))
# Matveev's exponent for 2 and 3
mexp = Decimal("1.4") * 30 ** 5 * (Decimal(2) ** Decimal("4.5")) * LN2 * LN3
show("matveevExponent", f"{mexp:.4E}")
assert Decimal("5.86e8") < mexp < Decimal("5.87e8")

# --- The length bound 2^(j 5^R) <= (4 j^10)^((2R+1) 8^R): the largest j for R = 1..5 ---------
def _log2_floor_pow(X, B):
    # floor(log2(X^B)) computed exactly: bit_length(X^B) - 1
    return (X ** B).bit_length() - 1


def largest_length(R):
    # 2^A <= Y  <=>  A <= floor(log2 Y) for integers A >= 0, Y >= 1
    B = (2 * R + 1) * 8 ** R
    # candidate from floats, then exact checks around it
    import math
    j = 1
    while j * 5 ** R <= B * math.log2(4 * j ** 10) + 1:
        j += 1
    top = j
    for jj in range(top + 5, 0, -1):
        if jj * 5 ** R <= _log2_floor_pow(4 * jj ** 10, B):
            break
    # beyond jj the left side grows faster: d/dj of j 5^R - 10 B log2 j is positive
    # for j > 10 B / (5^R ln 2); check that jj is past that point
    assert jj > 10 * B / (5 ** R * math.log(2))
    for k in range(jj + 1, jj + 6):
        assert not (k * 5 ** R <= _log2_floor_pow(4 * k ** 10, B))
    return jj


lengths = {R: largest_length(R) for R in range(1, 6)}
assert lengths == {1: 429, 2: 1357, 3: 3423, 4: 7737, 5: 16378}
show("largest lengths allowed, R = 1..5", lengths)

# --- The start bound (n+1)^(5^R) <= (4 j^10)^(8^R) against n < 3^j ---------------------------
def start_improves(j, R):
    # improves exactly when (4 j^10)^(8^R) < 3^(j 5^R)
    return (4 * j ** 10) ** (8 ** R) < 3 ** (j * 5 ** R)


def first_improvement(R):
    import math
    # float scan for the last failure, then exact checks at the boundary
    last_fail = 0
    for j in range(1, 3000):
        if j * 5 ** R * math.log2(3) <= 8 ** R * math.log2(4 * j ** 10) + 1:
            last_fail = j
    for j in range(last_fail + 2, 0, -1):
        if not start_improves(j, R):
            break
    j0 = j + 1
    assert start_improves(j0, R) and start_improves(j0 + 1, R)
    return j0


starts_R = {R: first_improvement(R) for R in (3, 4, 5, 6)}
assert starts_R[3] == 204 and starts_R[4] == 360 and starts_R[5] == 629 and starts_R[6] == 1090
# R = 7 in 60-digit logarithms (the exact powers would have hundreds of millions of bits), margins
# checked; j 5^R log 3 - 8^R log(4 j^10) increases for j > 10 8^R / (5^R log 3), about 244.
def start_improves_log(j, R):
    lhs = 8 ** R * Decimal(4 * j ** 10).ln()
    rhs = j * 5 ** R * LN3
    assert abs(lhs - rhs) > Decimal(1)
    return lhs < rhs
assert 10 * 8 ** 7 / (5 ** 7 * math.log(3)) < 4000
assert [j for j in range(1, 4000) if start_improves_log(j, 7)] == list(range(1876, 4000))
starts_R[7] = 1876
show("start bound beats 3^j from j =", starts_R)
# j = 8, R = 3: (n+1)^125 <= (4*8^10)^512 = 2^16384
assert 4 * 8 ** 10 == 2 ** 32
nmax = iroot(2 ** 16384, 125) - 1
assert nmax >= 2 ** 131 - 1 and (nmax + 1) ** 125 <= 2 ** 16384 < (nmax + 2) ** 125
assert 2855 * 10 ** 36 <= nmax < 2865 * 10 ** 36                          # "about 2.86e39"
show("j = 8, R = 3: largest start allowed", f"{nmax} (log2 of n+1: {(nmax + 1).bit_length() - 1}.x)")

# --- The exponent cannot be lowered (examples from the doc comment) --------------------------
assert parities(31, 5) == [1] * 5 and T_iter(31, 5) == 242 and bursts(31, 5) == 1
assert 242 + 1 > 31 + 1
assert bursts(27, 8) == 2 and T_iter(27, 8) == 242 and (242 + 1) ** 5 > (27 + 1) ** 8
show("examples 31 and 27", "checked")

# --- At most seven bursts: the route of Heavy/FewBursts*.lean ----------------------------------
# W_R: W_0 = 0, W_(b+1) = 8^b + 5 W_b, so that 3 W_R = 8^R - 5^R; for R = 7, 5 W_7 = 3,365,045.
W = [0]
for b in range(30):
    W.append(8 ** b + 5 * W[-1])
assert all(3 * W[R] == 8 ** R - 5 ** R for R in range(31))
assert all(W[a + b] == 8 ** b * W[a] + 5 ** a * W[b] for a in range(5) for b in range(5))
assert 5 ** 7 == 78125 and 5 * W[7] == 3365045 and (2 * 7 + 1) * 8 ** 7 == 31457280
assert Fraction(430, 10) < Fraction(5 * W[7], 5 ** 7) < Fraction(432, 10)     # about 43.1
# The chain inequality on the census windows (a cross-check, not a proof), compared in logarithms
for (n, j, q, x), b in zip(census, burst_counts):
    m = min(T_iter(n, i) for i in range(j))
    assert 5 ** b * q * LN2 <= 5 * W[b] * Decimal(m + 1).ln()
# The largest lengths of the table for R = 6 and 7: 2^(j 5^R) <= (4 j^10)^((2R+1) 8^R), compared in
# 60-digit logarithms (margins checked); beyond j > 10 (2R+1) 8^R / (5^R log 2) the left side
# grows faster, so the inequality fails from the first failure on.
def len_ok(j, R):
    lhs = 5 ** R * j * LN2
    rhs = (2 * R + 1) * 8 ** R * Decimal(4 * j ** 10).ln()
    assert abs(lhs - rhs) > Decimal(1)
    return lhs <= rhs
assert 33192 > 10 * 13 * 8 ** 6 / (5 ** 6 * math.log(2))
assert len_ok(33192, 6) and not any(len_ok(j, 6) for j in range(33193, 33400))
assert 65199 > 10 * 15 * 8 ** 7 / (5 ** 7 * math.log(2))
assert len_ok(65199, 7) and not any(len_ok(j, 7) for j in range(65200, 65400))
show("R = 6, 7: largest lengths allowed", (33192, 65199))
# (1) Lengths from 65,230 on: base case with small numbers and the Bernoulli step.
assert 4 * 65230 ** 10 < 2 ** 162 and 162 * 31457280 <= 65230 * 78125
assert 10 * 31457280 == 30720 * 10240 and 10240 <= 78125 and 2 * 30720 <= 65230
# (2) Certificates for j < 65,230 with R1 = 8, A = 78125, E = 3365045, M1 = 639: they fail exactly
#     at the eight lengths of the search; there q*, and the least terms the two inequalities leave.
def certificates(R, J, M1):
    A, E, R1 = 5 ** R, 5 * W[R], R + 1
    need, info, p2, p3, qq = [], {}, 1, 1, 0
    for j in range(1, J):
        p2 *= 2
        while 3 * p3 < p2:
            p3 *= 3
            qq += 1
        d = p2 - p3
        if not (R1 * p2 < 2 ** ((A * qq) // E) * d or R1 * p2 < M1 * d):
            need.append(j)
            mhi = (R1 * p2) // d - 1                 # largest m with (m + 1) d <= R1 * 2^j
            mlo = max(M1 - 1, 2 ** ((A * qq) // E) - 1)
            info[j] = (qq, mlo, mhi)
    return need, info
need_search, info = certificates(7, 65230, 639)
assert need_search == [65, 149, 233, 317, 401, 485, 550, 634]
assert info == {65: (41, 638, 700), 149: (94, 638, 856), 233: (147, 638, 1100),
                317: (200, 638, 1541), 401: (253, 638, 2575), 485: (306, 638, 7828),
                550: (347, 638, 643), 634: (400, 638, 772)}, info
# at these lengths the chain inequality gives no lower bound above 637
assert all(2 ** ((78125 * q) // 3365045) - 1 < 638 for (q, lo, hi) in info.values())
assert 3 * 8 < 2 * 639 and 65229 - 8 == 65221
assert Fraction(3, 2) * 8 == 12                                  # q < q*: m + 1 < 12
show("R = 7: lengths the certificates leave to the search, with q* and the m-intervals", info)
# The earlier proofs: with R = 6 the certificates fail at five lengths (the search of the six-run
# proof), and with R = 5 they suffice alone, leaving least terms up to 825, over every length
# that the length bound allows (up to 16,378).
assert certificates(6, 33370, 639)[0] == [149, 233, 317, 401, 485]
assert max(hi for (q, lo, hi) in certificates(5, 16379, 0)[1].values()) == 825
# The search itself and its node counts (1, 1, 1, 1, 219, 1,303, 1, 1; 1,528 in all) are NOT
# recomputed here: they are read from Heavy/FewBurstsRuns.lean (its module doc and its
# declarations). So are the kernel runs: 1 base case, 24 certificate runs, 15 search declarations
# (search_65, _149, _233, _317, _401, _485 with node_485_0 to node_485_6, _550, _634), 1 tail
# run, 45 census runs. Only their sums are checked.
assert 1 + 1 + 1 + 1 + 219 + 1303 + 1 + 1 == 1528
assert 8 + 7 == 15 and 1 + 24 + 15 + 1 + 45 == 86
# The run list of a window (Lemma run list): F1 to F4 on every window with n <= 2000, j <= 60 and
# n <= T^j(n), in the cyclic order from the least term, with the exact passage (F2) at every gap
# but the wrap, the gap after the last run from the least term on.
def run_list(n, j):
    ys = [n]
    for _ in range(j):
        ys.append(T(ys[-1]))
    m = min(ys[:j]); p = ys.index(m)
    runs = []          # (start index, length) of maximal odd blocks inside [0, j)
    i = 0
    while i < j:
        if ys[i] % 2 == 1:
            k = i
            while k < j and ys[k] % 2 == 1:
                k += 1
            runs.append((i, k - i)); i = k
        else:
            i += 1
    tail = [r for r in runs if r[0] >= p]
    head = [r for r in runs if r[0] < p]
    return ys, m, p, tail + head, len(tail)
def odd_part(t):
    h = 0
    while t > 0 and t % 2 == 0:
        t, h = t // 2, h + 1
    return t, h
checked_windows, wrap_not_exact = 0, 0
for n in range(3, 2001):
    for j in range(1, 61):
        ys, m, p, L, nt = run_list(n, j)
        if ys[j] < n:
            continue
        checked_windows += 1
        assert m % 2 == 1 and (p == 0 or ys[p - 1] % 2 == 0)
        assert L and L[0][0] == p and len(L) == bursts(n, j) and nt >= 1
        Bs = [ys[s] + 1 for (s, a) in L]
        As = [a for (s, a) in L]
        assert sum(As) == sum(y % 2 for y in ys[:j])                    # F4
        assert all(B % 2 ** a == 0 and B >= m + 1 for B, a in zip(Bs, As))   # F1
        for idx in range(len(L)):
            a, B = As[idx], Bs[idx]
            B2 = Bs[(idx + 1) % len(L)]
            if idx == nt - 1:                                              # F2 at the wrap
                assert 2 ** a * B2 <= 3 ** a * B
                u = B // 2 ** a
                op, h = odd_part(3 ** a * u - 1)
                if not (u % 2 == 1 and h >= 1 and B2 - 1 == op):
                    wrap_not_exact += 1
                continue
            u = B // 2 ** a                                                # F2, exact passage
            op, h = odd_part(3 ** a * u - 1)
            assert u % 2 == 1 and h >= 1 and B2 - 1 == op and 2 ** h * (B2 - 1) == 3 ** a * u - 1
            assert 2 ** (a + 1) * B2 <= 3 ** a * B + 2 ** a
        lhs = 2 ** j * ys[j]
        rhs = n
        for B, a in zip(Bs, As):
            lhs *= B - 1
            rhs *= 3 ** a * B - 2 ** a
        assert lhs == rhs                                                  # F3, the identity
assert wrap_not_exact > 0          # at the wrap the exact passage fails: only F2's inequality holds
show("run list F1-F4 checked on windows; wrap gaps without the exact passage",
     (checked_windows, wrap_not_exact))
# (3) The tail: from each m in 3..637 until a term below m or an eighth burst begins; every term
#     looked at (the first term of that burst included) is at most 19,682, attained from 447.
tail_max, tail_arg, tail_steps = 0, None, 0
for m in range(3, 638):
    y, b, l, k = m, 0, 0, 0
    while True:
        k += 1
        if y < m:
            break
        if y > tail_max:
            tail_max, tail_arg = y, m
        b2 = b + (y % 2) * (1 - l)
        if b2 > 7:
            break
        b, l, y = b2, y % 2, T(y)
    tail_steps += k
assert tail_max == 19682 and tail_arg == 447 and tail_steps == 2751
show("R = 7 tail bound, from, steps", (tail_max, tail_arg, tail_steps))
# (4) The census of the starts 3 to 19,682 until 1 or 2 or an eighth burst begins.
S27 = [164, 165, 166, 231, 248, 328, 330, 332, 347, 376, 390, 391, 432, 436, 437, 440, 442,
       582, 584, 586, 587, 588, 656, 660, 661, 664, 864, 872, 874, 880, 881, 884, 885]
SIX27 = [432, 440, 864, 880]
LISTED = {(n, 8) for n in (7, 9, 18, 19, 25)} | {(n, 27) for n in S27}
assert len(S27) == 33 and len(LISTED) == 38
found, steps = set(), 0
for n in range(3, 19683):
    j, x, p3, p2, b, l = 0, n, 1, 1, 0, 0
    while True:
        steps += 1
        if n <= x and p3 < p2:
            found.add((n, j))
        b2 = b + (x % 2) * (1 - l)
        if x <= 2 or b2 > 7:
            break
        p3 = p3 if x % 2 == 0 else 3 * p3
        p2, l, b, x, j = 2 * p2, x % 2, b2, T(x), j + 1
assert found == LISTED and steps == 555702
show("R = 7 census: paradoxical with <= 7 bursts, steps", (len(found), steps))
# Their numbers of runs: 3 for the five of 8 steps, 6 for the four from 432, 440, 864 and 880,
# 7 for the 29 others, which start from 164 to 885
assert all(bursts(n, j) == (3 if j == 8 else 6 if n in SIX27 else 7) for (n, j) in LISTED)
SEVEN27 = [n for n in S27 if n not in SIX27]
assert len(SEVEN27) == 29 and min(SEVEN27) == 164 and max(SEVEN27) == 885
# By brute force among the 593 (starts up to 10^4): the 38 are those with at most seven bursts, the
# nine those with at most six; (250, 27) is paradoxical with exactly eight, (164, 27) with seven
assert sorted((n, j) for (n, j, q, x), b in zip(census, burst_counts) if b <= 7) == sorted(LISTED)
NINE = {(n, j) for (n, j) in LISTED if j == 8 or n in SIX27}
assert sorted((n, j) for (n, j, q, x), b in zip(census, burst_counts) if b <= 6) == sorted(NINE)
assert len(NINE) == 9
assert (250, 27) in {(n, j) for (n, j, q, x) in census} and bursts(250, 27) == 8
assert sum(parities(250, 27)) == 17 and 3 ** 17 < 2 ** 27 and T_iter(250, 27) == 251
assert (164, 27) in {(n, j) for (n, j, q, x) in census} and bursts(164, 27) == 7
# The least terms of the 33 of 27 steps are 27, 31 and 47 (the control of the search), and that of
# the one of 8 steps from 7 is 5
least27 = {min(T_iter(n, i) for i in range(27)) for n in S27}
assert least27 == {27, 31, 47} and min(T_iter(7, i) for i in range(8)) == 5
assert min(T_iter(440, i) for i in range(27)) == 47 == min(T_iter(880, i) for i in range(27))
assert min(T_iter(164, i) for i in range(27)) == 31

# --- What is known not to work (the obstacles section) -------------------------------------
# The cycle 19 -> 31 -> 49 -> 76 -> 38 -> 19 of x -> (3x+5)/2, x -> x/2: three odd terms in five
def T5(x):
    return x // 2 if x % 2 == 0 else (3 * x + 5) // 2
c = [19]
for _ in range(5):
    c.append(T5(c[-1]))
assert c == [19, 31, 49, 76, 38, 19] and 3 ** 3 < 2 ** 5
# along a run of odd terms, x + 5 is multiplied by 3/2 (so 2^a divides x + 5 for a run of length a)
assert all(T5(x) + 5 == 3 * (x + 5) // 2 and 3 * (x + 5) % 2 == 0 for x in range(1, 10001, 2))
# The rational periodic point of the order 1^a 0^c (one run, any length): x = (3^a - 2^a)/(2^(a+c) - 3^a)
for a in range(1, 40):
    cc = kmax_c = 0
    while 3 ** a >= 2 ** (a + cc):
        cc += 1
    x0 = Fraction(3 ** a - 2 ** a, 2 ** (a + cc) - 3 ** a)
    y = x0
    for _ in range(a):
        y = (3 * y + 1) / 2
    for _ in range(cc):
        y = y / 2
    assert y == x0 and x0 > 0
show("3x+5 cycle and rational periodic points", "checked")

# --- Around the open target: the size bound, the burst census, the stopping time ---------------
import math
# The size bound (Rozier and Terracol's Theorem 2.4 with their criterion) and its forms with the
# gap bound, on all 593 known sequences
for (n, j, q, x) in census:
    assert 2 ** q * n * (2 ** j - 3 ** q) <= 2 ** j * (3 ** q - 2 ** q)
    assert 2 ** q * n < (3 ** q - 2 ** q) * (1 + 4 * q ** 9)
    assert n ** 27 < 2 ** (10 * j) * (1 + 4 * j ** 9) ** 27
assert 3 ** 17 <= 2 ** 27 and 3 ** 10 * 2 ** 27 >= 3 ** 27      # (3/2)^27 <= 3^10
# The burst census: at most 25 bursts, attained at (3567, 92), by a recount of the bursts
assert bursts(3567, 92) == 25 and parities(3567, 92).count(1) == 58
assert max(burst_counts) == 25
top = sorted((n, j) for (n, j, q, x), b in zip(census, burst_counts) if b == 25)
assert top == [(3567, 92), (4491, 92), (4513, 92), (4521, 92)]
show("windows with 25 bursts", top)
# The explicit length bound j > k1 L - k1 log2(1 + 4 (lam L)^9), L = log2 n
theta = LN2 / LN3
k1 = 1 / (1 - theta)
lam = theta / (1 - theta)
assert abs(k1 - Decimal("2.709511")) < Decimal("1e-6") and abs(lam - Decimal("1.709511")) < Decimal("1e-6")
def lower(L):
    return k1 * L - k1 * (1 + 4 * (lam * L) ** 9).ln() / LN2
assert lower(Decimal(62)) < 0 < lower(Decimal(63))
assert all(lower(Decimal(L)) < lower(Decimal(L + 1)) for L in range(20, 2000))  # increasing there
assert all(lower(Decimal(L)) < 3 for L in range(1, 65))   # below 3 for every n < 2^64: nothing new
# it beats 301,993 only from log2 n about 111,600 on
Lx = next(L for L in range(111000, 113000) if lower(Decimal(L)) > 301993)
assert 111550 <= Lx <= 111650
show("explicit length bound exceeds 301,993 from log2 n =", Lx)
# the rounded form: k1 log2(1 + 4 (lam L)^9) <= 24.39 log2 L + 24.4 for L >= 2
assert all(k1 * (1 + 4 * (lam * L) ** 9).ln() / LN2 <= Decimal("24.39") * Decimal(L).ln() / LN2 + Decimal("24.4")
           for L in list(range(2, 2000)) + [10 ** 4, 10 ** 5, 10 ** 6])
# Counts on paper: kappa_0, the exponents H(theta kappa - lambda), beta**
def Hb(p):
    p = Decimal(p)
    if p <= 0 or p >= 1:
        return Decimal(0)
    return -(p * p.ln() + (1 - p) * (1 - p).ln()) / LN2
k0 = (Decimal(1) / 2 + lam) / theta
assert abs(k0 - Decimal("3.50199")) < Decimal("1e-5")
assert abs(Hb(theta * Decimal("2.8") - lam) - Decimal("0.316")) < Decimal("0.0005")
assert abs(Hb(theta * Decimal("3.4") - lam) - Decimal("0.988")) < Decimal("0.0005")
best = max((Decimal(b) / 100000 * Hb(min(Decimal(1) / 2, theta / (Decimal(b) / 100000) - lam)), b)
           for b in range(28000, 31000))
assert abs(best[0] - Decimal("0.29078")) < Decimal("0.00002")
show("beta** and its beta", (str(best[0])[:7], best[1] / 100000))
ratios = sorted(Decimal(j) / (Decimal(n).ln() / LN2) for (n, j, q, x) in census)
assert sum(1 for r in ratios if r < k0) == 51
med = (ratios[296])
assert Decimal("5.3") < med < Decimal("5.5")
show("windows with j < kappa_0 log2 n; median j/log2 n", (51, str(med)[:5]))
# The stopping-time hypothesis for K = 1: 27 first falls below itself after 59 steps, and
# 59/ln 27 = 17.90137...; it is the largest ratio sigma(y)/ln y for 2 <= y <= 10^5
def sigma(y):
    x, s = y, 0
    while True:
        x, s = T(x), s + 1
        if x < y:
            return s
assert sigma(27) == 59
A27 = Decimal(59) / Decimal(27).ln()
assert str(A27).startswith("17.90137")
assert all(Decimal(sigma(y)) / Decimal(y).ln() <= A27 for y in range(2, 10 ** 5 + 1))
show("least A for K = 1 (2 <= y <= 10^5)", str(A27)[:10])
# The map 3x - 1 has cycles through 5 and through 17, and no paradoxical windows from a positive start
def Tm(x):
    return x // 2 if x % 2 == 0 else (3 * x - 1) // 2
def orbit_back(f, x, steps):
    y = x
    for k in range(1, steps + 1):
        y = f(y)
        if y == x:
            return k
    return None
assert orbit_back(Tm, 5, 10) == 3 and orbit_back(Tm, 17, 20) == 11
# The return criterion, against a direct search, on every word of length at most 16 with
# 3^q < 2^j: the n >= 3 with word w and T^j(n) >= n are exactly n = (B_w - 2^j d)/D with
# d = B_w 3^(-q) mod D and 0 <= d <= (B_w - 3D)/2^j, where D = 2^j - 3^q.
checked = 0
for j in range(1, 17):
    realizer = {}
    for r in range(2 ** j):
        code, x = 0, r
        for i in range(j):
            code |= (x % 2) << i
            x = T(x)
        realizer[code] = (r, x)
    for code, (r, Tr) in realizer.items():
        w = [(code >> i) & 1 for i in range(j)]
        q = sum(w)
        if not 3 ** q < 2 ** j:
            continue
        B, p2 = 0, 1
        for bit in w:
            if bit:
                B = 3 * B + p2
            p2 *= 2
        assert 2 ** j * Tr == 3 ** q * r + B          # T^j(x) = (3^q x + B_w)/2^j
        D = 2 ** j - 3 ** q
        formula = set()
        if B >= 3 * D:
            target = (B * pow(3 ** q, -1, D)) % D if D > 1 else 0
            for d in range(target, (B - 3 * D) // 2 ** j + 1, D):
                assert (B - 2 ** j * d) % D == 0
                formula.add((B - 2 ** j * d) // D)
        direct = set()
        u = 0
        while True:
            n = r + 2 ** j * u
            if 2 ** q * n >= 2 ** j * 3 ** q:   # no paradoxical start beyond (Corollary 3.3 bound)
                break
            if n >= 3 and Tr + 3 ** q * u >= n:
                direct.add(n)
            u += 1
        assert formula == direct, (j, code)
        checked += 1
assert checked == 112908
show("return criterion: words checked (length <= 16, 3^q < 2^j)", checked)
# --- Further numbers of the text ---------------------------------------------------------------
# j < 1000 allows at most q = 630 odd terms with 3^q < 2^j
assert kmax(999) == 630
# the floor 131,072 needs the same first (L, K) = (1539, 971)
m0 = 131072
first131 = next((L, kmax(L)) for L in range(1, 2000)
                if kmax(L) > 0 and 2 ** L * m0 ** kmax(L) <= (3 * m0 + 1) ** kmax(L))
assert first131 == (1539, 971)
# 4 j^10 / 3 exceeds 10^5 exactly from j = 4 on
assert 4 * 3 ** 10 < 3 * 10 ** 5 < 4 * 4 ** 10
# EntropyBound(0, 3, 2) fails: q_2(3) = 2, and 2^2 * 2^2 * 0^0 > 3 * 2^0 * 2^2
assert sum(parities(3, 2)) == 2 and not (2 ** 2 * 2 ** 2 * 1 <= 3 * 1 * 2 ** 2)
# Rozier and Terracol's j < 17,397 for alpha = 42, beta = 3: j^14.3 e^(-j/126) > 3 log 3 / log 2
c0 = 3 * LN3 / LN2
f = lambda j: Decimal("14.3") * Decimal(j).ln() - Decimal(j) / 126 - c0.ln()
assert f(17396) > 0 > f(17397)
assert all(f(j) < 0 for j in range(17397, 17500))
show("heuristic bound of Section 6 of Rozier and Terracol", "largest j = 17396")
# 7281311744 = 434 * 2^24
assert 7281311744 == 434 * 2 ** 24

# Rhin's bound converted: if L log 2 - K log 3 < log 2 (that is 2^(L-1) < 3^K), then L <= 2K
Lmax, p2L, p3K = 1, 2, 1
for K in range(1, 10001):
    p3K *= 3
    while p2L < p3K:               # Lmax: least L with 2^L >= 3^K, the largest with 2^(L-1) < 3^K
        Lmax, p2L = Lmax + 1, 2 * p2L
    assert Lmax <= 2 * K, K
assert Decimal(2) ** Decimal("-13.3") < LN2

# The row (8/5)^R of the table of small R, rounded to two decimals
for R, printed in zip(range(1, 8), ["1.6", "2.56", "4.10", "6.55", "10.49", "16.78", "26.84"]):
    assert abs(Fraction(8, 5) ** R - Fraction(printed)) < Fraction(5, 1000), R
# The floor 7,281,311,744 needs q >= 190,537: for every K < 190,537, with L the least exponent
# with 2^L > 3^K, the gap L log 2 - K log 3 exceeds K log(1 + 1/(3N)); at K = 190,537 it does not.
getcontext().prec = 60
N7 = Decimal(7281311744)
lnr = (1 + 1 / (3 * N7)).ln()
LOG23 = LN3 / LN2
for K in range(1, 190538):
    L = int(K * LOG23) + 1
    g = L * LN2 - K * LN3
    t = K * lnr
    assert abs(g - t) > Decimal(10) ** -40
    if K < 190537:
        assert g > t, K
    else:
        assert L == 301994 and g <= t
assert 7281311744 == 434 * 2 ** 24
show("floor 7,281,311,744 needs q >= 190,537", True)
# Near-cycles: 3^(q+1) <= 2^(3583+q) q^48 forces q < 8192 (largest solution found exactly)
qmax = max(q for q in range(1, 9001) if 3 ** (q + 1) <= 2 ** (3583 + q) * q ** 48)
assert qmax < 8192
# No q above 9000 either: f(q) = (q+1) log 3 - (3583+q) log 2 - 48 log q has derivative
# log(3/2) - 48/q > 0 for q > 48/log(3/2) = 118.4..., and f(9000) > 0 (the inequality fails there),
# so f stays positive beyond 9000.
assert Decimal(48) / (Decimal(3) / 2).ln() < 9000
assert 3 ** 9001 > 2 ** (3583 + 9000) * 9000 ** 48
show("largest q with 3^(q+1) <= 2^(3583+q) q^48", qmax)

assert str(LN3 / LN2).startswith("1.58496")                             # log_2 3 as printed

# --- The corridor cap (Section "A cap on the coefficient corridor") ----------------------------
# The cutoff 2^571 and the four Farey steps down to 98 are checked by Lean's kernel in
# Heavy/CorridorTenRuns.lean (generated by scripts/gen_corridor_ten.py); they are not recomputed
# here. Recomputed: the threshold of the argument, the cutoff constant, the crossings below 2^22
# and the 3x + 5 control.
# (mu + 1) log_3(K/3) < 1 with mu = 9 means K < 3^(11/10): (10/3)^10 < 3^11, i.e. 10^10 < 3^21;
# and 6479/2000 < 10/3.
assert 10 ** 10 < 3 ** 21 and Fraction(6479, 2000) < Fraction(10, 3)
assert Fraction(10, 3) * (Fraction(4, 3) + Fraction(1, 4)) == Fraction(95, 18) < 8
def corridor_first_cross(n, c, num, den):
    """(j, T^j n) at the first crossing of 3x + c, if every earlier coefficient is <= num/den."""
    x, p3, p2, i = n, 1, 1, 0
    while True:
        if den * p3 > num * p2:
            return None
        if x % 2:
            x, p3 = (3 * x + c) // 2, p3 * 3
        else:
            x //= 2
        i, p2 = i + 1, p2 * 2
        if p3 < p2:
            return i, x
for num, den in ((10, 3), (6479, 2000)):
    longest = (0, 0)
    for n in range(2, 1 << 22):
        r = corridor_first_cross(n, 1, num, den)
        if r:
            assert r[1] < n                                     # every one falls below its start
            longest = max(longest, (r[0], -n))
    assert longest == (24, -4086779)
fail5 = [n for n in range(2, 10 ** 5 + 1)
         if (r := corridor_first_cross(n, 5, 10, 3)) and r[1] >= n]
assert fail5 == [5, 23, 103]
show("corridor: longest first crossing below 2^22 (both caps), 3x + 5 failures", (24, 4086779, fail5))

print("all checks passed")
