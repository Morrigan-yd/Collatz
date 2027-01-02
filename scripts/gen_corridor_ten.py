#!/usr/bin/env python3
# Copyright (c) 2026 Morrigan-yd. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate `Heavy/CorridorTenRuns.lean`: the kernel runs and the certificates behind
`coefficientStoppingTime_of_coefficient_le_ten_thirds` (no failure for the cap 10/3).

Everything is exact integer arithmetic; Lean's kernel checks every run and every certificate, so
a mistake here makes the build fail and cannot make it pass. The functions below mirror the Lean
definitions of `Heavy/CorridorCount.lean` (`fl`, `eR`, `eL`, `SL`, `SR`, `bound`, `convRun`) and
of `Heavy/CorridorDescent.lean` (`floorSum`).

What the script computes:

* the eligible offsets `eR j`, `eL j` for `1 <= j <= B = 8000` at the cap 10/3, with
  `fl j = floor(15601 j / 24727)`, which it checks to be `floor(j log_3 2)` there;
* the counts `|U_b|` (formula (8)) for `b = 100 g + 3`, `g < 80`, and for `b = B`, with
  `|U_B| <= 2^(B / 10)`;
* the cutoff: with `bp(s) = 100 ceil((10 s + 10) / 100) + 3 >= 10 s + 13`, the least `S` such
  that `bp(s) + cb(bp(s)) < 2^s` for the `B / 10` values `S <= s < S + B / 10`, where `cb(b)` is
  the count for `b < B` and `|U_B|` times the count at `b - B` from `B` on;
* the enclosures of `2^P log 2` and `2^P log 3` by floor sums (`P`, `N2`, `N5`);
* the Farey descent from `t <= 2^S - 1`: at each step the Farey neighbours `a/D < log_3 2 < c/e`
  of order `T` (from the continued fraction of `log_3 2`, certified by the enclosures), the
  ceiling `sigma = floor(a 2^P / (3 (D L2lo - a L3hi)))`, the least `b` with
  `10 (4 sigma + T) <= 12 2^b`, and `T' = b + |U_b|`, until `T' < 1539`.

Usage: python3 scripts/gen_corridor_ten.py Heavy/CorridorTenRuns.lean
"""

import sys

NUM, DEN = 10, 3
FL_P, FL_Q = 15601, 24727
B, W, G = 8000, 800, 100
RUN = 100          # values of s per cutoff run
LENGTH_BOUND = 1539


def fl(j):
    return j * FL_P // FL_Q


def tables():
    for j in range(1, B + 1):
        f = fl(j)
        assert 3 ** f < 2 ** j < 3 ** (f + 1), j
    eR = [0] + [1 if DEN * 3 ** (fl(j) + 2) <= NUM * 2 ** j else 0 for j in range(1, B + 1)]
    eL = [0] + [1 if 3 * DEN * 2 ** u <= NUM * 3 ** fl(u) else 0 for u in range(1, B + 1)]
    SR, SL = [0], [0]
    for j in range(1, B + 1):
        SR.append(SR[-1] + eR[j])
        SL.append(SL[-1] + eL[j])
    return eR, eL, SL, SR


EGR, EGL, SL, SR = tables()


def bound(b):
    return sum(1 << (SL[i] + SR[b - i]) for i in range(b + 1))


def conv_run(b, V):
    """Mirror of `convRun 10 3 b V (b + 1) 0 0 (SR b) 0`."""
    i, sl, sr, acc = 0, 0, SR[b], 0
    for f in range(b, -1, -1):
        t = acc + (1 << (sl + sr))
        if t > V:
            return False
        if f == 0:
            return sr == 0 and t == V
        if EGR[b - i] > sr:
            return False
        i, sl, sr, acc = i + 1, sl + EGL[i + 1], sr - EGR[b - i], t
    return False


def bp(s):
    return G * ((10 * s + 10 + G - 1) // G) + 3


def floor_sum(k, P, N):
    return sum((2 ** P * 2) // ((2 * n + 1) * k ** (2 * n + 1)) for n in range(N))


def least_terms(k, P):
    N = 0
    while not (2 ** P * 2 * k ** 2 <= (k ** 2 - 1) * (2 * N + 1) * k ** (2 * N + 1)):
        N += 1
    return N


def cf(p, q, limit=100000):
    out = []
    while q and len(out) < limit:
        a, r = divmod(p, q)
        out.append(a)
        p, q = q, r
    return out


def farey(T, enc):
    """Farey neighbours a/D < alpha < c/e (c D - a e = 1, D, e <= T < D + e) of
    alpha = log_3 2 = log 2 / log 3, from the common prefix of the continued fractions of the
    ends of the certified interval [L2lo / L3hi, L2hi / L3lo]."""
    L2lo, L2hi, L3lo, L3hi = enc
    c1, c2 = cf(L2lo, L3hi), cf(L2hi, L3lo)
    quot = []
    for x, y in zip(c1, c2):
        if x != y:
            break
        quot.append(x)
    quot = quot[:-1]
    p2, q2, p1, q1 = 0, 1, 1, 0
    convs = []
    for a in quot:
        p, q = a * p1 + p2, a * q1 + q2
        convs.append((p, q))
        p2, q2, p1, q1 = p1, q1, p, q
    k = max(i for i, (p, q) in enumerate(convs) if q <= T)
    assert k + 1 < len(convs), "continued fraction too short for T"
    pk, qk = convs[k]
    pm, qm = convs[k - 1] if k >= 1 else (1, 0)
    j = (T - qm) // qk
    pi, qi = pm + j * pk, qm + j * qk
    assert qi <= T < qi + qk
    lo, hi = ((pk, qk), (pi, qi)) if pk * qi < pi * qk else ((pi, qi), (pk, qk))
    (a, D), (c, e) = lo, hi
    assert c * D == a * e + 1 and D + e > T
    # the two sides, certified by the enclosures
    assert a * L3hi < D * L2lo, "lower side not certified"
    assert e * L2hi < c * L3lo, "upper side not certified"
    return a, D, c, e


def main():
    out_path = sys.argv[1]
    U = bound(B)
    assert U <= 2 ** W and B < 2 ** W
    assert conv_run(B, U)
    vs = [bound(G * g + 3) for g in range(B // G)]
    for g, V in enumerate(vs):
        assert conv_run(G * g + 3, V)

    def cb(b):
        return vs[(b - 3) // G] if b < B else U * vs[(b - B - 3) // G]

    # the cutoff
    last_bad, s, S = -1, 0, None
    while S is None:
        b = bp(s)
        assert b < 2 * B
        if not ((1 << s) > b + cb(b)):
            last_bad = s
        elif s - last_bad >= W:
            S = last_bad + 1
        s += 1
    # the enclosures: one precision for all steps
    P = 8 * ((2 * S + 96) // 8)
    N2, N5 = least_terms(3, P), least_terms(5, P)
    F3, F5 = floor_sum(3, P, N2), floor_sum(5, P, N5)
    enc = (F3, F3 + N2 + 1, F3 + F5, F3 + N2 + 1 + (F5 + N5 + 1))
    L2lo, L2hi, L3lo, L3hi = enc
    # the descent
    steps = []
    T = 2 ** S - 1
    while True:
        a, D, c, e = farey(T, enc)
        Gv = D * L2lo - a * L3hi
        sigma = a * 2 ** P // (3 * Gv)
        assert a * 2 ** P < 3 * (sigma + 1) * Gv
        b = 1
        while not (NUM * (4 * sigma + T) <= 4 * DEN * 2 ** b):
            b += 1
        assert b <= B
        V = bound(b)
        assert conv_run(b, V)
        Tn = b + V
        steps.append((T, a, D, c, e, sigma, b, V, Tn))
        assert Tn < T
        T = Tn
        if T < LENGTH_BOUND:
            break

    L = []
    w = L.append
    w("/-")
    w("Copyright (c) 2026 Morrigan-yd. All rights reserved.")
    w("Released under Apache 2.0 license as described in the file LICENSE.")
    w("-/")
    w("module")
    w("")
    w("public import Heavy.CorridorDescent")
    w("")
    w("/-!")
    w("# No failure for the cap 10/3: the computations and the certificates")
    w("")
    w("This file is generated by `scripts/gen_corridor_ten.py Heavy/CorridorTenRuns.lean`, which")
    w("mirrors the definitions of `Heavy/CorridorCount.lean` and `Heavy/CorridorDescent.lean`; the")
    w("kernel checks every run and every certificate, so the script need not be trusted.")
    w("")
    w("* `flRun_8000`: `fl j = ⌊j log_3 2⌋` for `1 ≤ j ≤ 8000`.")
    w("* `conv_ten_<b>`: the bound of Proposition 8 at the cap 10/3 for `b = 100 g + 3`, `g < 80`")
    w(f"  (the list `vTen`), for `b = {B}` (`|U_{B}| < 2 ^ {W}`) and at the lengths of the descent.")
    w(f"* `cutTenRun_<s>`: the cutoff for {S} ≤ s < {S + W}, with the lengths")
    w("  `bpTen s = 100 ⌈(10 s + 10) / 100⌉ + 3 ≥ 10 s + 13`; `card_cut_ten` extends it to every")
    w(f"  `s ≥ {S}` by the period {W} in `s` ({B} in the lengths), so a failure has its crossing")
    w(f"  before `2 ^ {S}` (`IsFailure.lt_two_pow_ten`).")
    w(f"* `logEnc_ten`: enclosures of `2 ^ {P} log 2` and `2 ^ {P} log 3` from {N2} and {N5} terms.")
    w(f"* `IsFailure.ten_descent`: {len(steps)} Farey steps, from `t < 2 ^ {S}` to `t ≤ {steps[-1][8]}`.")
    w("-/")
    w("")
    w("@[expose] public section")
    w("")
    w("namespace Collatz")
    w("")
    w("namespace Corridor")
    w("")
    w("theorem flRun_8000 : flRun 8000 = true := by decide +kernel")
    w("")
    w("theorem flOk_8000 : ∀ j, 1 ≤ j → j ≤ 8000 → FlOk j := flOk_of_flRun flRun_8000")
    w("")
    w("/-- The count bound for the cap 10/3 from a `convRun` certificate, for `b ≤ 8000`. -/")
    w("theorem card_ten_le {b V sr : ℕ} (hb : b ≤ 8000)")
    w("    (h : convRun 10 3 b V (b + 1) 0 0 sr 0 = true) : (corridorSet 10 3 b).card ≤ V := by")
    w("  rw [← bound_eq_of_convRun h]")
    w("  exact card_corridorSet_le_bound (by norm_num) (fun j h1 h2 => flOk_8000 j h1 (by omega))")
    w("")
    conv_lengths = [G * g + 3 for g in range(B // G)] + [B] + [st[6] for st in steps]
    seen = set()
    for b in conv_lengths:
        if b in seen:
            continue
        seen.add(b)
        V = bound(b)
        w(f"theorem conv_ten_{b} :")
        w(f"    convRun 10 3 {b} {V} ({b} + 1) 0 0 {SR[b]} 0 = true := by")
        w("  decide +kernel")
        w("")
    w(f"/-- `vTen.getD g 0 = |U_(100 g + 3)|` at the cap 10/3, for `g < {B // G}`. -/")
    w("def vTen : List ℕ :=")
    w("  [" + ",\n   ".join(str(V) for V in vs) + "]")
    w("")
    w(f"theorem card_le_vTen : ∀ g, g < {B // G} → (corridorSet 10 3 (100 * g + 3)).card ≤ vTen.getD g 0 := by")
    w("  intro g hg")
    w("  interval_cases g")
    for g in range(B // G):
        w(f"  · exact card_ten_le (by norm_num) conv_ten_{G * g + 3}")
    w("")
    w(f"/-- `|U_{B}|` at the cap 10/3. -/")
    w(f"def uTen : ℕ := {U}")
    w("")
    w(f"theorem card_le_uTen : (corridorSet 10 3 {B}).card ≤ uTen := card_ten_le le_rfl conv_ten_{B}")
    w("")
    w(f"theorem uTen_le : uTen ≤ 2 ^ {W} := by decide +kernel")
    w("")
    w("/-- The length used for `2 ^ s ≤ t < 2 ^ (s + 1)`: `100 ⌈(10 s + 10) / 100⌉ + 3`. -/")
    w("def bpTen (s : ℕ) : ℕ := 100 * ((10 * s + 109) / 100) + 3")
    w("")
    w("/-- The bound used for `|U_b|` at the lengths `bpTen s < 16000`. -/")
    w("def cbTen (b : ℕ) : ℕ :=")
    w(f"  if b < {B} then vTen.getD ((b - 3) / 100) 0 else uTen * vTen.getD ((b - {B + 3}) / 100) 0")
    w("")
    w("/-- Checks `bpTen s + cbTen (bpTen s) < 2 ^ s` for `f` consecutive values of `s`. -/")
    w("def cutTenRun : ℕ → ℕ → Bool")
    w("  | 0, _ => true")
    w("  | f + 1, s => Nat.blt (bpTen s + cbTen (bpTen s)) (2 ^ s) && cutTenRun f (s + 1)")
    w("")
    w("theorem cutTenRun_sound : ∀ f s, cutTenRun f s = true →")
    w("    ∀ s', s ≤ s' → s' < s + f → bpTen s' + cbTen (bpTen s') < 2 ^ s'")
    w("  | 0, _, _, _, _, h2 => absurd h2 (by omega)")
    w("  | f + 1, s, h, s', h1, h2 => by")
    w("    simp only [cutTenRun, Bool.and_eq_true, Nat.blt_eq] at h")
    w("    rcases Nat.eq_or_lt_of_le h1 with e | lt")
    w("    · rw [← e]; exact h.1")
    w("    · exact cutTenRun_sound f (s + 1) h.2 s' (by omega) (by omega)")
    w("")
    for s0 in range(S, S + W, RUN):
        w(f"theorem cutTenRun_{s0} : cutTenRun {RUN} {s0} = true := by decide +kernel")
        w("")
    w(f"theorem cut_ten_base (s : ℕ) (h1 : {S} ≤ s) (h2 : s < {S + W}) :")
    w("    bpTen s + cbTen (bpTen s) < 2 ^ s := by")
    for s0 in range(S, S + W - RUN, RUN):
        w(f"  rcases Nat.lt_or_ge s {s0 + RUN} with h | h")
        w(f"  · exact cutTenRun_sound {RUN} {s0} cutTenRun_{s0} s (by omega) (by omega)")
    s_last = S + W - RUN
    w(f"  exact cutTenRun_sound {RUN} {s_last} cutTenRun_{s_last} s (by omega) (by omega)")
    w("")
    w(f"theorem card_le_cbTen (s : ℕ) (h2 : s < {S + W}) :")
    w("    (corridorSet 10 3 (bpTen s)).card ≤ cbTen (bpTen s) := by")
    w("  unfold cbTen")
    w("  split")
    w("  · obtain ⟨g, hg, e⟩ : ∃ g, g < 80 ∧ bpTen s = 100 * g + 3 :=")
    w("      ⟨(bpTen s - 3) / 100, by unfold bpTen at *; omega, by unfold bpTen; omega⟩")
    w("    rw [e, show (100 * g + 3 - 3) / 100 = g by omega]")
    w("    exact card_le_vTen g hg")
    w("  · obtain ⟨g, hg, e⟩ : ∃ g, g < 80 ∧ bpTen s = 8000 + (100 * g + 3) :=")
    w("      ⟨(bpTen s - 8003) / 100, by unfold bpTen at *; omega, by unfold bpTen at *; omega⟩")
    w("    rw [e, show (8000 + (100 * g + 3) - 8003) / 100 = g by omega]")
    w("    exact (card_corridorSet_add_le 10 3 8000 _).trans")
    w("      (Nat.mul_le_mul card_le_uTen (card_le_vTen g hg))")
    w("")
    w("-- The proof compares with `2 ^ 800`; the elaborator's default limit on exponents is 256.")
    w("set_option exponentiation.threshold 2000 in")
    w(f"/-- `bpTen s + |U_(bpTen s)| < 2 ^ s` for every `s ≥ {S}`. -/")
    w(f"theorem card_cut_ten (s : ℕ) (hs : {S} ≤ s) :")
    w("    bpTen s + (corridorSet 10 3 (bpTen s)).card < 2 ^ s := by")
    w(f"  obtain ⟨k, s0, hs0, hs1, rfl⟩ : ∃ k s0, {S} ≤ s0 ∧ s0 < {S + W} ∧ s = s0 + {W} * k :=")
    w(f"    ⟨(s - {S}) / {W}, {S} + (s - {S}) % {W}, by omega, by omega, by omega⟩")
    w(f"  have e : bpTen (s0 + {W} * k) = {B} * k + bpTen s0 := by unfold bpTen; omega")
    w("  rw [e]")
    w(f"  have h1 := card_corridorSet_mul_add_le 10 3 {B} (bpTen s0) k")
    w("  have h2 : (corridorSet 10 3 8000).card ^ k * (corridorSet 10 3 (bpTen s0)).card ≤")
    w("      uTen ^ k * cbTen (bpTen s0) :=")
    w("    Nat.mul_le_mul (Nat.pow_le_pow_left card_le_uTen k) (card_le_cbTen s0 hs1)")
    w(f"  have h3 := tail_gen (B := {B}) uTen_le (by norm_num) (cut_ten_base s0 hs0 hs1) k")
    w("  omega")
    w("")
    w(f"-- The proof compares with `2 ^ {S}`; the elaborator's default limit on exponents is 256.")
    w("set_option exponentiation.threshold 2000 in")
    w(f"/-- **The cutoff for the cap 10/3.** A failure with distinct states before its crossing")
    w(f"has its crossing before `2 ^ {S}`. -/")
    w("theorem IsFailure.lt_two_pow_ten {m t : ℕ} (h : IsFailure 10 3 m t)")
    w(f"    (hd : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j) : t < 2 ^ {S} := by")
    w("  by_contra hc")
    w("  rw [not_lt] at hc")
    w("  have ht0 : t ≠ 0 := by")
    w(f"    have : 0 < 2 ^ {S} := by positivity")
    w("    omega")
    w("  have hs1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht0")
    w("  have hs2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t")
    w(f"  have hs : {S} ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) hc")
    w("  generalize Nat.log 2 t = s at hs1 hs2 hs")
    w("  have hseed := h.seed")
    w("  have h10 : t ^ 10 < 2 ^ (10 * s + 10) := by")
    w("    rw [show 10 * s + 10 = (s + 1) * 10 by ring, pow_mul]")
    w("    exact Nat.pow_lt_pow_left hs2 (by norm_num)")
    w("  have hY : 2 ^ (s + 1) ≤ 2 ^ (10 * s + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)")
    w("  have hbp : 2 ^ (10 * s + 13) ≤ 2 ^ bpTen s :=")
    w("    Nat.pow_le_pow_right (by norm_num) (by unfold bpTen; omega)")
    w("  have hsmall : ∀ i, i < t → shortIter i m < 2 ^ bpTen s := by")
    w("    refine h.lt_two_pow (M := m) (by norm_num) le_rfl (le_trans ?_ (Nat.mul_le_mul_left _ hbp))")
    w("    rw [show 10 * s + 13 = (10 * s + 10) + 3 by ring, pow_add]")
    w("    generalize 2 ^ (10 * s + 10) = Y at h10 hY ⊢")
    w("    generalize t ^ 10 = P at hseed h10")
    w("    norm_num")
    w("    omega")
    w("  have hlen := length_le_add_card hd hsmall h.low h.cap")
    w("  have hcut := card_cut_ten s hs")
    w("  omega")
    w("")
    w(f"theorem floorSum_ten_3 : floorSum 3 {P} {N2} = {F3} := by decide +kernel")
    w("")
    w(f"theorem floorSum_ten_5 : floorSum 5 {P} {N5} = {F5} := by decide +kernel")
    w("")
    w(f"/-- Enclosures of `2 ^ {P} log 2` and `2 ^ {P} log 3`. -/")
    w(f"theorem logEnc_ten : LogEnc {P} {L2lo} {L2hi} {L3lo} {L3hi} := by")
    w(f"  have h := logEnc_floorSum {P} {N2} {N5} (by decide +kernel) (by decide +kernel)")
    w("  rw [floorSum_ten_3, floorSum_ten_5] at h")
    w("  exact h")
    w("")
    for k, (T, a, D, c, e, sigma, b, V, Tn) in enumerate(steps, 1):
        w(f"/-- Farey step {k}: from `t ≤ {T}`. -/")
        w(f"theorem IsFailure.ten_step_{k} {{m t : ℕ}} (h : IsFailure 10 3 m t)")
        w("    (hd : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j)")
        w(f"    (ht : t ≤ {T}) : t ≤ {Tn} := by")
        w(f"  have hm := h.le_of_farey (T := {T}) (a := {a}) (D := {D}) (c := {c})")
        w(f"    (e := {e}) (σ := {sigma}) ht logEnc_ten")
        w("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        w("    (by decide +kernel)")
        w(f"  have := h.le_of_step hd (by norm_num) ht hm (b := {b}) (by decide +kernel)")
        w(f"    (card_ten_le (by norm_num) conv_ten_{b})")
        w("  omega")
        w("")
    w(f"-- The proof compares with `2 ^ {S}`; the elaborator's default limit on exponents is 256.")
    w("set_option exponentiation.threshold 2000 in")
    w(f"/-- **The descent for the cap 10/3**: a failure with distinct states has `t ≤ {steps[-1][8]}`. -/")
    w("theorem IsFailure.ten_descent {m t : ℕ} (h : IsFailure 10 3 m t)")
    w(f"    (hd : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j) : t ≤ {steps[-1][8]} := by")
    w("  have h0 := h.lt_two_pow_ten hd")
    w(f"  have h1 : t ≤ {steps[0][0]} := by")
    w(f"    have : (2 : ℕ) ^ {S} = {steps[0][0]} + 1 := by norm_num")
    w("    omega")
    for k in range(1, len(steps) + 1):
        w(f"  have h{k + 1} := h.ten_step_{k} hd h{k}")
    w(f"  exact h{len(steps) + 1}")
    w("")
    w("end Corridor")
    w("")
    w("end Collatz")
    text = "\n".join(L) + "\n"
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"S = {S}, P = {P}, N2 = {N2}, N5 = {N5}, |U_B| has {U.bit_length()} bits")
    for k, (T, a, D, c, e, sigma, b, V, Tn) in enumerate(steps, 1):
        print(f"step {k}: T has {T.bit_length()} bits, D {D.bit_length()}, sigma {sigma.bit_length()} bits, b = {b}, T' = {Tn}")


if __name__ == "__main__":
    main()
