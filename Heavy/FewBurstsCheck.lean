/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Bursts
public import Collatz.ParadoxGap
public import Collatz.Parity

/-!
# No paradoxical sequence has at most two bursts: the two computations and why they suffice

A paradoxical sequence of length `j` with at most two bursts, least term `m` among its first `j`
terms and `q` odd steps satisfies

* `2 ^ (j * 25) ≤ (m + 1) ^ 320` (`Bursts.two_pow_le_of_shortBursts_le'` with `R = 2`);
* `2 ^ j * m ^ q ≤ (3 * m + 1) ^ q` (`paradoxical_inequalities`, the inequality of Rozier and
  Terracol behind `isParadoxical_min_le_of_logGap`), with `3 ^ q < 2 ^ j`;
* `(y + 1) ^ 25 ≤ (m + 1) ^ 64` for each of its terms `y` (`Bursts.growth_of_shortBursts_le`).

**Lengths.** The first two leave only lengths up to 149 and least terms up to 3342, for every
length up to 55,751 (`cert_sound`, checked length by length by `certRun`; a length is excluded
by `(3 * M + 1) ^ q* < 2 ^ j * M ^ q*` at the lower bound `M = 2 ^ ⌊25 j / 320⌋ - 1` on `m`, or,
for large `M`, by the linearized form `2 * q* * 3 ^ q* < 3 * M * (2 ^ j - 3 ^ q*)`, where `q*` is
the largest `q` with `3 ^ q < 2 ^ j`). Longer sequences are excluded by
`isParadoxical_length_of_shortBursts_le` (in `Heavy/FewBursts.lean`).

**Search.** Then every term is below `searchBound = 1051451208`, and a depth-first search over
parity vectors (the Terras tree) finds no paradoxical sequence of at most 149 steps with at most
two bursts among those numbers (`run`, `run_sound`). A node of depth `k` is a parity vector of
length `k`, given by its least realizer `r < 2 ^ k`; the numbers with that vector are the
`r + 2 ^ k * u`, whose `k`-th term is `shortIter k r + 3 ^ q * u` (Terras's periodicity theorem,
`shortIter_add_two_pow_mul`).
-/

@[expose] public section

namespace Collatz

namespace FewBursts

open CollatzDescent (iterate oddCount)

/-! ## Arithmetic -/

/-- `(x + 1) ^ k * x ≤ x ^ k * (x + 2 * k)` when `2 * k ≤ x + 2`: the bound
`(1 + 1 / x) ^ k ≤ 1 + 2 * k / x`, cleared of denominators. -/
theorem bernoulli : ∀ k x : ℕ, 2 * k ≤ x + 2 → (x + 1) ^ k * x ≤ x ^ k * (x + 2 * k)
  | 0, x, _ => by simp
  | k + 1, x, h => by
    have ih := bernoulli k x (by omega)
    have h2 : (x + 1) * (x + 2 * k) ≤ x * (x + 2 * (k + 1)) := by nlinarith
    calc (x + 1) ^ (k + 1) * x = (x + 1) * ((x + 1) ^ k * x) := by ring
      _ ≤ (x + 1) * (x ^ k * (x + 2 * k)) := Nat.mul_le_mul_left _ ih
      _ = x ^ k * ((x + 1) * (x + 2 * k)) := by ring
      _ ≤ x ^ k * (x * (x + 2 * (k + 1))) := Nat.mul_le_mul_left _ h2
      _ = x ^ (k + 1) * (x + 2 * (k + 1)) := by ring

/-- The inequality `2 ^ j * m ^ q ≤ (3 * m + 1) ^ q` passes to smaller `m`. -/
theorem mono_m {j q M m : ℕ} (hM : 1 ≤ M) (hMm : M ≤ m) (h : 2 ^ j * m ^ q ≤ (3 * m + 1) ^ q) :
    2 ^ j * M ^ q ≤ (3 * M + 1) ^ q := by
  have h1 : ((3 * m + 1) * M) ^ q ≤ ((3 * M + 1) * m) ^ q :=
    Nat.pow_le_pow_left (by nlinarith) q
  rw [mul_pow, mul_pow] at h1
  have hm : 0 < m ^ q := Nat.pow_pos (by omega)
  have h2 : 2 ^ j * M ^ q * m ^ q ≤ (3 * M + 1) ^ q * m ^ q := by
    calc 2 ^ j * M ^ q * m ^ q = 2 ^ j * m ^ q * M ^ q := by ring
      _ ≤ (3 * m + 1) ^ q * M ^ q := Nat.mul_le_mul_right _ h
      _ ≤ (3 * M + 1) ^ q * m ^ q := h1
  exact Nat.le_of_mul_le_mul_right h2 hm

/-- … and to larger `q`. -/
theorem mono_q {j q qs M : ℕ} (hq : q ≤ qs) (h : 2 ^ j * M ^ q ≤ (3 * M + 1) ^ q) :
    2 ^ j * M ^ qs ≤ (3 * M + 1) ^ qs := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  calc 2 ^ j * M ^ (q + d) = 2 ^ j * M ^ q * M ^ d := by ring
    _ ≤ (3 * M + 1) ^ q * (3 * M + 1) ^ d := Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) d)
    _ = (3 * M + 1) ^ (q + d) := by ring

/-! ## The certificates for the lengths -/

/-- The lower bound `2 ^ ⌊25 j / 320⌋ - 1` on the least term that `2 ^ (j * 25) ≤ (m + 1) ^ 320`
gives. -/
def lowM (j : ℕ) : ℕ := 2 ^ (25 * j / 320) - 1

set_option exponentiation.threshold 400 in
theorem lowM_le {j m : ℕ} (h : 2 ^ (j * 25) ≤ (m + 1) ^ 320) : lowM j ≤ m := by
  unfold lowM
  have h3 : (2 ^ (25 * j / 320)) ^ 320 ≤ 2 ^ (j * 25) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm j 25]; exact Nat.div_mul_le_self _ _)
  generalize 2 ^ (25 * j / 320) = P at h3 ⊢
  by_contra hc
  have h1 : m + 1 < P := by omega
  have h2 : (m + 1) ^ 320 < P ^ 320 := Nat.pow_lt_pow_left h1 (by omega)
  omega

/-- The certificate for a length `j`, with `q = q*` the largest `q` with `3 ^ q < 2 ^ j`,
`p2 = 2 ^ j` and `p3 = 3 ^ q`: the length is excluded (linearized or exact form), or it is at most
149 and the least term is at most 3342. -/
def certOk (j q p2 p3 : ℕ) : Bool :=
  (Nat.ble 1 q && Nat.ble 1 (lowM j) && Nat.ble (2 * q) (3 * lowM j + 2) &&
      Nat.blt (2 * q * p3) (3 * lowM j * (p2 - p3))) ||
    (Nat.ble 1 (lowM j) && Nat.ble j 400 &&
      Nat.blt ((3 * lowM j + 1) ^ q) (p2 * lowM j ^ q)) ||
    (Nat.ble j 149 && Nat.blt ((3 * 3343 + 1) ^ q) (p2 * 3343 ^ q))

theorem cert_sound {j qs q m : ℕ} (hc : certOk j qs (2 ^ j) (3 ^ qs) = true)
    (hqs1 : 3 ^ qs < 2 ^ j) (hqs2 : 2 ^ j ≤ 3 ^ (qs + 1)) (hq : 3 ^ q < 2 ^ j)
    (hg : 2 ^ (j * 25) ≤ (m + 1) ^ 320) (hp : 2 ^ j * m ^ q ≤ (3 * m + 1) ^ q) :
    j ≤ 149 ∧ m ≤ 3342 := by
  have hqq : q ≤ qs := by
    by_contra h
    have : 3 ^ (qs + 1) ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlow := lowM_le hg
  unfold certOk at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  rcases hc with ((⟨⟨⟨_, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, _⟩, h3⟩) | ⟨h1, h2⟩)
  · exfalso
    have e := mono_q hqq (mono_m h2 hlow hp)
    have b := bernoulli qs (3 * lowM j) h3
    generalize lowM j = M at e b h2 h4
    have hMq : 0 < M ^ qs := Nat.pow_pos (by omega)
    have h5 : 2 ^ j * (3 * M) * M ^ qs ≤ 3 ^ qs * (3 * M + 2 * qs) * M ^ qs := by
      calc 2 ^ j * (3 * M) * M ^ qs = 2 ^ j * M ^ qs * (3 * M) := by ring
        _ ≤ (3 * M + 1) ^ qs * (3 * M) := Nat.mul_le_mul_right _ e
        _ ≤ (3 * M) ^ qs * (3 * M + 2 * qs) := b
        _ = 3 ^ qs * (3 * M + 2 * qs) * M ^ qs := by ring
    have h6 := Nat.le_of_mul_le_mul_right h5 hMq
    generalize 2 ^ j = A at h6 h4 hqs1
    generalize 3 ^ qs = B at h6 h4 hqs1
    have h7 : 3 * M * (A - B) + 3 * M * B = 3 * M * A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hqs1.le]
    have h8 : A * (3 * M) = 3 * M * A := Nat.mul_comm _ _
    have h9 : B * (3 * M + 2 * qs) = 3 * M * B + 2 * qs * B := by ring
    omega
  · exfalso
    have e := mono_q hqq (mono_m h1 hlow hp)
    omega
  · refine ⟨h1, ?_⟩
    by_contra hc
    have e := mono_q hqq (mono_m (M := 3343) (by norm_num) (by omega) hp)
    omega

/-- The certificates of the lengths `j, j + 1, …, j + f - 1`, with `q*`, `2 ^ j` and `3 ^ q*`
carried along: `q*` goes up by one exactly when `3 ^ (q* + 1) < 2 ^ (j + 1)`. -/
def certRun : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, j, q, p2, p3 =>
    Nat.blt p3 p2 && Nat.ble p2 (3 * p3) && certOk j q p2 p3 &&
      (if Nat.blt (3 * p3) (2 * p2) then certRun f (j + 1) (q + 1) (2 * p2) (3 * p3)
       else certRun f (j + 1) q (2 * p2) p3)

theorem certRun_sound : ∀ f j q, certRun f j q (2 ^ j) (3 ^ q) = true →
    ∀ j', j ≤ j' → j' < j + f →
      ∃ qs, 3 ^ qs < 2 ^ j' ∧ 2 ^ j' ≤ 3 ^ (qs + 1) ∧ certOk j' qs (2 ^ j') (3 ^ qs) = true
  | 0, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | f + 1, j, q, h, j', h1, h2 => by
    simp only [certRun, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨q, ha, by rw [pow_succ]; omega, hc⟩
    · have e2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have e3 : 3 * 3 ^ q = 3 ^ (q + 1) := by rw [pow_succ]; ring
      split at hd
      · rw [e2, e3] at hd
        exact certRun_sound f (j + 1) (q + 1) hd j' (by omega) (by omega)
      · rw [e2] at hd
        exact certRun_sound f (j + 1) q hd j' (by omega) (by omega)

/-! ## The search -/

/-- Every term of the sequences that are left is below this bound: `3343 ^ 64 ≤ 1051451208 ^ 25`. -/
def searchBound : ℕ := 1051451208

/-- A node of the search: a parity vector of length `k`, given by its least realizer `r < 2 ^ k`,
with `p2 = 2 ^ k`, `c = shortIter k r`, `q = shortOdd k r`, `p3 = 3 ^ q`, `b = shortBursts k r` and
`l` the parity of the term before `c` (0 if `k = 0`). -/
structure Node where
  k : ℕ
  p2 : ℕ
  r : ℕ
  c : ℕ
  q : ℕ
  p3 : ℕ
  b : ℕ
  l : ℕ
deriving DecidableEq

/-- The child of a node whose next parity bit of the realizer is `bit`. -/
def child (nd : Node) (bit : ℕ) : Node :=
  let rr := nd.r + bit * nd.p2
  let cc := nd.c + bit * nd.p3
  let p := cc % 2
  ⟨nd.k + 1, 2 * nd.p2, rr, (cc + p * (2 * cc + 1)) / 2, nd.q + p, nd.p3 + 2 * p * nd.p3,
    nd.b + p * (1 - nd.l), p⟩

/-- A child is kept unless its least realizer or its last term is at least `searchBound`, or it
has more than two bursts. -/
def survives (nd : Node) : Bool :=
  Nat.blt nd.r searchBound && Nat.ble nd.b 2 && Nat.blt nd.c searchBound

def push (nd : Node) (s : List Node) : List Node :=
  if survives nd then nd :: s else s

/-- No number with the parity vector of the node starts a paradoxical sequence of exactly `k`
steps: with `n = r + 2 ^ k * u`, that would need `3 ^ q < 2 ^ k`, `r ≤ c` and
`(2 ^ k - 3 ^ q) * u ≤ c - r`, with `u ≥ 1` if `r ≤ 2`. -/
def nodeOk (nd : Node) : Bool :=
  Nat.ble nd.p2 nd.p3 || Nat.blt nd.c nd.r ||
    (Nat.ble nd.r 2 && Nat.blt (nd.c - nd.r) (nd.p2 - nd.p3))

/-- `f` steps of the depth-first search with the stack `s`: `none` if a node fails its check,
otherwise the stack that is left. Nodes of depth 149 have no children. -/
def run : ℕ → List Node → Option (List Node)
  | 0, s => some s
  | _ + 1, [] => some []
  | f + 1, nd :: s =>
    if nodeOk nd then
      if Nat.ble 149 nd.k then run f s
      else run f (push (child nd 0) (push (child nd 1) s))
    else none

/-- What a node stands for. -/
def Valid (nd : Node) : Prop :=
  nd.p2 = 2 ^ nd.k ∧ nd.p3 = 3 ^ nd.q ∧ nd.r < 2 ^ nd.k ∧ nd.c = shortIter nd.k nd.r ∧
    nd.q = shortOdd nd.k nd.r ∧ nd.b = shortBursts nd.k nd.r ∧
    ((nd.k = 0 ∧ nd.l = 0) ∨ ∃ k', nd.k = k' + 1 ∧ nd.l = shortIter k' nd.r % 2)

/-- What the search shows about a node. -/
def Covered (nd : Node) : Prop :=
  ∀ n j, n % 2 ^ nd.k = nd.r → nd.k ≤ j → j ≤ 149 →
    (∀ i, i ≤ j → shortIter i n < searchBound) → shortBursts j n ≤ 2 → ¬ IsParadoxical n j

/-! ### The burst count, one term at a time -/

theorem shortBursts_one (n : ℕ) : shortBursts 1 n = if n % 2 = 1 then 1 else 0 := by
  show (if n % 2 = 1 ∧ (0 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) + 0 = _
  by_cases h : n % 2 = 1 <;> simp [h]

theorem shortBursts_snoc : ∀ k n, shortBursts (k + 2) n = shortBursts (k + 1) n +
    (if shortIter (k + 1) n % 2 = 1 ∧ shortIter k n % 2 = 0 then 1 else 0)
  | 0, n => by
    rw [Bursts.shortBursts_succ 1, shortBursts_one, shortBursts_one]
    show _ + _ = _ + (if shortStep n % 2 = 1 ∧ n % 2 = 0 then 1 else 0)
    split <;> split <;> split <;> split <;> omega
  | k + 1, n => by
    have e1 : shortBursts (k + 1 + 2) n =
        (if n % 2 = 1 ∧ (k + 2 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 2) (shortStep n) := rfl
    have e2 : shortBursts (k + 1 + 1) n =
        (if n % 2 = 1 ∧ (k + 1 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 1) (shortStep n) := rfl
    have e3 : shortIter (k + 1 + 1) n = shortIter (k + 1) (shortStep n) := rfl
    have e4 : shortIter (k + 1) n = shortIter k (shortStep n) := rfl
    rw [e1, e2, e3, e4, shortBursts_snoc k (shortStep n)]
    clear e1 e2 e3 e4
    split_ifs <;> omega

theorem shortBursts_congr : ∀ k n m, (∀ i, i < k → shortIter i n % 2 = shortIter i m % 2) →
    shortBursts k n = shortBursts k m
  | 0, _, _, _ => rfl
  | k + 1, n, m, h => by
    rw [Bursts.shortBursts_succ, Bursts.shortBursts_succ,
      shortBursts_congr k (shortStep n) (shortStep m) (fun i hi => h (i + 1) (by omega))]
    have h0 : n % 2 = m % 2 := h 0 (by omega)
    by_cases hk : k = 0
    · subst hk
      simp only [true_or, and_true, h0]
    · have h1 : shortStep n % 2 = shortStep m % 2 := h 1 (by omega)
      simp only [hk, false_or, h0, h1]

/-! ### One node -/

theorem child_valid {nd : Node} (hv : Valid nd) {bit : ℕ} (hbit : bit ≤ 1) :
    Valid (child nd bit) := by
  obtain ⟨k, p2, r, c, q, p3, b, l⟩ := nd
  obtain ⟨hp2, hp3, hr, hc, hq, hb, hl⟩ := hv
  simp only at hp2 hp3 hr hc hq hb hl
  subst hp2 hp3 hc hq hb
  simp only [Valid, child]
  -- the `k`-th term of the realizer `r + bit * 2 ^ k`
  have hIk : shortIter k (r + bit * 2 ^ k) = shortIter k r + bit * 3 ^ shortOdd k r := by
    rw [Nat.mul_comm bit (2 ^ k), shortIter_add_two_pow_mul, Nat.mul_comm]
  have hOk : shortOdd k (r + bit * 2 ^ k) = shortOdd k r := by
    rw [Nat.mul_comm bit (2 ^ k), shortOdd_add_two_pow_mul]
  have hmod : (r + bit * 2 ^ k) % 2 ^ k = r % 2 ^ k := by
    rw [Nat.mul_comm bit (2 ^ k), Nat.add_mul_mod_self_left]
  have hpar : ∀ i, i < k → shortIter i (r + bit * 2 ^ k) % 2 = shortIter i r % 2 :=
    (forall_parity_eq_iff_mod_eq k _ r).mpr hmod
  generalize hcc : shortIter k r + bit * 3 ^ shortOdd k r = cc at hIk
  have hp : cc % 2 = 0 ∨ cc % 2 = 1 := Nat.mod_two_eq_zero_or_one cc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ, Nat.mul_comm]
  · rcases hp with h | h <;> rw [h] <;> ring
  · rw [pow_succ]
    rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> omega
  · rw [StoppingTime.shortIter_succ, hIk]
    unfold shortStep
    rcases hp with h | h <;> rw [h] <;> split <;> omega
  · rw [StoppingTime.shortOdd_succ, hOk, hIk]
    rcases hp with h | h <;> rw [h] <;> simp
  · rcases hl with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩
    · rw [shortBursts_one]
      have : r + bit * 2 ^ 0 = cc := by rw [← hIk]; rfl
      rw [this]
      show 0 + cc % 2 * (1 - 0) = _
      rcases hp with h | h <;> rw [h] <;> simp
    · rw [shortBursts_snoc, shortBursts_congr (k' + 1) (r + bit * 2 ^ (k' + 1)) r hpar, hIk,
        hpar k' (by omega)]
      have hl2 : shortIter k' r % 2 = 0 ∨ shortIter k' r % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hp with h | h <;> rcases hl2 with h' | h' <;> rw [h, h'] <;> simp
  · right
    exact ⟨k, rfl, by rw [hIk]⟩

theorem node_covered {nd : Node} (hv : Valid nd) (hok : nodeOk nd = true)
    (hch : nd.k < 149 → ∀ bit, bit ≤ 1 → survives (child nd bit) = true →
      Covered (child nd bit)) : Covered nd := by
  intro n j hmod hkj hj hterms hbur hpar
  obtain ⟨hp2, hp3, hr, hc, hq, hb, hl⟩ := hv
  have hdiv := Nat.mod_add_div n (2 ^ nd.k)
  rw [hmod] at hdiv
  generalize hu : n / 2 ^ nd.k = u at hdiv
  rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
  · -- A sequence of exactly `k` steps.
    obtain ⟨h2, h3, hle⟩ := hpar
    rw [← hdiv, shortIter_add_two_pow_mul, ← hc, ← hq] at hle
    rw [← hdiv, shortOdd_add_two_pow_mul, ← hq] at h3
    rw [← hdiv] at h2
    unfold nodeOk at hok
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    rw [hp2, hp3] at hok
    generalize 2 ^ nd.k = A at hok h3 hle h2
    generalize 3 ^ nd.q = B at hok h3 hle
    have hBA : B * u ≤ A * u := Nat.mul_le_mul_right _ h3.le
    have hsub : (A - B) * u = A * u - B * u := Nat.sub_mul _ _ _
    rcases hok with (h | h) | ⟨h4, h5⟩
    · omega
    · omega
    · have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · subst h0; omega
        · exact h0
      have : A - B ≤ (A - B) * u := Nat.le_mul_of_pos_right _ hu1
      omega
  · -- A longer sequence: it is covered by the child of its next parity bit.
    have hk : nd.k < 149 := by omega
    have hbit : u % 2 ≤ 1 := by omega
    have hcv := child_valid ⟨hp2, hp3, hr, hc, hq, hb, hl⟩ hbit
    obtain ⟨-, -, hr', hc', -, hb', -⟩ := hcv
    have hmod' : n % 2 ^ (nd.k + 1) = (child nd (u % 2)).r := by
      rw [Nat.mod_pow_succ, hmod, hu]
      show nd.r + 2 ^ nd.k * (u % 2) = nd.r + u % 2 * nd.p2
      rw [hp2, Nat.mul_comm]
    have hck : (child nd (u % 2)).k = nd.k + 1 := rfl
    rw [hck] at hr' hc' hb'
    -- The parities of `n` and of the child's realizer agree up to index `k`.
    have hpar' : ∀ i, i < nd.k + 1 →
        shortIter i n % 2 = shortIter i (child nd (u % 2)).r % 2 :=
      (forall_parity_eq_iff_mod_eq (nd.k + 1) n _).mpr (by rw [hmod', Nat.mod_eq_of_lt hr'])
    have hdiv' := Nat.mod_add_div n (2 ^ (nd.k + 1))
    rw [hmod'] at hdiv'
    have hsurv : survives (child nd (u % 2)) = true := by
      unfold survives
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := hterms 0 (Nat.zero_le _)
        have : n % 2 ^ (nd.k + 1) ≤ n := Nat.mod_le _ _
        show _ < searchBound
        rw [← hmod']
        exact lt_of_le_of_lt this (by assumption)
      · rw [hb', ← shortBursts_congr (nd.k + 1) n _ hpar']
        exact (Bursts.shortBursts_mono (by omega) n).trans hbur
      · have h1 := hterms (nd.k + 1) (by omega)
        rw [← hdiv', shortIter_add_two_pow_mul] at h1
        rw [hc']
        omega
    exact hch hk (u % 2) hbit hsurv n j hmod' (by rw [hck]; omega) hj hterms hbur hpar

/-! ### The stack -/

def AllValid (s : List Node) : Prop := ∀ nd, nd ∈ s → Valid nd

def AllCovered (s : List Node) : Prop := ∀ nd, nd ∈ s → Covered nd

theorem push_valid {nd : Node} {s : List Node} (h : Valid nd) (hs : AllValid s) :
    AllValid (push nd s) := by
  unfold push
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact hs x hx
  · exact hs

theorem push_covered {nd : Node} {s : List Node} (h : AllCovered (push nd s)) :
    AllCovered s ∧ (survives nd = true → Covered nd) := by
  unfold push at h
  split at h
  · exact ⟨fun x hx => h x (List.mem_cons_of_mem _ hx), fun _ => h nd List.mem_cons_self⟩
  · rename_i hs
    exact ⟨h, fun h' => absurd h' hs⟩

theorem run_sound : ∀ f s s', AllValid s → run f s = some s' →
    AllValid s' ∧ (AllCovered s' → AllCovered s)
  | 0, s, s', hv, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨hv, id⟩
  | f + 1, [], s', _, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => absurd h List.not_mem_nil, id⟩
  | f + 1, nd :: s, s', hv, h => by
    have hnd : Valid nd := hv nd List.mem_cons_self
    have hs : AllValid s := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    simp only [run] at h
    split at h
    · rename_i hok
      split at h
      · rename_i hk
        obtain ⟨hv', himp⟩ := run_sound f s s' hs h
        refine ⟨hv', fun hc x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact node_covered hnd hok (fun hlt => absurd hlt (by simp at hk; omega))
        · exact himp hc x hx
      · rename_i hk
        have ht : AllValid (push (child nd 0) (push (child nd 1) s)) :=
          push_valid (child_valid hnd (by omega)) (push_valid (child_valid hnd le_rfl) hs)
        obtain ⟨hv', himp⟩ := run_sound f _ s' ht h
        refine ⟨hv', fun hc => ?_⟩
        obtain ⟨h1, h0⟩ := push_covered (himp hc)
        obtain ⟨hs', h1'⟩ := push_covered h1
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine node_covered hnd hok (fun _ bit hbit hsv => ?_)
          rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl
          · exact h0 hsv
          · exact h1' hsv
        · exact hs' x hx
    · exact absurd h (by simp)

/-- One run of the search, as it is used: from the stack it leaves to the stack it starts with. -/
theorem run_chain {f : ℕ} {s s' : List Node} (h : run f s = some s')
    (hc : AllValid s' → AllCovered s') (hv : AllValid s) : AllCovered s :=
  let ⟨hv', himp⟩ := run_sound f s s' hv h
  himp (hc hv')

theorem allCovered_nil : AllCovered [] := fun _ h => absurd h List.not_mem_nil

/-- The root of the search: the empty parity vector. -/
def root : Node := ⟨0, 1, 0, 0, 0, 1, 0, 0⟩

theorem allValid_root : AllValid [root] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨rfl, rfl, by decide, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

end FewBursts

end Collatz
