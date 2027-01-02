/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsSearch

/-!
# The search over runs with the exact facts, for seven bursts

For a length `j` and `q = q*`, the largest `q` with `3 ^ q < 2 ^ j`, `search7` is a depth-first
search, checked by `decide +kernel`, which shows that no list of runs `RunConfig7 R q (2 ^ j) m L`
(`Heavy/FewBurstsBudget.lean`) exists for any least term `m` with `mlo ≤ m ≤ mhi`
(`search7_sound`). Besides the budget and `m + 1 ≤ B`, `RunConfig7` has the exact facts of the
window: `2 ^ a ∣ B` for every run, and at every gap but the one where the window wraps around,
`B / 2 ^ a` odd and the next run at the odd part of `3 ^ a * (B / 2 ^ a) - 1`, after at least one
halving (`SuccG`); the wrap (`WrapG`) is marked, exactly once (`Chain7 true`).

The search places the runs one after the other, in cyclic order from the least term, and branches
on the odd terms `a` of the next run (at most `⌊log₂ B⌋`), on whether the gap after it is the wrap
(while the wrap is still free), and on the admissible values of its `B`: the odd multiples of
`2 ^ a` if the gap is not the wrap, the multiples of `2 ^ a` if it is (`admLo`, `admHi`,
`admInc`). When there are at most `K` of them, each is a branch of its own (`singles`); then, if the
gap is not the wrap, the next `B` is known exactly (`oddPart`). Otherwise they are split into
dyadic cells (`dyadic`, with the cells from `th` on merged into one). The cell of the first run
(`First`) is carried along: every later `B` is at least its least value, and after the last run
the chain must come back into it, with the valuation of the first run (`closes`). A branch is cut
when

* the runs left cannot pay for the rest of the budget, the runs placed being counted with the
  least `B` of their cells: the cut of the six-burst search (`budgetCut`, `budgetCut_sound`), with
  the floor `mu = c₁ - 1` from the first run's cell in place of the least `m` searched;
* the runs left cannot reach the odd terms still missing (`reachOk`): each run has
  `a ≤ ⌊log₂ B⌋`, and the next `B` is at most `(3 ^ a * B + 2 ^ a) / 2 ^ (a + 1)`, with the
  halving, except at the wrap, where it is at most `3 ^ a * B / 2 ^ a`; the greedy bound
  `greedyG` is tried with the wrap at each place still possible (`greedyG_sound`, `reachOk_of`);
* for one of `LB` thresholds `2 ^ (L + 1)`, no split of the runs left into `s` low ones
  (`B < 2 ^ (L + 1)`, so `a ≤ L`) and `u` high ones passes both the reach, `s * L` plus the greedy
  bound without halvings for the high ones (`greedy0`), and the budget, with the factor of each run
  left below `3 ^ a * (mu + 1) / mu` if it is low and `3 ^ a * 2 ^ (L + 1) / (2 ^ (L + 1) - 1)` if
  it is high (`bandCut`, `band_reach`, `band_budget`, `bandCut_false`);
* `q` is reached but the chain does not come back into the first run's cell, or the budget fails,
  or more than `R` runs would be needed.

`th`, `K` and `LB` only affect the speed: every choice is sound. The nodes and the cells have fuel
and return `false` when it runs out; the other loops are bounded by their arguments. A subtree can
be checked in a declaration of its own: `node7` takes a list of states (`skip`) that it treats as
refuted, and `node7_sound` asks for a proof of each of them (`Refuted7`, `node7_refuted`).
`lengthOk7_of_search` and `start_le_of_budget7` connect the search to the lengths as
`lengthOk_of_search` and `start_le_of_budget` do for the six-burst search, with `window_runs7` in
place of `window_runs`. `search7_control` shows that the search keeps least terms that occur.

The budget is Rozier and Terracol's Theorem 4.2 grouped by runs; `2 ^ a ∣ B` is C. Hercher's
divisibility (2023, Lemma 8). The greedy bound without halvings (`greedy0`) is Polik9000's integer
chain (*run-growth bounds*, Lemma 4.3, `Ones(Z, r)`); its Lemma 4.4 leaves out the halving that
`greedyG` counts, which its test-only `exact_runs` follows.
-/

@[expose] public section

namespace Collatz

namespace FewBursts

/-! ## The functions -/

/-- `t` divided by 2 as long as it is even and positive, at most `f` times. -/
def oddPart : ℕ → ℕ → ℕ
  | 0, t => t
  | f + 1, t => bif Nat.beq (t % 2) 0 && Nat.blt 0 t then oddPart f (t >>> 1) else t

/-- The greedy bound on the odd terms of `r` runs from `B`, with the gap after each run halving
once (`3 ^ a * B + 2 ^ a` over `2 ^ (a + 1)`), except the gap after step `p - 1` if `p ≥ 1`,
which may have no halving. -/
def greedyG : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, B, p => bif Nat.blt B 2 then 0 else
      lg B + greedyG r (bif Nat.beq p 1 then (3 ^ lg B * B) >>> lg B
        else (3 ^ lg B * B + 2 ^ lg B) >>> (lg B + 1)) (p - 1)

/-- The greedy bound with no halving counted. -/
def greedy0 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | u + 1, B => bif Nat.blt B 2 then 0 else lg B + greedy0 u ((3 ^ lg B * B) >>> lg B)

/-- Some position `1 … i` of the weak gap lets `r` runs from `hi` reach `Q` odd terms. -/
def anyPat (r hi Q : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => Nat.ble Q (greedyG r hi (i + 1)) || anyPat r hi Q i

/-- The runs left can reach `Q` odd terms. -/
def reachOk (r hi Q : ℕ) (wl : Bool) : Bool :=
  Nat.ble Q (greedyG r hi 0) || (wl && anyPat r hi Q (r - 1))

/-- One split of the `r` runs left: `u` high ones (`B ≥ 2 ^ (L + 1) = bh`), `r - u` low ones. -/
def bandOne (P2 X N mu Q r L bh M u : ℕ) : Bool :=
  Nat.ble Q ((r - u) * L + greedy0 u M) &&
    Nat.blt (P2 * X * mu ^ (r - u) * (bh - 1) ^ u) (N * 3 ^ Q * (mu + 1) ^ (r - u) * bh ^ u)

/-- Some split `u ≤ i` passes both tests. -/
def bandAny (P2 X N mu Q r L bh M : ℕ) : ℕ → Bool
  | 0 => bandOne P2 X N mu Q r L bh M 0
  | u + 1 => bandOne P2 X N mu Q r L bh M (u + 1) || bandAny P2 X N mu Q r L bh M u

/-- The band cut, for the `i` bands `L = lg (mu + 1) + i - 1, …, lg (mu + 1)`: some band admits
no split. -/
def bandCut (P2 X N mu Q r hi : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    !(bandAny P2 X N mu Q r (lg (mu + 1) + i) (2 ^ (lg (mu + 1) + i + 1))
        (max hi ((3 ^ (lg (mu + 1) + i) * (2 ^ (lg (mu + 1) + i + 1) - 1)) >>> (lg (mu + 1) + i)))
        r) ||
      bandCut P2 X N mu Q r hi i

/-- The cell of the first run: its odd terms, the least and largest `B` of its cell, and
whether the gap after it is the weak one. -/
structure First where
  a : ℕ
  c : ℕ
  d : ℕ
  w : Bool

/-- The closing test: after the last run comes `B₁ = m + 1`, which the weak gap must have been
used before, and which must fit the first run's cell. -/
def closes (nxt : ℕ) (exact wl : Bool) (f : First) : Bool :=
  !wl && (bif exact then
    Nat.ble f.c nxt && Nat.ble nxt f.d && Nat.beq (nxt % 2 ^ f.a) 0 &&
      (f.w || Nat.beq ((nxt >>> f.a) % 2) 1) && (!(Nat.beq f.c f.d) || Nat.beq nxt f.c)
    else Nat.ble f.c nxt)

/-- The single values `c, c + inc, …` up to `d0`, with fuel. -/
def singles (body : ℕ → ℕ → Bool → Bool) (d0 inc : ℕ) : ℕ → ℕ → Bool
  | 0, c => Nat.blt d0 c
  | f + 1, c => Nat.blt d0 c || (body c c true && singles body d0 inc f (c + inc))

/-- The top of the cell from `c`: `d0` from `th` on, else the last admissible value with the bit
length of `c`. -/
def dyTop (th d0 inc c : ℕ) : ℕ :=
  bif Nat.ble th c then d0 else min d0 (c + (2 ^ (lg c + 1) - 1 - c) / inc * inc)

/-- The dyadic cells from `c` up to `d0`, with fuel. -/
def dyadic (body : ℕ → ℕ → Bool → Bool) (th d0 inc : ℕ) : ℕ → ℕ → Bool
  | 0, c => Nat.blt d0 c
  | f + 1, c => Nat.blt d0 c ||
      (body c (dyTop th d0 inc c) false && dyadic body th d0 inc f (dyTop th d0 inc c + inc))

/-- The admissible `B` in `[lo, hi]` for a run with `a` odd terms: the multiples of `2 ^ a`, or
its odd multiples (`odd`): from `c0` to `d0` in steps of `inc`. -/
def admLo (a lo : ℕ) (odd : Bool) : ℕ :=
  bif odd then (bif Nat.beq ((lo + 2 ^ a - 1) / 2 ^ a % 2) 0 then (lo + 2 ^ a - 1) / 2 ^ a + 1
    else (lo + 2 ^ a - 1) / 2 ^ a) * 2 ^ a
  else (lo + 2 ^ a - 1) / 2 ^ a * 2 ^ a

def admHi (a hi : ℕ) (odd : Bool) : ℕ :=
  bif odd then (bif Nat.beq (hi / 2 ^ a % 2) 0 then hi / 2 ^ a - 1 else hi / 2 ^ a) * 2 ^ a
  else hi / 2 ^ a * 2 ^ a

def admInc (a : ℕ) (odd : Bool) : ℕ := bif odd then 2 * 2 ^ a else 2 ^ a

/-- The cells of a run: single values if there are at most `K`, dyadic cells otherwise. -/
def cellsDo (body : ℕ → ℕ → Bool → Bool) (K th cf a lo hi : ℕ) (odd : Bool) : Bool :=
  Nat.blt (admHi a hi odd) (admLo a lo odd) ||
    bif Nat.ble ((admHi a hi odd - admLo a lo odd) / admInc a odd + 1) K then
      singles body (admHi a hi odd) (admInc a odd) (K + 1) (admLo a lo odd)
    else dyadic body th (admHi a hi odd) (admInc a odd) cf (admLo a lo odd)

/-- A search state. -/
structure S7 where
  k : ℕ
  S : ℕ
  X : ℕ
  N : ℕ
  lo : ℕ
  hi : ℕ
  wl : Bool
  mu : ℕ
  f : First

def firstEq (f g : First) : Bool :=
  Nat.beq f.a g.a && Nat.beq f.c g.c && Nat.beq f.d g.d && (f.w == g.w)

/-- Whether a state is in the list. -/
def inSkip7 (k S X N lo hi : ℕ) (wl : Bool) (mu : ℕ) (f : First) : List S7 → Bool
  | [] => false
  | s :: l => (Nat.beq s.k k && Nat.beq s.S S && Nat.beq s.X X && Nat.beq s.N N &&
      Nat.beq s.lo lo && Nat.beq s.hi hi && (s.wl == wl) && Nat.beq s.mu mu && firstEq s.f f) ||
      inSkip7 k S X N lo hi wl mu f l

/-- One cell `[c, d]` (a single value if `ex`) of a run with `a` odd terms and the gap `g`
after it: the closing test if the odd terms are used up, else the child state. -/
def cellBody (q P2 k S X N : ℕ) (wl : Bool) (mu : ℕ) (f : First) (a g : ℕ)
    (child : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → First → Bool) (c d : ℕ) (ex : Bool) : Bool :=
  bif Nat.beq (S + a) q then
    !(closes (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (c >>> a) - 1) (3 ^ a * (c >>> a) - 1) + 1
        else (3 ^ a * d + 2 ^ a * (2 ^ g - 1)) >>> (a + g)) (ex && Nat.beq g 1) (wl && Nat.beq g 1)
        (bif Nat.beq k 0 then ⟨a, c, d, Nat.beq g 0⟩ else f)) ||
      Nat.blt (N * (3 ^ a * c - 2 ^ a)) (P2 * (X * (c - 1)))
  else child (S + a) (X * (c - 1)) (N * (3 ^ a * c - 2 ^ a))
    (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (c >>> a) - 1) (3 ^ a * (c >>> a) - 1) + 1
      else (bif Nat.beq k 0 then c - 1 else mu) + 1)
    (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (c >>> a) - 1) (3 ^ a * (c >>> a) - 1) + 1
      else (3 ^ a * d + 2 ^ a * (2 ^ g - 1)) >>> (a + g))
    (wl && Nat.beq g 1) (bif Nat.beq k 0 then c - 1 else mu)
    (bif Nat.beq k 0 then ⟨a, c, d, Nat.beq g 0⟩ else f)

/-- The runs with `1 ≤ a ≤ amax` odd terms, the strong gap after them and, if it is still free,
the weak one. -/
def aLoop7 (q P2 K th cf k S X N lo hi : ℕ) (wl : Bool) (mu : ℕ) (f : First)
    (child : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → First → Bool) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    cellsDo (cellBody q P2 k S X N wl mu f (a + 1) 1 child) K th cf (a + 1) lo hi true &&
      (!wl || cellsDo (cellBody q P2 k S X N wl mu f (a + 1) 0 child) K th cf (a + 1) lo hi false) &&
      aLoop7 q P2 K th cf k S X N lo hi wl mu f child a

/-- A node of the search, with fuel. -/
def node7 (R q P2 K LB th cf : ℕ) (skip : List S7) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → First → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | fu + 1, k, S, X, N, lo, hi, wl, mu, f =>
    Nat.blt S q && (Nat.beq k R || Nat.blt hi (max lo (mu + 1)) ||
      budgetCut R q P2 mu k S X N || !reachOk (R - k) hi (q - S) wl ||
      bandCut P2 X N mu (q - S) (R - k) hi LB ||
      aLoop7 q P2 K th cf k S X N (max lo (mu + 1)) hi wl mu f
        (fun S' X' N' lo' hi' wl' mu' f' => inSkip7 (k + 1) S' X' N' lo' hi' wl' mu' f' skip ||
          node7 R q P2 K LB th cf skip fu (k + 1) S' X' N' lo' hi' wl' mu' f')
        (min (lg hi) (q - S)))

/-- The search for the least terms `mlo ≤ m ≤ mhi`. -/
def search7 (R q P2 K LB th cf mlo mhi : ℕ) (skip : List S7) : Bool :=
  node7 R q P2 K LB th cf skip (R + 1) 0 0 1 1 (mlo + 1) (mhi + 1) true mlo ⟨0, 0, 0, false⟩

/-! ## Arithmetic -/

theorem oddPart_eq : ∀ h f x t, 2 ^ h * x = t → x % 2 = 1 → h ≤ f → oddPart f t = x
  | 0, 0, x, t, ht, _, _ => by simp at ht; simp [oddPart, ht]
  | 0, f + 1, x, t, ht, hx, _ => by
    simp at ht; subst ht
    have : Nat.beq (x % 2) 0 = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega
    simp [oddPart, this]
  | h + 1, 0, _, _, _, _, hh => absurd hh (by omega)
  | h + 1, f + 1, x, t, ht, hx, hh => by
    have hx0 : 0 < x := by omega
    have ht2 : t % 2 = 0 := by rw [← ht, pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
    have htpos : 0 < t := by rw [← ht]; positivity
    have e1 : Nat.beq (t % 2) 0 = true := by rw [Nat.beq_eq]; exact ht2
    have e2 : Nat.blt 0 t = true := by rw [Nat.blt_eq]; exact htpos
    simp only [oddPart, e1, e2, Bool.and_self, Bool.cond_true]
    refine oddPart_eq h f x _ ?_ hx (by omega)
    rw [Nat.shiftRight_eq_div_pow, ← ht, pow_succ, pow_one]
    rw [show 2 ^ h * 2 * x = 2 ^ h * x * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]

/-- The strong gap bound `(3 ^ a * B + 2 ^ a) / 2 ^ (a + 1)` increases with `a`. -/
theorem div_pow_mono1 (x : ℕ) {a b : ℕ} (h : a ≤ b) :
    (3 ^ a * x + 2 ^ a) / 2 ^ (a + 1) ≤ (3 ^ b * x + 2 ^ b) / 2 ^ (b + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    refine Nat.le_trans (ih (by omega)) ?_
    have e : (3 ^ (a + d) * x + 2 ^ (a + d)) / 2 ^ (a + d + 1) =
        2 * (3 ^ (a + d) * x + 2 ^ (a + d)) / (2 * 2 ^ (a + d + 1)) :=
      (Nat.mul_div_mul_left _ _ (by norm_num)).symm
    rw [e, show a + (d + 1) = a + d + 1 by omega, show 2 * 2 ^ (a + d + 1) = 2 ^ (a + d + 1 + 1) by
      rw [pow_succ]; ring]
    apply Nat.div_le_div_right
    rw [pow_succ 3, pow_succ 2]
    nlinarith [Nat.zero_le (3 ^ (a + d) * x)]

/-- An exact gap is a strong one. -/
theorem gap1_of_succG {a B B' : ℕ} (h : SuccG a B B') (hB' : 1 ≤ B') : Gap1 a B B' := by
  obtain ⟨⟨u, hu⟩, -, -, t, ht1, ht⟩ := h
  have hpos : 0 < 2 ^ a := by positivity
  rw [hu, Nat.mul_div_cancel_left _ hpos] at ht
  unfold Gap1
  have h2 : 2 * (B' - 1) + 1 ≤ 3 ^ a * u := by
    rw [← ht]
    have : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    nlinarith
  rw [hu, pow_succ]
  have : 2 ^ a * (2 * (B' - 1) + 1) ≤ 2 ^ a * (3 ^ a * u) := Nat.mul_le_mul_left _ h2
  have e : B' = B' - 1 + 1 := by omega
  rw [e]
  nlinarith

theorem next_le_succ {a B B' : ℕ} (h : SuccG a B B') (hB' : 1 ≤ B') :
    B' ≤ (3 ^ a * B + 2 ^ a) / 2 ^ (a + 1) := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
  exact gap1_of_succG h hB'

theorem next_le_wrap {a B B' : ℕ} (h : WrapG a B B') : B' ≤ 3 ^ a * B / 2 ^ a := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
  exact h.2

theorem two_pow_le_of_dvd {a B : ℕ} (h : 2 ^ a ∣ B) (hB : 1 ≤ B) : 2 ^ a ≤ B :=
  Nat.le_of_dvd (by omega) h

theorem chain7_cons {w : Bool} {E : ℕ} {p : ℕ × ℕ} {L : List (ℕ × ℕ)} :
    Chain7 w E (p :: L) ↔ (SuccG p.1 p.2 (headB L E) ∧ Chain7 w E L) ∨
      (w = true ∧ WrapG p.1 p.2 (headB L E) ∧ Chain7 false E L) := by
  cases w <;> rfl

/-- Each run of a `Chain7` has `2 ^ a ∣ B`. -/
theorem Chain7.dvd : ∀ {w : Bool} {E : ℕ} {L : List (ℕ × ℕ)}, Chain7 w E L → ∀ x ∈ L,
    2 ^ x.1 ∣ x.2
  | _, _, [], _, _, hx => absurd hx (by simp)
  | w, E, p :: L, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases chain7_cons.mp h with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact h1.1
      · exact h1.1
    · rcases chain7_cons.mp h with ⟨-, h2⟩ | ⟨-, -, h2⟩
      · exact Chain7.dvd h2 x hx
      · exact Chain7.dvd h2 x hx

/-- A `Chain7` is a `Chain` of the six-burst search, to any lower target. -/
theorem Chain7.chain : ∀ {w : Bool} {E E' : ℕ} {L : List (ℕ × ℕ)}, E' ≤ E → 1 ≤ E' →
    (∀ x ∈ L, E' ≤ x.2) → Chain7 w E L → Chain w E' L
  | _, _, _, [], _, _, _, _ => trivial
  | w, E, E', p :: L, hE, hE1, hL, h => by
    have hL' : ∀ x ∈ L, E' ≤ x.2 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hhead : headB L E' ≤ headB L E ∧ 1 ≤ headB L E := by
      cases L with
      | nil => exact ⟨hE, by simp [headB]; omega⟩
      | cons x L => exact ⟨le_rfl, by have := hL' x (List.mem_cons_self ..); simp [headB]; omega⟩
    rcases chain7_cons.mp h with ⟨h1, h2⟩ | ⟨hw, h1, h2⟩
    · exact Or.inl ⟨gap1_mono (gap1_of_succG h1 hhead.2) hhead.1, Chain7.chain hE hE1 hL' h2⟩
    · exact Or.inr ⟨hw, gap0_mono h1.2 hhead.1, Chain7.chain hE hE1 hL' h2⟩

/-! ## The reach with halvings -/

/-- **Reach with halvings.** A list of at most `r` runs with `Chain7 w`, whose first run has
`B ≤ B0`, has at most `greedyG r B0 p` odd terms for `p = 0` or, if `w`, some `1 ≤ p < r`. -/
theorem greedyG_sound : ∀ (r : ℕ) (L : List (ℕ × ℕ)) (B0 E : ℕ) (w : Bool),
    (∀ x ∈ L, 1 ≤ x.1 ∧ 1 ≤ x.2) → Chain7 w E L → 1 ≤ E → L.length ≤ r → headB L E ≤ B0 →
    ∃ p, (p = 0 ∨ (w = true ∧ 1 ≤ p ∧ p < r)) ∧ oddSum L ≤ greedyG r B0 p
  | _, [], _, _, _, _, _, _, _, _ => ⟨0, Or.inl rfl, Nat.zero_le _⟩
  | 0, _ :: _, _, _, _, _, _, _, h, _ => absurd h (by simp)
  | r + 1, x :: L, B0, E, w, hL, hc, hE, hlen, hB => by
    obtain ⟨ha1, hb1⟩ := hL x (List.mem_cons_self ..)
    have hL' : ∀ y ∈ L, 1 ≤ y.1 ∧ 1 ≤ y.2 := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hB' : x.2 ≤ B0 := hB
    have hdvd := Chain7.dvd hc x (List.mem_cons_self ..)
    have h2a := two_pow_le_of_dvd hdvd hb1
    have h2 : ¬ B0 < 2 := by
      have : 2 ≤ 2 ^ x.1 := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ x.1 := Nat.pow_le_pow_right (by norm_num) ha1
      omega
    have e : Nat.blt B0 2 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; exact h2 h
    have hal : x.1 ≤ lg B0 := le_lg (Nat.le_trans h2a hB')
    have hnext1 : 1 ≤ headB L E := by
      cases L with
      | nil => exact hE
      | cons y L => exact (hL' y (List.mem_cons_self ..)).2
    have hlenL : L.length ≤ r := by simp at hlen; omega
    rcases chain7_cons.mp hc with ⟨h1, h2⟩ | ⟨hw, h1, h2⟩
    · -- A strong gap: the greedy step with a halving.
      have hn : headB L E ≤ (3 ^ lg B0 * B0 + 2 ^ lg B0) >>> (lg B0 + 1) := by
        rw [Nat.shiftRight_eq_div_pow]
        calc headB L E ≤ (3 ^ x.1 * x.2 + 2 ^ x.1) / 2 ^ (x.1 + 1) := next_le_succ h1 hnext1
          _ ≤ (3 ^ x.1 * B0 + 2 ^ x.1) / 2 ^ (x.1 + 1) :=
            Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB') _)
          _ ≤ (3 ^ lg B0 * B0 + 2 ^ lg B0) / 2 ^ (lg B0 + 1) := div_pow_mono1 B0 hal
      obtain ⟨p', hp', hs⟩ := greedyG_sound r L _ E w hL' h2 hE hlenL hn
      refine ⟨if p' = 0 then 0 else p' + 1, ?_, ?_⟩
      · by_cases h0 : p' = 0
        · simp [h0]
        · rcases hp' with hp' | ⟨hw, hp1, hp2⟩
          · exact absurd hp' h0
          · simp only [h0, ↓reduceIte]; exact Or.inr ⟨hw, by omega, by omega⟩
      · have hne1 : Nat.beq (if p' = 0 then 0 else p' + 1) 1 = false := by
          rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; split <;> omega
        have hsub : (if p' = 0 then 0 else p' + 1) - 1 = p' := by split <;> omega
        simp only [greedyG, e, Bool.cond_false, hne1, hsub, oddSum]
        omega
    · -- The wrap: the greedy step with no halving, then strong gaps only.
      subst hw
      by_cases hL0 : L = []
      · subst hL0
        refine ⟨0, Or.inl rfl, ?_⟩
        simp only [greedyG, e, Bool.cond_false, oddSum]
        omega
      have hr : 1 ≤ r := by
        have := List.length_pos_of_ne_nil hL0
        omega
      have hn : headB L E ≤ (3 ^ lg B0 * B0) >>> lg B0 := by
        rw [Nat.shiftRight_eq_div_pow]
        calc headB L E ≤ 3 ^ x.1 * x.2 / 2 ^ x.1 := next_le_wrap h1
          _ ≤ 3 ^ x.1 * B0 / 2 ^ x.1 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hB')
          _ ≤ 3 ^ lg B0 * B0 / 2 ^ lg B0 := div_pow_mono B0 hal
      obtain ⟨p', hp', hs⟩ := greedyG_sound r L _ E false hL' h2 hE hlenL hn
      have hp0 : p' = 0 := by
        rcases hp' with hp' | ⟨hw, -, -⟩
        · exact hp'
        · exact absurd hw (by simp)
      subst hp0
      refine ⟨1, Or.inr ⟨rfl, le_rfl, by omega⟩, ?_⟩
      simp only [greedyG, e, Bool.cond_false, oddSum, show Nat.beq 1 1 = true from rfl,
        Bool.cond_true, Nat.sub_self]
      omega

theorem anyPat_of {r hi Q : ℕ} : ∀ i p, 1 ≤ p → p ≤ i → Q ≤ greedyG r hi p →
    anyPat r hi Q i = true
  | 0, _, h1, h2, _ => absurd h2 (by omega)
  | i + 1, p, h1, h2, h => by
    simp only [anyPat, Bool.or_eq_true, Nat.ble_eq]
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact Or.inl h
    · exact Or.inr (anyPat_of i p h1 (by omega) h)

/-- `reachOk` holds for a valid list of runs with `Q` odd terms. -/
theorem reachOk_of {r hi Q E : ℕ} {w : Bool} {L : List (ℕ × ℕ)}
    (hL : ∀ x ∈ L, 1 ≤ x.1 ∧ 1 ≤ x.2) (hc : Chain7 w E L) (hE : 1 ≤ E) (hlen : L.length ≤ r)
    (hB : headB L E ≤ hi) (hQ : oddSum L = Q) : reachOk r hi Q w = true := by
  obtain ⟨p, hp, hs⟩ := greedyG_sound r L hi E w hL hc hE hlen hB
  simp only [reachOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  rcases hp with rfl | ⟨hw, hp1, hp2⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hw, anyPat_of (r - 1) p hp1 (by omega) (by omega)⟩

/-! ## The band cut -/

/-- The runs with `B < bh` (low) and the others (high). -/
def cntLow (bh : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => (if x.2 < bh then 1 else 0) + cntLow bh l

def cntHigh (bh : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => (if x.2 < bh then 0 else 1) + cntHigh bh l

theorem cnt_add (bh : ℕ) : ∀ l : List (ℕ × ℕ), cntLow bh l + cntHigh bh l = l.length
  | [] => rfl
  | x :: l => by
    have := cnt_add bh l
    simp only [cntLow, cntHigh, List.length_cons]
    split <;> omega

theorem greedy0_succ : ∀ u Z, greedy0 u Z ≤ greedy0 (u + 1) Z
  | 0, _ => Nat.zero_le _
  | u + 1, Z => by
    unfold greedy0
    cases Nat.blt Z 2
    · simp only [Bool.cond_false]
      have := greedy0_succ u ((3 ^ lg Z * Z) >>> lg Z)
      omega
    · simp

theorem greedy0_mono {u u' : ℕ} (h : u ≤ u') (Z : ℕ) : greedy0 u Z ≤ greedy0 u' Z := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (greedy0_succ _ _)

theorem le_div_pow_self (t Z : ℕ) : Z ≤ 3 ^ t * Z / 2 ^ t := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) t)

/-- **The reach half of the band cut**: the low runs have at most `Lv` odd terms each, and the
high ones at most the greedy bound from `Z`. -/
theorem band_reach {Lv bh E : ℕ} (hbh : bh = 2 ^ (Lv + 1)) : ∀ (l : List (ℕ × ℕ)) (Z : ℕ)
    (w : Bool), Chain7 w E l → (∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) → 1 ≤ E → headB l E ≤ Z →
    (3 ^ Lv * (bh - 1)) >>> Lv ≤ Z →
    oddSum l ≤ cntLow bh l * Lv + greedy0 (cntHigh bh l) Z
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | x :: l, Z, w, hc, hl, hE, hB, hM => by
    obtain ⟨ha1, hb1⟩ := hl x (List.mem_cons_self ..)
    have hl' : ∀ y ∈ l, 1 ≤ y.1 ∧ 1 ≤ y.2 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hdvd := Chain7.dvd hc x (List.mem_cons_self ..)
    have h2a := two_pow_le_of_dvd hdvd hb1
    have hB' : x.2 ≤ Z := hB
    have hnext1 : 1 ≤ headB l E := by
      cases l with
      | nil => exact hE
      | cons y l => exact (hl' y (List.mem_cons_self ..)).2
    obtain ⟨w', hg, hc'⟩ : ∃ w', headB l E ≤ 3 ^ x.1 * x.2 / 2 ^ x.1 ∧ Chain7 w' E l := by
      rcases chain7_cons.mp hc with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
      · exact ⟨w, next_le_of_gap h2a (Or.inl (gap1_of_succG h1 hnext1)), h2⟩
      · exact ⟨false, next_le_wrap h1, h2⟩
    simp only [oddSum, cntLow, cntHigh]
    by_cases hlow : x.2 < bh
    · simp only [hlow, ↓reduceIte, Nat.zero_add]
      have hal : x.1 ≤ Lv := by
        have : 2 ^ x.1 < 2 ^ (Lv + 1) := by omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
        omega
      have hn : headB l E ≤ Z := by
        rw [Nat.shiftRight_eq_div_pow] at hM
        calc headB l E ≤ 3 ^ x.1 * x.2 / 2 ^ x.1 := hg
          _ ≤ 3 ^ x.1 * (bh - 1) / 2 ^ x.1 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
          _ ≤ 3 ^ Lv * (bh - 1) / 2 ^ Lv := div_pow_mono _ hal
          _ ≤ Z := hM
      have := band_reach hbh l Z w' hc' hl' hE hn hM
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hlow, ↓reduceIte, Nat.zero_add]
      have hZ2 : ¬ Z < 2 := by
        have : 2 ^ (Lv + 1) ≥ 2 := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (Lv + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have e : Nat.blt Z 2 = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; exact hZ2 h
      have hal : x.1 ≤ lg Z := le_lg (Nat.le_trans h2a hB')
      have hn : headB l E ≤ (3 ^ lg Z * Z) >>> lg Z := by
        rw [Nat.shiftRight_eq_div_pow]
        calc headB l E ≤ 3 ^ x.1 * x.2 / 2 ^ x.1 := hg
          _ ≤ 3 ^ x.1 * Z / 2 ^ x.1 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hB')
          _ ≤ 3 ^ lg Z * Z / 2 ^ lg Z := div_pow_mono Z hal
      have hM' : (3 ^ Lv * (bh - 1)) >>> Lv ≤ (3 ^ lg Z * Z) >>> lg Z := by
        rw [Nat.shiftRight_eq_div_pow (3 ^ lg Z * Z)]
        exact hM.trans (le_div_pow_self _ _)
      have := band_reach hbh l _ w' hc' hl' hE hn hM'
      rw [show 1 + cntHigh bh l = cntHigh bh l + 1 by omega]
      simp only [greedy0, e, Bool.cond_false]
      omega

/-- **The budget half of the band cut**, cleared of denominators: each low run has a factor below
`3 ^ a * (mu + 1) / mu`, each high one below `3 ^ a * bh / (bh - 1)`. -/
theorem band_budget {mu bh : ℕ} (hmu : 1 ≤ mu) (hbh : 2 ≤ bh) : ∀ l : List (ℕ × ℕ),
    (∀ x ∈ l, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2 ∧ mu + 1 ≤ x.2) →
    runProd l * (mu ^ cntLow bh l * (bh - 1) ^ cntHigh bh l) ≤
      3 ^ oddSum l * ((mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l) * predProd l ∧
    (l ≠ [] → runProd l * (mu ^ cntLow bh l * (bh - 1) ^ cntHigh bh l) <
      3 ^ oddSum l * ((mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l) * predProd l)
  | [], _ => ⟨by simp [runProd, predProd, oddSum, cntLow, cntHigh], fun h => absurd rfl h⟩
  | x :: l, h => by
    obtain ⟨ha1, ha2, ha3⟩ := h x (List.mem_cons_self ..)
    have hl := band_budget hmu hbh l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hpos : 0 < 3 ^ oddSum l * ((mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l) * predProd l := by
      apply Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity)
        (by positivity)))
      exact predProd_pos hmu (fun y hy => (h y (List.mem_cons_of_mem _ hy)).2.2)
    have h2pos : 0 < 2 ^ x.1 := by positivity
    have hF : 2 ^ x.1 ≤ 3 ^ x.1 * x.2 :=
      Nat.le_trans ha2 (Nat.le_mul_of_pos_left _ (by positivity))
    -- The head factor, strictly.
    have hhead : ∃ k k', (3 ^ x.1 * x.2 - 2 ^ x.1) * k < 3 ^ x.1 * k' * (x.2 - 1) ∧
        mu ^ cntLow bh (x :: l) * (bh - 1) ^ cntHigh bh (x :: l) =
          k * (mu ^ cntLow bh l * (bh - 1) ^ cntHigh bh l) ∧
        (mu + 1) ^ cntLow bh (x :: l) * bh ^ cntHigh bh (x :: l) =
          k' * ((mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l) := by
      by_cases hlow : x.2 < bh
      · refine ⟨mu, mu + 1, ?_, ?_, ?_⟩
        · have h1 : x.2 * mu ≤ (mu + 1) * (x.2 - 1) := by
            obtain ⟨d, hd⟩ : ∃ d, x.2 = mu + 1 + d := ⟨x.2 - (mu + 1), by omega⟩
            rw [hd, show mu + 1 + d - 1 = mu + d by omega]
            nlinarith
          have h2 : (3 ^ x.1 * x.2 - 2 ^ x.1) * mu < 3 ^ x.1 * x.2 * mu := by
            apply Nat.mul_lt_mul_of_pos_right _ (by omega)
            omega
          calc (3 ^ x.1 * x.2 - 2 ^ x.1) * mu < 3 ^ x.1 * x.2 * mu := h2
            _ = 3 ^ x.1 * (x.2 * mu) := by ring
            _ ≤ 3 ^ x.1 * ((mu + 1) * (x.2 - 1)) := Nat.mul_le_mul_left _ h1
            _ = 3 ^ x.1 * (mu + 1) * (x.2 - 1) := by ring
        · simp only [cntLow, cntHigh, hlow, ↓reduceIte, pow_add, pow_one, Nat.zero_add]
          ring
        · simp only [cntLow, cntHigh, hlow, ↓reduceIte, pow_add, pow_one, Nat.zero_add]
          ring
      · refine ⟨bh - 1, bh, ?_, ?_, ?_⟩
        · have h1 : x.2 * (bh - 1) ≤ bh * (x.2 - 1) := by
            obtain ⟨d, hd⟩ : ∃ d, x.2 = bh + d := ⟨x.2 - bh, by omega⟩
            obtain ⟨e, he⟩ : ∃ e, bh = e + 1 := ⟨bh - 1, by omega⟩
            rw [hd, he, show e + 1 + d - 1 = e + d by omega, Nat.add_sub_cancel]
            nlinarith
          have h2 : (3 ^ x.1 * x.2 - 2 ^ x.1) * (bh - 1) < 3 ^ x.1 * x.2 * (bh - 1) := by
            apply Nat.mul_lt_mul_of_pos_right _ (by omega)
            omega
          calc (3 ^ x.1 * x.2 - 2 ^ x.1) * (bh - 1) < 3 ^ x.1 * x.2 * (bh - 1) := h2
            _ = 3 ^ x.1 * (x.2 * (bh - 1)) := by ring
            _ ≤ 3 ^ x.1 * (bh * (x.2 - 1)) := Nat.mul_le_mul_left _ h1
            _ = 3 ^ x.1 * bh * (x.2 - 1) := by ring
        · simp only [cntLow, cntHigh, hlow, ↓reduceIte, pow_add, pow_one, Nat.zero_add]
          ring
        · simp only [cntLow, cntHigh, hlow, ↓reduceIte, pow_add, pow_one, Nat.zero_add]
          ring
    obtain ⟨k, k', hk, e1, e2⟩ := hhead
    have hstrict : runProd (x :: l) * (mu ^ cntLow bh (x :: l) * (bh - 1) ^ cntHigh bh (x :: l)) <
        3 ^ oddSum (x :: l) * ((mu + 1) ^ cntLow bh (x :: l) * bh ^ cntHigh bh (x :: l)) *
          predProd (x :: l) := by
      rw [e1, e2]
      simp only [runProd, predProd, oddSum]
      generalize runProd l = T at hl ⊢
      generalize mu ^ cntLow bh l * (bh - 1) ^ cntHigh bh l = K at hl ⊢
      generalize (mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l = K' at hl hpos ⊢
      generalize predProd l = P at hl hpos ⊢
      generalize 3 ^ x.1 * x.2 - 2 ^ x.1 = F at hk ⊢
      calc F * T * (k * K) = (F * k) * (T * K) := by ring
        _ ≤ (F * k) * (3 ^ oddSum l * K' * P) := Nat.mul_le_mul_left _ hl.1
        _ < (3 ^ x.1 * k' * (x.2 - 1)) * (3 ^ oddSum l * K' * P) :=
            Nat.mul_lt_mul_of_pos_right hk hpos
        _ = 3 ^ (x.1 + oddSum l) * (k' * K') * ((x.2 - 1) * P) := by rw [pow_add]; ring
    exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩

theorem bandAny_of {P2 X N mu Q r Lv bh M : ℕ} : ∀ i u, u ≤ i →
    bandOne P2 X N mu Q r Lv bh M u = true → bandAny P2 X N mu Q r Lv bh M i = true
  | 0, u, h, h1 => by rw [show u = 0 by omega] at h1; exact h1
  | i + 1, u, h, h1 => by
    simp only [bandAny, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Or.inl h1
    · exact Or.inr (bandAny_of i u (by omega) h1)

/-- **The band cut is sound**: for a nonempty list of runs left with the chain, the budget and
the bounds, no band refutes it. -/
theorem bandCut_false {P2 X N mu Q r hi E : ℕ} {w : Bool} {l : List (ℕ × ℕ)} (hmu : 1 ≤ mu)
    (hN : 1 ≤ N) (hne : l ≠ []) (hc : Chain7 w E l) (hE : 1 ≤ E)
    (hel : ∀ x ∈ l, 1 ≤ x.1 ∧ mu + 1 ≤ x.2) (hlen : l.length ≤ r) (hQ : oddSum l = Q)
    (hB : headB l E ≤ hi) (hbud : P2 * X * predProd l ≤ N * runProd l) :
    ∀ i, bandCut P2 X N mu Q r hi i = false
  | 0 => rfl
  | i + 1 => by
    simp only [bandCut, Bool.or_eq_false_iff, Bool.not_eq_false']
    refine ⟨?_, bandCut_false hmu hN hne hc hE hel hlen hQ hB hbud i⟩
    generalize hLv : lg (mu + 1) + i = Lv
    generalize hbh : 2 ^ (Lv + 1) = bh
    have hbh2 : 2 ≤ bh := by
      rw [← hbh]
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Lv + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hel2 : ∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2 := fun x hx => ⟨(hel x hx).1, by
      have := (hel x hx).2; omega⟩
    have hel3 : ∀ x ∈ l, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2 ∧ mu + 1 ≤ x.2 := fun x hx =>
      ⟨(hel x hx).1, two_pow_le_of_dvd (Chain7.dvd hc x hx) (hel2 x hx).2, (hel x hx).2⟩
    have hadd := cnt_add bh l
    apply bandAny_of r (cntHigh bh l + (r - l.length)) (by omega)
    simp only [bandOne, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    have hsr : r - (cntHigh bh l + (r - l.length)) = cntLow bh l := by omega
    rw [hsr]
    constructor
    · have := band_reach hbh.symm l (max hi ((3 ^ Lv * (bh - 1)) >>> Lv)) w hc hel2 hE
        (le_max_of_le_left hB) (le_max_right _ _)
      have := greedy0_mono (show cntHigh bh l ≤ cntHigh bh l + (r - l.length) by omega)
        (max hi ((3 ^ Lv * (bh - 1)) >>> Lv))
      omega
    · obtain ⟨-, hstrict⟩ := band_budget hmu hbh2 l hel3
      have hs := hstrict hne
      rw [hQ] at hs
      have hpp := predProd_pos hmu (fun x hx => (hel x hx).2)
      generalize predProd l = pp at hbud hs hpp
      generalize runProd l = rp at hbud hs
      generalize hK : mu ^ cntLow bh l * (bh - 1) ^ cntHigh bh l = K at hs
      generalize hK' : (mu + 1) ^ cntLow bh l * bh ^ cntHigh bh l = K' at hs
      have h1 : P2 * X * K < N * 3 ^ Q * K' := by
        apply Nat.lt_of_mul_lt_mul_right (a := pp)
        calc P2 * X * K * pp = (P2 * X * pp) * K := by ring
          _ ≤ (N * rp) * K := Nat.mul_le_mul_right _ hbud
          _ = N * (rp * K) := by ring
          _ < N * (3 ^ Q * K' * pp) := Nat.mul_lt_mul_of_pos_left hs (by omega)
          _ = N * 3 ^ Q * K' * pp := by ring
      have hpad : (bh - 1) ^ (r - l.length) ≤ bh ^ (r - l.length) :=
        Nat.pow_le_pow_left (by omega) _
      have hbpos : 0 < bh ^ (r - l.length) := by positivity
      calc P2 * X * mu ^ cntLow bh l * (bh - 1) ^ (cntHigh bh l + (r - l.length))
          = (P2 * X * K) * (bh - 1) ^ (r - l.length) := by rw [← hK, pow_add]; ring
        _ ≤ (P2 * X * K) * bh ^ (r - l.length) := Nat.mul_le_mul_left _ hpad
        _ < (N * 3 ^ Q * K') * bh ^ (r - l.length) := Nat.mul_lt_mul_of_pos_right h1 hbpos
        _ = N * 3 ^ Q * (mu + 1) ^ cntLow bh l * bh ^ (cntHigh bh l + (r - l.length)) := by
            rw [← hK', pow_add]; ring

/-! ## The cells -/

theorem singles_sound {body : ℕ → ℕ → Bool → Bool} {d0 inc B : ℕ} (hinc : 1 ≤ inc) :
    ∀ f c, singles body d0 inc f c = true → c ≤ B → B ≤ d0 → inc ∣ B - c → body B B true = true
  | 0, c, h, h1, h2, _ => by simp only [singles, Nat.blt_eq] at h; omega
  | f + 1, c, h, h1, h2, h3 => by
    simp only [singles, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with h | ⟨h4, h5⟩
    · omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h4
      · obtain ⟨e, he⟩ := h3
        have he1 : 1 ≤ e := by
          rcases Nat.eq_zero_or_pos e with rfl | h
          · simp at he; omega
          · exact h
        have hie : inc ≤ inc * e := Nat.le_mul_of_pos_right _ (by omega)
        refine singles_sound hinc f (c + inc) h5 (by omega) h2 ⟨e - 1, ?_⟩
        rw [Nat.mul_sub_one]
        have : inc ≤ inc * e := Nat.le_mul_of_pos_right _ (by omega)
        omega

theorem dyTop_cases (th d0 inc c : ℕ) : dyTop th d0 inc c = d0 ∨
    (dyTop th d0 inc c ≤ d0 ∧ ∃ t, dyTop th d0 inc c = c + t * inc) := by
  unfold dyTop
  cases Nat.ble th c
  · simp only [Bool.cond_false]
    rcases le_total d0 (c + (2 ^ (lg c + 1) - 1 - c) / inc * inc) with h | h
    · left; exact min_eq_left h
    · right; rw [min_eq_right h]; exact ⟨h, _, rfl⟩
  · left; rfl

theorem dyadic_sound {body : ℕ → ℕ → Bool → Bool} {th d0 inc B : ℕ} (hinc : 1 ≤ inc) :
    ∀ f c, dyadic body th d0 inc f c = true → c ≤ B → B ≤ d0 → inc ∣ B - c →
      ∃ c' d', c ≤ c' ∧ c' ≤ B ∧ B ≤ d' ∧ body c' d' false = true
  | 0, c, h, h1, h2, _ => by simp only [dyadic, Nat.blt_eq] at h; omega
  | f + 1, c, h, h1, h2, h3 => by
    simp only [dyadic, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with h | ⟨h4, h5⟩
    · omega
    · rcases Nat.lt_or_ge (dyTop th d0 inc c) B with hd | hd
      · rcases dyTop_cases th d0 inc c with he | ⟨-, t, ht⟩
        · omega
        · -- `B` lies above the cell: it is at least `inc` higher.
          obtain ⟨e, he⟩ := h3
          have hB : B = c + inc * e := by omega
          have hte : t < e := by
            by_contra hc
            have : inc * e ≤ inc * t := Nat.mul_le_mul_left _ (by omega)
            rw [ht] at hd
            rw [Nat.mul_comm t inc] at hd
            omega
          obtain ⟨d, rfl⟩ : ∃ d, e = t + 1 + d := ⟨e - t - 1, by omega⟩
          have hBd : inc ∣ B - (dyTop th d0 inc c + inc) := by
            refine ⟨d, ?_⟩
            rw [ht, hB]
            apply Nat.sub_eq_of_eq_add
            ring
          have hle : dyTop th d0 inc c + inc ≤ B := by
            rw [ht, hB]; nlinarith
          obtain ⟨c', d', h6, h7, h8, h9⟩ := dyadic_sound hinc f _ h5 hle h2 hBd
          refine ⟨c', d', ?_, h7, h8, h9⟩
          rw [ht] at h6
          omega
      · exact ⟨c, _, le_rfl, h1, hd, h4⟩

/-- The admissible values: `B = 2 ^ a * v` (with `v` odd if `odd`) in `[lo, hi]` lies between the
first and the last admissible value, at a multiple of the step from the first. -/
theorem adm_sound {a lo hi B : ℕ} {odd : Bool} (hdvd : 2 ^ a ∣ B) (hodd : odd = true → B / 2 ^ a % 2 = 1)
    (hlo : lo ≤ B) (hhi : B ≤ hi) :
    lo ≤ admLo a lo odd ∧ admLo a lo odd ≤ B ∧ B ≤ admHi a hi odd ∧
      admInc a odd ∣ B - admLo a lo odd ∧ 1 ≤ admInc a odd := by
  obtain ⟨v, rfl⟩ := hdvd
  have hP : 0 < 2 ^ a := by positivity
  have hv : 2 ^ a * v / 2 ^ a = v := Nat.mul_div_cancel_left _ hP
  rw [hv] at hodd
  unfold admLo admHi admInc
  generalize hP' : 2 ^ a = P at hP hlo hhi ⊢
  -- `t = ⌈lo / P⌉ ≤ v` and `v ≤ ⌊hi / P⌋`.
  have ht : (lo + P - 1) / P ≤ v := by
    have h1 : lo + P - 1 < (v + 1) * P := by
      have : (v + 1) * P = P * v + P := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hP).mpr h1
    omega
  have hlot : lo ≤ (lo + P - 1) / P * P := by
    have h1 := Nat.div_add_mod (lo + P - 1) P
    have h2 := Nat.mod_lt (lo + P - 1) hP
    have h3 : (lo + P - 1) / P * P = P * ((lo + P - 1) / P) := Nat.mul_comm _ _
    omega
  have ht2 : v ≤ hi / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; exact hhi)
  generalize (lo + P - 1) / P = t at ht hlot
  generalize hi / P = t2 at ht2
  cases odd
  · simp only [Bool.cond_false]
    refine ⟨hlot, ?_, ?_, ⟨v - t, ?_⟩, by omega⟩
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ht
    · rw [Nat.mul_comm t2]; exact Nat.mul_le_mul_left _ ht2
    · rw [Nat.mul_sub, Nat.mul_comm t]
  · have hvo := hodd rfl
    simp only [Bool.cond_true]
    -- The least odd `t1 ≥ t` and the largest odd `t3 ≤ t2`.
    obtain ⟨t1, ht1, ht1o, ht1v⟩ : ∃ t1, (bif Nat.beq (t % 2) 0 then t + 1 else t) = t1 ∧
        t1 % 2 = 1 ∧ t ≤ t1 ∧ t1 ≤ v := by
      refine ⟨_, rfl, ?_⟩
      cases h : Nat.beq (t % 2) 0
      · rw [Bool.eq_false_iff, Ne, Nat.beq_eq] at h; simp; omega
      · rw [Nat.beq_eq] at h; simp; omega
    obtain ⟨t3, ht3, ht3v⟩ : ∃ t3, (bif Nat.beq (t2 % 2) 0 then t2 - 1 else t2) = t3 ∧
        v ≤ t3 := by
      refine ⟨_, rfl, ?_⟩
      cases h : Nat.beq (t2 % 2) 0
      · simp
        omega
      · rw [Nat.beq_eq] at h; simp; omega
    rw [ht1, ht3]
    refine ⟨Nat.le_trans hlot (Nat.mul_le_mul_right _ ht1v.1), ?_, ?_, ?_, by omega⟩
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ht1v.2
    · rw [Nat.mul_comm t3]; exact Nat.mul_le_mul_left _ ht3v
    · obtain ⟨e, he⟩ : ∃ e, v - t1 = 2 * e := ⟨(v - t1) / 2, by omega⟩
      refine ⟨e, ?_⟩
      rw [Nat.mul_comm t1, ← Nat.mul_sub, he]
      ring

/-- **The cells cover the admissible values**: some cell `[c, d]` contains `B`, and is the single
value `B` if it is marked `ex`. -/
theorem cellsDo_sound {body : ℕ → ℕ → Bool → Bool} {K th cf a lo hi B : ℕ} {odd : Bool}
    (h : cellsDo body K th cf a lo hi odd = true) (hdvd : 2 ^ a ∣ B)
    (hodd : odd = true → B / 2 ^ a % 2 = 1) (hlo : lo ≤ B) (hhi : B ≤ hi) :
    ∃ c d ex, lo ≤ c ∧ c ≤ B ∧ B ≤ d ∧ (ex = true → c = B ∧ d = B) ∧ body c d ex = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := adm_sound hdvd hodd hlo hhi
  unfold cellsDo at h
  simp only [Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  · cases hk : Nat.ble ((admHi a hi odd - admLo a lo odd) / admInc a odd + 1) K
    · rw [hk, Bool.cond_false] at h
      obtain ⟨c', d', h6, h7, h8, h9⟩ := dyadic_sound h5 cf _ h h2 h3 h4
      exact ⟨c', d', false, by omega, h7, h8, fun h => absurd h (by simp), h9⟩
    · rw [hk, Bool.cond_true] at h
      exact ⟨B, B, true, by omega, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩,
        singles_sound h5 (K + 1) _ h h2 h3 h4⟩

/-! ## Soundness -/

/-- The first run's cell holds `B₁ = m + 1`, with its valuation. -/
def FirstOk (m : ℕ) (f : First) : Prop :=
  f.c ≤ m + 1 ∧ m + 1 ≤ f.d ∧ 2 ^ f.a ∣ m + 1 ∧ (f.w = false → (m + 1) / 2 ^ f.a % 2 = 1)

/-- The runs `L` still to be placed from a state: at most `R - k` of them, `q - S` odd terms, the
first with `lo ≤ B ≤ hi` (and `B = m + 1` at the root), `Chain7 wl` to `m + 1`, the budget
left, `1 ≤ mu ≤ m`, and below the root the first run's cell. -/
def Valid7 (R q P2 m k S X N lo hi : ℕ) (wl : Bool) (mu : ℕ) (f : First)
    (L : List (ℕ × ℕ)) : Prop :=
  k + L.length ≤ R ∧ S + oddSum L = q ∧ lo ≤ headB L (m + 1) ∧ headB L (m + 1) ≤ hi ∧
    (∀ x ∈ L, 1 ≤ x.1 ∧ m + 1 ≤ x.2) ∧ Chain7 wl (m + 1) L ∧
    P2 * X * predProd L ≤ N * runProd L ∧ 1 ≤ N ∧ 1 ≤ mu ∧ mu ≤ m ∧
    (1 ≤ k → FirstOk m f) ∧ (k = 0 → headB L (m + 1) = m + 1)

/-- No list of runs is valid from the state. -/
def Refuted7 (R q P2 : ℕ) (s : S7) : Prop :=
  ∀ m L, ¬ Valid7 R q P2 m s.k s.S s.X s.N s.lo s.hi s.wl s.mu s.f L

/-- The states of a list, each refuted. -/
def AllRefuted7 (R q P2 : ℕ) : List S7 → Prop
  | [] => True
  | s :: l => Refuted7 R q P2 s ∧ AllRefuted7 R q P2 l

theorem AllRefuted7.mem {R q P2 : ℕ} : ∀ {l : List S7}, AllRefuted7 R q P2 l →
    ∀ s ∈ l, Refuted7 R q P2 s
  | [], _, _, h => absurd h (by simp)
  | s' :: l, ⟨h1, h2⟩, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact AllRefuted7.mem h2 s hs

theorem inSkip7_sound {R q P2 k S X N lo hi mu m : ℕ} {wl : Bool} {f : First}
    {L : List (ℕ × ℕ)} : ∀ {skip : List S7}, inSkip7 k S X N lo hi wl mu f skip = true →
      (∀ s ∈ skip, Refuted7 R q P2 s) → ¬ Valid7 R q P2 m k S X N lo hi wl mu f L
  | [], h, _ => absurd h (by simp [inSkip7])
  | s :: l, h, hs => by
    simp only [inSkip7, firstEq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩⟩ | h
    · have := hs s (List.mem_cons_self ..) m L
      have hf : s.f = f := by
        cases hsf : s.f; cases f; simp only [hsf] at f1 f2 f3 f4; subst f1 f2 f3 f4; rfl
      rw [h1, h2, h3, h4, h5, h6, h7, h8, hf] at this
      exact this
    · exact inSkip7_sound h (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))

/-- The bound on the next `B` that a cell passes on: exact after a single value and a strong
gap, an upper bound otherwise. -/
theorem nxt_sound {a B B' d g : ℕ} {ex : Bool} (hd : B ≤ d) (hB' : 1 ≤ B')
    (hgap : (g = 1 ∧ SuccG a B B') ∨ (g = 0 ∧ WrapG a B B')) :
    B' ≤ (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (B >>> a) - 1) (3 ^ a * (B >>> a) - 1) + 1
        else (3 ^ a * d + 2 ^ a * (2 ^ g - 1)) >>> (a + g)) ∧
      ((ex && Nat.beq g 1) = true →
        oddPart (3 ^ a * (B >>> a) - 1) (3 ^ a * (B >>> a) - 1) + 1 = B') := by
  have hexact : (ex && Nat.beq g 1) = true →
      oddPart (3 ^ a * (B >>> a) - 1) (3 ^ a * (B >>> a) - 1) + 1 = B' := by
    intro h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨-, hg1⟩ := h
    rcases hgap with ⟨-, hs⟩ | ⟨hg0, -⟩
    · obtain ⟨-, -, hodd, t, ht1, ht⟩ := hs
      have hsh : B >>> a = B / 2 ^ a := Nat.shiftRight_eq_div_pow _ _
      have e : 3 ^ a * (B >>> a) - 1 = 2 ^ t * (B' - 1) := by rw [hsh]; omega
      have hle : t ≤ 2 ^ t * (B' - 1) := by
        have h1 : t < 2 ^ t := Nat.lt_two_pow_self
        have h2 : 2 ^ t ≤ 2 ^ t * (B' - 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [e, oddPart_eq t _ (B' - 1) _ rfl hodd hle]
      omega
    · omega
  refine ⟨?_, hexact⟩
  cases hc : (ex && Nat.beq g 1)
  · simp only [Bool.cond_false]
    rw [Nat.shiftRight_eq_div_pow]
    rcases hgap with ⟨rfl, hs⟩ | ⟨rfl, hw⟩
    · calc B' ≤ (3 ^ a * B + 2 ^ a) / 2 ^ (a + 1) := next_le_succ hs hB'
        _ ≤ (3 ^ a * d + 2 ^ a * (2 ^ 1 - 1)) / 2 ^ (a + 1) := by
          apply Nat.div_le_div_right
          rw [show 2 ^ 1 - 1 = 1 from rfl, Nat.mul_one]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
    · calc B' ≤ 3 ^ a * B / 2 ^ a := next_le_wrap hw
        _ ≤ (3 ^ a * d + 2 ^ a * (2 ^ 0 - 1)) / 2 ^ (a + 0) := by
          rw [show 2 ^ 0 - 1 = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
          exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hd)
  · simp only [Bool.cond_true]
    exact le_of_eq (hexact hc).symm

theorem closes_of_le {nxt : ℕ} {f : First} (h : f.c ≤ nxt) : closes nxt false false f = true := by
  simp [closes, h]

theorem closes_exact {m : ℕ} {f : First} (h : FirstOk m f) : closes (m + 1) true false f = true := by
  obtain ⟨f1, f2, f3, f4⟩ := h
  have hmod : (m + 1) % 2 ^ f.a = 0 := Nat.mod_eq_zero_of_dvd f3
  have hw : (f.w || Nat.beq ((m + 1) >>> f.a % 2) 1) = true := by
    cases hfw : f.w
    · rw [Bool.false_or, Nat.beq_eq, Nat.shiftRight_eq_div_pow]; exact f4 hfw
    · rfl
  have hcd : (!(Nat.beq f.c f.d) || Nat.beq (m + 1) f.c) = true := by
    by_cases hc : f.c = f.d
    · have : m + 1 = f.c := by omega
      simp [this]
    · have : Nat.beq f.c f.d = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hc
      simp [this]
  simp only [closes, Bool.not_false, Bool.true_and, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.beq_eq, hmod, hw, hcd, and_true]
  exact ⟨f1, f2⟩

/-- **One cell is sound.** -/
theorem cellBody_sound {R q P2 m k S X N lo hi mu a g c d B : ℕ} {wl ex : Bool} {f : First}
    {L : List (ℕ × ℕ)} {child : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → First → Bool}
    (hchild : ∀ S' X' N' lo' hi' wl' mu' f' L', child S' X' N' lo' hi' wl' mu' f' = true →
      ¬ Valid7 R q P2 m (k + 1) S' X' N' lo' hi' wl' mu' f' L')
    (hv : Valid7 R q P2 m k S X N lo hi wl mu f ((a, B) :: L))
    (hc2 : 2 ≤ c) (hcB : c ≤ B) (hBd : B ≤ d) (hex : ex = true → c = B ∧ d = B)
    (hgap : (g = 1 ∧ SuccG a B (headB L (m + 1)) ∧ Chain7 wl (m + 1) L) ∨
      (g = 0 ∧ wl = true ∧ WrapG a B (headB L (m + 1)) ∧ Chain7 false (m + 1) L))
    (h : cellBody q P2 k S X N wl mu f a g child c d ex = true) : False := by
  obtain ⟨hk, hS, -, -, hel, -, hbud, hN, hmu1, hmum, hfirst, hroot⟩ := hv
  have hel' : ∀ x ∈ L, 1 ≤ x.1 ∧ m + 1 ≤ x.2 := fun x hx => hel x (List.mem_cons_of_mem _ hx)
  obtain ⟨ha1, hBm⟩ := hel (a, B) (List.mem_cons_self ..)
  simp only [List.length_cons, oddSum] at hk hS
  have hB'm : m + 1 ≤ headB L (m + 1) := by
    cases L with
    | nil => exact le_rfl
    | cons x L => exact (hel' x (List.mem_cons_self ..)).2
  have hdvd : 2 ^ a ∣ B := by
    rcases hgap with ⟨-, hs, -⟩ | ⟨-, -, hw, -⟩
    · exact hs.1
    · exact hw.1
  -- The budget passes on to the child.
  have hbud' : P2 * (X * (c - 1)) * predProd L ≤ N * (3 ^ a * c - 2 ^ a) * runProd L := by
    simp only [predProd, runProd] at hbud
    have hm' := cell_mono (a := a) (by omega) hcB
    have hB1 : 0 < B - 1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hB1
    calc P2 * (X * (c - 1)) * predProd L * (B - 1)
        = (P2 * X * ((B - 1) * predProd L)) * (c - 1) := by ring
      _ ≤ (N * ((3 ^ a * B - 2 ^ a) * runProd L)) * (c - 1) := Nat.mul_le_mul_right _ hbud
      _ = N * runProd L * ((3 ^ a * B - 2 ^ a) * (c - 1)) := by ring
      _ ≤ N * runProd L * ((3 ^ a * c - 2 ^ a) * (B - 1)) := Nat.mul_le_mul_left _ hm'
      _ = N * (3 ^ a * c - 2 ^ a) * runProd L * (B - 1) := by ring
  have hN' : 1 ≤ N * (3 ^ a * c - 2 ^ a) := by
    have : 2 ^ a < 3 ^ a * c := by
      have h1 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by norm_num) a
      have h2 : 3 ^ a < 3 ^ a * c := by
        have : 0 < 3 ^ a := by positivity
        nlinarith
      omega
    have : 1 ≤ 3 ^ a * c - 2 ^ a := by omega
    nlinarith
  -- The first run's cell, for the states below.
  have hf2 : FirstOk m (bif Nat.beq k 0 then ⟨a, c, d, Nat.beq g 0⟩ else f) := by
    cases hk0 : Nat.beq k 0
    · have hk0' := Bool.eq_false_iff.mp hk0
      rw [Ne, Nat.beq_eq] at hk0'
      exact hfirst (by omega)
    · rw [Nat.beq_eq] at hk0
      have hBe : B = m + 1 := hroot hk0
      refine ⟨by simp; omega, by simp; omega, by simp; rw [← hBe]; exact hdvd, ?_⟩
      intro hw
      simp only [Bool.cond_true] at hw
      simp only [Bool.cond_true]
      rw [← hBe]
      rcases hgap with ⟨-, hs, -⟩ | ⟨hg, -⟩
      · exact hs.2.1
      · subst hg; simp at hw
  have hmu2 : 1 ≤ (bif Nat.beq k 0 then c - 1 else mu) ∧ (bif Nat.beq k 0 then c - 1 else mu) ≤ m := by
    cases hk0 : Nat.beq k 0
    · exact ⟨hmu1, hmum⟩
    · rw [Nat.beq_eq] at hk0
      have hBe : B = m + 1 := hroot hk0
      simp only [Bool.cond_true]; omega
  have hgap' : (g = 1 ∧ SuccG a B (headB L (m + 1))) ∨ (g = 0 ∧ WrapG a B (headB L (m + 1))) := by
    rcases hgap with ⟨h1, h2, -⟩ | ⟨h1, -, h3, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h3⟩
  have hnxt := nxt_sound (ex := ex) (d := d) hBd (by omega) hgap'
  have hcB' : (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (c >>> a) - 1) (3 ^ a * (c >>> a) - 1) + 1
      else (3 ^ a * d + 2 ^ a * (2 ^ g - 1)) >>> (a + g)) =
      (bif ex && Nat.beq g 1 then oddPart (3 ^ a * (B >>> a) - 1) (3 ^ a * (B >>> a) - 1) + 1
      else (3 ^ a * d + 2 ^ a * (2 ^ g - 1)) >>> (a + g)) := by
    cases hx : ex
    · rfl
    · rw [(hex hx).1]
  -- Whether the wrap is still free after this gap.
  have hwl : Chain7 (wl && Nat.beq g 1) (m + 1) L := by
    rcases hgap with ⟨rfl, -, h3⟩ | ⟨rfl, -, -, h4⟩
    · rw [show Nat.beq 1 1 = true from rfl, Bool.and_true]; exact h3
    · rw [show Nat.beq 0 1 = false from rfl, Bool.and_false]; exact h4
  unfold cellBody at h
  rw [hcB'] at h
  cases hSq : Nat.beq (S + a) q
  · -- A child state.
    rw [hSq, Bool.cond_false] at h
    have hSq' := Bool.eq_false_iff.mp hSq
    rw [Ne, Nat.beq_eq] at hSq'
    refine hchild _ _ _ _ _ _ _ _ L h ?_
    refine ⟨by omega, by omega, ?_, hnxt.1, hel', hwl, hbud', hN',
      hmu2.1, hmu2.2, fun _ => hf2, fun h => absurd h (by omega)⟩
    cases hx : (ex && Nat.beq g 1)
    · simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_true]
      have hexx : ex = true := by simp only [Bool.and_eq_true] at hx; exact hx.1
      rw [(hex hexx).1, hnxt.2 hx]
  · -- The last run: the closing test and the budget.
    rw [hSq, Bool.cond_true] at h
    rw [Nat.beq_eq] at hSq
    have hL : L = [] := eq_nil_of_oddSum (fun x hx => (hel' x hx).1) (by omega)
    subst hL
    simp only [predProd, runProd, Nat.mul_one] at hbud'
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    rcases h with h | h
    · -- `closes` holds, so this is not the branch taken.
      have hwl0 : (wl && Nat.beq g 1) = false := by
        cases hw : (wl && Nat.beq g 1)
        · rfl
        · rw [hw] at hwl; exact absurd hwl (by simp [Chain7])
      rw [hwl0] at h
      generalize (bif Nat.beq k 0 then (⟨a, c, d, Nat.beq g 0⟩ : First) else f) = f' at h hf2
      cases hx : (ex && Nat.beq g 1)
      · rw [hx, Bool.cond_false] at h
        rw [hx, Bool.cond_false] at hnxt
        simp only [headB] at hnxt
        rw [closes_of_le (hf2.1.trans hnxt.1)] at h
        exact absurd h (by decide)
      · rw [hx, Bool.cond_true] at h
        rw [hnxt.2 hx] at h
        simp only [headB] at h
        rw [closes_exact hf2] at h
        exact absurd h (by decide)
    · omega

theorem aLoop7_sound {q P2 K th cf k S X N lo hi mu : ℕ} {wl : Bool} {f : First}
    {child : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → First → Bool} : ∀ amax a,
    aLoop7 q P2 K th cf k S X N lo hi wl mu f child amax = true → 1 ≤ a → a ≤ amax →
    cellsDo (cellBody q P2 k S X N wl mu f a 1 child) K th cf a lo hi true = true ∧
      (wl = true → cellsDo (cellBody q P2 k S X N wl mu f a 0 child) K th cf a lo hi false = true)
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | amax + 1, a, h, h1, h2 => by
    simp only [aLoop7, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · refine ⟨h.1.1, fun hw => ?_⟩
      rcases h.1.2 with h' | h'
      · rw [hw] at h'; exact absurd h' (by simp)
      · exact h'
    · exact aLoop7_sound amax a h.2 h1 (by omega)

/-- **The node is sound**: if it returns `true` and every state of `skip` is refuted, no list of
runs is valid from the state. -/
theorem node7_sound {R q P2 K LB th cf : ℕ} {skip : List S7}
    (hskip : ∀ s ∈ skip, Refuted7 R q P2 s) :
    ∀ fu k S X N lo hi wl mu f m L, node7 R q P2 K LB th cf skip fu k S X N lo hi wl mu f = true →
      ¬ Valid7 R q P2 m k S X N lo hi wl mu f L
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => absurd h (by simp [node7])
  | fu + 1, k, S, X, N, lo, hi, wl, mu, f, m, L, h, hv => by
    simp only [node7, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hSq, h⟩ := h
    obtain ⟨hk, hS, hlo, hhi, hel, hch, hbud, hN, hmu1, hmum, hfirst, hroot⟩ := hv
    obtain ⟨p, L', rfl⟩ : ∃ p L', L = p :: L' := by
      cases L with
      | nil => simp [oddSum] at hS; omega
      | cons p L' => exact ⟨p, L', rfl⟩
    obtain ⟨hp1, hp2⟩ := hel p (List.mem_cons_self ..)
    have hB : lo ≤ p.2 ∧ p.2 ≤ hi := ⟨hlo, hhi⟩
    have hel2 : ∀ x ∈ p :: L', 1 ≤ x.1 ∧ 1 ≤ x.2 := fun x hx => ⟨(hel x hx).1, by
      have := (hel x hx).2; omega⟩
    rcases h with ((((h | h) | h) | h) | h) | h
    · simp at hk; omega
    · have : mu + 1 ≤ p.2 := by omega
      have := max_le hB.1 this
      omega
    · -- The budget of the runs left, by the six-burst cut at the floor `mu`.
      refine budgetCut_sound (m := mu) (mlo := mu) (Bhi := hi) (w := wl) (L := p :: L') h hmu1
        le_rfl (by omega) ⟨hk, hS, hhi, fun x hx => ⟨(hel x hx).1,
          two_pow_le_of_dvd (Chain7.dvd hch x hx) (hel2 x hx).2, by have := (hel x hx).2; omega⟩,
          Chain7.chain (by omega) (by omega) (fun x hx => by have := (hel x hx).2; omega) hch,
          hbud⟩
    · have := reachOk_of (r := R - k) hel2 hch (by omega) (by simp at hk ⊢; omega) hhi
        (show oddSum (p :: L') = q - S by omega)
      rw [this] at h
      exact absurd h (by decide)
    · have := bandCut_false (r := R - k) (hi := hi) (Q := q - S) hmu1 hN (by simp) hch (by omega)
        (fun x hx => ⟨(hel x hx).1, by have := (hel x hx).2; omega⟩) (by simp at hk ⊢; omega)
        (by omega) hhi hbud LB
      rw [this] at h
      exact absurd h (by decide)
    · -- The first run left is one of the branches.
      have ha : p.1 ≤ min (lg hi) (q - S) := by
        simp only [oddSum] at hS
        exact le_min (le_lg (Nat.le_trans (two_pow_le_of_dvd (Chain7.dvd hch p
          (List.mem_cons_self ..)) (by omega)) hhi)) (by omega)
      have hlo' : max lo (mu + 1) ≤ p.2 := max_le hlo (by omega)
      have hchild : ∀ S' X' N' lo' hi' wl' mu' f' L'',
          (inSkip7 (k + 1) S' X' N' lo' hi' wl' mu' f' skip ||
            node7 R q P2 K LB th cf skip fu (k + 1) S' X' N' lo' hi' wl' mu' f') = true →
          ¬ Valid7 R q P2 m (k + 1) S' X' N' lo' hi' wl' mu' f' L'' := by
        intro S' X' N' lo' hi' wl' mu' f' L'' hc
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc | hc
        · exact inSkip7_sound hc hskip
        · exact node7_sound hskip fu (k + 1) S' X' N' lo' hi' wl' mu' f' m L'' hc
      have hv : Valid7 R q P2 m k S X N lo hi wl mu f (p :: L') :=
        ⟨hk, hS, hlo, hhi, hel, hch, hbud, hN, hmu1, hmum, hfirst, hroot⟩
      have hal := aLoop7_sound _ p.1 h hp1 ha
      rcases chain7_cons.mp hch with ⟨hs, hc'⟩ | ⟨hw, hwr, hc'⟩
      · obtain ⟨c, d, ex, hc1, hc2, hc3, hex, hbody⟩ := cellsDo_sound hal.1 hs.1
          (fun _ => hs.2.1) hlo' hhi
        exact cellBody_sound (B := p.2) hchild hv (by omega) hc2 hc3 hex
          (Or.inl ⟨rfl, hs, hc'⟩) hbody
      · obtain ⟨c, d, ex, hc1, hc2, hc3, hex, hbody⟩ := cellsDo_sound (hal.2 hw) hwr.1
          (fun h => absurd h (by simp)) hlo' hhi
        exact cellBody_sound (B := p.2) hchild hv (by omega) hc2 hc3 hex
          (Or.inr ⟨rfl, hw, hwr, hc'⟩) hbody

/-- **The search is sound.** If `search7` returns `true` and every state of `skip` is refuted,
no least term `m` with `mlo ≤ m ≤ mhi` has a list of runs `RunConfig7 R q P2 m L`. -/
theorem search7_sound {R q P2 K LB th cf mlo mhi : ℕ} {skip : List S7}
    (h : search7 R q P2 K LB th cf mlo mhi skip = true) (hskip : AllRefuted7 R q P2 skip)
    (hm1 : 1 ≤ mlo) {m : ℕ} (hm : mlo ≤ m) (hmhi : m ≤ mhi) (L : List (ℕ × ℕ)) :
    ¬ RunConfig7 R q P2 m L := by
  rintro ⟨⟨a, L', rfl⟩, hlen, hS, hel, hch, hbud⟩
  refine node7_sound hskip.mem _ _ _ _ _ _ _ _ _ _ m _ h ⟨by simpa using hlen, by simpa using hS,
    by simp [headB]; omega, by simp [headB]; omega, hel, hch, by simpa using hbud, le_rfl, hm1, hm,
    fun h => absurd h (by omega), fun _ => rfl⟩

/-- A subtree checked in a declaration of its own. -/
theorem node7_refuted {R q P2 K LB th cf fu : ℕ} {skip : List S7} {s : S7}
    (h : node7 R q P2 K LB th cf skip fu s.k s.S s.X s.N s.lo s.hi s.wl s.mu s.f = true)
    (hskip : AllRefuted7 R q P2 skip) : Refuted7 R q P2 s :=
  fun m L => node7_sound hskip.mem fu s.k s.S s.X s.N s.lo s.hi s.wl s.mu s.f m L h

/-! ## The lengths -/

/-- What the proof needs of one length `j`, with the exact facts of `RunConfig7`. -/
def LengthOk7 (R R1 A E M1 j : ℕ) : Prop :=
  ∀ q m L, 3 ^ q < 2 ^ j → 2 ^ (A * q) ≤ (m + 1) ^ E → (m + 1) * (2 ^ j - 3 ^ q) ≤ R1 * 2 ^ j →
    RunConfig7 R q (2 ^ j) m L → m + 2 ≤ M1

/-- Every length of a run of certificates (`certRun`) is `LengthOk7`. -/
theorem lengthOk7_of_certRun {R R1 A E M1 f j0 q0 : ℕ}
    (h : certRun R1 A E M1 f q0 (2 ^ j0) (3 ^ q0) = true) (hE : 0 < E) (hM1 : 3 * R1 < 2 * M1) :
    ∀ j, j0 ≤ j → j < j0 + f → LengthOk7 R R1 A E M1 j := fun j h1 h2 => by
  obtain ⟨qs, hqs, hqs2, hc⟩ := certRun_sound f j0 q0 h j h1 h2
  exact fun _ _ _ hq hchain hI _ => cert_sound hc hqs hqs2 hE hM1 hq hchain hI

theorem lengthOk7_of_search {R R1 A E M1 j qs mlo mhi : ℕ} (hqs : 3 ^ qs < 2 ^ j)
    (hqs2 : 2 ^ j ≤ 3 ^ (qs + 1)) (hE : 0 < E) (hM1 : 3 * R1 < 2 * M1)
    (hr : rangeOk R1 A E M1 qs (2 ^ j) (3 ^ qs) mlo mhi = true)
    (hs : ∀ m L, mlo ≤ m → m ≤ mhi → ¬ RunConfig7 R qs (2 ^ j) m L) :
    LengthOk7 R R1 A E M1 j := by
  intro q m L hq hchain hI hL
  have hqq : q ≤ qs := by
    by_contra h
    have : 3 ^ (qs + 1) ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases Nat.lt_or_ge q qs with hlt | hge
  · exact succ_le_of_lt_qs hqs hM1 hlt hI
  have hqe : q = qs := by omega
  subst hqe
  by_contra hm
  simp only [rangeOk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
  obtain ⟨h1, h2⟩ := hr
  have hlo : mlo ≤ m := by
    rcases h1 with h1 | h1
    · omega
    · have := two_pow_div_le hE hchain
      omega
  have hhi : m ≤ mhi := by
    have : (m + 1) * (2 ^ j - 3 ^ q) < (mhi + 2) * (2 ^ j - 3 ^ q) := Nat.lt_of_le_of_lt hI h2
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  exact hs m L hlo hhi hL

/-- `start_le_of_budget` with the exact facts: a paradoxical sequence with at most `R` bursts
starts at most at `tb`. -/
theorem start_le_of_budget7 {R R1 A E J0 M1 tb : ℕ} (hR1 : R1 = R + 1)
    (hA : A = 5 ^ R) (hE : E = 5 * BurstsChain.chainW R)
    (hpoly : ∀ j, J0 ≤ j → (4 * j ^ 10) ^ ((2 * R + 1) * 8 ^ R) < 2 ^ (j * 5 ^ R))
    (hlen : ∀ j, 1 ≤ j → j < J0 → LengthOk7 R R1 A E M1 j)
    (htail : ∀ m s, 3 ≤ m → m + 2 ≤ M1 → (∀ t, t ≤ s → m ≤ shortIter t m) →
      shortBursts s m ≤ R → shortIter s m ≤ tb)
    {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ R) : n ≤ tb := by
  have hp' := hp
  obtain ⟨hn2, hlt, hle⟩ := hp'
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  rcases Nat.lt_or_ge j J0 with hJ | hJ
  swap
  · exfalso
    exact absurd (isParadoxical_length_of_shortBursts_le hp h) (Nat.not_le.mpr (hpoly j hJ))
  obtain ⟨p, hpj, hmin⟩ := StoppingTime.exists_min_lt (fun i => shortIter i n) j hj1
  have hg : 2 ^ (A * shortOdd j n) ≤ (shortIter p n + 1) ^ E := by
    rw [hA, hE]
    exact BurstsChain.two_pow_shortOdd_le_of_min hle hpj hmin h
  have hI : (shortIter p n + 1) * (2 ^ j - 3 ^ shortOdd j n) ≤ R1 * 2 ^ j := by
    have h1 := succ_mul_sub_le_of_shortBursts (μ := shortIter p n) hle (fun i _ hij => by
      rcases Nat.lt_or_ge i j with hi | hi
      · exact hmin i hi
      · rw [show i = j by omega]
        exact (hmin 0 hj1).trans hle)
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨s, hsj, hs, hns⟩ := exists_le_shortIter_of_min hle hpj.le hmin
  have hm3 : 3 ≤ shortIter p n := by
    by_contra hc
    have := shortIter_le_two s (shortIter p n) (by omega)
    omega
  obtain ⟨L, hL⟩ := window_runs7 hle hpj hmin (by omega) h
  have hm := hlen j hj1 hJ _ _ L hlt hg hI hL
  have hbs : shortBursts s (shortIter p n) ≤ R := by
    have e := BurstsChain.shortBursts_split_of_min hpj hmin
    have := Bursts.shortBursts_mono hsj (shortIter p n)
    omega
  have := htail (shortIter p n) s hm3 hm hs hbs
  omega

/-- The control: the search does not refute everything. With at most seven runs, at `j = 27` with
17 odd terms it keeps the least terms 27, 31 and 47 of the 33 paradoxical sequences of 27 steps (31
is the least term of 18 of the 29 with seven bursts, among them the one from 164), and at `j = 8`
with five odd terms the least term 5 of the one from 7. -/
theorem search7_control :
    search7 7 17 (2 ^ 27) 16 6 1000 1100 27 27 [] = false ∧
      search7 7 17 (2 ^ 27) 16 6 1000 1100 31 31 [] = false ∧
      search7 7 17 (2 ^ 27) 16 6 1000 1100 47 47 [] = false ∧
      search7 7 5 (2 ^ 8) 16 6 1000 1100 5 5 [] = false := by
  decide +kernel

end FewBursts

end Collatz
