/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsBudget

/-!
# The search over runs that bounds the least term

For a length `j` and `q = q*`, the largest `q` with `3 ^ q < 2 ^ j`, `search` is a depth-first
search, checked by `decide +kernel`, which shows that no list of runs `RunConfig R q (2 ^ j) m L`
(`Heavy/FewBurstsBudget.lean`: the local chain, the budget, `2 ^ a ≤ B` and `m + 1 ≤ B`) exists
for any least term `m` with `mlo ≤ m ≤ mhi` (`search_sound`). It places the runs one after the
other, in cyclic order from the least term, and branches on the odd terms `a` of the next run
(at most `⌊log₂ B⌋`), on a cell `[c, d]` of its `B` (dyadic, with the cells from `th` on merged
into one) and on whether the gap after it is the weak one. A branch is cut when

* the runs placed already exceed the budget, with the least `B` of each cell: the factor
  `(3 ^ a * B - 2 ^ a) / (B - 1)` decreases in `B` (`cell_mono`);
* the runs left cannot pay for the rest of the budget: each factor is below
  `3 ^ a * (mlo + 1) / mlo`, and one of them has `a ≥ aa = ⌈(q - S) / r⌉` for the `r` runs left,
  so `B ≥ Bb = max (mlo + 1) (2 ^ aa)` and its factor is below `3 ^ a * Bb / (Bb - 1)`
  (`budgetCut_sound`);
* the runs left cannot reach `q` odd terms: each run has `a ≤ ⌊log₂ B⌋`, and the next `B` is at
  most `3 ^ a * B / 2 ^ a` (`reach_sound`);
* `q` is reached but the gap back to `m + 1` fails, or more than `R` runs would be needed.

`th` and the cell bounds only affect the speed: every cell layout is sound. The nodes and the
cells have fuel and return `false` when it runs out; the other loops are bounded by their
arguments. A subtree can be checked in a declaration of its own: `node` takes a list of states
(`skip`) that it treats as refuted, and `node_sound` asks for a proof of each of them
(`Refuted`, `node_refuted`), so the declarations together cover the tree.

Only `q = q*` needs the search: for `q < q*` the inequality of `succ_mul_sub_le_of_shortBursts`
alone bounds the least term (`succ_le_of_lt_qs`, the first case of `cert_sound`). At a length
where the certificate of `Heavy/FewBurstsCheck.lean` does not suffice, `rangeOk` checks that the
searched least terms `mlo` to `mhi` contain every one above `M1 - 2` that the chain inequality and
that inequality allow (`lengthOk_of_search`), and `start_le_of_budget` assembles the lengths as
`start_le_of_data` does. `search_control` shows that the search keeps a least term that occurs.

The search combines the budget (Rozier and Terracol's Theorem 4.2 grouped by runs) with the local
chain of `Heavy/FewBurstsBudget.lean`, which has the halving after each run and the single gap
where the window wraps around. The bound on the odd terms of the runs left (`reach`) is
Polik9000's integer chain (*run-growth bounds*, Lemma 4.3, `Ones(Z, r)`).
-/

@[expose] public section

namespace Collatz

namespace FewBursts

/-! ## The functions -/

/-- `lgGo k x acc`: a binary search for `⌊log₂ x⌋`, exact when `2 ^ acc ≤ x < 2 ^ (acc + 2 ^ k)`. -/
def lgGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, x, acc =>
    bif Nat.beq (x >>> (acc + 2 ^ k)) 0 then lgGo k x acc else lgGo k x (acc + 2 ^ k)

/-- `⌊log₂ x⌋` for `0 < x < 2 ^ 1024`, and `x` from `2 ^ 1024` on: in either case `2 ^ a ≤ x`
gives `a ≤ lg x` (`le_lg`), which is all that soundness uses. -/
def lg (x : ℕ) : ℕ := bif Nat.beq (x >>> 1024) 0 then lgGo 10 x 0 else x

/-- The most odd terms that `r` more runs can have when the next one has `B ≤ Bhi`: the greedy
choice `a = lg B` and `B ↦ 3 ^ a * B / 2 ^ a`. -/
def reach : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, B => bif Nat.blt B 2 then 0 else lg B + reach r ((3 ^ lg B * B) >>> lg B)

/-- A state of the search: `k` runs placed with `S` odd terms, the products `X` of their `c - 1`
and `N` of their `3 ^ a * c - 2 ^ a` for the least `c` of their cells, the bound `Bhi` on the next
`B`, and whether the weak gap is still free (`w`). -/
structure SState where
  k : ℕ
  S : ℕ
  X : ℕ
  N : ℕ
  Bhi : ℕ
  w : Bool

/-- Whether a state is in the list. -/
def inSkip (k S X N Bhi : ℕ) (w : Bool) : List SState → Bool
  | [] => false
  | s :: l => (Nat.beq s.k k && Nat.beq s.S S && Nat.beq s.X X && Nat.beq s.N N &&
      Nat.beq s.Bhi Bhi && (s.w == w)) || inSkip k S X N Bhi w l

/-- One gap: the closing gap to the least term fails (`q` reached with a bound below
`mlo + 1`), or the child state is refuted. -/
def gStep (q mlo : ℕ) (child : ℕ → ℕ → ℕ → ℕ → Bool → Bool) (S a X N nb : ℕ) (w : Bool) :
    Bool :=
  (Nat.beq (S + a) q && Nat.blt nb (mlo + 1)) || child (S + a) X N nb w

/-- A run with `a` odd terms and `B` in the cell `[c, d]`: the strong gap after it, and the weak
one if it is still free. -/
def cellPair (q mlo : ℕ) (child : ℕ → ℕ → ℕ → ℕ → Bool → Bool) (S X N a c d : ℕ) (w : Bool) :
    Bool :=
  gStep q mlo child S a (X * (c - 1)) (N * (3 ^ a * c - 2 ^ a))
      ((3 ^ a * d + 2 ^ a) >>> (a + 1)) w &&
    (!w || gStep q mlo child S a (X * (c - 1)) (N * (3 ^ a * c - 2 ^ a))
      ((3 ^ a * d) >>> a) false)

/-- The top of the cell that starts at `c`, with `t = ⌊log₂ c⌋`. -/
def cellTop (th Bhi c t : ℕ) : ℕ := bif Nat.ble th c then Bhi else min Bhi (2 ^ (t + 1) - 1)

/-- The cells from `c` up to `Bhi`, for a run with `a` odd terms. -/
def cellLoop (q mlo th : ℕ) (child : ℕ → ℕ → ℕ → ℕ → Bool → Bool) (S X N Bhi a : ℕ) (w : Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, c, t => Nat.blt Bhi c ||
      (cellPair q mlo child S X N a c (cellTop th Bhi c t) w &&
        cellLoop q mlo th child S X N Bhi a w f (cellTop th Bhi c t + 1) (t + 1))

/-- The runs with `1 ≤ a ≤ amax` odd terms, with `lm = ⌊log₂ (mlo + 1)⌋`. -/
def aLoop (q mlo th lm cf : ℕ) (child : ℕ → ℕ → ℕ → ℕ → Bool → Bool) (S X N Bhi : ℕ) (w : Bool) :
    ℕ → Bool
  | 0 => true
  | a + 1 => cellLoop q mlo th child S X N Bhi (a + 1) w cf (max (mlo + 1) (2 ^ (a + 1)))
      (max lm (a + 1)) && aLoop q mlo th lm cf child S X N Bhi w a

/-- The budget cannot be paid by the `r = R - k` runs left. -/
def budgetCut (R q P2 mlo k S X N : ℕ) : Bool :=
  Nat.blt (N * 3 ^ (q - S) * (mlo + 1) ^ (R - k - 1) *
      max (mlo + 1) (2 ^ ((q - S + (R - k) - 1) / (R - k))))
    (P2 * X * mlo ^ (R - k - 1) * (max (mlo + 1) (2 ^ ((q - S + (R - k) - 1) / (R - k))) - 1))

/-- A node of the search, with fuel. -/
def node (R q P2 mlo th lm cf : ℕ) (skip : List SState) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | f + 1, k, S, X, N, Bhi, w =>
    bif Nat.beq S q then Nat.blt N (P2 * X) else
      Nat.beq k R || Nat.ble Bhi mlo || budgetCut R q P2 mlo k S X N ||
        Nat.blt (S + reach (R - k) Bhi) q ||
        aLoop q mlo th lm cf (fun S' X' N' B' w' => inSkip (k + 1) S' X' N' B' w' skip ||
            node R q P2 mlo th lm cf skip f (k + 1) S' X' N' B' w')
          S X N Bhi w (min (lg Bhi) (q - S))

/-- The first run, which starts at the least term: `B = m + 1` in the one cell
`[mlo + 1, mhi + 1]`, with `1 ≤ a ≤ amax`. -/
def topLoop (R q P2 mlo th lm cf mhi : ℕ) (skip : List SState) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    cellPair q mlo (fun S' X' N' B' w' => inSkip 1 S' X' N' B' w' skip ||
        node R q P2 mlo th lm cf skip R 1 S' X' N' B' w') 0 1 1 (a + 1) (mlo + 1) (mhi + 1) true &&
      topLoop R q P2 mlo th lm cf mhi skip a

/-- The search for the least terms `mlo ≤ m ≤ mhi`. -/
def search (R q P2 mlo mhi th cf : ℕ) (skip : List SState) : Bool :=
  topLoop R q P2 mlo th (lg (mlo + 1)) cf mhi skip (min (lg (mhi + 1)) q)

/-! ## Arithmetic -/

theorem le_lgGo : ∀ k x acc a, x < 2 ^ (acc + 2 ^ k) → 2 ^ a ≤ x → a ≤ lgGo k x acc
  | 0, x, acc, a, h1, h2 => by
    have : 2 ^ a < 2 ^ (acc + 1) := by simpa using Nat.lt_of_le_of_lt h2 h1
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    show a ≤ acc
    omega
  | k + 1, x, acc, a, h1, h2 => by
    unfold lgGo
    rcases Nat.lt_or_ge x (2 ^ (acc + 2 ^ k)) with h | h
    · have e : Nat.beq (x >>> (acc + 2 ^ k)) 0 = true := by
        rw [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
        exact Or.inr h
      rw [e, Bool.cond_true]
      exact le_lgGo k x acc a h h2
    · have e : Nat.beq (x >>> (acc + 2 ^ k)) 0 = false := by
        rw [Bool.eq_false_iff]
        intro h0
        rw [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact absurd h0 (by positivity)
        · omega
      rw [e, Bool.cond_false]
      refine le_lgGo k x (acc + 2 ^ k) a ?_ h2
      rw [Nat.add_assoc, ← Nat.two_mul, ← pow_succ']
      exact h1

theorem beq_shiftRight_iff {x s : ℕ} : Nat.beq (x >>> s) 0 = true ↔ x < 2 ^ s := by
  rw [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (by positivity)
    · exact h
  · exact Or.inr

/-- `2 ^ a ≤ x` gives `a ≤ lg x`. -/
theorem le_lg {a x : ℕ} (h : 2 ^ a ≤ x) : a ≤ lg x := by
  unfold lg
  cases e : Nat.beq (x >>> 1024) 0 with
  | true =>
    rw [Bool.cond_true]
    exact le_lgGo 10 x 0 a (beq_shiftRight_iff.mp e) h
  | false =>
    rw [Bool.cond_false]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h

/-- The factor `(3 ^ a * B - 2 ^ a) / (B - 1)` decreases in `B`, cleared of denominators. -/
theorem cell_mono {a c B : ℕ} (hc : 1 ≤ c) (hcB : c ≤ B) :
    (3 ^ a * B - 2 ^ a) * (c - 1) ≤ (3 ^ a * c - 2 ^ a) * (B - 1) := by
  have h23 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have hu1 : 2 ^ a ≤ 3 ^ a * c := Nat.le_trans h23 (Nat.le_mul_of_pos_right _ hc)
  have hu2 : 2 ^ a ≤ 3 ^ a * B := Nat.le_trans h23 (Nat.le_mul_of_pos_right _ (by omega))
  zify [hu1, hu2, hc, (by omega : 1 ≤ B)]
  have : ((2 : ℤ) ^ a) ≤ 3 ^ a := by exact_mod_cast h23
  have hBc : (c : ℤ) ≤ B := by exact_mod_cast hcB
  nlinarith [mul_le_mul_of_nonneg_left hBc (sub_nonneg.mpr this)]

/-- `3 ^ a * x / 2 ^ a` increases with `a`. -/
theorem div_pow_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : 3 ^ a * x / 2 ^ a ≤ 3 ^ b * x / 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    refine Nat.le_trans (ih (by omega)) ?_
    have e : 3 ^ (a + d) * x / 2 ^ (a + d) = 2 * (3 ^ (a + d) * x) / (2 * 2 ^ (a + d)) :=
      (Nat.mul_div_mul_left _ _ (by norm_num)).symm
    rw [e, show a + (d + 1) = a + d + 1 by omega, pow_succ, pow_succ, Nat.mul_comm (2 ^ (a + d)) 2]
    apply Nat.div_le_div_right
    calc 2 * (3 ^ (a + d) * x) ≤ 3 * (3 ^ (a + d) * x) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ (a + d) * 3 * x := by ring

/-- Either gap bounds the next `B` by `3 ^ a * B / 2 ^ a`. -/
theorem next_le_of_gap {a B B' : ℕ} (hB : 2 ^ a ≤ B) (h : Gap1 a B B' ∨ Gap0 a B B') :
    B' ≤ 3 ^ a * B / 2 ^ a := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
  rcases h with h | h
  · unfold Gap1 at h
    have h3 : 2 ^ a ≤ 3 ^ a * B :=
      Nat.le_trans hB (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ] at h
    nlinarith
  · exact h

theorem eq_nil_of_oddSum {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 1 ≤ x.1) (h : oddSum L = 0) :
    L = [] := by
  cases L with
  | nil => rfl
  | cons p L =>
    have := hL p (List.mem_cons_self ..)
    simp only [oddSum] at h
    omega

theorem predProd_pos {mlo : ℕ} (hm : 1 ≤ mlo) : ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, mlo + 1 ≤ x.2) →
    0 < predProd L
  | [], _ => Nat.one_pos
  | p :: L, h => by
    have := h p (List.mem_cons_self ..)
    exact Nat.mul_pos (by omega) (predProd_pos hm (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-! ## The cuts -/

/-- **Reach.** A list of at most `r` runs, with the chain, whose first run has `B ≤ Bhi`, has at
most `reach r Bhi` odd terms. -/
theorem reach_sound : ∀ (r : ℕ) (L : List (ℕ × ℕ)) (Bhi E : ℕ) (w : Bool),
    (∀ x ∈ L, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2) → Chain w E L → L.length ≤ r → headB L E ≤ Bhi →
    oddSum L ≤ reach r Bhi
  | 0, [], _, _, _, _, _, _, _ => Nat.le_refl _
  | 0, _ :: _, _, _, _, _, _, h, _ => absurd h (by simp)
  | r + 1, [], _, _, _, _, _, _, _ => Nat.zero_le _
  | r + 1, p :: L, Bhi, E, w, hL, hc, hlen, hB => by
    obtain ⟨ha1, ha2⟩ := hL p (List.mem_cons_self ..)
    have hB' : p.2 ≤ Bhi := hB
    have h2 : ¬ Bhi < 2 := by
      have : 2 ≤ 2 ^ p.1 := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by norm_num) ha1
      omega
    have e : Nat.blt Bhi 2 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; exact h2 h
    simp only [reach, e, Bool.cond_false, oddSum]
    have hal : p.1 ≤ lg Bhi := le_lg (Nat.le_trans ha2 hB')
    obtain ⟨w', hg, hc'⟩ : ∃ w', (Gap1 p.1 p.2 (headB L E) ∨ Gap0 p.1 p.2 (headB L E)) ∧
        Chain w' E L := by
      rcases hc with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
      · exact ⟨w, Or.inl h1, h2⟩
      · exact ⟨false, Or.inr h1, h2⟩
    have hnext : headB L E ≤ (3 ^ lg Bhi * Bhi) >>> lg Bhi := by
      rw [Nat.shiftRight_eq_div_pow]
      calc headB L E ≤ 3 ^ p.1 * p.2 / 2 ^ p.1 := next_le_of_gap ha2 hg
        _ ≤ 3 ^ p.1 * Bhi / 2 ^ p.1 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hB')
        _ ≤ 3 ^ lg Bhi * Bhi / 2 ^ lg Bhi := div_pow_mono Bhi hal
    have := reach_sound r L _ E w' (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hc'
      (by simp at hlen; omega) hnext
    omega

theorem oddSum_le_mul {c : ℕ} : ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1 ≤ c) →
    oddSum L ≤ L.length * c
  | [], _ => Nat.zero_le _
  | p :: L, h => by
    have h1 := h p (List.mem_cons_self ..)
    have h2 := oddSum_le_mul (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [oddSum, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- One run against the generic factor: `(3 ^ a * B - 2 ^ a) * mlo ≤ 3 ^ a * (mlo + 1) * (B - 1)`
when `mlo + 1 ≤ B`. -/
theorem factor_le {a B mlo : ℕ} (h : mlo + 1 ≤ B) :
    (3 ^ a * B - 2 ^ a) * mlo ≤ 3 ^ a * (mlo + 1) * (B - 1) := by
  have h1 : B * mlo ≤ (mlo + 1) * (B - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, B = mlo + 1 + d := ⟨B - (mlo + 1), by omega⟩
    rw [show mlo + 1 + d - 1 = mlo + d by omega]
    nlinarith
  calc (3 ^ a * B - 2 ^ a) * mlo ≤ 3 ^ a * B * mlo := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 3 ^ a * (B * mlo) := by ring
    _ ≤ 3 ^ a * ((mlo + 1) * (B - 1)) := Nat.mul_le_mul_left _ h1
    _ = 3 ^ a * (mlo + 1) * (B - 1) := by ring

theorem gen_bound {mlo : ℕ} : ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, mlo + 1 ≤ x.2) →
    runProd L * mlo ^ L.length ≤ 3 ^ oddSum L * (mlo + 1) ^ L.length * predProd L
  | [], _ => by simp [runProd, predProd, oddSum]
  | p :: L, h => by
    have h1 := factor_le (a := p.1) (h p (List.mem_cons_self ..))
    have h2 := gen_bound (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [runProd, predProd, oddSum, List.length_cons]
    calc (3 ^ p.1 * p.2 - 2 ^ p.1) * runProd L * mlo ^ (L.length + 1)
        = ((3 ^ p.1 * p.2 - 2 ^ p.1) * mlo) * (runProd L * mlo ^ L.length) := by ring
      _ ≤ (3 ^ p.1 * (mlo + 1) * (p.2 - 1)) *
          (3 ^ oddSum L * (mlo + 1) ^ L.length * predProd L) := Nat.mul_le_mul h1 h2
      _ = 3 ^ (p.1 + oddSum L) * (mlo + 1) ^ (L.length + 1) * ((p.2 - 1) * predProd L) := by
          rw [pow_add, pow_succ]; ring

theorem spec_bound {mlo Bb aa : ℕ} (hBb : Bb = max (mlo + 1) (2 ^ aa)) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, mlo + 1 ≤ x.2 ∧ 2 ^ x.1 ≤ x.2) → (∃ x ∈ L, aa ≤ x.1) →
    runProd L * (mlo ^ (L.length - 1) * (Bb - 1)) ≤
      3 ^ oddSum L * ((mlo + 1) ^ (L.length - 1) * Bb) * predProd L
  | [], _, ⟨_, hx, _⟩ => absurd hx (by simp)
  | p :: L, h, hex => by
    obtain ⟨hp1, hp2⟩ := h p (List.mem_cons_self ..)
    have hL : ∀ x ∈ L, mlo + 1 ≤ x.2 ∧ 2 ^ x.1 ≤ x.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [runProd, predProd, oddSum, List.length_cons, Nat.add_sub_cancel]
    by_cases hsp : aa ≤ p.1
    · -- The first run is the special one.
      have hBbB : Bb ≤ p.2 := by
        rw [hBb]
        exact max_le hp1 (Nat.le_trans (Nat.pow_le_pow_right (by norm_num) hsp) hp2)
      have hBb1 : 1 ≤ Bb := by rw [hBb]; exact Nat.le_trans (by omega) (le_max_left _ _)
      have h1 : (3 ^ p.1 * p.2 - 2 ^ p.1) * (Bb - 1) ≤ 3 ^ p.1 * Bb * (p.2 - 1) := by
        have h0 : p.2 * (Bb - 1) ≤ Bb * (p.2 - 1) := by
          obtain ⟨d, hd⟩ : ∃ d, p.2 = Bb + d := ⟨p.2 - Bb, by omega⟩
          rw [hd, show Bb + d - 1 = Bb - 1 + d by omega]
          obtain ⟨e, he⟩ : ∃ e, Bb = e + 1 := ⟨Bb - 1, by omega⟩
          rw [he, Nat.add_sub_cancel]
          nlinarith
        calc (3 ^ p.1 * p.2 - 2 ^ p.1) * (Bb - 1) ≤ 3 ^ p.1 * p.2 * (Bb - 1) :=
              Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 3 ^ p.1 * (p.2 * (Bb - 1)) := by ring
          _ ≤ 3 ^ p.1 * (Bb * (p.2 - 1)) := Nat.mul_le_mul_left _ h0
          _ = 3 ^ p.1 * Bb * (p.2 - 1) := by ring
      have h2 := gen_bound (mlo := mlo) (L := L) (fun x hx => (hL x hx).1)
      calc (3 ^ p.1 * p.2 - 2 ^ p.1) * runProd L * (mlo ^ L.length * (Bb - 1))
          = ((3 ^ p.1 * p.2 - 2 ^ p.1) * (Bb - 1)) * (runProd L * mlo ^ L.length) := by ring
        _ ≤ (3 ^ p.1 * Bb * (p.2 - 1)) * (3 ^ oddSum L * (mlo + 1) ^ L.length * predProd L) :=
            Nat.mul_le_mul h1 h2
        _ = 3 ^ (p.1 + oddSum L) * ((mlo + 1) ^ L.length * Bb) * ((p.2 - 1) * predProd L) := by
            rw [pow_add]; ring
    · -- The special run is further on.
      have hex' : ∃ x ∈ L, aa ≤ x.1 := by
        obtain ⟨x, hx, hxa⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hxa hsp
        · exact ⟨x, hx, hxa⟩
      have hne : L ≠ [] := by
        rintro rfl
        obtain ⟨_, hx, _⟩ := hex'
        simp at hx
      have hlen : L.length = L.length - 1 + 1 := by
        have := List.length_pos_of_ne_nil hne
        omega
      have h1 := factor_le (a := p.1) hp1
      have h2 := spec_bound hBb hL hex'
      calc (3 ^ p.1 * p.2 - 2 ^ p.1) * runProd L * (mlo ^ L.length * (Bb - 1))
          = ((3 ^ p.1 * p.2 - 2 ^ p.1) * mlo) *
              (runProd L * (mlo ^ (L.length - 1) * (Bb - 1))) := by
            rw [hlen, pow_succ]; simp only [Nat.add_sub_cancel]; ring
        _ ≤ (3 ^ p.1 * (mlo + 1) * (p.2 - 1)) *
            (3 ^ oddSum L * ((mlo + 1) ^ (L.length - 1) * Bb) * predProd L) := Nat.mul_le_mul h1 h2
        _ = 3 ^ (p.1 + oddSum L) * ((mlo + 1) ^ L.length * Bb) * ((p.2 - 1) * predProd L) := by
            rw [hlen, pow_succ, pow_add]; simp only [Nat.add_sub_cancel]; ring

/-! ## Soundness -/

/-- The runs `L` still to be placed from a state: at most `R - k` of them, `q - S` odd terms, the
first with `B ≤ Bhi`, the chain to `m + 1` with a weak gap only if `w`, and the budget left. -/
def Valid (R q P2 m k S X N Bhi : ℕ) (w : Bool) (L : List (ℕ × ℕ)) : Prop :=
  k + L.length ≤ R ∧ S + oddSum L = q ∧ headB L (m + 1) ≤ Bhi ∧
    (∀ x ∈ L, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2 ∧ m + 1 ≤ x.2) ∧ Chain w (m + 1) L ∧
    P2 * X * predProd L ≤ N * runProd L

/-- No list of runs is valid from the state, for any least term `m ≥ mlo`. -/
def Refuted (R q P2 mlo : ℕ) (s : SState) : Prop :=
  ∀ m L, mlo ≤ m → ¬ Valid R q P2 m s.k s.S s.X s.N s.Bhi s.w L

theorem inSkip_sound {R q P2 mlo k S X N Bhi m : ℕ} {w : Bool} {L : List (ℕ × ℕ)} :
    ∀ {skip : List SState}, inSkip k S X N Bhi w skip = true →
      (∀ s ∈ skip, Refuted R q P2 mlo s) → mlo ≤ m → ¬ Valid R q P2 m k S X N Bhi w L
  | [], h, _, _ => absurd h (by simp [inSkip])
  | s :: l, h, hs, hm => by
    simp only [inSkip, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | h
    · have := hs s (List.mem_cons_self ..) m L hm
      rw [h1, h2, h3, h4, h5, h6] at this
      exact this
    · exact inSkip_sound h (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) hm

/-- A child state: `gStep` refutes every list of runs after the one placed, when the child
function is sound. -/
theorem gStep_sound {R q P2 mlo m k S a X' N' nb : ℕ} {w : Bool} {L : List (ℕ × ℕ)}
    {child : ℕ → ℕ → ℕ → ℕ → Bool → Bool}
    (hchild : ∀ S' X'' N'' B' w' L', child S' X'' N'' B' w' = true →
      ¬ Valid R q P2 m (k + 1) S' X'' N'' B' w' L')
    (hm : mlo ≤ m) (hg : gStep q mlo child S a X' N' nb w = true)
    (hv : Valid R q P2 m (k + 1) (S + a) X' N' nb w L) : False := by
  simp only [gStep, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hg
  rcases hg with ⟨hq, hnb⟩ | hg
  · obtain ⟨-, hS, hB, hel, -, -⟩ := hv
    have : L = [] := eq_nil_of_oddSum (fun x hx => (hel x hx).1) (by omega)
    subst this
    simp only [headB] at hB
    omega
  · exact hchild _ _ _ _ _ _ hg hv

/-- **One cell.** A run `(a, B)` with `c ≤ B ≤ d`, placed from a state, leads to one of the
states that `cellPair` refutes. -/
theorem cellPair_sound {R q P2 mlo m k S X N Bhi a B c d : ℕ} {w : Bool} {L : List (ℕ × ℕ)}
    {child : ℕ → ℕ → ℕ → ℕ → Bool → Bool}
    (hchild : ∀ S' X' N' B' w' L', child S' X' N' B' w' = true →
      ¬ Valid R q P2 m (k + 1) S' X' N' B' w' L')
    (hm1 : 1 ≤ mlo) (hm : mlo ≤ m) (hc1 : 1 ≤ c) (hc : c ≤ B) (hd : B ≤ d)
    (hcell : cellPair q mlo child S X N a c d w = true)
    (hv : Valid R q P2 m k S X N Bhi w ((a, B) :: L)) : False := by
  obtain ⟨hk, hS, -, hel, hch, hbud⟩ := hv
  simp only [cellPair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcell
  obtain ⟨h1, h0⟩ := hcell
  have hel' : ∀ x ∈ L, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2 ∧ m + 1 ≤ x.2 :=
    fun x hx => hel x (List.mem_cons_of_mem _ hx)
  have hB := hel (a, B) (List.mem_cons_self ..)
  simp only [List.length_cons, oddSum] at hk hS
  -- The budget passes on to the child, with the least `B` of the cell.
  have hbud' : P2 * (X * (c - 1)) * predProd L ≤ N * (3 ^ a * c - 2 ^ a) * runProd L := by
    simp only [predProd, runProd] at hbud
    have hm' := cell_mono (a := a) hc1 hc
    have hB1 : 0 < B - 1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hB1
    calc P2 * (X * (c - 1)) * predProd L * (B - 1)
        = (P2 * X * ((B - 1) * predProd L)) * (c - 1) := by ring
      _ ≤ (N * ((3 ^ a * B - 2 ^ a) * runProd L)) * (c - 1) := Nat.mul_le_mul_right _ hbud
      _ = N * runProd L * ((3 ^ a * B - 2 ^ a) * (c - 1)) := by ring
      _ ≤ N * runProd L * ((3 ^ a * c - 2 ^ a) * (B - 1)) := Nat.mul_le_mul_left _ hm'
      _ = N * (3 ^ a * c - 2 ^ a) * runProd L * (B - 1) := by ring
  rcases hch with ⟨hg, hch⟩ | ⟨hw, hg, hch⟩
  · refine gStep_sound hchild hm h1 ⟨by omega, by omega, ?_, hel', hch, hbud'⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
    exact Nat.le_trans hg (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
  · subst hw
    have h0' : gStep q mlo child S a (X * (c - 1)) (N * (3 ^ a * c - 2 ^ a))
        ((3 ^ a * d) >>> a) false = true := by
      rcases h0 with h0 | h0
      · exact absurd h0 (by decide)
      · exact h0
    refine gStep_sound hchild hm h0' ⟨by omega, by omega, ?_, hel', hch, hbud'⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
    exact Nat.le_trans hg (Nat.mul_le_mul_left _ hd)

/-- The cells cover `[c, Bhi]`. -/
theorem cellLoop_sound {q mlo th S X N Bhi a B : ℕ} {w : Bool}
    {child : ℕ → ℕ → ℕ → ℕ → Bool → Bool} : ∀ f c t,
    cellLoop q mlo th child S X N Bhi a w f c t = true → 1 ≤ c → c ≤ B → B ≤ Bhi →
    ∃ c' d', 1 ≤ c' ∧ c' ≤ B ∧ B ≤ d' ∧ cellPair q mlo child S X N a c' d' w = true
  | 0, _, _, h, _, _, _ => absurd h (by simp [cellLoop])
  | f + 1, c, t, h, hc1, hc, hB => by
    simp only [cellLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · omega
    · rcases Nat.lt_or_ge (cellTop th Bhi c t) B with hd | hd
      · exact cellLoop_sound f _ _ h2 (by omega) (by omega) hB
      · exact ⟨c, _, hc1, hc, hd, h1⟩

theorem aLoop_sound {q mlo th lm cf S X N Bhi : ℕ} {w : Bool}
    {child : ℕ → ℕ → ℕ → ℕ → Bool → Bool} : ∀ amax a,
    aLoop q mlo th lm cf child S X N Bhi w amax = true → 1 ≤ a → a ≤ amax →
    cellLoop q mlo th child S X N Bhi a w cf (max (mlo + 1) (2 ^ a)) (max lm a) = true
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | amax + 1, a, h, h1, h2 => by
    simp only [aLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1
    · exact aLoop_sound amax a h.2 h1 (by omega)

theorem topLoop_sound {R q P2 mlo th lm cf mhi : ℕ} {skip : List SState} : ∀ amax a,
    topLoop R q P2 mlo th lm cf mhi skip amax = true → 1 ≤ a → a ≤ amax →
    cellPair q mlo (fun S' X' N' B' w' => inSkip 1 S' X' N' B' w' skip ||
        node R q P2 mlo th lm cf skip R 1 S' X' N' B' w') 0 1 1 a (mlo + 1) (mhi + 1) true = true
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | amax + 1, a, h, h1, h2 => by
    simp only [topLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1
    · exact topLoop_sound amax a h.2 h1 (by omega)

/-- **The budget of the runs left.** -/
theorem budgetCut_sound {R q P2 mlo m k S X N Bhi : ℕ} {w : Bool} {L : List (ℕ × ℕ)}
    (h : budgetCut R q P2 mlo k S X N = true) (hm1 : 1 ≤ mlo) (hm : mlo ≤ m) (hSq : S ≠ q)
    (hv : Valid R q P2 m k S X N Bhi w L) : False := by
  obtain ⟨hk, hS, -, hel, -, hbud⟩ := hv
  unfold budgetCut at h
  rw [Nat.blt_eq] at h
  have hne : L ≠ [] := by
    rintro rfl
    simp [oddSum] at hS
    omega
  have hr' : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  generalize hr : R - k = r at h
  have hrr : L.length ≤ r := by omega
  generalize haa : (q - S + r - 1) / r = aa at h
  generalize hBb : max (mlo + 1) (2 ^ aa) = Bb at h
  have hel2 : ∀ x ∈ L, mlo + 1 ≤ x.2 ∧ 2 ^ x.1 ≤ x.2 :=
    fun x hx => ⟨Nat.le_trans (by omega) (hel x hx).2.2, (hel x hx).2.1⟩
  -- Some run left has at least `aa` odd terms.
  have hsp : ∃ x ∈ L, aa ≤ x.1 := by
    by_contra hno
    have hle : ∀ x ∈ L, x.1 ≤ aa - 1 := fun x hx => by
      by_contra hc
      exact hno ⟨x, hx, by omega⟩
    have h1 := oddSum_le_mul hle
    have h2 : L.length * (aa - 1) ≤ r * (aa - 1) := Nat.mul_le_mul_right _ hrr
    have h3 : aa * r ≤ q - S + r - 1 := by rw [← haa]; exact Nat.div_mul_le_self _ _
    have h4 : r * (aa - 1) = aa * r - r := by rw [Nat.mul_sub_one, Nat.mul_comm]
    omega
  have hspec := spec_bound hBb.symm hel2 hsp
  rw [show oddSum L = q - S by omega] at hspec
  have hpp := predProd_pos hm1 (fun x hx => (hel2 x hx).1)
  generalize predProd L = pp at hbud hspec hpp
  generalize runProd L = rp at hbud hspec
  generalize hK1 : mlo ^ (L.length - 1) * (Bb - 1) = K1 at hspec
  generalize hK2 : (mlo + 1) ^ (L.length - 1) * Bb = K2 at hspec
  have hmain : P2 * X * K1 ≤ N * 3 ^ (q - S) * K2 := by
    apply Nat.le_of_mul_le_mul_right _ hpp
    calc P2 * X * K1 * pp = (P2 * X * pp) * K1 := by ring
      _ ≤ (N * rp) * K1 := Nat.mul_le_mul_right _ hbud
      _ = N * (rp * K1) := by ring
      _ ≤ N * (3 ^ (q - S) * K2 * pp) := Nat.mul_le_mul_left _ hspec
      _ = N * 3 ^ (q - S) * K2 * pp := by ring
  have e1 : r - 1 = (L.length - 1) + (r - L.length) := by omega
  rw [e1, pow_add, pow_add] at h
  have hpow : mlo ^ (r - L.length) ≤ (mlo + 1) ^ (r - L.length) :=
    Nat.pow_le_pow_left (by omega) _
  have : P2 * X * (mlo ^ (L.length - 1) * mlo ^ (r - L.length)) * (Bb - 1) ≤
      N * 3 ^ (q - S) * ((mlo + 1) ^ (L.length - 1) * (mlo + 1) ^ (r - L.length)) * Bb := by
    calc P2 * X * (mlo ^ (L.length - 1) * mlo ^ (r - L.length)) * (Bb - 1)
        = (P2 * X * K1) * mlo ^ (r - L.length) := by rw [← hK1]; ring
      _ ≤ (N * 3 ^ (q - S) * K2) * mlo ^ (r - L.length) := Nat.mul_le_mul_right _ hmain
      _ ≤ (N * 3 ^ (q - S) * K2) * (mlo + 1) ^ (r - L.length) := Nat.mul_le_mul_left _ hpow
      _ = N * 3 ^ (q - S) * ((mlo + 1) ^ (L.length - 1) * (mlo + 1) ^ (r - L.length)) * Bb := by
          rw [← hK2]; ring
  omega

/-- **The search node is sound**: if it returns `true`, and every state of `skip` is refuted, no
list of runs is valid from the state. -/
theorem node_sound {R q P2 mlo th lm cf : ℕ} {skip : List SState}
    (hskip : ∀ s ∈ skip, Refuted R q P2 mlo s) (hm1 : 1 ≤ mlo) :
    ∀ f k S X N Bhi w m L, node R q P2 mlo th lm cf skip f k S X N Bhi w = true → mlo ≤ m →
      ¬ Valid R q P2 m k S X N Bhi w L
  | 0, _, _, _, _, _, _, _, _, h, _ => absurd h (by simp [node])
  | f + 1, k, S, X, N, Bhi, w, m, L, h, hm => by
    intro hv
    simp only [node] at h
    by_cases hSq : S = q
    · rw [show Nat.beq S q = true by rw [Nat.beq_eq]; exact hSq, Bool.cond_true, Nat.blt_eq] at h
      obtain ⟨-, hS, -, hel, -, hbud⟩ := hv
      have : L = [] := eq_nil_of_oddSum (fun x hx => (hel x hx).1) (by omega)
      subst this
      simp only [predProd, runProd, Nat.mul_one] at hbud
      omega
    rw [show Nat.beq S q = false by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hSq,
      Bool.cond_false] at h
    simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨hk, hS, hB, hel, hch, hbud⟩ := hv
    obtain ⟨p, L', rfl⟩ : ∃ p L', L = p :: L' := by
      cases L with
      | nil => simp [oddSum] at hS; omega
      | cons p L' => exact ⟨p, L', rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hel p (List.mem_cons_self ..)
    have hBp : p.2 ≤ Bhi := hB
    rcases h with (((h | h) | h) | h) | h
    · simp at hk; omega
    · omega
    · exact budgetCut_sound h hm1 hm hSq ⟨hk, hS, hB, hel, hch, hbud⟩
    · have := reach_sound (R - k) (p :: L') Bhi (m + 1) w
        (fun x hx => ⟨(hel x hx).1, (hel x hx).2.1⟩)
        hch (by omega) hB
      omega
    · -- The first run left is one of the branches.
      have ha : p.1 ≤ min (lg Bhi) (q - S) := by
        simp only [oddSum] at hS
        exact le_min (le_lg (Nat.le_trans hp2 hBp)) (by omega)
      have hcl := aLoop_sound _ p.1 h hp1 ha
      obtain ⟨c', d', hc1, hc, hd, hcell⟩ := cellLoop_sound _ _ _ hcl
        (Nat.le_trans (by omega) (le_max_left _ _)) (max_le (by omega) hp2) hBp
      refine cellPair_sound (B := p.2) (L := L') ?_ hm1 hm hc1 hc hd hcell
        ⟨hk, hS, hB, hel, hch, hbud⟩
      intro S' X' N' B' w' L'' hchild hv'
      simp only [Bool.or_eq_true] at hchild
      rcases hchild with hchild | hchild
      · exact inSkip_sound hchild hskip hm hv'
      · exact node_sound hskip hm1 f (k + 1) S' X' N' B' w' m L'' hchild hm hv'

/-- **The search is sound.** If `search` returns `true` and every state of `skip` is refuted, no
least term `m` with `mlo ≤ m ≤ mhi` has a list of runs `RunConfig R q P2 m L`. -/
theorem search_sound {R q P2 mlo mhi th cf : ℕ} {skip : List SState}
    (h : search R q P2 mlo mhi th cf skip = true) (hskip : ∀ s ∈ skip, Refuted R q P2 mlo s)
    (hm1 : 1 ≤ mlo) {m : ℕ} (hm : mlo ≤ m) (hmhi : m ≤ mhi) (L : List (ℕ × ℕ)) :
    ¬ RunConfig R q P2 m L := by
  rintro ⟨⟨a, L', rfl⟩, hlen, hS, hel, hch, hbud⟩
  obtain ⟨ha1, ha2, -⟩ := hel (a, m + 1) (List.mem_cons_self ..)
  have ha : a ≤ min (lg (mhi + 1)) q := by
    simp only [oddSum] at hS
    exact le_min (le_lg (Nat.le_trans (show 2 ^ a ≤ m + 1 from ha2) (by omega))) (by omega)
  have hcell := topLoop_sound _ a h ha1 ha
  refine cellPair_sound (R := R) (q := q) (P2 := P2) (m := m) (k := 0) (S := 0) (X := 1) (N := 1)
    (Bhi := mhi + 1) (B := m + 1)
    (L := L') ?_ hm1 hm (by omega) (by omega) (by omega) hcell
    ⟨by omega, by omega, by simp [headB]; omega, hel, hch, by simpa using hbud⟩
  intro S' X' N' B' w' L'' hchild hv'
  simp only [Bool.or_eq_true] at hchild
  rcases hchild with hchild | hchild
  · exact inSkip_sound hchild hskip hm hv'
  · exact node_sound hskip hm1 R 1 S' X' N' B' w' m L'' hchild hm hv'

/-- The states of a list, each refuted. -/
def AllRefuted (R q P2 mlo : ℕ) : List SState → Prop
  | [] => True
  | s :: l => Refuted R q P2 mlo s ∧ AllRefuted R q P2 mlo l

theorem AllRefuted.mem {R q P2 mlo : ℕ} : ∀ {l : List SState}, AllRefuted R q P2 mlo l →
    ∀ s ∈ l, Refuted R q P2 mlo s
  | [], _, _, h => absurd h (by simp)
  | s' :: l, ⟨h1, h2⟩, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact AllRefuted.mem h2 s hs

/-- A subtree checked in a declaration of its own. -/
theorem node_refuted {R q P2 mlo th lm cf f : ℕ} {skip : List SState} {s : SState}
    (h : node R q P2 mlo th lm cf skip f s.k s.S s.X s.N s.Bhi s.w = true)
    (hskip : AllRefuted R q P2 mlo skip) (hm1 : 1 ≤ mlo) : Refuted R q P2 mlo s :=
  fun m L hm => node_sound hskip.mem hm1 f s.k s.S s.X s.N s.Bhi s.w m L h hm

/-! ## The lengths -/

/-- What the proof needs of one length `j`: a least term `m` with the chain inequality, the
inequality of `succ_mul_sub_le_of_shortBursts` and a list of runs is at most `M1 - 2`. -/
def LengthOk (R R1 A E M1 j : ℕ) : Prop :=
  ∀ q m L, 3 ^ q < 2 ^ j → 2 ^ (A * q) ≤ (m + 1) ^ E → (m + 1) * (2 ^ j - 3 ^ q) ≤ R1 * 2 ^ j →
    RunConfig R q (2 ^ j) m L → m + 2 ≤ M1

theorem lengthOk_of_cert {R R1 A E M1 j qs : ℕ}
    (hc : certOk R1 A E M1 qs (2 ^ j) (3 ^ qs) = true) (hqs : 3 ^ qs < 2 ^ j)
    (hqs2 : 2 ^ j ≤ 3 ^ (qs + 1)) (hE : 0 < E) (hM1 : 3 * R1 < 2 * M1) : LengthOk R R1 A E M1 j :=
  fun _ _ _ hq hchain hI _ => cert_sound hc hqs hqs2 hE hM1 hq hchain hI

/-- `q < q*`: then `3 * (2 ^ j - 3 ^ q) > 2 * 2 ^ j`, and `3 * R1 < 2 * M1` bounds the least term
(the first case of `cert_sound`). -/
theorem succ_le_of_lt_qs {R1 M1 j qs q m : ℕ} (hqs : 3 ^ qs < 2 ^ j) (hM1 : 3 * R1 < 2 * M1)
    (hlt : q < qs) (hI : (m + 1) * (2 ^ j - 3 ^ q) ≤ R1 * 2 ^ j) : m + 2 ≤ M1 := by
  have h3 : 3 * 3 ^ q ≤ 3 ^ qs := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hlt
  have hd : 2 * 2 ^ j < 3 * (2 ^ j - 3 ^ q) := by omega
  have h4 : (m + 1) * (2 * 2 ^ j) < (m + 1) * (3 * (2 ^ j - 3 ^ q)) :=
    Nat.mul_lt_mul_of_pos_left hd (by omega)
  have h5 : (2 * (m + 1)) * 2 ^ j < (3 * R1) * 2 ^ j := by
    calc (2 * (m + 1)) * 2 ^ j = (m + 1) * (2 * 2 ^ j) := by ring
      _ < (m + 1) * (3 * (2 ^ j - 3 ^ q)) := h4
      _ = 3 * ((m + 1) * (2 ^ j - 3 ^ q)) := by ring
      _ ≤ 3 * (R1 * 2 ^ j) := Nat.mul_le_mul_left _ hI
      _ = (3 * R1) * 2 ^ j := by ring
  have := Nat.lt_of_mul_lt_mul_right h5
  omega

/-- Every length of a run of certificates (`certRun`) is `LengthOk`. -/
theorem lengthOk_of_certRun {R R1 A E M1 f j0 q0 : ℕ}
    (h : certRun R1 A E M1 f q0 (2 ^ j0) (3 ^ q0) = true) (hE : 0 < E) (hM1 : 3 * R1 < 2 * M1) :
    ∀ j, j0 ≤ j → j < j0 + f → LengthOk R R1 A E M1 j := fun j h1 h2 => by
  obtain ⟨qs, hqs, hqs2, hc⟩ := certRun_sound f j0 q0 h j h1 h2
  exact lengthOk_of_cert hc hqs hqs2 hE hM1

/-- The range of least terms that the search must cover at a length, with `p2 = 2 ^ j` and
`p3 = 3 ^ q*`: `mlo` is at most `M1 - 1` or at most the chain's bound `2 ^ ⌊A * q* / E⌋ - 1`,
and `mhi + 1` is above the bound `R1 * 2 ^ j / (2 ^ j - 3 ^ q*)`. -/
def rangeOk (R1 A E M1 q p2 p3 mlo mhi : ℕ) : Bool :=
  (Nat.ble mlo (M1 - 1) || Nat.ble (mlo + 1) (2 ^ (A * q / E))) &&
    Nat.blt (R1 * p2) ((mhi + 2) * (p2 - p3))

theorem lengthOk_of_search {R R1 A E M1 j qs mlo mhi : ℕ} (hqs : 3 ^ qs < 2 ^ j)
    (hqs2 : 2 ^ j ≤ 3 ^ (qs + 1)) (hE : 0 < E) (hM1 : 3 * R1 < 2 * M1)
    (hr : rangeOk R1 A E M1 qs (2 ^ j) (3 ^ qs) mlo mhi = true)
    (hs : ∀ m L, mlo ≤ m → m ≤ mhi → ¬ RunConfig R qs (2 ^ j) m L) : LengthOk R R1 A E M1 j := by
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

/-- A paradoxical sequence with at most `R` bursts starts at most at `tb`, given the data for `R`:
`R1 = R + 1`, `A = 5 ^ R`, `E = 5 * chainW R`, the length bound from `J0` on, `LengthOk` for
every length below `J0` (a certificate or a search), and the excursion bound `tb` for the least
terms `3 ≤ m ≤ M1 - 2`. -/
theorem start_le_of_budget {R R1 A E J0 M1 tb : ℕ} (hR1 : R1 = R + 1)
    (hA : A = 5 ^ R) (hE : E = 5 * BurstsChain.chainW R)
    (hpoly : ∀ j, J0 ≤ j → (4 * j ^ 10) ^ ((2 * R + 1) * 8 ^ R) < 2 ^ (j * 5 ^ R))
    (hlen : ∀ j, 1 ≤ j → j < J0 → LengthOk R R1 A E M1 j)
    (htail : ∀ m s, 3 ≤ m → m + 2 ≤ M1 → (∀ t, t ≤ s → m ≤ shortIter t m) →
      shortBursts s m ≤ R → shortIter s m ≤ tb)
    {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ R) : n ≤ tb := by
  have hp' := hp
  obtain ⟨hn2, hlt, hle⟩ := hp'
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  rcases Nat.lt_or_ge j J0 with hJ | hJ
  swap
  · -- Too long for `R` bursts.
    exfalso
    exact absurd (isParadoxical_length_of_shortBursts_le hp h) (Nat.not_le.mpr (hpoly j hJ))
  -- The least of the first `j` terms.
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
  -- The terms from the least term on are at least the least term, end at or above `n`, and hold
  -- at most `R` bursts.
  obtain ⟨s, hsj, hs, hns⟩ := exists_le_shortIter_of_min hle hpj.le hmin
  have hm3 : 3 ≤ shortIter p n := by
    by_contra hc
    have := shortIter_le_two s (shortIter p n) (by omega)
    omega
  obtain ⟨L, hL⟩ := window_runs hle hpj hmin (by omega) h
  have hm := hlen j hj1 hJ _ _ L hlt hg hI hL
  have hbs : shortBursts s (shortIter p n) ≤ R := by
    have e := BurstsChain.shortBursts_split_of_min hpj hmin
    have := Bursts.shortBursts_mono hsj (shortIter p n)
    omega
  have := htail (shortIter p n) s hm3 hm hs hbs
  omega

/-- The control: the search does not refute everything. It keeps the least term 47 of the
paradoxical sequences of 27 steps from 440 and 880, which have six bursts and 17 odd terms. -/
theorem search_control : search 6 17 (2 ^ 27) 47 47 1221 1100 [] = false := by
  decide +kernel

end FewBursts

end Collatz
