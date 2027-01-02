/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Collatz.Parity
public import Collatz.ParadoxFinite

/-!
# Parity blocks in a coefficient corridor, counted

The coefficient of the first `k` shortcut steps from `r` is `3 ^ shortOdd k r / 2 ^ k`. A word of
`b` parities is a *corridor word* for the cap `K = num / den` when the coefficients at its dates
`0, …, b` have largest over smallest at most `K` (`IsCorridor`); the words of length `b` are the
residues mod `2 ^ b` (Terras's periodicity theorem, `Collatz/Parity.lean`), so the set `U_b(K)` of
E. De Jesús (*Exception-Free First Coefficient Crossings in Bounded Collatz Corridors*, Zenodo,
doi:10.5281/zenodo.25736489, 2026, not refereed; Proposition 8) is here `corridorSet num den b`, a
set of residues below `2 ^ b`.

* `length_le_add_card`: his Lemma 9. If the first `t` states of a trajectory are distinct and
  below `2 ^ b`, and every coefficient before `t` lies in `[1, K]`, then `t ≤ b + |U_b(K)|`: the
  blocks of length `b` that start before `t - b` are distinct corridor words.
* `card_corridorSet_add_le`: `|U_(b1+b2)| ≤ |U_b1| * |U_b2|`, since a corridor word splits into two.
* `card_corridorSet_le_bound`: the upper bound of his Proposition 8 (which is an equality there),
  `|U_b(K)| ≤ Σ_(i ≤ b) 2 ^ (SL i + SR (b - i))` for `K < 9`, where `SL i` and `SR n` count the
  eligible offsets `-i, …, -1` and `1, …, n` (`eL`, `eR`). It is stated for the lengths `b` at
  which `fl j = ⌊15601 j / 24727⌋` is `⌊j log_3 2⌋` for every `1 ≤ j ≤ b` (`FlOk`; the kernel
  checks it where it is used). The proof sorts the words by the date `i` of a least
  coefficient and its odd count `δ` there, and counts the residues whose odd counts are allowed
  date by date (`card_le_of_allowed`): the two lifts `r` and `r + 2 ^ k` of a residue differ in
  parity at step `k`, so each date contributes a factor 2 only where two consecutive odd counts
  are allowed, which needs an eligible offset.
* `fastBound_eq`: the same bound computed from prefix sums in `O(b)` steps, for the kernel.
* `convRun`, `bound_eq_of_convRun`: the same bound checked by one walk over `i = 0, …, b` whose
  recursion stays shallow, used for the cap 10/3 (`Heavy/CorridorTenRuns.lean`), where the
  kernel's recursion on the lists of `fastBound` would be too deep.

Everything here is generic in the cap `num / den`.
-/

@[expose] public section

namespace Collatz

namespace Corridor

/-! ## The trajectory, step by step -/

theorem shortIter_add (a b n : ℕ) : shortIter (a + b) n = shortIter b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih (shortStep n)

theorem shortOdd_add (a b n : ℕ) :
    shortOdd (a + b) n = shortOdd a n + shortOdd b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortOdd, shortIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (if n % 2 = 0 then 0 else 1) + shortOdd (a + b) (shortStep n) =
      ((if n % 2 = 0 then 0 else 1) + shortOdd a (shortStep n)) +
        shortOdd b (shortIter a (shortStep n))
    rw [ih (shortStep n), Nat.add_assoc]

theorem shortIter_succ' (j n : ℕ) : shortIter (j + 1) n = shortStep (shortIter j n) := by
  rw [shortIter_add]
  rfl

theorem shortOdd_succ' (j n : ℕ) : shortOdd (j + 1) n = shortOdd j n + shortIter j n % 2 := by
  rw [shortOdd_add]
  show shortOdd j n + ((if shortIter j n % 2 = 0 then 0 else 1) + 0) = _
  split <;> omega

theorem shortOdd_le_of_le {i k : ℕ} (h : i ≤ k) (n : ℕ) : shortOdd i n ≤ shortOdd k n := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shortOdd_add]
  omega

/-! ## Residues -/

/-- `shortOdd k` depends only on the parities of the first `k` terms. -/
theorem shortOdd_eq_of_parity {x y : ℕ} :
    ∀ k, (∀ i, i < k → shortIter i x % 2 = shortIter i y % 2) → shortOdd k x = shortOdd k y
  | 0, _ => rfl
  | k + 1, h => by
    rw [shortOdd_succ', shortOdd_succ', shortOdd_eq_of_parity k (fun i hi => h i (by omega)),
      h k (by omega)]

/-- The odd counts of the first `k ≤ b` steps are those of the residue mod `2 ^ b`. -/
theorem shortOdd_mod {k b : ℕ} (hk : k ≤ b) (x : ℕ) : shortOdd k (x % 2 ^ b) = shortOdd k x := by
  have h := (forall_parity_eq_iff_mod_eq b (x % 2 ^ b) x).2 (Nat.mod_mod _ _)
  exact shortOdd_eq_of_parity k (fun i hi => h i (by omega))

/-- The two lifts `r` and `r + 2 ^ b` of a residue have the same odd count over `b` steps and
different parities at step `b`. -/
theorem shortOdd_lifts (r b : ℕ) :
    shortOdd b (r + 2 ^ b) = shortOdd b r ∧
      (shortOdd (b + 1) r = shortOdd b r ∧ shortOdd (b + 1) (r + 2 ^ b) = shortOdd b r + 1 ∨
        shortOdd (b + 1) r = shortOdd b r + 1 ∧ shortOdd (b + 1) (r + 2 ^ b) = shortOdd b r) := by
  have h1 := shortIter_add_two_pow_mul r 1 b
  have h2 := shortOdd_add_two_pow_mul r 1 b
  rw [Nat.mul_one] at h1 h2
  have h3 : 3 ^ shortOdd b r % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  refine ⟨h2, ?_⟩
  rw [shortOdd_succ', shortOdd_succ', h1, h2]
  omega

/-! ## Counting residues by their odd counts -/

/-- If at each date `k + 1` at most one of two consecutive values is allowed unless `ε k ≥ 1`,
then the residues below `2 ^ b` whose odd counts at the dates `0, …, b` are all allowed number at
most `2 ^ (ε 0 + … + ε (b - 1))`, and none if the value `0` is not allowed at date `0`. -/
theorem card_le_of_allowed (A : ℕ → ℕ → Prop) [∀ k x, Decidable (A k x)] (ε : ℕ → ℕ) :
    ∀ b, (∀ k, k < b → ∀ x, A (k + 1) x → A (k + 1) (x + 1) → 1 ≤ ε k) →
      ((Finset.range (2 ^ b)).filter (fun r => ∀ k, k ≤ b → A k (shortOdd k r))).card ≤
        (if A 0 0 then 1 else 0) * 2 ^ (∑ k ∈ Finset.range b, ε k)
  | 0, _ => by
    rw [pow_zero, Finset.range_one, Finset.sum_range_zero, pow_zero, Nat.mul_one]
    by_cases h : A 0 0
    · rw [ite_eq_left h]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [ite_eq_right h, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r hr hall
      rw [Finset.mem_singleton] at hr
      subst hr
      exact h (hall 0 le_rfl)
  | b + 1, hε => by
    set S := (Finset.range (2 ^ b)).filter (fun r => ∀ k, k ≤ b → A k (shortOdd k r)) with hS
    set S' := (Finset.range (2 ^ (b + 1))).filter
      (fun r => ∀ k, k ≤ b + 1 → A k (shortOdd k r)) with hS'
    have ih := card_le_of_allowed A ε b (fun k hk => hε k (by omega))
    have hmaps : ∀ r ∈ S', r % 2 ^ b ∈ S := by
      intro r hr
      rw [hS', Finset.mem_filter] at hr
      rw [hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.two_pow_pos b), fun k hk => ?_⟩
      rw [shortOdd_mod hk]
      exact hr.2 k (by omega)
    have hfib : ∀ y ∈ S, (S'.filter (fun r => r % 2 ^ b = y)).card ≤ 2 ^ ε b := by
      intro y hy
      rw [hS, Finset.mem_filter, Finset.mem_range] at hy
      have hsub : S'.filter (fun r => r % 2 ^ b = y) ⊆ {y, y + 2 ^ b} := by
        intro r hr
        rw [Finset.mem_filter, hS', Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_insert, Finset.mem_singleton]
        have hlt : r < 2 * 2 ^ b := by rw [← Nat.pow_succ']; exact hr.1.1
        have := Nat.mod_add_div r (2 ^ b)
        have hq : r / 2 ^ b < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)]
          linarith
        interval_cases hqv : r / 2 ^ b
        · left; omega
        · right; omega
      rcases Nat.eq_zero_or_pos (ε b) with h0 | hpos
      · rw [h0, pow_zero]
        refine Finset.card_le_one.2 (fun r1 h1 r2 h2 => ?_)
        have m1 := hsub h1
        have m2 := hsub h2
        rw [Finset.mem_filter, hS', Finset.mem_filter] at h1 h2
        by_contra hne
        -- both lifts are allowed at date `b + 1`
        have hy2 : A (b + 1) (shortOdd (b + 1) y) ∧ A (b + 1) (shortOdd (b + 1) (y + 2 ^ b)) := by
          rw [Finset.mem_insert, Finset.mem_singleton] at m1 m2
          rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
          · exact absurd (e1.trans e2.symm) hne
          · subst e1; subst e2; exact ⟨h1.1.2 (b + 1) le_rfl, h2.1.2 (b + 1) le_rfl⟩
          · subst e1; subst e2; exact ⟨h2.1.2 (b + 1) le_rfl, h1.1.2 (b + 1) le_rfl⟩
          · exact absurd (e1.trans e2.symm) hne
        obtain ⟨_, hl⟩ := shortOdd_lifts y b
        rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2] at hy2
          have := hε b (by omega) _ hy2.1 hy2.2
          omega
        · rw [e1, e2] at hy2
          have := hε b (by omega) _ hy2.2 hy2.1
          omega
      · calc (S'.filter (fun r => r % 2 ^ b = y)).card ≤ ({y, y + 2 ^ b} : Finset ℕ).card :=
              Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ε b := Nat.pow_le_pow_right (by norm_num) hpos
    have hcard := Finset.card_le_mul_card_image_of_maps_to hmaps (2 ^ ε b) hfib
    calc S'.card ≤ 2 ^ ε b * S.card := hcard
      _ ≤ 2 ^ ε b * ((if A 0 0 then 1 else 0) * 2 ^ (∑ k ∈ Finset.range b, ε k)) :=
          Nat.mul_le_mul_left _ ih
      _ = (if A 0 0 then 1 else 0) * 2 ^ (∑ k ∈ Finset.range (b + 1), ε k) := by
          rw [Finset.sum_range_succ, pow_add]
          ring


/-! ## Corridor words, as residues -/

/-- The trajectory of `r` has a *corridor word* of length `b` for the cap `num / den`: the
coefficients `3 ^ shortOdd k r / 2 ^ k` at the dates `k ≤ b` have largest over smallest at most
`num / den`. This is membership in the paper's `U_b(K)`, for the word of the first `b` parities of
`r`, which is the residue of `r` mod `2 ^ b`. -/
def IsCorridor (num den b r : ℕ) : Prop :=
  ∀ k, k ≤ b → ∀ k', k' ≤ b → den * 3 ^ shortOdd k r * 2 ^ k' ≤ num * 3 ^ shortOdd k' r * 2 ^ k

instance (num den b : ℕ) : DecidablePred (IsCorridor num den b) := fun r => by
  unfold IsCorridor
  infer_instance

/-- The residues mod `2 ^ b` with a corridor word: the paper's `U_b(K)`. -/
def corridorSet (num den b : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ b)).filter (IsCorridor num den b)

/-- Cancel `3 ^ D * 2 ^ c` in a comparison of coefficients at the dates `c + k` and `c + k'`. -/
theorem coef_cancel {num den D X Y c k k' : ℕ}
    (h : den * 3 ^ (D + X) * 2 ^ (c + k') ≤ num * 3 ^ (D + Y) * 2 ^ (c + k)) :
    den * 3 ^ X * 2 ^ k' ≤ num * 3 ^ Y * 2 ^ k := by
  have hpos : 0 < 3 ^ D * 2 ^ c := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 3 ^ D * 2 ^ c * (den * 3 ^ X * 2 ^ k') = den * 3 ^ (D + X) * 2 ^ (c + k') := by
        rw [pow_add, pow_add]; ring
    _ ≤ num * 3 ^ (D + Y) * 2 ^ (c + k) := h
    _ = 3 ^ D * 2 ^ c * (num * 3 ^ Y * 2 ^ k) := by rw [pow_add, pow_add]; ring

/-- A block inside a stretch of the trajectory where every coefficient lies in `[1, num/den]` is a
corridor word. -/
theorem isCorridor_of_block {num den m i b : ℕ}
    (hlow : ∀ u, u ≤ i + b → 2 ^ u ≤ 3 ^ shortOdd u m)
    (hcap : ∀ u, u ≤ i + b → den * 3 ^ shortOdd u m ≤ num * 2 ^ u) :
    IsCorridor num den b (shortIter i m) := by
  intro k hk k' hk'
  have h1 := hcap (i + k) (by omega)
  have h2 := hlow (i + k') (by omega)
  rw [shortOdd_add] at h1 h2
  apply coef_cancel (D := shortOdd i m) (c := i)
  calc den * 3 ^ (shortOdd i m + shortOdd k (shortIter i m)) * 2 ^ (i + k')
      ≤ num * 2 ^ (i + k) * 3 ^ (shortOdd i m + shortOdd k' (shortIter i m)) :=
        Nat.mul_le_mul h1 h2
    _ = num * 3 ^ (shortOdd i m + shortOdd k' (shortIter i m)) * 2 ^ (i + k) := by ring

/-- **Lemma 9 of De Jesús.** If the first `t` states of a trajectory are distinct and below
`2 ^ b`, and every coefficient before `t` lies in `[1, num/den]`, then `t ≤ b + |U_b|`. -/
theorem length_le_add_card {num den m t b : ℕ}
    (hdist : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j)
    (hsmall : ∀ i, i < t → shortIter i m < 2 ^ b)
    (hlow : ∀ i, i < t → 2 ^ i ≤ 3 ^ shortOdd i m)
    (hcap : ∀ i, i < t → den * 3 ^ shortOdd i m ≤ num * 2 ^ i) :
    t ≤ b + (corridorSet num den b).card := by
  by_cases h : t ≤ b
  · omega
  have hinj : Set.InjOn (fun i => shortIter i m) (Finset.range (t - b) : Set ℕ) := by
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hdist i j (by omega) (by omega) e
  have hmaps : ∀ i ∈ Finset.range (t - b), shortIter i m ∈ corridorSet num den b := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [corridorSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨hsmall i (by omega), isCorridor_of_block (fun u hu => hlow u (by omega))
      (fun u hu => hcap u (by omega))⟩
  have := Finset.card_le_card_of_injOn (fun i => shortIter i m) hmaps hinj
  rw [Finset.card_range] at this
  omega

/-- The parity words of `r` of length `b1 + b2` split into words of lengths `b1` and `b2`. -/
theorem isCorridor_left {num den b1 b2 r : ℕ} (h : IsCorridor num den (b1 + b2) r) :
    IsCorridor num den b1 (r % 2 ^ b1) := by
  intro k hk k' hk'
  rw [shortOdd_mod hk, shortOdd_mod hk']
  exact h k (by omega) k' (by omega)

theorem isCorridor_right {num den b1 b2 r : ℕ} (h : IsCorridor num den (b1 + b2) r) :
    IsCorridor num den b2 (shortIter b1 r % 2 ^ b2) := by
  intro k hk k' hk'
  rw [shortOdd_mod hk, shortOdd_mod hk']
  have h1 := h (b1 + k) (by omega) (b1 + k') (by omega)
  rw [shortOdd_add, shortOdd_add] at h1
  exact coef_cancel h1

/-- The counts of corridor words are submultiplicative: `|U_(b1+b2)| ≤ |U_b1| * |U_b2|`. -/
theorem card_corridorSet_add_le (num den b1 b2 : ℕ) :
    (corridorSet num den (b1 + b2)).card ≤
      (corridorSet num den b1).card * (corridorSet num den b2).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r => (r % 2 ^ b1, shortIter b1 r % 2 ^ b2)) ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, corridorSet, Finset.mem_filter] at hr
    rw [Finset.mem_coe, Finset.mem_product, corridorSet, corridorSet, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ (Nat.two_pow_pos _), isCorridor_left hr.2⟩,
      ⟨Nat.mod_lt _ (Nat.two_pow_pos _), isCorridor_right hr.2⟩⟩
  · intro r hr r' hr' e
    rw [Finset.mem_coe, corridorSet, Finset.mem_filter, Finset.mem_range] at hr hr'
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hr1 := Nat.mod_add_div r (2 ^ b1)
    have hr1' := Nat.mod_add_div r' (2 ^ b1)
    have hq : r / 2 ^ b1 < 2 ^ b2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm]; exact hr.1
    have hq' : r' / 2 ^ b1 < 2 ^ b2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm]; exact hr'.1
    have t1 := shortIter_add_two_pow_mul (r % 2 ^ b1) (r / 2 ^ b1) b1
    have t2 := shortIter_add_two_pow_mul (r % 2 ^ b1) (r' / 2 ^ b1) b1
    rw [hr1] at t1
    rw [e1, hr1'] at t2
    rw [t1, t2, ← e1] at e2
    have hmod : 3 ^ shortOdd b1 (r % 2 ^ b1) * (r / 2 ^ b1) ≡
        3 ^ shortOdd b1 (r % 2 ^ b1) * (r' / 2 ^ b1) [MOD 2 ^ b2] :=
      Nat.ModEq.add_left_cancel' _ e2
    have hcop : Nat.Coprime (2 ^ b2) (3 ^ shortOdd b1 (r % 2 ^ b1)) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have hq2 := Nat.ModEq.cancel_left_of_coprime hcop hmod
    have hqq : r / 2 ^ b1 = r' / 2 ^ b1 := by
      unfold Nat.ModEq at hq2
      rwa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at hq2
    rw [← hr1, ← hr1', e1, hqq]

/-- `|U_(B * k + b)| ≤ |U_B| ^ k * |U_b|`. -/
theorem card_corridorSet_mul_add_le (num den B b : ℕ) :
    ∀ k, (corridorSet num den (B * k + b)).card ≤
      (corridorSet num den B).card ^ k * (corridorSet num den b).card
  | 0 => by simp
  | k + 1 => by
    have ih := card_corridorSet_mul_add_le num den B b k
    calc (corridorSet num den (B * (k + 1) + b)).card
        = (corridorSet num den (B + (B * k + b))).card := by
          rw [show B * (k + 1) + b = B + (B * k + b) by ring]
      _ ≤ (corridorSet num den B).card * (corridorSet num den (B * k + b)).card :=
          card_corridorSet_add_le _ _ _ _
      _ ≤ (corridorSet num den B).card *
            ((corridorSet num den B).card ^ k * (corridorSet num den b).card) :=
          Nat.mul_le_mul_left _ ih
      _ = (corridorSet num den B).card ^ (k + 1) * (corridorSet num den b).card := by ring

/-! ## Eligible dates, and the upper bound of Proposition 8 -/

/-- `fl j = ⌊15601 j / 24727⌋`, from the convergent `15601 / 24727` of `log_3 2`. Where it is used
it is checked to be `⌊j log_3 2⌋` (`FlOk`, by `flRun`). -/
def fl (j : ℕ) : ℕ := j * 15601 / 24727

/-- `fl j = ⌊j log_3 2⌋`, in whole numbers: `3 ^ fl j < 2 ^ j < 3 ^ (fl j + 1)`. -/
def FlOk (j : ℕ) : Prop := 3 ^ fl j < 2 ^ j ∧ 2 ^ j < 3 ^ (fl j + 1)

/-- Checks `FlOk j` for `1 ≤ j ≤ n`. -/
def flRun : ℕ → Bool
  | 0 => true
  | n + 1 => (Nat.blt (3 ^ fl (n + 1)) (2 ^ (n + 1)) &&
      Nat.blt (2 ^ (n + 1)) (3 ^ (fl (n + 1) + 1))) && flRun n

theorem flOk_of_flRun : ∀ {J : ℕ}, flRun J = true → ∀ j, 1 ≤ j → j ≤ J → FlOk j
  | 0, _, j, h1, h2 => absurd h2 (by omega)
  | J + 1, h, j, h1, h2 => by
    simp only [flRun, Bool.and_eq_true, Nat.blt_eq] at h
    rcases Nat.lt_or_ge j (J + 1) with hj | hj
    · exact flOk_of_flRun h.2 j h1 (by omega)
    · obtain rfl : j = J + 1 := by omega
      exact h.1

/-- The right lift at offset `j`: `1` when the relative odd counts `c` and `c + 1` at offset `j`
after a least coefficient are both possible (`c = ⌈j log_3 2⌉ = fl j + 1`). -/
def eR (num den j : ℕ) : ℕ := if den * 3 ^ (fl j + 2) ≤ num * 2 ^ j then 1 else 0

/-- The left lift at offset `u` before a least coefficient: `1` when the relative odd counts
`f` and `f - 1` are both possible (`f = ⌊u log_3 2⌋ = fl u`). -/
def eL (num den u : ℕ) : ℕ := if 3 * den * 2 ^ u ≤ num * 3 ^ fl u then 1 else 0

theorem eR_eq_one {num den j A : ℕ} (hj : FlOk j) (h1 : 2 ^ j ≤ 3 ^ A)
    (h2 : den * 3 ^ (A + 1) ≤ num * 2 ^ j) : eR num den j = 1 := by
  have hA : fl j + 1 ≤ A := by
    by_contra h
    have : 3 ^ A ≤ 3 ^ fl j := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd hj.1 (by omega)
  have h3 : 3 ^ (fl j + 2) ≤ 3 ^ (A + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [eR, ite_eq_left (le_trans (Nat.mul_le_mul_left _ h3) h2)]

theorem eL_eq_one {num den u F : ℕ} (hu : FlOk u) (h1 : 3 ^ (F + 1) ≤ 2 ^ u)
    (h2 : den * 2 ^ u ≤ num * 3 ^ F) : eL num den u = 1 := by
  have hF : F + 1 ≤ fl u := by
    by_contra h
    have : 3 ^ (fl u + 1) ≤ 3 ^ (F + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd hu.2 (by omega)
  have h3 : 3 ^ (F + 1) ≤ 3 ^ fl u := Nat.pow_le_pow_right (by norm_num) hF
  have h4 : 3 * den * 2 ^ u ≤ num * 3 ^ fl u :=
    calc 3 * den * 2 ^ u = 3 * (den * 2 ^ u) := by ring
      _ ≤ 3 * (num * 3 ^ F) := Nat.mul_le_mul_left _ h2
      _ = num * 3 ^ (F + 1) := by ring
      _ ≤ num * 3 ^ fl u := Nat.mul_le_mul_left _ h3
  rw [eL, ite_eq_left h4]

/-- `SR n = eR 1 + … + eR n`. -/
def SR (num den n : ℕ) : ℕ := ∑ j ∈ Finset.range n, eR num den (j + 1)

/-- `SL n = eL 1 + … + eL n`. -/
def SL (num den n : ℕ) : ℕ := ∑ u ∈ Finset.range n, eL num den (u + 1)

/-- The bound of Proposition 8: `Σ_(i ≤ b) 2 ^ (SL i + SR (b - i))`, which is the paper's
`Σ_i 2 ^ (Σ_(j = -i)^(b - i) e(j) - 1)` (the date `j = 0` is always eligible). -/
def bound (num den b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), 2 ^ (SL num den i + SR num den (b - i))

/-- The odd count `x` at date `k` is allowed for a word whose least coefficient is at date `i`,
with odd count `δ` there: the coefficient at `k` relative to the one at `i` lies in
`[1, num/den]`, and equals 1 at `k = i`. -/
def Allowed (num den i δ k x : ℕ) : Prop :=
  (k < i → x ≤ δ ∧ 3 ^ (δ - x) ≤ 2 ^ (i - k) ∧ den * 2 ^ (i - k) ≤ num * 3 ^ (δ - x)) ∧
  (k = i → x = δ) ∧
  (i < k → δ ≤ x ∧ 2 ^ (k - i) ≤ 3 ^ (x - δ) ∧ den * 3 ^ (x - δ) ≤ num * 2 ^ (k - i))

instance (num den i δ k x : ℕ) : Decidable (Allowed num den i δ k x) := by
  unfold Allowed
  infer_instance

/-- The number of free lifts at date `k + 1` for a least coefficient at date `i`. -/
def wt (num den i k : ℕ) : ℕ :=
  if k + 1 < i then eL num den (i - (k + 1)) else if k + 1 = i then 0 else eR num den (k + 1 - i)

theorem one_le_wt {num den b i δ k x : ℕ} (hfl : ∀ j, 1 ≤ j → j ≤ b → FlOk j) (hi : i ≤ b)
    (hk : k < b)
    (h1 : Allowed num den i δ (k + 1) x) (h2 : Allowed num den i δ (k + 1) (x + 1)) :
    1 ≤ wt num den i k := by
  unfold wt
  rcases Nat.lt_trichotomy (k + 1) i with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    obtain ⟨a1, a2, -⟩ := h1.1 hlt
    obtain ⟨b1, -, b3⟩ := h2.1 hlt
    have e : δ - x = (δ - (x + 1)) + 1 := by omega
    rw [e] at a2
    rw [eL_eq_one (hfl _ (by omega) (by omega)) a2 b3]
  · have := h1.2.1 heq
    have := h2.2.1 heq
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨a1, a2, -⟩ := h1.2.2 hgt
    obtain ⟨b1, -, b3⟩ := h2.2.2 hgt
    have e : x + 1 - δ = (x - δ) + 1 := by omega
    rw [e] at b3
    rw [eR_eq_one (hfl _ (by omega) (by omega)) a2 b3]

/-- Every word has a date of least coefficient. -/
theorem exists_min_date (b r : ℕ) :
    ∃ i, i ≤ b ∧ ∀ k, k ≤ b → 3 ^ shortOdd i r * 2 ^ k ≤ 3 ^ shortOdd k r * 2 ^ i := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (b + 1))
    (fun k => (3 : ℚ) ^ shortOdd k r / 2 ^ k) ⟨0, by simp⟩
  refine ⟨i, by rw [Finset.mem_range] at hi; omega, fun k hk => ?_⟩
  have h := hmin k (by rw [Finset.mem_range]; omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

/-- A corridor word with its least coefficient at date `i` has all its odd counts allowed. -/
theorem allowed_of_min {num den b r i : ℕ} (hr : IsCorridor num den b r) (hi : i ≤ b)
    (hmin : ∀ k, k ≤ b → 3 ^ shortOdd i r * 2 ^ k ≤ 3 ^ shortOdd k r * 2 ^ i) :
    ∀ k, k ≤ b → Allowed num den i (shortOdd i r) k (shortOdd k r) := by
  intro k hk
  refine ⟨fun hki => ?_, fun hki => by rw [hki], fun hki => ?_⟩
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt hki
    have hm := hmin k hk
    have hc := hr k hk i hi
    rw [hv, show k + v + 1 = k + (v + 1) by omega] at hm hc ⊢
    rw [shortOdd_add] at hm hc ⊢
    generalize shortOdd k r = D at hm hc ⊢
    generalize shortOdd (v + 1) (shortIter k r) = E at hm hc ⊢
    rw [show k + (v + 1) - k = v + 1 by omega, show D + E - D = E by omega]
    refine ⟨by omega, ?_, ?_⟩
    · have h' : 1 * 3 ^ (D + E) * 2 ^ (k + 0) ≤ 1 * 3 ^ (D + 0) * 2 ^ (k + (v + 1)) := by
        simpa using hm
      simpa using coef_cancel h'
    · have h' : den * 3 ^ (D + 0) * 2 ^ (k + (v + 1)) ≤ num * 3 ^ (D + E) * 2 ^ (k + 0) := by
        simpa using hc
      simpa using coef_cancel h'
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt hki
    have hm := hmin k hk
    have hc := hr k hk i hi
    rw [hv, show i + v + 1 = i + (v + 1) by omega] at hm hc ⊢
    rw [shortOdd_add] at hm hc ⊢
    generalize shortOdd i r = D at hm hc ⊢
    generalize shortOdd (v + 1) (shortIter i r) = E at hm hc ⊢
    rw [show i + (v + 1) - i = v + 1 by omega, show D + E - D = E by omega]
    refine ⟨by omega, ?_, ?_⟩
    · have h' : 1 * 3 ^ (D + 0) * 2 ^ (i + (v + 1)) ≤ 1 * 3 ^ (D + E) * 2 ^ (i + 0) := by
        simpa using hm
      simpa using coef_cancel h'
    · have h' : den * 3 ^ (D + E) * 2 ^ (i + 0) ≤ num * 3 ^ (D + 0) * 2 ^ (i + (v + 1)) := by
        simpa using hc
      simpa using coef_cancel h'

theorem eL_le_one (num den u : ℕ) : eL num den u ≤ 1 := by
  unfold eL
  split <;> omega

/-- At most two odd counts `δ` at the least coefficient are compatible with the start, and two only
if the left lift at offset `i` is free. -/
theorem card_delta_le {num den i : ℕ} (hK : num < 9 * den) (hi : 1 ≤ i) (hfl : FlOk i) :
    ((Finset.range (i + 1)).filter (fun δ => Allowed num den i δ 0 0)).card ≤
      2 ^ eL num den i := by
  have key : ∀ δ, Allowed num den i δ 0 0 → δ = fl i ∨ (δ + 1 = fl i ∧ eL num den i = 1) := by
    intro δ h
    obtain ⟨-, h2, h3⟩ := h.1 (by omega)
    rw [Nat.sub_zero, Nat.sub_zero] at h2 h3
    have hle : δ ≤ fl i := by
      by_contra hc
      have : 3 ^ (fl i + 1) ≤ 3 ^ δ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hfl.2
      omega
    have hge : fl i ≤ δ + 1 := by
      by_contra hc
      have h9 : 3 ^ (δ + 2) ≤ 3 ^ fl i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hden : 0 < den := by omega
      have h4 : 9 * den * 3 ^ δ < num * 3 ^ δ :=
        calc 9 * den * 3 ^ δ = den * 3 ^ (δ + 2) := by ring
          _ ≤ den * 3 ^ fl i := Nat.mul_le_mul_left _ h9
          _ < den * 2 ^ i := Nat.mul_lt_mul_of_pos_left hfl.1 hden
          _ ≤ num * 3 ^ δ := h3
      have := Nat.lt_of_mul_lt_mul_right h4
      omega
    rcases Nat.eq_or_lt_of_le hle with e | lt
    · exact Or.inl e
    · have e : δ + 1 = fl i := by omega
      refine Or.inr ⟨e, eL_eq_one hfl ?_ h3⟩
      rw [e]
      exact hfl.1.le
  by_cases he : eL num den i = 1
  · rw [he]
    calc ((Finset.range (i + 1)).filter (fun δ => Allowed num den i δ 0 0)).card
        ≤ ({fl i, fl i - 1} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro δ hδ
          rw [Finset.mem_filter] at hδ
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases key δ hδ.2 with e | ⟨e, -⟩
          · exact Or.inl e
          · exact Or.inr (by omega)
      _ ≤ 2 := Finset.card_le_two
      _ = 2 ^ 1 := by norm_num
  · have h0 : eL num den i = 0 := by have := eL_le_one num den i; omega
    rw [h0, pow_zero]
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    rw [Finset.mem_filter] at ha hb
    rcases key a ha.2 with e1 | ⟨-, e1⟩
    · rcases key b hb.2 with e2 | ⟨-, e2⟩
      · rw [e1, e2]
      · exact absurd e2 he
    · exact absurd e1 he

/-- The free lifts of a word with least coefficient at date `i`, over its `b` steps and its start,
are those of the paper's count: `SL i + SR (b - i)`. -/
theorem sum_wt (num den b i : ℕ) (hi : i ≤ b) :
    ∑ k ∈ Finset.range b, wt num den i k + (if i = 0 then 0 else eL num den i) =
      SL num den i + SR num den (b - i) := by
  rcases i with _ | i
  · simp only [ite_true, Nat.add_zero, SL, Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, SR]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold wt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_zero]
  · rw [ite_eq_right (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, b = i + (c + 1) := ⟨b - i - 1, by omega⟩
    rw [hc, Finset.sum_range_add, Finset.sum_range_succ', show i + (c + 1) - (i + 1) = c by omega]
    have h1 : ∑ k ∈ Finset.range i, wt num den (i + 1) k = SL num den i := by
      rw [SL, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      unfold wt
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have h2 : ∑ x ∈ Finset.range c, wt num den (i + 1) (i + (x + 1)) = SR num den c := by
      rw [SR]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold wt
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show i + (x + 1) + 1 - (i + 1) = x + 1 by omega]
    have h3 : wt num den (i + 1) (i + 0) = 0 := by
      unfold wt
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [h1, h2, h3, SL, SL, Finset.sum_range_succ]
    ring

/-- The words whose odd counts are allowed for a least coefficient at date `i` with odd count
`δ`. -/
def allowedSet (num den b i δ : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ b)).filter (fun r => ∀ k, k ≤ b → Allowed num den i δ k (shortOdd k r))

/-- **The upper bound of Proposition 8 of De Jesús**: for a cap `num / den < 9`, and lengths
`b` where `fl` is `⌊j log_3 2⌋`, `|U_b| ≤ Σ_(i ≤ b) 2 ^ (SL i + SR (b - i))`. -/
theorem card_corridorSet_le_bound {num den b : ℕ} (hK : num < 9 * den)
    (hfl : ∀ j, 1 ≤ j → j ≤ b → FlOk j) : (corridorSet num den b).card ≤ bound num den b := by
  have hsub : corridorSet num den b ⊆ (Finset.range (b + 1)).biUnion
      (fun i => (Finset.range (i + 1)).biUnion (fun δ => allowedSet num den b i δ)) := by
    intro r hr
    rw [corridorSet, Finset.mem_filter] at hr
    obtain ⟨i, hi, hmin⟩ := exists_min_date b r
    rw [Finset.mem_biUnion]
    refine ⟨i, by rw [Finset.mem_range]; omega, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨shortOdd i r, by rw [Finset.mem_range]; have := shortOdd_le i r; omega, ?_⟩
    rw [allowedSet, Finset.mem_filter]
    exact ⟨hr.1, allowed_of_min hr.2 hi hmin⟩
  calc (corridorSet num den b).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (b + 1),
          ((Finset.range (i + 1)).biUnion (fun δ => allowedSet num den b i δ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (b + 1), 2 ^ (SL num den i + SR num den (b - i)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        calc ((Finset.range (i + 1)).biUnion (fun δ => allowedSet num den b i δ)).card
            ≤ ∑ δ ∈ Finset.range (i + 1), (allowedSet num den b i δ).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ δ ∈ Finset.range (i + 1), (if Allowed num den i δ 0 0 then 1 else 0) *
                2 ^ (∑ k ∈ Finset.range b, wt num den i k) := by
              apply Finset.sum_le_sum
              intro δ _
              exact card_le_of_allowed (Allowed num den i δ) (wt num den i) b
                (fun k hk x h1 h2 => one_le_wt hfl (by omega) hk h1 h2)
          _ = ((Finset.range (i + 1)).filter (fun δ => Allowed num den i δ 0 0)).card *
                2 ^ (∑ k ∈ Finset.range b, wt num den i k) := by
              rw [← Finset.sum_mul, Finset.card_filter]
          _ ≤ 2 ^ (if i = 0 then 0 else eL num den i) *
                2 ^ (∑ k ∈ Finset.range b, wt num den i k) := by
              apply Nat.mul_le_mul_right
              rcases Nat.eq_zero_or_pos i with h0 | hpos
              · subst h0
                rw [ite_eq_left rfl, pow_zero]
                calc _ ≤ (Finset.range (0 + 1)).card := Finset.card_filter_le _ _
                  _ = 1 := by simp
              · rw [ite_eq_right (by omega)]
                exact card_delta_le hK hpos (hfl i hpos (by omega))
          _ = 2 ^ (SL num den i + SR num den (b - i)) := by
              rw [← pow_add, Nat.add_comm, sum_wt num den b i (by omega)]
    _ = bound num den b := rfl

/-! ## The bound, computed in `O(b)` steps -/

/-- `[S n, S (n - 1), …, S 0]` with `S k = f 1 + … + f k`. -/
def revPre (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    match revPre f n with
    | [] => []
    | s :: l => (s + f (n + 1)) :: s :: l

/-- `Σ 2 ^ (x_i + y_i)` over two lists, term by term. -/
def dot2 : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => 2 ^ (x + y) + dot2 xs ys
  | _, _ => 0

/-- `bound num den b`, computed from the prefix sums of `eL` and `eR` (`fastBound_eq`). -/
def fastBound (num den b : ℕ) : ℕ :=
  dot2 (revPre (eL num den) b).reverse (revPre (eR num den) b)

theorem revPre_eq (f : ℕ → ℕ) : ∀ n, revPre f n =
    ((List.range (n + 1)).map (fun k => ∑ j ∈ Finset.range k, f (j + 1))).reverse
  | 0 => by simp [revPre]
  | n + 1 => by
    rw [revPre, revPre_eq f n]
    simp [List.range_succ, Finset.sum_range_succ]

theorem dot2_eq : ∀ (N : ℕ) (F G : ℕ → ℕ),
    dot2 ((List.range N).map F) ((List.range N).map G) = ∑ i ∈ Finset.range N, 2 ^ (F i + G i)
  | 0, F, G => by simp [dot2]
  | N + 1, F, G => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, dot2,
      dot2_eq N, Finset.sum_range_succ', Nat.add_comm]
    rfl

theorem reverse_map_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range (n + 1)).map g).reverse = (List.range (n + 1)).map (fun i => g (n - i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    congr 1

theorem fastBound_eq (num den b : ℕ) : fastBound num den b = bound num den b := by
  rw [fastBound, revPre_eq, revPre_eq, List.reverse_reverse, reverse_map_range, dot2_eq]
  rfl

/-! ## The bound, checked by a walk with bounded recursion depth -/

/-- Walks `i = 0, …, b` with `sl = SL i` and `sr = SR (b - i)`, adding `2 ^ (sl + sr)` to `acc`.
It starts from a claimed `sr = SR b` and steps it down by `eR (b - i)`, checking that no
subtraction is truncated and that `sr` ends at 0, and checks that the sum is `V`. Every step
compares the running sum with `V`, so the kernel evaluates the accumulators as it goes and its
recursion stays shallow. -/
def convRun (num den b V : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, i, sl, sr, acc =>
    Nat.ble (acc + 2 ^ (sl + sr)) V &&
      (if f = 0 then Nat.beq sr 0 && Nat.beq (acc + 2 ^ (sl + sr)) V
       else Nat.ble (eR num den (b - i)) sr &&
         convRun num den b V f (i + 1) (sl + eL num den (i + 1)) (sr - eR num den (b - i))
           (acc + 2 ^ (sl + sr)))

theorem SL_succ (num den i : ℕ) : SL num den (i + 1) = SL num den i + eL num den (i + 1) := by
  rw [SL, SL, Finset.sum_range_succ]

theorem SR_succ (num den n : ℕ) : SR num den (n + 1) = SR num den n + eR num den (n + 1) := by
  rw [SR, SR, Finset.sum_range_succ]

theorem convRun_sound {num den b V : ℕ} : ∀ f i sl sr acc, i + f = b + 1 → sl = SL num den i →
    convRun num den b V f i sl sr acc = true →
      sr = SR num den (b - i) ∧
        acc + ∑ k ∈ Finset.range f, 2 ^ (SL num den (i + k) + SR num den (b - (i + k))) = V
  | 0, _, _, _, _, _, _, h => by simp [convRun] at h
  | f + 1, i, sl, sr, acc, hi, hsl, h => by
    simp only [convRun, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hf : f = 0
    · subst hf
      rw [ite_eq_left rfl] at h2
      simp only [Bool.and_eq_true, Nat.beq_eq] at h2
      obtain ⟨hs, hv⟩ := h2
      have hib : i = b := by omega
      subst hib
      refine ⟨by rw [hs, Nat.sub_self]; rfl, ?_⟩
      rw [Finset.sum_range_one, Nat.add_zero, ← hsl, Nat.sub_self]
      rw [hs] at hv
      simpa [SR] using hv
    · rw [ite_eq_right hf] at h2
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      obtain ⟨he, hrec⟩ := h2
      obtain ⟨ih1, ih2⟩ := convRun_sound f (i + 1) _ _ _ (by omega)
        (by rw [hsl, SL_succ]) hrec
      have hb : b - i = (b - (i + 1)) + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hb, SR_succ, ← ih1, ← hb]
        omega
      · rw [Finset.sum_range_succ', Nat.add_zero, ← ih2]
        have e1 : ∑ k ∈ Finset.range f,
              2 ^ (SL num den (i + (k + 1)) + SR num den (b - (i + (k + 1))))
            = ∑ k ∈ Finset.range f, 2 ^ (SL num den (i + 1 + k) + SR num den (b - (i + 1 + k))) :=
          Finset.sum_congr rfl (fun k _ => by rw [show i + (k + 1) = i + 1 + k by omega])
        have e2 : SL num den i + SR num den (b - i) = sl + sr := by
          rw [hsl, hb, SR_succ, ← ih1, ← hb]
          omega
        rw [e1, e2]
        ring

/-- The bound of Proposition 8 equals `V` when `convRun` checks it. -/
theorem bound_eq_of_convRun {num den b V sr : ℕ}
    (h : convRun num den b V (b + 1) 0 0 sr 0 = true) : bound num den b = V := by
  obtain ⟨-, h2⟩ := convRun_sound (b + 1) 0 0 sr 0 (by omega) (by simp [SL]) h
  rw [bound, ← h2, Nat.zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.zero_add]

end Corridor

end Collatz
