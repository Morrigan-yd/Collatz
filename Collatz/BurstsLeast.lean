/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.ParadoxFinite

/-!
# The least term of a window that ends at or above its start

Two elementary facts about a stretch `n, T n, …, T^j n` of the shortcut trajectory
(`T = shortStep`) with `n ≤ T^j n`, `q` odd terms among the first `j` and `b` bursts (maximal runs
of odd terms) among them.

* `succ_mul_sub_le_of_shortBursts`: if `μ ≤ T^i n` for `1 ≤ i ≤ j`, then
  `(μ + 1) * (2 ^ j - 3 ^ q) ≤ (b + 1) * 2 ^ j`. So when `3 ^ q < 2 ^ j`, the least term of a
  window with few bursts is at most about `(b + 1) / (1 - 3 ^ q / 2 ^ j)`.
* `exists_le_shortIter_of_min`: if `m = T^p n` is the least of the first `j` terms, the terms from
  `m` to `T^j n` are all at least `m`, so `n` is at most a term of the trajectory of `m` before it
  first falls below `m`.

**The first inequality.** With `X_i = T^i n + 1`, an odd step multiplies `X` by `3 / 2` and an
even one maps it to `X / 2 + 1 / 2`. So `2 ^ j * X_j = 3 ^ q * X_0 + F`, where `F` has one term
`2 ^ t * 3 ^ (odd terms after t)` for each even position `t`. The terms of one run of even terms
(a *gap*) that ends at position `t₁` add up to less than `3 ^ Q * 2 ^ t₁`, with `Q` the odd terms
from `t₁` on, and the same identity applied from `t₁` gives `3 ^ Q * 2 ^ t₁ * X_t₁ ≤ 2 ^ j * X_j`.
As `t₁ ≥ 1`, `X_t₁ ≥ μ + 1`; so `(μ + 1) * F ≤ g * 2 ^ j * X_j` with `g` gaps, and `g ≤ b + 1`. With
`X_0 ≤ X_j` the factor `X_j` cancels. The proof below runs the same argument as one induction from
the front (`gap_invariant`), where the gap count is bounded by `b` plus one if the first term is
even.

For paradoxical sequences the inequality is, for the least term and with a proof in integers,
Proposition 3.1
(b, c) of the public repository Polik9000/Collatz-conjecture (Phase 3, December 2026; on paper,
not refereed, no license; read in source), which bounds the term at the end of some gap by
`(b + 1) * 2 ^ j / (2 ^ j - 3 ^ q)` with logarithms and calls it a transfer of Lemma 4 and
Corollary 5 of Simons and de Weger (2005) for cycles. M. Musson's mmusson/collatz proves the
product form for any stretch, under the same hypothesis (`run_orbit`,
`2 ^ j * w (T ^ j n) * μ ^ r ≤ 3 ^ q * w n * (μ + 1) ^ r` with `w x = x + x % 2` and `r` the number
of steps from an even term to an odd one), which bounds the least term slightly better, and for
cycles a bound with half the number of even steps in place of `b + 1`
(`min_bound_of_good_rotation`); both were read in source, not built or checked here. O. J. Said
Duran's preprint (2026, Corollary 2.6) has one
for a number that does not fall below itself by its coefficient stopping time. The second fact
sharpens the bound of the start by the maximum excursion of the least term in the proof of
Rozier and Terracol's Theorem 5.3: the trajectory of the least term is cut at its first descent.

Core Lean only, like `Collatz/ParadoxFinite.lean`, on which it builds: no file it imports
imports Mathlib. Neither fact is a statement of the lists; both are library lemmas, used in the
proof of `isParadoxical_and_shortBursts_le_three_iff` (`Heavy/FewBursts.lean`).
-/

@[expose] public section

namespace Collatz

namespace BurstsLeast

theorem shortIter_add : ∀ a b n, shortIter (a + b) n = shortIter b (shortIter a n)
  | 0, b, n => by rw [Nat.zero_add]; rfl
  | a + 1, b, n => by
    show shortIter (a + 1 + b) n = shortIter b (shortIter a (shortStep n))
    rw [Nat.add_right_comm]
    exact shortIter_add a b (shortStep n)

/-- An odd step multiplies `y + 1` by `3 / 2`. -/
theorem two_mul_shortStep_odd {y : Nat} (h : y % 2 = 1) : 2 * (shortStep y + 1) = 3 * (y + 1) := by
  unfold shortStep
  rw [ite_eq_right (by omega)]
  omega

/-- An even step maps `y + 1` to `(y + 1) / 2 + 1 / 2`. -/
theorem two_mul_shortStep_even {y : Nat} (h : y % 2 = 0) : 2 * (shortStep y + 1) = y + 1 + 1 := by
  unfold shortStep
  rw [ite_eq_left h]
  omega

/-- `3 ^ q * (y + 1) ≤ 2 ^ k * (T^k y + 1)`: the lower bound of Rozier and Terracol's
Theorem 2.4 (`shortIter_remainder_lower`) with `2 ^ q ≤ 2 ^ k`. -/
theorem three_pow_mul_succ_le (k y : Nat) :
    3 ^ shortOdd k y * (y + 1) ≤ 2 ^ k * (shortIter k y + 1) := by
  have h := shortIter_remainder_lower k y
  have h2 : 2 ^ shortOdd k y ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (shortOdd_le k y)
  rw [Nat.mul_succ, Nat.mul_succ]
  omega

/-- The induction behind `succ_mul_sub_le_of_shortBursts`. If `μ ≤ T^i y` for `1 ≤ i ≤ k`, then,
with `A = μ + 1`, `P = 2 ^ k * (T^k y + 1)`, `W = 3 ^ q` and `b` bursts among the first `k` terms,
`A * P ≤ A * W * (y + 1) + (b + [y even]) * P`, and even `A * P + A * W ≤ …` when `y` is even and
`k > 0` (a gap that starts at `y` and is still open). -/
theorem gap_invariant : ∀ k y μ, (∀ i, 1 ≤ i → i ≤ k → μ ≤ shortIter i y) →
    (μ + 1) * (2 ^ k * (shortIter k y + 1)) +
        (if y % 2 = 0 ∧ 0 < k then (μ + 1) * 3 ^ shortOdd k y else 0) ≤
      (μ + 1) * 3 ^ shortOdd k y * (y + 1) +
        (shortBursts k y + (if y % 2 = 0 then 1 else 0)) * (2 ^ k * (shortIter k y + 1))
  | 0, y, μ, _ => by
    show (μ + 1) * (1 * (y + 1)) + (if y % 2 = 0 ∧ 0 < 0 then (μ + 1) * 1 else 0) ≤
      (μ + 1) * 1 * (y + 1) + (0 + (if y % 2 = 0 then 1 else 0)) * (1 * (y + 1))
    rw [ite_eq_right (by omega), Nat.one_mul, Nat.mul_one]
    omega
  | k + 1, y, μ, h => by
    have ih := gap_invariant k (shortStep y) μ (fun i hi1 hik => h (i + 1) (by omega) (by omega))
    have hz : μ ≤ shortStep y := h 1 (Nat.le_refl 1) (by omega)
    have hkey := three_pow_mul_succ_le k (shortStep y)
    have hz0 : k = 0 → shortIter k (shortStep y) = shortStep y ∧ shortOdd k (shortStep y) = 0 ∧
        shortBursts k (shortStep y) = 0 := by
      intro hk; subst hk; exact ⟨rfl, rfl, rfl⟩
    show (μ + 1) * (2 ^ (k + 1) * (shortIter k (shortStep y) + 1)) +
        (if y % 2 = 0 ∧ 0 < k + 1 then
          (μ + 1) * 3 ^ ((if y % 2 = 0 then 0 else 1) + shortOdd k (shortStep y)) else 0) ≤
      (μ + 1) * 3 ^ ((if y % 2 = 0 then 0 else 1) + shortOdd k (shortStep y)) * (y + 1) +
        ((if y % 2 = 1 ∧ (k = 0 ∨ shortStep y % 2 = 0) then 1 else 0) +
            shortBursts k (shortStep y) + (if y % 2 = 0 then 1 else 0)) *
          (2 ^ (k + 1) * (shortIter k (shortStep y) + 1))
    rw [Nat.pow_succ 2 k]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · -- `y` even: `2 * (z + 1) = y + 2`, no odd step, and a gap starts or goes on at `y`.
      have hstep := two_mul_shortStep_even hy
      rw [ite_eq_left ⟨hy, by omega⟩, ite_eq_left hy, ite_eq_left hy, ite_eq_right (by omega), Nat.zero_add,
        Nat.zero_add]
      generalize hW : 3 ^ shortOdd k (shortStep y) = W at ih hkey
      generalize hB : shortBursts k (shortStep y) = B at ih hz0
      generalize hX : shortIter k (shortStep y) + 1 = X at ih hkey hz0
      generalize hz' : shortStep y = z at ih hz hkey hz0 hstep
      generalize hA : μ + 1 = A at ih
      generalize hC : 2 ^ k = C at ih hkey
      have hP : A * W ≤ C * X := by
        have := Nat.mul_le_mul_right W (show A ≤ z + 1 by omega)
        rw [Nat.mul_comm (z + 1)] at this
        omega
      have e1 : A * W * (2 * (z + 1)) = A * W * (y + 1 + 1) := by rw [hstep]
      by_cases hc : z % 2 = 0 ∧ 0 < k
      · -- The gap goes on: the extra term of `z` pays for the one of `y`.
        rw [ite_eq_left hc, ite_eq_left hc.1] at ih
        grind
      · -- A new gap starts at `y`: it costs `A * W ≤ 2 ^ k * X`.
        have ih' : A * (C * X) ≤ A * W * (z + 1) + B * (C * X) := by
          rcases Nat.mod_two_eq_zero_or_one z with hze | hzo
          · have hk : k = 0 := by omega
            obtain ⟨-, -, h3⟩ := hz0 hk
            subst hk
            have hW1 : W = 1 := by rw [← hW]; rfl
            have hX1 : X = z + 1 := by rw [← hX, ← hz']; rfl
            have hC1 : C = 1 := by rw [← hC]
            subst hW1 hX1 hC1 h3
            rw [Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
            exact Nat.le_refl _
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero, Nat.add_zero] at ih
            exact ih
        grind
    · -- `y` odd: `2 * (z + 1) = 3 * (y + 1)`, one odd step, and no gap starts at `y`.
      have hstep := two_mul_shortStep_odd hy
      have hy0 : ¬ y % 2 = 0 := by omega
      simp only [hy0, false_and, ↓reduceIte, Nat.add_zero]
      rw [Nat.add_comm 1, Nat.pow_succ]
      have hb : (if shortStep y % 2 = 0 ∧ 0 < k then 1 else 0) ≤
          (if y % 2 = 1 ∧ (k = 0 ∨ shortStep y % 2 = 0) then 1 else 0) := by
        split <;> split <;> omega
      have ih' := Nat.le_trans (Nat.le_add_right _ _) ih
      generalize hW : 3 ^ shortOdd k (shortStep y) = W at ih' hkey
      generalize hB : shortBursts k (shortStep y) = B at ih'
      generalize hX : shortIter k (shortStep y) + 1 = X at ih' hkey
      generalize he : (if shortStep y % 2 = 0 then 1 else 0) = e at ih'
      generalize he' : (if y % 2 = 1 ∧ (k = 0 ∨ shortStep y % 2 = 0) then 1 else 0) = e' at hb ⊢
      have he1 : e ≤ e' := by
        rw [← he, ← he']
        split <;> split <;> omega
      generalize hz' : shortStep y = z at ih' hkey hstep
      generalize hA : μ + 1 = A at ih'
      generalize hC : 2 ^ k = C at ih'
      have e1 : A * W * (2 * (z + 1)) = A * W * (3 * (y + 1)) := by rw [hstep]
      have e2 : (B + e) * (C * X) ≤ (e' + B) * (C * X) := Nat.mul_le_mul_right _ (by omega)
      grind

end BurstsLeast

/-- If a stretch of `j` shortcut steps ends at or above its start (`n ≤ T^j n`) and `μ` is at
most each of its terms `T^1 n, …, T^j n`, then `(μ + 1) * (2 ^ j - 3 ^ q) ≤ (b + 1) * 2 ^ j`,
where `q = shortOdd j n` counts the odd terms and `b = shortBursts j n` the bursts among the first
`j` terms. -/
theorem succ_mul_sub_le_of_shortBursts {n j μ : Nat} (hle : n ≤ shortIter j n)
    (hμ : ∀ i, 1 ≤ i → i ≤ j → μ ≤ shortIter i n) :
    (μ + 1) * (2 ^ j - 3 ^ shortOdd j n) ≤ (shortBursts j n + 1) * 2 ^ j := by
  have h := Nat.le_trans (Nat.le_add_right _ _) (BurstsLeast.gap_invariant j n μ hμ)
  have he : (if n % 2 = 0 then 1 else 0) ≤ 1 := by split <;> omega
  generalize 3 ^ shortOdd j n = W at h ⊢
  generalize shortBursts j n = B at h ⊢
  generalize hX : shortIter j n + 1 = X at h
  generalize (if n % 2 = 0 then 1 else 0) = e at h he
  generalize 2 ^ j = C at h ⊢
  generalize μ + 1 = A at h ⊢
  have h1 : A * W * (n + 1) ≤ A * W * X := Nat.mul_le_mul_left _ (by omega)
  have h2 : (B + e) * (C * X) ≤ (B + 1) * (C * X) := Nat.mul_le_mul_right _ (by omega)
  have h3 : X * (A * C) ≤ X * (A * W + (B + 1) * C) := by grind
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega : 0 < X)
  rw [Nat.mul_sub]
  omega

/-- If the `j` shortcut steps from `n` end at or above `n` and `m = T^p n`, with `p ≤ j`, is the
least of the first `j` terms, then `n` is at most a term `T^s m` of the trajectory of `m` that
comes before the trajectory first falls below `m`: every term from `m` up to `T^s m` is at least
`m`. The proof takes `s = j - p`, with `T^s m = T^j n`. -/
theorem exists_le_shortIter_of_min {n j p : Nat} (hle : n ≤ shortIter j n) (hp : p ≤ j)
    (hmin : ∀ i, i < j → shortIter p n ≤ shortIter i n) :
    ∃ s, s ≤ j - p ∧ (∀ t, t ≤ s → shortIter p n ≤ shortIter t (shortIter p n)) ∧
      n ≤ shortIter s (shortIter p n) := by
  refine ⟨j - p, Nat.le_refl _, fun t ht => ?_, ?_⟩
  · rw [← BurstsLeast.shortIter_add]
    rcases Nat.lt_or_ge (p + t) j with h | h
    · exact hmin _ h
    · rw [show p + t = j by omega]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [show p = 0 by omega]
        exact Nat.le_refl _
      · exact Nat.le_trans (hmin 0 hj) hle
  · rw [← BurstsLeast.shortIter_add, Nat.add_sub_cancel' hp]
    exact hle

end Collatz
