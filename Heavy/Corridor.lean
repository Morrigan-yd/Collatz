/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.CorridorCount
public import Heavy.MCycles
public import Collatz.ParadoxShort
public import CollatzMCycles.LogBounds

/-!
# A cap on the coefficient corridor: no failure below 3.2395

A *failure* for the cap `K = num / den` (`IsFailure`) is a start `m ≥ 2` whose coefficient
`3 ^ shortOdd i m / 2 ^ i` first drops below 1 at `t`, lies in `[1, K]` at every `i < t`, and
whose trajectory is not below `m` at `t`. E. De Jesús (*Exception-Free First Coefficient
Crossings in Bounded Collatz Corridors*, Zenodo, doi:10.5281/zenodo.25736489, 2026, not
refereed; Theorem 1, restated as Theorem 11) proves that there is none for `K = 6479 / 2000`,
from Rhin's lower bound for `|q log 2 - p log 3|`. Here the gap bound behind `logGap_nine` takes
the place of Rhin's, and the proof runs as follows (`not_isFailure`).

* **A failure with distinct states.** If a state repeats before the crossing, the least state of
  the cycle is a failure with an earlier crossing (`IsFailure.exists_of_repeat`), so a failure
  with the least crossing has distinct states before it (`exists_distinct_failure`).
* **The seed bound** `3 m ≤ 4 t ^ 10` (`IsFailure.seed`), from `exists_shortIter_lt_poly`.
* **The states** satisfy `den (4 n_i + 1) ≤ num (4 m + 1 + i)` (`IsFailure.state_le`, the bound
  of De Jesús's Lemma 4), by the recursion `Y_(i+1) = 3 ^ e_i (Y_i + 2 ^ i)` for
  `Y_i = 2 ^ i (4 n_i + 1)`, where `e_i` is the parity of `n_i`.
* **The cutoff** `t < 2 ^ 28` (`IsFailure.lt_two_pow_28`). With `2 ^ s ≤ t < 2 ^ (s + 1)`, every
  state before `t` is below `2 ^ (10 s + 13)`, so `t ≤ 10 s + 13 + |U_(10 s + 13)|` (his Lemma 9,
  `length_le_add_card`). The kernel computes the bound of his Proposition 8 for the lengths
  `3, 13, …, 493` and `500`, and `|U_b| ≤ |U_500| ^ k * |U_r|` for `b = 500 k + r`
  (`card_corridorSet_mul_add_le`) with `|U_500| ≤ 11158325035008 < 2 ^ 50` excludes every
  `s ≥ 28`: the runs `cutRun_28` … `cutRun_68` settle `28 ≤ s < 78`, and each further 50 values
  of `s` gain a factor `2 ^ 50` on the right and at most `|U_500|` on the left (`cut_tail`). This
  replaces the cutoff of his Section 4.
* **One Farey step** (`IsFailure.le_of_lt_two_pow_28`). The neighbors
  `118212940 / 187363077 < log_3 2 < 53715833 / 85137581` (determinant 1, denominators summing
  to `272500658 > 2 ^ 28`) give `d D ≤ a t` for the odd count `d` of the failure, so
  `2 ^ D m ^ a ≤ (3 m + 1) ^ a` from `paradoxical_inequalities` (`farey_gap`, his Lemma 10 in the
  integer form of Rozier and Terracol's inequality), and with the enclosures of `log 2` and
  `log 3` of the vendored `CollatzMCycles.LogBounds`, `m ≤ 7488744450180419`.
* **The end.** Then every state before `t` is below `2 ^ 55`, so `t ≤ 55 + |U_55| = 659 < 1539`
  (`fastBound_55`), and `coefficientStoppingTime_of_length_lt` says that `m` falls below itself
  by step `t`: no failure.

`coefficientStoppingTime_of_coefficient_le_6479_2000` is the same in the form of
`CoefficientStoppingTimeConjecture`. It is a library lemma: the third list has the stronger cap
`10 / 3` (`coefficientStoppingTime_of_coefficient_le_ten_thirds`, `Heavy/CorridorTen.lean`), by the
same steps with larger computations.
-/

@[expose] public section

namespace Collatz

namespace Corridor

open CollatzDescent (iterate oddCount)

/-! ## Failures -/

/-- A *failure* for the cap `num / den`: a start `m ≥ 2` whose coefficient
`3 ^ shortOdd i m / 2 ^ i` first drops below 1 at `t`, lies in `[1, num / den]` before, and whose
trajectory is not below `m` at `t`. -/
structure IsFailure (num den m t : ℕ) : Prop where
  two_le : 2 ≤ m
  cross : 3 ^ shortOdd t m < 2 ^ t
  low : ∀ i, i < t → 2 ^ i ≤ 3 ^ shortOdd i m
  cap : ∀ i, i < t → den * 3 ^ shortOdd i m ≤ num * 2 ^ i
  stay : m ≤ shortIter t m

variable {num den : ℕ}

/-- Before its crossing, a failure stays at or above its start. -/
theorem IsFailure.le_shortIter {m t : ℕ} (h : IsFailure num den m t) :
    ∀ i, i ≤ t → m ≤ shortIter i m := by
  intro i hi
  rcases Nat.lt_or_ge i t with hlt | hge
  · have hl : 3 ^ shortOdd i m * m + 3 ^ shortOdd i m ≤ 2 ^ i * shortIter i m + 2 ^ shortOdd i m :=
      shortIter_remainder_lower i m
    have h1 := h.low i hlt
    have h2 : 2 ^ shortOdd i m ≤ 3 ^ shortOdd i m := Nat.pow_le_pow_left (by norm_num) _
    have h3 : 2 ^ i * m ≤ 3 ^ shortOdd i m * m := Nat.mul_le_mul_right _ h1
    have h4 : 2 ^ i * m ≤ 2 ^ i * shortIter i m := by omega
    exact Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos i)
  · obtain rfl : i = t := by omega
    exact h.stay

/-- The seed bound: `3 m ≤ 4 t ^ 10`, from `exists_shortIter_lt_poly` (the exponent-9 gap bound). -/
theorem IsFailure.seed {m t : ℕ} (h : IsFailure num den m t) : 3 * m ≤ 4 * t ^ 10 := by
  by_contra hc
  obtain ⟨i, hi, hlt⟩ := exists_shortIter_lt_poly h.cross (by omega)
  have := h.le_shortIter i hi
  omega

/-- Identity (4′) of report 86 as an inequality, by the recursion
`Y_(i+1) = 3 ^ e_i (Y_i + 2 ^ i)` for `Y_i = 2 ^ i (4 n_i + 1)`: it needs only `2 ^ i ≤ 3 ^ d_i`. -/
theorem IsFailure.scaled_le {m t : ℕ} (h : IsFailure num den m t) :
    ∀ i, i ≤ t → 2 ^ i * (4 * shortIter i m + 1) ≤ 3 ^ shortOdd i m * (4 * m + 1 + i)
  | 0, _ => by simp [shortIter, shortOdd]
  | i + 1, hi => by
    have ih := IsFailure.scaled_le h i (by omega)
    have hl := h.low i (by omega)
    rw [shortIter_succ', shortOdd_succ']
    generalize shortIter i m = x at ih ⊢
    generalize shortOdd i m = d at ih hl ⊢
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hs : shortStep x = x / 2 := by simp [shortStep, hx]
      rw [hx, Nat.add_zero, hs]
      obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
      rw [show 2 * q / 2 = q by omega]
      calc 2 ^ (i + 1) * (4 * q + 1) = 2 ^ i * (4 * (2 * q) + 1) + 2 ^ i := by ring
        _ ≤ 3 ^ d * (4 * m + 1 + i) + 3 ^ d := Nat.add_le_add ih hl
        _ = 3 ^ d * (4 * m + 1 + (i + 1)) := by ring
    · have hs : shortStep x = (3 * x + 1) / 2 := by simp [shortStep, hx]
      rw [hx, hs]
      obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
      rw [show (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 by omega]
      calc 2 ^ (i + 1) * (4 * (3 * q + 2) + 1)
          = 3 * (2 ^ i * (4 * (2 * q + 1) + 1) + 2 ^ i) := by ring
        _ ≤ 3 * (3 ^ d * (4 * m + 1 + i) + 3 ^ d) := Nat.mul_le_mul_left _ (Nat.add_le_add ih hl)
        _ = 3 ^ (d + 1) * (4 * m + 1 + (i + 1)) := by ring

/-- Bound (2) of De Jesús's Lemma 4 in whole numbers: `den (4 n_i + 1) ≤ num (4 m + 1 + i)`. -/
theorem IsFailure.state_le {m t : ℕ} (h : IsFailure num den m t) (i : ℕ) (hi : i < t) :
    den * (4 * shortIter i m + 1) ≤ num * (4 * m + 1 + i) := by
  have h1 := h.scaled_le i hi.le
  have h2 := h.cap i hi
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos i)
  calc 2 ^ i * (den * (4 * shortIter i m + 1))
      = den * (2 ^ i * (4 * shortIter i m + 1)) := by ring
    _ ≤ den * (3 ^ shortOdd i m * (4 * m + 1 + i)) := Nat.mul_le_mul_left _ h1
    _ = (den * 3 ^ shortOdd i m) * (4 * m + 1 + i) := by ring
    _ ≤ (num * 2 ^ i) * (4 * m + 1 + i) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ i * (num * (4 * m + 1 + i)) := by ring

/-- So every state before `t` is below `2 ^ b` once `num (4 M + t) ≤ 4 den 2 ^ b` for some
`M ≥ m`. -/
theorem IsFailure.lt_two_pow {m t M b : ℕ} (h : IsFailure num den m t) (hden : 0 < den)
    (hm : m ≤ M) (hb : num * (4 * M + t) ≤ 4 * den * 2 ^ b) :
    ∀ i, i < t → shortIter i m < 2 ^ b := by
  intro i hi
  have h1 := h.state_le i hi
  have h2 : num * (4 * m + 1 + i) ≤ num * (4 * M + t) := Nat.mul_le_mul_left _ (by omega)
  have h3 : den * (4 * shortIter i m + 1) ≤ den * (4 * 2 ^ b) := by
    calc den * (4 * shortIter i m + 1) ≤ num * (4 * M + t) := h1.trans h2
      _ ≤ 4 * den * 2 ^ b := hb
      _ = den * (4 * 2 ^ b) := by ring
  have := Nat.le_of_mul_le_mul_left h3 hden
  omega

/-! ## A repeat before the crossing: the least state of the cycle -/

theorem shortIter_mul_add {ℓ x : ℕ} (hx : shortIter ℓ x = x) :
    ∀ q s, shortIter (ℓ * q + s) x = shortIter s x
  | 0, s => by simp
  | q + 1, s => by
    rw [show ℓ * (q + 1) + s = ℓ + (ℓ * q + s) by ring, shortIter_add, hx, shortIter_mul_add hx q s]

theorem shortIter_mod {ℓ x : ℕ} (hx : shortIter ℓ x = x) (k : ℕ) :
    shortIter k x = shortIter (k % ℓ) x := by
  conv_lhs => rw [← Nat.div_add_mod k ℓ]
  exact shortIter_mul_add hx _ _

/-- On a cycle through `y > 0` of length `ℓ > 0` the coefficient of a lap is below 1. -/
theorem lap_lt {ℓ y : ℕ} (hℓ : 0 < ℓ) (hy : 0 < y) (h : shortIter ℓ y = y) :
    3 ^ shortOdd ℓ y < 2 ^ ℓ := by
  have hl : 3 ^ shortOdd ℓ y * y + 3 ^ shortOdd ℓ y ≤ 2 ^ ℓ * shortIter ℓ y + 2 ^ shortOdd ℓ y :=
    shortIter_remainder_lower ℓ y
  have hu : 2 ^ shortOdd ℓ y * (2 ^ ℓ * shortIter ℓ y + 2 ^ ℓ) ≤
      3 ^ shortOdd ℓ y * (2 ^ ℓ + 2 ^ shortOdd ℓ y * y) := shortIter_remainder_upper ℓ y
  rw [h] at hl hu
  by_contra hc
  rw [not_lt] at hc
  generalize shortOdd ℓ y = d at hl hu hc
  have h1 : 2 ^ ℓ * y ≤ 3 ^ d * y := Nat.mul_le_mul_right _ hc
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    have h2 : 2 ≤ 2 ^ ℓ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    have h3 : 2 * y ≤ 2 ^ ℓ * y := Nat.mul_le_mul_right _ h2
    simp only [pow_zero, one_mul] at hu
    have := hy
    omega
  · have : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega

/-- If a state repeats before the crossing, the least state of the cycle is a failure with an
earlier crossing. -/
theorem IsFailure.exists_of_repeat {m t a r : ℕ} (h : IsFailure num den m t)
    (har : a < r) (hrt : r < t) (e : shortIter a m = shortIter r m) :
    ∃ z t', t' < t ∧ IsFailure num den z t' := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, r = a + ℓ := ⟨r - a, by omega⟩
  have hℓpos : 0 < ℓ := by omega
  have hcyc : shortIter ℓ (shortIter a m) = shortIter a m := by
    rw [← shortIter_add, ← hℓ, ← e]
  -- every state from index `a` on lies on the cycle
  have hper : ∀ v, a ≤ v → shortIter ℓ (shortIter v m) = shortIter v m := by
    intro v hv
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [shortIter_add, ← shortIter_add, Nat.add_comm w ℓ, shortIter_add, hcyc]
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range ℓ)
    (fun k => shortIter k (shortIter a m)) ⟨0, by rw [Finset.mem_range]; omega⟩
  rw [Finset.mem_range] at hi0
  have hz : shortIter i0 (shortIter a m) = shortIter (a + i0) m := (shortIter_add a i0 m).symm
  have hzall : ∀ k, shortIter (a + i0) m ≤ shortIter k (shortIter (a + i0) m) := by
    intro k
    have h1 := hmin ((i0 + k) % ℓ) (by rw [Finset.mem_range]; exact Nat.mod_lt _ hℓpos)
    rw [← shortIter_mod hcyc, shortIter_add, hz] at h1
    exact h1
  have hzcyc := hper (a + i0) (by omega)
  have hzm : m ≤ shortIter (a + i0) m := h.le_shortIter (a + i0) (by omega)
  have hm2 := h.two_le
  have hlap := lap_lt hℓpos (by omega) hzcyc
  have hex : ∃ i, 3 ^ shortOdd i (shortIter (a + i0) m) < 2 ^ i := ⟨ℓ, hlap⟩
  classical
  have hτ : Nat.find hex ≤ ℓ := Nat.find_min' hex hlap
  refine ⟨shortIter (a + i0) m, Nat.find hex, by omega, ⟨by omega, Nat.find_spec hex,
    fun i hi => not_lt.1 (Nat.find_min hex hi), fun i hi => ?_, hzall _⟩⟩
  -- the cap: the coefficient of `z` at `i` is the one of `m` at `a + i0 + i` over the one at
  -- `a + i0`, which is at least 1
  have hi' : i < ℓ := by omega
  have hlow := h.low (a + i0) (by omega)
  have hsum := shortOdd_add (a + i0) i m
  have hcapu : den * 3 ^ shortOdd (a + i0 + i) m ≤ num * 2 ^ (a + i0 + i) := by
    rcases Nat.lt_or_ge (a + i0 + i) t with hu | hu
    · exact h.cap _ hu
    · -- one lap back: `v = a + i0 + i - ℓ` is before the crossing
      obtain ⟨v, hv⟩ : ∃ v, a + i0 + i = v + ℓ := ⟨a + i0 + i - ℓ, by omega⟩
      have hva : a ≤ v := by omega
      have hvt : v < t := by omega
      have hy := hper v hva
      have hy0 : m ≤ shortIter v m := h.le_shortIter v (by omega)
      have hlapv : 3 ^ shortOdd ℓ (shortIter v m) < 2 ^ ℓ := lap_lt hℓpos (by omega) hy
      rw [hv, shortOdd_add, pow_add, pow_add]
      calc den * (3 ^ shortOdd v m * 3 ^ shortOdd ℓ (shortIter v m))
          = (den * 3 ^ shortOdd v m) * 3 ^ shortOdd ℓ (shortIter v m) := by ring
        _ ≤ (num * 2 ^ v) * 2 ^ ℓ := Nat.mul_le_mul (h.cap v hvt) hlapv.le
        _ = num * (2 ^ v * 2 ^ ℓ) := by ring
  rw [hsum] at hcapu
  have h' : den * 3 ^ (shortOdd (a + i0) m + shortOdd i (shortIter (a + i0) m)) * 2 ^ (a + i0 + 0) ≤
      num * 3 ^ (shortOdd (a + i0) m + 0) * 2 ^ (a + i0 + i) := by
    calc den * 3 ^ (shortOdd (a + i0) m + shortOdd i (shortIter (a + i0) m)) * 2 ^ (a + i0 + 0)
        ≤ num * 2 ^ (a + i0 + i) * 3 ^ shortOdd (a + i0) m := by
          rw [Nat.add_zero]; exact Nat.mul_le_mul hcapu hlow
      _ = num * 3 ^ (shortOdd (a + i0) m + 0) * 2 ^ (a + i0 + i) := by rw [Nat.add_zero]; ring
  simpa using coef_cancel h'

/-- If there is a failure, there is one whose states before the crossing are distinct: take one
with the least crossing. -/
theorem exists_distinct_failure (hex : ∃ m t, IsFailure num den m t) :
    ∃ m t, IsFailure num den m t ∧
      ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j := by
  classical
  have hex' : ∃ t, ∃ m, IsFailure num den m t := by
    obtain ⟨m, t, h⟩ := hex
    exact ⟨t, m, h⟩
  obtain ⟨m, hm⟩ := Nat.find_spec hex'
  refine ⟨m, Nat.find hex', hm, fun i j hi hj e => ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hij
  · obtain ⟨z, t', ht', hz⟩ := hm.exists_of_repeat hij hj e
    exact Nat.find_min hex' ht' ⟨z, hz⟩
  · obtain ⟨z, t', ht', hz⟩ := hm.exists_of_repeat hij hi e.symm
    exact Nat.find_min hex' ht' ⟨z, hz⟩

/-! ## The counts for the cap `6479 / 2000`, computed by the kernel -/

theorem flRun_500 : flRun 500 = true := by decide +kernel

theorem card_le_fastBound {b : ℕ} (hb : b ≤ 500) :
    (corridorSet 6479 2000 b).card ≤ fastBound 6479 2000 b := by
  rw [fastBound_eq]
  exact card_corridorSet_le_bound (by norm_num)
    (fun j h1 h2 => flOk_of_flRun flRun_500 j h1 (by omega))

theorem fastBound_500 : fastBound 6479 2000 500 = 11158325035008 := by decide +kernel

theorem fastBound_55 : fastBound 6479 2000 55 = 604 := by decide +kernel

/-- The bound used for `|U_b|` when `b < 1000`: formula (8) below 500, and
`|U_500| * |U_(b - 500)|` from 500 on. -/
def cBound (b : ℕ) : ℕ :=
  if b < 500 then fastBound 6479 2000 b else 11158325035008 * fastBound 6479 2000 (b - 500)

theorem card_le_cBound {b : ℕ} (hb : b < 1000) : (corridorSet 6479 2000 b).card ≤ cBound b := by
  unfold cBound
  split
  · exact card_le_fastBound (by omega)
  · obtain ⟨c, rfl⟩ : ∃ c, b = 500 + c := ⟨b - 500, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have h5 := card_le_fastBound (b := 500) le_rfl
    rw [fastBound_500] at h5
    calc (corridorSet 6479 2000 (500 + c)).card
        ≤ (corridorSet 6479 2000 500).card * (corridorSet 6479 2000 c).card :=
          card_corridorSet_add_le _ _ _ _
      _ ≤ 11158325035008 * fastBound 6479 2000 c :=
          Nat.mul_le_mul h5 (card_le_fastBound (by omega))

/-- Checks `10 s + 13 + cBound (10 s + 13) < 2 ^ s` for `f` consecutive values of `s`. -/
def cutRun : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, s => Nat.blt (10 * s + 13 + cBound (10 * s + 13)) (2 ^ s) && cutRun f (s + 1)

theorem cutRun_sound : ∀ f s, cutRun f s = true →
    ∀ s', s ≤ s' → s' < s + f → 10 * s' + 13 + cBound (10 * s' + 13) < 2 ^ s'
  | 0, _, _, _, _, h2 => absurd h2 (by omega)
  | f + 1, s, h, s', h1, h2 => by
    simp only [cutRun, Bool.and_eq_true, Nat.blt_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · rw [← e]; exact h.1
    · exact cutRun_sound f (s + 1) h.2 s' (by omega) (by omega)

theorem cutRun_28 : cutRun 10 28 = true := by decide +kernel

theorem cutRun_38 : cutRun 10 38 = true := by decide +kernel

theorem cutRun_48 : cutRun 10 48 = true := by decide +kernel

theorem cutRun_58 : cutRun 10 58 = true := by decide +kernel

theorem cutRun_68 : cutRun 10 68 = true := by decide +kernel

theorem cut_base (s : ℕ) (h1 : 28 ≤ s) (h2 : s < 78) :
    10 * s + 13 + cBound (10 * s + 13) < 2 ^ s := by
  rcases Nat.lt_or_ge s 38 with ha | ha
  · exact cutRun_sound 10 28 cutRun_28 s h1 (by omega)
  rcases Nat.lt_or_ge s 48 with hb | hb
  · exact cutRun_sound 10 38 cutRun_38 s ha (by omega)
  rcases Nat.lt_or_ge s 58 with hc | hc
  · exact cutRun_sound 10 48 cutRun_48 s hb (by omega)
  rcases Nat.lt_or_ge s 68 with hd | hd
  · exact cutRun_sound 10 58 cutRun_58 s hc (by omega)
  · exact cutRun_sound 10 68 cutRun_68 s hd (by omega)

/-- The tail: each further 50 values of `s` multiply the count by at most `|U_500| < 2 ^ 50`. -/
theorem cut_tail (s : ℕ) (h1 : 28 ≤ s) (h2 : s < 78) : ∀ k,
    10 * s + 13 + 500 * k + 11158325035008 ^ k * cBound (10 * s + 13) < 2 ^ (s + 50 * k)
  | 0 => by simpa using cut_base s h1 h2
  | k + 1 => by
    have ih := cut_tail s h1 h2 k
    rw [show 10 * s + 13 + 500 * (k + 1) + 11158325035008 ^ (k + 1) * cBound (10 * s + 13) =
      10 * s + 13 + 500 * k + 500 + 11158325035008 * (11158325035008 ^ k * cBound (10 * s + 13))
      by ring, show s + 50 * (k + 1) = (s + 50 * k) + 50 by ring, pow_add]
    generalize 11158325035008 ^ k * cBound (10 * s + 13) = Z at ih ⊢
    generalize 2 ^ (s + 50 * k) = W at ih ⊢
    norm_num
    omega

/-- `|U_(10 s + 13)| < 2 ^ s - (10 s + 13)` for every `s ≥ 28`. -/
theorem card_cut (s : ℕ) (hs : 28 ≤ s) :
    10 * s + 13 + (corridorSet 6479 2000 (10 * s + 13)).card < 2 ^ s := by
  obtain ⟨k, s0, hs0, hs1, rfl⟩ : ∃ k s0, 28 ≤ s0 ∧ s0 < 78 ∧ s = s0 + 50 * k :=
    ⟨(s - 28) / 50, 28 + (s - 28) % 50, by omega, by omega, by omega⟩
  have h1 := card_corridorSet_mul_add_le 6479 2000 500 (10 * s0 + 13) k
  rw [show 500 * k + (10 * s0 + 13) = 10 * (s0 + 50 * k) + 13 by ring] at h1
  have h5 := card_le_fastBound (b := 500) le_rfl
  rw [fastBound_500] at h5
  have h2 : (corridorSet 6479 2000 500).card ^ k * (corridorSet 6479 2000 (10 * s0 + 13)).card ≤
      11158325035008 ^ k * cBound (10 * s0 + 13) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h5 k) (card_le_cBound (by omega))
  have h3 := cut_tail s0 hs0 hs1 k
  omega

/-- **The cutoff.** A failure for the cap `6479 / 2000` with distinct states before its crossing
has its crossing before `2 ^ 28`. -/
theorem IsFailure.lt_two_pow_28 {m t : ℕ} (h : IsFailure 6479 2000 m t)
    (hd : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j) : t < 2 ^ 28 := by
  by_contra hc
  rw [not_lt] at hc
  have ht0 : t ≠ 0 := by
    have : 0 < 2 ^ 28 := by norm_num
    omega
  have hs1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht0
  have hs2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have hs : 28 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) hc
  generalize Nat.log 2 t = s at hs1 hs2 hs
  have hseed := h.seed
  have h10 : t ^ 10 < 2 ^ (10 * s + 10) := by
    rw [show 10 * s + 10 = (s + 1) * 10 by ring, pow_mul]
    exact Nat.pow_lt_pow_left hs2 (by norm_num)
  have hY : 2 ^ (s + 1) ≤ 2 ^ (10 * s + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmall : ∀ i, i < t → shortIter i m < 2 ^ (10 * s + 13) := by
    refine h.lt_two_pow (M := m) (by norm_num) le_rfl ?_
    rw [show 10 * s + 13 = (10 * s + 10) + 3 by ring, pow_add]
    generalize 2 ^ (10 * s + 10) = Y at h10 hY ⊢
    generalize t ^ 10 = P at hseed h10
    norm_num
    omega
  have hlen := length_le_add_card hd hsmall h.low h.cap
  have hcut := card_cut s hs
  omega

/-! ## The Farey step -/

/-- `2 ^ e < 3 ^ c` from `e log 2 < c log 3`. -/
theorem two_pow_lt_three_pow_of_log {e c : ℕ} (h : (e : ℝ) * Real.log 2 < c * Real.log 3) :
    2 ^ e < 3 ^ c := by
  have h1 : Real.log ((2 : ℝ) ^ e) < Real.log ((3 : ℝ) ^ c) := by
    rw [Real.log_pow, Real.log_pow]; exact h
  have h2 : ((2 : ℝ) ^ e) < (3 : ℝ) ^ c :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).1 h1
  exact_mod_cast h2

/-- From `2 ^ t m ^ d ≤ (3 m + 1) ^ d` and `d D ≤ a t` with `t > 0`:
`2 ^ D m ^ a ≤ (3 m + 1) ^ a`. -/
theorem pow_transfer {m t d a D : ℕ} (ht : 0 < t) (h : 2 ^ t * m ^ d ≤ (3 * m + 1) ^ d)
    (hdD : d * D ≤ a * t) : 2 ^ D * m ^ a ≤ (3 * m + 1) ^ a := by
  have h1 : (2 ^ t * m ^ d) ^ D ≤ ((3 * m + 1) ^ d) ^ D := Nat.pow_le_pow_left h D
  have hm : m ≤ 3 * m + 1 := by omega
  have h2 : m ^ (a * t - d * D) ≤ (3 * m + 1) ^ (a * t - d * D) := Nat.pow_le_pow_left hm _
  have h3 : (2 ^ D * m ^ a) ^ t ≤ ((3 * m + 1) ^ a) ^ t := by
    calc (2 ^ D * m ^ a) ^ t = (2 ^ t * m ^ d) ^ D * m ^ (a * t - d * D) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm D t,
            mul_assoc, ← pow_add, show d * D + (a * t - d * D) = a * t by omega]
      _ ≤ ((3 * m + 1) ^ d) ^ D * (3 * m + 1) ^ (a * t - d * D) := Nat.mul_le_mul h1 h2
      _ = ((3 * m + 1) ^ a) ^ t := by
          rw [← pow_mul, ← pow_mul, ← pow_add, show d * D + (a * t - d * D) = a * t by omega]
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h3

/-- **Lemma 10 of De Jesús, in the integer form of `paradoxical_inequalities`.** If `a/D < log_3 2
< c/e` are Farey neighbors (`c D = a e + 1`) with `D + e > t`, a paradoxical stretch of length
`t` with `d` odd terms and all terms at least `m` has `D log 2 - a log 3 ≤ a / (3 m)`. -/
theorem farey_gap {m t d a D c e : ℕ} (hm : 0 < m) (hcross : 3 ^ d < 2 ^ t)
    (hpar : 2 ^ t * m ^ d ≤ (3 * m + 1) ^ d) (hdet : c * D = a * e + 1) (hT : t < D + e)
    (h2e : 2 ^ e < 3 ^ c) :
    (D : ℝ) * Real.log 2 - a * Real.log 3 ≤ a / (3 * m) := by
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at hcross
    · exact h0
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      have h1 : c * D = 1 := by rw [hdet]; ring
      rcases Nat.eq_zero_or_pos c with c0 | c0
      · rw [c0, Nat.zero_mul] at h1; omega
      · have : D ≤ c * D := Nat.le_mul_of_pos_left D c0
        omega
    · exact h0
  -- `d e < c t`
  have hde : d * e < c * t := by
    have h1 : (3 ^ d) ^ e < (2 ^ t) ^ e := Nat.pow_lt_pow_left hcross (by omega)
    have h2 : (2 ^ e) ^ t < (3 ^ c) ^ t := Nat.pow_lt_pow_left h2e (by omega)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [Nat.mul_comm t e] at h1
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans h2)
  -- the mediant: `d D ≤ a t`
  have hdD : d * D ≤ a * t := by
    by_contra hc
    rw [not_le] at hc
    have h1 : e * (a * t + 1) + D * (d * e + 1) ≤ e * (d * D) + D * (c * t) :=
      Nat.add_le_add (Nat.mul_le_mul_left e hc) (Nat.mul_le_mul_left D hde)
    have h2 : D * (c * t) = t * (a * e) + t := by
      rw [show D * (c * t) = t * (c * D) by ring, hdet]; ring
    have h3 : e * (a * t + 1) + D * (d * e + 1) = (e * (d * D) + t * (a * e)) + (e + D) := by ring
    rw [h2, h3] at h1
    omega
  exact log_gap_le_of_pow_le hm (pow_transfer ht hpar hdD)

open CollatzMCycles.LogBounds in
/-- **The Farey step for the cap `6479 / 2000`.** With the bracket
`118212940/187363077 < log_3 2 < 53715833/85137581` (determinant 1, `D + e = 272500658 > 2 ^ 28`)
and the enclosures of `CollatzMCycles.LogBounds`, a failure with crossing before `2 ^ 28` starts at
or below `7488744450180419`. -/
theorem IsFailure.le_of_lt_two_pow_28 {m t : ℕ} (h : IsFailure 6479 2000 m t) (ht : t < 2 ^ 28) :
    m ≤ 7488744450180419 := by
  have hm0 : 0 < m := by have := h.two_le; omega
  have hlt : 3 ^ oddCount m t < 2 ^ t := by rw [← shortOdd_eq_oddCount]; exact h.cross
  have hle : m ≤ iterate m t := by rw [← shortIter_eq_iterate]; exact h.stay
  obtain ⟨-, hpar⟩ := paradoxical_inequalities (m := m) hm0 hlt hle
    (fun i hi => by rw [← shortIter_eq_iterate]; exact h.le_shortIter i hi.le)
  rw [← shortOdd_eq_oddCount] at hpar
  have h2e : 2 ^ 85137581 < 3 ^ 53715833 := by
    apply two_pow_lt_three_pow_of_log
    have h1 := log_two_le_ln2_hi
    have h2 := ln3_lo_le_log_three
    have h3 : (85137581 : ℝ) * (ln2_hi : ℝ) < 53715833 * (ln3_lo : ℝ) := by
      have : (85137581 : ℚ) * ln2_hi < 53715833 * ln3_lo := by
        rw [ln2_hi, ln3_lo]; norm_num
      exact_mod_cast this
    push_cast
    nlinarith
  have hgap := farey_gap (a := 118212940) (D := 187363077) (c := 53715833) (e := 85137581) hm0
    h.cross hpar (by norm_num) (by norm_num at ht ⊢; omega) h2e
  clear h2e hpar hlt hle
  have hlo := ln2_lo_le_log_two
  have hhi := log_three_le_ln3_hi
  have hnum : (118212940 : ℝ) <
      3 * (7488744450180419 + 1) * (187363077 * (ln2_lo : ℝ) - 118212940 * (ln3_hi : ℝ)) := by
    have : (118212940 : ℚ) <
        3 * (7488744450180419 + 1) * (187363077 * ln2_lo - 118212940 * ln3_hi) := by
      rw [ln2_lo, ln3_hi]; norm_num
    exact_mod_cast this
  by_contra hc
  rw [not_le] at hc
  have hmR : (7488744450180419 + 1 : ℝ) ≤ m := by exact_mod_cast hc
  push_cast at hgap
  have hpos : (0 : ℝ) < 3 * m := by positivity
  rw [le_div_iff₀ hpos] at hgap
  generalize hG : (187363077 : ℝ) * (ln2_lo : ℝ) - 118212940 * (ln3_hi : ℝ) = G at hnum
  have hGΛ : G ≤ 187363077 * Real.log 2 - 118212940 * Real.log 3 := by
    rw [← hG]; linarith
  have hG0 : 0 < G := by linarith
  have h1 : 3 * (7488744450180419 + 1) * G ≤ 3 * (m : ℝ) * G :=
    mul_le_mul_of_nonneg_right (by linarith) hG0.le
  have h2 : 3 * (m : ℝ) * G ≤ 3 * m * (187363077 * Real.log 2 - 118212940 * Real.log 3) :=
    mul_le_mul_of_nonneg_left hGΛ hpos.le
  linarith

/-! ## No failure, and the statement -/

/-- **No failure for the cap `6479 / 2000`** (`F_(6479/2000) = ∅`). -/
theorem not_isFailure (m t : ℕ) : ¬ IsFailure 6479 2000 m t := by
  intro h0
  obtain ⟨m, t, h, hd⟩ := exists_distinct_failure ⟨m, t, h0⟩
  have h28 := h.lt_two_pow_28 hd
  have hσ := h.le_of_lt_two_pow_28 h28
  have hsmall : ∀ i, i < t → shortIter i m < 2 ^ 55 := by
    refine h.lt_two_pow (M := 7488744450180419) (by norm_num) hσ ?_
    norm_num at h28 ⊢
    omega
  have hlen := length_le_add_card hd hsmall h.low h.cap
  have h55 := card_le_fastBound (b := 55) (by norm_num)
  rw [fastBound_55] at h55
  have hcross : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
      (shortOdd t m) <
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 t := h.cross
  obtain ⟨i, hi, hlt⟩ := coefficientStoppingTime_of_length_lt m t (by have := h.two_le; omega)
    (by omega) hcross
  have := h.le_shortIter i hi
  omega

end Corridor

/-- If the coefficient of the first `j` shortcut steps from `n > 1` is below 1 and the
coefficients of all shorter prefixes are at most `6479 / 2000 = 3.2395`, then `n` falls below
itself within those `j` steps (`Corridor.not_isFailure`). With `j` the first drop below 1 this is
Theorem 1 of E. De Jesús (*Exception-Free First Coefficient Crossings in Bounded Collatz
Corridors*, Zenodo, doi:10.5281/zenodo.25736489, 2026, not refereed), proved there from Rhin's
bound; here from the gap bound behind `logGap_nine`. It also follows from
`coefficientStoppingTime_of_coefficient_le_ten_thirds`, since `6479 / 2000 < 10 / 3`. -/
theorem coefficientStoppingTime_of_coefficient_le_6479_2000 (n j : Nat) (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hcap : ∀ i, i < j → 2000 * 3 ^ shortOdd i n ≤ 6479 * 2 ^ i) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  classical
  by_contra hcon
  have hex : ∃ i, 3 ^ shortOdd i n < 2 ^ i := ⟨j, hlt⟩
  have hτj : Nat.find hex ≤ j := Nat.find_min' hex hlt
  refine Corridor.not_isFailure n (Nat.find hex) ⟨by omega, Nat.find_spec hex,
    fun i hi => not_lt.1 (Nat.find_min hex hi), fun i hi => hcap i (by omega), ?_⟩
  by_contra h'
  exact hcon ⟨Nat.find hex, hτj, by omega⟩

end Collatz
