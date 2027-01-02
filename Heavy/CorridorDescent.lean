/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.Corridor

/-!
# The descent for a corridor cap, in general

The steps of `Heavy/Corridor.lean` for an arbitrary cap `num / den` and arbitrary certificates:

* `logEnc_floorSum`: enclosures of `2 ^ P log 2` and `2 ^ P log 3` by whole numbers, from the
  series `log 2 = Σ 2 / ((2 n + 1) 3 ^ (2 n + 1))` and
  `log (3 / 2) = Σ 2 / ((2 n + 1) 5 ^ (2 n + 1))` of the vendored `CollatzMCycles.LogBounds`, with
  every term rounded down (`floorSum`) and the geometric tail bound;
* `IsFailure.le_of_farey`: one Farey step, with a bracket `a / D < log_3 2 < c / e` of
  determinant 1 whose sides are certified by the enclosures, gives `m ≤ σ` for a failure with
  crossing at most `T < D + e`;
* `IsFailure.le_of_step`: then `t ≤ b + V` for a failure with distinct states, once
  `num (4 σ + T) ≤ 4 den 2 ^ b` and `|U_b| ≤ V`;
* `tail_gen`: the tail of the cutoff, for a period `B = 10 W` with `|U_B| ≤ 2 ^ W`.
-/

@[expose] public section

namespace Collatz

namespace Corridor

open CollatzDescent (iterate oddCount)
open CollatzMCycles.LogBounds

/-! ## Enclosures of `log 2` and `log 3` -/

/-- `Σ_(n < N) ⌊2 ^ P * 2 / ((2 n + 1) k ^ (2 n + 1))⌋`. -/
def floorSum (k P : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => floorSum k P N + 2 ^ P * 2 / ((2 * N + 1) * k ^ (2 * N + 1))

theorem mercTerm_mul (k P n : ℕ) (hk : 0 < k) :
    (2 : ℝ) ^ P * mercTerm (1 / k) n =
      ((2 ^ P * 2 : ℕ) : ℝ) / (((2 * n + 1) * k ^ (2 * n + 1) : ℕ) : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (1 / (k : ℝ)) ^ (2 * n + 1) * (k : ℝ) ^ (2 * n + 1) = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hk'.ne', one_pow]
  unfold mercTerm
  push_cast
  field_simp
  linarith [hpow]

theorem floorSum_le (k P : ℕ) (hk : 0 < k) : ∀ N,
    (floorSum k P N : ℝ) ≤ 2 ^ P * ∑ n ∈ Finset.range N, mercTerm (1 / k) n
  | 0 => by simp [floorSum]
  | N + 1 => by
    rw [floorSum, Finset.sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (floorSum_le k P hk N) ?_
    rw [mercTerm_mul k P N hk]
    exact Nat.cast_div_le

theorem le_floorSum (k P : ℕ) (hk : 0 < k) : ∀ N,
    2 ^ P * ∑ n ∈ Finset.range N, mercTerm (1 / k) n ≤ (floorSum k P N : ℝ) + N
  | 0 => by simp [floorSum]
  | N + 1 => by
    rw [floorSum, Finset.sum_range_succ, mul_add, mercTerm_mul k P N hk]
    have ih := le_floorSum k P hk N
    have hb : 0 < (2 * N + 1) * k ^ (2 * N + 1) := by positivity
    have h1 := Nat.lt_div_mul_add (a := 2 ^ P * 2) hb
    generalize 2 ^ P * 2 = A at h1 ⊢
    generalize (2 * N + 1) * k ^ (2 * N + 1) = M at h1 hb ⊢
    have hM : (0 : ℝ) < M := by exact_mod_cast hb
    have h2 : (A : ℝ) / M ≤ ((A / M : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hM]
      have : (A : ℝ) < ((A / M : ℕ) : ℝ) * M + M := by exact_mod_cast h1
      linarith
    push_cast
    linarith

/-- Whole numbers enclosing `2 ^ P log 2` and `2 ^ P log 3`. -/
structure LogEnc (P L2lo L2hi L3lo L3hi : ℕ) : Prop where
  l2lo : (L2lo : ℝ) ≤ 2 ^ P * Real.log 2
  l2hi : 2 ^ P * Real.log 2 ≤ L2hi
  l3lo : (L3lo : ℝ) ≤ 2 ^ P * Real.log 3
  l3hi : 2 ^ P * Real.log 3 ≤ L3hi

/-- The geometric tail after `N` terms, scaled by `2 ^ P`, is at most 1 once
`2 ^ P * 2 * k ^ 2 ≤ (k ^ 2 - 1) (2 N + 1) k ^ (2 N + 1)`. -/
theorem tail_le_one (k P N : ℕ) (hk : 1 < k)
    (h : 2 ^ P * 2 * k ^ 2 ≤ (k ^ 2 - 1) * (2 * N + 1) * k ^ (2 * N + 1)) :
    (2 : ℝ) ^ P * (2 * (1 / (2 * (N : ℝ) + 1)) * (1 / (k : ℝ)) ^ (2 * N + 1) *
      (1 - (1 / (k : ℝ)) ^ 2)⁻¹) ≤ 1 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hsub : ((k ^ 2 - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - 1 := by
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [this]
    ring
  have hR : (2 : ℝ) ^ P * 2 * (k : ℝ) ^ 2 ≤
      ((k : ℝ) ^ 2 - 1) * (2 * N + 1) * (k : ℝ) ^ (2 * N + 1) := by
    rw [← hsub]
    exact_mod_cast h
  have e : (1 - (1 / (k : ℝ)) ^ 2)⁻¹ = (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    field_simp
  rw [e]
  have hpos1 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by linarith
  have hpos2 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hpos3 : (0 : ℝ) < (k : ℝ) ^ (2 * N + 1) := by positivity
  rw [show (2 : ℝ) ^ P * (2 * (1 / (2 * (N : ℝ) + 1)) * (1 / (k : ℝ)) ^ (2 * N + 1) *
      ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1))) =
      (2 ^ P * 2 * (k : ℝ) ^ 2) / (((k : ℝ) ^ 2 - 1) * (2 * N + 1) * (k : ℝ) ^ (2 * N + 1)) by
    have hpow : (1 / (k : ℝ)) ^ (2 * N + 1) * (k : ℝ) ^ (2 * N + 1) = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
    field_simp
    linarith [hpow]]
  rw [div_le_one (by positivity)]
  exact hR

/-- The enclosures from `N2` terms of the series of `log 2` and `N5` of `log (3 / 2)`. -/
theorem logEnc_floorSum (P N2 N5 : ℕ)
    (h2 : 2 ^ P * 2 * 3 ^ 2 ≤ (3 ^ 2 - 1) * (2 * N2 + 1) * 3 ^ (2 * N2 + 1))
    (h5 : 2 ^ P * 2 * 5 ^ 2 ≤ (5 ^ 2 - 1) * (2 * N5 + 1) * 5 ^ (2 * N5 + 1)) :
    LogEnc P (floorSum 3 P N2) (floorSum 3 P N2 + N2 + 1)
      (floorSum 3 P N2 + floorSum 5 P N5)
      (floorSum 3 P N2 + N2 + 1 + (floorSum 5 P N5 + N5 + 1)) := by
  have a1 := floorSum_le 3 P (by norm_num) N2
  have a2 := le_floorSum 3 P (by norm_num) N2
  have b1 := floorSum_le 5 P (by norm_num) N5
  have b2 := le_floorSum 5 P (by norm_num) N5
  have t3 := tail_le_one 3 P N2 (by norm_num) h2
  have t5 := tail_le_one 5 P N5 (by norm_num) h5
  have s2 := partial_le_of_hasSum (by norm_num) hasSum_log_two N2
  have s2' := hasSum_le_partial_add_tail (by norm_num) (by norm_num) hasSum_log_two N2
  have s3 := partial_le_of_hasSum (by norm_num) hasSum_log_three_halves N5
  have s3' := hasSum_le_partial_add_tail (by norm_num) (by norm_num) hasSum_log_three_halves N5
  push_cast at a1 a2 b1 b2 t3 t5 ⊢
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have m2 := mul_le_mul_of_nonneg_left s2 hP.le
  have m2' := mul_le_mul_of_nonneg_left s2' hP.le
  have m3 := mul_le_mul_of_nonneg_left s3 hP.le
  have m3' := mul_le_mul_of_nonneg_left s3' hP.le
  rw [mul_add] at m2' m3'
  have e3 : (2 : ℝ) ^ P * Real.log 3 = 2 ^ P * Real.log 2 + 2 ^ P * (Real.log 3 - Real.log 2) := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · push_cast; linarith
  · push_cast; rw [e3]; linarith
  · push_cast; rw [e3]; linarith

/-! ## One Farey step -/

/-- **A Farey step.** For a failure with crossing at most `T`, a bracket `a / D < log_3 2 < c / e`
with `c D = a e + 1` and `T < D + e`, certified by the enclosures (`e L2hi < c L3lo` and
`a L3hi < D L2lo`), gives `m ≤ σ` as soon as `a 2 ^ P < 3 (σ + 1) (D L2lo - a L3hi)`. -/
theorem IsFailure.le_of_farey {num den m t T a D c e σ P L2lo L2hi L3lo L3hi : ℕ}
    (h : IsFailure num den m t) (ht : t ≤ T) (hL : LogEnc P L2lo L2hi L3lo L3hi)
    (hdet : c * D = a * e + 1) (hT : T < D + e) (hce : e * L2hi < c * L3lo)
    (hG : a * L3hi < D * L2lo) (hσ : a * 2 ^ P < 3 * (σ + 1) * (D * L2lo - a * L3hi)) :
    m ≤ σ := by
  have hm0 : 0 < m := by have := h.two_le; omega
  have hlt : 3 ^ oddCount m t < 2 ^ t := by rw [← shortOdd_eq_oddCount]; exact h.cross
  have hle : m ≤ iterate m t := by rw [← shortIter_eq_iterate]; exact h.stay
  obtain ⟨-, hpar⟩ := paradoxical_inequalities (m := m) hm0 hlt hle
    (fun i hi => by rw [← shortIter_eq_iterate]; exact h.le_shortIter i hi.le)
  rw [← shortOdd_eq_oddCount] at hpar
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨l2lo, l2hi, l3lo, l3hi⟩ := hL
  have h2e : 2 ^ e < 3 ^ c := by
    apply two_pow_lt_three_pow_of_log
    have hce' : (e : ℝ) * L2hi < c * L3lo := by exact_mod_cast hce
    have x1 : (e : ℝ) * (2 ^ P * Real.log 2) ≤ e * L2hi :=
      mul_le_mul_of_nonneg_left l2hi (Nat.cast_nonneg e)
    have x2 : (c : ℝ) * L3lo ≤ c * (2 ^ P * Real.log 3) :=
      mul_le_mul_of_nonneg_left l3lo (Nat.cast_nonneg c)
    have : (2 : ℝ) ^ P * (e * Real.log 2) < 2 ^ P * (c * Real.log 3) := by nlinarith
    exact lt_of_mul_lt_mul_left this hP.le
  have hgap := farey_gap hm0 h.cross hpar hdet (by omega) h2e
  clear hpar hlt hle h2e
  have hsub : ((D * L2lo - a * L3hi : ℕ) : ℝ) = D * L2lo - a * L3hi := by
    rw [Nat.cast_sub hG.le]
    push_cast
    ring
  have hσ' : (a : ℝ) * 2 ^ P < 3 * (σ + 1) * ((D : ℝ) * L2lo - a * L3hi) := by
    rw [← hsub]
    exact_mod_cast hσ
  by_contra hc
  rw [not_le] at hc
  have hmR : (σ : ℝ) + 1 ≤ m := by exact_mod_cast hc
  have hpos : (0 : ℝ) < 3 * m := by positivity
  rw [le_div_iff₀ hpos] at hgap
  have hGΛ : (D : ℝ) * L2lo - a * L3hi ≤ 2 ^ P * (D * Real.log 2 - a * Real.log 3) := by
    have y1 : (D : ℝ) * L2lo ≤ D * (2 ^ P * Real.log 2) :=
      mul_le_mul_of_nonneg_left l2lo (Nat.cast_nonneg D)
    have y2 : (a : ℝ) * (2 ^ P * Real.log 3) ≤ a * L3hi :=
      mul_le_mul_of_nonneg_left l3hi (Nat.cast_nonneg a)
    nlinarith
  generalize hG' : (D : ℝ) * L2lo - a * L3hi = G at hσ' hGΛ
  generalize hΛ : (D : ℝ) * Real.log 2 - a * Real.log 3 = Λ at hgap hGΛ
  have hG0 : 0 < G := by
    have : (0 : ℝ) ≤ a * 2 ^ P := by positivity
    nlinarith
  have h1 : 3 * ((σ : ℝ) + 1) * G ≤ 3 * m * G := by
    apply mul_le_mul_of_nonneg_right _ hG0.le
    linarith
  have h2 : 3 * (m : ℝ) * G ≤ 3 * m * (2 ^ P * Λ) := mul_le_mul_of_nonneg_left hGΛ hpos.le
  have h3 : 3 * (m : ℝ) * (2 ^ P * Λ) ≤ 2 ^ P * a := by
    have := mul_le_mul_of_nonneg_left hgap hP.le
    nlinarith
  nlinarith

/-- **A descent step.** A failure with distinct states before its crossing at `t ≤ T` and
`m ≤ σ` has `t ≤ b + V` when `num (4 σ + T) ≤ 4 den 2 ^ b` and `|U_b| ≤ V`. -/
theorem IsFailure.le_of_step {num den m t T σ b V : ℕ} (h : IsFailure num den m t)
    (hd : ∀ i j, i < t → j < t → shortIter i m = shortIter j m → i = j) (hden : 0 < den)
    (ht : t ≤ T) (hm : m ≤ σ) (hb : num * (4 * σ + T) ≤ 4 * den * 2 ^ b)
    (hV : (corridorSet num den b).card ≤ V) : t ≤ b + V := by
  have hsmall := h.lt_two_pow (M := σ) (t := t) hden hm
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hb)
  have := length_le_add_card hd hsmall h.low h.cap
  omega

/-! ## The tail of the cutoff -/

/-- From `X + C < 2 ^ s`, with `UB ≤ 2 ^ W` and `B < 2 ^ W`:
`X + B k + UB ^ k C < 2 ^ (s + W k)` for every `k`. -/
theorem tail_gen {B W UB X C s : ℕ} (hU : UB ≤ 2 ^ W) (hB : B < 2 ^ W) (h : X + C < 2 ^ s) :
    ∀ k, X + B * k + UB ^ k * C < 2 ^ (s + W * k)
  | 0 => by simpa using h
  | k + 1 => by
    have ih := tail_gen hU hB h k
    rw [show X + B * (k + 1) + UB ^ (k + 1) * C = (X + B * k) + B + UB * (UB ^ k * C) by ring,
      show s + W * (k + 1) = (s + W * k) + W by ring, pow_add]
    generalize UB ^ k * C = Z at ih ⊢
    generalize X + B * k = Y at ih ⊢
    generalize 2 ^ (s + W * k) = P at ih ⊢
    generalize 2 ^ W = Q at hU hB ⊢
    have h1 : UB * Z ≤ Q * Z := Nat.mul_le_mul_right _ hU
    have h2 : Q * (Y + Z + 1) ≤ Q * P := Nat.mul_le_mul_left _ ih
    have h3 : Y ≤ Q * Y := Nat.le_mul_of_pos_left Y (by omega)
    calc Y + B + UB * Z ≤ Y + B + Q * Z := by omega
      _ < Q * Y + Q * Z + Q := by omega
      _ = Q * (Y + Z + 1) := by ring
      _ ≤ Q * P := h2
      _ = P * Q := by ring

end Corridor

end Collatz
