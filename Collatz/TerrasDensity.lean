/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Terras.CC.Density.TerrasDensity
public import Collatz.Defs

/-!
# Almost every number falls below itself (Terras, 1976)

R. Terras proved in 1976 that the numbers whose shortcut trajectory eventually falls below the
starting value have natural density 1. The formal proof is the one in rwst/lean-code
(`CC.Density.hasNaturalDensityOne_stopping_time_ne_top`, by N. Metchev with GitHub Copilot, on
R. Stephan's parity-vector library and on I. A. Shaik's density files), vendored in `Terras/`.
This file translates it to the definitions of the statement lists:

* its map `CC.T` and its iterate `CC.T_iter` are `shortStep` and `shortIter`;
* its `HasNaturalDensityOne S` (the proportion of `1, …, N` outside `S` tends to 0) gives
  `HasDensityOne S` below (for every `ε > 0`, from some point on, at least the proportion
  `1 - ε` of the numbers below `N` lie in `S`).
-/

@[expose] public section

namespace Collatz

/-- `S` has natural density 1: for every `ε > 0`, from some point on, at least the proportion
`1 - ε` of the numbers below `N` lie in `S`. -/
def HasDensityOne (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (1 - ε) * N ≤ ((S ∩ Set.Iio N).ncard : ℝ)

/-! ## The vendored map is the shortcut map -/

theorem cc_T_eq_shortStep (n : ℕ) : CC.T n = shortStep n := by
  unfold shortStep
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [CC.T_even h]
    simp [h]
  · rw [CC.T_odd h]
    simp [h]

theorem cc_T_iter_eq_shortIter (j n : ℕ) : CC.T_iter j n = shortIter j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [CC.T_iter_succ_right, ih, cc_T_eq_shortStep]
    rfl

theorem setOf_stopping_time_ne_top :
    {n | CC.stopping_time n ≠ ⊤} = {n : ℕ | ∃ j, shortIter j n < n} := by
  ext n
  simp only [Set.mem_ofPred_eq, CC.stopping_time_ne_top_iff, cc_T_iter_eq_shortIter]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, hj⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd hj (Nat.lt_irrefl _)
    · exact h

/-! ## From the vendored notion of density one to `HasDensityOne` -/

/-- The numbers below `N` that are not in `S` are `0` (perhaps) and the numbers of `1, …, N`
that are not in `S`. -/
theorem ncard_compl_inter_Iio_le (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    ((Finset.range N).filter (fun n => n ∉ S)).card
      ≤ (CET.QuantitativeDensity.badPrefix S N).card + 1 := by
  have hsub : (Finset.range N).filter (fun n => n ∉ S)
      ⊆ insert 0 (CET.QuantitativeDensity.badPrefix S N) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [CET.QuantitativeDensity.badPrefix, CET.QuantitativeDensity.positivePrefix,
        Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpos, by omega⟩, hn.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem hasDensityOne_of_hasNaturalDensityOne {S : Set ℕ}
    (h : CET.QuantitativeDensity.HasNaturalDensityOne S) : HasDensityOne S := by
  classical
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  -- From some point on, the numbers of `1, …, N` outside `S` are fewer than `ε / 2 * N`.
  have hev := (h.eventually (gt_mem_nhds hε2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  -- And from some point on, `1 ≤ ε / 2 * N`.
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  have hbad : ((CET.QuantitativeDensity.badPrefix S N).card : ℝ) < ε / 2 * N := by
    have := hN₁ N hN1
    rwa [div_lt_iff₀ hNpos] at this
  have hone : (1 : ℝ) ≤ ε / 2 * N := by
    have h2 : (2 / ε : ℝ) < N := lt_of_lt_of_le hN₂ (by exact_mod_cast hN2)
    rw [div_lt_iff₀ hε] at h2
    linarith
  -- Count the numbers below `N` inside and outside `S`.
  have hset : S ∩ Set.Iio N = ↑((Finset.range N).filter (fun n => n ∈ S)) := by
    ext n
    simp [and_comm]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => n ∈ S)
  rw [Finset.card_range] at hsplit
  have hout := ncard_compl_inter_Iio_le S N
  rw [hset, Set.ncard_coe_finset]
  have hsplit' : (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ)
      + (((Finset.range N).filter (fun n => n ∉ S)).card : ℝ) = N := by
    exact_mod_cast hsplit
  have hout' : (((Finset.range N).filter (fun n => n ∉ S)).card : ℝ)
      ≤ ((CET.QuantitativeDensity.badPrefix S N).card : ℝ) + 1 := by
    exact_mod_cast hout
  nlinarith

/-! ## The theorem -/

/-- Terras (1976): almost every number falls below itself. -/
theorem hasDensityOne_exists_shortIter_lt : HasDensityOne {n : ℕ | ∃ j, shortIter j n < n} := by
  rw [← setOf_stopping_time_ne_top]
  exact hasDensityOne_of_hasNaturalDensityOne
    CC.Density.hasNaturalDensityOne_stopping_time_ne_top

/-! ## Witnesses for `HasDensityOne` -/

/-- All numbers: a set of density 1. -/
theorem hasDensityOne_univ : HasDensityOne Set.univ := by
  intro ε hε
  refine ⟨0, fun N _ => ?_⟩
  rw [Set.univ_inter, Set.ncard_Iio_nat]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- The even numbers do not have density 1: below `2 * k` only `k` of them. -/
theorem not_hasDensityOne_even : ¬ HasDensityOne {n : ℕ | n % 2 = 0} := by
  intro h
  obtain ⟨N₀, hN₀⟩ := h (1 / 4) (by norm_num)
  -- Below an even `N = 2 * k` there are exactly `k` even numbers.
  have hcount (k : ℕ) : ({n : ℕ | n % 2 = 0} ∩ Set.Iio (2 * k)).ncard = k := by
    have hset : {n : ℕ | n % 2 = 0} ∩ Set.Iio (2 * k)
        = ↑((Finset.range k).image (fun i => 2 * i)) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.coe_image,
        Finset.coe_range, Set.mem_image]
      constructor
      · rintro ⟨h0, hlt⟩
        exact ⟨n / 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by omega),
      Finset.card_range]
  have h1 := hN₀ (2 * (N₀ + 1)) (by omega)
  rw [hcount] at h1
  push_cast at h1
  have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  linarith

end Collatz
