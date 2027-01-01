/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.Bursts
public import Collatz.ParadoxFiniteSet

/-!
# Paradoxical sequences with few bursts: bounded length and start

`isParadoxical_min_le_poly` gives a paradoxical sequence of length `j` a term `y` with
`3 * y ≤ 2 ^ 3583 * j ^ 49`, so `y + 1 ≤ 2 ^ 3583 * j ^ 49`; the bounds of
`Collatz/Bursts.lean` turn it into bounds on the length and on the start of a sequence with at
most `R` bursts, with no hypothesis:

* `isParadoxical_length_of_shortBursts_le`:
  `2 ^ (j * 5 ^ R) ≤ (2 ^ 3583 * j ^ 49) ^ ((2 * R + 1) * 8 ^ R)`;
* `isParadoxical_start_of_shortBursts_le`: `(n + 1) ^ 5 ^ R ≤ (2 ^ 3583 * j ^ 49) ^ 8 ^ R`;
* `isParadoxical_bounded_of_shortBursts_le`, `finite_isParadoxical_of_shortBursts_le`: for each
  `R` the lengths are bounded and the sequences are finitely many;
* `finite_isParadoxical_iff_shortBursts_bounded`: finitely many paradoxical sequences exactly
  when their numbers of bursts are bounded.
-/

@[expose] public section

namespace Collatz

namespace Bursts

/-- The term of `isParadoxical_min_le_poly`, with `y + 1` in place of `3 * y`. -/
theorem exists_succ_le_poly {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ shortIter i n + 1 ≤ 2 ^ 3583 * j ^ 49 := by
  obtain ⟨i, hi, hb⟩ := isParadoxical_min_le_poly hp
  have hy : 0 < shortIter i n := Collatz.shortIter_pos (by have := hp.1; omega) i
  exact ⟨i, hi, by omega⟩

/-- An exponential beats a polynomial: `2 ^ j ≤ K * j ^ D` bounds `j`. -/
theorem exists_bound_of_two_pow_le (K D : ℕ) : ∃ B, ∀ j : ℕ, 2 ^ j ≤ K * j ^ D → j ≤ B := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  refine ⟨B, fun j hj => ?_⟩
  by_contra hlt
  have h1 := hB j (by omega)
  have hj' : (2 : ℝ) ^ j ≤ (K : ℝ) * (j : ℝ) ^ D := by exact_mod_cast hj
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  nlinarith [pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) D]

end Bursts

/-- A paradoxical sequence of length `j` with at most `R` bursts satisfies
`2 ^ (j * 5 ^ R) ≤ (2 ^ 3583 * j ^ 49) ^ ((2 * R + 1) * 8 ^ R)`. -/
theorem isParadoxical_length_of_shortBursts_le {n j R : ℕ} (hp : IsParadoxical n j)
    (hR : shortBursts j n ≤ R) : 2 ^ (j * 5 ^ R) ≤ (2 ^ 3583 * j ^ 49) ^ ((2 * R + 1) * 8 ^ R) := by
  obtain ⟨i, hi, hP⟩ := Bursts.exists_succ_le_poly hp
  obtain ⟨hn2, -, hle⟩ := hp
  exact (Bursts.two_pow_le_of_shortBursts_le' (by omega) hle hR hi.le).trans
    (Nat.pow_le_pow_left hP _)

/-- A paradoxical sequence of length `j` with at most `R` bursts starts at an `n` with
`(n + 1) ^ 5 ^ R ≤ (2 ^ 3583 * j ^ 49) ^ 8 ^ R`. -/
theorem isParadoxical_start_of_shortBursts_le {n j R : ℕ} (hp : IsParadoxical n j)
    (hR : shortBursts j n ≤ R) : (n + 1) ^ 5 ^ R ≤ (2 ^ 3583 * j ^ 49) ^ 8 ^ R := by
  obtain ⟨i, hi, hP⟩ := Bursts.exists_succ_le_poly hp
  obtain ⟨-, -, hle⟩ := hp
  exact (Bursts.growth_of_shortBursts_le (k := 0) hle hR hi.le (Nat.zero_le _)).trans
    (Nat.pow_le_pow_left hP _)

/-- For each `R`, the paradoxical sequences with at most `R` bursts have bounded lengths. -/
theorem isParadoxical_bounded_of_shortBursts_le (R : ℕ) :
    ∃ B, ∀ n j, IsParadoxical n j → shortBursts j n ≤ R → j ≤ B := by
  obtain ⟨B, hB⟩ := Bursts.exists_bound_of_two_pow_le (2 ^ (3583 * ((2 * R + 1) * 8 ^ R)))
    (49 * ((2 * R + 1) * 8 ^ R))
  refine ⟨B, fun n j hp hR => hB j ?_⟩
  have h := isParadoxical_length_of_shortBursts_le hp hR
  have h5 : 2 ^ j ≤ 2 ^ (j * 5 ^ R) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
  calc 2 ^ j ≤ 2 ^ (j * 5 ^ R) := h5
    _ ≤ (2 ^ 3583 * j ^ 49) ^ ((2 * R + 1) * 8 ^ R) := h
    _ = 2 ^ (3583 * ((2 * R + 1) * 8 ^ R)) * j ^ (49 * ((2 * R + 1) * 8 ^ R)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]

/-- For each `R`, there are only finitely many paradoxical sequences with at most `R` bursts. -/
theorem finite_isParadoxical_of_shortBursts_le (R : ℕ) :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2 ∧ shortBursts p.2 p.1 ≤ R}.Finite := by
  obtain ⟨B, hB⟩ := isParadoxical_bounded_of_shortBursts_le R
  refine ((Set.finite_lt_nat (3 ^ B)).prod (Set.finite_le_nat B)).subset ?_
  rintro ⟨n, j⟩ ⟨hp, hR⟩
  have hjB : j ≤ B := hB n j hp hR
  have hn : n < 3 ^ j := isParadoxical_lt_three_pow n j hp
  exact ⟨Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hjB), hjB⟩

/-- There are only finitely many paradoxical sequences exactly when their numbers of bursts are
bounded. -/
theorem finite_isParadoxical_iff_shortBursts_bounded :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite ↔
      ∃ R, ∀ n j, IsParadoxical n j → shortBursts j n ≤ R := by
  constructor
  · intro hfin
    obtain ⟨B, hB⟩ := finite_isParadoxical_iff.mp hfin
    exact ⟨B, fun n j hp => (Bursts.shortBursts_le j n).trans (hB n j hp)⟩
  · rintro ⟨R, hR⟩
    obtain ⟨B, hB⟩ := isParadoxical_bounded_of_shortBursts_le R
    exact finite_isParadoxical_iff.mpr ⟨B, fun n j hp => hB n j hp (hR n j hp)⟩

end Collatz
