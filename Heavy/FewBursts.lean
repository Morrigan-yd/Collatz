/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.Bursts
public import Heavy.FewBurstsRuns

/-!
# The paradoxical sequences with at most three bursts

`isParadoxical_and_shortBursts_le_three_iff`: a paradoxical sequence has at most three bursts
exactly when it is one of the five sequences of 8 steps from 7, 9, 18, 19 and 25.

A sequence of more than 3,423 steps with at most three bursts is not paradoxical by
`isParadoxical_length_of_shortBursts_le` and `poly_lt`. Up to 3,423 steps the certificates of
`Heavy/FewBurstsRuns.lean` leave only least terms `m ≤ 549`; the tail check bounds the start by
19,682, and the census finds the five.

Corollaries: `not_isParadoxical_of_shortBursts_le_two` (each of the five has three bursts), and
the coefficient stopping time conjecture for stretches with at most three bursts
(`coefficientStoppingTime_of_shortBursts_le_three`).
-/

@[expose] public section

namespace Collatz

namespace FewBursts

set_option exponentiation.threshold 40000 in
/-- `(4 * j ^ 10) ^ 3584 < 2 ^ (j * 125)` from `j = 3424` on. -/
theorem poly_lt : ∀ d : ℕ, (4 * (3424 + d) ^ 10) ^ 3584 < 2 ^ ((3424 + d) * 125)
  | 0 => by decide +kernel
  | d + 1 => by
    have ih := poly_lt d
    generalize hx : 3424 + d = x at ih
    have hx' : 3424 + (d + 1) = x + 1 := by omega
    rw [hx']
    -- `(x + 1) ^ 1280 ≤ 2 * x ^ 1280`, so `(x + 1) ^ 35840 ≤ 2 ^ 28 * x ^ 35840`
    have hb := bernoulli 1280 x (by omega)
    have hxp : 0 < x := by omega
    have h2 : (x + 1) ^ 1280 * x ≤ 2 * x ^ 1280 * x := by
      calc (x + 1) ^ 1280 * x ≤ x ^ 1280 * (x + 2 * 1280) := hb
        _ ≤ x ^ 1280 * (2 * x) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * x ^ 1280 * x := by ring
    have h3 : (x + 1) ^ 1280 ≤ 2 * x ^ 1280 := Nat.le_of_mul_le_mul_right h2 hxp
    have h4 : (x + 1) ^ 35840 ≤ 2 ^ 28 * x ^ 35840 := by
      calc (x + 1) ^ 35840 = ((x + 1) ^ 1280) ^ 28 := by rw [← pow_mul]
        _ ≤ (2 * x ^ 1280) ^ 28 := Nat.pow_le_pow_left h3 28
        _ = 2 ^ 28 * x ^ 35840 := by rw [mul_pow, ← pow_mul]
    have e1 : (4 * (x + 1) ^ 10) ^ 3584 = 4 ^ 3584 * (x + 1) ^ 35840 := by
      rw [mul_pow, ← pow_mul]
    have e2 : (4 * x ^ 10) ^ 3584 = 4 ^ 3584 * x ^ 35840 := by
      rw [mul_pow, ← pow_mul]
    rw [e2] at ih
    rw [e1, show (x + 1) * 125 = x * 125 + 125 by ring, pow_add]
    generalize 4 ^ 3584 = A at ih ⊢
    calc A * (x + 1) ^ 35840 ≤ A * (2 ^ 28 * x ^ 35840) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ 28 * (A * x ^ 35840) := by ring
      _ < 2 ^ 28 * 2 ^ (x * 125) := by gcongr
      _ ≤ 2 ^ (x * 125) * 2 ^ 125 := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by norm_num)

/-- A paradoxical sequence with at most three bursts starts at most at 19,682. -/
theorem start_le {n j : ℕ} (hp : IsParadoxical n j) (h : shortBursts j n ≤ 3) : n ≤ 19682 := by
  have hp' := hp
  obtain ⟨hn2, hlt, hle⟩ := hp'
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  rcases Nat.lt_or_ge 3423 j with hJ | hJ
  · -- Too long for three bursts.
    exfalso
    have hlen := isParadoxical_length_of_shortBursts_le (R := 3) hp h
    rw [show (5 : ℕ) ^ 3 = 125 by norm_num, show (2 * 3 + 1) * (8 : ℕ) ^ 3 = 3584 by norm_num]
      at hlen
    obtain ⟨d, rfl⟩ : ∃ d, j = 3424 + d := ⟨j - 3424, by omega⟩
    have := poly_lt d
    omega
  obtain ⟨qs, -, hqs2, hcert⟩ := cert_all j hj1 hJ
  -- The least of the first `j` terms.
  obtain ⟨p, hpj, hmin⟩ := StoppingTime.exists_min_lt (fun i => shortIter i n) j hj1
  have hg : 2 ^ (j * 125) ≤ (shortIter p n + 1) ^ 3584 := by
    have := Bursts.two_pow_le_of_shortBursts_le' (R := 3) (by omega) hle h hpj.le
    norm_num at this
    exact this
  have hI : (shortIter p n + 1) * (2 ^ j - 3 ^ shortOdd j n) ≤ 4 * 2 ^ j := by
    have h1 := succ_mul_sub_le_of_shortBursts (μ := shortIter p n) hle (fun i _ hij => by
      rcases Nat.lt_or_ge i j with hi | hi
      · exact hmin i hi
      · rw [show i = j by omega]
        exact (hmin 0 hj1).trans hle)
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hm := cert_sound hcert hqs2 hlt hg hI
  -- The terms from the least term on are at least the least term, and end at or above `n`.
  obtain ⟨s, -, hs, hns⟩ := exists_le_shortIter_of_min hle hpj.le hmin
  have hm3 : 3 ≤ shortIter p n := by
    by_contra hc
    have := shortIter_le_two s (shortIter p n) (by omega)
    omega
  have := tailRange_sound _ tailRange_0 (shortIter p n) s hm3 (by omega) hs
  unfold tailBound at this
  omega

end FewBursts

/-- A paradoxical sequence has at most three bursts exactly when it is one of the five sequences
of 8 steps from 7, 9, 18, 19 and 25. -/
theorem isParadoxical_and_shortBursts_le_three_iff {n j : ℕ} :
    IsParadoxical n j ∧ shortBursts j n ≤ 3 ↔
      j = 8 ∧ (n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25) := by
  constructor
  · rintro ⟨hp, h⟩
    have hl := FewBursts.census_all n j (by have := hp.1; omega)
      (by have := FewBursts.start_le hp h; omega) hp h
    simpa [FewBursts.listed, or_assoc] using hl
  · rintro ⟨rfl, h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold IsParadoxical; decide, by decide⟩

/-- Each of the five paradoxical sequences with at most three bursts has exactly three. -/
theorem shortBursts_eq_three_of_isParadoxical_of_le {n j : ℕ} (hp : IsParadoxical n j)
    (h : shortBursts j n ≤ 3) : shortBursts j n = 3 := by
  obtain ⟨rfl, hn⟩ := isParadoxical_and_shortBursts_le_three_iff.mp ⟨hp, h⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

/-- No paradoxical sequence has at most two bursts: by `isParadoxical_and_shortBursts_le_three_iff`,
each paradoxical sequence with at most three bursts has exactly three. -/
theorem not_isParadoxical_of_shortBursts_le_two {n j : ℕ} (h : shortBursts j n ≤ 2) :
    ¬ IsParadoxical n j := fun hp =>
  absurd (shortBursts_eq_three_of_isParadoxical_of_le hp (by omega)) (by omega)

/-- The coefficient stopping time conjecture for stretches with at most three bursts: if `n > 1`,
`3 ^ q < 2 ^ j` for the `q` odd terms among the first `j` and there are at most three bursts
among them, the trajectory falls below `n` within those `j` steps. Otherwise the `j` steps from
`n` would be paradoxical (or `n = 2`, which falls at once), hence one of the five, and each of
the five falls below its start within 7 steps (9, 18, 19 and 25 after 2, 1, 4 and 2 steps). -/
theorem coefficientStoppingTime_of_shortBursts_le_three {n j : ℕ} (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j) (h : shortBursts j n ≤ 3) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  by_contra hc'
  have hc : ∀ i, i ≤ j → n ≤ shortIter i n := fun i hi =>
    Nat.le_of_not_lt (fun h' => hc' ⟨i, hi, h'⟩)
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · have := hc 1 hj1
    rw [show n = 2 by omega] at this
    exact absurd this (by decide)
  obtain ⟨rfl, hn'⟩ := isParadoxical_and_shortBursts_le_three_iff.mp ⟨⟨h3, hlt, hc j le_rfl⟩, h⟩
  rcases hn' with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hc 7 (by omega)) (by decide)
  · exact absurd (hc 2 (by omega)) (by decide)
  · exact absurd (hc 1 (by omega)) (by decide)
  · exact absurd (hc 4 (by omega)) (by decide)
  · exact absurd (hc 2 (by omega)) (by decide)

end Collatz
