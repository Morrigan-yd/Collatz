/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.ParadoxFinite

/-!
# The start of a paradoxical sequence, with the gap between powers of 2 and 3

`isParadoxical_mul_gap_le` (`Collatz/ParadoxFinite.lean`) bounds the start `n` of a paradoxical
sequence of `j` steps, `q` of them odd, by `2 ^ q * n * (2 ^ j - 3 ^ q) ≤ 2 ^ j * (3 ^ q - 2 ^ q)`.
The gap `LogGap (1 / 4) 9` (`logGap_quarter_nine`) gives `2 ^ j < (2 ^ j - 3 ^ q) * (1 + 4 * q ^ 9)`
(`two_pow_lt_gap_mul`), and together they give `2 ^ q * n < (3 ^ q - 2 ^ q) * (1 + 4 * q ^ 9)`
(`isParadoxical_start_lt_gap`). With `3 ^ 17 ≤ 2 ^ 27` this becomes a bound in `j` alone,
`n ^ 27 < 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27` (`isParadoxical_pow_lt`).
-/

@[expose] public section

namespace Collatz

/-- For `q > 0` and `3 ^ q < 2 ^ j`, the gap bound gives `3 ^ q * (1 + 4 * q ^ 9) < 4 * q ^ 9 * 2 ^ j`:
the linear form `L = j * log 2 - q * log 3` is at least `1 / (4 * q ^ 9)`, and
`2 ^ j / 3 ^ q = exp L > 1 + L`. -/
theorem three_pow_mul_lt_of_gap {q j : ℕ} (hq : 0 < q) (hlt : 3 ^ q < 2 ^ j) :
    3 ^ q * (1 + 4 * q ^ 9) < 4 * q ^ 9 * 2 ^ j := by
  have hg := logGap_quarter_nine q j hq hlt
  rw [show ((9 : ℝ)) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hg
  have hL := linearForm_pos hlt
  have hexp : Real.exp ((j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) = (2 : ℝ) ^ j / 3 ^ q := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity),
      Real.exp_log (by positivity)]
  have h1 := Real.add_one_lt_exp (ne_of_gt hL)
  rw [hexp] at h1
  have hq9 : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
  have h3 : (0 : ℝ) < 3 ^ q := by positivity
  have h2 : (1 : ℝ) + 1 / 4 / (q : ℝ) ^ 9 < 2 ^ j / 3 ^ q := by linarith
  rw [lt_div_iff₀ h3] at h2
  have h4 := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < 4 * (q : ℝ) ^ 9)
  have e : (1 + 1 / 4 / (q : ℝ) ^ 9) * 3 ^ q * (4 * (q : ℝ) ^ 9)
      = 3 ^ q * (1 + 4 * (q : ℝ) ^ 9) := by
    field_simp
    ring
  rw [e] at h4
  have h5 : ((3 ^ q * (1 + 4 * q ^ 9) : ℕ) : ℝ) < ((4 * q ^ 9 * 2 ^ j : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h5

/-- For `q > 0` and `3 ^ q < 2 ^ j`: `2 ^ j < (2 ^ j - 3 ^ q) * (1 + 4 * q ^ 9)`. -/
theorem two_pow_lt_gap_mul {q j : ℕ} (hq : 0 < q) (hlt : 3 ^ q < 2 ^ j) :
    2 ^ j < (2 ^ j - 3 ^ q) * (1 + 4 * q ^ 9) := by
  have h := three_pow_mul_lt_of_gap hq hlt
  generalize 3 ^ q = A at h hlt ⊢
  generalize 2 ^ j = C at h hlt ⊢
  generalize q ^ 9 = Q at h ⊢
  obtain ⟨D, rfl⟩ : ∃ D, C = A + D := ⟨C - A, by omega⟩
  rw [Nat.add_sub_cancel_left]
  -- `A * (1 + 4 Q) < 4 Q (A + D)` is `A < 4 Q D`
  have h1 : A < 4 * Q * D := by nlinarith
  nlinarith

/-- A paradoxical sequence with `q` odd steps starts below `(3 / 2) ^ q * (1 + 4 * q ^ 9)`; more
precisely `2 ^ q * n < (3 ^ q - 2 ^ q) * (1 + 4 * q ^ 9)`. -/
theorem isParadoxical_start_lt_gap {n j : ℕ} (h : IsParadoxical n j) :
    2 ^ shortOdd j n * n < (3 ^ shortOdd j n - 2 ^ shortOdd j n) * (1 + 4 * shortOdd j n ^ 9) := by
  have hmg := isParadoxical_mul_gap_le h
  obtain ⟨hn, hlt, _⟩ := h
  have hq : 0 < shortOdd j n := by
    rcases Nat.eq_zero_or_pos (shortOdd j n) with h0 | h0
    · exfalso
      rw [h0] at hmg hlt
      simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_self, Nat.mul_zero] at hmg
      have : 0 < n * (2 ^ j - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h0
  have hgap := two_pow_lt_gap_mul hq hlt
  have h23 : 2 ^ shortOdd j n < 3 ^ shortOdd j n := Nat.pow_lt_pow_left (by omega) hq.ne'
  generalize shortOdd j n = q at hmg hlt hq hgap h23 ⊢
  generalize 3 ^ q = A at hmg hlt hgap h23 ⊢
  generalize 2 ^ q = B at hmg h23 ⊢
  generalize 2 ^ j = C at hmg hlt hgap ⊢
  generalize 1 + 4 * q ^ 9 = P at hgap ⊢
  -- `B n (C - A) ≤ C (A - B) < (C - A) P (A - B)`, and `C - A > 0`
  have h1 : C * (A - B) < (C - A) * P * (A - B) :=
    Nat.mul_lt_mul_of_pos_right hgap (by omega)
  have h2 : (C - A) * (B * n) < (C - A) * ((A - B) * P) := by
    calc (C - A) * (B * n) = B * n * (C - A) := Nat.mul_comm _ _
      _ ≤ C * (A - B) := hmg
      _ < (C - A) * P * (A - B) := h1
      _ = (C - A) * ((A - B) * P) := by rw [Nat.mul_assoc, Nat.mul_comm P]
  exact Nat.lt_of_mul_lt_mul_left h2

/-- A paradoxical sequence of `j` steps starts at an `n` with `n ^ 27 < 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27`:
the bound above with `3 ^ 17 ≤ 2 ^ 27`, so that `(3 / 2) ^ (27 * q) ≤ 3 ^ (10 * q) < 2 ^ (10 * j)`. -/
theorem isParadoxical_pow_lt {n j : ℕ} (h : IsParadoxical n j) :
    n ^ 27 < 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27 := by
  have hs := isParadoxical_start_lt_gap h
  have hlt := h.2.1
  have hqj := shortOdd_le j n
  generalize shortOdd j n = q at hs hlt hqj
  have h1 : 2 ^ q * n < 3 ^ q * (1 + 4 * q ^ 9) :=
    lt_of_lt_of_le hs (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h2 := Nat.pow_lt_pow_left h1 (by norm_num : (27 : ℕ) ≠ 0)
  rw [mul_pow, mul_pow] at h2
  have h3 : (3 ^ q) ^ 27 ≤ (2 ^ q) ^ 27 * (3 ^ q) ^ 10 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm q 27, Nat.mul_comm q 10, pow_mul,
      pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) q
  have h4 : (3 ^ q) ^ 10 ≤ (2 ^ j) ^ 10 := Nat.pow_le_pow_left hlt.le 10
  have h5 : (1 + 4 * q ^ 9) ^ 27 ≤ (1 + 4 * j ^ 9) ^ 27 :=
    Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hqj 9; omega) 27
  have h6 : (2 ^ q) ^ 27 * n ^ 27 < (2 ^ q) ^ 27 * ((3 ^ q) ^ 10 * (1 + 4 * q ^ 9) ^ 27) := by
    calc (2 ^ q) ^ 27 * n ^ 27 < (3 ^ q) ^ 27 * (1 + 4 * q ^ 9) ^ 27 := h2
      _ ≤ (2 ^ q) ^ 27 * (3 ^ q) ^ 10 * (1 + 4 * q ^ 9) ^ 27 := Nat.mul_le_mul_right _ h3
      _ = (2 ^ q) ^ 27 * ((3 ^ q) ^ 10 * (1 + 4 * q ^ 9) ^ 27) := Nat.mul_assoc _ _ _
  have h7 := Nat.lt_of_mul_lt_mul_left h6
  calc n ^ 27 < (3 ^ q) ^ 10 * (1 + 4 * q ^ 9) ^ 27 := h7
    _ ≤ (2 ^ j) ^ 10 * (1 + 4 * j ^ 9) ^ 27 := Nat.mul_le_mul h4 h5
    _ = 2 ^ (10 * j) * (1 + 4 * j ^ 9) ^ 27 := by rw [← pow_mul, Nat.mul_comm j 10]

end Collatz
