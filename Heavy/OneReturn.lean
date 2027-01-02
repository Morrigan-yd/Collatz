/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.LogGapNine
public import Collatz.FiveSeven

/-!
# Cycles of `H` with one run of each branch

A cycle of the partial map `H` of Yolcu, Aaronson and Heule (`YahHStep`) whose itinerary is, up to
rotation, `b ≥ 1` steps of the branch `v ↦ (9 * v + 1) / 8` followed by `a` steps of the
branch `v ↦ 3 * v / 4` starts at a `v` with `v + 1 = 8 ^ b * u` and returns to it through
`9 ^ b * u = 4 ^ a * w + 1`, `v = 3 ^ a * w`. So it gives natural numbers `u`, `w` with

  `8 ^ b * u = 3 ^ a * w + 1` and `9 ^ b * u = 4 ^ a * w + 1`,

and `no_one_return_cycle` says there are none. For `a = 0` the equations force `u = 0`; for
`a ≥ 1` the proof is:

1. With `P = 4 ^ a * 8 ^ b` and `Q = 3 ^ a * 9 ^ b`, eliminating `w` and `u` gives
   `u * (P - Q) = 4 ^ a - 3 ^ a` and `w * (P - Q) = 9 ^ b - 8 ^ b`. So `Q < P`, `P - Q < 4 ^ a`
   and `P - Q` divides `9 ^ b - 8 ^ b`; in particular `P < 2 * Q`.
2. `P < 2 * Q` forces `a ≤ b + 2` (`le_add_two_of_lt_two_mul`).
3. `P = 2 ^ L`, `Q = 3 ^ K` with `K = a + 2 * b`, `L = 2 * a + 3 * b`. The gap bound
   `LogGap (1 / 4) 9` (`logGap_quarter_nine`, from `logGap_nine`) and `log (1 + t) ≤ t` give
   `Q ≤ 4 * K ^ 9 * (P - Q)` (`three_pow_le_of_logGap`).
4. So `4 ^ a * 8 ^ b < 2 * Q ≤ 8 * K ^ 9 * 4 ^ a`, that is
   `8 ^ b < 8 * K ^ 9 ≤ 8 * (3 * b + 2) ^ 9`, which fails for `b ≥ 19` (`poly_le_eight_pow`).
5. A kernel computation checks the 207 pairs `1 ≤ b ≤ 18`, `1 ≤ a ≤ b + 2`: none has
   `Q < P` and `P - Q ∣ 9 ^ b - 8 ^ b` (`OneReturn.table`, three runs of six values of `b`).

The Collatz form, `iter_ne_of_one_return`, runs the trajectory of `n = 8 * v + 1` through the
two runs with the run lemmas of `Collatz/FiveSeven.lean`.

O. J. Said Duran's files (a public repository with no license; read in source, nothing copied)
define `H` in Lean as an option-valued function with its iteration, characterize its graph by the
same pair of conditions as `YahHStep` (a theorem `caracterizacion`), and prove the runs of each
branch and the affine identity of this return map; they have no analysis of its fixed points. H.
Nashida's harappa/collatz-termination-certificate-dichotomy (Apache-2.0; read, not built here)
proves that `H` with the class `511 (mod 512)` made undefined halts from every positive start
(`gH2_halts`, with `tripleB_iff`); by our reading this excludes the cases `b ≤ 2`. Steiner's
circuit theorem (`circuit_eq_one`, `Heavy/Circuits.lean`) is the analog for the shortcut map, and
this file follows the structure of its proof; neither statement implies the other.

The statement is on paper in the rStation Collatz collection (not refereed): cassian_mahler's
collatz_319 v1 (8 December 2026), Theorem 4, with the same divisibility argument, a finite check
and Rhin's bound; it is contained in the earlier exclusions of collatz_38 v1 (Theorem 5(4)) and
collatz_77 v2 (Corollary D) of that collection. The proof here uses no unformalized input.
-/

@[expose] public section

namespace Collatz

namespace OneReturn

/-! ## The finite check -/

/-- The check for one pair: not both `3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b` and
`4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b ∣ 9 ^ b - 8 ^ b`. -/
def pairOk (a b : ℕ) : Bool :=
  !(Nat.blt (3 ^ a * 9 ^ b) (4 ^ a * 8 ^ b) &&
    (9 ^ b - 8 ^ b) % (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) == 0)

theorem pairOk_spec {a b : ℕ} (h : pairOk a b = true)
    (h1 : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b)
    (h2 : 4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b ∣ 9 ^ b - 8 ^ b) : False := by
  have e1 : Nat.blt (3 ^ a * 9 ^ b) (4 ^ a * 8 ^ b) = true := Nat.blt_eq.mpr h1
  have e2 : ((9 ^ b - 8 ^ b) % (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) == 0) = true := by
    simp [Nat.mod_eq_zero_of_dvd h2]
  simp [pairOk, e1, e2] at h

/-- `row b k` checks the pairs `(a, b)` with `1 ≤ a ≤ k`. -/
def row (b : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => pairOk (a + 1) b && row b a

theorem row_spec (b : ℕ) : ∀ k, row b k = true → ∀ a, 1 ≤ a → a ≤ k → pairOk a b = true := by
  intro k
  induction k with
  | zero => intro _ a h1 h2; omega
  | succ k ih =>
    intro h a h1 h2
    simp only [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1
    · exact ih h.2 a h1 (by omega)

/-- `table lo k` checks the pairs `(a, b)` with `lo < b ≤ lo + k` and `1 ≤ a ≤ b + 2`. -/
def table (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => row (lo + k + 1) (lo + k + 3) && table lo k

theorem table_spec (lo : ℕ) : ∀ k, table lo k = true →
    ∀ b, lo < b → b ≤ lo + k → ∀ a, 1 ≤ a → a ≤ b + 2 → pairOk a b = true := by
  intro k
  induction k with
  | zero => intro _ b h1 h2; omega
  | succ k ih =>
    intro h b h1 h2 a ha1 ha2
    simp only [table, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact row_spec _ _ h.1 a ha1 (by omega)
    · exact ih h.2 b h1 (by omega) a ha1 ha2

/-- The pairs with `1 ≤ b ≤ 6` (33 pairs). -/
theorem table_run_1 : table 0 6 = true := by decide +kernel

/-- The pairs with `7 ≤ b ≤ 12` (69 pairs). -/
theorem table_run_2 : table 6 6 = true := by decide +kernel

/-- The pairs with `13 ≤ b ≤ 18` (105 pairs, numbers up to `2 ^ 94`). -/
theorem table_run_3 : table 12 6 = true := by decide +kernel

/-- The 207 pairs `1 ≤ b ≤ 18`, `1 ≤ a ≤ b + 2`. -/
theorem pairOk_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 2) (hb : 1 ≤ b) (hb' : b ≤ 18) :
    pairOk a b = true := by
  rcases (by omega : b ≤ 6 ∨ (6 < b ∧ b ≤ 12) ∨ 12 < b) with h | ⟨h1, h2⟩ | h
  · exact table_spec 0 6 table_run_1 b (by omega) (by omega) a ha hab
  · exact table_spec 6 6 table_run_2 b h1 (by omega) a ha hab
  · exact table_spec 12 6 table_run_3 b h (by omega) a ha hab

/-! ## The size bounds -/

/-- If `4 ^ a * 8 ^ b < 2 * (3 ^ a * 9 ^ b)`, then `a ≤ b + 2`. -/
theorem le_add_two_of_lt_two_mul {a b : ℕ} (h : 4 ^ a * 8 ^ b < 2 * (3 ^ a * 9 ^ b)) :
    a ≤ b + 2 := by
  by_contra hc
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 3 + b := ⟨a - 3 - b, by omega⟩
  have e1 : 4 ^ (c + 3 + b) * 8 ^ b = 64 * (4 ^ c * 32 ^ b) := by
    rw [pow_add, pow_add, show (32 : ℕ) = 4 * 8 by norm_num, mul_pow]; ring
  have e2 : 2 * (3 ^ (c + 3 + b) * 9 ^ b) = 54 * (3 ^ c * 27 ^ b) := by
    rw [pow_add, pow_add, show (27 : ℕ) = 3 * 9 by norm_num, mul_pow]; ring
  have h3 : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have h27 : 27 ^ b ≤ 32 ^ b := Nat.pow_le_pow_left (by norm_num) b
  have h4 : 3 ^ c * 27 ^ b ≤ 4 ^ c * 32 ^ b := Nat.mul_le_mul h3 h27
  rw [e1, e2] at h
  omega

/-- `8 * (3 * b + 2) ^ 9 ≤ 8 ^ b` for `b ≥ 19`. -/
theorem poly_le_eight_pow : ∀ b, 19 ≤ b → 8 * (3 * b + 2) ^ 9 ≤ 8 ^ b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    -- `(3 * b + 5) / (3 * b + 2) ≤ 5 / 4` and `5 ^ 9 ≤ 8 * 4 ^ 9`.
    have h1 : (4 * (3 * (b + 1) + 2)) ^ 9 ≤ (5 * (3 * b + 2)) ^ 9 :=
      Nat.pow_le_pow_left (by omega) 9
    rw [mul_pow, mul_pow] at h1
    have h2 : 4 ^ 9 * (3 * (b + 1) + 2) ^ 9 ≤ 4 ^ 9 * (8 * (3 * b + 2) ^ 9) := by
      calc 4 ^ 9 * (3 * (b + 1) + 2) ^ 9 ≤ 5 ^ 9 * (3 * b + 2) ^ 9 := h1
        _ ≤ (4 ^ 9 * 8) * (3 * b + 2) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 4 ^ 9 * (8 * (3 * b + 2) ^ 9) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by norm_num)
    rw [pow_succ]
    calc 8 * (3 * (b + 1) + 2) ^ 9 ≤ 8 * (8 * (3 * b + 2) ^ 9) := Nat.mul_le_mul_left _ h3
      _ = (8 * (3 * b + 2) ^ 9) * 8 := by ring
      _ ≤ 8 ^ b * 8 := Nat.mul_le_mul_right _ ih

/-- The gap bound in the form used here: if `3 ^ K < 2 ^ L` and `K > 0`, then
`3 ^ K ≤ 4 * K ^ 9 * (2 ^ L - 3 ^ K)`. From `logGap_quarter_nine` and `log x ≤ x - 1`. -/
theorem three_pow_le_of_logGap {K L : ℕ} (hK : 0 < K) (h : 3 ^ K < 2 ^ L) :
    3 ^ K ≤ 4 * K ^ 9 * (2 ^ L - 3 ^ K) := by
  have hg := logGap_quarter_nine K L hK h
  rw [show ((9 : ℝ)) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hg
  have hQ : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hKr : (0 : ℝ) < (K : ℝ) ^ 9 := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  have hΛeq : (L : ℝ) * Real.log 2 - K * Real.log 3
      = Real.log ((2 : ℝ) ^ L / (3 : ℝ) ^ K) := by
    rw [Real.log_div (by positivity) hQ.ne', Real.log_pow, Real.log_pow]
  have hlog : Real.log ((2 : ℝ) ^ L / (3 : ℝ) ^ K) ≤ (2 : ℝ) ^ L / (3 : ℝ) ^ K - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [hΛeq] at hg
  have h1 : 1 / 4 / (K : ℝ) ^ 9 ≤ ((2 : ℝ) ^ L - (3 : ℝ) ^ K) / (3 : ℝ) ^ K := by
    have e : (2 : ℝ) ^ L / (3 : ℝ) ^ K - 1 = ((2 : ℝ) ^ L - (3 : ℝ) ^ K) / (3 : ℝ) ^ K := by
      field_simp
    linarith
  rw [div_le_div_iff₀ hKr hQ] at h1
  have hcast : ((2 ^ L - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ L - (3 : ℝ) ^ K := by
    rw [Nat.cast_sub h.le]; push_cast; ring
  have h2 : ((3 ^ K : ℕ) : ℝ) ≤ ((4 * K ^ 9 * (2 ^ L - 3 ^ K) : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_sub h.le]
    push_cast
    nlinarith
  exact_mod_cast h2

end OneReturn

open OneReturn in
/-- A cycle of the partial map `H` of Yolcu, Aaronson and Heule (2023) with one run of each
branch does not exist: for `b ≥ 1` there are no natural numbers `u`, `w` with
`8 ^ b * u = 3 ^ a * w + 1` and `9 ^ b * u = 4 ^ a * w + 1` (for `a = 0` the equations force
`u = 0` and `w + 1 = 0`). -/
theorem no_one_return_cycle (a b u w : Nat) (hb : 1 ≤ b) :
    ¬ (8 ^ b * u = 3 ^ a * w + 1 ∧ 9 ^ b * u = 4 ^ a * w + 1) := by
  rintro ⟨h1, h2⟩
  have h89 : 8 ^ b < 9 ^ b := Nat.pow_lt_pow_left (by norm_num) (by omega)
  -- `a = 0` forces `8 ^ b * u = 9 ^ b * u`, so `u = 0`, and then `w + 1 = 0`.
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [pow_zero, Nat.one_mul] at h1 h2
    rcases Nat.eq_zero_or_pos u with hu | hu
    · rw [hu, Nat.mul_zero] at h1; omega
    · have := Nat.mul_lt_mul_of_pos_right h89 hu
      omega
  have h34 : 3 ^ a < 4 ^ a := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3pos : 0 < 3 ^ a := by positivity
  have h4pos : 0 < 4 ^ a := by positivity
  have h8pos : 0 < 8 ^ b := by positivity
  -- What is used of the powers: the gap bound, the bound on `a` and the finite check.
  have hPL : 4 ^ a * 8 ^ b = 2 ^ (2 * a + 3 * b) := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hQK : 3 ^ a * 9 ^ b = 3 ^ (a + 2 * b) := by
    rw [pow_add, pow_mul]; norm_num
  have hgap : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b →
      3 ^ a * 9 ^ b ≤ 4 * (a + 2 * b) ^ 9 * (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) := by
    intro h
    rw [hPL, hQK] at h ⊢
    exact three_pow_le_of_logGap (by omega) h
  have hab_of : 4 ^ a * 8 ^ b < 2 * (3 ^ a * 9 ^ b) → a ≤ b + 2 := le_add_two_of_lt_two_mul
  have hfin : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b → 4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b ∣ 9 ^ b - 8 ^ b →
      a ≤ b + 2 → b ≤ 18 → False :=
    fun h h' hab hb18 => pairOk_spec (pairOk_of_le ha hab hb hb18) h h'
  have hb18_of : ∀ x : ℕ, 4 ^ a * x < 4 ^ a * (8 * (3 * b + 2) ^ 9) → x = 8 ^ b → b ≤ 18 := by
    intro x hx hxe
    have h8 := Nat.lt_of_mul_lt_mul_left hx
    by_contra hc
    have := poly_le_eight_pow b (by omega)
    omega
  have hK9 : a ≤ b + 2 → (a + 2 * b) ^ 9 ≤ (3 * b + 2) ^ 9 := fun h =>
    Nat.pow_le_pow_left (by omega) 9
  -- From here on the powers are plain numbers.
  generalize 3 ^ a = A3 at *
  generalize 4 ^ a = A4 at *
  generalize 8 ^ b = B8 at *
  generalize 9 ^ b = B9 at *
  generalize (a + 2 * b) ^ 9 = K9 at *
  generalize (3 * b + 2) ^ 9 = M9 at *
  obtain ⟨P, hP⟩ : ∃ P, P = A4 * B8 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A3 * B9 := ⟨_, rfl⟩
  rw [← hP, ← hQ] at hgap hab_of hfin
  -- The two eliminations.
  have e1 : P * u = A3 * A4 * w + A4 := by
    calc P * u = A4 * (B8 * u) := by rw [hP, Nat.mul_assoc]
      _ = A3 * A4 * w + A4 := by rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
          Nat.mul_comm A4 A3]
  have e2 : Q * u = A3 * A4 * w + A3 := by
    calc Q * u = A3 * (B9 * u) := by rw [hQ, Nat.mul_assoc]
      _ = A3 * A4 * w + A3 := by rw [h2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  have e3 : P * w + B8 = Q * w + B9 := by
    have : B9 * (B8 * u) = B8 * (B9 * u) := Nat.mul_left_comm _ _ _
    rw [h1, h2, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one] at this
    rw [hP, hQ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm A4, Nat.mul_left_comm A3]
    omega
  have hQP : Q < P := by
    have : Q * u < P * u := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hDu : (P - Q) * u = A4 - A3 := by rw [Nat.sub_mul]; omega
  have hDw : (P - Q) * w = B9 - B8 := by rw [Nat.sub_mul]; omega
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.mul_zero] at hDu; omega
    · exact h
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, Nat.mul_zero] at hDw; omega
    · exact h
  have hD4 : P - Q < A4 := by
    have := Nat.le_mul_of_pos_right (P - Q) hu
    omega
  have hD9 : P - Q ≤ B9 - B8 := by
    have := Nat.le_mul_of_pos_right (P - Q) hw
    omega
  have hdvd : P - Q ∣ B9 - B8 := ⟨w, hDw.symm⟩
  -- `P < 2 * Q`, so `a ≤ b + 2`.
  have h9Q : B9 ≤ Q := by
    rw [hQ]
    exact Nat.le_mul_of_pos_left _ h3pos
  have hP2 : P < 2 * Q := by omega
  have hab := hab_of hP2
  -- The gap bound gives `8 ^ b < 8 * (3 * b + 2) ^ 9`, so `b ≤ 18`.
  have hg := hgap hQP
  have hb8 : A4 * B8 < A4 * (8 * M9) := by
    calc A4 * B8 = P := hP.symm
      _ < 2 * Q := hP2
      _ ≤ 2 * (4 * K9 * (P - Q)) := Nat.mul_le_mul_left _ hg
      _ = 8 * K9 * (P - Q) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 8 * K9 * A4 := Nat.mul_le_mul_left _ hD4.le
      _ ≤ 8 * M9 * A4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hK9 hab))
      _ = A4 * (8 * M9) := Nat.mul_comm _ _
  exact hfin hQP (by rw [hP, hQ] at hdvd ⊢; exact hdvd) hab (hb18_of B8 hb8 rfl)

/-- The Collatz form of `no_one_return_cycle`. If `n + 7 = 8 ^ (b + 1) * u` and
`9 ^ b * u = 4 ^ a * w + 1` with `b ≥ 1`, the trajectory of `n` runs through `b` blocks with
the classes `1, 4, 6, 3, 2` modulo 8 and then `a` blocks with the classes `1, 4, 2`, arrives at
`8 * 3 ^ a * w + 1` after `5 * b + 3 * a` steps, and that number is not `n`. -/
theorem iter_ne_of_one_return (n a b u w : Nat) (hb : 1 ≤ b)
    (hu : n + 7 = 8 ^ (b + 1) * u) (hw : 9 ^ b * u = 4 ^ a * w + 1) :
    iter (5 * b + 3 * a) n = 8 * 3 ^ a * w + 1 ∧ iter (5 * b + 3 * a) n ≠ n := by
  have hu' : n + 7 = 8 * (8 ^ b * u) := by
    rw [hu, pow_succ, Nat.mul_comm (8 ^ b) 8, Nat.mul_assoc]
  obtain ⟨v, hv⟩ : ∃ v, v + 1 = 8 ^ b * u := ⟨8 ^ b * u - 1, by omega⟩
  have hn : n = 8 * v + 1 := by omega
  obtain ⟨v', hv', hE⟩ := iter_five_mul_of_succ_eq b u v hv
  have hv'w : v' = 4 ^ a * w := by omega
  have hD := iter_three_mul_four_pow_mul a w
  have hit : iter (5 * b + 3 * a) n = 8 * 3 ^ a * w + 1 := by
    rw [Nat.add_comm, iter_add, hn, hE, hv'w, hD, Nat.mul_assoc]
  refine ⟨hit, fun hcyc => ?_⟩
  have h1 : 8 ^ b * u = 3 ^ a * w + 1 := by
    rw [hit, Nat.mul_assoc] at hcyc
    omega
  exact no_one_return_cycle a b u w hb ⟨h1, hw⟩

end Collatz
