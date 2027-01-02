/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.OneReturn

/-!
# Cycles of `H` with two runs of each branch

A cycle of the partial map `H` of Yolcu, Aaronson and Heule (`YahHStep`) whose itinerary is, up to
rotation, `b₁` steps of the branch `v ↦ (9v + 1)/8`, `a₁` steps of the branch `v ↦ 3v/4`, `b₂`
steps of the first and `a₂` of the second, gives natural numbers with

  `8 ^ b₁ * u₁ = 3 ^ a₂ * w₂ + 1`, `9 ^ b₁ * u₁ = 4 ^ a₁ * w₁ + 1`,
  `8 ^ b₂ * u₂ = 3 ^ a₁ * w₁ + 1`, `9 ^ b₂ * u₂ = 4 ^ a₂ * w₂ + 1`,

where `x₁ = 3 ^ a₂ * w₂` and `x₂ = 3 ^ a₁ * w₁` are the starts of the two runs of the first kind.
`no_two_return_cycle` says that for `b₁ ≥ 1` there is no solution. If `b₂ = 0`, the last two
equations give `3 ^ a₁ * w₁ = 4 ^ a₂ * w₂`, so `w₁ = 4 ^ a₂ * t`, `w₂ = 3 ^ a₁ * t`, and the first
two are the one-run system of `no_one_return_cycle`. If `b₂ ≥ 1`, the system is symmetric under
the exchange of the two indices, so take `x₁ ≤ x₂`. With `A = a₁ + a₂`, `B = b₁ + b₂`,
`P = 4 ^ A * 8 ^ B = 2 ^ (2A + 3B)` and `Q = 3 ^ A * 9 ^ B = 3 ^ (A + 2B)`:

1. `u₁, u₂ ≥ 1` (as `x₁, x₂ ≥ 0`), so `x₁, x₂ ≥ 7` (`x_i + 1 = 8 ^ b_i * u_i`).
2. The return identities `3 ^ a₁ * 9 ^ b₁ * (x₁ + 1) = 4 ^ a₁ * 8 ^ b₁ * x₂ + 3 ^ a₁ * 8 ^ b₁`
   and the same with the indices exchanged bound each return from both sides; multiplied,
   `Q < P` and, with `x₁ ≤ x₂`, `P * x₁ ^ 2 < Q * (x₁ + 1) ^ 2` (`size_of_returns`).
3. So `49 * P < 64 * Q` (from `x₁ ≥ 7`), hence `A ≤ B` (`le_of_window`).
4. The second return and the window give `343 * 8 ^ B < 512 * 9 ^ b₁ * x₁`, and then
   `343 * 8 ^ B < 512 * 3 ^ B * (x₁ + 1)` in both cases `2 * b₁ ≤ B` and `2 * b₁ > B`
   (`lower_bound`).
5. The gap bound `OneReturn.three_pow_le_of_logGap` and step 2 give `x₁ + 1 ≤ 12 * K ^ 9` with
   `K = A + 2B ≤ 3B`, which contradicts step 4 for `B ≥ 49` (`tail_le`).
6. For `2 ≤ B ≤ 48` and `A ≤ B`, a kernel computation (`TwoReturn.table`, six runs, 1,222 pairs
   in all) checks that the window of step 3 fails, or that the least `x₁` allowed by step 4
   already violates step 2, or that `(A, B) = (1, 2)`; that case has `b₁ = b₂ = 1` and
   `a₁ + a₂ = 1`, and the four equations have no solution (`omega`).
-/

@[expose] public section

namespace Collatz

namespace TwoReturn

/-! ## The finite check -/

/-- The least `x₁` allowed by the lower bound `343 * 8 ^ B < 512 * 3 ^ B * (x₁ + 1)` and by
`x₁ ≥ 7`. -/
def start (B : ℕ) : ℕ := max 7 (343 * 8 ^ B / (512 * 3 ^ B))

/-- The check for one pair `(A, B)`: the window `3 ^ A * 9 ^ B < 4 ^ A * 8 ^ B`,
`49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B)` fails, or the size inequality fails at
`x₁ = start B`, or `(A, B) = (1, 2)`. -/
def pairOk (A B : ℕ) : Bool :=
  !(Nat.blt (3 ^ A * 9 ^ B) (4 ^ A * 8 ^ B) &&
      Nat.blt (49 * (4 ^ A * 8 ^ B)) (64 * (3 ^ A * 9 ^ B))) ||
    Nat.ble (3 ^ A * 9 ^ B * (start B + 1) ^ 2) (4 ^ A * 8 ^ B * start B ^ 2) ||
    (A == 1 && B == 2)

/-- The size inequality `P * x ^ 2 < Q * (x + 1) ^ 2` gets weaker as `x` grows: if it fails at
`m > 0`, it fails at every `x ≥ m`. -/
theorem size_mono {P Q m X : ℕ} (hm : 0 < m) (hmX : m ≤ X) (h : Q * (m + 1) ^ 2 ≤ P * m ^ 2) :
    Q * (X + 1) ^ 2 ≤ P * X ^ 2 := by
  have h1 : (X + 1) * m ≤ (m + 1) * X := by
    rw [add_mul, add_mul, one_mul, one_mul, mul_comm X m]; omega
  have h2 : ((X + 1) * m) ^ 2 ≤ ((m + 1) * X) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : Q * (X + 1) ^ 2 * m ^ 2 ≤ P * X ^ 2 * m ^ 2 := by
    calc Q * (X + 1) ^ 2 * m ^ 2 = Q * ((X + 1) * m) ^ 2 := by ring
      _ ≤ Q * ((m + 1) * X) ^ 2 := Nat.mul_le_mul_left _ h2
      _ = Q * (m + 1) ^ 2 * X ^ 2 := by ring
      _ ≤ P * m ^ 2 * X ^ 2 := Nat.mul_le_mul_right _ h
      _ = P * X ^ 2 * m ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

theorem pairOk_spec {A B : ℕ} (h : pairOk A B = true)
    (h1 : 3 ^ A * 9 ^ B < 4 ^ A * 8 ^ B)
    (h2 : 49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B))
    {X : ℕ} (hX7 : 7 ≤ X) (hXB : 343 * 8 ^ B < 512 * 3 ^ B * (X + 1))
    (hsize : 4 ^ A * 8 ^ B * X ^ 2 < 3 ^ A * 9 ^ B * (X + 1) ^ 2) : A = 1 ∧ B = 2 := by
  have e1 : Nat.blt (3 ^ A * 9 ^ B) (4 ^ A * 8 ^ B) = true := Nat.blt_eq.mpr h1
  have e2 : Nat.blt (49 * (4 ^ A * 8 ^ B)) (64 * (3 ^ A * 9 ^ B)) = true := Nat.blt_eq.mpr h2
  have hstart : start B ≤ X := by
    unfold start
    refine max_le hX7 ?_
    have hpos : 0 < 512 * 3 ^ B := by positivity
    have := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hXB)
    omega
  have e3 : Nat.ble (3 ^ A * 9 ^ B * (start B + 1) ^ 2) (4 ^ A * 8 ^ B * start B ^ 2) = false := by
    rw [Bool.eq_false_iff]
    intro hle
    have := size_mono (by unfold start; omega) hstart (Nat.ble_eq.mp hle)
    omega
  simp only [pairOk, e1, e2, e3, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- `row B k` checks the pairs `(A, B)` with `A ≤ k`. -/
def row (B : ℕ) : ℕ → Bool
  | 0 => pairOk 0 B
  | A + 1 => pairOk (A + 1) B && row B A

theorem row_spec (B : ℕ) : ∀ k, row B k = true → ∀ A, A ≤ k → pairOk A B = true := by
  intro k
  induction k with
  | zero => intro h A hA; rw [show A = 0 by omega]; exact h
  | succ k ih =>
    intro h A hA
    simp only [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hA with rfl | hlt
    · exact h.1
    · exact ih h.2 A (by omega)

/-- `table lo k` checks the pairs `(A, B)` with `lo < B ≤ lo + k` and `A ≤ B`. -/
def table (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => row (lo + k + 1) (lo + k + 1) && table lo k

theorem table_spec (lo : ℕ) : ∀ k, table lo k = true →
    ∀ B, lo < B → B ≤ lo + k → ∀ A, A ≤ B → pairOk A B = true := by
  intro k
  induction k with
  | zero => intro _ B h1 h2; omega
  | succ k ih =>
    intro h B h1 h2 A hA
    simp only [table, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact row_spec _ _ h.1 A hA
    · exact ih h.2 B h1 (by omega) A hA

/-- The pairs with `2 ≤ B ≤ 16` (150 pairs). -/
theorem table_run_1 : table 1 15 = true := by decide +kernel

/-- The pairs with `17 ≤ B ≤ 25` (198 pairs). -/
theorem table_run_2 : table 16 9 = true := by decide +kernel

/-- The pairs with `26 ≤ B ≤ 32` (210 pairs). -/
theorem table_run_3 : table 25 7 = true := by decide +kernel

/-- The pairs with `33 ≤ B ≤ 38` (219 pairs). -/
theorem table_run_4 : table 32 6 = true := by decide +kernel

/-- The pairs with `39 ≤ B ≤ 43` (210 pairs). -/
theorem table_run_5 : table 38 5 = true := by decide +kernel

/-- The pairs with `44 ≤ B ≤ 48` (235 pairs; the size tests that are evaluated form numbers of at
most 319 bits, and the expression contains at most 375). -/
theorem table_run_6 : table 43 5 = true := by decide +kernel

/-- The 1,222 pairs `2 ≤ B ≤ 48`, `A ≤ B`. -/
theorem pairOk_of_le {A B : ℕ} (hA : A ≤ B) (hB : 2 ≤ B) (hB' : B ≤ 48) : pairOk A B = true := by
  rcases (by omega : B ≤ 16 ∨ (16 < B ∧ B ≤ 25) ∨ (25 < B ∧ B ≤ 32) ∨ (32 < B ∧ B ≤ 38) ∨
      (38 < B ∧ B ≤ 43) ∨ 43 < B) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact table_spec 1 15 table_run_1 B (by omega) (by omega) A hA
  · exact table_spec 16 9 table_run_2 B h1 (by omega) A hA
  · exact table_spec 25 7 table_run_3 B h1 (by omega) A hA
  · exact table_spec 32 6 table_run_4 B h1 (by omega) A hA
  · exact table_spec 38 5 table_run_5 B h1 (by omega) A hA
  · exact table_spec 43 5 table_run_6 B h (by omega) A hA

/-! ## The size bounds -/

/-- The window `49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B)` forces `A ≤ B`. -/
theorem le_of_window {A B : ℕ} (h : 49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B)) : A ≤ B := by
  by_contra hc
  obtain ⟨c, rfl⟩ : ∃ c, A = c + 1 + B := ⟨A - 1 - B, by omega⟩
  have e1 : 4 ^ (c + 1 + B) * 8 ^ B = 4 * (4 ^ c * 32 ^ B) := by
    rw [pow_add, pow_add, show (32 : ℕ) = 4 * 8 by norm_num, mul_pow]; ring
  have e2 : 3 ^ (c + 1 + B) * 9 ^ B = 3 * (3 ^ c * 27 ^ B) := by
    rw [pow_add, pow_add, show (27 : ℕ) = 3 * 9 by norm_num, mul_pow]; ring
  have h3 : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have h27 : 27 ^ B ≤ 32 ^ B := Nat.pow_le_pow_left (by norm_num) B
  have h4 : 3 ^ c * 27 ^ B ≤ 4 ^ c * 32 ^ B := Nat.mul_le_mul h3 h27
  rw [e1, e2] at h
  omega

/-- `6144 * 3 ^ B * (3 * B) ^ 9 ≤ 343 * 8 ^ B` for `B ≥ 49`. -/
theorem tail_le : ∀ B, 49 ≤ B → 6144 * 3 ^ B * (3 * B) ^ 9 ≤ 343 * 8 ^ B := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ B hB ih =>
    -- `(B + 1) / B ≤ 10 / 9` and `3 * 10 ^ 9 ≤ 8 * 9 ^ 9`.
    have h1 : 9 ^ 9 * (3 * (B + 1)) ^ 9 ≤ 10 ^ 9 * (3 * B) ^ 9 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 9
    have h2 : 9 ^ 9 * (3 * (3 * (B + 1)) ^ 9) ≤ 9 ^ 9 * (8 * (3 * B) ^ 9) := by
      calc 9 ^ 9 * (3 * (3 * (B + 1)) ^ 9) = 3 * (9 ^ 9 * (3 * (B + 1)) ^ 9) := by ring
        _ ≤ 3 * (10 ^ 9 * (3 * B) ^ 9) := Nat.mul_le_mul_left _ h1
        _ = (3 * 10 ^ 9) * (3 * B) ^ 9 := by ring
        _ ≤ (9 ^ 9 * 8) * (3 * B) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 9 ^ 9 * (8 * (3 * B) ^ 9) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by norm_num)
    calc 6144 * 3 ^ (B + 1) * (3 * (B + 1)) ^ 9 = 6144 * 3 ^ B * (3 * (3 * (B + 1)) ^ 9) := by
          ring
      _ ≤ 6144 * 3 ^ B * (8 * (3 * B) ^ 9) := Nat.mul_le_mul_left _ h3
      _ = 8 * (6144 * 3 ^ B * (3 * B) ^ 9) := by ring
      _ ≤ 8 * (343 * 8 ^ B) := Nat.mul_le_mul_left _ ih
      _ = 343 * 8 ^ (B + 1) := by ring

/-! ## The proof -/

/-- The case `b₁, b₂ ≥ 1` with `x₁ ≤ x₂`, where `x₁ = 3 ^ a₂ * w₂` and `x₂ = 3 ^ a₁ * w₁`. -/
theorem core {a₁ b₁ a₂ b₂ u₁ w₁ u₂ w₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (h1 : 8 ^ b₁ * u₁ = 3 ^ a₂ * w₂ + 1) (h2 : 9 ^ b₁ * u₁ = 4 ^ a₁ * w₁ + 1)
    (h3 : 8 ^ b₂ * u₂ = 3 ^ a₁ * w₁ + 1) (h4 : 9 ^ b₂ * u₂ = 4 ^ a₂ * w₂ + 1)
    (hx : 3 ^ a₂ * w₂ ≤ 3 ^ a₁ * w₁) : False := by
  -- Facts about the powers.
  have p8b₁ : 8 ≤ 8 ^ b₁ := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ b₁ := Nat.pow_le_pow_right (by norm_num) hb₁
  have p8b₂ : 8 ≤ 8 ^ b₂ := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ b₂ := Nat.pow_le_pow_right (by norm_num) hb₂
  have h89₁ : 8 ^ b₁ < 9 ^ b₁ := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h89₂ : 8 ^ b₂ < 9 ^ b₂ := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3a₁ : 0 < 3 ^ a₁ := by positivity
  have h3a₂ : 0 < 3 ^ a₂ := by positivity
  have h34₁ : 3 ^ a₁ ≤ 4 ^ a₁ := Nat.pow_le_pow_left (by norm_num) a₁
  have h4a₁ : 0 < 4 ^ a₁ := by positivity
  -- The starts of the two runs.
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = 3 ^ a₂ * w₂ := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = 3 ^ a₁ * w₁ := ⟨_, rfl⟩
  rw [← hx₁] at h1 hx
  rw [← hx₂] at h3 hx
  have hu₁ : 0 < u₁ := by
    rcases Nat.eq_zero_or_pos u₁ with h | h
    · rw [h, Nat.mul_zero] at h1; omega
    · exact h
  have hu₂ : 0 < u₂ := by
    rcases Nat.eq_zero_or_pos u₂ with h | h
    · rw [h, Nat.mul_zero] at h3; omega
    · exact h
  have hx₁8 : 8 ^ b₁ ≤ x₁ + 1 := by rw [← h1]; exact Nat.le_mul_of_pos_right _ hu₁
  have hx₂8 : 8 ^ b₂ ≤ x₂ + 1 := by rw [← h3]; exact Nat.le_mul_of_pos_right _ hu₂
  have hx₁7 : 7 ≤ x₁ := by omega
  have hx₂7 : 7 ≤ x₂ := by omega
  -- The return identities.
  have R1 : 3 ^ a₁ * 9 ^ b₁ * (x₁ + 1) = 4 ^ a₁ * 8 ^ b₁ * x₂ + 3 ^ a₁ * 8 ^ b₁ := by
    calc 3 ^ a₁ * 9 ^ b₁ * (x₁ + 1) = 3 ^ a₁ * 9 ^ b₁ * (8 ^ b₁ * u₁) := by rw [h1]
      _ = 3 ^ a₁ * 8 ^ b₁ * (9 ^ b₁ * u₁) := by ring
      _ = 3 ^ a₁ * 8 ^ b₁ * (4 ^ a₁ * w₁ + 1) := by rw [h2]
      _ = 4 ^ a₁ * 8 ^ b₁ * (3 ^ a₁ * w₁) + 3 ^ a₁ * 8 ^ b₁ := by ring
      _ = 4 ^ a₁ * 8 ^ b₁ * x₂ + 3 ^ a₁ * 8 ^ b₁ := by rw [hx₂]
  have R2 : 3 ^ a₂ * 9 ^ b₂ * (x₂ + 1) = 4 ^ a₂ * 8 ^ b₂ * x₁ + 3 ^ a₂ * 8 ^ b₂ := by
    calc 3 ^ a₂ * 9 ^ b₂ * (x₂ + 1) = 3 ^ a₂ * 9 ^ b₂ * (8 ^ b₂ * u₂) := by rw [h3]
      _ = 3 ^ a₂ * 8 ^ b₂ * (9 ^ b₂ * u₂) := by ring
      _ = 3 ^ a₂ * 8 ^ b₂ * (4 ^ a₂ * w₂ + 1) := by rw [h4]
      _ = 4 ^ a₂ * 8 ^ b₂ * (3 ^ a₂ * w₂) + 3 ^ a₂ * 8 ^ b₂ := by ring
      _ = 4 ^ a₂ * 8 ^ b₂ * x₁ + 3 ^ a₂ * 8 ^ b₂ := by rw [hx₁]
  have hc₁ : 3 ^ a₁ * 8 ^ b₁ < 3 ^ a₁ * 9 ^ b₁ := Nat.mul_lt_mul_of_pos_left h89₁ h3a₁
  have hc₂ : 3 ^ a₂ * 8 ^ b₂ < 3 ^ a₂ * 9 ^ b₂ := Nat.mul_lt_mul_of_pos_left h89₂ h3a₂
  have hc₁0 : 0 < 3 ^ a₁ * 8 ^ b₁ := by positivity
  have hc₂0 : 0 < 3 ^ a₂ * 8 ^ b₂ := by positivity
  -- The exponent sums and the products of the returns.
  obtain ⟨A, hA⟩ : ∃ A, A = a₁ + a₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b₁ + b₂ := ⟨_, rfl⟩
  have hMP : 4 ^ a₁ * 8 ^ b₁ * (4 ^ a₂ * 8 ^ b₂) = 4 ^ A * 8 ^ B := by
    rw [hA, hB, pow_add, pow_add]; ring
  have hAQ : 3 ^ a₁ * 9 ^ b₁ * (3 ^ a₂ * 9 ^ b₂) = 3 ^ A * 9 ^ B := by
    rw [hA, hB, pow_add, pow_add]; ring
  have hPL : 4 ^ A * 8 ^ B = 2 ^ (2 * A + 3 * B) := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hQK : 3 ^ A * 9 ^ B = 3 ^ (A + 2 * B) := by
    rw [pow_add, pow_mul]; norm_num
  -- Bound on `x₁` from the second return, before the powers become plain numbers.
  have hsecond : 7 * (3 ^ A * 9 ^ b₂) < 8 * (4 ^ A * x₁) := by
    have hR : 3 ^ a₂ * 9 ^ b₂ * x₂ < 4 ^ a₂ * 8 ^ b₂ * x₁ := by
      rw [Nat.mul_add, Nat.mul_one] at R2; omega
    have h78 : 7 * 8 ^ b₂ ≤ 8 * x₂ := by omega
    have e1 : 7 * (3 ^ a₂ * 9 ^ b₂) * 8 ^ b₂ < 8 * (4 ^ a₂ * x₁) * 8 ^ b₂ := by
      calc 7 * (3 ^ a₂ * 9 ^ b₂) * 8 ^ b₂ = 3 ^ a₂ * 9 ^ b₂ * (7 * 8 ^ b₂) := by ring
        _ ≤ 3 ^ a₂ * 9 ^ b₂ * (8 * x₂) := Nat.mul_le_mul_left _ h78
        _ = 8 * (3 ^ a₂ * 9 ^ b₂ * x₂) := by ring
        _ < 8 * (4 ^ a₂ * 8 ^ b₂ * x₁) := by omega
        _ = 8 * (4 ^ a₂ * x₁) * 8 ^ b₂ := by ring
    have e2 := Nat.lt_of_mul_lt_mul_right e1
    calc 7 * (3 ^ A * 9 ^ b₂) = 3 ^ a₁ * (7 * (3 ^ a₂ * 9 ^ b₂)) := by rw [hA, pow_add]; ring
      _ ≤ 4 ^ a₁ * (7 * (3 ^ a₂ * 9 ^ b₂)) := Nat.mul_le_mul_right _ h34₁
      _ < 4 ^ a₁ * (8 * (4 ^ a₂ * x₁)) := Nat.mul_lt_mul_of_pos_left e2 h4a₁
      _ = 8 * (4 ^ A * x₁) := by rw [hA, pow_add]; ring
  have h9B : 9 ^ B = 9 ^ b₁ * 9 ^ b₂ := by rw [hB, pow_add]
  have h8B : 8 ^ (B + 1) ≤ 8 ^ b₁ * 8 ^ b₁ ∨ 9 ^ b₁ ≤ 3 ^ B := by
    rcases Nat.lt_or_ge B (2 * b₁) with h | h
    · left
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · right
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) h
  have h89B : 8 ^ B ≤ 9 ^ B := Nat.pow_le_pow_left (by norm_num) B
  have hgap : 3 ^ A * 9 ^ B < 4 ^ A * 8 ^ B →
      3 ^ A * 9 ^ B ≤ 4 * (A + 2 * B) ^ 9 * (4 ^ A * 8 ^ B - 3 ^ A * 9 ^ B) := by
    intro h
    rw [hPL, hQK] at h ⊢
    exact OneReturn.three_pow_le_of_logGap (by omega) h
  have hB2 : 2 ≤ B := by omega
  have hsmall : 49 ≤ B → 6144 * 3 ^ B * (3 * B) ^ 9 ≤ 343 * 8 ^ B := tail_le B
  have hfin : A ≤ B → B ≤ 48 → pairOk A B = true := fun h h' => pairOk_of_le h hB2 h'
  -- The survivor `(A, B) = (1, 2)`: `b₁ = b₂ = 1` and `a₁ + a₂ = 1`, closed by `omega`.
  have hsurv : A = 1 → B = 2 → False := by
    intro hA1 hB2'
    obtain ⟨rfl, rfl⟩ : b₁ = 1 ∧ b₂ = 1 := by omega
    rcases (by omega : a₁ = 0 ∧ a₂ = 1 ∨ a₁ = 1 ∧ a₂ = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at h1 h2 h3 h4 hx₁ hx₂
      omega
    · norm_num at h1 h2 h3 h4 hx₁ hx₂
      omega
  -- The two returns, bounded on both sides.
  rw [Nat.mul_add, Nat.mul_one] at R1 R2
  have f1 : 3 ^ a₁ * 9 ^ b₁ * x₁ < 4 ^ a₁ * 8 ^ b₁ * x₂ := by omega
  have f2 : 4 ^ a₁ * 8 ^ b₁ * x₂ < 3 ^ a₁ * 9 ^ b₁ * (x₁ + 1) := by rw [Nat.mul_add]; omega
  have f3 : 3 ^ a₂ * 9 ^ b₂ * x₂ < 4 ^ a₂ * 8 ^ b₂ * x₁ := by omega
  have f4 : 4 ^ a₂ * 8 ^ b₂ * x₁ < 3 ^ a₂ * 9 ^ b₂ * (x₂ + 1) := by rw [Nat.mul_add]; omega
  -- What the window gives, stated before the powers become plain numbers.
  have hAB_of : 49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B) → A ≤ B := le_of_window
  have hE_of : 49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B) →
      343 * 8 ^ B < 512 * 3 ^ B * (x₁ + 1) := by
    intro hW0
    have k1 : 343 * 8 ^ B * (3 ^ A * 9 ^ b₂) < 512 * 9 ^ b₁ * x₁ * (3 ^ A * 9 ^ b₂) := by
      calc 343 * 8 ^ B * (3 ^ A * 9 ^ b₂) = 49 * 8 ^ B * (7 * (3 ^ A * 9 ^ b₂)) := by ring
        _ < 49 * 8 ^ B * (8 * (4 ^ A * x₁)) :=
          Nat.mul_lt_mul_of_pos_left hsecond (by positivity)
        _ = 8 * x₁ * (49 * (4 ^ A * 8 ^ B)) := by ring
        _ < 8 * x₁ * (64 * (3 ^ A * 9 ^ B)) := Nat.mul_lt_mul_of_pos_left hW0 (by omega)
        _ = 512 * 9 ^ b₁ * x₁ * (3 ^ A * 9 ^ b₂) := by rw [h9B]; ring
    have hE1 := Nat.lt_of_mul_lt_mul_right k1
    rcases h8B with h | h
    · have hsq : 8 ^ (B + 1) ≤ (x₁ + 1) ^ 2 :=
        le_trans h (by rw [sq]; exact Nat.mul_le_mul hx₁8 hx₁8)
      have h8pos : 0 < 8 ^ B := by positivity
      have h93 : 9 ^ B = (3 ^ B) ^ 2 := by
        rw [← pow_mul, mul_comm B 2, pow_mul]; norm_num
      have hsq2 : (343 * 8 ^ B) ^ 2 < (512 * 3 ^ B * (x₁ + 1)) ^ 2 := by
        calc (343 * 8 ^ B) ^ 2 = 117649 * 8 ^ B * 8 ^ B := by ring
          _ < 2097152 * 9 ^ B * 8 ^ B := by
            refine Nat.mul_lt_mul_of_pos_right ?_ h8pos
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by norm_num) h8pos)
              (Nat.mul_le_mul_left _ h89B)
          _ = 262144 * (3 ^ B) ^ 2 * 8 ^ (B + 1) := by rw [h93]; ring
          _ ≤ 262144 * (3 ^ B) ^ 2 * (x₁ + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (512 * 3 ^ B * (x₁ + 1)) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq2
    · calc 343 * 8 ^ B < 512 * 9 ^ b₁ * x₁ := hE1
        _ ≤ 512 * 3 ^ B * x₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ ≤ 512 * 3 ^ B * (x₁ + 1) := Nat.mul_le_mul_left _ (by omega)
  have hfin' : A ≤ B → B ≤ 48 → 3 ^ A * 9 ^ B < 4 ^ A * 8 ^ B →
      49 * (4 ^ A * 8 ^ B) < 64 * (3 ^ A * 9 ^ B) → 343 * 8 ^ B < 512 * 3 ^ B * (x₁ + 1) →
      4 ^ A * 8 ^ B * x₁ ^ 2 < 3 ^ A * 9 ^ B * (x₁ + 1) ^ 2 → A = 1 ∧ B = 2 :=
    fun h h' c1 c2 c3 c4 => pairOk_spec (hfin h h') c1 c2 hx₁7 c3 c4
  -- From here on the powers are plain numbers.
  generalize 3 ^ a₁ * 9 ^ b₁ = A₁ at *
  generalize 4 ^ a₁ * 8 ^ b₁ = M₁ at *
  generalize 3 ^ a₂ * 9 ^ b₂ = A₂ at *
  generalize 4 ^ a₂ * 8 ^ b₂ = M₂ at *
  generalize 4 ^ A * 8 ^ B = P at *
  generalize 3 ^ A * 9 ^ B = Q at *
  -- The product of the two returns.
  have hQP : Q < P := by
    have g := mul_lt_mul'' f1 f3 (Nat.zero_le _) (Nat.zero_le _)
    have : Q * (x₁ * x₂) < P * (x₁ * x₂) := by
      calc Q * (x₁ * x₂) = A₁ * x₁ * (A₂ * x₂) := by rw [← hAQ]; ring
        _ < M₁ * x₂ * (M₂ * x₁) := g
        _ = P * (x₁ * x₂) := by rw [← hMP]; ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hsize : P * x₁ ^ 2 < Q * (x₁ + 1) ^ 2 := by
    have g := mul_lt_mul'' f2 f4 (Nat.zero_le _) (Nat.zero_le _)
    have hx' : (x₂ + 1) * x₁ ≤ (x₁ + 1) * x₂ := by
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm x₂ x₁]; omega
    have : P * x₁ ^ 2 * x₂ < Q * (x₁ + 1) ^ 2 * x₂ := by
      calc P * x₁ ^ 2 * x₂ = M₁ * x₂ * (M₂ * x₁) * x₁ := by rw [← hMP]; ring
        _ < A₁ * (x₁ + 1) * (A₂ * (x₂ + 1)) * x₁ := Nat.mul_lt_mul_of_pos_right g (by omega)
        _ = Q * (x₁ + 1) * ((x₂ + 1) * x₁) := by rw [← hAQ]; ring
        _ ≤ Q * (x₁ + 1) * ((x₁ + 1) * x₂) := Nat.mul_le_mul_left _ hx'
        _ = Q * (x₁ + 1) ^ 2 * x₂ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  -- The window.
  have hW : 49 * P < 64 * Q := by
    have h7 : 49 * (x₁ + 1) ^ 2 ≤ 64 * x₁ ^ 2 := by nlinarith
    have : 49 * P * x₁ ^ 2 < 64 * Q * x₁ ^ 2 := by
      calc 49 * P * x₁ ^ 2 = 49 * (P * x₁ ^ 2) := by ring
        _ < 49 * (Q * (x₁ + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hsize (by norm_num)
        _ = Q * (49 * (x₁ + 1) ^ 2) := by ring
        _ ≤ Q * (64 * x₁ ^ 2) := Nat.mul_le_mul_left _ h7
        _ = 64 * Q * x₁ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hAB := hAB_of hW
  have hE := hE_of hW
  -- The gap bound: `x₁ < 12 * K ^ 9`.
  have hg := hgap hQP
  have hsub : (P - Q) * x₁ < 3 * Q := by
    have s1 : P * x₁ ^ 2 < Q * x₁ ^ 2 + (2 * (Q * x₁) + Q) := by
      calc P * x₁ ^ 2 < Q * (x₁ + 1) ^ 2 := hsize
        _ = Q * x₁ ^ 2 + (2 * (Q * x₁) + Q) := by ring
    have s2 : Q ≤ Q * x₁ := Nat.le_mul_of_pos_right _ (by omega)
    have s3 : (P - Q) * x₁ ^ 2 < 3 * (Q * x₁) := by rw [Nat.sub_mul]; omega
    have : (P - Q) * x₁ * x₁ < 3 * Q * x₁ := by
      calc (P - Q) * x₁ * x₁ = (P - Q) * x₁ ^ 2 := by ring
        _ < 3 * (Q * x₁) := s3
        _ = 3 * Q * x₁ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hx12 : x₁ < 12 * (A + 2 * B) ^ 9 := by
    have : (P - Q) * x₁ < (P - Q) * (12 * (A + 2 * B) ^ 9) := by
      calc (P - Q) * x₁ < 3 * Q := hsub
        _ ≤ 3 * (4 * (A + 2 * B) ^ 9 * (P - Q)) := Nat.mul_le_mul_left _ hg
        _ = (P - Q) * (12 * (A + 2 * B) ^ 9) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hK9 : (A + 2 * B) ^ 9 ≤ (3 * B) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have hx12' : x₁ + 1 ≤ 12 * (3 * B) ^ 9 := by omega
  -- The tail, and the finite check.
  by_cases hB49 : 49 ≤ B
  · have := hsmall hB49
    have : 512 * 3 ^ B * (x₁ + 1) ≤ 6144 * 3 ^ B * (3 * B) ^ 9 := by
      calc 512 * 3 ^ B * (x₁ + 1) ≤ 512 * 3 ^ B * (12 * (3 * B) ^ 9) :=
            Nat.mul_le_mul_left _ hx12'
        _ = 6144 * 3 ^ B * (3 * B) ^ 9 := by ring
    omega
  · obtain ⟨hA1, hB2'⟩ := hfin' hAB (by omega) hQP hW hE hsize
    exact hsurv hA1 hB2'

end TwoReturn

open TwoReturn in
/-- The partial map `H` of Yolcu, Aaronson and Heule has no cycle made of two runs of each of its
two steps: for `b₁ ≥ 1` the system below has no solution in natural numbers. For `b₂ = 0` it is
`no_one_return_cycle`. -/
theorem no_two_return_cycle (a₁ b₁ a₂ b₂ u₁ w₁ u₂ w₂ : Nat) (hb : 1 ≤ b₁) :
    ¬ (8 ^ b₁ * u₁ = 3 ^ a₂ * w₂ + 1 ∧ 9 ^ b₁ * u₁ = 4 ^ a₁ * w₁ + 1 ∧
       8 ^ b₂ * u₂ = 3 ^ a₁ * w₁ + 1 ∧ 9 ^ b₂ * u₂ = 4 ^ a₂ * w₂ + 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  rcases Nat.eq_zero_or_pos b₂ with hb₂ | hb₂
  · -- `b₂ = 0`: `3 ^ a₁ * w₁ = 4 ^ a₂ * w₂`, so `w₁ = 4 ^ a₂ * t` and `w₂ = 3 ^ a₁ * t`.
    subst hb₂
    rw [pow_zero, Nat.one_mul] at h3 h4
    have he : 3 ^ a₁ * w₁ = 4 ^ a₂ * w₂ := by omega
    have hcop : Nat.Coprime (4 ^ a₂) (3 ^ a₁) := Nat.Coprime.pow a₂ a₁ (by norm_num)
    have hdvd : 4 ^ a₂ ∣ 3 ^ a₁ * w₁ := ⟨w₂, he⟩
    obtain ⟨t, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hw₂ : w₂ = 3 ^ a₁ * t := by
      have h4pos : 0 < 4 ^ a₂ := by positivity
      apply Nat.eq_of_mul_eq_mul_left h4pos
      rw [← he]; ring
    subst hw₂
    refine no_one_return_cycle (a₁ + a₂) b₁ u₁ t hb ⟨?_, ?_⟩
    · rw [h1, pow_add]; ring
    · rw [h2, pow_add]; ring
  · rcases le_total (3 ^ a₂ * w₂) (3 ^ a₁ * w₁) with hx | hx
    · exact core hb hb₂ h1 h2 h3 h4 hx
    · exact core hb₂ hb h3 h4 h1 h2 hx

end Collatz
