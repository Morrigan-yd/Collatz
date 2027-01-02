/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Defs

/-!
# The remainder of a shortcut trajectory, and a bound on paradoxical starts

After `j` shortcut steps from `n`, `q` of them from odd numbers, Rozier and Terracol write
`T^j(n) = 3 ^ q * n / 2 ^ j + E_j(n)`, and their Theorem 2.4 bounds the remainder:
`(3 ^ q - 2 ^ q) / 2 ^ j ≤ E_j(n) ≤ (3 ^ q - 2 ^ q) / 2 ^ q`. `shortIter_remainder_bounds` is
that theorem with the denominators cleared and without subtraction. Their proof orders the parity
vectors; the one here is an induction on `j` that takes off the first step.

The upper bound gives `isParadoxical_lt_three_pow`: a paradoxical sequence of `j` steps starts
below `3 ^ j`, so there are only finitely many of each length.

Core Lean only. The statements have powers at the top level, and `Challenge.lean` reads them with
the power of Lean's core library; a file that imports Mathlib would read them differently, and
`lake comparator` would reject the match.
-/

@[expose] public section

namespace Collatz

/-- Among the first `j` terms at most `j` are odd. -/
theorem shortOdd_le : ∀ (j n : Nat), shortOdd j n ≤ j
  | 0, _ => Nat.le_refl 0
  | j + 1, n => by
    have ih := shortOdd_le j (shortStep n)
    show (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n) ≤ j + 1
    split <;> omega

/-- The lower bound of Rozier and Terracol's Theorem 2.4, without denominators. -/
theorem shortIter_remainder_lower : ∀ (j n : Nat),
    3 ^ shortOdd j n * n + 3 ^ shortOdd j n ≤ 2 ^ j * shortIter j n + 2 ^ shortOdd j n
  | 0, n => by simp [shortOdd, shortIter]
  | j + 1, n => by
    have ih := shortIter_remainder_lower j (shortStep n)
    show 3 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)) * n +
        3 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)) ≤
      2 ^ (j + 1) * shortIter j (shortStep n) +
        2 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n))
    generalize shortOdd j (shortStep n) = q at ih
    generalize hx : shortIter j (shortStep n) = x at ih
    have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by omega) q
    rw [Nat.pow_succ 2 j]
    by_cases hn : n % 2 = 0
    · have hs : shortStep n = n / 2 := by simp [shortStep, hn]
      rw [hs] at ih
      rw [ite_eq_left hn, Nat.zero_add]
      have h2 : n = 2 * (n / 2) := by omega
      generalize n / 2 = m at ih h2
      subst h2
      generalize 3 ^ q = A at ih h23
      generalize 2 ^ q = B at ih h23
      generalize 2 ^ j = C at ih
      grind
    · have hs : shortStep n = (3 * n + 1) / 2 := by simp [shortStep, hn]
      rw [hs] at ih
      rw [ite_eq_right hn]
      have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      generalize (3 * n + 1) / 2 = m at ih h2
      rw [Nat.add_comm 1 q, Nat.pow_succ, Nat.pow_succ]
      generalize 3 ^ q = A at ih h23
      generalize 2 ^ q = B at ih h23
      generalize 2 ^ j = C at ih
      have h3 : A * (2 * m) = A * (3 * n + 1) := by rw [h2]
      grind

/-- The upper bound of Rozier and Terracol's Theorem 2.4, without denominators. -/
theorem shortIter_remainder_upper : ∀ (j n : Nat),
    2 ^ shortOdd j n * (2 ^ j * shortIter j n + 2 ^ j) ≤
      3 ^ shortOdd j n * (2 ^ j + 2 ^ shortOdd j n * n)
  | 0, n => by simp [shortOdd, shortIter]; omega
  | j + 1, n => by
    have ih := shortIter_remainder_upper j (shortStep n)
    have hqj := shortOdd_le j (shortStep n)
    show 2 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)) *
        (2 ^ (j + 1) * shortIter j (shortStep n) + 2 ^ (j + 1)) ≤
      3 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)) *
        (2 ^ (j + 1) + 2 ^ ((if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)) * n)
    generalize shortOdd j (shortStep n) = q at ih hqj
    generalize shortIter j (shortStep n) = x at ih
    have hBC : 2 ^ q ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hqj
    rw [Nat.pow_succ 2 j]
    by_cases hn : n % 2 = 0
    · have hs : shortStep n = n / 2 := by simp [shortStep, hn]
      rw [hs] at ih
      rw [ite_eq_left hn, Nat.zero_add]
      have h2 : n = 2 * (n / 2) := by omega
      generalize n / 2 = m at ih h2
      subst h2
      generalize 3 ^ q = A at ih
      generalize 2 ^ q = B at ih hBC
      generalize 2 ^ j = C at ih hBC
      grind
    · have hs : shortStep n = (3 * n + 1) / 2 := by simp [shortStep, hn]
      rw [hs] at ih
      rw [ite_eq_right hn]
      have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      generalize (3 * n + 1) / 2 = m at ih h2
      rw [Nat.add_comm 1 q, Nat.pow_succ, Nat.pow_succ]
      generalize 3 ^ q = A at ih
      generalize 2 ^ q = B at ih hBC
      generalize 2 ^ j = C at ih hBC
      have h3 : A * B * (2 * m) = A * B * (3 * n + 1) := by rw [h2]
      have h4 : A * B ≤ A * C := Nat.mul_le_mul_left A hBC
      grind

/-- Rozier and Terracol, Theorem 2.4, with the denominators cleared. -/
theorem shortIter_remainder_bounds (n j : Nat) :
    3 ^ shortOdd j n * n + 3 ^ shortOdd j n ≤ 2 ^ j * shortIter j n + 2 ^ shortOdd j n ∧
    2 ^ shortOdd j n * (2 ^ j * shortIter j n + 2 ^ j) ≤
      3 ^ shortOdd j n * (2 ^ j + 2 ^ shortOdd j n * n) :=
  ⟨shortIter_remainder_lower j n, shortIter_remainder_upper j n⟩

/-- The start of a paradoxical sequence with `q` odd steps among its `j` satisfies
`2 ^ q * n < 2 ^ j * 3 ^ q`. -/
theorem isParadoxical_two_pow_mul_lt {n j : Nat} (h : IsParadoxical n j) :
    2 ^ shortOdd j n * n < 2 ^ j * 3 ^ shortOdd j n := by
  obtain ⟨hn, hlt, hle⟩ := h
  have hup := shortIter_remainder_upper j n
  generalize shortOdd j n = q at hup hlt ⊢
  generalize shortIter j n = x at hup hle
  have hB : 0 < 2 ^ q := Nat.two_pow_pos q
  generalize 3 ^ q = A at hup hlt ⊢
  generalize 2 ^ q = B at hup hB ⊢
  generalize 2 ^ j = C at hup hlt ⊢
  -- `C = A + D` with `D ≥ 1`
  obtain ⟨D, rfl⟩ : ∃ D, C = A + (D + 1) := ⟨C - A - 1, by omega⟩
  have h1 : B * n ≤ B * x := Nat.mul_le_mul_left B hle
  have h2 : B * n ≤ B * n * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 0 < B * (A + (D + 1)) := Nat.mul_pos hB (by omega)
  have h4 : B * n * (A + (D + 1)) ≤ B * x * (A + (D + 1)) :=
    Nat.mul_le_mul_right _ h1
  grind

/-- A paradoxical sequence of `j` steps starts below `3 ^ j`. -/
theorem isParadoxical_lt_three_pow (n j : Nat) (h : IsParadoxical n j) : n < 3 ^ j := by
  have hlt := isParadoxical_two_pow_mul_lt h
  have hqj := shortOdd_le j n
  generalize shortOdd j n = q at hlt hqj
  obtain ⟨d, rfl⟩ : ∃ d, j = q + d := ⟨j - q, by omega⟩
  rw [Nat.pow_add, Nat.mul_assoc] at hlt
  rw [Nat.pow_add]
  have hlt' : n < 2 ^ d * 3 ^ q := Nat.lt_of_mul_lt_mul_left hlt
  have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by omega) d
  calc n < 2 ^ d * 3 ^ q := hlt'
    _ ≤ 3 ^ d * 3 ^ q := Nat.mul_le_mul_right _ h23
    _ = 3 ^ q * 3 ^ d := Nat.mul_comm _ _

/-- The start of a paradoxical sequence with `q` odd steps among its `j` satisfies
`2 ^ q * n * (2 ^ j - 3 ^ q) ≤ 2 ^ j * (3 ^ q - 2 ^ q)`: the upper bound of Theorem 2.4 of Rozier
and Terracol with `n ≤ T^j(n)`. Formalized before, divided by `2 ^ q`, as
`paradoxical_start_upper_bound` of tomato414941/truth-mines (MIT, commit 37a1288; read in source,
not built or checked here). -/
theorem isParadoxical_mul_gap_le {n j : Nat} (h : IsParadoxical n j) :
    2 ^ shortOdd j n * n * (2 ^ j - 3 ^ shortOdd j n) ≤
      2 ^ j * (3 ^ shortOdd j n - 2 ^ shortOdd j n) := by
  obtain ⟨_, hlt, hle⟩ := h
  have hup := shortIter_remainder_upper j n
  have h23 : 2 ^ shortOdd j n ≤ 3 ^ shortOdd j n := Nat.pow_le_pow_left (by omega) _
  generalize shortOdd j n = q at hup hlt h23 ⊢
  generalize shortIter j n = x at hup hle
  generalize 3 ^ q = A at hup hlt h23 ⊢
  generalize 2 ^ q = B at hup h23 ⊢
  generalize 2 ^ j = C at hup hlt ⊢
  obtain ⟨D, rfl⟩ : ∃ D, C = A + D := ⟨C - A, by omega⟩
  obtain ⟨E, rfl⟩ : ∃ E, A = B + E := ⟨A - B, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have h1 : B * (B + E + D) * n ≤ B * (B + E + D) * x := Nat.mul_le_mul_left _ hle
  grind

end Collatz
