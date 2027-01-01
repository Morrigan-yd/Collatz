/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Basic
public import Collatz.ParadoxFinite

/-!
# Parity patterns with at most half of their terms odd

An odd step of the shortcut map at most doubles a number (`(3 * n + 1) / 2 ≤ 2 * n`), and an even
step halves it. So after `j` steps with `q` odd ones a number has been multiplied by at most
`2 ^ q / 2 ^ (j - q)`, and since the result is at least 1, the start is at least `2 ^ (j - 2 * q)`
(`two_pow_le_four_pow_shortOdd_mul`). The number `2 ^ k` attains this: it falls to 1 in `k`
halvings and then alternates between 1 and 2 (`shortOdd_two_pow`). Together these are Lemma 2.4
of O. Rozier, *The 3x+1 problem: a lower bound hypothesis* (2017): for `2 * q ≤ j`, the least
`n ≤ 2 ^ j` whose first `j` terms have exactly `q` odd ones is `2 ^ (j - 2 * q)`.

Core Lean only: the statements contain `^`, and the comparator needs them elaborated as in
`Challenge.lean`, which imports nothing.
-/

@[expose] public section

namespace Collatz

theorem shortIter_succ (j n : Nat) : shortIter (j + 1) n = shortIter j (shortStep n) := rfl

theorem shortOdd_succ (j n : Nat) :
    shortOdd (j + 1) n = (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n) := rfl

theorem shortStep_pos {n : Nat} (hn : 0 < n) : 0 < shortStep n := by
  unfold shortStep
  split <;> omega

theorem shortIter_pos {n : Nat} (hn : 0 < n) (j : Nat) : 0 < shortIter j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (shortStep_pos hn)

/-- After `j` shortcut steps with `q` odd ones, a number has been multiplied by at most
`4 ^ q / 2 ^ j`. -/
theorem two_pow_mul_shortIter_le (j n : Nat) :
    2 ^ j * shortIter j n ≤ 4 ^ shortOdd j n * n := by
  induction j generalizing n with
  | zero => simp [shortIter, shortOdd]
  | succ j ih =>
    rw [shortIter_succ, shortOdd_succ, Nat.pow_succ]
    have h := ih (shortStep n)
    generalize shortIter j (shortStep n) = X at h ⊢
    generalize shortOdd j (shortStep n) = q at h ⊢
    by_cases he : n % 2 = 0
    · have hs : 2 * shortStep n = n := by
        simp only [shortStep, ite_eq_left he]
        omega
      rw [ite_eq_left he, Nat.zero_add]
      calc 2 ^ j * 2 * X = 2 * (2 ^ j * X) := by
            rw [Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
        _ ≤ 2 * (4 ^ q * shortStep n) := Nat.mul_le_mul_left 2 h
        _ = 4 ^ q * (2 * shortStep n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (4 ^ q), Nat.mul_assoc]
        _ = 4 ^ q * n := by rw [hs]
    · have hs : 2 * shortStep n = 3 * n + 1 := by
        simp only [shortStep, ite_eq_right he]
        omega
      have hn : 1 ≤ n := by omega
      rw [ite_eq_right he, Nat.add_comm 1 q, Nat.pow_succ]
      calc 2 ^ j * 2 * X = 2 * (2 ^ j * X) := by
            rw [Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
        _ ≤ 2 * (4 ^ q * shortStep n) := Nat.mul_le_mul_left 2 h
        _ = 4 ^ q * (2 * shortStep n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (4 ^ q), Nat.mul_assoc]
        _ = 4 ^ q * (3 * n + 1) := by rw [hs]
        _ ≤ 4 ^ q * (4 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 ^ q * 4 * n := by rw [Nat.mul_assoc]

/-- Rozier (2017), Lemma 2.4, the lower bound: if `q` of the first `j` shortcut terms of a
positive number `n` are odd, then `2 ^ j ≤ 4 ^ q * n`. For `2 * q ≤ j` this is
`n ≥ 2 ^ (j - 2 * q)`. -/
theorem two_pow_le_four_pow_shortOdd_mul (n j : Nat) (hn : 0 < n) :
    2 ^ j ≤ 4 ^ shortOdd j n * n := by
  have h1 := two_pow_mul_shortIter_le j n
  have h2 := shortIter_pos hn j
  calc 2 ^ j = 2 ^ j * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ j * shortIter j n := Nat.mul_le_mul_left _ h2
    _ ≤ 4 ^ shortOdd j n * n := h1

/-- From 1 the shortcut trajectory alternates between 1 and 2, so `q` of its first `2 * q` terms
are odd. -/
theorem shortOdd_two_mul_one (q : Nat) : shortOdd (2 * q) 1 = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have e : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
    rw [e, shortOdd_succ, shortOdd_succ]
    have h1 : shortStep 1 = 2 := rfl
    have h2 : shortStep 2 = 1 := rfl
    rw [h1, h2, ih]
    show 1 + (0 + q) = q + 1
    omega

/-- The first `k` shortcut steps from `2 ^ k * d` are halvings, back to `d`. -/
theorem shortOdd_two_pow_mul (k r d : Nat) :
    shortOdd (k + r) (2 ^ k * d) = shortOdd r d := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    have e : k + 1 + r = k + r + 1 := by omega
    have h2 : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have he : 2 * (2 ^ k * d) % 2 = 0 := Nat.mul_mod_right 2 _
    have hs : shortStep (2 * (2 ^ k * d)) = 2 ^ k * d := by
      simp only [shortStep, ite_eq_left he]
      omega
    rw [e, h2, shortOdd_succ, ite_eq_left he, hs, ih, Nat.zero_add]

/-- Rozier (2017), Lemma 2.4, attainment: the first `k + 2 * q` shortcut terms of `2 ^ k` have
exactly `q` odd ones. -/
theorem shortOdd_two_pow (k q : Nat) : shortOdd (k + 2 * q) (2 ^ k) = q := by
  have h := shortOdd_two_pow_mul k (2 * q) 1
  rw [Nat.mul_one] at h
  rw [h, shortOdd_two_mul_one]

end Collatz
