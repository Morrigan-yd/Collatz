/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.LowerBound

/-!
# Parity patterns with every term odd

If the first `j` shortcut terms of `n` are all odd, then `n + 1` is divisible by `2 ^ j`: each
odd step sends `n + 1` to `3 * (n + 1) / 2`. So `n ≥ 2 ^ j - 1`, and the least such `n` is
`2 ^ j - 1`, as Rozier notes (2017, Section 2.2: `I₀(j, j) = {2 ^ j - 1}`). This is the one
pattern of each length with ratio `q / j = 1`, where the entropy is 0 and Rozier's bound is
`j ^ (-C) * 2 ^ j`; it holds there with `C = 1` (`entropyBound_one_of_shortOdd_eq`), for every
pair other than `n = j = 1`. Rozier (2023, Section 1) lists this case and the case `2 * q ≤ j`
as the ones where the hypothesis is known to hold.
-/

@[expose] public section

namespace Collatz

/-- If the first `j` shortcut terms of `n` are all odd, `2 ^ j` divides `n + 1`. -/
theorem two_pow_dvd_of_shortOdd_eq : ∀ j n, shortOdd j n = j → 2 ^ j ∣ n + 1
  | 0, n, _ => by simp
  | j + 1, n, h => by
    rw [shortOdd_succ] at h
    have hle := shortOdd_le j (shortStep n)
    have hodd : ¬ n % 2 = 0 := by
      intro he
      rw [ite_eq_left he] at h
      omega
    rw [ite_eq_right hodd] at h
    have ih := two_pow_dvd_of_shortOdd_eq j (shortStep n) (by omega)
    have hs : 2 * (shortStep n + 1) = 3 * (n + 1) := by
      simp only [shortStep, ite_eq_right hodd]
      omega
    have h3 : 2 ^ (j + 1) ∣ 3 * (n + 1) := by
      rw [← hs, pow_succ, mul_comm (2 ^ j) 2]
      exact Nat.mul_dvd_mul_left 2 ih
    exact (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3

/-- `two_pow_le_add_one_of_shortOdd_eq`, with `^` read through Mathlib. -/
theorem two_pow_le_add_one_of_shortOdd_eq' (n j : ℕ) (h : shortOdd j n = j) : 2 ^ j ≤ n + 1 :=
  Nat.le_of_dvd (by omega) (two_pow_dvd_of_shortOdd_eq j n h)

/-- If the first `j` shortcut terms of `n` are all odd, then `n ≥ 2 ^ j - 1`. The power is written
out with its instance, as in `Collatz/Paradox.lean`: this is what `^` means in `Challenge.lean`,
which imports nothing. -/
theorem two_pow_le_add_one_of_shortOdd_eq (n j : Nat) (h : shortOdd j n = j) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 j ≤ n + 1 :=
  two_pow_le_add_one_of_shortOdd_eq' n j h

/-- Rozier's bound holds with `C = 1` on the patterns with every term odd. -/
theorem entropyBound_one_of_shortOdd_eq (n j : Nat) (hj : 0 < j)
    (h1 : ¬ (n = 1 ∧ j = 1)) (h : shortOdd j n = j) : EntropyBound 1 n j := by
  unfold EntropyBound
  have h2 := two_pow_le_add_one_of_shortOdd_eq' n j h
  rw [h, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  apply Nat.mul_le_mul_right
  -- `2 ^ j ≤ n * j`: from `n ≥ 2 ^ j - 1`, and `n ≥ 2` when `j = 1`.
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj1 : j = 1 := by omega
    subst hj1
    show 2 ≤ n * 1
    omega
  · have h4 : 2 ≤ 2 ^ j :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 * n ≤ n * j := by
      rw [Nat.mul_comm 2 n]
      exact Nat.mul_le_mul_left n hj2
    generalize 2 ^ j = X at h2 h4 ⊢
    omega

end Collatz
