/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Bursts
public import Collatz.ParadoxGap

/-!
# Paradoxical sequences with few bursts, under the gap hypothesis

`isParadoxical_min_le_of_logGap` gives a paradoxical sequence of length `j` a term at most
`j ^ (μ + 1) / (3 * c)`; the bounds of `Collatz/Bursts.lean` turn it into bounds on the length
and on the start of a sequence with at most `R` bursts:

* `isParadoxical_length_of_logGap_of_shortBursts_le`:
  `2 ^ (j * 5 ^ R) ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ ((2 * R + 1) * 8 ^ R)`;
* `isParadoxical_start_of_logGap_of_shortBursts_le`:
  `(n + 1) ^ 5 ^ R ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ 8 ^ R`.
-/

@[expose] public section

namespace Collatz

/-- Under `LogGap c μ`, a paradoxical sequence of length `j` with at most `R` bursts has
`2 ^ (j * 5 ^ R) ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ ((2 * R + 1) * 8 ^ R)`. -/
theorem isParadoxical_length_of_logGap_of_shortBursts_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ) {n j R : ℕ} (hp : IsParadoxical n j) (hR : shortBursts j n ≤ R) :
    (2 : ℝ) ^ (j * 5 ^ R) ≤ ((j : ℝ) ^ (μ + 1) / (3 * c) + 1) ^ ((2 * R + 1) * 8 ^ R) := by
  obtain ⟨i, hi, hb⟩ := isParadoxical_min_le_of_logGap hc hμ h hp
  obtain ⟨hn2, -, hle⟩ := hp
  have hnat := Bursts.two_pow_le_of_shortBursts_le' (by omega) hle hR hi.le
  have hcast : (2 : ℝ) ^ (j * 5 ^ R) ≤ ((shortIter i n : ℝ) + 1) ^ ((2 * R + 1) * 8 ^ R) := by
    exact_mod_cast hnat
  exact hcast.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- Under `LogGap c μ`, a paradoxical sequence of length `j` with at most `R` bursts starts at
an `n` with `(n + 1) ^ 5 ^ R ≤ (j ^ (μ + 1) / (3 * c) + 1) ^ 8 ^ R`. -/
theorem isParadoxical_start_of_logGap_of_shortBursts_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : LogGap c μ) {n j R : ℕ} (hp : IsParadoxical n j) (hR : shortBursts j n ≤ R) :
    ((n : ℝ) + 1) ^ 5 ^ R ≤ ((j : ℝ) ^ (μ + 1) / (3 * c) + 1) ^ 8 ^ R := by
  obtain ⟨i, hi, hb⟩ := isParadoxical_min_le_of_logGap hc hμ h hp
  obtain ⟨-, -, hle⟩ := hp
  have hnat : (n + 1) ^ 5 ^ R ≤ (shortIter i n + 1) ^ 8 ^ R :=
    Bursts.growth_of_shortBursts_le (k := 0) hle hR hi.le (Nat.zero_le _)
  have hcast : ((n : ℝ) + 1) ^ 5 ^ R ≤ ((shortIter i n : ℝ) + 1) ^ 8 ^ R := by
    exact_mod_cast hnat
  exact hcast.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

end Collatz
