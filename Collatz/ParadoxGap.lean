/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.LogGap
public import Collatz.Paradox

/-!
# Paradoxical sequences and the gap between powers of 2 and 3

A paradoxical sequence has `3 ^ q < 2 ^ j` and still does not end below its start. That takes
help from the `+ 1` of the odd steps, which is worth at most a factor `1 + 1 / (3 * x)` per odd
step at `x`. So a lower bound on the gap `j * log 2 - q * log 3` bounds the least term of a
paradoxical sequence from above, exactly as it does for a cycle, which is the special case of a
sequence that ends where it starts (`Collatz/LogGap.lean`). The inequality behind it, that the
gap is at most `q / (3 * h)` for the harmonic mean `h` of the odd terms, is in Rozier and
Terracol (their Theorem 4.2 and Corollary 4.3); here it is combined with a lower bound on the
gap, which enters as the hypothesis `LogGap c μ`.

* `isParadoxical_min_le_of_logGap`: under `LogGap c μ`, a paradoxical sequence of length `j` has
  a term that is at most `j ^ (μ + 1) / (3 * c)` among its first `j`.
* `exists_shortIter_lt_of_logGap`: so a number `n` with `3 ^ q < 2 ^ j` and
  `j ^ (μ + 1) < 3 * c * n` falls below itself within `j` shortcut steps. In the words of the
  literature: its stopping time equals its coefficient stopping time.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

/-- The two facts about a paradoxical sequence that the bound starts from: it has an odd step,
and `2 ^ j * m ^ q ≤ (3 * m + 1) ^ q` whenever its first `j` terms are all at least `m`. -/
theorem paradoxical_inequalities {n j m : Nat} (hn : 0 < n)
    (hlt : 3 ^ oddCount n j < 2 ^ j) (hle : n ≤ iterate n j)
    (hm : ∀ i, i < j → m ≤ iterate n i) :
    1 ≤ oddCount n j ∧ 2 ^ j * m ^ oddCount n j ≤ (3 * m + 1) ^ oddCount n j := by
  have hup := two_pow_mul_iterate_le m j n hm
  generalize oddCount n j = q at hlt hup ⊢
  have h2 : 2 ^ j * m ^ q ≤ (3 * m + 1) ^ q := by
    have h3 : 2 ^ j * m ^ q * n ≤ (3 * m + 1) ^ q * n :=
      calc 2 ^ j * m ^ q * n = 2 ^ j * n * m ^ q := by ring
        _ ≤ 2 ^ j * iterate n j * m ^ q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
        _ ≤ (3 * m + 1) ^ q * n := hup
    exact Nat.le_of_mul_le_mul_right h3 hn
  refine ⟨?_, h2⟩
  by_contra h0
  have hq0 : q = 0 := by omega
  subst hq0
  have h3 : 2 ^ j ≤ 1 := by simpa using h2
  have h4 : 1 < 2 ^ j := by simpa using hlt
  omega

/-- Under `LogGap c μ`, a paradoxical sequence of length `j` has, among its first `j` terms, one
that is at most `j ^ (μ + 1) / (3 * c)`. -/
theorem min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hn : 0 < n) (hlt : 3 ^ oddCount n j < 2 ^ j) (hle : n ≤ iterate n j) :
    ∃ i, i < j ∧ (iterate n i : ℝ) ≤ (j : ℝ) ^ (μ + 1) / (3 * c) := by
  by_contra hcon
  have hall : ∀ i, i < j → (j : ℝ) ^ (μ + 1) / (3 * c) < iterate n i :=
    fun i hi => lt_of_not_ge (fun hle' => hcon ⟨i, hi, hle'⟩)
  generalize hM : (j : ℝ) ^ (μ + 1) / (3 * c) = M at hall
  have hM0 : 0 ≤ M := by
    rw [← hM]
    positivity
  -- Each of the first `j` terms is at least `m`, the first whole number above `M`.
  have hmM : M < (⌊M⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one M
  have hm_le : ∀ i, i < j → ⌊M⌋₊ + 1 ≤ iterate n i := by
    intro i hi
    have h1 : ⌊M⌋₊ < iterate n i := (Nat.floor_lt hM0).mpr (hall i hi)
    omega
  generalize ⌊M⌋₊ + 1 = m at hmM hm_le
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have h1 : M < 0 := by simpa using hmM
      linarith
    · exact h0
  obtain ⟨hK, h2⟩ := paradoxical_inequalities hn hlt hle hm_le
  have hKj := CollatzDescent.oddCount_le n j
  generalize oddCount n j = K at hK hlt h2 hKj
  have hgap := h K j hK hlt
  have hup := log_gap_le_of_pow_le hm0 h2
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hKμ : (0 : ℝ) < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hKpos μ
  have h4 : c / (K : ℝ) ^ μ ≤ K / (3 * m) := le_trans hgap hup
  have h5 : 3 * c * m ≤ (K : ℝ) ^ (μ + 1) := by
    rw [Real.rpow_add_one hKpos.ne']
    rw [div_le_div_iff₀ hKμ (by positivity)] at h4
    linarith
  have hKk : (K : ℝ) ≤ j := by exact_mod_cast hKj
  have h6 : (K : ℝ) ^ (μ + 1) ≤ (j : ℝ) ^ (μ + 1) :=
    Real.rpow_le_rpow hKpos.le hKk (by linarith)
  have h7 : (m : ℝ) ≤ M := by
    rw [← hM, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Under `LogGap c μ`, a number `n` whose first `j` shortcut steps have `3 ^ q < 2 ^ j`, with
`j ^ (μ + 1) < 3 * c * n`, falls below itself within those `j` steps. -/
theorem exists_iterate_lt_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hn : 0 < n) (hlt : 3 ^ oddCount n j < 2 ^ j)
    (hsmall : (j : ℝ) ^ (μ + 1) < 3 * c * n) : ∃ i, i ≤ j ∧ iterate n i < n := by
  by_contra hcon
  have hall : ∀ i, i ≤ j → n ≤ iterate n i := fun i hi => by
    by_contra h1
    exact hcon ⟨i, hi, by omega⟩
  obtain ⟨i, hi, hle⟩ := min_le_of_logGap hc hμ h hn hlt (hall j (Nat.le_refl j))
  have h1 : (n : ℝ) ≤ iterate n i := by exact_mod_cast hall i (Nat.le_of_lt hi)
  have h2 : (j : ℝ) ^ (μ + 1) / (3 * c) < n := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-! ## The statements of `Challenge/Analytic.lean` -/

/-- Under `LogGap c μ`, a paradoxical sequence of length `j` has, among its first `j` terms, one
that is at most `j ^ (μ + 1) / (3 * c)`. -/
theorem isParadoxical_min_le_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ (shortIter i n : ℝ) ≤ (j : ℝ) ^ (μ + 1) / (3 * c) := by
  obtain ⟨h2, hlt, hle⟩ := (isParadoxical_iff n j).mp hp
  obtain ⟨i, hi, hb⟩ := min_le_of_logGap hc hμ h (by omega) hlt hle
  exact ⟨i, hi, by rw [shortIter_eq_iterate]; exact hb⟩

/-- Under `LogGap c μ`, a number `n` whose first `j` shortcut steps have `3 ^ q < 2 ^ j`, with
`j ^ (μ + 1) < 3 * c * n`, falls below itself within those `j` steps. -/
theorem exists_shortIter_lt_of_logGap {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j) (hsmall : (j : ℝ) ^ (μ + 1) < 3 * c * n) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have h1 : (0 : ℝ) ≤ (j : ℝ) ^ (μ + 1) := by positivity
      simp at hsmall
      linarith
    · exact h0
  rw [shortOdd_eq_oddCount] at hlt
  obtain ⟨i, hi, hb⟩ := exists_iterate_lt_of_logGap hc hμ h hn hlt hsmall
  exact ⟨i, hi, by rw [shortIter_eq_iterate]; exact hb⟩

end Collatz
