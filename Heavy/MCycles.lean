/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.LogGapNine
public import CollatzMCycles.Le91
public import CollatzMCycles.Trivial
public import Collatz.LogGap
public import Collatz.Bridge
public import Collatz.ParadoxGap

/-!
# The gap bound in this repository's terms, and what the vendored m-cycle development gives

* The exponent-9 bound of EvanOman/collatz-lean (`Heavy/LogGapNine.lean`) gives the gap
  hypothesis of `Collatz/LogGap.lean` as `logGap_nine`, and with the rational constant `1/4` as
  `logGap_quarter_nine`. So every cycle of length `k` contains a number at most `4 * k ^ 10 / 3`
  (`cycle_min_le_poly`), and the bounds on paradoxical sequences of `Collatz/ParadoxGap.lean`
  hold without hypothesis (`isParadoxical_min_le_poly`, `exists_shortIter_lt_poly`).
* The weaker bound with exponent 48 and constant `2 ^ (-3583)` that this repository proved
  before, from the Padé estimate `CollatzMCycles.Diophantine.measure_bound` of
  hamsade-google/collatz-mcycles-lean, is kept as two library lemmas, `logGap_pade` and
  `linearForm_lower_bound`, now derived from the new bound; `Heavy/Circuits.lean` uses it.
* The main theorem of hamsade-google/collatz-mcycles-lean excludes cycles of the shortcut map with
  at most 91 local minima, given the computer search up to `2 ^ 71` as a hypothesis
  (`not_isMCycle_of_le_91`). The definitions `shortcut` and `IsMCycle` below are the ones it uses
  (`collatzShortcut`, `IsMCycle`, which follow Google DeepMind's `formal-conjectures`), restated
  so that the statement can be read in `Challenge/Heavy.lean` without the vendored library.

This file is in the `Heavy` library because the vendored files import all of Mathlib.
-/

@[expose] public section

namespace Collatz

/-- The weaker gap bound with exponent 48: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `2 ^ (-3583) / K ^ 48`. The Padé estimate of the vendored
`CollatzMCycles` library gives this bound; here it follows from `logGap_nine`
(`logGap_pade_of_nine`). The kernel computations for circuits and near-cycles are sized for it. -/
theorem logGap_pade : LogGap ((1 / 2) ^ 3583) 48 := logGap_pade_of_nine

/-- For `K > 0` and `3 ^ K < 2 ^ L`: `L log 2 − K log 3 ≥ 2⁻³⁵⁸³ / K ^ 48`, from `logGap_pade`. -/
theorem linearForm_lower_bound (K L : ℕ) (hK : 0 < K) (h : 3 ^ K < 2 ^ L) :
    (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ L * Real.log 2 - K * Real.log 3 := by
  have h48 := logGap_pade K L hK h
  rwa [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h48

/-- The bound of the gap theorems with the constants of `logGap_quarter_nine`, as an inequality
of whole numbers. -/
theorem three_mul_le_of_le_rpow_div {x j : ℕ}
    (h : (x : ℝ) ≤ (j : ℝ) ^ ((9 : ℝ) + 1) / (3 * (1 / 4))) :
    3 * x ≤ 4 * j ^ 10 := by
  have h10 : (j : ℝ) ^ ((9 : ℝ) + 1) = (j : ℝ) ^ (10 : ℕ) := by
    rw [show (9 : ℝ) + 1 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h10, le_div_iff₀ (by norm_num)] at h
  have h2 : (3 : ℝ) * (x : ℝ) ≤ 4 * (j : ℝ) ^ 10 := by linarith
  exact_mod_cast h2

/-- Every cycle of length `k` contains a number that is at most `4 * k ^ 10 / 3`. No
hypothesis. -/
theorem cycle_min_le_poly {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, 3 * iter j n ≤ 4 * k ^ 10 := by
  obtain ⟨j, hj⟩ :=
    cycle_min_le_of_logGap (by norm_num) (by norm_num) logGap_quarter_nine hn hk hcyc
  exact ⟨j, three_mul_le_of_le_rpow_div hj⟩

/-- The shortcut map: an even number is halved, an odd number `n` goes to `(3 * n + 1) / 2`. It
is the same map as `shortStep` of `Challenge.lean` (the library proves `shortcut = shortStep`);
it is written with `Even` here, as in the library that `not_isMCycle_of_le_91` comes from. -/
def shortcut (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- `n` lies on a cycle of the shortcut map that has exactly `m` local minima: `n` is positive,
returns to itself after some `p > 0` shortcut steps without repeating a value on the way, and
exactly `m` of the `p` values on the cycle are smaller than both their predecessor and their
successor. -/
def IsMCycle (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p > 0, shortcut^[p] n = n ∧
    ((List.range p).map (shortcut^[·] n)).Nodup ∧
    ((Finset.range p).filter fun i =>
      shortcut^[i + 1] n < shortcut^[i] n ∧
      shortcut^[i + 1] n < shortcut^[i + 2] n).card = m

theorem shortcut_eq_collatzShortcut : shortcut = collatzShortcut := rfl

theorem isMCycle_iff (m n : ℕ) : IsMCycle m n ↔ _root_.IsMCycle m n := Iff.rfl

/-- The known cycle `1 → 2 → 1` of the shortcut map is a cycle with one local minimum, so
`IsMCycle` is not an empty notion. -/
theorem isMCycle_one_one : IsMCycle 1 1 := (isMCycle_iff 1 1).mpr _root_.isMCycle_one_one

/-- **Conditional on the computer search up to `2 ^ 71`.** If every positive number up to
`2 ^ 71` reaches 1, then no number above 2 lies on a cycle of the shortcut map with 91 or fewer
local minima. -/
theorem not_isMCycle_of_le_91 (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ReachesOne k) (m n : ℕ)
    (hm : m ≤ 91) (hn : 2 < n) : ¬ IsMCycle m n := by
  have hstep : collatzStep = step := fcStep_eq_step
  have hB' : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ∃ s, collatzStep^[s] k = 1 := by
    intro k hk hle
    obtain ⟨s, hs⟩ := hB k hk hle
    exact ⟨s, by rw [hstep, ← iter_eq_iterate]; exact hs⟩
  exact fun h => CollatzMCycles.not_isMCycle_of_le_91_of_barina hB' m n hm hn ((isMCycle_iff m n).mp h)

/-! ## Paradoxical sequences, with the gap supplied by `logGap_quarter_nine` -/

/-- The shortcut map of this file is the one of `Challenge.lean`. -/
theorem shortcut_eq_shortStep : shortcut = shortStep := by
  funext n
  by_cases h : n % 2 = 0 <;> simp [shortcut, shortStep, Nat.even_iff, h]

/-- A paradoxical sequence of length `j` has, among its first `j` terms, one that is at most
`4 * j ^ 10 / 3`. -/
theorem isParadoxical_min_le_poly {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ 3 * shortIter i n ≤ 4 * j ^ 10 := by
  obtain ⟨i, hi, hb⟩ :=
    isParadoxical_min_le_of_logGap (by norm_num) (by norm_num) logGap_quarter_nine hp
  exact ⟨i, hi, three_mul_le_of_le_rpow_div hb⟩

/-- If the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j` and `4 * j ^ 10 < 3 * n`, then
`n` falls below itself within those `j` steps. -/
theorem exists_shortIter_lt_poly {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hsmall : 4 * j ^ 10 < 3 * n) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  refine exists_shortIter_lt_of_logGap (by norm_num) (by norm_num) logGap_quarter_nine hlt ?_
  have h10 : (j : ℝ) ^ ((9 : ℝ) + 1) = (j : ℝ) ^ (10 : ℕ) := by
    rw [show (9 : ℝ) + 1 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h10]
  have h1 : 4 * (j : ℝ) ^ 10 < 3 * (n : ℝ) := by exact_mod_cast hsmall
  linarith

end Collatz
