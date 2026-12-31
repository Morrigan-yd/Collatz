/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CollatzMCycles.Le91
public import CollatzMCycles.Trivial
public import Collatz.LogGap
public import Collatz.Bridge
public import Collatz.ParadoxGap

/-!
# What the vendored m-cycle development gives, in this repository's terms

`CollatzMCycles/` is a port of hamsade-google/collatz-mcycles-lean. Two of its results are
restated here.

* Its Padé estimate `CollatzMCycles.Diophantine.measure_bound` gives the gap hypothesis of
  `Collatz/LogGap.lean` with exponent 48 and constant `2 ^ (-3583)` (`logGap_pade`), with no
  hypothesis. So every cycle of length `k` contains a number at most `2 ^ 3583 * k ^ 49 / 3`
  (`cycle_min_le_poly`).
  The same estimate gives the bound on paradoxical sequences of `Collatz/ParadoxGap.lean`
  without hypothesis (`isParadoxical_min_le_poly`, `exists_shortIter_lt_poly`).
* Its main theorem excludes cycles of the shortcut map with at most 91 local minima, given the
  computer search up to `2 ^ 71` as a hypothesis (`not_isMCycle_of_le_91`). The definitions
  `shortcut` and `IsMCycle` below are the ones it uses (`collatzShortcut`, `IsMCycle`, which
  follow Google DeepMind's `formal-conjectures`), restated so that the statement can be read in
  `Challenge/Heavy.lean` without the vendored library.

This file is in the `Heavy` library because the vendored files import all of Mathlib.
-/

@[expose] public section

namespace Collatz

open CollatzMCycles.Diophantine

/-- For `K > 0` and `3 ^ K < 2 ^ L`: `L log 2 − K log 3 ≥ 2⁻³⁵⁸³ / K ^ 48`. -/
theorem linearForm_lower_bound (K L : ℕ) (hK : 0 < K) (h : 3 ^ K < 2 ^ L) :
    (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ L * Real.log 2 - K * Real.log 3 := by
  have hKL : K ≤ L := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ L ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hlt.le
    have h2 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  have hΛ : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3 := by
    have h' : (3 : ℝ) ^ K < (2 : ℝ) ^ L := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hcast : (K : ℝ) + ((L - K : ℕ) : ℝ) = L := by
    rw [Nat.cast_sub hKL]
    ring
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc_le : (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ (1 / 2 : ℝ) ^ 3583 :=
    div_le_self (by positivity) (one_le_pow₀ hK1)
  by_cases hbig : (K : ℝ) / 4 ≤ (L : ℝ) * Real.log 2 - K * Real.log 3
  · refine le_trans ?_ hbig
    have hq : (1 / 2 : ℝ) ^ 3583 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ (1 / 2 : ℝ) ^ 2 := hc_le.trans hq
      _ = 1 / 4 := by norm_num
      _ ≤ (K : ℝ) / 4 := by linarith
  · push Not at hbig
    set b := Nat.log 2 K
    set m := b + 74
    have hK_lt : K < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hK_lt.le
    have hsmall : (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m) ≤ 1 / 2 := by
      calc (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m)
          ≤ (2 : ℝ) ^ (b + 1) * (2 ^ 72 * (1 / 2 : ℝ) ^ ((b + 1) + 72 + 1)) := by
            have hm : m = (b + 1) + 72 + 1 := by omega
            rw [hm]
            exact mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = ((2 : ℝ) * (1 / 2)) ^ (b + 1) * ((2 : ℝ) * (1 / 2)) ^ 72 * (1 / 2) := by
            rw [pow_add, pow_add, mul_pow, mul_pow]
            ring
        _ = 1 / 2 := by norm_num
    have h0 : 0 < ((K : ℝ) + ((L - K : ℕ) : ℝ)) * Real.log 2 - K * Real.log 3 := by
      rw [hcast]
      exact hΛ
    have h1 : ((K : ℝ) + ((L - K : ℕ) : ℝ)) * Real.log 2 - K * Real.log 3 < (K : ℝ) / 4 := by
      rw [hcast]
      exact hbig
    have hmb := measure_bound K (L - K) m h0 h1 hsmall
    rw [hcast] at hmb
    refine le_trans ?_ hmb
    have hexp : 24 * (2 * m + 1) + 7 = 3583 + 48 * b := by omega
    have h2b : (2 : ℝ) ^ b ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 hK.ne'
    have hhalf : (1 / 2 : ℝ) ^ (48 * b) = (((2 : ℝ) ^ b) ^ 48)⁻¹ := by
      rw [← pow_mul, one_div, inv_pow, mul_comm]
    rw [hexp, pow_add, div_eq_mul_inv, hhalf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2b 48)

/-- The gap hypothesis holds with exponent 48: whenever `K > 0` and `3 ^ K < 2 ^ L`, the gap
`L * log 2 - K * log 3` is at least `2 ^ (-3583) / K ^ 48`. -/
theorem logGap_pade : LogGap ((1 / 2) ^ 3583) 48 := by
  intro K L hK h
  rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact linearForm_lower_bound K L hK h

/-- Every cycle of length `k` contains a number that is at most `2 ^ 3583 * k ^ 49 / 3`. No
hypothesis. -/
theorem cycle_min_le_poly {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, 3 * iter j n ≤ 2 ^ 3583 * k ^ 49 := by
  obtain ⟨j, hj⟩ := cycle_min_le_of_logGap (by positivity) (by norm_num) logGap_pade hn hk hcyc
  refine ⟨j, ?_⟩
  have h49 : (k : ℝ) ^ ((48 : ℝ) + 1) = (k : ℝ) ^ (49 : ℕ) := by
    rw [show (48 : ℝ) + 1 = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h49, le_div_iff₀ (by positivity)] at hj
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ 3583 := by positivity
  have h2 : (3 : ℝ) * (iter j n : ℝ) ≤ (2 : ℝ) ^ 3583 * (k : ℝ) ^ 49 := by
    generalize ((1 : ℝ) / 2) ^ 3583 = q at hj e
    generalize (2 : ℝ) ^ 3583 = p at e hp ⊢
    have h3 := mul_le_mul_of_nonneg_right hj hp
    have h4 : (iter j n : ℝ) * (3 * q) * p = 3 * (iter j n : ℝ) * (q * p) := by ring
    rw [h4, e, mul_one] at h3
    linarith
  exact_mod_cast h2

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

/-! ## Paradoxical sequences, with the gap supplied by the Padé estimate -/

/-- The shortcut map of this file is the one of `Challenge.lean`. -/
theorem shortcut_eq_shortStep : shortcut = shortStep := by
  funext n
  by_cases h : n % 2 = 0 <;> simp [shortcut, shortStep, Nat.even_iff, h]

/-- The bound of the gap theorems with the constants of `logGap_pade`, as an inequality of whole
numbers. -/
theorem three_mul_le_of_le_rpow_div {x j : ℕ}
    (h : (x : ℝ) ≤ (j : ℝ) ^ ((48 : ℝ) + 1) / (3 * ((1 : ℝ) / 2) ^ 3583)) :
    3 * x ≤ 2 ^ 3583 * j ^ 49 := by
  have h49 : (j : ℝ) ^ ((48 : ℝ) + 1) = (j : ℝ) ^ (49 : ℕ) := by
    rw [show (48 : ℝ) + 1 = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h49, le_div_iff₀ (by positivity)] at h
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ 3583 := by positivity
  have h2 : (3 : ℝ) * (x : ℝ) ≤ (2 : ℝ) ^ 3583 * (j : ℝ) ^ 49 := by
    generalize ((1 : ℝ) / 2) ^ 3583 = q at h e
    generalize (2 : ℝ) ^ 3583 = p at e hp ⊢
    have h3 := mul_le_mul_of_nonneg_right h hp
    have h4 : (x : ℝ) * (3 * q) * p = 3 * (x : ℝ) * (q * p) := by ring
    rw [h4, e, mul_one] at h3
    linarith
  exact_mod_cast h2

/-- A paradoxical sequence of length `j` has, among its first `j` terms, one that is at most
`2 ^ 3583 * j ^ 49 / 3`. -/
theorem isParadoxical_min_le_poly {n j : ℕ} (hp : IsParadoxical n j) :
    ∃ i, i < j ∧ 3 * shortIter i n ≤ 2 ^ 3583 * j ^ 49 := by
  obtain ⟨i, hi, hb⟩ :=
    isParadoxical_min_le_of_logGap (by positivity) (by norm_num) logGap_pade hp
  exact ⟨i, hi, three_mul_le_of_le_rpow_div hb⟩

/-- If the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j` and
`2 ^ 3583 * j ^ 49 < 3 * n`, then `n` falls below itself within those `j` steps. -/
theorem exists_shortIter_lt_poly {n j : ℕ} (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hsmall : 2 ^ 3583 * j ^ 49 < 3 * n) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  refine exists_shortIter_lt_of_logGap (by positivity) (by norm_num) logGap_pade hlt ?_
  have h49 : (j : ℝ) ^ ((48 : ℝ) + 1) = (j : ℝ) ^ (49 : ℕ) := by
    rw [show (48 : ℝ) + 1 = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h49]
  have h1 : (2 : ℝ) ^ 3583 * (j : ℝ) ^ 49 < 3 * (n : ℝ) := by exact_mod_cast hsmall
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have hq : (0 : ℝ) < ((1 : ℝ) / 2) ^ 3583 := by positivity
  generalize ((1 : ℝ) / 2) ^ 3583 = q at e hq ⊢
  generalize (2 : ℝ) ^ 3583 = p at e h1
  have h2 := mul_lt_mul_of_pos_left h1 hq
  have h3 : q * (p * (j : ℝ) ^ 49) = (j : ℝ) ^ 49 := by rw [← mul_assoc, e, one_mul]
  rw [h3] at h2
  linarith

end Collatz
