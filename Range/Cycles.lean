/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Range.VerifiedRange
public import SieveExt.VerifiedRange

/-!
# Cycle length and coefficient stopping times from the range below `434 * 2 ^ 24`

The vendored files in `SieveExt/` (LeanPool/lean-pool at commit 9e920d20, which adapted
visvirial/collatz-conjecture-lean, MIT, at 3c1111c4; see `Sieve/PORTING.txt`, section "Second
port") prove, in the namespace `CollatzBig.Ext`, that a cycle not containing 1 has at least
492,531 steps (`CollatzBig.Ext.cycle_length_ge`) and that the coefficient stopping time
conjecture holds for coefficient stopping times below 301,994
(`CollatzBig.Ext.stops_at_coeff_stop`), both from the range of `Range/VerifiedRange.lean` and
two small kernel-checked certificates. This file translates them to the definitions of
`Challenge.lean`: `shortStep` is LeanPool's `kstepT`, `shortIter j` its `j`-th iterate, and
`shortOdd` its `oddCount`, which adds the parities in the other order.

The vendored proof imports Mathlib's real logarithm (for `log 2 > 0.6931471803`), so the powers
at the top level of the second statement are written with the core instance, as in
`Collatz/ParadoxShort.lean`.
-/

@[expose] public section

namespace Collatz

/-- The shortcut step is the vendored `kstepT`. -/
theorem shortStep_eq_leanPool_kstepT (n : Nat) : shortStep n = LeanPool.Collatz.kstepT n := by
  unfold shortStep LeanPool.Collatz.kstepT
  by_cases h : n % 2 = 0 <;> simp [h]

/-- `shortIter j n` is the `j`-th iterate of the vendored `kstepT`. -/
theorem shortIter_eq_leanPool_iterate (j n : Nat) :
    shortIter j n = LeanPool.Collatz.kstepT^[j] n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [shortIter, ih, shortStep_eq_leanPool_kstepT]; rfl

/-- The vendored `oddCount` adds the parity of the last term; `shortOdd` adds that of the first. -/
theorem leanPool_oddCount_succ_eq_add (j r : Nat) :
    LeanPool.Collatz.oddCount (j + 1) r =
      r % 2 + LeanPool.Collatz.oddCount j (LeanPool.Collatz.kstepT r) := by
  induction j with
  | zero => simp [LeanPool.Collatz.oddCount]
  | succ j ih =>
    rw [LeanPool.Collatz.oddCount_succ, ih, LeanPool.Collatz.oddCount_succ (j := j),
      Function.iterate_succ_apply]
    omega

/-- `shortOdd` is the vendored `oddCount`. -/
theorem shortOdd_eq_leanPool_oddCount (j n : Nat) :
    shortOdd j n = LeanPool.Collatz.oddCount j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [shortOdd, ih, shortStep_eq_leanPool_kstepT, leanPool_oddCount_succ_eq_add]
    by_cases h : n % 2 = 0
    · simp [h]
    · simp [h]; omega

/-- The trajectory of 1 stays in `{1, 2, 4}`. -/
theorem leanPool_iterate_step_one (t : Nat) :
    LeanPool.Collatz.step^[t] 1 = 1 ∨ LeanPool.Collatz.step^[t] 1 = 2 ∨
      LeanPool.Collatz.step^[t] 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- A number above 4 on a cycle does not reach 1, in the vendored terms. -/
theorem not_leanPool_reachesOne_of_cycle (n k : Nat) (hn : 4 < n) (hk : 0 < k)
    (hcyc : LeanPool.Collatz.step^[k] n = n) : ¬ LeanPool.Collatz.ReachesOne n := by
  rintro ⟨m, hm⟩
  have hper : ∀ c, LeanPool.Collatz.step^[c * k] n = n := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, Function.iterate_add_apply, hcyc, ih]
  have hle : m ≤ (m + 1) * k := by
    have := Nat.mul_le_mul_left (m + 1) hk
    rw [Nat.mul_one] at this
    omega
  have e : LeanPool.Collatz.step^[(m + 1) * k - m] (LeanPool.Collatz.step^[m] n) = n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hper]
  rw [hm] at e
  rcases leanPool_iterate_step_one ((m + 1) * k - m) with h | h | h <;> omega

/-- A cycle through a number above 4 has at least 492,531 steps: LeanPool's
`CollatzBig.Ext.cycle_length_ge`, translated. -/
theorem cycle_length_ge_492531 (n k : Nat) (hn : 4 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    492531 ≤ k := by
  have hstep : LeanPool.Collatz.step^[k] n = n := by
    rw [← iter_eq_leanPool_iterate]; exact hcyc
  exact CollatzBig.Ext.cycle_length_ge ⟨by omega, hk, hstep⟩
    (not_leanPool_reachesOne_of_cycle n k hn hk hstep)

/-- The coefficient stopping time conjecture for coefficient stopping times below 301,994:
LeanPool's `CollatzBig.Ext.stops_at_coeff_stop`, translated (the case `j = 0` is void, since
`3 ^ 0 < 2 ^ 0` fails). The powers are core's, as in `Challenge/Range.lean`. -/
theorem coefficientStoppingTime_of_length_lt_301994 (n j : Nat) (hn : 1 < n)
    (hj : j < 301994)
    (h : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
        (shortOdd j n) <
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 j) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hlt : 3 ^ LeanPool.Collatz.oddCount j n < 2 ^ j := by
    rw [← shortOdd_eq_leanPool_oddCount]; exact h
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [LeanPool.Collatz.oddCount] at hlt
    · exact h0
  obtain ⟨i, -, hij, hd⟩ := CollatzBig.Ext.stops_at_coeff_stop (by omega) hj1 hj hlt
  exact ⟨i, hij, by rw [shortIter_eq_leanPool_iterate]; exact hd⟩

end Collatz
