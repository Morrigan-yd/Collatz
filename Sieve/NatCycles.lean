/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/NatCycles.lean); changes are listed in PORTING.txt.

module

public import Sieve.Terras

/-!
# Natural numbers among the 2-adic periodic points

A periodic point of `T` in `ℤ₂` that is a positive integer `n` gives a Collatz cycle: since an
odd `T`-step is two `step`s, `kstepT^[p] n = step^[p + s] n` with `s` odd steps
(`kstepT_iterate_eq_step`), and that `step`-cycle has exactly `p` even and `s` odd steps
(`card_evens_kstepT`, `card_odds_kstepT`). So the `T`-period is the number of even steps of the
cycle, and any lower bound on even steps bounds `p`: `p ≥ 65` from `Collatz.Cycle`
(`natCast_periodic_ge`), and `p ≥ 125743` from the 2^32 verification (`CollatzBig.Bridge`).
(The literature, e.g. Eliahou 1993, counts cycle lengths in this accelerated convention.)
-/

@[expose] public section

namespace LeanPool.Collatz

lemma kstepT_iterate_eq_step (n : ℕ) : ∀ j, kstepT^[j] n = step^[j + oddCount j n] n
  | 0 => by simp [oddCount]
  | j + 1 => by
    rw [Function.iterate_succ_apply', oddCount_succ, kstepT_iterate_eq_step n j]
    generalize hy : step^[j + oddCount j n] n = y
    have e : j + 1 + (oddCount j n + y % 2) = (1 + y % 2) + (j + oddCount j n) := by omega
    rw [e, Function.iterate_add_apply, hy]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [h, kstepT_of_even h]
      simp [step_even h]
    · rw [h, kstepT_of_odd h]
      simp only [Nat.reduceAdd, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq]
      rw [step_odd h, step_even (by omega)]

end LeanPool.Collatz
