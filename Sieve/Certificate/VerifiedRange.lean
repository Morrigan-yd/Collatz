/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial, Lean Pool contributors
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Certificate/VerifiedRange.lean); changes are listed in PORTING.txt.

module

public import Sieve.BoundedSieveSound
public import Sieve.Descent

/-!
# Bounded Collatz descent, cycles, and coefficient stopping times

The verification of the interval below `434 * 2^24` from the upstream Collatz library
uses a shared kernel-checked sieve for the initial and extended ranges. The resulting
descent bound supports the cycle and coefficient stopping-time estimates.
-/

public section

namespace CollatzBig.Ext

open LeanPool.Collatz

/-- In the verified range, every starting value at least two descends within 1000 accelerated
steps. -/
theorem bounded_descent_of_replay
    (replay : kallFrom (boundedSieve 434 1000 14 10) 0 1024 = true)
    (n : ℕ) (hn : 2 ≤ n) (hbound : n < 7281311744) :
    ∃ i, 1 ≤ i ∧ i ≤ 1000 ∧ kstepT^[i] n < n := by
  have hmod : n % 2 ^ 10 < 1024 := Nat.mod_lt _ (by decide)
  have hcheck := kall_of_kallFrom replay _ hmod
  exact kstepT_descends_of_boundedSieve 14 10 n hn hbound hcheck

/-- Every integer at least two in the verified range has finite stopping time. -/
theorem descends_below_of_replay
    (replay : kallFrom (boundedSieve 434 1000 14 10) 0 1024 = true) :
    ∀ n, 2 ≤ n → n < 7281311744 → Descends n := by
  intro n hn hbound
  obtain ⟨i, hi, _, hstep⟩ := bounded_descent_of_replay replay n hn hbound
  refine ⟨i + oddCount i n, by omega, ?_⟩
  rwa [← kstepT_iterate_eq_step]

/-- Every positive integer in the verified range reaches one. -/
theorem reachesOne_below_of_replay
    (replay : kallFrom (boundedSieve 434 1000 14 10) 0 1024 = true) :
    ∀ n, 1 ≤ n → n < 7281311744 → ReachesOne n := by
  intro n hn hbound
  exact reachesOne_of_descends_below 7281311743
    (fun m hm hm' => descends_below_of_replay replay m hm (by omega)) n hn (by omega)

end CollatzBig.Ext
