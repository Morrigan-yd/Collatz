/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial, Lean Pool contributors
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Certificate/VerifiedRange.lean): the three range theorems with their original statements, proved from their `_of_replay` forms in Sieve/Certificate/VerifiedRange.lean and the generated certificate `SieveFull.Sieve`; changes are listed in PORTING.txt.

module

public import Sieve.Certificate.VerifiedRange
public import SieveFull.Sieve

/-!
# Bounded Collatz descent below `434 * 2^24`

The three statements of upstream's `VerifiedRange.lean` about the verified range, with the
kernel-checked certificate `Certificate.boundedDescentReplay` of the generated files.
-/

public section

namespace CollatzBig.Ext

open LeanPool.Collatz

/-- In the verified range, every starting value at least two descends within 1000 accelerated
steps. -/
theorem bounded_descent (n : ℕ) (hn : 2 ≤ n) (hbound : n < 7281311744) :
    ∃ i, 1 ≤ i ∧ i ≤ 1000 ∧ kstepT^[i] n < n :=
  bounded_descent_of_replay Certificate.boundedDescentReplay n hn hbound

/-- Every integer at least two in the verified range has finite stopping time. -/
theorem descends_below : ∀ n, 2 ≤ n → n < 7281311744 → Descends n :=
  descends_below_of_replay Certificate.boundedDescentReplay

/-- Every positive integer in the verified range reaches one. -/
theorem reachesOne_below : ∀ n, 1 ≤ n → n < 7281311744 → ReachesOne n :=
  reachesOne_below_of_replay Certificate.boundedDescentReplay

end CollatzBig.Ext
