/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Defs
public import SieveFull

/-!
# The verified range below `434 * 2 ^ 24`

The vendored certificate in `Sieve/` and `SieveFull/` proves, in the namespace `CollatzBig.Ext`,
that every positive number below `7281311744 = 434 * 2 ^ 24` reaches 1
(`CollatzBig.Ext.reachesOne_below`). Its definitions are its own (`LeanPool.Collatz.step`, and
`LeanPool.Collatz.ReachesOne` with Mathlib's `Nat.iterate`). This file translates the result to
the definitions of `Challenge.lean`: the two step functions are the same function by definition,
and `iter k` is the `k`-th iterate.

Building this file compiles the whole certificate (about 1.3 CPU-hours), which is why the library
is not part of the default build.
-/

@[expose] public section

namespace Collatz

/-- The step function of the vendored sieve is `step`, by definition. -/
theorem step_eq_leanPool_step : step = LeanPool.Collatz.step := rfl

/-- `iter k n` is the `k`-th iterate of the vendored sieve's step function. -/
theorem iter_eq_leanPool_iterate (k n : Nat) : iter k n = LeanPool.Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih _

/-- `ReachesOne` agrees with the vendored sieve's `ReachesOne`. -/
theorem reachesOne_iff_leanPool (n : Nat) : ReachesOne n ↔ LeanPool.Collatz.ReachesOne n := by
  simp only [ReachesOne, LeanPool.Collatz.ReachesOne, iter_eq_leanPool_iterate]

/-- Every positive number below `7281311744 = 434 * 2 ^ 24` reaches 1: the certificate of
LeanPool's packed form of visvirial's sieve, checked by Lean's kernel
(`CollatzBig.Ext.reachesOne_below`), translated to the definitions of `Challenge.lean`. -/
theorem reachesOne_of_lt (n : Nat) (hn : 0 < n) (hlt : n < 7281311744) : ReachesOne n :=
  (reachesOne_iff_leanPool n).2 (CollatzBig.Ext.reachesOne_below n hn hlt)

end Collatz
