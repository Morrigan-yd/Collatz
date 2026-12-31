/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# The Collatz challenge

This file is the project's list of statements. It imports nothing: every statement depends only
on the definitions below and on Lean's core library, so it can be read and judged on its own.

Every theorem here ends in `sorry` on purpose. This file says what is claimed, not why it holds.
The proofs are in the `Collatz` library, and `lake comparator` checks that each theorem named in
`comparator.json` is proved there with exactly the statement written here, using no axiom beyond
`propext`, `Quot.sound` and `Classical.choice`, and that Lean's kernel accepts the proof.

The theorems come in three parts:

* **Proved here.** Named in `comparator.json` and accepted by `lake comparator`.
* **Known, not yet proved here.** Results that are in the literature or follow from a published
  argument. The statement is fixed in this file before work on a formal proof starts.
* **Open.** Nobody has a proof. The Collatz conjecture itself is in this part.

A statement in this file is not edited once it is here, with one exception: a proved statement may
be replaced by a stronger one that implies it.

Statements that need real numbers are in `Challenge/Analytic.lean`, which imports this file and
Mathlib and is checked against `comparator-analytic.json` in the same way.
-/

@[expose] public section

namespace Collatz

/-! ## Definitions -/

/-- One step of the Collatz map: an even number is halved, an odd number `n` goes to
`3 * n + 1`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `iter k n` is the result of applying `step` to `n`, `k` times. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

/-- The trajectory of `n` reaches 1. -/
def ReachesOne (n : Nat) : Prop :=
  ∃ k, iter k n = 1

/-- No trajectory is unbounded. -/
def NoDivergence : Prop :=
  ∀ n, ∃ B, ∀ k, iter k n ≤ B

/-- The only cycle of positive numbers is `1 → 4 → 2 → 1`. -/
def NoNontrivialCycle : Prop :=
  ∀ n k, 0 < n → 0 < k → iter k n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- The number of odd steps (`n ↦ 3 * n + 1`) among the first `k` steps from `n`. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddSteps k (step n)

/-- The number of halvings among the first `k` steps from `n`. -/
def evenSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 1 else 0) + evenSteps k (step n)

/-! ## Proved here -/

/-- Every positive number up to `10 ^ 5` reaches 1. The proof is a computation checked inside
Lean's kernel. (Computer searches outside any proof assistant have gone much further, to
`2 ^ 71` (Bařina, 2025); this statement is the part that is machine-checked here.) -/
theorem reachesOne_of_le (n : Nat) (hn : 0 < n) (hle : n ≤ 100000) : ReachesOne n := by
  sorry

/-- The conjecture is equivalent to: every number above 1 eventually drops below itself. -/
theorem conjecture_iff_descent :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ n, 1 < n → ∃ k, iter k n < n := by
  sorry

/-- The conjecture is equivalent to its two halves together: no trajectory is unbounded, and
`1 → 4 → 2 → 1` is the only cycle of positive numbers. -/
theorem conjecture_iff_noDivergence_and_noNontrivialCycle :
    (∀ n, 0 < n → ReachesOne n) ↔ NoDivergence ∧ NoNontrivialCycle := by
  sorry

/-- The number `2 ^ k * m - 1` reaches `3 ^ k * m - 1` after `2 * k` steps, so there is no bound
on how far a trajectory rises above its starting point. -/
theorem iter_two_pow_mul_sub_one (k m : Nat) (hm : 0 < m) :
    iter (2 * k) (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  sorry

/-- A cycle through a number above 4 has at least 2510 steps, counting every halving and every
`3 * n + 1` step. This follows from the verified range above by a classical argument: a cycle
that avoids `1, 2, 4` stays above `10 ^ 5`, so with `K` odd steps and `L` halvings it needs
`3 ^ K < 2 ^ L` and `2 ^ L * 100001 ^ K ≤ 300004 ^ K`, and the first exponents that allow both
are `K = 971` and `L = 1539`. (Eliahou, 1993, obtains far larger bounds from far larger computer
searches that are not machine-checked.) -/
theorem cycle_length_ge (n k : Nat) (hn : 4 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    2510 ≤ k := by
  sorry

/-- The conjecture is equivalent to: every number above 1 reaches a moment at which its odd steps
number at most 7/13 of its halvings. (Since `3 ^ 7 < 2 ^ 13`, a trajectory has dropped below its
start by the first such moment; at the moment itself it may be back above, as 3 is at step 20.)
The proof is from smangano/numlogic, `unrestricted_return_iff_collatz`, where it is stated for
the map that takes an odd step and the halving after it as one step. -/
theorem conjecture_iff_odd_fraction :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ n, 1 < n → ∃ k, 0 < evenSteps k n ∧ 13 * oddSteps k n ≤ 7 * evenSteps k n := by
  sorry

/-- Every cycle of length `k` contains a number that is at most `2 ^ 3583 * k ^ 49 / 3`. There is
no hypothesis. The bound is polynomial in the length, where the elementary bound is exponential
(below `3 ^ k`); it is the smaller of the two for cycles of more than about 3400 steps. It
excludes no cycle that other results do not already exclude. The proof rests on a lower bound for
`L * log 2 - K * log 3` taken from hamsade-google/collatz-mcycles-lean (`logGap_pade` in
`Challenge/Analytic.lean`). -/
theorem cycle_min_le_poly {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    ∃ j, 3 * iter j n ≤ 2 ^ 3583 * k ^ 49 := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

/-- **The Collatz conjecture.** Every positive number reaches 1. -/
theorem conjecture (n : Nat) (hn : 0 < n) : ReachesOne n := by
  sorry

/-- The first half of the conjecture: no trajectory is unbounded. -/
theorem noDivergence : NoDivergence := by
  sorry

/-- The second half of the conjecture: `1 → 4 → 2 → 1` is the only cycle of positive numbers. -/
theorem noNontrivialCycle : NoNontrivialCycle := by
  sorry

end Collatz
