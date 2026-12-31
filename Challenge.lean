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

/-- The shortcut map, written `T` in the literature: an even number is halved, and an odd number
`n` goes to `(3 * n + 1) / 2`, which is the odd step of `step` and the halving that always
follows it, taken as one step. -/
def shortStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `shortIter j n` is the result of applying `shortStep` to `n`, `j` times. -/
def shortIter : Nat → Nat → Nat
  | 0, n => n
  | j + 1, n => shortIter j (shortStep n)

/-- The number of odd numbers among the first `j` terms `n, shortStep n, …` of the shortcut
trajectory of `n`. -/
def shortOdd : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, n => (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)

/-- The `j` shortcut steps from `n` form a paradoxical sequence in the sense of Rozier and
Terracol: `n` is above 2, the `q` odd steps among them do not make up for the halvings
(`3 ^ q < 2 ^ j`, so that the sequence would end below `n` if `n` were large), and yet it ends at
or above `n`. Sequences that differ in `n` or in `j` count as different. -/
def IsParadoxical (n j : Nat) : Prop :=
  2 < n ∧ 3 ^ shortOdd j n < 2 ^ j ∧ n ≤ shortIter j n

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

/-- `j` steps of the shortcut map are `j + shortOdd j n` steps of the map above: `shortOdd j n`
odd steps and `j` halvings. So the statements below, which are about the shortcut map, are about
the same trajectories. -/
theorem shortIter_eq_iter (j n : Nat) : shortIter j n = iter (j + shortOdd j n) n := by
  sorry

/-- A number above 2 that returns to itself after `p` shortcut steps starts a paradoxical
sequence at every positive multiple of `p`. So a cycle other than the known one would give
infinitely many paradoxical sequences. (Rozier and Terracol, 2026, Section 1.) -/
theorem isParadoxical_of_cycle (n p t : Nat) (hn : 2 < n) (hp : 0 < p) (ht : 0 < t)
    (hcyc : shortIter p n = n) : IsParadoxical n (p * t) := by
  sorry

/-- A number above 1 that never falls below itself gives paradoxical sequences of unbounded
length: for every `L` there is one with at least `L` steps, starting at a number of the form
`2 ^ k * n`. (Rozier and Terracol, 2026, Theorem 3.2. No such number is known, and if the
conjecture holds there is none; the theorem is the step from "some number never comes down" to
"there are infinitely many paradoxical sequences".) -/
theorem exists_isParadoxical_of_forall_le (n L : Nat) (hn : 1 < n)
    (h : ∀ j, n ≤ shortIter j n) : ∃ k j, L ≤ j ∧ IsParadoxical (2 ^ k * n) j := by
  sorry

/-- **Conditional on a bound for the lengths of paradoxical sequences.** If no paradoxical
sequence has more than `B` steps, for some `B`, then every positive number reaches 1. In
particular this is so if there are only finitely many paradoxical sequences, which is Corollary
3.3 of Rozier and Terracol (2026).

The hypothesis is open. It is not known to follow from the conjecture either. The formal proof
uses R. Stephan's formalization of the approximation lemma behind the result (rwst/lean-code,
which also has this corollary in its own terms): powers of 3 come arbitrarily close to powers of
2 from below, in ratio. -/
theorem conjecture_of_isParadoxical_bounded
    (h : ∃ B, ∀ n j, IsParadoxical n j → j ≤ B) : ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- Every paradoxical sequence that starts at a number up to `10 ^ 4` starts at a number up to
4614 and has at most 92 steps. The proof is a computation checked inside Lean's kernel. Both
bounds are attained: the sequence of 73 steps from 4614 is paradoxical, and so is the sequence of
92 steps from 3567. (Rozier and Terracol list all 593 paradoxical sequences in this range and
prove that no other starts below `2.8 * 10 ^ 19`; that proof uses their own search up to
`10 ^ 9` and published tables of record trajectories, which are computations outside any proof
assistant.) -/
theorem isParadoxical_le_of_le (n j : Nat) (hn : n ≤ 10000) (h : IsParadoxical n j) :
    n ≤ 4614 ∧ j ≤ 92 := by
  sorry

/-- **Conditional on a conjecture of Rozier and Terracol.** If no paradoxical sequence starts
above 4614, then every positive number reaches 1. The hypothesis is their Conjecture 6.1. It is
open; by this theorem it implies the Collatz conjecture, and it is not known to follow from it.
This is the corollary above with the census above supplying the bound on the lengths. -/
theorem conjecture_of_isParadoxical_le_4614 (h : ∀ n j, IsParadoxical n j → n ≤ 4614) :
    ∀ n, 0 < n → ReachesOne n := by
  sorry

/-! ## Known, not yet proved here -/

/-- A paradoxical sequence of `j` steps starts below `3 ^ j`. So there are only finitely many
paradoxical sequences of each length, as Rozier and Terracol note after their Corollary 4.4, and
the hypothesis of `conjecture_of_isParadoxical_bounded` says the same as "there are only finitely
many paradoxical sequences". The bound is crude but elementary (they bound the harmonic mean of
the odd terms instead): by their Theorem 2.4 the `+ 1` of the odd steps adds at most
`(3 ^ q - 2 ^ q) / 2 ^ q` to the result of `j` steps with `q` odd ones, and a paradoxical
sequence needs it to add at least `n * (2 ^ j - 3 ^ q) / 2 ^ j`. -/
theorem isParadoxical_lt_three_pow (n j : Nat) (h : IsParadoxical n j) : n < 3 ^ j := by
  sorry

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
