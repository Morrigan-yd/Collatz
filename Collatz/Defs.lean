/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Definitions

The definitions of `Challenge.lean`, repeated word for word, so that the library never imports the
challenge file. `lake comparator` rejects the library if the two copies ever differ.

This file imports nothing.
-/

@[expose] public section

namespace Collatz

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

end Collatz
