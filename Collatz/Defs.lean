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

/-- The number of *bursts* among the first `j` terms `n, shortStep n, …` of the shortcut
trajectory of `n`, a burst being a maximal run of consecutive odd terms among them. Each burst
is counted at its last term: an odd term that is either the last of the `j` terms or followed by
an even one. A run cut off by the end of the `j` terms counts as one burst, and the term
`shortIter j n` after them is not counted. It is the count `rachas n j` of O. J. Said Duran's
preprint (2026, Section 11), which counts each burst at its first term instead. -/
def shortBursts : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, n =>
    (if n % 2 = 1 ∧ (j = 0 ∨ shortStep n % 2 = 0) then 1 else 0) + shortBursts j (shortStep n)

/-- The `j` shortcut steps from `n` form a paradoxical sequence in the sense of Rozier and
Terracol: `n` is above 2, the `q` odd steps among them do not make up for the halvings
(`3 ^ q < 2 ^ j`, so that the sequence would end below `n` if `n` were large), and yet it ends at
or above `n`. Sequences that differ in `n` or in `j` count as different. -/
def IsParadoxical (n j : Nat) : Prop :=
  2 < n ∧ 3 ^ shortOdd j n < 2 ^ j ∧ n ≤ shortIter j n

/-- Terras's coefficient stopping time conjecture, in a form without stopping-time functions.
After `j` shortcut steps from `n`, `q = shortOdd j n` of them from odd numbers, the result is
`3 ^ q / 2 ^ j * n` plus a remainder that is never negative; `3 ^ q / 2 ^ j` is called the
coefficient. The statement says: whenever the coefficient of the first `j` steps from a number
`n > 1` is below 1, the trajectory has already fallen below `n` within those `j` steps.

With `j` the first time at which the coefficient is below 1 (the coefficient stopping time), this
says that the first time at which the trajectory is below `n` (the stopping time) comes no later.
It never comes earlier: as the remainder is never negative, the result can be below `n` only
where the coefficient is below 1. So the two times are equal, which is Terras's conjecture as
Rozier and Terracol (2026, Section 1, with the two times of their Definition 1.2) state it, for
all `n ≥ 2`. A number whose coefficient never drops below 1 meets the condition trivially; its
trajectory never falls below it either, so both times are infinite, as in their definition.
The condition fails for `n = 1`, whose trajectory never goes below 1 although `3 ^ 1 < 2 ^ 2`. -/
def CoefficientStoppingTimeConjecture : Prop :=
  ∀ n j, 1 < n → 3 ^ shortOdd j n < 2 ^ j → ∃ i, i ≤ j ∧ shortIter i n < n

/-- Rozier's lower bound for the first `j` terms `n, shortStep n, …` of the shortcut trajectory
of `n`, with the constant `C`. Write `q` for the number of odd numbers among them. The bound is
`n ≥ j ^ (-C) * 2 ^ ((1 - H (q / j)) * j)`, where `H` is the binary entropy function,
`H x = -x * log₂ x - (1 - x) * log₂ (1 - x)`. Since `2 ^ (-j * H (q / j))` is
`q ^ q * (j - q) ^ (j - q) / j ^ j`, it is an inequality between whole numbers, the one below.
Lean's `0 ^ 0 = 1` matches `H 0 = H 1 = 0`, and `q ≤ j`, so the subtraction is exact. -/
def EntropyBound (C n j : Nat) : Prop :=
  2 ^ j * shortOdd j n ^ shortOdd j n * (j - shortOdd j n) ^ (j - shortOdd j n)
    ≤ n * j ^ C * j ^ j

/-- Rozier's lower bound hypothesis (LBH): there is a constant `C` such that every pair of
positive numbers `n` and `j`, other than `n = j = 1`, satisfies `EntropyBound C n j`. Rozier's
constant is a real number `C ≥ 0`. Because `j ^ (-C)` does not grow with `C` when `j ≥ 1`, a real
constant exists exactly when a whole one does. -/
def LowerBoundHypothesis : Prop :=
  ∃ C, ∀ n j, 0 < n → 0 < j → ¬ (n = 1 ∧ j = 1) → EntropyBound C n j

/-- `YahHStep v w`: the partial map `H` of Yolcu, Aaronson and Heule (2023, before their
Proposition 4.15) is defined at `v` and sends it to `w`. `H` sends `v` to `3v/4` if
`v ≡ 0 (mod 4)` and to `(9v + 1)/8` if `v ≡ 7 (mod 8)`, and is undefined at every other `v`; the
relation states both branches without division. For example `YahHStep 4 3` and `YahHStep 7 8`,
and `YahHStep 1 w` for no `w`. Through `n = 8 * v + 1`, one step of `H` is three steps (first
branch) or five steps (second branch) of the trajectory of `n`. -/
def YahHStep (v w : Nat) : Prop :=
  (v % 4 = 0 ∧ 3 * v = 4 * w) ∨ (v % 8 = 7 ∧ 9 * v + 1 = 8 * w)

end Collatz
