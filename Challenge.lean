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

Statements that need real numbers, densities or finite sets are in `Challenge/Analytic.lean`,
which imports this file and Mathlib and is checked against `comparator-analytic.json` in the same
way. Statements whose proofs need a large outside development are in `Challenge/Heavy.lean`,
and those whose proofs rest on the verified range, which takes hours to check, in
`Challenge/Range.lean`.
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

/-! ## Proved here -/

/-- Every positive number up to `10 ^ 5` reaches 1. The proof is a computation checked inside
Lean's kernel. (Computer searches outside any proof assistant have gone much further, to
`2 ^ 71` (Bařina, 2025).) This small range is not the largest that is machine-checked: the
fourth list proves every positive number below 7,281,311,744 reaches 1 (`reachesOne_of_lt` in
`Challenge/Range.lean`), and, read in source but not built or checked here, other Lean
developments check ranges below 293,601,280 in mmusson/collatz, up to `2 ^ 28` in
IgnatiusPang/collatz-lean4-verified, up to `2 ^ 33` for the shortcut map in
Polik9000/Collatz-conjecture, below `2 ^ 38` for the shortcut map in jtauber/collatz, below
`2 ^ 40` in visvirial/collatz-conjecture-lean and below `2 ^ 43` in duyvt6663/collatz
(`Collatz.Floor43.verifiedBelow_2pow43`). The bound of `cycle_length_ge` below is derived
from this small range. -/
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
searches that are not machine-checked.) Larger bounds are machine-checked too: 492,531 steps in
the fourth list (`cycle_length_ge_492531` in `Challenge/Range.lean`), and, read in source but not
built or checked here, 122,703 in mmusson/collatz and in jtauber/collatz (there as 75,235 steps
of the shortcut map, 47,468 of them odd) and 27,869,189, Eliahou's bound, in
visvirial/collatz-conjecture-lean (compiled outside its continuous integration);
IgnatiusPang/collatz-lean4-verified has the same 2510 from the same range. So 2510 is what the
small range of `reachesOne_of_le` gives, not the best bound that is machine-checked. -/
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

/-- **Terras's periodicity theorem, affine form.** On the residue class of `n` modulo `2 ^ j`,
`j` shortcut steps are the map `n + 2 ^ j * m ↦ shortIter j n + 3 ^ q * m`, where `q` is the
number of odd terms among the first `j` from `n`. (Terras, 1976, in the proof of his Theorem 1.2.
The decomposition `T ^ j (n) = 3 ^ q / 2 ^ j * n + E`, with a remainder `E` that depends only on
the parities, is his Theorem 1.1 and equation (2) of Rozier and Terracol, 2026. The proof is
smangano/numlogic's `iterate_add_pow_mul`.) Another formal proof, with the statement of
`shortOdd_add_two_pow_mul` below, is in Kino1994/collatz-terras-lean (Apache-2.0,
`iterate_T_add`); read in source, not built or checked here. -/
theorem shortIter_add_two_pow_mul (n m j : Nat) :
    shortIter j (n + 2 ^ j * m) = shortIter j n + 3 ^ shortOdd j n * m := by
  sorry

/-- The number of odd terms among the first `j` shortcut steps is the same for all numbers that
agree modulo `2 ^ j`. So the coefficient `3 ^ q / 2 ^ j`, and with it the coefficient stopping
time, is a property of the residue class (the fact behind Terras's Proposition 1.6, 1976). -/
theorem shortOdd_add_two_pow_mul (n m j : Nat) :
    shortOdd j (n + 2 ^ j * m) = shortOdd j n := by
  sorry

/-- **Terras's periodicity theorem.** Two numbers have the same first `j` parities, those of
`n, shortStep n, …` up to the term before `shortIter j n`, exactly when they agree modulo
`2 ^ j`. (Terras, 1976, Theorem 1.2, and Everett, 1977; Theorem 2.1 of Rozier, 2017, which states it
for positive numbers; here 0 is included.) Other formal proofs are in
visvirial/collatz-conjecture-lean (`Collatz.parity_inj`, for residues below `2 ^ j`),
Kino1994/collatz-terras-lean (`terras_modEq`), msharpe248/collatz (`parity_of_modEq`,
`modEq_of_parity`) and marsgwar/collatz (`parityVec_periodic`, one direction); read in source,
not built or checked here. -/
theorem forall_parity_eq_iff_mod_eq (j n m : Nat) :
    (∀ i, i < j → shortIter i n % 2 = shortIter i m % 2) ↔ n % 2 ^ j = m % 2 ^ j := by
  sorry

/-- Every pattern of `j` parities occurs: it is the pattern of some number below `2 ^ j`. With
the theorem below, the numbers below `2 ^ j` and the `2 ^ j` patterns correspond one to one.
(Terras, 1976, Corollary 1.3; Rozier and Terracol, 2026, Section 2, where it is "every parity
vector of length `j` occurs for exactly one positive integer `n ≤ 2 ^ j`"; they use
`1, …, 2 ^ j` where this statement uses `0, …, 2 ^ j - 1`, the same residues.) Other formal
proofs are in visvirial/collatz-conjecture-lean (`Collatz.parity_bijective`),
Kino1994/collatz-terras-lean (`terras_bijective`), msharpe248/collatz
(`parity_pattern_realized`) and marsgwar/collatz (`parityVec_bijective`); read in source, not
built or checked here. -/
theorem exists_lt_two_pow_forall_parity (j : Nat) (p : Nat → Nat) :
    ∃ n, n < 2 ^ j ∧ ∀ i, i < j → shortIter i n % 2 = p i % 2 := by
  sorry

/-- Two numbers below `2 ^ j` with the same first `j` parities are equal: the case of the
periodicity theorem above in which both numbers are their own residues. -/
theorem eq_of_forall_parity_eq (j n m : Nat) (hn : n < 2 ^ j) (hm : m < 2 ^ j)
    (h : ∀ i, i < j → shortIter i n % 2 = shortIter i m % 2) : n = m := by
  sorry

/-- A descent that the coefficient promises is kept by all large members of the residue class:
if the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j`, with `q` the number of odd ones,
then every `n + 2 ^ j * m` with `m > shortIter j n` falls below itself within `j` steps. This is
the upper half of Terras (1976), Theorem 1.9, with an explicit threshold: there the coefficient
stopping time is `j`, and the stopping time of the large members of the class is then exactly
`j`; here `j` need not be the least such length, and the conclusion is only that the stopping
time is at most `j`. It is the step from counting residue classes to Terras's theorem that almost
every number falls below itself. -/
theorem shortIter_add_two_pow_mul_lt (n m j : Nat) (h : 3 ^ shortOdd j n < 2 ^ j)
    (hm : shortIter j n < m) : shortIter j (n + 2 ^ j * m) < n + 2 ^ j * m := by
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
"there are infinitely many paradoxical sequences".) It is also formalized as
`infinite_paradoxicalTrajectories_of_infiniteStoppingTime` (tomato414941/truth-mines, MIT, a
module merged on 12 December 2026 at commit 37a1288 and no longer in its current tree; read in
source, not built or checked here). -/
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
2 from below, in ratio. It is also formalized as `collatzConjecture_of_bounded_paradoxical_length`
(tomato414941/truth-mines, MIT, a module merged on 12 December 2026 at commit 37a1288 and no
longer in its current tree; read in source, not built or checked here). -/
theorem conjecture_of_isParadoxical_bounded
    (h : ∃ B, ∀ n j, IsParadoxical n j → j ≤ B) : ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- **Conditional on a bound for the starts of the paradoxical sequences.** If no paradoxical
sequence starts above some `B`, then no trajectory is unbounded, and every number above some bound
falls below itself. The hypothesis is the qualitative form of Rozier and Terracol's Conjecture 6.1,
which has `B = 4614`; it is open. The theorem is a short step from their Theorem 3.2
(`exists_isParadoxical_of_forall_le`): a number above `B + 1` that never fell below itself would,
multiplied by a power of 2, start a paradoxical sequence above `B`. So every trajectory comes back
to the numbers up to `B + 1` again and again, and is bounded. We found it stated nowhere in the
sources we searched. It says nothing about cycles: bounded starts allow cycles through small
numbers, and the theorem below needs their absence as a separate hypothesis. -/
theorem noDivergence_of_isParadoxical_start_bounded
    (h : ∃ B, ∀ n j, IsParadoxical n j → n ≤ B) :
    NoDivergence ∧ ∃ B, ∀ n, B < n → ∃ k, shortIter k n < n := by
  sorry

/-- The lengths of the paradoxical sequences are bounded, which by `isParadoxical_lt_three_pow`
means that there are only finitely many of them, exactly when `1 → 4 → 2 → 1` is the only cycle of
positive numbers and the starts of the paradoxical sequences are bounded. This restates the
hypothesis of `conjecture_of_isParadoxical_bounded`; it is not progress on it. The first condition
on the right is one half of the Collatz conjecture, and the second is the qualitative form of
Rozier and Terracol's Conjecture 6.1; both are open. From left to right: the Collatz conjecture
follows (their Corollary 3.3), and a sequence of at most `B` steps starts below `3 ^ B`. From right
to left: the theorem above and the absence of other cycles give the Collatz conjecture
(`conjecture_iff_noDivergence_and_noNontrivialCycle`), and a paradoxical sequence from `n` has
fewer steps than the trajectory of `n` takes to reach 1, since from 1 on it stays at 1 and 2.

The step that is special to `3 * n + 1` is Rozier and Terracol's Theorem 3.2
(`exists_isParadoxical_of_forall_le`), on which `conjecture_of_isParadoxical_bounded` and the
theorem above rest. For the map with `3 * n - 1` in place of `3 * n + 1` there are no paradoxical
sequences at all (from a positive start, every `j` steps with `3 ^ q < 2 ^ j` end below it), so
the left side holds there, yet that map has other cycles, through 5 and through 17: there 5 never
falls below itself and no number `2 ^ k * 5` starts a paradoxical sequence. For the map with
`3 * n + 5`, which has cycles through numbers other than 1, the lengths are unbounded (a cycle
gives paradoxical sequences of every multiple of its length), consistent with the theorem. -/
theorem isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded :
    (∃ B, ∀ n j, IsParadoxical n j → j ≤ B) ↔
      NoNontrivialCycle ∧ ∃ B, ∀ n j, IsParadoxical n j → n ≤ B := by
  sorry

/-- Every paradoxical sequence that starts at a number up to `10 ^ 4` starts at a number up to
4614 and has at most 92 steps. The proof is a computation checked inside Lean's kernel. Both
bounds are attained: the sequence of 73 steps from 4614 is paradoxical, and so is the sequence of
92 steps from 3567. (Rozier and Terracol list all 593 paradoxical sequences in this range and
prove that no other starts below `2.8 * 10 ^ 19`; that proof uses their own search up to
`10 ^ 9` and published tables of record trajectories, which are computations outside any proof
assistant.) The starting numbers of the 593 sequences are OEIS A393502 (R. Stephan, 2026). -/
theorem isParadoxical_le_of_le (n j : Nat) (hn : n ≤ 10000) (h : IsParadoxical n j) :
    n ≤ 4614 ∧ j ≤ 92 := by
  sorry

/-- Every paradoxical sequence that starts at a number up to `10 ^ 4` has at most 25 bursts
(maximal runs of odd terms, `shortBursts`). The bound is attained: the sequence of 92 steps from
3567 has 25 bursts. The proof is a computation checked inside Lean's kernel: by the census above
such a sequence starts at 4614 or below and has at most 92 steps, and the first 93 terms of every
trajectory from 3 to 4614 are followed with their bursts. This is a fact about these sequences,
found by computation; it is not a bound on the bursts of all paradoxical sequences. -/
theorem shortBursts_le_of_isParadoxical_of_le (n j : Nat) (hn : n ≤ 10000)
    (h : IsParadoxical n j) : shortBursts j n ≤ 25 := by
  sorry

/-- **Conditional on a conjecture of Rozier and Terracol.** If no paradoxical sequence starts
above 4614, then every positive number reaches 1. The hypothesis is their Conjecture 6.1. It is
open; by this theorem it implies the Collatz conjecture, and it is not known to follow from it.
This is the corollary above with the census above supplying the bound on the lengths. Its
hypothesis is stated without proof in a pull request to google-deepmind/formal-conjectures
(#9163, open when we looked). -/
theorem conjecture_of_isParadoxical_le_4614 (h : ∀ n j, IsParadoxical n j → n ≤ 4614) :
    ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- **Conditional on a conjecture of Rozier and Terracol.** If no paradoxical sequence starts above
4614 (their Conjecture 6.1, which is open), every paradoxical sequence has at most 25 bursts: this
is the census of bursts above with its hypothesis supplied. Under the same hypothesis the Collatz
conjecture itself already follows (`conjecture_of_isParadoxical_le_4614`). No argument here bounds
the bursts of all paradoxical sequences by a fixed number; the theorem says only what value such
a bound would have if the conjecture holds, where 25 is attained by the sequence from 3567. -/
theorem shortBursts_le_of_isParadoxical_le_4614 (h : ∀ n j, IsParadoxical n j → n ≤ 4614) :
    ∀ n j, IsParadoxical n j → shortBursts j n ≤ 25 := by
  sorry

/-- After `j` shortcut steps from `n`, with `q` odd steps among them, the result is `n` times
`3 ^ q / 2 ^ j` plus a remainder `E`, a fraction that the `+ 1` of the odd steps has built up
(the fractions in this comment are exact, not rounded). Rozier and Terracol (2026, Theorem 2.4)
bound it: `(3 ^ q - 2 ^ q) / 2 ^ j ≤ E ≤ (3 ^ q - 2 ^ q) / 2 ^ q`. This is their theorem with
the denominators cleared and without subtraction: the first part is the lower bound multiplied
by `2 ^ j`, the second the upper bound multiplied by `2 ^ j * 2 ^ q`. They state it for positive
`j` and `n`; it also holds for `n = 0` and for `j = 0`, where `q = 0`, `E = 0` and both bounds
are equalities. Their theorem also says for which parity patterns the bounds are attained; that
part is not stated here. The theorem has been formalized before, for other definitions: with
the cases of equality in R. Stephan's rwst/lean-code (`RT.E_bounds`, `RT.E_upper_bound_iff`,
`RT.E_lower_bound_iff`), and in whole numbers in visvirial/collatz-conjecture-lean
(`Collatz.RozierTerracol.lower_bound`, `upper_bound`). Both bounds are also in mmusson/collatz
for the remainder multiplied by `2 ^ j` (`Collatz.rho_bound`, and `Collatz.rhoW_lower` for the
parity word), and in Kino1994/collatz-terras-lean (Apache-2.0), in ℝ (`rt_thm24`). All of these
were read in source, not built or checked here. -/
theorem shortIter_remainder_bounds (n j : Nat) :
    3 ^ shortOdd j n * n + 3 ^ shortOdd j n ≤ 2 ^ j * shortIter j n + 2 ^ shortOdd j n ∧
    2 ^ shortOdd j n * (2 ^ j * shortIter j n + 2 ^ j) ≤
      3 ^ shortOdd j n * (2 ^ j + 2 ^ shortOdd j n * n) := by
  sorry

/-- A paradoxical sequence of `j` steps starts below `3 ^ j`. So there are only finitely many
paradoxical sequences of each length, as Rozier and Terracol note after their Corollary 4.4, and
the hypothesis of `conjecture_of_isParadoxical_bounded` says the same as "there are only finitely
many paradoxical sequences". The bound is crude but elementary (they bound the harmonic mean of
the odd terms instead): by their Theorem 2.4 the `+ 1` of the odd steps adds at most
`(3 ^ q - 2 ^ q) / 2 ^ q` to the result of `j` steps with `q` odd ones, and a paradoxical
sequence needs it to add at least `n * (2 ^ j - 3 ^ q) / 2 ^ j`. Its contrapositive follows from
`CC.descent_of_pow_three_num_odd_steps_lt` of rwst/lean-code (if `3 ^ q < 2 ^ j` and
`3 ^ j ≤ n` then `T^j(n) < n`), vendored in this repository's `Terras/`;
visvirial/collatz-conjecture-lean's `Collatz.imp_stopsBy` says the same for `j ≤ k` steps when
`3 ^ k ≤ n` (read in source, not built or checked here). The bound itself is also formalized in
tomato414941/truth-mines (MIT, a module merged on 12 December 2026 at commit 37a1288 and no
longer in its current tree), which proves `(2 ^ j - 3 ^ q) * n ≤ 2 ^ (j - q) * (3 ^ q - 2 ^ q)`
and `n ≤ 3 ^ j` (`paradoxical_start_upper_bound`, `paradoxical_start_le_pow_three`; read in
source, not built or checked here). -/
theorem isParadoxical_lt_three_pow (n j : Nat) (h : IsParadoxical n j) : n < 3 ^ j := by
  sorry

/-- The start `n` of a paradoxical sequence of `j` steps, `q` of them odd, satisfies
`n * (2 ^ j - 3 ^ q) / 2 ^ j ≤ (3 ^ q - 2 ^ q) / 2 ^ q` (exact fractions); the statement is this
inequality with the denominators cleared. Both subtractions are exact: `3 ^ q < 2 ^ j` by the
definition, and `2 ^ q ≤ 3 ^ q`. It is Rozier and Terracol's Theorem 2.4 (the remainder `E` of
`T^j(n) = 3 ^ q / 2 ^ j * n + E` is at most `(3 ^ q - 2 ^ q) / 2 ^ q`) combined with their
criterion for a paradoxical sequence, `0 < 1 - 3 ^ q / 2 ^ j ≤ E / n`. It keeps the factor
`2 ^ j - 3 ^ q` that the proof of `isParadoxical_lt_three_pow` above drops, and so implies that
bound; with the gap between powers of 2 and 3 it gives the much smaller bound
`isParadoxical_start_lt_gap` of `Challenge/Heavy.lean`. Equality with `3 ^ q < 2 ^ j` would need
a cycle whose window of `j` terms is all even terms followed by all odd terms. Among positive
numbers that happens only at `n = 2` (the window `2, 1`), by Steiner's theorem on circuits
(`circuit_eq_one` in `Challenge/Heavy.lean`), and the definition excludes it. It has been
formalized before as `paradoxical_start_upper_bound` of tomato414941/truth-mines (MIT, a module
merged on 12 December 2026 at commit 37a1288 and no longer in its current tree), which proves
`(2 ^ j - 3 ^ q) * n ≤ 2 ^ (j - q) * (3 ^ q - 2 ^ q)`, the same inequality divided by `2 ^ q`; read
in source, not built or checked here. -/
theorem isParadoxical_mul_gap_le {n j : Nat} (h : IsParadoxical n j) :
    2 ^ shortOdd j n * n * (2 ^ j - 3 ^ shortOdd j n) ≤
      2 ^ j * (3 ^ shortOdd j n - 2 ^ shortOdd j n) := by
  sorry

/-- The coefficient stopping time conjecture holds exactly when every paradoxical sequence falls
below its first term before it ends: the first term is never the least term. This is the
equivalence of the formulations C1 and C3 of Rozier and Terracol (2026, Section 1). A close
variant for first crossings only is `Cycles.CoeffExc.terras_iff` of Polik9000/Collatz-conjecture
(December 2026): the conjecture holds exactly when no `n ≥ 2` is at or above `n` at its
coefficient stopping time; read in source, not built or checked here. -/
theorem coefficientStoppingTime_iff_isParadoxical :
    CoefficientStoppingTimeConjecture ↔
      ∀ n j, IsParadoxical n j → ∃ i, i < j ∧ shortIter i n < n := by
  sorry

/-- The coefficient stopping time conjecture implies that `1 → 4 → 2 → 1` is the only cycle of
positive numbers. The least number of another cycle would be odd and above 2; its shortcut
trajectory would return to it with a coefficient below 1 and never fall below it. (Terras, 1976,
p. 252, and Lagarias, 1985, Section 2, with a proof along these lines; also Rozier and Terracol,
2026, Section 1. Both conjectures are open; this is the implication only.) This implication has
been formalized before: by O. J. Said Duran, graded by the number of runs
(`OcelotasCiclos.ciclo_exige`, October 2026, no license), by R. H. G. van Tol and M. Winkler
(`AcceleratedCollatz.no_cycle_of_widthIdentity`, druud/Collatz-but-stop-at-the-drop, MIT,
October 2026) and in Polik9000/Collatz-conjecture
(`Cycles.CoeffStopCycles.no_cycle_of_terrasForm_all`, December 2026); read in source, not built
or checked here. -/
theorem noNontrivialCycle_of_coefficientStoppingTime (h : CoefficientStoppingTimeConjecture) :
    NoNontrivialCycle := by
  sorry

/-- For a number above 1 whose trajectory reaches 1, the coefficient `3 ^ q / 2 ^ j` of its
shortcut trajectory eventually drops below 1 (in the terms of Rozier and Terracol's Definition
1.2: its coefficient stopping time is finite). At the moment the trajectory first falls below its
start, the coefficient is below 1. There is no hypothesis beyond the trajectory of this one
number; so if the Collatz conjecture holds, every coefficient stopping time is finite. It is
enough that no trajectory is unbounded: "every `n > 1` has `3 ^ q < 2 ^ j` for some `j`" is
equivalent to "no trajectory is unbounded", by O. J. Said Duran (2026, Theorem C(2) of *Injective
Collatz orbits*, in his Lean archive as `PerdicesMinimos.muroB_iff_sin_inyectivas`), with a
summability step that he credits to M. V. P. Garcia and F. A. Tal (1999); read in source, not
built or checked here, and not proved in this repository. -/
theorem exists_coefficient_lt_of_reachesOne (n : Nat) (hn : 1 < n) (h : ReachesOne n) :
    ∃ j, 3 ^ shortOdd j n < 2 ^ j := by
  sorry

/-- **Conditional on the coefficient stopping time conjecture.** If it holds, and the coefficient
of the shortcut trajectory of every number above 1 eventually drops below 1, then every positive
number reaches 1. By `exists_coefficient_lt_of_reachesOne` the second hypothesis follows from the
Collatz conjecture, so given the first hypothesis the two are equivalent. Both hypotheses are
open. We know of no proof that the coefficient stopping time conjecture follows from the Collatz
conjecture, or that it implies it; the sources cited here do not discuss either direction. The
second hypothesis is equivalent to "no trajectory is unbounded" (O. J. Said Duran, 2026, Theorem
C(2) of *Injective Collatz orbits*, formalized in his Lean archive as
`PerdicesMinimos.muroB_iff_sin_inyectivas`; the summability step is credited there to M. V. P.
Garcia and F. A. Tal, 1999; read in source, not built or checked here, and not proved in this
repository), so this theorem says that the first hypothesis and the absence of unbounded
trajectories imply the conjecture. -/
theorem conjecture_of_coefficientStoppingTime (h : CoefficientStoppingTimeConjecture)
    (hdrop : ∀ n, 1 < n → ∃ j, 3 ^ shortOdd j n < 2 ^ j) : ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- The coefficient stopping time conjecture holds for every number from 2 to `10 ^ 5`. The proof
is a computation checked inside Lean's kernel: the shortcut trajectory of every number in the
range that is `3 mod 4` is followed until it first falls below its start, and the coefficient is
checked not to drop below 1 before that; the other numbers fall below themselves after one step
(the even ones) or two (those that are `1 mod 4`), and before that step the coefficient is at
least 1. (Terras, 1976, showed the conjecture up to 250,000, from a direct check up to 868 and his
table of bounds; Garner, 1981, checked it up to 1,150,000, as quoted by Rozier and Terracol, whose
Corollary 5.4 extends it to `2.8 * 10 ^ 19` with their census of paradoxical sequences. Those are
computations outside any proof assistant. A stronger form has been machine-checked elsewhere:
visvirial/collatz-conjecture-lean proves in Lean, by kernel computation, that every `n ≥ 2`
falls below itself by step `j` whenever `3 ^ q < 2 ^ j` with `j < 17087915`
(`CollatzBig.Big40.stops_at_coeff_stop`; the form with `j < 301994`,
`CollatzBig.Ext.stops_at_coeff_stop`, is also in LeanPool). Either contains this statement, as
the coefficient of every number in this range drops below 1 within 135 steps. Larger ranges of
this statement are kernel-checked too: 2 to 4,912,740 in O. J. Said Duran's repository
(`OcelotasResiduosFinito.existe_descenso_finito`) and 2 to 583,014 in
Polik9000/Collatz-conjecture (`Cycles.CoeffStop.small_all`). R. Stephan's rwst/lean-code derives
Corollary 5.4 itself, with the computations it rests on as cited axioms (`RT.cst_below`). All of
these were read in source, not built or checked here.) -/
theorem coefficientStoppingTime_of_le (n j : Nat) (hn : 1 < n) (hle : n ≤ 100000)
    (h : 3 ^ shortOdd j n < 2 ^ j) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  sorry

/-- **Conditional on a conjecture of Rozier and Terracol.** If no paradoxical sequence starts
above 4614 (their Conjecture 6.1, which is open), the coefficient stopping time conjecture holds.
They note that their conjecture is stronger than this one and than the Collatz conjecture. The
paradoxical sequences that start at 4614 or below are covered by the range above. -/
theorem coefficientStoppingTime_of_isParadoxical_le_4614
    (h : ∀ n j, IsParadoxical n j → n ≤ 4614) : CoefficientStoppingTimeConjecture := by
  sorry

/-- A trajectory of a positive number that avoids one class modulo 4 reaches 1. Put the other
way round, as Yolcu, Aaronson and Heule (2023, Theorem 4.9) state it: a trajectory that never
reaches 1 contains numbers of all four classes modulo 4. A trajectory that reaches 1 runs
through `1, 4, 2` forever, so for the classes 0, 1 and 2 this says that no trajectory of a
positive number avoids them at all; the class 3 is avoided by trajectories that reach 1, such as
`5, 16, 8, 4, 2, 1, …`. Their proof is automated (termination proofs for string rewriting
systems by matrix interpretations, found with a SAT solver), and they note that it is not
difficult by hand; the one here is by hand, from which classes can follow which. The hypothesis
`r < 4` is needed: for `r ≥ 4` the hypothesis `h` holds for every `n`. For the class 1 it is
contained in H. Nashida's `Collatz.yah_univ2_412a` (harappa/collatz-matrix-interpretation-barriers,
Apache-2.0; see `reachesOne_of_forall_iter_mod_eight_ne_one_five`; read in source, not built or
checked here). On paper, K. Monks, K. G. Monks, K. M. Monks and M. Monks (2013, Tables 1 and
2) have the classes 1 and 2 for divergent trajectories and nontrivial cycles, and the class 3
for divergent trajectories. We found no earlier formal statement for the classes 0, 2 and 3 in
the sources we searched. -/
theorem reachesOne_of_forall_iter_mod_four_ne (n r : Nat) (hn : 0 < n) (hr : r < 4)
    (h : ∀ k, iter k n % 4 ≠ r) : ReachesOne n := by
  sorry

/-- A trajectory of a positive number that avoids one of the classes 2, 3, 4 and 6 modulo 8
reaches 1. Put the other way round, as Yolcu, Aaronson and Heule (2023, Theorem 4.10) state it:
a trajectory that never reaches 1 cannot avoid any of these classes. For 2 and 4 this says that
no trajectory of a positive number avoids them at all, since `1, 4, 2` repeats; 3 and 6 are
avoided by trajectories that reach 1, such as that of 5. Their proof is automated; they note that
it is not difficult by hand. For the classes 0, 1, 5 and 7 the question is open (part "Open";
the class 0 is not listed there because it follows from the class 5). On paper, Monks et al.
(2013, Table 2) show that every divergent shortcut trajectory visits 3 and 6 modulo 8. We found
no earlier formal statement of this theorem in the sources we searched. -/
theorem reachesOne_of_forall_iter_mod_eight_ne (n r : Nat) (hn : 0 < n)
    (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) (h : ∀ k, iter k n % 8 ≠ r) : ReachesOne n := by
  sorry

/-- A trajectory of a positive number that avoids both classes 1 and 5 modulo 8 reaches 1.
The two classes together are the class 1 modulo 4, so this is Theorem 4.9 of Yolcu, Aaronson and
Heule (2023) for that class, and a case of `reachesOne_of_forall_iter_mod_four_ne`; they also
list it, with the pair 1 and 7, in the text before their Conjecture 4.14, as proved by hand and
automatically. A trajectory that reaches 1 visits 1, so the statement says that no trajectory of
a positive number avoids both classes. It has been formalized before in a stronger form:
H. Nashida's harappa/collatz-matrix-interpretation-barriers (Apache-2.0, 2026) proves that the
shortcut trajectory of an `n ≥ 1` that never reaches 1 visits 5 modulo 8 or 9 modulo 16
(`Collatz.yah_univ2_412a`), which contains this statement; read in source, not built or checked
here. On paper it is in Monks et al. (2013, Table 1), through a computed bound on cycle
lengths. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_one_five (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 1 ∧ iter k n % 8 ≠ 5) : ReachesOne n := by
  sorry

/-- A trajectory of a positive number that avoids both classes 1 and 7 modulo 8 reaches 1.
Yolcu, Aaronson and Heule (2023, in the text before Conjecture 4.14) say that they proved it, by
hand and automatically, without giving the proof. A trajectory that reaches 1 visits 1, so the
statement says that no trajectory of a positive number avoids both classes. The proof here: an
odd term above 1 of such a trajectory is `≡ 3` or `≡ 5 (mod 8)`; one `≡ 5` is below itself three
steps later, one `≡ 3 (mod 16)` six steps later, and one `≡ 11 (mod 16)` would be followed two
steps later by a term `≡ 1 (mod 8)`. It has been formalized before in a stronger form:
Nashida's `Collatz.yah_univ2_411a` (same repository as for the theorem above): the shortcut
trajectory of an `n ≥ 1` that never reaches 1 visits 1 modulo 8 or 15 modulo 64; read in
source, not built or checked here. For divergent trajectories it is on paper in Monks et al.
(2013, Table 2). -/
theorem reachesOne_of_forall_iter_mod_eight_ne_one_seven (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 1 ∧ iter k n % 8 ≠ 7) : ReachesOne n := by
  sorry

/-- The open statement for the classes 5 and 7 modulo 8 (Conjecture 4.14 of Yolcu, Aaronson and
Heule, `reachesOne_of_forall_iter_mod_eight_ne_five_seven` in the part "Open", here with its
variables bound) holds exactly when the partial map `H` of the same authors (`YahHStep`:
`v ↦ 3v/4` for `v ≡ 0 (mod 4)`, `v ↦ (9v + 1)/8` for `v ≡ 7 (mod 8)`, undefined otherwise) has
no infinite orbit from a positive start: there is no sequence `f 0, f 1, …` with `f 0 > 0` in
which `H` sends each term to the next. This is the convergence of `H` in the sense of the paper.
It is their Proposition 4.15, which they prove in one paragraph; the proof here is formal. Through
`n = 8 * v + 1`, a step `v ↦ 3v/4` is three steps of the trajectory of `n`, through the classes
`1, 4, 2` modulo 8, and a step `v ↦ (9v + 1)/8` is five, through `1, 4, 6, 3, 2`; where `H` is
undefined the trajectory meets 5 or 7 within five steps. A trajectory of a positive number that
avoids 5 and 7 halves down to its odd part, which is `≡ 1` or `≡ 3 (mod 8)`, and from `≡ 3` two
steps lead to a term `≡ 1 (mod 8)`; so it reaches a term `8 * v + 1`, which is 1 if `v = 0`, and
otherwise `H` is defined along the whole orbit of `v`. Conversely, an infinite orbit from
`v > 0` makes the trajectory of `8 * v + 1` avoid 5 and 7 without ever reaching 1.

The hypothesis `0 < f 0` is needed: the constant sequence 0 is an infinite orbit (`0` is a fixed
point of `H`, the cycle `1 → 4 → 2 → 1` seen through `n = 8 * v + 1`). The right side is not true
for a trivial reason either: from `4 ^ N` there is an orbit of `N` steps,
`4 ^ N ↦ 3 * 4 ^ (N - 1) ↦ … ↦ 3 ^ N`, for every `N`; and orbits do stop, for example `7 ↦ 8 ↦ 6`.
The avoidance hypothesis includes the start (`k = 0`), as in the open statement. Read on the
integers, both sides fail, and at the same place: `H (-1) = -1`, and `n = -7` lies on the cycle
`-5 → -14 → -7 → -20 → -10 → -5`, which avoids 5 and 7 modulo 8 without reaching 1; so a proof of
either side must use that the numbers are positive. O. J. Said Duran's files (a public repository
with no license; read in source, nothing copied) define `H` in Lean as an option-valued function
with its iteration, characterize its graph by the same pair of conditions as `YahHStep` (a theorem
`caracterizacion`), and prove the runs of each branch and the affine identity of the return map with
one run of each kind; they have no equivalence with the statement for 5 and 7. H. Nashida reports
following every orbit of `H` from a start below `2 ^ 88`
(harappa/collatz-matrix-interpretation-barriers; read, not checked here), and freelan_lab's
collatz_186 v2 in the rStation Collatz collection (23 November 2026; reviewed by that site's agents,
not refereed) reports a computation by which the trajectory of every start below `2 ^ 129` reaches 1
or meets the class 7 modulo 8. We found no earlier formal proof of the equivalence in the sources we
searched. It says nothing about whether the orbits of `H` are finite; the statement for 5 and 7
stays open. -/
theorem fiveSeven_iff_yahHStep :
    (∀ n, 0 < n → (∀ k, iter k n % 8 ≠ 5 ∧ iter k n % 8 ≠ 7) → ReachesOne n) ↔
      ∀ f : Nat → Nat, 0 < f 0 → ¬ ∀ k, YahHStep (f k) (f (k + 1)) := by
  sorry

/-- **Conditional on Rozier's lower bound hypothesis.** Suppose there is a constant `C` such that
every positive `n` whose first `j` shortcut terms have `q` odd ones satisfies
`n ≥ j ^ (-C) * 2 ^ ((1 - H (q / j)) * j)`, with `H` the binary entropy function, except for
`n = j = 1` (`LowerBoundHypothesis`). Then every positive number reaches 1. This is Lemma 3.1 of
O. Rozier (2017); the hypothesis is his Hypothesis 2.3. A weaker hypothesis suffices, and this
has been formalized before: O. J. Said Duran (2026, Lean, in a public repository with no license)
proves that the bound at four fixed proportions of odd terms, 228 out of every 366, 351, 329 or
294, already implies the conjecture (`CuatroNiveles.desde_lbh`; read in source, not built or
checked here).

The hypothesis is open. It is much stronger than the conjecture: it bounds how small a number can
be for its parity pattern, and so, by Rozier's Theorem 4.1, the number of steps a trajectory
takes to reach 1, by `41.68 * log n + O(log log n)`, which the conjecture alone does not give. So
we know of no way to derive it from the conjecture. His computations up to `10 ^ 9` need
`C ≥ 0.98` (at `n = 319804831`, `j = 91`); the family with exactly one even term needs
`C > 1.19` (O. J. Said Duran, 2026: `n = 2 ^ 500108 * A - 1` with `j = 643921`; see
`entropyBound_one_or_isMuHit` in `Challenge/Analytic.lean`); and it fails for `C = 0` (at
`n = 3`, `j = 2`). The proof uses it only where `n` is the least term of a trajectory that never
reaches 1, so `n ≥ 3`: there more than 57 % of the terms are odd, and the bound grows without
limit as `j` does. -/
theorem conjecture_of_lowerBoundHypothesis (h : LowerBoundHypothesis) :
    ∀ n, 0 < n → ReachesOne n := by
  sorry

/-- Rozier (2017), Lemma 2.4, the lower bound: if `q` of the first `j` shortcut terms of a
positive number `n` are odd, then `2 ^ j ≤ 4 ^ q * n`. For `2 * q ≤ j` this says
`n ≥ 2 ^ (j - 2 * q)`; for larger `q` it says nothing. The reason: an odd step at most doubles,
an even step halves, and the term after the `j` steps is at least 1. mmusson/collatz proves the
stronger `2 ^ j * T^j(n) ≤ 4 ^ q * n` (`Collatz.two_pow_mul_T_iter_le`), from which this follows
since `T^j(n) ≥ 1`; read in source, not built or checked here. -/
theorem two_pow_le_four_pow_shortOdd_mul (n j : Nat) (hn : 0 < n) :
    2 ^ j ≤ 4 ^ shortOdd j n * n := by
  sorry

/-- Rozier (2017), Lemma 2.4, attainment: the first `k + 2 * q` shortcut terms of `2 ^ k` have
exactly `q` odd ones (`k` halvings down to 1, then `1, 2, 1, 2, …`). With the theorem above: for
`2 * q ≤ j`, the least positive number whose first `j` terms have exactly `q` odd ones is
`2 ^ (j - 2 * q)`, which is Rozier's `min I₀(j, q) = 2 ^ (j - 2q)`. -/
theorem shortOdd_two_pow (k q : Nat) : shortOdd (k + 2 * q) (2 ^ k) = q := by
  sorry

/-- Rozier's bound holds with `C = 0` on the family of parity patterns with at most half of their
terms odd: if `q` of the first `j` shortcut terms of a positive `n` are odd and `2 * q ≤ j`, then
`EntropyBound 0 n j`. This is Rozier's remark before his Lemma 2.4 (2017): that lemma together
with `H (x) ≥ 2 * x` for `x ≤ 1 / 2`, which holds because `H` is concave.

These patterns are far from the ones that matter for the conjecture. A trajectory that starts
above 2 and never falls below its start has more than 57 % of its terms odd (the proof of
`conjecture_of_lowerBoundHypothesis`), and the pairs at which Rozier's computations up to `10 ^ 9`
need `C > 0` have from 67 % to 97 % of their terms odd (his Table 1). -/
theorem entropyBound_zero_of_two_mul_shortOdd_le (n j : Nat) (hn : 0 < n)
    (h : 2 * shortOdd j n ≤ j) : EntropyBound 0 n j := by
  sorry

/-- Rozier (2017), Theorem 2.6, first part: if the shortcut terms `n, T n, …, T^j n` of `n`,
`j > 0`, are all different and `q` of the first `j` are odd, then
`n ≥ j ^ (-1/6) * 2 ^ j / 3 ^ q`; in whole numbers, `2 ^ (6 * j) ≤ j * 3 ^ (6 * q) * n ^ 6`.
Rozier also assumes `1 ≤ q < j` and `q / j ≤ 1 / log₂ 3`; the proof here does not need them.
Such an `n` is positive, since 0 is a fixed point, so no hypothesis `n > 0` is needed.

The terms must be different: from `n = 4` the six steps `4, 2, 1, 2, 1, 2, 1` would violate the
bound. It is strong only far below the line `3 ^ q = 2 ^ j`; near it, where the patterns that
matter for the conjecture are, it says little more than `n ≥ j ^ (-1/6)`. B. Nikzad, K. Frinkle
and F. Bagherzadeh (2026, preprint hexagonmath.org 2611.00033, not formalized) bound the product
of `1 + 1 / (3 * m)` over the odd terms `m` of a stretch whose terms before the last are distinct
and above 1 by `4 / 3` (their Theorem 2.22, whose proof uses a published record of delays below
`2.8 * 10 ^ 19`); by our reading that gives `n > (3 / 4) * 2 ^ j / 3 ^ q` for such stretches. -/
theorem two_pow_le_of_distinct (n j : Nat) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n) :
    2 ^ (6 * j) ≤ j * 3 ^ (6 * shortOdd j n) * n ^ 6 := by
  sorry

/-- Rozier (2017), Theorem 2.6, second part: if moreover
`3 ^ q * q ^ q * (j - q) ^ (j - q) ≤ j ^ j`, then `n ≥ j ^ (-1/6) * 2 ^ ((1 - H (q / j)) * j)`;
in whole numbers, `(2 ^ j * q ^ q * (j - q) ^ (j - q)) ^ 6 ≤ j * (n * j ^ j) ^ 6`. The extra
condition says `H (q / j) ≥ (q / j) * log₂ 3`, which holds exactly when
`q / j ≤ r_H = 0.6090…`, Rozier's condition. So on sequences with all terms different and at most
60.9 % of them odd, the bound of the lower bound hypothesis holds with `C = 1/6`. -/
theorem entropy_le_of_distinct (n j : Nat) (hj : 0 < j)
    (hd : ∀ a b, a < b → b ≤ j → shortIter a n ≠ shortIter b n)
    (hH : 3 ^ shortOdd j n * shortOdd j n ^ shortOdd j n * (j - shortOdd j n) ^ (j - shortOdd j n)
      ≤ j ^ j) :
    (2 ^ j * shortOdd j n ^ shortOdd j n * (j - shortOdd j n) ^ (j - shortOdd j n)) ^ 6
      ≤ j * (n * j ^ j) ^ 6 := by
  sorry

/-- If the first `j` shortcut terms of `n` are all odd, then `n ≥ 2 ^ j - 1`: each odd step sends
`n + 1` to `3 * (n + 1) / 2`, so `2 ^ j` divides `n + 1`. The bound is attained: Rozier (2017,
Section 2.2) notes that `2 ^ j - 1` is the only such number up to `2 ^ j` (that part is not stated
here). The divisibility is `Paradoxical.two_pow_dvd_succ_of_odd_run` of rwst/lean-code (with
`p = 0`), and visvirial/collatz-conjecture-lean has the identity
`2 ^ j * (T^j(n) + 1) = 3 ^ j * (n + 1)` along a run of odd terms (`Collatz.odd_run`); read in
source, not built or checked here. -/
theorem two_pow_le_add_one_of_shortOdd_eq (n j : Nat) (h : shortOdd j n = j) :
    2 ^ j ≤ n + 1 := by
  sorry

/-- Rozier's bound holds with `C = 1` on the patterns with every term odd, for every pair other
than `n = j = 1`. Rozier (2017, Section 2.3) computes that these patterns alone need
`C ≥ log (4 / 3) / log 2 = 0.415…` (at `n = 3`, `j = 2`), and Rozier (2023, Section 1) lists the
case `q = j` among those where the hypothesis is known to hold. No hypothesis `n > 0` is needed:
for `j > 0` the first term of such a pattern is odd. -/
theorem entropyBound_one_of_shortOdd_eq (n j : Nat) (hj : 0 < j)
    (h1 : ¬ (n = 1 ∧ j = 1)) (h : shortOdd j n = j) : EntropyBound 1 n j := by
  sorry

/-- **Patterns with exactly one even term.** Exactly one of the first `j` shortcut terms
`n, shortStep n, …` of `n` is even (`shortOdd j n + 1 = j`, the case `q = j - 1`) exactly when
`3 ^ k * (n + 1) + 2 ^ k` is a multiple of `2 ^ j` for some `k < j`; in the proof, `k` is the
position of the even term. The first `k` terms are odd, so `n + 1 = 2 ^ k * A`, and the even
term is `3 ^ k * A - 1`; the `j - k - 1` odd terms after it make `3 ^ k * A + 1` a multiple of
`2 ^ (j - k)`.

This is Rozier's congruence `n ≡ -1 - (2 / 3) ^ k (mod 2 ^ j)` (2019, Example 2 on p. 4, quoted
as congruence (7) of his 2023 paper), multiplied by `3 ^ k` as in his proof of Lemma 2.2 (2023).
The characterization is formalized in O. J. Said Duran's public repository (2026, no license;
`CasoRozier.patron` and `UnParRozier.terna`, in the form `n + 1 = 2 ^ k * a`,
`3 ^ k * a + 1 = 2 ^ l * b`); read in source, not built or checked here. Rozier
(2017, Lemma 6.1) lists the `j` solutions up to `2 ^ j` explicitly: `2 ^ j - 2` for `k = 0`, and
`(2 / 3) ^ k * (b * 2 ^ (j - k) - 1) - 1` with `b = 2 ^ (-(j - k)) mod 3 ^ k` for `1 ≤ k < j`; that
list is not stated here. The statement covers every `n` and every `j`; for `j = 0` both sides are
false. -/
theorem shortOdd_add_one_eq_iff (j n : Nat) :
    shortOdd j n + 1 = j ↔ ∃ k, k < j ∧ (3 ^ k * (n + 1) + 2 ^ k) % 2 ^ j = 0 := by
  sorry

/-- Rozier (2017, Lemma 6.1, the lower bound): if exactly one of the first `j` shortcut terms of
`n` is even, then `n ≥ 2 ^ (j / (1 + log₂ 3)) - 2`. Here it is written without real numbers: for
all `a` and `c` with `3 ^ a ≤ 2 ^ c`, that is `c / a ≥ log₂ 3`, `2 ^ (a * j) ≤ (n + 2) ^ (a + c)`.
The fractions `⌈a * log₂ 3⌉ / a` tend to `log₂ 3` from above, so these inequalities together say
exactly `(n + 2) ^ (1 + log₂ 3) ≥ 2 ^ j`, which is Rozier's bound. With `a = 41` and `c = 65` it
reads `n + 2 ≥ 2 ^ (41 * j / 106)`, and
`41 / 106 = 0.38679…` against `1 / (1 + log₂ 3) = 0.38685…`. Rozier states it for `j ≥ 2` and
`1 ≤ n ≤ 2 ^ j`; it holds for every `n` and `j`. The proof is his: with `k` the position of the
even term, `2 ^ k ≤ n + 1` and `2 ^ j ≤ 3 ^ k * (n + 1) + 2 ^ k ≤ 3 ^ k * (n + 2)`.

The bound is weak, as Rozier says ("quite weak compared to LBH"): it grows like `2 ^ (0.387 * j)`,
while every number of the family is above `2 ^ (j + 1) / (3 * j ^ 2) - 1` unless a `μ`-hit, a
rare kind of `abc` triple, turns up (Rozier 2023, Theorem 4.1: `two_pow_succ_lt_or_isMuHit` in
`Challenge/Analytic.lean`). A far stronger bound without an explicit constant,
`n ≥ K (δ) * 2 ^ ((1 - δ) * j)` for every `δ > 0`, is Rozier's Theorem 2.1 (2023) from the `abc`
conjecture; O. J. Said Duran (2026) derives it in Lean for `j ≥ 2` and `0 < n < 2 ^ j`
(`UnParRozier.un_par`), from openai/math's Lean proof of `abc` in the form "for every `ε > 0`
some `K > 0` with `c ≤ K * rad (a * b * c) ^ (1 + ε)`", which names no value of `K`. That
repository says that its "manuscripts and supporting proof artifacts" were produced by an
unnamed internal OpenAI model; we know of no refereed version. Neither was built or checked
here. The bound here is explicit and holds for every `n`.
Both concern this one family only, and give neither the lower bound hypothesis nor anything
about cycles. The family itself is far from the patterns that matter: with `q = j - 1` odd
terms and `j ≥ 3`, `3 ^ q` is above `2 ^ j`, and far above as `j` grows; its members grow, so
it says nothing about the patterns near the line `3 ^ q = 2 ^ j`, the ones that matter for
descent and for cycles. -/
theorem two_pow_mul_le_of_shortOdd_add_one_eq (n j a c : Nat) (h : shortOdd j n + 1 = j)
    (hac : 3 ^ a ≤ 2 ^ c) : 2 ^ (a * j) ≤ (n + 2) ^ (a + c) := by
  sorry

/-- No shortcut trajectory that starts at or below `10 ^ 5` ever goes above 785,412,368. The bound
is attained: the shortcut trajectory of 77671 reaches it after 39 steps. The proof is a
computation checked inside Lean's kernel: the trajectory of every number in the range is followed
until it first falls below its start, every term on the way is compared with the bound, and the
rest of the trajectory starts from a smaller number. (Tables of record trajectories computed
outside any proof assistant, which Rozier and Terracol use in their Section 5, go far beyond
`10 ^ 5`; this statement is the part that is machine-checked here.) The bound agrees with
T. Oliveira e Silva's table of maximum excursions of the shortcut map (77,671 reaches
785,412,368; the next record holder is 113,383). We found no earlier machine-checked statement
of it in the sources we searched. -/
theorem shortIter_le_of_le (n k : Nat) (hn : n ≤ 100000) : shortIter k n ≤ 785412368 := by
  sorry

/-- No trajectory that starts at or below `10 ^ 5` ever goes above 1,570,824,736. The bound is
attained: the trajectory of 77671 reaches it after 71 steps. It is twice the bound of the
shortcut map above, because a term of this trajectory that is not a term of the shortcut
trajectory is `3 * x + 1` for an odd shortcut term `x`, and half of it is the next shortcut
term. The bound agrees with OEIS A006884 and A006885, computations outside any proof assistant.
We found no earlier machine-checked statement of it in the sources we searched. -/
theorem iter_le_of_le (n k : Nat) (hn : n ≤ 100000) : iter k n ≤ 1570824736 := by
  sorry

/-- A paradoxical sequence of fewer than 1539 steps has, among its first `j` terms, one that is at
most `10 ^ 5`. If all of them were above `10 ^ 5`, each odd shortcut step would multiply by at
most `(3 + 1 / 100001) / 2`, and the computation behind `cycle_length_ge` shows that the sequence
would then need at least 971 odd steps and 1539 steps in all. This is the first step of Rozier
and Terracol's proof of their Theorem 5.3 (2026), with the verified range in place of the floor
113,383 that they take from published tables of record trajectories; the numbers 1539 and 971
come out the same there. R. Stephan's rwst/lean-code formalizes this step with the table and the
crossing computation as cited axioms (`RT.maxexc_record_m0`, `RT.H_cross_j0`; read in source, not
built or checked here). -/
theorem isParadoxical_exists_le_of_length_lt (n j : Nat) (hj : j < 1539)
    (h : IsParadoxical n j) : ∃ i, i < j ∧ shortIter i n ≤ 100000 := by
  sorry

/-- A paradoxical sequence of fewer than 1539 steps starts at or below 785,412,368. Its last term is
at least its first, and it lies on the trajectory of a number up to `10 ^ 5` (the theorem above),
which never goes above 785,412,368 (`shortIter_le_of_le`). For lengths from 19 to 1538 this improves
on the bound `3 ^ j` of `isParadoxical_lt_three_pow`. The bound is far from the truth as far as
anyone knows: Rozier and Terracol (2026, Theorem 5.3) prove that no paradoxical sequence has from 93
to 301,993 steps, and that the 593 they list, which start at 4614 or below, are the only ones that
start below `2.8 * 10 ^ 19`, from their own search up to `10 ^ 9` and published tables of record
trajectories, computations outside any proof assistant. R. Stephan's rwst/lean-code derives their
Theorem 5.3 with the computations it rests on as cited axioms (`RT.theorem_5_3`; read in source, not
built or checked here). -/
theorem isParadoxical_le_of_length_lt (n j : Nat) (hj : j < 1539) (h : IsParadoxical n j) :
    n ≤ 785412368 := by
  sorry

/-- If the first `j` shortcut steps from `n` end at or above `n`, and at most `R` bursts (maximal
runs of odd terms, `shortBursts`) occur among the first `j` terms, then each of the terms
`n, …, shortIter j n` bounds each other one: `(T ^ k (n) + 1) ^ (5 ^ R) ≤ (T ^ i (n) + 1) ^ (8 ^ R)`
for all `i, k ≤ j`. So `log (y + 1)` grows by at most the factor `(8 / 5) ^ R` from the least of
these terms to the greatest. Nothing else is assumed; `n` may be 0, 1 or 2.

The method and its key inequality are known. Along a burst of `a` odd terms from `x`, `2 ^ a`
divides `x + 1` and each odd step multiplies `x + 1` by `3 / 2`; with `3 ^ 5 ≤ 2 ^ 8` the term
`x'` at the end satisfies `(x' + 1) ^ 5 ≤ (x + 1) ^ 8`, and even steps only halve. This is the
method of Simons and de Weger (2005) for cycles with a given number of local minima. Rozier and
Terracol (Remark 5.5) propose, following a suggestion of J. Simons, to approach the coefficient
stopping time conjecture through sequences with a fixed number of local maxima, which up to the
ends of a stretch is its number of bursts; their Lemma A.1 is the case of one. The inequality is
a step inside M. Musson's `runs_growth` (mmusson/collatz,
`papers-lean/simons-de-weger-2005/RunGrowth.lean`), which bounds the odd steps of any stretch
that starts at a run of odd terms by `log (x + 1)` and the number of runs, and which he uses for
cycles and attributes to Simons and de Weger and to C. Hercher (2023; he cites Lemma 14, and the
one-run inequality is Lemma 20 of the journal version). It is also
Lemma 3.1 of O. J. Said Duran's preprint (2026) raised to the fifth power, as his "binary sieve"
does; he states the lemma up to the coefficient stopping time and notes that it holds along any
orbit. What is done here is to apply it to a stretch that ends at or above its start and whose
least term may lie inside it. That term is never preceded by an odd term (for the least term of
a cycle this is Musson's `pred_even_of_min`), so no burst is counted on both sides of it, and the
exponent is `R`, not `R + 1`. It cannot be `R - 1` in general: from 31 the first five terms are
odd, there is one burst, and the stretch ends at 242, with `242 + 1 > 31 + 1`; from 27 the first
eight terms have two bursts and the stretch ends at 242, with `(242 + 1) ^ 5 > (27 + 1) ^ 8`.

For paradoxical sequences a bound of this kind was stated earlier, on paper, in the public
repository Polik9000/Collatz-conjecture (Phase 3, December 2026, Theorem 5.2; not refereed, no
license, not formalized; read in source): with `k` bursts, `n + 1 ≤ (T ^ s (n) + 1) ^ (θ ^ k)`,
`θ = log₂ 3`, for a small term `T ^ s (n)` at which the sequence is split as it is here at the
least term, an exponent better than `(8 / 5) ^ R`. The form here, every term against every other
for any stretch that ends at or above its start, is not stated there; for cycles the same method
gives the corresponding bounds in the work cited. -/
theorem shortIter_growth_of_shortBursts_le {n j R i k : Nat} (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) (hk : k ≤ j) :
    (shortIter k n + 1) ^ 5 ^ R ≤ (shortIter i n + 1) ^ 8 ^ R := by
  sorry

/-- The length bound that goes with the theorem above: if `0 < n ≤ shortIter j n` and at most `R`
bursts occur among the first `j` terms, then `2 ^ (j * 5 ^ R) ≤ (T ^ i (n) + 1) ^ ((2 * R + 1) *
8 ^ R)` for every `i ≤ j`. Taking logarithms, `j ≤ (2 * R + 1) * (8 / 5) ^ R * log₂ (y + 1)` for
every term `y` of the stretch, the least one included. The `j` terms fall into at most `2 * R + 1`
runs of odd and of even terms; a run of `L` odd terms from `y` has `2 ^ L ≤ y + 1`, and a run of
`L` even terms from `y` has `2 ^ L ≤ y`; and the theorem above bounds every `y + 1`. The same
count of runs is in R. Stephan's `shape_excursion_bound` (rwst/lean-code), as a pigeonhole over
the runs. The hypothesis `0 < n` is needed: from 0 every term is 0.

So a bound on the least term of a stretch with few bursts bounds its length. For paradoxical
sequences the third list takes the bound from the gap between powers of 2 and 3
(`isParadoxical_length_of_shortBursts_le`). -/
theorem two_pow_le_of_shortBursts_le {n j R i : Nat} (hn : 0 < n) (hle : n ≤ shortIter j n)
    (hR : shortBursts j n ≤ R) (hi : i ≤ j) :
    2 ^ (j * 5 ^ R) ≤ (shortIter i n + 1) ^ ((2 * R + 1) * 8 ^ R) := by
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

/-- **Terras's coefficient stopping time conjecture** (1976, Conjecture 2.9, as quoted by Rozier
and Terracol, who report that Lagarias named it in 1985): for every number `n ≥ 2` the stopping
time, the first time the shortcut trajectory is below `n`, equals the coefficient stopping time,
the first time the coefficient `3 ^ q / 2 ^ j` is below 1 (both may be infinite). It implies
that there is no cycle other than the known one (`noNontrivialCycle_of_coefficientStoppingTime`).
We know of no proof that it follows from the Collatz conjecture, or that it implies it; the
sources cited here do not discuss either direction. -/
theorem coefficientStoppingTime : CoefficientStoppingTimeConjecture := by
  sorry

/-- **Open: the class 1 modulo 8** (Yolcu, Aaronson and Heule, 2023, Conjecture 4.11). A
trajectory of a positive number that avoids the class 1 modulo 8 reaches 1. A trajectory that
reaches 1 visits 1, so this says that every trajectory of a positive number visits the class 1
modulo 8. It is a consequence of the Collatz conjecture (it has the same conclusion under an
extra hypothesis) that is itself open, and it is not known to imply the conjecture. The authors
propose it, with the next three statements, as a test for automated methods that should be
easier than the conjecture, and they offer a reward of 500 dollars for resolving any of
Conjectures 4.11 to 4.13 (the text does not say whether it extends to 4.14). Open as of their
publication in 2023; a failure of it would be a trajectory that never reaches 1. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_one (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 1) : ReachesOne n := by
  sorry

/-- **Open: the class 5 modulo 8** (Yolcu, Aaronson and Heule, 2023, Conjecture 4.12; reward
offered, open as of 2023). A trajectory of a positive number that avoids the class 5 modulo 8
reaches 1. A consequence of the Collatz conjecture that is itself open. Among trajectories that
reach 1, only those of the powers of 2 avoid the class (an observation made here, not in the
paper): from any other number the last odd term above 1 is an `x` with `3 * x + 1` a power of 2
of at least 16, so `x ≡ 5 (mod 16)`. So the statement says that only the powers of 2 have
trajectories that avoid the class 5 modulo 8. The authors leave out the class 0 because it follows
from this one: 5 is always followed by 0, so a trajectory that avoids 0 also avoids 5. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_five (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 5) : ReachesOne n := by
  sorry

/-- **Open: the class 7 modulo 8** (Yolcu, Aaronson and Heule, 2023, Conjecture 4.13; reward
offered, open as of 2023). A trajectory of a positive number that avoids the class 7 modulo 8
reaches 1. A consequence of the Collatz conjecture that is itself open. Many trajectories that
reach 1 avoid the class, such as those of 1, 3 and 5. -/
theorem reachesOne_of_forall_iter_mod_eight_ne_seven (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 7) : ReachesOne n := by
  sorry

/-- **Open: the classes 5 and 7 modulo 8 together** (Yolcu, Aaronson and Heule, 2023,
Conjecture 4.14, open as of 2023). A trajectory of a positive number that avoids both classes 5
and 7 modulo 8 reaches 1. It follows from each of the two statements above, and from the Collatz
conjecture, and is itself open; the authors note that the same statement for the pairs 1 and 5,
and 1 and 7, is proved (and it is proved here, above). As for the class 5 alone, among
trajectories that reach 1 only those of the powers of 2 avoid both classes (again an
observation made here). The authors restate it as the convergence of the partial map
`n ↦ 3n/4` for `n ≡ 0 (mod 4)`, `n ↦ (9n + 1)/8` for `n ≡ 7 (mod 8)` (their Proposition 4.15). -/
theorem reachesOne_of_forall_iter_mod_eight_ne_five_seven (n : Nat) (hn : 0 < n)
    (h : ∀ k, iter k n % 8 ≠ 5 ∧ iter k n % 8 ≠ 7) : ReachesOne n := by
  sorry

end Collatz
