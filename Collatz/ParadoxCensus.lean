/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Paradox

/-!
# A census of paradoxical sequences

Every paradoxical sequence that starts at a number up to `10 ^ 4` starts at a number up to 4614
and has at most 92 steps (`isParadoxical_le_of_le`). Both bounds are attained
(`Collatz/Witnesses.lean`). Rozier and Terracol list all 593 of these sequences and prove, from
their own search and published tables of record trajectories, none of it machine-checked, that
no other starts below `2.8 * 10 ^ 19`; they conjecture that there is no other at all. Together
with their Corollary 3.3 that conjecture gives the Collatz conjecture
(`conjecture_of_isParadoxical_le_4614`).

The census is a computation checked inside Lean's kernel (`decide +kernel`): a checker follows
each trajectory down to 1 or 2, after which no term can be at or above a start above 2, and
looks at every step for a paradoxical sequence longer than allowed.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

theorem shortIter_succ' (j n : Nat) : shortIter (j + 1) n = shortStep (shortIter j n) := by
  rw [shortIter_eq_iterate, shortIter_eq_iterate, iterate_add]
  rfl

theorem shortOdd_succ' (j n : Nat) :
    shortOdd (j + 1) n = shortOdd j n + (if shortIter j n % 2 = 0 then 0 else 1) := by
  rw [shortOdd_eq_oddCount, shortOdd_eq_oddCount, shortIter_eq_iterate,
    CollatzRunDescent.oddCount_add_steps n j 1]
  rfl

/-- From 0, 1 or 2 the shortcut trajectory never leaves 0, 1 and 2. -/
theorem shortIter_le_two : ∀ (t x : Nat), x ≤ 2 → shortIter t x ≤ 2
  | 0, _, h => h
  | t + 1, x, h => by
    have h1 : shortStep x ≤ 2 := by
      unfold shortStep
      split <;> omega
    exact shortIter_le_two t (shortStep x) h1

/-- `noLongPair J n fuel j x p3 p2`, called with `x` the `j`-th term of the shortcut trajectory
of `n`, `p3 = 3 ^ q` for the number `q` of odd terms before it and `p2 = 2 ^ j`, is `true` if the
trajectory reaches 1 or 2 within `fuel` more terms and none of the terms from `x` on ends a
paradoxical sequence from `n` that is longer than `J`. -/
def noLongPair (J n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, j, x, p3, p2 =>
    !(decide (n ≤ x) && decide (p3 < p2) && decide (J < j)) &&
      (decide (x ≤ 2) ||
        noLongPair J n fuel (j + 1) (shortStep x) (if x % 2 = 0 then p3 else 3 * p3) (2 * p2))

theorem le_of_noLongPair {J n : Nat} (hn : 2 < n) :
    ∀ (fuel j : Nat),
      noLongPair J n fuel j (shortIter j n) (3 ^ shortOdd j n) (2 ^ j) = true →
      ∀ j', j ≤ j' → 3 ^ shortOdd j' n < 2 ^ j' → n ≤ shortIter j' n → j' ≤ J
  | 0, _, h => by simp [noLongPair] at h
  | fuel + 1, j, h => by
    intro j' hjj' hlt hle
    simp only [noLongPair, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hjj' with heq | hgt
    · subst heq
      rcases h1 with (h1 | h1) | h1
      · exact absurd hle h1
      · exact absurd hlt h1
      · omega
    · rcases h2 with h2 | h2
      · -- The trajectory is at 1 or 2 and stays there, below `n`.
        exfalso
        have e : shortIter j' n = shortIter (j' - j) (shortIter j n) := by
          rw [shortIter_eq_iterate, shortIter_eq_iterate, shortIter_eq_iterate, ← iterate_add,
            Nat.add_sub_cancel' hjj']
        have h3 := shortIter_le_two (j' - j) (shortIter j n) h2
        omega
      · have e1 : shortStep (shortIter j n) = shortIter (j + 1) n := (shortIter_succ' j n).symm
        have e2 : (if shortIter j n % 2 = 0 then 3 ^ shortOdd j n else 3 * 3 ^ shortOdd j n)
            = 3 ^ shortOdd (j + 1) n := by
          rw [shortOdd_succ']
          split
          · rfl
          · rw [Nat.pow_succ, Nat.mul_comm]
        have e3 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [e1, e2, e3] at h2
        exact le_of_noLongPair hn fuel (j + 1) h2 j' hgt hlt hle

/-- `noLongPairRange J fuel lo c` is `true` if none of the `c` numbers `lo, …, lo + c - 1` starts
a paradoxical sequence longer than `J`. -/
def noLongPairRange (J fuel lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => noLongPair J (lo + c) fuel 0 (lo + c) 1 1 && noLongPairRange J fuel lo c

theorem le_of_noLongPairRange {J fuel lo : Nat} :
    ∀ c, noLongPairRange J fuel lo c = true →
      ∀ n j, lo ≤ n → n < lo + c → IsParadoxical n j → j ≤ J
  | 0, _, n, _, h1, h2, _ => by omega
  | c + 1, h, n, j, h1, h2, hp => by
    simp only [noLongPairRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + c) with h3 | h3
    · exact le_of_noLongPairRange c h.2 n j h1 h3 hp
    · have h4 : n = lo + c := by omega
      subst h4
      exact le_of_noLongPair hp.1 fuel 0 h.1 j (Nat.zero_le j) hp.2.1 hp.2.2

/-! ## The kernel runs

Five runs of about two thousand numbers each. The step budget 200 is ample: below `10 ^ 4` no
number needs more than 164 shortcut steps to reach 1 or 2. Up to 4614 the runs allow lengths up
to 92; above it they allow none. -/

theorem noLongPairRange_0 : noLongPairRange 92 200 3 2497 = true := by decide +kernel
theorem noLongPairRange_1 : noLongPairRange 92 200 2500 2115 = true := by decide +kernel
theorem noLongPairRange_2 : noLongPairRange 0 200 4615 1885 = true := by decide +kernel
theorem noLongPairRange_3 : noLongPairRange 0 200 6500 2000 = true := by decide +kernel
theorem noLongPairRange_4 : noLongPairRange 0 200 8500 1501 = true := by decide +kernel

/-- Every paradoxical sequence that starts at a number up to `10 ^ 4` starts at a number up to
4614 and has at most 92 steps. -/
theorem isParadoxical_le_of_le (n j : Nat) (hn : n ≤ 10000) (h : IsParadoxical n j) :
    n ≤ 4614 ∧ j ≤ 92 := by
  have h2 : 2 < n := h.1
  rcases Nat.lt_or_ge n 4615 with hlo | hhi
  · refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge n 2500 with h3 | h3
    · exact le_of_noLongPairRange _ noLongPairRange_0 n j (by omega) (by omega) h
    · exact le_of_noLongPairRange _ noLongPairRange_1 n j (by omega) (by omega) h
  · -- Above 4614 the runs allow no length at all, and a paradoxical sequence has a step.
    exfalso
    have hj : j ≤ 0 := by
      rcases Nat.lt_or_ge n 6500 with h3 | h3
      · exact le_of_noLongPairRange _ noLongPairRange_2 n j (by omega) (by omega) h
      rcases Nat.lt_or_ge n 8500 with h4 | h4
      · exact le_of_noLongPairRange _ noLongPairRange_3 n j (by omega) (by omega) h
      · exact le_of_noLongPairRange _ noLongPairRange_4 n j (by omega) (by omega) h
    have hj0 : j = 0 := by omega
    subst hj0
    have h3 : 3 ^ shortOdd 0 n < 2 ^ 0 := h.2.1
    simp [shortOdd] at h3

/-- If no paradoxical sequence starts above 4614, which is what Rozier and Terracol conjecture,
every positive number reaches 1. -/
theorem conjecture_of_isParadoxical_le_4614 (h : ∀ n j, IsParadoxical n j → n ≤ 4614) :
    ∀ n, 0 < n → ReachesOne n :=
  conjecture_of_isParadoxical_bounded ⟨92, fun n j hp => by
    have h1 := h n j hp
    exact (isParadoxical_le_of_le n j (by omega) hp).2⟩

end Collatz
