/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.ParadoxCensus
public import Collatz.BurstsChain

/-!
# The bursts of the paradoxical sequences of the census

Every paradoxical sequence that starts at a number up to `10 ^ 4` has at most 25 bursts
(`shortBursts_le_of_isParadoxical_of_le`); the sequence of 92 steps from 3567 has 25
(`shortBursts_3567` in `Collatz/Witnesses.lean`). By the census of `Collatz/ParadoxCensus.lean`
such a sequence starts at most at 4614 and has at most 92 steps; so a checker follows the first 93
terms of the trajectory of every number from 3 to 4614 (or fewer, if it reaches 1 or 2 first),
with its number of odd terms, its power of 2 and its number of bursts, and at every step where
the sequence so far is paradoxical it compares the number of bursts with 25. The checker runs in
Lean's kernel (`decide +kernel`), in 23 runs of about ten thousand steps each.

If no paradoxical sequence starts above 4614, which is Rozier and Terracol's Conjecture 6.1,
every paradoxical sequence has at most 25 bursts (`shortBursts_le_of_isParadoxical_le_4614`).
-/

@[expose] public section

namespace Collatz

namespace BurstCensus

theorem shortBursts_one (n : Nat) : shortBursts 1 n = if n % 2 = 1 then 1 else 0 := by
  show (if n % 2 = 1 ∧ (0 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) + 0 = _
  by_cases h : n % 2 = 1 <;> simp [h]

/-- One more term adds a burst exactly when it is odd and the term before it is even. -/
theorem shortBursts_snoc : ∀ k n, shortBursts (k + 2) n = shortBursts (k + 1) n +
    (if shortIter (k + 1) n % 2 = 1 ∧ shortIter k n % 2 = 0 then 1 else 0)
  | 0, n => by
    rw [Bursts.shortBursts_succ 1, shortBursts_one, shortBursts_one]
    show _ + _ = _ + (if shortStep n % 2 = 1 ∧ n % 2 = 0 then 1 else 0)
    split <;> split <;> split <;> split <;> omega
  | k + 1, n => by
    have e1 : shortBursts (k + 1 + 2) n =
        (if n % 2 = 1 ∧ (k + 2 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 2) (shortStep n) := rfl
    have e2 : shortBursts (k + 1 + 1) n =
        (if n % 2 = 1 ∧ (k + 1 = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
          shortBursts (k + 1) (shortStep n) := rfl
    have e3 : shortIter (k + 1 + 1) n = shortIter (k + 1) (shortStep n) := rfl
    have e4 : shortIter (k + 1) n = shortIter k (shortStep n) := rfl
    rw [e1, e2, e3, e4, shortBursts_snoc k (shortStep n)]
    clear e1 e2 e3 e4
    split_ifs <;> omega

/-- The burst count one term further on, with `l` the parity of the term before the `j`-th (0
if `j = 0`). -/
theorem shortBursts_succ_eq {n j l : Nat}
    (hl : (j = 0 ∧ l = 0) ∨ ∃ i, j = i + 1 ∧ l = shortIter i n % 2) :
    shortBursts (j + 1) n = shortBursts j n + shortIter j n % 2 * (1 - l) := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · rw [shortBursts_one]
    show _ = 0 + n % 2 * (1 - 0)
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  · rw [shortBursts_snoc]
    rcases Nat.mod_two_eq_zero_or_one (shortIter (i + 1) n) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (shortIter i n) with h' | h' <;> simp [h, h']

/-- `burstWalk R n fuel x p3 p2 b l`, called with `x` the `j`-th term of the shortcut trajectory
of `n`, `p3 = 3 ^ q` for the number `q` of odd terms before it, `p2 = 2 ^ j`, `b` the number of
bursts among the first `j` terms and `l` the parity of the term before `x` (0 if `j = 0`), is
`true` if, for every `j'` from `j` to `j + fuel - 1` at which the first `j'` terms form a
paradoxical sequence, at most `R` bursts occur among them. The walk stops early at 1 or 2, after
which no term is at or above a start above 2. -/
def burstWalk (R n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | fuel + 1, x, p3, p2, b, l =>
    (!(decide (n ≤ x) && decide (p3 < p2)) || decide (b ≤ R)) &&
      (decide (x ≤ 2) ||
        burstWalk R n fuel (shortStep x) (if x % 2 = 0 then p3 else 3 * p3) (2 * p2)
          (b + x % 2 * (1 - l)) (x % 2))

theorem burstWalk_sound {R n : Nat} (hn : 2 < n) : ∀ (fuel j l : Nat),
    ((j = 0 ∧ l = 0) ∨ ∃ i, j = i + 1 ∧ l = shortIter i n % 2) →
    burstWalk R n fuel (shortIter j n) (3 ^ shortOdd j n) (2 ^ j) (shortBursts j n) l = true →
    ∀ j', j ≤ j' → j' < j + fuel → 3 ^ shortOdd j' n < 2 ^ j' → n ≤ shortIter j' n →
      shortBursts j' n ≤ R
  | 0, j, _, _, _ => by
    intro j' h1 h2
    omega
  | fuel + 1, j, l, hl, h => by
    intro j' hjj' hj' hlt hle
    simp only [burstWalk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hjj' with heq | hgt
    · subst heq
      rcases h1 with (h1 | h1) | h1
      · exact absurd hle h1
      · exact absurd hlt h1
      · exact h1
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
        have e4 : shortBursts j n + shortIter j n % 2 * (1 - l) = shortBursts (j + 1) n :=
          (shortBursts_succ_eq hl).symm
        rw [e1, e2, e3, e4] at h2
        exact burstWalk_sound hn fuel (j + 1) (shortIter j n % 2) (Or.inr ⟨j, rfl, rfl⟩) h2 j'
          hgt (by omega) hlt hle

/-- `burstRange R fuel lo c` is `true` if every paradoxical sequence of fewer than `fuel` steps
that starts at one of the `c` numbers `lo, …, lo + c - 1` has at most `R` bursts. -/
def burstRange (R fuel lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => burstWalk R (lo + c) fuel (lo + c) 1 1 0 0 && burstRange R fuel lo c

theorem burstRange_sound {R fuel lo : Nat} :
    ∀ c, burstRange R fuel lo c = true →
      ∀ n j, lo ≤ n → n < lo + c → IsParadoxical n j → j < fuel → shortBursts j n ≤ R
  | 0, _, n, _, h1, h2, _, _ => by omega
  | c + 1, h, n, j, h1, h2, hp, hj => by
    simp only [burstRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + c) with h3 | h3
    · exact burstRange_sound c h.2 n j h1 h3 hp hj
    · have h4 : n = lo + c := by omega
      subst h4
      exact burstWalk_sound hp.1 fuel 0 0 (Or.inl ⟨rfl, rfl⟩) h.1 j (Nat.zero_le j)
        (by omega) hp.2.1 hp.2.2

/-! ## The kernel runs

23 runs of about ten thousand steps each (the largest 11,310), covering the starts 3 to 4614 with
93 terms each. -/

theorem burstRange_0 : burstRange 25 93 3 315 = true := by decide +kernel
theorem burstRange_1 : burstRange 25 93 318 244 = true := by decide +kernel
theorem burstRange_2 : burstRange 25 93 562 224 = true := by decide +kernel
theorem burstRange_3 : burstRange 25 93 786 220 = true := by decide +kernel
theorem burstRange_4 : burstRange 25 93 1006 213 = true := by decide +kernel
theorem burstRange_5 : burstRange 25 93 1219 195 = true := by decide +kernel
theorem burstRange_6 : burstRange 25 93 1414 211 = true := by decide +kernel
theorem burstRange_7 : burstRange 25 93 1625 199 = true := by decide +kernel
theorem burstRange_8 : burstRange 25 93 1824 197 = true := by decide +kernel
theorem burstRange_9 : burstRange 25 93 2021 190 = true := by decide +kernel
theorem burstRange_10 : burstRange 25 93 2211 191 = true := by decide +kernel
theorem burstRange_11 : burstRange 25 93 2402 190 = true := by decide +kernel
theorem burstRange_12 : burstRange 25 93 2592 182 = true := by decide +kernel
theorem burstRange_13 : burstRange 25 93 2774 186 = true := by decide +kernel
theorem burstRange_14 : burstRange 25 93 2960 184 = true := by decide +kernel
theorem burstRange_15 : burstRange 25 93 3144 184 = true := by decide +kernel
theorem burstRange_16 : burstRange 25 93 3328 187 = true := by decide +kernel
theorem burstRange_17 : burstRange 25 93 3515 175 = true := by decide +kernel
theorem burstRange_18 : burstRange 25 93 3690 184 = true := by decide +kernel
theorem burstRange_19 : burstRange 25 93 3874 184 = true := by decide +kernel
theorem burstRange_20 : burstRange 25 93 4058 172 = true := by decide +kernel
theorem burstRange_21 : burstRange 25 93 4230 178 = true := by decide +kernel
theorem burstRange_22 : burstRange 25 93 4408 207 = true := by decide +kernel

end BurstCensus

open BurstCensus in
/-- Every paradoxical sequence that starts at a number up to `10 ^ 4` has at most 25 bursts. -/
theorem shortBursts_le_of_isParadoxical_of_le (n j : Nat) (hn : n ≤ 10000)
    (h : IsParadoxical n j) : shortBursts j n ≤ 25 := by
  obtain ⟨h1, h2⟩ := isParadoxical_le_of_le n j hn h
  have h3 : 2 < n := h.1
  rcases Nat.lt_or_ge n 318 with h0 | h0
  · exact burstRange_sound _ burstRange_0 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 562 with h1 | h1
  · exact burstRange_sound _ burstRange_1 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 786 with h2 | h2
  · exact burstRange_sound _ burstRange_2 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 1006 with h3 | h3
  · exact burstRange_sound _ burstRange_3 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 1219 with h4 | h4
  · exact burstRange_sound _ burstRange_4 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 1414 with h5 | h5
  · exact burstRange_sound _ burstRange_5 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 1625 with h6 | h6
  · exact burstRange_sound _ burstRange_6 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 1824 with h7 | h7
  · exact burstRange_sound _ burstRange_7 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2021 with h8 | h8
  · exact burstRange_sound _ burstRange_8 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2211 with h9 | h9
  · exact burstRange_sound _ burstRange_9 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2402 with h10 | h10
  · exact burstRange_sound _ burstRange_10 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2592 with h11 | h11
  · exact burstRange_sound _ burstRange_11 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2774 with h12 | h12
  · exact burstRange_sound _ burstRange_12 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 2960 with h13 | h13
  · exact burstRange_sound _ burstRange_13 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 3144 with h14 | h14
  · exact burstRange_sound _ burstRange_14 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 3328 with h15 | h15
  · exact burstRange_sound _ burstRange_15 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 3515 with h16 | h16
  · exact burstRange_sound _ burstRange_16 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 3690 with h17 | h17
  · exact burstRange_sound _ burstRange_17 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 3874 with h18 | h18
  · exact burstRange_sound _ burstRange_18 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 4058 with h19 | h19
  · exact burstRange_sound _ burstRange_19 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 4230 with h20 | h20
  · exact burstRange_sound _ burstRange_20 n j (by omega) (by omega) h (by omega)
  rcases Nat.lt_or_ge n 4408 with h21 | h21
  · exact burstRange_sound _ burstRange_21 n j (by omega) (by omega) h (by omega)
  exact burstRange_sound _ burstRange_22 n j (by omega) (by omega) h (by omega)

/-- If no paradoxical sequence starts above 4614, every paradoxical sequence has at most 25
bursts. -/
theorem shortBursts_le_of_isParadoxical_le_4614 (h : ∀ n j, IsParadoxical n j → n ≤ 4614) :
    ∀ n j, IsParadoxical n j → shortBursts j n ≤ 25 := fun n j hp =>
  shortBursts_le_of_isParadoxical_of_le n j (by have := h n j hp; omega) hp

end Collatz
