/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.CycleLength
public import Collatz.ParadoxGap
public import Collatz.Excursion

/-!
# Short paradoxical sequences, and short coefficient stopping times

The argument that bounds the length of a cycle from the verified range
(`Collatz/CycleLength.lean`) applies to a sequence that need not return to its start: if the
first `j` shortcut terms from `n` are all above `10 ^ 5`, the coefficient `3 ^ q / 2 ^ j` is
below 1 and the sequence does not end below `n`, then `2 ^ j * 100001 ^ q ≤ 300004 ^ q`
(`paradoxical_inequalities`), and the kernel check of `Collatz/CycleLength.lean` forces
`q ≥ 971` and `j ≥ 1539`. This is the first step of the proof of Rozier and Terracol's
Theorem 5.3, where the floor `113,383` comes from published tables of record trajectories and the
same two numbers 1539 and 971 come out. Here the floor is the verified range. Consequences:

* `isParadoxical_exists_le_of_length_lt`: a paradoxical sequence of fewer than 1539 steps has a
  term at most `10 ^ 5` before its last;
* `isParadoxical_le_of_length_lt`: so it starts at or below 785,412,368, the highest point of the
  trajectories from the range (`Collatz/Excursion.lean`);
* `coefficientStoppingTime_of_length_lt`: the coefficient stopping time conjecture holds for
  every `n` whose coefficient drops below 1 within 1538 steps. This is a library lemma, no longer
  a statement of the first list: the fourth list (`Challenge/Range.lean`) has the statement for
  coefficient stopping times below 301,994, `coefficientStoppingTime_of_length_lt_301994`, which
  replaced it.

This file imports Mathlib through `Collatz/CycleLength.lean`, so the powers at the top level of
`coefficientStoppingTime_of_length_lt` are written with the instance of Lean's core library
spelled out, as `Challenge.lean` reads them; the statement is the one the first list had.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

namespace ParadoxShort

-- The proof compares with `2 ^ 1538` and `3 ^ 971`; the elaborator's default limit on exponents
-- is 256.
set_option exponentiation.threshold 2000 in
/-- If the first `j` shortcut terms from `n > 0` are all above `10 ^ 5`, the coefficient of the
`j` steps is below 1 and the sequence does not end below `n`, then `j ≥ 1539`. -/
theorem length_ge_of_forall_gt {n j : Nat} (hn : 0 < n) (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hle : n ≤ shortIter j n) (hm : ∀ i, i < j → 100001 ≤ shortIter i n) : 1539 ≤ j := by
  rw [shortOdd_eq_oddCount] at hlt
  rw [shortIter_eq_iterate] at hle
  obtain ⟨hq, h2⟩ := paradoxical_inequalities (m := 100001) hn hlt hle
    (fun i hi => by rw [← shortIter_eq_iterate]; exact hm i hi)
  generalize oddCount n j = q at hq hlt h2
  have hq971 : 971 ≤ q := by
    by_contra hlt'
    exact not_le_of_cycOK (cycOK_of_cycAll 970 cycAll_check q hq (by omega)) j hlt h2
  by_contra hj
  have h3 : 2 ^ j ≤ 2 ^ 1538 := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 3 ^ 971 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq971
  have h5 := two_pow_lt_three_pow
  exact Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le h5 (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_lt hlt) h3)))

end ParadoxShort

open ParadoxShort

/-! ## The statements of `Challenge.lean` -/

/-- A paradoxical sequence of fewer than 1539 steps has a term at most `10 ^ 5` among its first
`j` terms. -/
theorem isParadoxical_exists_le_of_length_lt (n j : Nat) (hj : j < 1539)
    (h : IsParadoxical n j) : ∃ i, i < j ∧ shortIter i n ≤ 100000 := by
  obtain ⟨h2, hlt, hle⟩ := h
  by_contra hcon
  have hm : ∀ i, i < j → 100001 ≤ shortIter i n := fun i hi => by
    by_contra h'
    exact hcon ⟨i, hi, by omega⟩
  have := length_ge_of_forall_gt (by omega) hlt hle hm
  omega

/-- A paradoxical sequence of fewer than 1539 steps starts at or below 785,412,368: its last term
lies on the trajectory of a number at most `10 ^ 5`. -/
theorem isParadoxical_le_of_length_lt (n j : Nat) (hj : j < 1539) (h : IsParadoxical n j) :
    n ≤ 785412368 := by
  obtain ⟨i, hi, hsmall⟩ := isParadoxical_exists_le_of_length_lt n j hj h
  have hle : n ≤ shortIter j n := h.2.2
  have e : shortIter j n = shortIter (j - i) (shortIter i n) := by
    rw [← StoppingTime.shortIter_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have := shortIter_le_of_le (shortIter i n) (j - i) hsmall
  omega

/-- The coefficient stopping time conjecture holds for every number `n > 1` whose coefficient
drops below 1 within 1538 steps. Up to `10 ^ 5` this is `coefficientStoppingTime_of_le`; above,
a trajectory that did not fall below `n` would stay above `10 ^ 5` and need `j ≥ 1539`.

This is the case that the small range `10 ^ 5` of the first list gives. It was a statement of
the first list until the fourth list's `coefficientStoppingTime_of_length_lt_301994`, the same
statement for `j < 301994` proved from the range below `7281311744` (`Range/Cycles.lean`),
replaced it; it is kept here as a lemma. -/
theorem coefficientStoppingTime_of_length_lt (n j : Nat) (hn : 1 < n) (hj : j < 1539)
    (h : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
        (shortOdd j n) <
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 j) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  rcases Nat.lt_or_ge 100000 n with hbig | hsmall
  · by_contra hcon
    have hall : ∀ i, i ≤ j → n ≤ shortIter i n := fun i hi => by
      by_contra h'
      exact hcon ⟨i, hi, by omega⟩
    have hlt : 3 ^ shortOdd j n < 2 ^ j := h
    have := length_ge_of_forall_gt (by omega) hlt (hall j (Nat.le_refl j))
      (fun i hi => Nat.le_trans hbig (hall i (Nat.le_of_lt hi)))
    omega
  · exact coefficientStoppingTime_of_le n j hn hsmall h

end Collatz
