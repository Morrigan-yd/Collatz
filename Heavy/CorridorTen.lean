/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.CorridorTenRuns

/-!
# A cap on the coefficient corridor: no failure below 10/3

The argument of `Heavy/Corridor.lean` for the cap `10 / 3`, with the general steps of
`Heavy/CorridorDescent.lean` and the computations of `Heavy/CorridorTenRuns.lean`
(`IsFailure.ten_descent`): a failure with distinct states before its crossing has its crossing
before `2 ^ 571` (the cutoff, by the submultiplicativity of the block counts with the period
`8000`, `|U_8000| < 2 ^ 800`), and four Farey steps, with enclosures of `2 ^ 1232 log 2` and
`2 ^ 1232 log 3`, bring the crossing down to at most 98. Then
`coefficientStoppingTime_of_length_lt` says that the start falls below itself by its crossing.

E. De Jesús (*Exception-Free First Coefficient Crossings in Bounded Collatz Corridors*, Zenodo,
doi:10.5281/zenodo.25736489, 2026, not refereed) proves this, his Theorem 12, under the estimate
(P) `L log 2 - u log 3 > u ^ (-9)` of rStation Collatz paper 181 (Appendix C), which he treats as
a hypothesis from an unrefereed preprint; here the gap bound behind `logGap_nine` takes its place.
-/

@[expose] public section

namespace Collatz

namespace Corridor

/-- **No failure for the cap `10 / 3`** (`F_(10/3) = ∅`). -/
theorem not_isFailure_ten (m t : ℕ) : ¬ IsFailure 10 3 m t := by
  intro h0
  obtain ⟨m, t, h, hd⟩ := exists_distinct_failure ⟨m, t, h0⟩
  have ht := h.ten_descent hd
  have hcross : @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 3
      (shortOdd t m) <
      @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 t := h.cross
  obtain ⟨i, hi, hlt⟩ := coefficientStoppingTime_of_length_lt m t (by have := h.two_le; omega)
    (by omega) hcross
  have := h.le_shortIter i hi
  omega

end Corridor

/-- If the coefficient of the first `j` shortcut steps from `n > 1` is below 1 and the
coefficients of all shorter prefixes are at most `10 / 3`, then `n` falls below itself within
those `j` steps (the statement of the third list; `Corridor.not_isFailure_ten`). -/
theorem coefficientStoppingTime_of_coefficient_le_ten_thirds (n j : Nat) (hn : 1 < n)
    (hlt : 3 ^ shortOdd j n < 2 ^ j)
    (hcap : ∀ i, i < j → 3 * 3 ^ shortOdd i n ≤ 10 * 2 ^ i) :
    ∃ i, i ≤ j ∧ shortIter i n < n := by
  classical
  by_contra hcon
  have hex : ∃ i, 3 ^ shortOdd i n < 2 ^ i := ⟨j, hlt⟩
  have hτj : Nat.find hex ≤ j := Nat.find_min' hex hlt
  refine Corridor.not_isFailure_ten n (Nat.find hex) ⟨by omega, Nat.find_spec hex,
    fun i hi => not_lt.1 (Nat.find_min hex hi), fun i hi => hcap i (by omega), ?_⟩
  by_contra h'
  exact hcon ⟨Nat.find hex, hτj, by omega⟩

end Collatz
