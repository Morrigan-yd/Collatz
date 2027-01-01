/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Set.Nat
public import Collatz.ParadoxFinite
public import Collatz.Paradox

/-!
# Finitely many paradoxical sequences, as finite sets

The statements of `Challenge/Analytic.lean` that use Mathlib's `Set.Finite`:

* `finite_isParadoxical_length`: there are finitely many paradoxical sequences of each length
  (from `isParadoxical_lt_three_pow`);
* `finite_isParadoxical_iff`: the set of all paradoxical sequences is finite exactly when their
  lengths are bounded;
* `conjecture_of_finite_isParadoxical`: Rozier and Terracol's Corollary 3.3 as they state it,
  from `conjecture_of_isParadoxical_bounded`.
-/

@[expose] public section

namespace Collatz

/-- There are only finitely many paradoxical sequences of each length. -/
theorem finite_isParadoxical_length (j : ℕ) : {n : ℕ | IsParadoxical n j}.Finite :=
  (Set.finite_lt_nat (3 ^ j)).subset fun n h => isParadoxical_lt_three_pow n j h

/-- The set of all paradoxical sequences, as pairs `(n, j)`, is finite exactly when their lengths
are bounded. -/
theorem finite_isParadoxical_iff :
    {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite ↔ ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (h.image Prod.snd).bddAbove
    exact ⟨B, fun n j hp => hB ⟨(n, j), hp, rfl⟩⟩
  · rintro ⟨B, hB⟩
    refine ((Set.finite_lt_nat (3 ^ B)).prod (Set.finite_le_nat B)).subset ?_
    rintro ⟨n, j⟩ hp
    have hjB : j ≤ B := hB n j hp
    have hn : n < 3 ^ j := isParadoxical_lt_three_pow n j hp
    exact ⟨Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hjB), hjB⟩

/-- Rozier and Terracol, Corollary 3.3: if there are only finitely many paradoxical sequences,
every positive number reaches 1. -/
theorem conjecture_of_finite_isParadoxical
    (h : {p : ℕ × ℕ | IsParadoxical p.1 p.2}.Finite) : ∀ n, 0 < n → ReachesOne n :=
  conjecture_of_isParadoxical_bounded (finite_isParadoxical_iff.mp h)

end Collatz
