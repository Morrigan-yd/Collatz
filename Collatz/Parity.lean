/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Defs
public import Numlogic.CollatzDescent

/-!
# Parity vectors: Terras's periodicity theorem

The first `j` parities of the shortcut trajectory of `n` (its parity vector of length `j`)
depend only on `n` modulo `2 ^ j`, every one of the `2 ^ j` vectors occurs, and on a residue
class modulo `2 ^ j` the map `T ^ j` is affine with slope `3 ^ q`, where `q` is the number of odd
terms. This is Terras (1976), Theorem 1.2 and Corollary 1.3, also found by Everett (1977); it is
Theorem 2.1 of Rozier (arXiv:1510.01610) and is recalled in Section 2 of Rozier and Terracol
(arXiv:2502.00948).

The proofs are those of the vendored `Numlogic/CollatzDescent.lean`, stated there for its own
copy of the shortcut map (`CollatzDescent.iterate n t`, `CollatzDescent.oddCount n t`), and
translated here by the two bridges below.

This file imports no Mathlib, so that `2 ^ j` in the statements below is the power of Lean's core
library, as in `Challenge.lean`.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

/-! ## The shortcut map of `Challenge.lean` is the vendored one -/

theorem shortIter_eq_iterate (j n : Nat) : shortIter j n = iterate n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (shortStep n)

theorem shortOdd_eq_oddCount (j n : Nat) : shortOdd j n = oddCount n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    show (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)
      = (if n % 2 = 0 then 0 else 1) + oddCount (CollatzDescent.step n) j
    rw [ih]
    rfl

/-! ## Periodicity -/

/-- On the residue class of `n` modulo `2 ^ j`, `j` shortcut steps act as `x ↦ T^j(x)` with
slope `3 ^ q`. -/
theorem shortIter_add_two_pow_mul (n m j : Nat) :
    shortIter j (n + 2 ^ j * m) = shortIter j n + 3 ^ shortOdd j n * m := by
  rw [shortIter_eq_iterate, shortIter_eq_iterate, shortOdd_eq_oddCount]
  exact CollatzDescent.iterate_add_pow_mul n m j

/-- The number of odd terms among the first `j` is the same on a residue class modulo `2 ^ j`. -/
theorem shortOdd_add_two_pow_mul (n m j : Nat) :
    shortOdd j (n + 2 ^ j * m) = shortOdd j n := by
  rw [shortOdd_eq_oddCount, shortOdd_eq_oddCount]
  exact CollatzDescent.oddCount_add_pow_mul n m j

/-- Two numbers have the same first `j` parities exactly when they agree modulo `2 ^ j`. -/
theorem forall_parity_eq_iff_mod_eq (j n m : Nat) :
    (∀ i, i < j → shortIter i n % 2 = shortIter i m % 2) ↔ n % 2 ^ j = m % 2 ^ j := by
  constructor
  · intro h
    apply CollatzDescent.parity_prefix_injective
    intro t ht
    rw [← shortIter_eq_iterate, ← shortIter_eq_iterate]
    exact h t ht
  · intro h i hi
    have hn := CollatzDescent.prefix_parity_preserved (n % 2 ^ j) (n / 2 ^ j) j i hi
    have hm := CollatzDescent.prefix_parity_preserved (m % 2 ^ j) (m / 2 ^ j) j i hi
    rw [Nat.mod_add_div] at hn hm
    rw [shortIter_eq_iterate, shortIter_eq_iterate, hn, hm, h]

/-- Every pattern of `j` parities is the pattern of a number below `2 ^ j`. -/
theorem exists_lt_two_pow_forall_parity (j : Nat) (p : Nat → Nat) :
    ∃ n, n < 2 ^ j ∧ ∀ i, i < j → shortIter i n % 2 = p i % 2 := by
  obtain ⟨n, hn, h⟩ :=
    CollatzDescent.parity_prefix_realized (fun i => p i % 2) (fun i => Nat.mod_lt _ (by decide)) j
  refine ⟨n, hn, fun i hi => ?_⟩
  rw [shortIter_eq_iterate]
  exact h i hi

/-- The consequence for a number below `2 ^ j`: its first `j` parities determine it. -/
theorem eq_of_forall_parity_eq (j n m : Nat) (hn : n < 2 ^ j) (hm : m < 2 ^ j)
    (h : ∀ i, i < j → shortIter i n % 2 = shortIter i m % 2) : n = m := by
  have h' := (forall_parity_eq_iff_mod_eq j n m).1 h
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at h'

/-! ## Descent lifts to a residue class -/

/-- If the first `j` shortcut steps from `n` have `3 ^ q < 2 ^ j`, then every `n + 2 ^ j * m`
with `m > T^j(n)` falls below itself within `j` steps. -/
theorem shortIter_add_two_pow_mul_lt (n m j : Nat) (h : 3 ^ shortOdd j n < 2 ^ j)
    (hm : shortIter j n < m) : shortIter j (n + 2 ^ j * m) < n + 2 ^ j * m := by
  rw [shortIter_add_two_pow_mul]
  -- `2 ^ j * m = 3 ^ q * m + (2 ^ j - 3 ^ q) * m` and `(2 ^ j - 3 ^ q) * m ≥ m > T^j(n)`.
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ j = 3 ^ shortOdd j n + (d + 1) :=
    ⟨2 ^ j - 3 ^ shortOdd j n - 1, by omega⟩
  rw [hd, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have : 0 ≤ d * m := Nat.zero_le _
  omega

end Collatz
