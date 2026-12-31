/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Logic.Function.Iterate
public import Collatz.Shortcut

/-!
# Bridges to other statements of the conjecture

`Challenge.lean` states the conjecture with its own three-line definitions so that it can be read
without Mathlib. This file proves that the statement agrees with the usual Mathlib forms:

* `iter k n` is Mathlib's `step^[k] n`;
* the conjecture as stated here is equivalent to the statement in Google DeepMind's
  `formal-conjectures` (`FormalConjectures/Wikipedia/CollatzConjecture.lean`, Apache 2.0), whose
  step function `fcStep` below restates;
* it is also equivalent to `PaperLib.Nat.CollatzConjecture` in Google DeepMind's `formal-papers`
  (`PaperLib/NumberTheory/Collatz/Basic.lean`, Apache 2.0), which is stated for the shortcut map
  and asks for at least one step; `plStep` below restates that map.

Neither library is imported: each definition is restated here, so the two theorems say that the
statements agree, not that anything is shared.
-/

@[expose] public section

namespace Collatz

theorem iter_eq_iterate (k n : ℕ) : iter k n = step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, Function.iterate_succ_apply]

/-- The step function as `formal-conjectures` writes it (`CollatzConjecture.collatzStep`). -/
def fcStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

theorem fcStep_eq_step : fcStep = step := by
  funext n
  simp [fcStep, step, Nat.even_iff]

/-- The conjecture as stated in `Challenge.lean` is equivalent to the conjecture as stated in
`formal-conjectures` (`CollatzConjecture.collatz_conjecture`). -/
theorem conjecture_iff_formalConjectures :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ n : ℕ, n > 0 → ∃ m, fcStep^[m] n = 1 := by
  simp only [ReachesOne, iter_eq_iterate, fcStep_eq_step, gt_iff_lt]

/-- The shortcut map as `formal-papers` writes it (`PaperLib.Nat.collatzStep`). -/
def plStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

theorem plStep_eq : plStep = CollatzDescent.step := by
  funext n
  simp [plStep, CollatzDescent.step, Nat.even_iff]

theorem iterate_eq_plStep_iterate (n r : ℕ) : CollatzDescent.iterate n r = plStep^[r] n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => rw [CollatzDescent.iterate_succ, ih, Function.iterate_succ_apply, plStep_eq]

/-- The conjecture as stated in `Challenge.lean` is equivalent to the conjecture as stated in
`formal-papers` (`PaperLib.Nat.CollatzConjecture`). -/
theorem conjecture_iff_paperLib :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ plStep^[k] n₀ = 1 := by
  constructor
  · intro h n hn
    obtain ⟨t, ht⟩ := (reachesOne_iff_exists_iterate hn).mp (h n hn)
    rw [iterate_eq_plStep_iterate] at ht
    rcases t with _ | t
    · have h1 : n = 1 := ht
      subst h1
      exact ⟨2, by decide, by decide⟩
    · exact ⟨t + 1, by omega, ht⟩
  · intro h n hn
    obtain ⟨k, _, hk⟩ := h n hn
    exact (reachesOne_iff_exists_iterate hn).mpr ⟨k, by rw [iterate_eq_plStep_iterate]; exact hk⟩

end Collatz
