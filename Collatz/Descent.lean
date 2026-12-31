/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Basic

/-!
# Descent

A number reaches 1 as soon as every number above 1 up to it eventually drops below itself. This is
the form in which computer searches verify the conjecture on a range.

Core Lean only.
-/

@[expose] public section

namespace Collatz

/-- If every `m` with `1 < m ≤ N` eventually drops below itself, then every positive `n ≤ N`
reaches 1. -/
theorem reachesOne_of_descent_le (N : Nat) (h : ∀ m, 1 < m → m ≤ N → ∃ k, iter k m < m) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn hle
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · obtain ⟨k, hk⟩ := h n h1 hle
      exact ReachesOne.of_iter (ih _ hk (iter_pos hn k) (by omega))
    · have h2 : n = 1 := by omega
      subst h2
      exact reachesOne_one

/-- The Collatz conjecture is equivalent to: every number above 1 eventually drops below
itself. -/
theorem conjecture_iff_descent :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ n, 1 < n → ∃ k, iter k n < n := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩
  · intro h n hn
    exact reachesOne_of_descent_le n (fun m hm _ => h m hm) n hn (Nat.le_refl n)

end Collatz
