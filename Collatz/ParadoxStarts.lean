/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Collatz.ParadoxCensus
public import Collatz.ParadoxFinite
public import Collatz.Circuit

/-!
# Bounded starts of paradoxical sequences

If the starts of all paradoxical sequences are bounded, by some `B`, then every number above
`B + 1` falls below itself: otherwise Rozier and Terracol's Theorem 3.2
(`exists_isParadoxical_of_forall_le`) would give a paradoxical sequence starting at a multiple of
it. So every trajectory returns to the numbers up to `B + 1` again and again, and it is bounded
(`noDivergence_of_isParadoxical_start_bounded`).

With that, a bound on the lengths of the paradoxical sequences is the same as no cycle other than
`1 → 4 → 2 → 1` together with a bound on their starts
(`isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded`): under the second, every
number reaches 1, and a paradoxical sequence from `n` is shorter than the number of shortcut
steps from `n` to 1.
-/

@[expose] public section

namespace Collatz

namespace ParadoxStarts

/-- If every number above `B` falls below itself, every trajectory comes back to the numbers up
to `B` in some number of steps. -/
theorem exists_iter_le {B : Nat} (hfall : ∀ n, B < n → ∃ k, iter k n < n) :
    ∀ y, ∃ k, iter k y ≤ B := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.lt_or_ge B y with hy | hy
    · obtain ⟨k, hk⟩ := hfall y hy
      obtain ⟨k', hk'⟩ := ih (iter k y) hk
      exact ⟨k' + k, by rw [iter_add]; exact hk'⟩
    · exact ⟨0, hy⟩

/-- If every number above `B` falls below itself, no trajectory is unbounded. -/
theorem noDivergence_of_forall_gt {B : Nat} (hfall : ∀ n, B < n → ∃ k, iter k n < n) :
    NoDivergence := by
  have reach := exists_iter_le hfall
  -- From every number, a positive number of steps leads back to the numbers up to `B`.
  have ret : ∀ s, ∃ k, 0 < k ∧ iter k s ≤ B := by
    intro s
    obtain ⟨k, hk⟩ := reach (step s)
    exact ⟨k + 1, by omega, hk⟩
  choose f hf using ret
  -- The terms of the excursions from the numbers up to `B`, added up.
  let M := ∑ s ∈ Finset.range (B + 1), ∑ i ∈ Finset.range (f s + 1), iter i s
  have bound : ∀ t s, s ≤ B → iter t s ≤ M := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro s hs
      rcases Nat.lt_or_ge (f s) t with ht | ht
      · have e : iter t s = iter (t - f s) (iter (f s) s) := by
          rw [← iter_add, Nat.sub_add_cancel ht.le]
        rw [e]
        exact ih (t - f s) (by have := (hf s).1; omega) _ (hf s).2
      · calc iter t s ≤ ∑ i ∈ Finset.range (f s + 1), iter i s :=
              Finset.single_le_sum (f := fun i => iter i s) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))
          _ ≤ M := Finset.single_le_sum
              (f := fun s => ∑ i ∈ Finset.range (f s + 1), iter i s)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  intro n
  obtain ⟨k, hk⟩ := reach n
  refine ⟨(∑ i ∈ Finset.range (k + 1), iter i n) + M, fun t => ?_⟩
  rcases Nat.lt_or_ge k t with ht | ht
  · have e : iter t n = iter (t - k) (iter k n) := by rw [← iter_add, Nat.sub_add_cancel ht.le]
    rw [e]
    exact le_trans (bound _ _ hk) (Nat.le_add_left _ _)
  · exact le_trans (Finset.single_le_sum (f := fun i => iter i n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))) (Nat.le_add_right _ _)

end ParadoxStarts

open ParadoxStarts in
/-- If the starts of the paradoxical sequences are bounded, no trajectory is unbounded, and every
number above some bound falls below itself. -/
theorem noDivergence_of_isParadoxical_start_bounded
    (h : ∃ B, ∀ n j, IsParadoxical n j → n ≤ B) :
    NoDivergence ∧ ∃ B, ∀ n, B < n → ∃ k, shortIter k n < n := by
  obtain ⟨B, hB⟩ := h
  have hfall : ∀ n, B + 1 < n → ∃ k, shortIter k n < n := by
    intro n hn
    refine Classical.byContradiction fun hc => ?_
    have hc' : ∀ j, n ≤ shortIter j n := fun j =>
      Nat.le_of_not_lt fun hlt => hc ⟨j, hlt⟩
    obtain ⟨k, j, _, hp⟩ := exists_isParadoxical_of_forall_le n 0 (by omega) hc'
    have h1 := le_trans (Nat.le_mul_of_pos_left n (Nat.two_pow_pos k)) (hB _ j hp)
    omega
  refine ⟨noDivergence_of_forall_gt (B := B + 1) fun n hn => ?_, B + 1, hfall⟩
  obtain ⟨k, hk⟩ := hfall n hn
  exact ⟨k + shortOdd k n, by rw [← shortIter_eq_iter]; exact hk⟩

/-- The lengths of the paradoxical sequences are bounded exactly when there is no cycle other
than `1 → 4 → 2 → 1` and their starts are bounded. -/
theorem isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded :
    (∃ B, ∀ n j, IsParadoxical n j → j ≤ B) ↔
      NoNontrivialCycle ∧ ∃ B, ∀ n j, IsParadoxical n j → n ≤ B := by
  constructor
  · intro h
    have hconj := conjecture_of_isParadoxical_bounded h
    obtain ⟨B, hB⟩ := h
    refine ⟨(conjecture_iff_noDivergence_and_noNontrivialCycle.mp hconj).2, 3 ^ B,
      fun n j hp => ?_⟩
    exact le_of_lt (lt_of_lt_of_le (isParadoxical_lt_three_pow n j hp)
      (Nat.pow_le_pow_right (by omega) (hB n j hp)))
  · rintro ⟨hcyc, hs⟩
    have hconj := conjecture_iff_noDivergence_and_noNontrivialCycle.mpr
      ⟨(noDivergence_of_isParadoxical_start_bounded hs).1, hcyc⟩
    obtain ⟨B, hB⟩ := hs
    -- The number of shortcut steps from each positive number to 1.
    have hd : ∀ n, ∃ t, 0 < n → shortIter t n = 1 := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact ⟨0, fun h => absurd h0 (Nat.pos_iff_ne_zero.mp h)⟩
      · obtain ⟨t, ht⟩ := (reachesOne_iff_exists_iterate h0).mp (hconj n h0)
        exact ⟨t, fun _ => by rw [shortIter_eq_iterate]; exact ht⟩
    choose d hd using hd
    refine ⟨∑ n ∈ Finset.range (B + 1), d n, fun n j hp => ?_⟩
    have hnB := hB n j hp
    obtain ⟨h2, _, hle⟩ := hp
    -- The sequence ends before the trajectory reaches 1, after which it stays at 1 and 2.
    have hj : j < d n := by
      refine Nat.lt_of_not_le fun hdj => ?_
      have e : shortIter j n = shortIter (j - d n) (shortIter (d n) n) := by
        rw [← shortIter_add, Nat.add_sub_cancel' hdj]
      rw [e, hd n (by omega)] at hle
      have := shortIter_le_two (j - d n) 1 (by omega)
      omega
    exact le_trans hj.le (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))

end Collatz
