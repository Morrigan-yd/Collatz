/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Descent

/-!
# A verified range

A checker that every number in a range drops below itself within a step budget, its soundness
theorem, and one run of it inside Lean's kernel (`decide +kernel`, so no compiler is trusted and no
axiom is added).

Core Lean only.
-/

@[expose] public section

namespace Collatz

/-- `descends n fuel m` is `true` if `m`, an iterate of `n`, drops below `n` within `fuel` more
steps. -/
def descends (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m => if step m < n then true else descends n fuel (step m)

theorem exists_iter_lt_of_descends {n : Nat} :
    ∀ (fuel m : Nat), descends n fuel m = true → ∃ k, iter k m < n
  | 0, _, h => by simp [descends] at h
  | fuel + 1, m, h => by
    unfold descends at h
    split at h
    · next hlt => exact ⟨1, hlt⟩
    · obtain ⟨k, hk⟩ := exists_iter_lt_of_descends fuel (step m) h
      exact ⟨k + 1, hk⟩

/-- `checkRange fuel lo c` is `true` if each of the `c` numbers `lo, lo + 1, …, lo + c - 1` drops
below itself within `fuel` steps. -/
def checkRange (fuel lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => descends (lo + c) fuel (lo + c) && checkRange fuel lo c

theorem descent_of_checkRange {fuel lo : Nat} :
    ∀ c, checkRange fuel lo c = true → ∀ n, lo ≤ n → n < lo + c → ∃ k, iter k n < n
  | 0, _, n, h1, h2 => by omega
  | c + 1, h, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + c) with h3 | h3
    · exact descent_of_checkRange c h.2 n h1 h3
    · have h4 : n = lo + c := by omega
      subst h4
      exact exists_iter_lt_of_descends _ _ h.1

/-! ## The kernel runs

Ten runs of ten thousand numbers each, because one run of a hundred thousand costs more than ten
times as much. The step budget 400 is ample: below `10 ^ 5` no number needs more than 220 steps to
drop below itself. -/

theorem checkRange_0 : checkRange 400 2 9998 = true := by decide +kernel
theorem checkRange_1 : checkRange 400 10000 10000 = true := by decide +kernel
theorem checkRange_2 : checkRange 400 20000 10000 = true := by decide +kernel
theorem checkRange_3 : checkRange 400 30000 10000 = true := by decide +kernel
theorem checkRange_4 : checkRange 400 40000 10000 = true := by decide +kernel
theorem checkRange_5 : checkRange 400 50000 10000 = true := by decide +kernel
theorem checkRange_6 : checkRange 400 60000 10000 = true := by decide +kernel
theorem checkRange_7 : checkRange 400 70000 10000 = true := by decide +kernel
theorem checkRange_8 : checkRange 400 80000 10000 = true := by decide +kernel
theorem checkRange_9 : checkRange 400 90000 10001 = true := by decide +kernel

/-- Every `n` with `1 < n ≤ 10 ^ 5` eventually drops below itself. -/
theorem descent_of_le {n : Nat} (h1 : 1 < n) (hle : n ≤ 100000) : ∃ k, iter k n < n := by
  rcases Nat.lt_or_ge n 10000 with h | h
  · exact descent_of_checkRange _ checkRange_0 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 20000 with h | h
  · exact descent_of_checkRange _ checkRange_1 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 30000 with h | h
  · exact descent_of_checkRange _ checkRange_2 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 40000 with h | h
  · exact descent_of_checkRange _ checkRange_3 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 50000 with h | h
  · exact descent_of_checkRange _ checkRange_4 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 60000 with h | h
  · exact descent_of_checkRange _ checkRange_5 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 70000 with h | h
  · exact descent_of_checkRange _ checkRange_6 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 80000 with h | h
  · exact descent_of_checkRange _ checkRange_7 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 90000 with h | h
  · exact descent_of_checkRange _ checkRange_8 n (by omega) (by omega)
  exact descent_of_checkRange _ checkRange_9 n (by omega) (by omega)

/-- Every positive number up to `10 ^ 5` reaches 1. Checked by a computation inside Lean's
kernel. -/
theorem reachesOne_of_le (n : Nat) (hn : 0 < n) (hle : n ≤ 100000) : ReachesOne n :=
  reachesOne_of_descent_le 100000 (fun _ h1 h2 => descent_of_le h1 h2) n hn hle

end Collatz
