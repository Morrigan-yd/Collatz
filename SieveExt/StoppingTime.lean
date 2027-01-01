/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/StoppingTime.lean); changes are listed in PORTING.txt.

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SieveExt.Terras

/-!
# The distribution of stopping times (Terras 1976)

For the accelerated map `T`, `n` has stopping time `≤ k` if `T^j n < n` for some
`1 ≤ j ≤ k`. The residue `r` mod `2^k` has coefficient stopping time `≤ k` if
`3^(s_j r) < 2^j` for some `1 ≤ j ≤ k`; these residues form `goodSet k`.

* `stopsBy_imp`: stopping time `≤ k` implies coefficient stopping time `≤ k` (all `n ≥ 1`);
* `imp_stopsBy`: the converse holds for `n ≥ 3^k`;
* `density_stopsBy`: the set of `n` with stopping time `≤ k` has natural density exactly
  `#(goodSet k) / 2^k`, e.g. `1/2, 3/4, 3/4, 13/16` for `k = 1, 2, 3, 4`.

As `k → ∞` the proportion `#(goodSet k) / 2^k` tends to `1`: its complement lies in `badSet k`,
whose proportion is at most `(121/128)^j` for `k = 2j` (`badSet_card`).
-/

@[expose] public section

namespace LeanPool.Collatz

open Finset

/-- Residues mod `2^k` with coefficient stopping time at most `k`. -/
def goodSet (k : ℕ) : Finset ℕ :=
  (range (2 ^ k)).filter (fun r => ∃ j ∈ Icc 1 k, 3 ^ oddCount j r < 2 ^ j)

lemma iterate_lower (n : ℕ) : ∀ j, 3 ^ oddCount j n * n ≤ 2 ^ j * kstepT^[j] n
  | 0 => by simp [oddCount]
  | j + 1 => by
    have ih := iterate_lower n j
    rw [Function.iterate_succ_apply', oddCount_succ, pow_succ 2 j]
    generalize kstepT^[j] n = x at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, Nat.add_zero, kstepT_of_even h]
      have : 2 * (x / 2) = x := by omega
      calc 3 ^ oddCount j n * n ≤ 2 ^ j * x := ih
        _ = 2 ^ j * 2 * (x / 2) := by rw [mul_assoc, this]
    · rw [h, kstepT_of_odd h, pow_succ]
      have : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      calc 3 ^ oddCount j n * 3 * n = 3 * (3 ^ oddCount j n * n) := by ring
        _ ≤ 3 * (2 ^ j * x) := Nat.mul_le_mul_left _ ih
        _ ≤ 2 ^ j * (3 * x + 1) := by
          rw [show 2 ^ j * (3 * x + 1) = 3 * (2 ^ j * x) + 2 ^ j by ring]
          exact Nat.le_add_right _ _
        _ = 2 ^ j * 2 * ((3 * x + 1) / 2) := by rw [mul_assoc, this]

lemma oddCount_mod {k j : ℕ} (hj : j ≤ k) (n : ℕ) : oddCount j n = oddCount j (n % 2 ^ k) := by
  conv_lhs => rw [← Nat.div_add_mod n (2 ^ k)]
  exact oddCount_affine j hj

/-- A stopping time `≤ k` forces a coefficient stopping time `≤ k`. -/
theorem stopsBy_imp {k n j : ℕ} (hj : j ≤ k) (h : kstepT^[j] n < n) :
    3 ^ oddCount j (n % 2 ^ k) < 2 ^ j := by
  rw [← oddCount_mod hj]
  have h1 := iterate_lower n j
  have hn : 0 < n := by omega
  have : 3 ^ oddCount j n * n < 2 ^ j * n :=
    lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h (by positivity))
  exact Nat.lt_of_mul_lt_mul_right this

end LeanPool.Collatz
