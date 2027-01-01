/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Terras.lean); changes are listed in PORTING.txt.

module

public import Mathlib.Tactic.Ring
public import Sieve.Terras

/-!
# Terras' theorem: almost every integer descends

We work with the accelerated map `T = kstepT` (`n ↦ n / 2` or `(3n + 1) / 2`).

* `iterate_affine`: for `j ≤ k`, `T^j (2^k m + r) = 2^(k-j) 3^(s_j r) m + T^j r`, where
  `s_j r = oddCount j r` is the number of odd values among `r, T r, …, T^(j-1) r`.
* `parity_bijective` (Terras, Everett): the first `k` parities of `T`-orbits induce a
  bijection between residues mod `2^k` and parity vectors of length `k`.
* `sum_weight`: `∑_{r < 2^k} a^(s_k r) b^(k - s_k r) = (a + b)^k`.
* If `3^(s_k r) < 2^k`, every large `n ≡ r (mod 2^k)` descends. The residues with
  `2^k ≤ 3^(s_k r)` are few: with `a = 7, b = 4` and `k = 2j` their number `B` satisfies
  `B * 32^j ≤ 121^j`, i.e. a proportion at most `(121/128)^j`.
* `almost_all_descend`: for every `q`, eventually `q * #{n < N | ¬ Descends n} ≤ N`,
  i.e. the set of integers that never drop below their starting value has density `0`.
-/

@[expose] public section

namespace LeanPool.Collatz

/-- The first `k` parities of `2^k m + r` are those of `r`. -/
lemma parity_affine {k m r j : ℕ} (hj : j < k) :
    kstepT^[j] (2 ^ k * m + r) % 2 = kstepT^[j] r % 2 := by
  rw [iterate_affine j hj.le]
  obtain ⟨e, he⟩ : ∃ e, k - j = e + 1 := ⟨k - j - 1, by omega⟩
  rw [he, show 2 ^ (e + 1) * 3 ^ oddCount j r * m = 2 * (2 ^ e * 3 ^ oddCount j r * m) by ring]
  omega

lemma oddCount_affine {k m r : ℕ} : ∀ j ≤ k, oddCount j (2 ^ k * m + r) = oddCount j r := by
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro hj
    rw [oddCount_succ, oddCount_succ, ih (by omega), parity_affine (by omega)]

end LeanPool.Collatz
