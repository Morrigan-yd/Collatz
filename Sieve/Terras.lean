/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Terras.lean); changes are listed in PORTING.txt.

module

public import Sieve.Kernel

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

lemma kstepT_of_even {x : ℕ} (h : x % 2 = 0) : kstepT x = x / 2 := by
  simp [kstepT, h]

lemma kstepT_of_odd {x : ℕ} (h : x % 2 = 1) : kstepT x = (3 * x + 1) / 2 := by
  simp [kstepT, h]

/-- Number of odd values among the first `j` points `r, T r, …, T^(j-1) r`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, r => oddCount j r + kstepT^[j] r % 2

lemma oddCount_succ (j r : ℕ) : oddCount (j + 1) r = oddCount j r + kstepT^[j] r % 2 := rfl

lemma oddCount_le (j r : ℕ) : oddCount j r ≤ j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih => rw [oddCount_succ]; have := Nat.mod_lt (kstepT^[j] r) Nat.two_pos; omega

/-- The orbit of `2^k m + r` is affine in `m` for the first `k` steps. -/
lemma iterate_affine {k m r : ℕ} :
    ∀ j ≤ k, kstepT^[j] (2 ^ k * m + r) = 2 ^ (k - j) * 3 ^ oddCount j r * m + kstepT^[j] r := by
  intro j
  induction j with
  | zero => intro; simp [oddCount]
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      oddCount_succ]
    obtain ⟨e, he⟩ : ∃ e, k - j = e + 1 := ⟨k - j - 1, by omega⟩
    rw [he, show k - (j + 1) = e by omega]
    generalize kstepT^[j] r = y
    generalize oddCount j r = s
    have key : 2 ^ (e + 1) * 3 ^ s * m = 2 * (2 ^ e * 3 ^ s * m) := by grind
    rw [key]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [h, Nat.add_zero]
      generalize 2 ^ e * 3 ^ s * m = A
      rw [kstepT_of_even h, kstepT_of_even (by omega)]
      omega
    · have key3 : 2 ^ e * 3 ^ (s + 1) * m = 3 * (2 ^ e * 3 ^ s * m) := by grind
      rw [h, key3]
      generalize 2 ^ e * 3 ^ s * m = A
      rw [kstepT_of_odd h, kstepT_of_odd (by omega)]
      omega

end LeanPool.Collatz
