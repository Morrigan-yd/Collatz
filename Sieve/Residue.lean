/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Residue.lean); changes are listed in PORTING.txt.

module

public import Sieve.Descent

/-!
# Residue-class descent certificates (Terras-style)

Write `n = 2^k * m + r` with `r < 2^k`. As long as the coefficient of `m` is even, the parity
of the current value `a * m + b` is the parity of `b`, so the first few Collatz steps are
determined by `r` alone and the orbit can be tracked symbolically as an affine function of `m`.

If at some point the affine form `a' * m + b'` satisfies `a' < 2^k` and `b' ≤ r`, then every
`n ≥ 2^k` in the residue class `r` descends. `cert k r` runs this symbolic computation, and
`descends_of_cert` proves it sound. Residues that cannot be certified are the `survivors`.
-/

@[expose] public section

namespace LeanPool.Collatz

lemma step_affine {a b : ℕ} (ha : a % 2 = 0) (m : ℕ) :
    step (a * m + b) = (next a b).1 * m + (next a b).2 := by
  obtain ⟨a0, rfl⟩ : ∃ a0, a = 2 * a0 := ⟨a / 2, by omega⟩
  unfold next
  split
  · obtain ⟨b0, rfl⟩ : ∃ b0, b = 2 * b0 := ⟨b / 2, by omega⟩
    have e : 2 * a0 * m + 2 * b0 = 2 * (a0 * m + b0) := by grind
    rw [e, step_even (by omega)]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have e : 2 * a0 * m + b = 2 * (a0 * m) + b := by grind
    rw [step_odd (by omega)]
    grind

lemma certAux_spec {K r : ℕ} :
    ∀ {fuel a b : ℕ}, certAux K r fuel a b = true → ∀ m : ℕ,
      ∃ j a' b', 1 ≤ j ∧ a' < K ∧ b' ≤ r ∧ step^[j] (a * m + b) = a' * m + b'
  | 0, _, _, h, _ => by simp [certAux] at h
  | fuel + 1, a, b, h, m => by
    unfold certAux at h
    split at h
    next ha =>
      split at h
      next hc => exact ⟨1, _, _, Nat.le_refl _, hc.1, hc.2, by simpa using step_affine ha m⟩
      next =>
        obtain ⟨j, a', b', hj, ha', hb', he⟩ := certAux_spec h m
        refine ⟨j + 1, a', b', by omega, ha', hb', ?_⟩
        rw [Function.iterate_succ_apply, step_affine ha m, he]
    next => exact absurd h Bool.false_ne_true

theorem descends_of_cert {k r n : ℕ} (h : cert k r = true) (hr : n % 2 ^ k = r)
    (hn : 2 ^ k ≤ n) : Descends n := by
  have hK : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm : 1 ≤ n / 2 ^ k := (Nat.one_le_div_iff hK).2 hn
  obtain ⟨j, a', b', hj, ha', hb', he⟩ := certAux_spec h (n / 2 ^ k)
  have hn' : 2 ^ k * (n / 2 ^ k) + r = n := by rw [← hr]; exact Nat.div_add_mod n (2 ^ k)
  rw [hn'] at he
  refine ⟨j, hj, ?_⟩
  rw [he]
  have : a' * (n / 2 ^ k) < 2 ^ k * (n / 2 ^ k) := Nat.mul_lt_mul_of_pos_right ha' hm
  omega

/-- Residues mod `2^k` that `cert` cannot certify. -/
def survivors (k : ℕ) : List ℕ := (List.range (2 ^ k)).filter (fun r => !cert k r)

/-- Only the surviving residue classes need to be handled (for `n ≥ 2^k`). -/
theorem descends_large_of_survivors (k : ℕ)
    (h : ∀ n, 2 ^ k ≤ n → n % 2 ^ k ∈ survivors k → Descends n) :
    ∀ n, 2 ^ k ≤ n → Descends n := by
  intro n hn
  by_cases hc : cert k (n % 2 ^ k) = true
  · exact descends_of_cert hc rfl hn
  · apply h n hn
    simp only [survivors, List.mem_filter, List.mem_range]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos k), by simpa using hc⟩

end LeanPool.Collatz
