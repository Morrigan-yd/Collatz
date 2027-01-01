/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/CoeffStop.lean); changes are listed in PORTING.txt.

module

public import Sieve.NatCycles

/-!
# Stopping time versus coefficient stopping time

Terras' coefficient stopping time conjecture says that every `n ≥ 2` first drops below itself
exactly when the coefficient `3^(s_j)/2^j` first drops below `1`. One direction always holds
(`stopsBy_imp`). For the other, if `n` has not dropped below itself in the first `j` steps then
`n^s 2^j ≤ (3n+1)^s` with `s = s_j(n)` (`pow_two_le_of_no_descent`), the same inequality as for a
cycle with odd elements `≥ n`; together with `3^s < 2^j` it is ruled out by `cycCheck2` once
`n` is large (`no_descent_contra`). `cst_of_tables` combines this with kernel checks for small
`n` and a bounded-descent verification for medium `n`; `CollatzBig.CoeffStop` instantiates it.
-/

@[expose] public section

namespace LeanPool.Collatz

/-! ## Bounded descent from the residue verification -/

/-- `kdesc` in units of accelerated steps, with the bound. -/
lemma kdesc_spec_T {n0 : ℕ} :
    ∀ {fuel x : ℕ}, kdesc n0 fuel x = true → ∃ i, 1 ≤ i ∧ i ≤ fuel ∧ kstepT^[i] x < n0
  | 0, x, h => by
    have : kdesc n0 0 x = false := rfl
    simp [this] at h
  | f + 1, x, h => by
    have e : kdesc n0 (f + 1) x = ((kstepT x).blt n0 || kdesc n0 f (kstepT x)) := rfl
    rw [e, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨1, Nat.le_refl _, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hif, he⟩ := kdesc_spec_T h
      exact ⟨i + 1, by omega, by omega, by rw [Function.iterate_succ_apply]; exact he⟩

/-- `certAux` with the bound on the number of steps. -/
lemma certAux_spec_bounded {K r : ℕ} :
    ∀ {fuel a b : ℕ}, certAux K r fuel a b = true → ∀ m : ℕ,
      ∃ j a' b', 1 ≤ j ∧ j ≤ fuel ∧ a' < K ∧ b' ≤ r ∧ step^[j] (a * m + b) = a' * m + b'
  | 0, _, _, h, _ => by simp [certAux] at h
  | fuel + 1, a, b, h, m => by
    unfold certAux at h
    split at h
    next ha =>
      split at h
      next hc =>
        exact ⟨1, _, _, Nat.le_refl _, by omega, hc.1, hc.2, by simpa using step_affine ha m⟩
      next =>
        obtain ⟨j, a', b', hj, hjf, ha', hb', he⟩ := certAux_spec_bounded h m
        refine ⟨j + 1, a', b', by omega, by omega, ha', hb', ?_⟩
        rw [Function.iterate_succ_apply, step_affine ha m, he]
    next => exact absurd h Bool.false_ne_true

/-- A drop below `n` after `j` Collatz steps is seen by `T` within `j` accelerated steps. -/
lemma kstepT_lt_of_step_lt {n j : ℕ} (h : step^[j] n < n) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ kstepT^[i] n < n := by
  have hex : ∀ j', ∃ i0, i0 + oddCount i0 n ≤ j' ∧ j' < (i0 + 1) + oddCount (i0 + 1) n := by
    intro j'
    induction j' with
    | zero => exact ⟨0, by simp [oddCount], by omega⟩
    | succ j' ih =>
      obtain ⟨i0, hlo, hhi⟩ := ih
      by_cases hlt : j' + 1 < (i0 + 1) + oddCount (i0 + 1) n
      · exact ⟨i0, by omega, hlt⟩
      · refine ⟨i0 + 1, by omega, ?_⟩
        rw [oddCount_succ (i0 + 1)]
        omega
  obtain ⟨i0, hlo, hi0⟩ := hex j
  rw [oddCount_succ] at hi0
  have hpar := Nat.mod_lt (kstepT^[i0] n) Nat.two_pos
  have hd : j - (i0 + oddCount i0 n) ≤ kstepT^[i0] n % 2 := by omega
  have hsplit : step^[j] n = step^[j - (i0 + oddCount i0 n)] (kstepT^[i0] n) := by
    rw [kstepT_iterate_eq_step n i0, ← Function.iterate_add_apply, Nat.sub_add_cancel hlo]
  rcases Nat.eq_zero_or_pos (j - (i0 + oddCount i0 n)) with hz | hz
  · rw [hsplit, hz, Function.iterate_zero_apply] at h
    have : 1 ≤ i0 := by
      rcases Nat.eq_zero_or_pos i0 with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    exact ⟨i0, this, by omega, h⟩
  · have hodd : kstepT^[i0] n % 2 = 1 := by omega
    have h1 : j - (i0 + oddCount i0 n) = 1 := by omega
    rw [hsplit, h1, Function.iterate_one, step_odd hodd] at h
    refine ⟨i0 + 1, by omega, by omega, ?_⟩
    rw [Function.iterate_succ_apply', kstepT_of_odd hodd]
    omega

/-- The class certificate includes a direct check for its smallest representative. -/
theorem kstepT_descends_of_class {level fuel n : ℕ} (hn : 2 ≤ n)
    (hc : cert level (n % 2 ^ level) = true)
    (hsmall : n % 2 ^ level < 2 ∨ kdesc (n % 2 ^ level) fuel (n % 2 ^ level) = true) :
    ∃ i, 1 ≤ i ∧ i ≤ max fuel (2 * level + 1) ∧ kstepT^[i] n < n := by
  let quotient := n / 2 ^ level
  have reconstruction : 2 ^ level * quotient + n % 2 ^ level = n :=
    Nat.div_add_mod n (2 ^ level)
  rcases Nat.eq_zero_or_pos quotient with hzero | hpos
  · have equal : n = n % 2 ^ level := by simpa [hzero] using reconstruction.symm
    rw [← equal] at hsmall
    rcases hsmall with hlt | hcheck
    · omega
    · obtain ⟨i, hi, hif, he⟩ := kdesc_spec_T hcheck
      exact ⟨i, hi, Nat.le_trans hif (Nat.le_max_left _ _), he⟩
  · obtain ⟨j, a', b', hj, hjf, ha', hb', he⟩ := certAux_spec_bounded hc quotient
    rw [reconstruction] at he
    have hlt : step^[j] n < n := by
      rw [he]
      have := Nat.mul_lt_mul_of_pos_right ha' hpos
      omega
    obtain ⟨i, hi, hij, hT⟩ := kstepT_lt_of_step_lt hlt
    exact ⟨i, hi, Nat.le_trans hij (Nat.le_trans hjf (Nat.le_max_right _ _)), hT⟩

/-- A checked residue suffices for the bounded descent of an integer in that residue class. -/
theorem kstepT_descends_of_checked_residue {level blocks fuel n : ℕ}
    (hn : 2 ≤ n) (hbound : n < 2 ^ level * blocks)
    (hcheck : resCheck level blocks fuel (n % 2 ^ level) = true) :
    ∃ i, 1 ≤ i ∧ i ≤ max fuel (2 * level + 1) ∧ kstepT^[i] n < n := by
  rw [resCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hcheck
  rcases hcheck with ⟨hc, hsmall⟩ | hall
  · exact kstepT_descends_of_class hn hc hsmall
  · have division : n / 2 ^ level < blocks :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [Nat.mul_comm]; exact hbound)
    have hs := kall_spec hall (n / 2 ^ level) division
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.div_add_mod] at hs
    rcases hs with hs | hs
    · omega
    · obtain ⟨i, hi, hif, he⟩ := kdesc_spec_T hs
      exact ⟨i, hi, Nat.le_trans hif (Nat.le_max_left _ _), he⟩

/-- Bounded version of `descends_of_resCheck`, in accelerated steps. -/
theorem kstepT_descends_of_resCheck {k M fuel : ℕ} (h : ∀ r < 2 ^ k, resCheck k M fuel r = true) :
    ∀ n, 2 ≤ n → n < 2 ^ k * M → ∃ i, 1 ≤ i ∧ i ≤ max fuel (2 * k + 1) ∧ kstepT^[i] n < n :=
  fun n hn hbound => kstepT_descends_of_checked_residue hn hbound
    (h _ (Nat.mod_lt n (Nat.two_pow_pos _)))

end LeanPool.Collatz
