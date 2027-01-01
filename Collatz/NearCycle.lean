/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.ParadoxFinite
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# Near-cycles: the elementary part of Lemma B.2 of Rozier and Terracol

A *near-cycle* is a shortcut trajectory that comes back to one above its start:
`shortIter j n = n + 1`. Rozier and Terracol (*Paradoxical behavior in Collatz sequences*,
arXiv:2502.00948v5, Appendix B, Lemma B.2) show that for `n ≠ 1` the `j` steps then form a
paradoxical sequence, unless `j = n = 3`. Write `q` for the number of odd terms among the `j`.
Their proof has two parts:

* The lower bound of their Theorem 2.4 (`shortIter_remainder_lower`) turns `T^j(n) = n + 1`
  into `(3 ^ q - 2 ^ j) * (n + 1) ≤ 2 ^ q`. So either `3 ^ q < 2 ^ j`, and the sequence is
  paradoxical, or `3 ^ q` is above `2 ^ j` by at most `2 ^ q / (n + 1)`.
* The second case is excluded by a lower bound on `|2 ^ j - 3 ^ q|`: for `q > 12` their
  Lemma B.1, `|2 ^ j - 3 ^ q| > 2.56 ^ q / 2` (derived from Ellison's bound, 1971, for `q > 18`
  and checked numerically for `13 ≤ q ≤ 18`), and a finite check for `q ≤ 12`.

This file holds the first part and the finite part of the second, in the form needed here
(`n ≥ 3`, so `n + 1 ≥ 4`):

* `isParadoxical_of_shortIter_eq_add_one_of_gap`: the lemma, given that
  `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` force `q = 2` and `j = 3`.
* `near_pow_eq_of_lt`: a kernel computation shows that they do, for `q < 8192`.
* `lt_8192_of_three_pow_succ_le`: `3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48` forces `q < 8192`.

The remaining step, that `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` force
`3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48`, needs a lower bound on `q log 3 - j log 2`; it is in
`Heavy/NearCycles.lean`, which takes it from the gap bound of the vendored `EvanOman` library
(`logGap_nine`), in the weaker form `2 ^ (-3583) / q ^ 48` for which `near_pow_eq_of_lt` is sized.
-/

@[expose] public section

namespace Collatz

/-! ## The reduction -/

private theorem shortIter_zero_start : ∀ j, shortIter j 0 = 0
  | 0 => rfl
  | j + 1 => by
    show shortIter j (shortStep 0) = 0
    rw [show shortStep 0 = 0 by decide]
    exact shortIter_zero_start j

private theorem shortIter_one_or_two : ∀ j m, (m = 1 ∨ m = 2) →
    shortIter j m = 1 ∨ shortIter j m = 2
  | 0, _, hm => hm
  | j + 1, m, hm => by
    show shortIter j (shortStep m) = 1 ∨ shortIter j (shortStep m) = 2
    apply shortIter_one_or_two j
    rcases hm with rfl | rfl
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- Rozier and Terracol, Lemma B.2, with the Diophantine step as a hypothesis: if
`shortIter j n = n + 1` with `n ≠ 1` and `(n, j) ≠ (3, 3)`, and if, with `q = shortOdd j n`,
the inequalities `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` force `q = 2` and
`j = 3`, then the `j` steps from `n` form a paradoxical sequence. -/
theorem isParadoxical_of_shortIter_eq_add_one_of_gap {n j : Nat} (hn : n ≠ 1)
    (h : shortIter j n = n + 1) (hex : ¬ (n = 3 ∧ j = 3))
    (hgap : 2 ^ j < 3 ^ shortOdd j n → 4 * 3 ^ shortOdd j n ≤ 4 * 2 ^ j + 2 ^ shortOdd j n →
      shortOdd j n = 2 ∧ j = 3) :
    IsParadoxical n j := by
  -- `n = 0` and `n = 2` never come back to one above themselves.
  have h3 : 3 ≤ n := by
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · exfalso
      have h02 : n = 0 ∨ n = 2 := by omega
      rcases h02 with rfl | rfl
      · rw [shortIter_zero_start] at h
        omega
      · rcases shortIter_one_or_two j 2 (Or.inr rfl) with h' | h' <;> omega
    · exact hge
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      change n = n + 1 at h
      omega
    · exact h0
  have hlow := shortIter_remainder_lower j n
  rw [h] at hlow
  refine ⟨by omega, ?_, by omega⟩
  generalize shortOdd j n = q at hlow hgap ⊢
  by_contra hnot
  -- `2 ^ j` is even and `3 ^ q` is odd, so they differ.
  have hodd : 3 ^ q % 2 = 1 := by rw [Nat.pow_mod]; simp
  have heven : 2 ^ j % 2 = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.pow_succ]
    omega
  have hlt : 2 ^ j < 3 ^ q := by
    rcases Nat.lt_or_ge (2 ^ j) (3 ^ q) with h1 | h1
    · exact h1
    · exfalso
      rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · rw [← h2] at heven
        omega
      · exact hnot h2
  obtain ⟨d, hd⟩ : ∃ d, 3 ^ q = 2 ^ j + d := ⟨3 ^ q - 2 ^ j, by omega⟩
  -- `(3 ^ q - 2 ^ j) * (n + 1) ≤ 2 ^ q`.
  have hdn : d * n + d ≤ 2 ^ q := by
    rw [hd, Nat.add_mul, Nat.mul_add] at hlow
    omega
  have h3d : 3 * d ≤ d * n := by
    rw [Nat.mul_comm 3 d]
    exact Nat.mul_le_mul_left d h3
  obtain ⟨hq2, hj3⟩ := hgap hlt (by omega)
  subst hq2
  subst hj3
  have hd1 : d = 1 := by
    have : (3 : Nat) ^ 2 = 2 ^ 3 + d := hd
    omega
  subst hd1
  have : n ≤ 3 := by
    have : (2 : Nat) ^ 2 = 4 := by decide
    omega
  exact hex ⟨by omega, rfl⟩

/-! ## The finite check: `q < 8192` -/

/-- `nearCheck k p3 p2 pq`, started at `p3 = 3 ^ q`, `p2 = 2 ^ L` with `L` the largest exponent
such that `2 ^ L < 3 ^ q`, and `pq = 2 ^ q`, checks that `4 * 2 ^ L + 2 ^ q < 4 * 3 ^ q` for `q`
and the `k - 1` numbers after it, carrying the three powers along. -/
def nearCheck : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, p3, p2, pq =>
    Nat.blt (4 * p2 + pq) (4 * p3) &&
      cond (Nat.blt (4 * p2) (3 * p3))
        (nearCheck k (3 * p3) (4 * p2) (2 * pq))
        (nearCheck k (3 * p3) (2 * p2) (2 * pq))

theorem nearCheck_spec : ∀ k q L, 2 ^ L < 3 ^ q → 3 ^ q ≤ 2 * 2 ^ L →
    nearCheck k (3 ^ q) (2 ^ L) (2 ^ q) = true →
    ∀ q', q ≤ q' → q' < q + k →
      ∃ L', 2 ^ L' < 3 ^ q' ∧ 3 ^ q' ≤ 2 * 2 ^ L' ∧ 4 * 2 ^ L' + 2 ^ q' < 4 * 3 ^ q' := by
  intro k
  induction k with
  | zero => intro q L _ _ _ q' h1 h2; omega
  | succ k ih =>
    intro q L hlt hle hchk q' h1 h2
    simp only [nearCheck, Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨hnow, hrest⟩ := hchk
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      exact ⟨L, hlt, hle, hnow⟩
    have e3 : 3 * 3 ^ q = 3 ^ (q + 1) := by ring
    have e2 : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
    have e4 : 4 * 2 ^ L = 2 ^ (L + 2) := by ring
    have eq : 2 * 2 ^ q = 2 ^ (q + 1) := by ring
    by_cases hc : 4 * 2 ^ L < 3 * 3 ^ q
    · have hb : Nat.blt (4 * 2 ^ L) (3 * 3 ^ q) = true := Nat.blt_eq.mpr hc
      rw [hb, Bool.cond_true] at hrest
      rw [e3, e4, eq] at hrest
      exact ih (q + 1) (L + 2) (by rw [← e3, ← e4]; exact hc)
        (by rw [← e3, ← e4]; omega) hrest q' (by omega) (by omega)
    · have hb : Nat.blt (4 * 2 ^ L) (3 * 3 ^ q) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        exact hc (Nat.blt_eq.mp h')
      rw [hb, Bool.cond_false] at hrest
      rw [e3, e2, eq] at hrest
      exact ih (q + 1) (L + 1) (by rw [← e3, ← e2]; omega)
        (by rw [← e3, ← e2]; omega) hrest q' (by omega) (by omega)

/-- The computation: `4 * 2 ^ L + 2 ^ q < 4 * 3 ^ q` for `3 ≤ q < 8192`, where `L` is the
largest exponent with `2 ^ L < 3 ^ q` (8189 recursive steps with numbers of up to 12985 bits). -/
theorem nearCheck_run : nearCheck 8189 27 16 8 = true := by
  decide +kernel

/-- For `0 < q < 8192`, the inequalities `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q`
hold only for `q = 2` and `j = 3`. -/
theorem near_pow_eq_of_lt {q j : Nat} (hq : q < 8192) (h1 : 2 ^ j < 3 ^ q)
    (h2 : 4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q) : q = 2 ∧ j = 3 := by
  rcases q with _ | _ | _ | q
  · exfalso
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    simp at h1
  · exfalso
    simp only [Nat.zero_add, Nat.pow_one] at h1 h2
    omega
  · have hj4 : j < 4 := by
      by_contra hge
      have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have : (3 : Nat) ^ 2 = 9 := by decide
      simp only [Nat.zero_add, Nat.reduceAdd] at h1
      omega
    refine ⟨rfl, ?_⟩
    rcases j with _ | _ | _ | _ | j
    · simp at h2
    · simp at h2
    · simp at h2
    · rfl
    · omega
  · exfalso
    rw [show q + 1 + 1 + 1 = q + 3 by omega] at h1 h2
    have hrun : nearCheck 8189 (3 ^ 3) (2 ^ 4) (2 ^ 3) = true := nearCheck_run
    obtain ⟨L, hL1, hL2, hL3⟩ :=
      nearCheck_spec 8189 3 4 (by decide) (by decide) hrun (q + 3) (by omega) (by omega)
    -- `j ≤ L`, since `2 ^ (L + 1)` is already above `3 ^ (q + 3)`.
    have hjL : 2 ^ j ≤ 2 ^ L := by
      apply Nat.pow_le_pow_right (by omega)
      by_contra hlt
      have : 2 ^ (L + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_succ] at this
      omega
    omega

/-! ## Large `q` -/

theorem pow_ge_linear_near (u : Nat) : 7400 + 83 * u ≤ 2 ^ (u + 13) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [show u + 1 + 13 = (u + 13) + 1 by omega, Nat.pow_succ]
    generalize 2 ^ (u + 13) = X at ih ⊢
    omega

/-- `3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48` forces `q < 8192`. -/
theorem lt_8192_of_three_pow_succ_le {q : Nat} (h : 3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48) :
    q < 8192 := by
  by_contra hge
  have hge' : 8192 ≤ q := by omega
  set t := Nat.log 2 q with ht
  have hlo : 2 ^ t ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hhi : q < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have ht13 : 13 ≤ t := by
    by_contra hlt
    have : 2 ^ (t + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- `q ^ 48 < 2 ^ (48 * (t + 1))`.
  have h48 : q ^ 48 < 2 ^ (48 * (t + 1)) := by
    rw [Nat.mul_comm 48, pow_mul]
    exact Nat.pow_lt_pow_left hhi (by norm_num)
  have hup : 3 ^ (q + 1) < 2 ^ (3583 + q + 48 * (t + 1)) := by
    rw [pow_add 2 (3583 + q) (48 * (t + 1))]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left h48 (Nat.two_pow_pos _))
  -- `3 ^ 53 ≥ 2 ^ 84`, so `3 ^ (q + 1) ≥ 2 ^ (84 * s + r)` with `q + 1 = 53 * s + r`.
  set s := (q + 1) / 53 with hs
  set r := (q + 1) % 53 with hr
  have hqsr : 53 * s + r = q + 1 := Nat.div_add_mod (q + 1) 53
  have hr53 : r < 53 := Nat.mod_lt _ (by norm_num)
  have hlow : 2 ^ (84 * s + r) ≤ 3 ^ (q + 1) := by
    rw [← hqsr, pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) s)
      (Nat.pow_le_pow_left (by norm_num) r)
  have hlin := pow_ge_linear_near (t - 13)
  rw [show t - 13 + 13 = t by omega] at hlin
  have hexp : 3583 + q + 48 * (t + 1) ≤ 84 * s + r := by omega
  have : 2 ^ (3583 + q + 48 * (t + 1)) ≤ 2 ^ (84 * s + r) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  omega

end Collatz
