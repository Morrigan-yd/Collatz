/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.NearCycle

/-!
# Near-cycles, unconditionally: Lemma B.2 of Rozier and Terracol

A near-cycle is a shortcut trajectory with `shortIter j n = n + 1`. `Collatz/NearCycle.lean`
reduces Lemma B.2 of Rozier and Terracol (for `n ≠ 1`, such a trajectory is a paradoxical
sequence unless `j = n = 3`) to the claim that, with `q` the number of odd terms,
`2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` force `q = 2` and `j = 3`, and checks that
claim by a kernel computation for `q < 8192`. Here the rest of the claim is proved:

* `linearForm_lower_bound_neg`: for `K > 0` and `2 ^ J < 3 ^ K`, the gap `K log 3 - J log 2` is at
  least `2 ^ (-3583) / K ^ 48`. It is the other side of `linearForm_lower_bound`, from the same
  Padé approximants of the vendored `CollatzMCycles` library: that library's
  `CollatzMCycles.Diophantine.bad_case_bound` covers a positive linear form, and
  `bad_case_bound_neg` below is its argument for a negative one. `bad_case_bound_neg`,
  `measure_bound_neg` and `linearForm_lower_bound_neg` are adapted from that library's
  `bad_case_bound` and `measure_bound` (hamsade-google/collatz-mcycles-lean, Apache-2.0;
  H. Sadeghi, M. Firsching and G. Žužić) and from `linearForm_lower_bound` in
  `Heavy/MCycles.lean`; see `NOTICE`.
* `three_pow_succ_le_of_near`: the two inequalities force `3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48`,
  hence `q < 8192`.
* `near_pow_eq`: the claim for every `q`.
* `isParadoxical_of_shortIter_eq_add_one`: Lemma B.2, for the third list.

Rozier and Terracol use instead the bound `|2 ^ j - 3 ^ q| > 2.56 ^ q / 2` for `q > 12` (their
Lemma B.1), which they derive from Ellison's Theorem 3 (1971) for `q > 18` and check numerically
for `13 ≤ q ≤ 18`; it is not proved here.
-/

@[expose] public section

namespace Collatz

open CollatzMCycles.Diophantine

/-- The argument of `CollatzMCycles.Diophantine.bad_case_bound`, for a linear form
`Λ = L * l1 - (K - L) * l2` that is negative: if `r * l1` and `r * l2` are close to the integers
`P1` and `P2`, then `-Λ` is at least `(2 / 9) * D * J1 / (|r| + 1)`. -/
theorem bad_case_bound_neg {K L : ℕ} (hL1 : 1 ≤ L) (hLK : L ≤ K)
    {r P1 P2 : ℤ} {J1_val J2_val D_val : ℝ}
    (hD : 0 < D_val) (hJ1 : 0 < J1_val) (hJ2 : J2_val ≤ J1_val)
    (he1 : (r : ℝ) * l1 - P1 = D_val * J1_val)
    (he2 : (r : ℝ) * l2 - P2 = D_val * J2_val)
    (hLam : (L : ℝ) * l1 - ((K : ℝ) - L) * l2 < 0)
    (hsmall : (K : ℝ) * (|((r : ℝ) * l1 - P1)| + |((r : ℝ) * l2 - P2)|) ≤ 1 / 2) :
    (2 / 9 : ℝ) * D_val * J1_val / (|(r : ℝ)| + 1) ≤
      -((L : ℝ) * l1 - ((K : ℝ) - L) * l2) := by
  set Lam := (L : ℝ) * l1 - ((K : ℝ) - L) * l2
  set eps1 := (r : ℝ) * l1 - P1
  set eps2 := (r : ℝ) * l2 - P2
  rw [div_le_iff₀ (by positivity)]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hKL_nonneg : 0 ≤ (K : ℝ) - L := by
    have : (L : ℝ) ≤ K := by exact_mod_cast hLK
    linarith
  have heps_nonneg : 0 ≤ |eps1| + |eps2| := by positivity
  have heps_sum : |eps1| + |eps2| ≤ 1 / 2 := by nlinarith
  have heps1 : |eps1| ≤ 1 / 2 := by linarith [abs_nonneg eps2]
  have heps2 : |eps2| ≤ 1 / 2 := by linarith [abs_nonneg eps1]
  have hcomb : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤ 1 / 2 := by
    have htri : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤
        (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
      calc |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2|
          ≤ |(L : ℝ) * eps1| + |((K : ℝ) - L) * eps2| := abs_sub _ _
        _ = (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hKL_nonneg]
    have hleK : (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| ≤ (K : ℝ) * (|eps1| + |eps2|) := by
      have hid : (K : ℝ) * (|eps1| + |eps2|) - ((L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2|) =
          ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by ring
      have hpos : 0 ≤ ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by positivity
      linarith
    linarith
  have hnegLam : 0 < -Lam := by linarith
  set N : ℤ := (L : ℤ) * P1 - ((K : ℤ) - L) * P2
  rcases eq_or_ne N 0 with hN | hN
  · -- `N = 0`: then `P2 * Λ = L * (l2 * eps1 - l1 * eps2)`, which is positive, so `P2 < 0`.
    have hN_real : (L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ) = 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hN
      simpa [N] using this
    have hid : (P2 : ℝ) * Lam =
        (L : ℝ) * (l2 * eps1 - l1 * eps2) +
          l2 * ((L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ)) := by
      unfold Lam eps1 eps2
      ring
    rw [hN_real, mul_zero, add_zero] at hid
    have hW : (1 / 9 : ℝ) * D_val * J1_val ≤ l2 * eps1 - l1 * eps2 := by
      rw [he1, he2]
      have hl1 := l1_ge
      have hl21 := l2_sub_l1_ge
      have h1 : l1 * J2_val ≤ l1 * J1_val := mul_le_mul_of_nonneg_left hJ2 (by linarith)
      have h2 : (1 / 9 : ℝ) * J1_val ≤ (l2 - l1) * J1_val :=
        mul_le_mul_of_nonneg_right hl21 hJ1.le
      nlinarith
    have hW_pos : 0 < (1 / 9 : ℝ) * D_val * J1_val := by positivity
    have hLW : l2 * eps1 - l1 * eps2 ≤ (L : ℝ) * (l2 * eps1 - l1 * eps2) := by
      have : 0 ≤ l2 * eps1 - l1 * eps2 := by linarith
      nlinarith
    have hP2Lam : (1 / 9 : ℝ) * D_val * J1_val ≤ (P2 : ℝ) * Lam := by linarith
    -- `-P2 ≤ (|r| + 1) / 2`.
    have hr_l2 : -((r : ℝ) * l2) ≤ |(r : ℝ)| * (1 / 2) := by
      calc -((r : ℝ) * l2) ≤ |(r : ℝ) * l2| := neg_le_abs _
        _ = |(r : ℝ)| * l2 := by rw [abs_mul, abs_of_nonneg l2_nonneg]
        _ ≤ |(r : ℝ)| * (1 / 2) := mul_le_mul_of_nonneg_left l2_le (abs_nonneg _)
    have heps2' : eps2 ≤ |eps2| := le_abs_self _
    have hP2_eq : (P2 : ℝ) = (r : ℝ) * l2 - eps2 := by unfold eps2; ring
    have hP2_le : -(P2 : ℝ) ≤ (|(r : ℝ)| + 1) / 2 := by linarith
    have hLam_mul : (P2 : ℝ) * Lam ≤ ((|(r : ℝ)| + 1) / 2) * -Lam := by
      have e : (P2 : ℝ) * Lam = -(P2 : ℝ) * -Lam := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hP2_le hnegLam.le
    linarith
  · -- `N ≠ 0`: then `1 ≤ |N| ≤ |r| * |Λ| + 1 / 2`.
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    have hid : (N : ℝ) = (r : ℝ) * Lam + (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2)) := by
      unfold Lam eps1 eps2 N
      push_cast
      ring
    have htri2 := abs_add_le ((r : ℝ) * Lam) (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2))
    rw [← hid, abs_neg, abs_mul, abs_of_neg hLam] at htri2
    have hrLam : (1 / 2 : ℝ) ≤ |(r : ℝ)| * -Lam := by linarith
    have hDJ1 : D_val * J1_val ≤ 1 / 2 := by
      rw [← he1]
      exact (le_abs_self eps1).trans heps1
    nlinarith

/-- The Padé estimate of `CollatzMCycles.Diophantine.measure_bound`, for a negative linear form:
if `(K + L) log 2 < K log 3` with `1 ≤ L ≤ K`, then `K log 3 - (K + L) log 2` is at least
`(1 / 2) ^ (24 * (2 * m + 1) + 7)` whenever `K * 2 ^ 72 * (1 / 2) ^ m ≤ 1 / 2`. -/
theorem measure_bound_neg (K L m : ℕ) (hL1 : 1 ≤ L) (hLK : L ≤ K)
    (h0 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < 0)
    (hsmall : (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m) ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (24 * (2 * m + 1) + 7) ≤ K * Real.log 3 - ((K : ℝ) + L) * Real.log 2 := by
  have e : (K : ℝ) * Real.log 3 - ((K : ℝ) + L) * Real.log 2 =
      -(((K : ℝ) + L) * Real.log 2 - K * Real.log 3) := by ring
  rw [e, lambda_eq]
  rw [lambda_eq] at h0
  set k := 2 * m + 1
  have hk : Odd k := ⟨m, rfl⟩
  have hsmall' : (K : ℝ) * (|e1 k| + |e2 k|) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (smallness_bound m) (Nat.cast_nonneg K)).trans hsmall
  have hbad := bad_case_bound_neg hL1 hLK (D_scale_pos k) (J1_pos k)
    (by linarith [(J1_sub_J2_bounds hk).1]) (e1_eq k) (e2_eq k) h0 hsmall'
  exact (measure_step_bound m).trans hbad

/-- For `K > 0` and `2 ^ J < 3 ^ K`: `K log 3 − J log 2 ≥ 2⁻³⁵⁸³ / K ^ 48`. -/
theorem linearForm_lower_bound_neg (K J : ℕ) (hK : 0 < K) (h : 2 ^ J < 3 ^ K) :
    (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ K * Real.log 3 - J * Real.log 2 := by
  have hΛ : 0 < (K : ℝ) * Real.log 3 - J * Real.log 2 := by
    have h' : (2 : ℝ) ^ J < (3 : ℝ) ^ K := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc_le : (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ (1 / 2 : ℝ) ^ 3583 :=
    div_le_self (by positivity) (one_le_pow₀ hK1)
  by_cases hbig : (K : ℝ) / 4 ≤ (K : ℝ) * Real.log 3 - J * Real.log 2
  · refine le_trans ?_ hbig
    have hq : (1 / 2 : ℝ) ^ 3583 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ 3583 / (K : ℝ) ^ 48 ≤ (1 / 2 : ℝ) ^ 2 := hc_le.trans hq
      _ = 1 / 4 := by norm_num
      _ ≤ (K : ℝ) / 4 := by linarith
  · push Not at hbig
    -- `K < J`: otherwise the gap would be at least `K * log (3 / 2) ≥ K / 3`.
    have hKJ : K < J := by
      by_contra hle
      push Not at hle
      have hl2 : (1 / 3 : ℝ) ≤ Real.log 3 - Real.log 2 := by
        have h1 := one_sub_inv_le_log (x := 3 / 2) (by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num)] at h1
        norm_num at h1
        linarith
      have hJK : (J : ℝ) ≤ K := by exact_mod_cast hle
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : (J : ℝ) * Real.log 2 ≤ K * Real.log 2 := mul_le_mul_of_nonneg_right hJK hlog2.le
      nlinarith
    -- `J < 2 * K`, since `2 ^ J < 3 ^ K < 4 ^ K`.
    have hJ2K : J < 2 * K := by
      have h34 : 3 ^ K < 4 ^ K := Nat.pow_lt_pow_left (by norm_num) hK.ne'
      have h4 : (4 : ℕ) ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
      have : 2 ^ J < 2 ^ (2 * K) := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have hcast : (K : ℝ) + ((J - K : ℕ) : ℝ) = J := by
      rw [Nat.cast_sub hKJ.le]
      ring
    set b := Nat.log 2 K
    set m := b + 74
    have hK_lt : K < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hK_lt.le
    have hsmall : (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m) ≤ 1 / 2 := by
      calc (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m)
          ≤ (2 : ℝ) ^ (b + 1) * (2 ^ 72 * (1 / 2 : ℝ) ^ ((b + 1) + 72 + 1)) := by
            have hm : m = (b + 1) + 72 + 1 := by omega
            rw [hm]
            exact mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = ((2 : ℝ) * (1 / 2)) ^ (b + 1) * ((2 : ℝ) * (1 / 2)) ^ 72 * (1 / 2) := by
            rw [pow_add, pow_add, mul_pow, mul_pow]
            ring
        _ = 1 / 2 := by norm_num
    have h0 : ((K : ℝ) + ((J - K : ℕ) : ℝ)) * Real.log 2 - K * Real.log 3 < 0 := by
      rw [hcast]
      linarith
    have hmb := measure_bound_neg K (J - K) m (by omega) (by omega) h0 hsmall
    rw [hcast] at hmb
    refine le_trans ?_ hmb
    have hexp : 24 * (2 * m + 1) + 7 = 3583 + 48 * b := by omega
    have h2b : (2 : ℝ) ^ b ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 hK.ne'
    have hhalf : (1 / 2 : ℝ) ^ (48 * b) = (((2 : ℝ) ^ b) ^ 48)⁻¹ := by
      rw [← pow_mul, one_div, inv_pow, mul_comm]
    rw [hexp, pow_add, div_eq_mul_inv, hhalf]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2b 48)

/-- If `0 < q`, `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q`, then
`3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48`. The gap `q log 3 - j log 2` is at most
`2 ^ q / (4 * 2 ^ j)` under these inequalities and at least `2 ^ (-3583) / q ^ 48` by the Padé
estimate. -/
theorem three_pow_succ_le_of_near {q j : ℕ} (hq : 0 < q) (h1 : 2 ^ j < 3 ^ q)
    (h2 : 4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q) : 3 ^ (q + 1) ≤ 2 ^ (3583 + q) * q ^ 48 := by
  have hlb := linearForm_lower_bound_neg q j hq h1
  -- `3 * 3 ^ q ≤ 4 * 2 ^ j`, as `2 ^ q ≤ 3 ^ q`.
  have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by norm_num) q
  have h34 : 3 ^ (q + 1) ≤ 4 * 2 ^ j := by
    rw [pow_succ]
    omega
  -- The same inequalities over the reals.
  have hP : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2r : 4 * (3 : ℝ) ^ q ≤ 4 * (2 : ℝ) ^ j + (2 : ℝ) ^ q := by exact_mod_cast h2
  set Λ := (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 with hΛ
  have hΛeq : Λ = Real.log ((3 : ℝ) ^ q / (2 : ℝ) ^ j) := by
    rw [Real.log_div (by positivity) hP.ne', Real.log_pow, Real.log_pow]
  have hlog : Λ ≤ (3 : ℝ) ^ q / (2 : ℝ) ^ j - 1 := by
    rw [hΛeq]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hΛP : 4 * (Λ * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ q := by
    have e : ((3 : ℝ) ^ q / (2 : ℝ) ^ j - 1) * (2 : ℝ) ^ j = (3 : ℝ) ^ q - (2 : ℝ) ^ j := by
      field_simp
    have : Λ * (2 : ℝ) ^ j ≤ (3 : ℝ) ^ q - (2 : ℝ) ^ j := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right hlog hP.le
    linarith
  -- Combine with the lower bound.
  have hA : (0 : ℝ) < (q : ℝ) ^ 48 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) < (2 : ℝ) ^ 3583 := by positivity
  generalize ((1 : ℝ) / 2) ^ 3583 = c at hlb e
  generalize hPdef : (2 : ℝ) ^ 3583 = P at e hp
  have h3 : 4 * (c / (q : ℝ) ^ 48 * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ q := by
    have := mul_le_mul_of_nonneg_right hlb hP.le
    linarith
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hA] at h3
  have h4 : 4 * (2 : ℝ) ^ j ≤ P * (2 : ℝ) ^ q * (q : ℝ) ^ 48 := by
    have h5 := mul_le_mul_of_nonneg_right h3 hp.le
    have e3 : 4 * (c * (2 : ℝ) ^ j) * P = 4 * (2 : ℝ) ^ j * (c * P) := by ring
    rw [e3, e, mul_one] at h5
    have e4 : (2 : ℝ) ^ q * (q : ℝ) ^ 48 * P = P * (2 : ℝ) ^ q * (q : ℝ) ^ 48 := by ring
    linarith
  rw [← hPdef, ← pow_add] at h4
  have h5 : (4 * 2 ^ j : ℕ) ≤ 2 ^ (3583 + q) * q ^ 48 := by exact_mod_cast h4
  omega

/-- For every `q`, the inequalities `2 ^ j < 3 ^ q` and `4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q` hold only
for `q = 2` and `j = 3`. -/
theorem near_pow_eq {q j : ℕ} (h1 : 2 ^ j < 3 ^ q) (h2 : 4 * 3 ^ q ≤ 4 * 2 ^ j + 2 ^ q) :
    q = 2 ∧ j = 3 := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      simp at h1
    · exact h0
  exact near_pow_eq_of_lt (lt_8192_of_three_pow_succ_le (three_pow_succ_le_of_near hq h1 h2)) h1 h2

/-- Rozier and Terracol, Lemma B.2. -/
theorem isParadoxical_of_shortIter_eq_add_one {n j : ℕ} (hn : n ≠ 1)
    (h : shortIter j n = n + 1) (hex : ¬ (n = 3 ∧ j = 3)) : IsParadoxical n j :=
  isParadoxical_of_shortIter_eq_add_one_of_gap hn h hex near_pow_eq

end Collatz
