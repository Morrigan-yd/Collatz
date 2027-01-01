/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Circuits: one run of odd terms followed by one run of even terms

A *circuit* is a stretch of the shortcut trajectory whose parity pattern is `1 ^ a 0 ^ b`: the
first `a` terms are odd and the next `b` are even. This file holds the elementary part of
Steiner's theorem (R. P. Steiner, 1978: the only cycle of the shortcut map that is a single
circuit is `1 → 2 → 1`) and of Lemma A.1 of Rozier and Terracol (no paradoxical sequence is a
circuit).

* `circuit_equation`: along a circuit from `n`, `n + 1 = 2 ^ a * m` and
  `2 ^ b * shortIter (a + b) n + 1 = 3 ^ a * m` for some `m`.
* `circuit_cycle_equation`: if the circuit returns to `n` and `a > 0`, then
  `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` and `(2 ^ (a + b) - 3 ^ a) * m + 1 = 2 ^ b`.
* `eq_of_isParadoxical_circuit`: a paradoxical circuit returns to its start (the "acyclic case"
  of Rozier and Terracol, which is elementary, as they say).
* `circuit_small`: a kernel computation over `a < 4208` shows that
  `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` holds only for `a = b = 1`.
* `lt_of_two_pow_lt`: `2 ^ a < 2 ^ 3584 * a ^ 48` forces `a < 4208`.

The remaining step, that `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` forces
`2 ^ a < 2 ^ 3584 * a ^ 48`, needs a lower bound on `(a + b) log 2 - a log 3`; it is in
`Heavy/Circuits.lean`, which takes it from the gap bound of the vendored `EvanOman` library
(`logGap_nine`), in the weaker form `2 ^ (-3583) / a ^ 48` for which `circuit_small` is sized.
-/

@[expose] public section

namespace Collatz

/-! ## Runs of odd and of even terms -/

theorem shortIter_add (i j n : ℕ) : shortIter (i + j) n = shortIter j (shortIter i n) := by
  induction i generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.add_right_comm]
    exact ih (shortStep n)

theorem two_mul_shortStep_of_odd {n : ℕ} (h : n % 2 = 1) : 2 * shortStep n = 3 * n + 1 := by
  unfold shortStep
  split <;> omega

theorem two_mul_shortStep_of_even {n : ℕ} (h : n % 2 = 0) : 2 * shortStep n = n := by
  unfold shortStep
  split <;> omega

/-- Along a run of `a` odd terms, `2 ^ a * (T ^ a (n) + 1) = 3 ^ a * (n + 1)`. -/
theorem odd_run {a n : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1) :
    2 ^ a * (shortIter a n + 1) = 3 ^ a * (n + 1) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih =>
    have h0 : n % 2 = 1 := hodd 0 (by omega)
    have h1 := ih (n := shortStep n) (fun i hi => hodd (i + 1) (by omega))
    have h2 := two_mul_shortStep_of_odd h0
    show 2 ^ (a + 1) * (shortIter a (shortStep n) + 1) = 3 ^ (a + 1) * (n + 1)
    calc 2 ^ (a + 1) * (shortIter a (shortStep n) + 1)
        = 2 * (2 ^ a * (shortIter a (shortStep n) + 1)) := by ring
      _ = 3 ^ a * (2 * shortStep n + 2) := by rw [h1]; ring
      _ = 3 ^ (a + 1) * (n + 1) := by rw [h2]; ring

/-- Along a run of `b` even terms, `2 ^ b * T ^ b (x) = x`. -/
theorem even_run {b x : ℕ} (heven : ∀ i, i < b → shortIter i x % 2 = 0) :
    2 ^ b * shortIter b x = x := by
  induction b generalizing x with
  | zero => simp [shortIter]
  | succ b ih =>
    have h0 : x % 2 = 0 := heven 0 (by omega)
    have h1 := ih (x := shortStep x) (fun i hi => heven (i + 1) (by omega))
    have h2 := two_mul_shortStep_of_even h0
    show 2 ^ (b + 1) * shortIter b (shortStep x) = x
    calc 2 ^ (b + 1) * shortIter b (shortStep x)
        = 2 * (2 ^ b * shortIter b (shortStep x)) := by ring
      _ = x := by rw [h1, h2]

theorem shortOdd_of_even {b x : ℕ} (heven : ∀ i, i < b → shortIter i x % 2 = 0) :
    shortOdd b x = 0 := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    have h0 : x % 2 = 0 := heven 0 (by omega)
    have h1 := ih (x := shortStep x) (fun i hi => heven (i + 1) (by omega))
    show (if x % 2 = 0 then 0 else 1) + shortOdd b (shortStep x) = 0
    rw [h1]
    split <;> omega

/-- The even run of a circuit, seen from the end of its odd run. -/
theorem even_run_of_circuit {n a b : ℕ}
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) :
    ∀ i, i < b → shortIter i (shortIter a n) % 2 = 0 := by
  intro i hi
  rw [← shortIter_add]
  exact heven (a + i) (by omega) (by omega)

/-- A circuit `1 ^ a 0 ^ b` has `a` odd terms. -/
theorem shortOdd_circuit {n a b : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) : shortOdd (a + b) n = a := by
  have he := even_run_of_circuit heven
  clear heven
  induction a generalizing n with
  | zero =>
    rw [Nat.zero_add]
    exact shortOdd_of_even he
  | succ a ih =>
    have h0 : n % 2 = 1 := hodd 0 (by omega)
    have h1 := ih (n := shortStep n) (fun i hi => hodd (i + 1) (by omega)) he
    rw [Nat.add_right_comm]
    show (if n % 2 = 0 then 0 else 1) + shortOdd (a + b) (shortStep n) = a + 1
    rw [h1]
    split <;> omega

/-- Along a circuit `1 ^ a 0 ^ b` from `n`: `n + 1 = 2 ^ a * m` and
`2 ^ b * T ^ (a + b) (n) + 1 = 3 ^ a * m` for some `m`. -/
theorem circuit_equation {n a b : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) :
    ∃ m, n + 1 = 2 ^ a * m ∧ 2 ^ b * shortIter (a + b) n + 1 = 3 ^ a * m := by
  have e1 := odd_run hodd
  have e2 := even_run (even_run_of_circuit heven)
  rw [← shortIter_add] at e2
  have hdvd : 2 ^ a ∣ n + 1 := by
    have hc : Nat.Coprime (2 ^ a) (3 ^ a) := Nat.Coprime.pow a a (by decide)
    exact hc.dvd_of_dvd_mul_left ⟨_, e1.symm⟩
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, hm, ?_⟩
  rw [e2]
  rw [hm, ← Nat.mul_assoc, Nat.mul_comm (3 ^ a) (2 ^ a), Nat.mul_assoc] at e1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e1

/-- A circuit `1 ^ a 0 ^ b` with `a > 0` that returns to its start `n` satisfies
`3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` and `(2 ^ (a + b) - 3 ^ a) * m + 1 = 2 ^ b`, where
`n + 1 = 2 ^ a * m`. -/
theorem circuit_cycle_equation {n a b : ℕ} (ha : 0 < a)
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0)
    (hcyc : shortIter (a + b) n = n) :
    ∃ m, n + 1 = 2 ^ a * m ∧ 3 ^ a < 2 ^ (a + b) ∧ 2 ^ (a + b) < 3 ^ a + 2 ^ b ∧
      (2 ^ (a + b) - 3 ^ a) * m + 1 = 2 ^ b := by
  obtain ⟨m, h1, h2⟩ := circuit_equation hodd heven
  rw [hcyc] at h2
  have hPR : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by norm_num) ha.ne'
  have hQ0 : 0 < 2 ^ b := by positivity
  rw [pow_add]
  generalize 2 ^ a = P at h1 hPR
  generalize 3 ^ a = R at h2 hPR
  generalize 2 ^ b = Q at h2 hQ0
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at h1; omega
    · exact h
  -- `Q * P * m + 1 = R * m + Q`
  have e : P * Q * m + 1 = R * m + Q := by
    calc P * Q * m + 1 = Q * (P * m) + 1 := by ring
      _ = Q * (n + 1) + 1 := by rw [h1]
      _ = (Q * n + 1) + Q := by ring
      _ = R * m + Q := by rw [h2]
  have hlt : R < P * Q := by
    by_contra hle
    push Not at hle
    have h3 : P * Q * m ≤ R * m := Nat.mul_le_mul_right m hle
    have hQ : Q ≤ 1 := by omega
    have hQ1 : Q = 1 := by omega
    rw [hQ1, Nat.mul_one] at e
    have : P * m = R * m := by omega
    have := Nat.eq_of_mul_eq_mul_right hm this
    omega
  obtain ⟨D, hD⟩ : ∃ D, P * Q = R + D := ⟨P * Q - R, by omega⟩
  rw [hD, Nat.add_mul] at e
  have hDm : D * m + 1 = Q := by omega
  have hD0 : 0 < D := by omega
  have hDle : D ≤ D * m := Nat.le_mul_of_pos_right D hm
  refine ⟨m, h1, hlt, by omega, ?_⟩
  rw [hD, Nat.add_sub_cancel_left]
  exact hDm

/-- The acyclic case of Lemma A.1 of Rozier and Terracol: a paradoxical sequence whose parity
pattern is `1 ^ a 0 ^ b` returns to its start, and `a > 0`. -/
theorem eq_of_isParadoxical_circuit {n a b : ℕ} (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) (hp : IsParadoxical n (a + b)) :
    0 < a ∧ shortIter (a + b) n = n := by
  obtain ⟨hn, hgap, hle⟩ := hp
  rw [shortOdd_circuit hodd heven] at hgap
  obtain ⟨m, h1, h2⟩ := circuit_equation hodd heven
  rcases Nat.eq_zero_or_pos a with ha | ha
  · -- No odd term: the sequence only halves, so it cannot end at or above `n > 2`.
    exfalso
    subst ha
    rw [Nat.zero_add] at hgap hle h2
    have hb : 2 ≤ 2 ^ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h] at hgap; simp at hgap
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    simp only [pow_zero, Nat.one_mul] at h1 h2
    have : 2 * shortIter b n ≤ 2 ^ b * shortIter b n := Nat.mul_le_mul_right _ hb
    omega
  · refine ⟨ha, le_antisymm ?_ hle⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at h1; omega
      · exact h
    rw [pow_add] at hgap
    have h3 : 3 ^ a * m < 2 ^ a * 2 ^ b * m := Nat.mul_lt_mul_of_pos_right hgap hm
    have h4 : 2 ^ b * shortIter (a + b) n < 2 ^ b * (n + 1) := by
      rw [h1]
      calc 2 ^ b * shortIter (a + b) n < 3 ^ a * m := by omega
        _ < 2 ^ a * 2 ^ b * m := h3
        _ = 2 ^ b * (2 ^ a * m) := by ring
    have := Nat.lt_of_mul_lt_mul_left h4
    omega

/-! ## The finite check: `a < 4208` -/

/-- `circuitCheck k p3 p2 pb`, started at `p3 = 3 ^ a`, `p2 = 2 ^ L` with `L` the least exponent
such that `3 ^ a < 2 ^ L`, and `pb = 2 ^ (L - a)`, checks that `3 ^ a + 2 ^ (L - a) ≤ 2 ^ L` for
`a` and the `k - 1` numbers after it, carrying the three powers along. -/
def circuitCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, p3, p2, pb =>
    Nat.ble (p3 + pb) p2 &&
      cond (Nat.blt (3 * p3) (2 * p2))
        (circuitCheck k (3 * p3) (2 * p2) pb)
        (circuitCheck k (3 * p3) (4 * p2) (2 * pb))

theorem circuitCheck_spec : ∀ k a L, 3 ^ a < 2 ^ L → 2 ^ L ≤ 2 * 3 ^ a →
    circuitCheck k (3 ^ a) (2 ^ L) (2 ^ (L - a)) = true →
    ∀ a', a ≤ a' → a' < a + k →
      ∃ L', 3 ^ a' < 2 ^ L' ∧ 2 ^ L' ≤ 2 * 3 ^ a' ∧ 3 ^ a' + 2 ^ (L' - a') ≤ 2 ^ L' := by
  intro k
  induction k with
  | zero => intro a L _ _ _ a' h1 h2; omega
  | succ k ih =>
    intro a L hlt hle hchk a' h1 h2
    simp only [circuitCheck, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨hnow, hrest⟩ := hchk
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      exact ⟨L, hlt, hle, hnow⟩
    have haL : a < L := by
      have : 2 ^ a < 2 ^ L := lt_of_le_of_lt (Nat.pow_le_pow_left (by norm_num) a) hlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have e3 : 3 * 3 ^ a = 3 ^ (a + 1) := by ring
    have e2 : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
    have e4 : 4 * 2 ^ L = 2 ^ (L + 2) := by ring
    by_cases hc : 3 * 3 ^ a < 2 * 2 ^ L
    · have hb : Nat.blt (3 * 3 ^ a) (2 * 2 ^ L) = true := Nat.blt_eq.mpr hc
      rw [hb, Bool.cond_true] at hrest
      have epb : 2 ^ (L - a) = 2 ^ (L + 1 - (a + 1)) := by congr 1; omega
      rw [e3, e2, epb] at hrest
      exact ih (a + 1) (L + 1) (by rw [← e3, ← e2]; exact hc)
        (by rw [← e3, ← e2]; omega) hrest a' (by omega) (by omega)
    · have hb : Nat.blt (3 * 3 ^ a) (2 * 2 ^ L) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        exact hc (Nat.blt_eq.mp h')
      rw [hb, Bool.cond_false] at hrest
      have epb : 2 * 2 ^ (L - a) = 2 ^ (L + 2 - (a + 1)) := by
        rw [show L + 2 - (a + 1) = (L - a) + 1 by omega]; ring
      rw [e3, e4, epb] at hrest
      exact ih (a + 1) (L + 2) (by rw [← e3, ← e4]; omega)
        (by rw [← e3, ← e4]; omega) hrest a' (by omega) (by omega)

/-- The computation: `3 ^ a + 2 ^ (L - a) ≤ 2 ^ L` for `2 ≤ a < 4208`, where `L` is the least
exponent with `3 ^ a < 2 ^ L` (4206 recursive steps with numbers of up to 6670 bits). -/
theorem circuitCheck_run : circuitCheck 4206 9 16 4 = true := by
  decide +kernel

/-- For every `a` with `2 ≤ a < 4208` and every `L` with `3 ^ a < 2 ^ L`:
`3 ^ a + 2 ^ (L - a) ≤ 2 ^ L`. -/
theorem circuit_check_le {a L : ℕ} (ha : 2 ≤ a) (ha' : a < 4208) (hL : 3 ^ a < 2 ^ L) :
    3 ^ a + 2 ^ (L - a) ≤ 2 ^ L := by
  have hrun : circuitCheck 4206 (3 ^ 2) (2 ^ 4) (2 ^ (4 - 2)) = true := circuitCheck_run
  obtain ⟨L', h1, h2, h3⟩ :=
    circuitCheck_spec 4206 2 4 (by norm_num) (by norm_num) hrun a ha (by omega)
  rcases lt_trichotomy L L' with h | h | h
  · exfalso
    have : 2 ^ (L + 1) ≤ 2 ^ L' := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega
  · subst h
    exact h3
  · obtain ⟨f, rfl⟩ : ∃ f, L = f + 1 := ⟨L - 1, by omega⟩
    have h4 : 2 ^ L' ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (f + 1 - a) ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

/-- For `0 < a < 4208`, the inequalities `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` hold only for
`a = b = 1`. -/
theorem circuit_small {a b : ℕ} (ha : 0 < a) (ha' : a < 4208) (h1 : 3 ^ a < 2 ^ (a + b))
    (h2 : 2 ^ (a + b) < 3 ^ a + 2 ^ b) : a = 1 ∧ b = 1 := by
  rcases Nat.eq_or_lt_of_le ha with h | h
  · subst h
    refine ⟨rfl, ?_⟩
    rcases b with _ | _ | b
    · simp at h1
    · rfl
    · exfalso
      have e1 : 2 ^ (1 + (b + 2)) = 8 * 2 ^ b := by ring
      have e2 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
      rw [e1] at h2
      rw [e2] at h2
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
  · have := circuit_check_le (L := a + b) (by omega) ha' h1
    rw [Nat.add_sub_cancel_left] at this
    omega

/-! ## Large `a` -/

theorem pow_ge_linear (s : ℕ) : 4256 + 48 * s ≤ 2 ^ (s + 13) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show s + 1 + 13 = (s + 13) + 1 by omega, pow_succ]
    omega

/-- `2 ^ a < 2 ^ 3584 * a ^ 48` forces `a < 4208`. -/
theorem lt_of_two_pow_lt {a : ℕ} (h : 2 ^ a < 2 ^ 3584 * a ^ 48) : a < 4208 := by
  by_contra hge
  push Not at hge
  set t := Nat.log 2 a with ht
  have hlo : 2 ^ t ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hhi : a < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hlin : 3584 + 48 * (t + 1) ≤ a := by
    rcases Nat.lt_or_ge t 13 with h13 | h13
    · omega
    · have := pow_ge_linear (t - 13)
      rw [show t - 13 + 13 = t by omega] at this
      omega
  have h48 : a ^ 48 < (2 ^ (t + 1)) ^ 48 := Nat.pow_lt_pow_left hhi (by norm_num)
  have h3 : 2 ^ 3584 * a ^ 48 < 2 ^ (3584 + 48 * (t + 1)) := by
    rw [pow_add, Nat.mul_comm 48, pow_mul]
    exact Nat.mul_lt_mul_of_pos_left h48 (by positivity)
  have h4 : 2 ^ (3584 + 48 * (t + 1)) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlin
  omega

end Collatz
