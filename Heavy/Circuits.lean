/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.MCycles
public import Collatz.Circuit

/-!
# Circuits, unconditionally: Steiner's theorem and Lemma A.1 of Rozier and Terracol

A circuit is a stretch of the shortcut trajectory with parity pattern `1 ^ a 0 ^ b`: `a` odd
terms, then `b` even terms. `Collatz/Circuit.lean` reduces a circuit that returns to its start
`n` to the inequalities `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b` with `n + 1 = 2 ^ a * m` and
`(2 ^ (a + b) - 3 ^ a) * m + 1 = 2 ^ b`, and checks by a kernel computation that for `a < 4208`
only `a = b = 1` satisfies them. Here the gap bound `linearForm_lower_bound` (the gap
`(a + b) log 2 - a log 3` is at least `2 ^ (-3583) / a ^ 48`, the weaker form of `logGap_nine`
that the kernel computation of `Collatz/Circuit.lean` was sized for) shows that they force
`a < 4208` (`circuit_gap`). Together, for the third list:

* `circuit_eq_one`: Steiner (1978), the only circuit that is a cycle is `1 → 2 → 1`.
* `not_isParadoxical_of_circuit`: Rozier and Terracol, Lemma A.1, no paradoxical sequence is a
  circuit.

and two lemmas of the library that are not statements of any list, because they restate what
the formalizations named below already have:

* `steiner_equation`: Steiner (1978), the equation `(2 ^ (k + l) - 3 ^ k) * h = 2 ^ l - 1` has
  only the solution `k = l = h = 1` in positive integers.
* `not_isMCycle_one`: no number above 2 lies on a cycle of the shortcut map with exactly one local
  minimum (the case `m = 1` of `not_isMCycle_of_le_91`, without its search-range hypothesis).

Steiner's theorem has been formalized before with no hypothesis (visvirial/collatz-conjecture-lean,
`Collatz.no_circuit`, without Baker's theorem; IgnatiusPang/collatz-lean4-verified,
`no_nontrivial_one_circuit_cycles`; mmusson/collatz, cycles with at most two runs of odd terms);
none of them was built or checked here, and nothing is taken from them.
-/

@[expose] public section

namespace Collatz

/-- If `0 < a` and `3 ^ a < 2 ^ (a + b) < 3 ^ a + 2 ^ b`, then `2 ^ a < 2 ^ 3584 * a ^ 48`. The
gap `(a + b) log 2 - a log 3` is at most `2 / 2 ^ a` under these inequalities and at least
`2 ^ (-3583) / a ^ 48` by `linearForm_lower_bound`. -/
theorem circuit_gap {a b : ℕ} (ha : 0 < a) (h1 : 3 ^ a < 2 ^ (a + b))
    (h2 : 2 ^ (a + b) < 3 ^ a + 2 ^ b) : 2 ^ a < 2 ^ 3584 * a ^ 48 := by
  have hlb := linearForm_lower_bound a (a + b) ha h1
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h2b : 2 * 2 ^ b ≤ 2 ^ (a + b) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ h2a
  have hX2 : 2 ^ (a + b) < 2 * 3 ^ a := by omega
  -- The same inequalities over the reals.
  have hR : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
  have hQ : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2r : (2 : ℝ) ^ (a + b) < (3 : ℝ) ^ a + (2 : ℝ) ^ b := by exact_mod_cast h2
  have hX2r : (2 : ℝ) ^ (a + b) < 2 * (3 : ℝ) ^ a := by exact_mod_cast hX2
  set Λ := ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 with hΛ
  have hΛeq : Λ = Real.log ((2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a) := by
    rw [Real.log_div (by positivity) hR.ne', Real.log_pow, Real.log_pow]
  have hlog : Λ ≤ (2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a - 1 := by
    rw [hΛeq]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hΛZ : Λ * (3 : ℝ) ^ a < (2 : ℝ) ^ b := by
    have e : ((2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a - 1) * (3 : ℝ) ^ a
        = (2 : ℝ) ^ (a + b) - (3 : ℝ) ^ a := by
      field_simp
    calc Λ * (3 : ℝ) ^ a ≤ ((2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a - 1) * (3 : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right hlog hR.le
      _ = (2 : ℝ) ^ (a + b) - (3 : ℝ) ^ a := e
      _ < (2 : ℝ) ^ b := by linarith
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by positivity) hlb
  have hΛX : Λ * ((2 : ℝ) ^ a * (2 : ℝ) ^ b) < 2 * (2 : ℝ) ^ b := by
    rw [← pow_add]
    have := mul_lt_mul_of_pos_left hX2r hΛpos
    linarith
  have hΛa : Λ * (2 : ℝ) ^ a < 2 := by
    have e : Λ * ((2 : ℝ) ^ a * (2 : ℝ) ^ b) = (Λ * (2 : ℝ) ^ a) * (2 : ℝ) ^ b := by ring
    rw [e] at hΛX
    exact lt_of_mul_lt_mul_right hΛX hQ.le
  -- Combine with the lower bound.
  have hA : (0 : ℝ) < (a : ℝ) ^ 48 := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have h3 : (1 / 2 : ℝ) ^ 3583 / (a : ℝ) ^ 48 * (2 : ℝ) ^ a < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlb (by positivity)) hΛa
  rw [div_mul_eq_mul_div, div_lt_iff₀ hA] at h3
  have e : ((1 : ℝ) / 2) ^ 3583 * (2 : ℝ) ^ 3583 = 1 := by
    rw [← mul_pow]
    norm_num
  have h4 : (2 : ℝ) ^ a < (2 : ℝ) ^ 3584 * (a : ℝ) ^ 48 := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ 3583 := by positivity
    rw [show (3584 : ℕ) = 3583 + 1 by norm_num, pow_succ]
    generalize ((1 : ℝ) / 2) ^ 3583 = q at h3 e
    generalize (2 : ℝ) ^ 3583 = P at e hp ⊢
    have h5 := mul_lt_mul_of_pos_right h3 hp
    have e3 : q * (2 : ℝ) ^ a * P = (2 : ℝ) ^ a * (q * P) := by ring
    rw [e3, e, mul_one] at h5
    have e4 : 2 * (a : ℝ) ^ 48 * P = P * 2 * (a : ℝ) ^ 48 := by ring
    linarith
  exact_mod_cast h4

/-- Steiner (1978): for `k > 0` and `l > 0`, the only solution of
`(2 ^ (k + l) - 3 ^ k) * h = 2 ^ l - 1` is `k = l = h = 1`. A lemma of the library, not a
statement of the lists: Steiner's theorem is formalized in the repositories named in the module
documentation. -/
theorem steiner_equation {k l h : ℕ} (hk : 0 < k) (hl : 0 < l)
    (heq : (2 ^ (k + l) - 3 ^ k) * h = 2 ^ l - 1) : k = 1 ∧ l = 1 ∧ h = 1 := by
  have hQ : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  generalize hD : 2 ^ (k + l) - 3 ^ k = D at heq
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.zero_mul] at heq; omega
    · exact h0
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, Nat.mul_zero] at heq; omega
    · exact h0
  have hle : D ≤ D * h := Nat.le_mul_of_pos_right D hh
  have h1 : 3 ^ k < 2 ^ (k + l) := by omega
  have h2 : 2 ^ (k + l) < 3 ^ k + 2 ^ l := by omega
  obtain ⟨rfl, rfl⟩ := circuit_small hk (lt_of_two_pow_lt (circuit_gap hk h1 h2)) h1 h2
  norm_num at hD
  subst hD
  omega

/-- Steiner (1978): the only cycle of the shortcut map that is one run of odd terms followed by
one run of even terms is `1 → 2 → 1`. -/
theorem circuit_eq_one {n a b : ℕ} (ha : 0 < a)
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0)
    (hcyc : shortIter (a + b) n = n) : n = 1 ∧ a = 1 ∧ b = 1 := by
  obtain ⟨m, hm, h1, h2, hD⟩ := circuit_cycle_equation ha hodd heven hcyc
  obtain ⟨rfl, rfl⟩ := circuit_small ha (lt_of_two_pow_lt (circuit_gap ha h1 h2)) h1 h2
  norm_num at hD hm
  omega

/-- Rozier and Terracol, Lemma A.1: no paradoxical sequence has parity pattern `1 ^ a 0 ^ b`. -/
theorem not_isParadoxical_of_circuit {n a b : ℕ}
    (hodd : ∀ i, i < a → shortIter i n % 2 = 1)
    (heven : ∀ i, a ≤ i → i < a + b → shortIter i n % 2 = 0) :
    ¬ IsParadoxical n (a + b) := by
  intro hp
  obtain ⟨ha, hcyc⟩ := eq_of_isParadoxical_circuit hodd heven hp
  obtain ⟨rfl, -, -⟩ := circuit_eq_one ha hodd heven hcyc
  exact absurd hp.1 (by norm_num)

/-! ## Cycles with one local minimum -/

theorem shortIter_eq_iterate_collatzShortcut (k y : ℕ) :
    shortIter k y = collatzShortcut^[k] y := by
  have hcs : collatzShortcut = shortStep := shortcut_eq_collatzShortcut.symm.trans
    shortcut_eq_shortStep
  rw [hcs]
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (shortStep y)

/-- No number above 2 lies on a cycle of the shortcut map with exactly one local minimum: Steiner's
theorem in the language of m-cycles. A lemma of the library, not a statement of the lists; it
follows from `circuit_eq_one`, read from the cycle's local minimum. -/
theorem not_isMCycle_one (n : ℕ) (hn : 2 < n) : ¬ IsMCycle 1 n := by
  rw [isMCycle_iff]
  rintro ⟨hn0, p, hp, hper, -, hcard⟩
  obtain ⟨i₀, he₀, ho₀⟩ := CollatzMCycles.exists_even_odd hn0 hp hper
  set r := i₀ + 1 with hr
  -- The trajectory seen from the local minimum `collatzShortcut^[r] n`.
  have hy : ∀ t, shortIter t (collatzShortcut^[r] n) = collatzShortcut^[r + t] n := by
    intro t
    rw [shortIter_eq_iterate_collatzShortcut, ← Function.iterate_add_apply, Nat.add_comm]
  -- Every index where an even term is followed by an odd one gives a local minimum.
  have hmem : ∀ i, Even (collatzShortcut^[i] n) → Odd (collatzShortcut^[i + 1] n) →
      i % p ∈ (Finset.range p).filter fun i =>
        collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
        collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n := by
    intro i he ho
    rw [Finset.mem_filter, Finset.mem_range, CollatzMCycles.localMin_iff hn0]
    refine ⟨Nat.mod_lt _ hp, ?_, ?_⟩
    · rw [← CollatzMCycles.iterate_mod_period hper]
      exact he
    · have : collatzShortcut^[i % p + 1] n = collatzShortcut^[i + 1] n := by
        rw [CollatzMCycles.iterate_mod_period hper (i % p + 1),
          CollatzMCycles.iterate_mod_period hper (i + 1), Nat.mod_add_mod]
      rw [this]
      exact ho
  -- The odd run from the local minimum.
  have hex1 : ∃ t, collatzShortcut^[r + t] n % 2 = 0 :=
    ⟨p - 1, by
      rw [show r + (p - 1) = i₀ + p by omega, CollatzMCycles.iterate_add_period hper]
      exact Nat.even_iff.mp he₀⟩
  classical
  set a := Nat.find hex1 with ha_def
  have ha_even : collatzShortcut^[r + a] n % 2 = 0 := Nat.find_spec hex1
  have ha_odd : ∀ t, t < a → collatzShortcut^[r + t] n % 2 = 1 := by
    intro t ht
    have := Nat.find_min hex1 ht
    omega
  have ha_le : a ≤ p - 1 := Nat.find_min' hex1 (by
    rw [show r + (p - 1) = i₀ + p by omega, CollatzMCycles.iterate_add_period hper]
    exact Nat.even_iff.mp he₀)
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, Nat.add_zero] at ha_even
      have := Nat.odd_iff.mp ho₀
      omega
    · exact h
  -- The even run after it.
  have hex2 : ∃ t, collatzShortcut^[r + a + t] n % 2 = 1 :=
    ⟨p - a, by
      rw [show r + a + (p - a) = r + p by omega, CollatzMCycles.iterate_add_period hper]
      exact Nat.odd_iff.mp ho₀⟩
  set b := Nat.find hex2 with hb_def
  have hb_odd : collatzShortcut^[r + a + b] n % 2 = 1 := Nat.find_spec hex2
  have hb_even : ∀ t, t < b → collatzShortcut^[r + a + t] n % 2 = 0 := by
    intro t ht
    have := Nat.find_min hex2 ht
    omega
  have hb_le : b ≤ p - a := Nat.find_min' hex2 (by
    rw [show r + a + (p - a) = r + p by omega, CollatzMCycles.iterate_add_period hper]
    exact Nat.odd_iff.mp ho₀)
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, Nat.add_zero] at hb_odd
      omega
    · exact h
  rcases Nat.lt_or_ge (a + b) p with hlt | hge
  · -- A second local minimum, at `r + a + b - 1`: two local minima in all.
    have hm1 := hmem (r + a + (b - 1))
      (Nat.even_iff.mpr (hb_even (b - 1) (by omega)))
      (Nat.odd_iff.mpr (by rw [show r + a + (b - 1) + 1 = r + a + b by omega]; exact hb_odd))
    have hm2 := hmem i₀ he₀ ho₀
    have hne : (r + a + (b - 1)) % p ≠ i₀ % p := by
      intro h
      have h' : (i₀ + (a + b)) % p = (i₀ + 0) % p := by
        rw [show i₀ + (a + b) = r + a + (b - 1) by omega, h, Nat.add_zero]
      have h'' := Nat.ModEq.add_left_cancel' i₀ h'
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h''
      omega
    have : 1 < ((Finset.range p).filter fun i =>
        collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
        collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n).card :=
      Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
    omega
  · -- One odd run and one even run fill the whole cycle: a circuit, so Steiner applies.
    have hab : a + b = p := by omega
    have hodd : ∀ i, i < a → shortIter i (collatzShortcut^[r] n) % 2 = 1 := by
      intro i hi
      rw [hy]
      exact ha_odd i hi
    have heven : ∀ i, a ≤ i → i < a + b → shortIter i (collatzShortcut^[r] n) % 2 = 0 := by
      intro i h1 h2
      rw [hy, show r + i = r + a + (i - a) by omega]
      exact hb_even (i - a) (by omega)
    have hcyc : shortIter (a + b) (collatzShortcut^[r] n) = collatzShortcut^[r] n := by
      rw [hy, hab, CollatzMCycles.iterate_add_period hper]
    obtain ⟨h1, -, -⟩ := circuit_eq_one ha_pos hodd heven hcyc
    -- So `n` lies on the orbit of 1.
    have hn' : n = collatzShortcut^[r * (p - 1)] (collatzShortcut^[r] n) := by
      rw [← Function.iterate_add_apply, show r * (p - 1) + r = 0 + p * r by
        rw [Nat.zero_add, Nat.mul_comm p r]
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.mul_succ],
        CollatzMCycles.iterate_add_mul_period hper]
      rfl
    rw [h1] at hn'
    have := CollatzMCycles.iterate_collatzShortcut_one (r * (p - 1))
    rw [← hn'] at this
    omega

end Collatz
