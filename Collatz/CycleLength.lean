/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Collatz.Range
public import Collatz.Cycle

/-!
# A lower bound on the length of a cycle

A cycle through a number above 4 has at least 2510 steps. The argument is classical (Crandall,
Eliahou); what is specific to this file is that it rests only on the range verified in
`Collatz/Range.lean`.

Follow a cycle once around, with `K` odd steps and `L` halvings. Each halving divides by 2, and
each odd step multiplies by `3 + 1 / x`, which is more than 3 and, because the cycle stays above
the verified range, at most `3 + 1 / 100001`. Returning to the start therefore needs
`3 ^ K < 2 ^ L` and `2 ^ L * 100001 ^ K ≤ 300004 ^ K`. A computation in Lean's kernel shows that no
`K` below 971 allows both, and `K ≥ 971` forces `L ≥ 1539`.
-/

@[expose] public section

namespace Collatz

/-- The number of odd steps among the first `k` steps from `n`. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddSteps k (step n)

/-- The number of halvings among the first `k` steps from `n`. -/
def evenSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 1 else 0) + evenSteps k (step n)

theorem oddSteps_add_evenSteps (k n : Nat) : oddSteps k n + evenSteps k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h := ih (step n)
    simp only [oddSteps, evenSteps]
    split <;> omega

/-- Each odd step multiplies by more than 3 and each halving divides by 2. -/
theorem three_pow_mul_le (k n : Nat) :
    3 ^ oddSteps k n * n ≤ 2 ^ evenSteps k n * iter k n := by
  induction k generalizing n with
  | zero => simp [oddSteps, evenSteps]
  | succ k ih =>
    have h := ih (step n)
    rw [iter_succ]
    simp only [oddSteps, evenSteps]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      have hs : step (2 * q) = q := by rw [step_even hn]; omega
      rw [hs] at h ⊢
      rw [ite_eq_left hn, ite_eq_left hn, Nat.zero_add]
      calc 3 ^ oddSteps k q * (2 * q) = 2 * (3 ^ oddSteps k q * q) := by ring
        _ ≤ 2 * (2 ^ evenSteps k q * iter k q) := Nat.mul_le_mul_left 2 h
        _ = 2 ^ (1 + evenSteps k q) * iter k q := by ring
    · have hn' : ¬ n % 2 = 0 := by omega
      rw [step_odd hn] at h ⊢
      rw [ite_eq_right hn', ite_eq_right hn', Nat.zero_add]
      calc 3 ^ (1 + oddSteps k (3 * n + 1)) * n
          = 3 ^ oddSteps k (3 * n + 1) * (3 * n) := by ring
        _ ≤ 3 ^ oddSteps k (3 * n + 1) * (3 * n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := h

/-- If the first `k` values are all at least `m`, each odd step multiplies by at most
`3 + 1 / m`. -/
theorem two_pow_mul_le (m k n : Nat) (hm : ∀ j, j < k → m ≤ iter j n) :
    2 ^ evenSteps k n * iter k n * m ^ oddSteps k n ≤ (3 * m + 1) ^ oddSteps k n * n := by
  induction k generalizing n with
  | zero => simp [oddSteps, evenSteps]
  | succ k ih =>
    have hn0 : m ≤ n := hm 0 (by omega)
    have h := ih (step n) (fun j hj => hm (j + 1) (by omega))
    rw [iter_succ]
    simp only [oddSteps, evenSteps]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      have hs : step (2 * q) = q := by rw [step_even hn]; omega
      rw [hs] at h ⊢
      rw [ite_eq_left hn, ite_eq_left hn, Nat.zero_add]
      calc 2 ^ (1 + evenSteps k q) * iter k q * m ^ oddSteps k q
          = 2 * (2 ^ evenSteps k q * iter k q * m ^ oddSteps k q) := by ring
        _ ≤ 2 * ((3 * m + 1) ^ oddSteps k q * q) := Nat.mul_le_mul_left 2 h
        _ = (3 * m + 1) ^ oddSteps k q * (2 * q) := by ring
    · have hn' : ¬ n % 2 = 0 := by omega
      rw [step_odd hn] at h ⊢
      rw [ite_eq_right hn', ite_eq_right hn', Nat.zero_add]
      have hmn : m * (3 * n + 1) ≤ (3 * m + 1) * n := by nlinarith [hn0]
      calc 2 ^ evenSteps k (3 * n + 1) * iter k (3 * n + 1) * m ^ (1 + oddSteps k (3 * n + 1))
          = m * (2 ^ evenSteps k (3 * n + 1) * iter k (3 * n + 1) * m ^ oddSteps k (3 * n + 1)) := by
            ring
        _ ≤ m * ((3 * m + 1) ^ oddSteps k (3 * n + 1) * (3 * n + 1)) := Nat.mul_le_mul_left m h
        _ = (3 * m + 1) ^ oddSteps k (3 * n + 1) * (m * (3 * n + 1)) := by ring
        _ ≤ (3 * m + 1) ^ oddSteps k (3 * n + 1) * ((3 * m + 1) * n) :=
            Nat.mul_le_mul_left _ hmn
        _ = (3 * m + 1) ^ (1 + oddSteps k (3 * n + 1)) * n := by ring

/-! ## The arithmetic check -/

/-- Search upward from `L` for the first exponent with `t < 2 ^ L`. Its result is only a hint:
`cycOK` checks what it needs from it. -/
def findL (t : Nat) : Nat → Nat → Nat
  | 0, L => L
  | f + 1, L => if t < 2 ^ L then L else findL t f (L + 1)

/-- `cycOK m K` is `true` if no cycle with `K` odd steps can stay at or above `m`: for the least
`L` with `3 ^ K < 2 ^ L`, already `(3 * m + 1) ^ K < 2 ^ L * m ^ K`. -/
def cycOK (m K : Nat) : Bool :=
  let L := findL (3 ^ K) (K + 2) (K + K / 2)
  decide (2 ^ (L - 1) ≤ 3 ^ K) && decide ((3 * m + 1) ^ K < 2 ^ L * m ^ K)

theorem not_le_of_cycOK {m K : Nat} (h : cycOK m K = true) (L : Nat) (h1 : 3 ^ K < 2 ^ L) :
    ¬ 2 ^ L * m ^ K ≤ (3 * m + 1) ^ K := by
  simp only [cycOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hb⟩ := h
  generalize findL (3 ^ K) (K + 2) (K + K / 2) = L0 at ha hb
  have hlt : 2 ^ (L0 - 1) < 2 ^ L := Nat.lt_of_le_of_lt ha h1
  have hL : L0 ≤ L := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hpow : 2 ^ L0 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  intro hle
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (Nat.le_trans (Nat.mul_le_mul_right _ hpow) hle))

/-- `cycAll m n` is `true` if `cycOK m K` holds for every `K` from 1 to `n`. -/
def cycAll (m : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => cycOK m (n + 1) && cycAll m n

theorem cycOK_of_cycAll {m : Nat} : ∀ n, cycAll m n = true → ∀ K, 1 ≤ K → K ≤ n → cycOK m K = true
  | 0, _, K, h1, h2 => by omega
  | n + 1, h, K, h1, h2 => by
    simp only [cycAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge K (n + 1) with h3 | h3
    · exact cycOK_of_cycAll n h.2 K h1 (by omega)
    · have h4 : K = n + 1 := by omega
      subst h4
      exact h.1

theorem cycAll_check : cycAll 100001 970 = true := by decide +kernel

theorem two_pow_lt_three_pow : 2 ^ 1538 < 3 ^ 971 := by decide +kernel

/-- The three facts about a cycle that every later result starts from. If `n > 0` returns to
itself after `k > 0` steps and every value on the way is at least `m`, then, with `K` odd steps
and `L` halvings, there is at least one odd step, `3 ^ K < 2 ^ L`, and
`2 ^ L * m ^ K ≤ (3 * m + 1) ^ K`. -/
theorem cycle_inequalities {n k m : Nat} (hn0 : 0 < n) (hk : 0 < k) (hcyc : iter k n = n)
    (hm : ∀ j, m ≤ iter j n) :
    1 ≤ oddSteps k n ∧ 3 ^ oddSteps k n < 2 ^ evenSteps k n ∧
      2 ^ evenSteps k n * m ^ oddSteps k n ≤ (3 * m + 1) ^ oddSteps k n := by
  have hlow := three_pow_mul_le k n
  have hup := two_pow_mul_le m k n (fun j _ => hm j)
  have hKL := oddSteps_add_evenSteps k n
  rw [hcyc] at hlow hup
  generalize oddSteps k n = K at hlow hup hKL ⊢
  generalize evenSteps k n = L at hlow hup hKL ⊢
  have h1 : 3 ^ K ≤ 2 ^ L := Nat.le_of_mul_le_mul_right hlow hn0
  have h2 : 2 ^ L * m ^ K ≤ (3 * m + 1) ^ K := by
    have h3 : 2 ^ L * m ^ K * n ≤ (3 * m + 1) ^ K * n := by
      rw [Nat.mul_right_comm]
      exact hup
    exact Nat.le_of_mul_le_mul_right h3 hn0
  -- At least one odd step: halving alone never returns.
  have hK : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    have h3 : 2 ^ L ≤ 1 := by simpa using h2
    have h4 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hL1 : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    have h3 : 3 ^ 1 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
    have h4 : 3 ^ K ≤ 1 := by simpa using h1
    omega
  -- A power of 3 is odd and a positive power of 2 is even, so the inequality is strict.
  have h1' : 3 ^ K < 2 ^ L := by
    refine Nat.lt_of_le_of_ne h1 (fun heq => ?_)
    have ho : 3 ^ K % 2 = 1 := by simp [Nat.pow_mod]
    have he : 2 ^ L % 2 = 0 := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [Nat.pow_succ]
      omega
    omega
  exact ⟨hK, h1', h2⟩

-- The proof compares with `2 ^ 1538` and `3 ^ 971`; the elaborator's default limit on exponents is 256.
set_option exponentiation.threshold 2000 in
/-- A cycle through a number above 4 has at least 2510 steps, counting every halving and every
`3 * n + 1` step. -/
theorem cycle_length_ge (n k : Nat) (hn : 4 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    2510 ≤ k := by
  have hn0 : 0 < n := by omega
  -- The cycle stays above the verified range.
  have hbig : ∀ j, 100001 ≤ iter j n := by
    intro j
    by_contra hlt
    have hr : ReachesOne (iter j n) := reachesOne_of_le _ (iter_pos hn0 j) (by omega)
    have := mem_of_iter_eq_of_reachesOne hk hcyc (ReachesOne.of_iter hr)
    omega
  obtain ⟨hK, h1', h2⟩ := cycle_inequalities hn0 hk hcyc hbig
  have hKL := oddSteps_add_evenSteps k n
  generalize oddSteps k n = K at hK h1' h2 hKL
  generalize evenSteps k n = L at h1' h2 hKL
  have hK971 : 971 ≤ K := by
    by_contra hlt
    exact not_le_of_cycOK (cycOK_of_cycAll 970 cycAll_check K hK (by omega)) L h1' h2
  have hL : 1539 ≤ L := by
    by_contra hlt
    have h3 : 2 ^ L ≤ 2 ^ 1538 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 3 ^ 971 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK971
    have h5 := two_pow_lt_three_pow
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_lt h1') h3)))
  omega

end Collatz
