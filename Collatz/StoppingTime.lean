/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Descent
public import Collatz.Shortcut

/-!
# Terras's coefficient stopping time conjecture

For the shortcut map `T` of `Challenge.lean`, `T^j(n) = 3 ^ q / 2 ^ j * n + E` with
`q = shortOdd j n` and a remainder `E ≥ 0`. R. Terras (1976) conjectured that for `n ≥ 2` the
first `j` with `T^j(n) < n` is the first `j` with `3 ^ q < 2 ^ j`; this is his Conjecture 2.9, as
quoted by O. Rozier and C. Terracol (*Paradoxical behavior in Collatz sequences*, 2026, Section
1), who also report that J. C. Lagarias named it the coefficient stopping time conjecture.
`CoefficientStoppingTimeConjecture` states it without stopping-time functions. This file proves:

* `coefficientStoppingTime_iff_isParadoxical`: it says that every paradoxical sequence falls
  below its first term before it ends (Rozier and Terracol's C1 ⟺ C3);
* `noNontrivialCycle_of_coefficientStoppingTime`: it excludes every cycle but `1 → 4 → 2 → 1`;
* `exists_coefficient_lt_of_reachesOne`: a number above 1 that reaches 1 has a coefficient below
  1, with no hypothesis beyond that;
* `conjecture_of_coefficientStoppingTime`: with the previous theorem, under the conjecture, the
  Collatz conjecture says the same as "every coefficient eventually drops below 1";
* `coefficientStoppingTime_of_le`: it holds up to `10 ^ 5`, by a computation in Lean's kernel;
* `coefficientStoppingTime_of_isParadoxical_le_4614`: Rozier and Terracol's Conjecture 6.1
  implies it.

Core Lean and the vendored `Numlogic` library only: three of the statements have a power at the
top level, and a file that imports Mathlib would read it differently from `Challenge.lean`.
The facts about the shortcut map that `Collatz/Paradox.lean` proves under Mathlib are proved again
here, in the namespace `Collatz.StoppingTime`.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

namespace StoppingTime

/-! ## The shortcut map -/

theorem shortIter_eq_iterate (j n : Nat) : shortIter j n = iterate n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (shortStep n)

theorem shortOdd_eq_oddCount (j n : Nat) : shortOdd j n = oddCount n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    show (if n % 2 = 0 then 0 else 1) + shortOdd j (shortStep n)
      = (if n % 2 = 0 then 0 else 1) + oddCount (CollatzDescent.step n) j
    rw [ih]
    rfl

/-- `j` shortcut steps are `j + shortOdd j n` ordinary steps (`shortIter_eq_iter` of the list,
proved again here without Mathlib). -/
theorem shortIter_eq_iter_shortOdd (j n : Nat) : shortIter j n = iter (j + shortOdd j n) n := by
  rw [shortIter_eq_iterate, shortOdd_eq_oddCount]
  exact iterate_eq_iter n j

theorem shortIter_add (a b n : Nat) : shortIter (a + b) n = shortIter b (shortIter a n) := by
  rw [shortIter_eq_iterate, shortIter_eq_iterate, shortIter_eq_iterate]
  exact CollatzRunDescent.iterate_add_steps n a b

theorem shortIter_succ (j n : Nat) : shortIter (j + 1) n = shortStep (shortIter j n) := by
  rw [shortIter_add]
  rfl

theorem shortOdd_succ (j n : Nat) :
    shortOdd (j + 1) n = shortOdd j n + (if shortIter j n % 2 = 0 then 0 else 1) := by
  rw [shortOdd_eq_oddCount, shortOdd_eq_oddCount, shortIter_eq_iterate,
    CollatzRunDescent.oddCount_add_steps n j 1]
  rfl

/-- The remainder is never negative: `3 ^ q * n ≤ 2 ^ j * T^j(n)`. -/
theorem three_pow_shortOdd_mul_le (j n : Nat) : 3 ^ shortOdd j n * n ≤ 2 ^ j * shortIter j n := by
  rw [shortOdd_eq_oddCount, shortIter_eq_iterate]
  exact CollatzDescent.scaled_input_le_iterate n j

/-- Where the trajectory is below its start, the coefficient is below 1. -/
theorem three_pow_lt_of_shortIter_lt {j n : Nat} (h : shortIter j n < n) :
    3 ^ shortOdd j n < 2 ^ j := by
  have h1 := three_pow_shortOdd_mul_le j n
  have h2 : 2 ^ j * shortIter j n < 2 ^ j * n :=
    Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  have h3 : 3 ^ shortOdd j n * n < 2 ^ j * n := Nat.lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_right h3

/-- On a cycle of the shortcut map the coefficient is below 1. -/
theorem three_pow_lt_of_shortIter_eq {p n : Nat} (hn : 0 < n) (hp : 0 < p)
    (h : shortIter p n = n) : 3 ^ shortOdd p n < 2 ^ p := by
  have h1 := three_pow_shortOdd_mul_le p n
  rw [h] at h1
  have h2 : 3 ^ shortOdd p n ≤ 2 ^ p := Nat.le_of_mul_le_mul_right h1 hn
  have h3 : 3 ^ shortOdd p n % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  have h4 : 2 ^ p % 2 = 0 := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [Nat.pow_succ]
    omega
  omega

/-- At `j = 0` the coefficient is 1. -/
theorem pos_of_three_pow_lt {j n : Nat} (h : 3 ^ shortOdd j n < 2 ^ j) : 0 < j := by
  rcases j with _ | j
  · simp [shortOdd] at h
  · exact Nat.succ_pos j

/-! ## Cycles of the ordinary map -/

/-- From 1, 2 or 4 the trajectory stays among 1, 2 and 4. -/
theorem iter_mem_of_mem (k : Nat) {m : Nat} (h : m = 1 ∨ m = 2 ∨ m = 4) :
    iter k m = 1 ∨ iter k m = 2 ∨ iter k m = 4 := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    rw [iter_succ]
    apply ih
    rcases h with rfl | rfl | rfl <;> decide

theorem iter_mul_of_iter_eq {n k : Nat} (h : iter k n = n) (t : Nat) : iter (k * t) n = n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, iter_add, h, ih]

/-- On a cycle of length `k`, the value at time `s` is the value at time `s % k`. -/
theorem iter_mod {n k : Nat} (h : iter k n = n) (s : Nat) : iter s n = iter (s % k) n := by
  have e : iter (s % k + k * (s / k)) n = iter (s % k) n := by
    rw [iter_add, iter_mul_of_iter_eq h]
  rw [Nat.mod_add_div] at e
  exact e

/-- Among the first `k > 0` values of a sequence there is a least one. -/
theorem exists_min_lt (f : Nat → Nat) : ∀ k, 0 < k → ∃ i, i < k ∧ ∀ i', i' < k → f i ≤ f i'
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, by omega, fun i' hi' => ?_⟩
      have e : i' = 0 := by omega
      rw [e]
      exact Nat.le_refl _
    · obtain ⟨i, hi, hmin⟩ := exists_min_lt f k hk
      by_cases hle : f i ≤ f k
      · refine ⟨i, by omega, fun i' hi' => ?_⟩
        rcases Nat.lt_or_ge i' k with h1 | h1
        · exact hmin i' h1
        · have e : i' = k := by omega
          rw [e]
          exact hle
      · refine ⟨k, by omega, fun i' hi' => ?_⟩
        rcases Nat.lt_or_ge i' k with h1 | h1
        · have := hmin i' h1
          omega
        · have e : i' = k := by omega
          rw [e]
          exact Nat.le_refl _

/-- Every time of the ordinary trajectory is a time of the shortcut trajectory, or the time right
after one at which the term is odd. -/
theorem exists_shortcut_time (m : Nat) : ∀ s, ∃ j, s = j + shortOdd j m ∨
    (s = j + shortOdd j m + 1 ∧ shortIter j m % 2 = 1)
  | 0 => ⟨0, Or.inl rfl⟩
  | s + 1 => by
    obtain ⟨j, h | ⟨h, hodd⟩⟩ := exists_shortcut_time m s
    · have e := shortOdd_succ j m
      rcases Nat.mod_two_eq_zero_or_one (shortIter j m) with he | ho
      · exact ⟨j + 1, Or.inl (by rw [e, ite_eq_left he]; omega)⟩
      · exact ⟨j, Or.inr ⟨by omega, ho⟩⟩
    · have e := shortOdd_succ j m
      have ho : ¬ shortIter j m % 2 = 0 := by omega
      exact ⟨j + 1, Or.inl (by rw [e, ite_eq_right ho]; omega)⟩

/-! ## The kernel computation -/

/-- `descentFirst n fuel x p3 p2`, called with `x` the `j`-th term of the shortcut trajectory of
`n`, `p3 = 3 ^ q` for the number `q` of odd terms before it and `p2 = 2 ^ j`, is `true` if within
`fuel` more terms the trajectory gets below `n`, and at no term before that, from `x` on, is
`p3 < p2`. -/
def descentFirst (n : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, p3, p2 =>
    decide (x < n) ||
      (!decide (p3 < p2) &&
        descentFirst n fuel (shortStep x) (if x % 2 = 0 then p3 else 3 * p3) (2 * p2))

theorem exists_lt_of_descentFirst {n : Nat} :
    ∀ (fuel j : Nat),
      descentFirst n fuel (shortIter j n) (3 ^ shortOdd j n) (2 ^ j) = true →
      ∀ j', j ≤ j' → 3 ^ shortOdd j' n < 2 ^ j' → ∃ i, i ≤ j' ∧ shortIter i n < n
  | 0, _, h => by simp [descentFirst] at h
  | fuel + 1, j, h => by
    intro j' hjj' hlt
    simp only [descentFirst, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨j, hjj', h⟩
    · rcases Nat.eq_or_lt_of_le hjj' with heq | hgt
      · subst heq
        exact absurd hlt h1
      · have e1 : shortStep (shortIter j n) = shortIter (j + 1) n := (shortIter_succ j n).symm
        have e2 : (if shortIter j n % 2 = 0 then 3 ^ shortOdd j n else 3 * 3 ^ shortOdd j n)
            = 3 ^ shortOdd (j + 1) n := by
          rw [shortOdd_succ]
          split
          · rfl
          · rw [Nat.pow_succ, Nat.mul_comm]
        have e3 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [e1, e2, e3] at h2
        exact exists_lt_of_descentFirst fuel (j + 1) h2 j' hgt hlt

/-- `descentFirstRange fuel lo c` is `true` if `descentFirst` succeeds for each of the `c`
numbers `lo, lo + 4, …, lo + 4 * (c - 1)`. -/
def descentFirstRange (fuel lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => descentFirst (lo + 4 * c) fuel (lo + 4 * c) 1 1 && descentFirstRange fuel lo c

theorem exists_lt_of_descentFirstRange {fuel lo : Nat} :
    ∀ c, descentFirstRange fuel lo c = true →
      ∀ n j, lo ≤ n → n < lo + 4 * c → n % 4 = lo % 4 → 3 ^ shortOdd j n < 2 ^ j →
        ∃ i, i ≤ j ∧ shortIter i n < n
  | 0, _, n, _, h1, h2, _, _ => by omega
  | c + 1, h, n, j, h1, h2, h3, hlt => by
    simp only [descentFirstRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + 4 * c) with h4 | h4
    · exact exists_lt_of_descentFirstRange c h.2 n j h1 h4 h3 hlt
    · have h5 : n = lo + 4 * c := by omega
      subst h5
      exact exists_lt_of_descentFirst fuel 0 h.1 j (Nat.zero_le j) hlt

/-! Twenty-five runs of a thousand numbers `3 mod 4` each, from 3 to 99,999: about 300,000
recursive steps in all, some 12,000 per run. The fuel 200 is ample: below `10 ^ 5` no number needs
more than 135 shortcut steps to fall below itself. -/

theorem descentFirstRange_0 : descentFirstRange 200 3 1000 = true := by
  decide +kernel
theorem descentFirstRange_1 : descentFirstRange 200 4003 1000 = true := by
  decide +kernel
theorem descentFirstRange_2 : descentFirstRange 200 8003 1000 = true := by
  decide +kernel
theorem descentFirstRange_3 : descentFirstRange 200 12003 1000 = true := by
  decide +kernel
theorem descentFirstRange_4 : descentFirstRange 200 16003 1000 = true := by
  decide +kernel
theorem descentFirstRange_5 : descentFirstRange 200 20003 1000 = true := by
  decide +kernel
theorem descentFirstRange_6 : descentFirstRange 200 24003 1000 = true := by
  decide +kernel
theorem descentFirstRange_7 : descentFirstRange 200 28003 1000 = true := by
  decide +kernel
theorem descentFirstRange_8 : descentFirstRange 200 32003 1000 = true := by
  decide +kernel
theorem descentFirstRange_9 : descentFirstRange 200 36003 1000 = true := by
  decide +kernel
theorem descentFirstRange_10 : descentFirstRange 200 40003 1000 = true := by
  decide +kernel
theorem descentFirstRange_11 : descentFirstRange 200 44003 1000 = true := by
  decide +kernel
theorem descentFirstRange_12 : descentFirstRange 200 48003 1000 = true := by
  decide +kernel
theorem descentFirstRange_13 : descentFirstRange 200 52003 1000 = true := by
  decide +kernel
theorem descentFirstRange_14 : descentFirstRange 200 56003 1000 = true := by
  decide +kernel
theorem descentFirstRange_15 : descentFirstRange 200 60003 1000 = true := by
  decide +kernel
theorem descentFirstRange_16 : descentFirstRange 200 64003 1000 = true := by
  decide +kernel
theorem descentFirstRange_17 : descentFirstRange 200 68003 1000 = true := by
  decide +kernel
theorem descentFirstRange_18 : descentFirstRange 200 72003 1000 = true := by
  decide +kernel
theorem descentFirstRange_19 : descentFirstRange 200 76003 1000 = true := by
  decide +kernel
theorem descentFirstRange_20 : descentFirstRange 200 80003 1000 = true := by
  decide +kernel
theorem descentFirstRange_21 : descentFirstRange 200 84003 1000 = true := by
  decide +kernel
theorem descentFirstRange_22 : descentFirstRange 200 88003 1000 = true := by
  decide +kernel
theorem descentFirstRange_23 : descentFirstRange 200 92003 1000 = true := by
  decide +kernel
theorem descentFirstRange_24 : descentFirstRange 200 96003 1000 = true := by
  decide +kernel

theorem descentFirstRange_ok :
    ∀ r, r < 25 → descentFirstRange 200 (3 + 4000 * r) 1000 = true
  | 0, _ => descentFirstRange_0
  | 1, _ => descentFirstRange_1
  | 2, _ => descentFirstRange_2
  | 3, _ => descentFirstRange_3
  | 4, _ => descentFirstRange_4
  | 5, _ => descentFirstRange_5
  | 6, _ => descentFirstRange_6
  | 7, _ => descentFirstRange_7
  | 8, _ => descentFirstRange_8
  | 9, _ => descentFirstRange_9
  | 10, _ => descentFirstRange_10
  | 11, _ => descentFirstRange_11
  | 12, _ => descentFirstRange_12
  | 13, _ => descentFirstRange_13
  | 14, _ => descentFirstRange_14
  | 15, _ => descentFirstRange_15
  | 16, _ => descentFirstRange_16
  | 17, _ => descentFirstRange_17
  | 18, _ => descentFirstRange_18
  | 19, _ => descentFirstRange_19
  | 20, _ => descentFirstRange_20
  | 21, _ => descentFirstRange_21
  | 22, _ => descentFirstRange_22
  | 23, _ => descentFirstRange_23
  | 24, _ => descentFirstRange_24
  | r + 25, h => absurd h (by omega)

end StoppingTime

open StoppingTime

/-! ## The statements of `Challenge.lean` -/

/-- Rozier and Terracol, Section 1, C1 ⟺ C3: the coefficient stopping time conjecture holds
exactly when every paradoxical sequence falls below its first term before it ends. -/
theorem coefficientStoppingTime_iff_isParadoxical :
    CoefficientStoppingTimeConjecture ↔
      ∀ n j, IsParadoxical n j → ∃ i, i < j ∧ shortIter i n < n := by
  constructor
  · intro h n j hp
    obtain ⟨hn, hlt, hle⟩ := hp
    obtain ⟨i, hi, hlt'⟩ := h n j (by omega) hlt
    refine ⟨i, ?_, hlt'⟩
    rcases Nat.lt_or_eq_of_le hi with h1 | h1
    · exact h1
    · subst h1
      omega
  · intro h n j hn hlt
    by_cases hx : shortIter j n < n
    · exact ⟨j, Nat.le_refl j, hx⟩
    · rcases Nat.lt_or_ge 2 n with h2 | h2
      · obtain ⟨i, hi, h3⟩ := h n j ⟨h2, hlt, by omega⟩
        exact ⟨i, Nat.le_of_lt hi, h3⟩
      · -- `n = 2` falls to 1 in one step, and the coefficient is below 1 only from `j = 1` on.
        have e : n = 2 := by omega
        subst e
        exact ⟨1, pos_of_three_pow_lt hlt, by decide⟩

/-- The coefficient stopping time conjecture implies that `1 → 4 → 2 → 1` is the only cycle of
positive numbers.

Take the least term `m` of a cycle through `n`. It is odd, since half of an even term is also on
the cycle. If `m = 1`, the cycle is the known one. Otherwise, after the length `k` of the cycle the
ordinary trajectory of `m` is back at `m`; time `k` is a time of the shortcut trajectory, because
the only other times are those right after an odd term, whose value `3 x + 1` is even. So the
shortcut trajectory of `m` returns to `m`, with a coefficient below 1, and never goes below `m`. -/
theorem noNontrivialCycle_of_coefficientStoppingTime (h : CoefficientStoppingTimeConjecture) :
    NoNontrivialCycle := by
  intro n k hn hk hcyc
  obtain ⟨i0, hi0, hmin⟩ := exists_min_lt (fun i => iter i n) k hk
  have hm0 : 0 < iter i0 n := iter_pos hn i0
  have hge : ∀ s, iter i0 n ≤ iter s (iter i0 n) := by
    intro s
    rw [← iter_add, iter_mod hcyc (s + i0)]
    exact hmin _ (Nat.mod_lt _ hk)
  have hback : iter (k - i0) (iter i0 n) = n := by
    rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hi0), hcyc]
  have hret : iter k (iter i0 n) = iter i0 n := by
    rw [← iter_add, Nat.add_comm, iter_add, hcyc]
  generalize iter i0 n = m at hm0 hge hback hret
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · have h1 := hge 1
      rw [iter_one, step_even he] at h1
      omega
    · exact ho
  by_cases hm1 : m = 1
  · rw [← hback, hm1]
    exact iter_mem_of_mem _ (Or.inl rfl)
  exfalso
  obtain ⟨j, hj | ⟨hj, hx⟩⟩ := exists_shortcut_time m k
  · -- Time `k` is a shortcut time: the shortcut trajectory of `m` returns to `m`.
    have hsc : shortIter j m = m := by rw [shortIter_eq_iter_shortOdd, ← hj, hret]
    have hj0 : 0 < j := by
      rcases j with _ | j
      · have e : shortOdd 0 m = 0 := rfl
        omega
      · exact Nat.succ_pos j
    have hlt := three_pow_lt_of_shortIter_eq hm0 hj0 hsc
    obtain ⟨i, -, hi⟩ := h m j (by omega) hlt
    have h1 := hge (i + shortOdd i m)
    rw [← shortIter_eq_iter_shortOdd] at h1
    omega
  · -- Time `k` comes right after an odd term `x`, so `m = 3 * x + 1` would be even.
    have h1 : iter k m = 3 * shortIter j m + 1 := by
      rw [hj, iter_succ', ← shortIter_eq_iter_shortOdd, step_odd hx]
    omega

/-- If the trajectory of a number above 1 reaches 1, the coefficient of its shortcut trajectory
eventually drops below 1: at the first time the shortcut trajectory is below the start, the
coefficient is below 1. -/
theorem exists_coefficient_lt_of_reachesOne (n : Nat) (hn : 1 < n) (h : ReachesOne n) :
    ∃ j, 3 ^ shortOdd j n < 2 ^ j := by
  obtain ⟨t, ht⟩ := (reachesOne_iff_exists_iterate (by omega)).mp h
  exact ⟨t, three_pow_lt_of_shortIter_lt (by rw [shortIter_eq_iterate, ht]; exact hn)⟩

/-- The coefficient stopping time conjecture and "every coefficient eventually drops below 1"
together give the Collatz conjecture: every number above 1 falls below itself. -/
theorem conjecture_of_coefficientStoppingTime (h : CoefficientStoppingTimeConjecture)
    (hdrop : ∀ n, 1 < n → ∃ j, 3 ^ shortOdd j n < 2 ^ j) : ∀ n, 0 < n → ReachesOne n := by
  refine conjecture_iff_descent.mpr fun n hn => ?_
  obtain ⟨j, hj⟩ := hdrop n hn
  obtain ⟨i, -, hi⟩ := h n j hn hj
  exact ⟨i + shortOdd i n, by rw [← shortIter_eq_iter_shortOdd]; exact hi⟩

/-- The coefficient stopping time conjecture holds for every number from 2 to `10 ^ 5`. An even
number falls below itself after one step, and a number `1 mod 4` above 1 after two; the numbers
`3 mod 4` are the kernel runs above. -/
theorem coefficientStoppingTime_of_le (n j : Nat) (hn : 1 < n) (hle : n ≤ 100000)
    (h : 3 ^ shortOdd j n < 2 ^ j) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  have hj := pos_of_three_pow_lt h
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · refine ⟨1, hj, ?_⟩
    show shortStep n < n
    unfold shortStep
    rw [ite_eq_left he]
    omega
  · have hn' : ¬ n % 2 = 0 := by omega
    have hs : shortStep n = (3 * n + 1) / 2 := by
      unfold shortStep
      rw [ite_eq_right hn']
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
    · -- `4 a + 1 → 6 a + 2 → 3 a + 1`; the coefficient after one step is `3 / 2`.
      have hj2 : 2 ≤ j := by
        rcases (by omega : j = 1 ∨ 2 ≤ j) with e | e
        · subst e
          have e' : shortOdd 1 n = 1 := by
            show (if n % 2 = 0 then 0 else 1) + 0 = 1
            rw [ite_eq_right hn']
          rw [e'] at h
          exact absurd h (by decide)
        · exact e
      refine ⟨2, hj2, ?_⟩
      show shortStep (shortStep n) < n
      have hev : (3 * n + 1) / 2 % 2 = 0 := by omega
      rw [hs]
      unfold shortStep
      rw [ite_eq_left hev]
      omega
    · have hr := descentFirstRange_ok ((n - 3) / 4000) (by omega)
      exact exists_lt_of_descentFirstRange 1000 hr n j (by omega) (by omega) (by omega) h

/-- **Conditional on Rozier and Terracol's Conjecture 6.1.** If no paradoxical sequence starts
above 4614, the coefficient stopping time conjecture holds: a paradoxical sequence then starts in
the range above, so it falls below its first term before it ends. -/
theorem coefficientStoppingTime_of_isParadoxical_le_4614
    (h : ∀ n j, IsParadoxical n j → n ≤ 4614) : CoefficientStoppingTimeConjecture := by
  refine coefficientStoppingTime_iff_isParadoxical.mpr fun n j hp => ?_
  have h1 := h n j hp
  obtain ⟨hn, hlt, hle⟩ := hp
  obtain ⟨i, hi, hlt'⟩ := coefficientStoppingTime_of_le n j (by omega) (by omega) hlt
  refine ⟨i, ?_, hlt'⟩
  rcases Nat.lt_or_eq_of_le hi with h2 | h2
  · exact h2
  · subst h2
    omega

end Collatz
