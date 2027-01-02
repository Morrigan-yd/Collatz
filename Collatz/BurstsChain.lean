/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.BurstsLeast

/-!
# The chain inequality: the odd terms of a window against its least term

For a stretch `n, T n, …, T^j n` of the shortcut trajectory (`T = shortStep`) that ends at or
above its start (`n ≤ T^j n`), with `q` odd terms and at most `R` bursts (maximal runs of odd
terms) among its first `j` terms, and `m` the least of those terms,

  `2 ^ (5 ^ R * q) ≤ (m + 1) ^ (5 * chainW R)`, where `3 * chainW R = 8 ^ R - 5 ^ R`

(`two_pow_shortOdd_le_of_min`). In real terms, `q ≤ 5 * chainW R / 5 ^ R * log₂ (m + 1)`: about
`15.8 * log₂ (m + 1)` for `R = 5`. It bounds the number of odd terms, not the length, so it is
sharper than the bound on the length in `Collatz/Bursts.lean`, which it does not use.

**The stretch lemma** (`stretch_bound`). Along a burst of `a` odd terms from `y`, `y + 1` is
multiplied by `3 ^ a / 2 ^ a` and `2 ^ a ≤ y + 1`; an even term only halves. The lemma carries a
budget: if `2 ^ s * (y + 1) ≤ 3 ^ s * M`, as after `s` odd steps from a term `M - 1`, then over
`k` terms from `y` with `b` bursts and `q` odd terms,
`2 ^ (5 ^ b * (s + q)) ≤ 2 ^ (8 ^ b * s) * M ^ (5 * chainW b)`. Each burst passes the budget on
and pays for itself with `3 ^ 5 ≤ 2 ^ 8`.

**The window.** The least term `m = T^p n` is `n` or follows an even term, so no burst is split at
it (`shortBursts_split_of_min`). The stretch lemma from `m` to `T^j n`, with no budget, bounds the
odd terms after `m`; with `n ≤ T^j n` the same odd terms give the budget for the stretch from `n`
to `m`; the two bounds multiply (`chainW_add`).

This is the method of Simons and de Weger (2005) and of C. Hercher (2023, Lemma 20, between two
successive local minima) for cycles. In Lean, M. Musson's mmusson/collatz
(`papers-lean/simons-de-weger-2005/RunGrowth.lean`) bounds the odd steps of a stretch from a run
start to a run start with the same `chainW` (`runs_growth`; its recursion
`W (r + 1) = 5 ^ r + 8 * W r` gives the same values), and its `runs_bound_of_min` is the chain
inequality for a cycle through its odd least term, combined there with a bound on that term;
read in source, not built or checked here. For paradoxical sequences the real
form of the inequality, with the split at a small interior term and `n ≤ T^j n` closing the
loop, is Theorem 5.2 of the public repository Polik9000/Collatz-conjecture (Phase 3, December
2026; on paper, not refereed, no license, not formalized; read in source), with `log₂ 3` in
place of `8 / 5`.

Core Lean only, like `Collatz/BurstsLeast.lean`, on which it builds. The counting lemmas of the
first section were moved here from `Collatz/Bursts.lean`, which imports this file. None of these
is a statement of the lists; the chain inequality is used in the proof of
`isParadoxical_and_shortBursts_le_seven_iff` (`Heavy/FewBursts.lean`).
-/

@[expose] public section

namespace Collatz

namespace Bursts

/-! ## Counting bursts -/

theorem shortBursts_succ (j n : Nat) :
    shortBursts (j + 1) n =
      (if n % 2 = 1 ∧ (j = 0 ∨ shortStep n % 2 = 0) then 1 else 0) +
        shortBursts j (shortStep n) := rfl

theorem shortBursts_succ_of_even {j n : Nat} (h : n % 2 = 0) :
    shortBursts (j + 1) n = shortBursts j (shortStep n) := by
  rw [shortBursts_succ, ite_eq_right (by omega), Nat.zero_add]

theorem lt_shortStep_of_odd {y : Nat} (h : y % 2 = 1) : y < shortStep y := by
  unfold shortStep
  split <;> omega

theorem shortStep_le_of_even {y : Nat} (h : y % 2 = 0) : shortStep y ≤ y := by
  unfold shortStep
  split <;> omega

/-- One more term never lowers the count. -/
theorem shortBursts_le_succ : ∀ k n, shortBursts k n ≤ shortBursts (k + 1) n
  | 0, _ => Nat.zero_le _
  | 1, n => by
    rw [shortBursts_succ, shortBursts_succ 1, shortBursts_succ 0]
    have e1 : shortBursts 0 (shortStep n) = 0 := rfl
    have e2 : shortBursts 0 (shortStep (shortStep n)) = 0 := rfl
    rw [e1, e2]
    split <;> split <;> split <;> omega
  | k + 2, n => by
    rw [shortBursts_succ (k + 1), shortBursts_succ (k + 2)]
    have : shortBursts (k + 1) (shortStep n) ≤ shortBursts (k + 2) (shortStep n) :=
      shortBursts_le_succ (k + 1) (shortStep n)
    split <;> split <;> omega

theorem shortBursts_mono {k k' : Nat} (h : k ≤ k') (n : Nat) :
    shortBursts k n ≤ shortBursts k' n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (shortBursts_le_succ _ _)

/-- A burst of `a > 0` odd terms at the start, followed by an even term or by the end of the
window, adds one burst. -/
theorem shortBursts_odd_run : ∀ a m n, 0 < a → (∀ i, i < a → shortIter i n % 2 = 1) →
    (m = 0 ∨ shortIter a n % 2 = 0) → shortBursts (a + m) n = shortBursts m (shortIter a n) + 1
  | 0, _, _, h, _, _ => absurd h (Nat.lt_irrefl 0)
  | 1, m, n, _, hodd, hend => by
    have h0 : n % 2 = 1 := hodd 0 (by omega)
    have hend' : m = 0 ∨ shortStep n % 2 = 0 := hend
    rw [show 1 + m = m + 1 by omega, shortBursts_succ, ite_eq_left ⟨h0, hend'⟩]
    exact Nat.add_comm _ _
  | a + 2, m, n, _, hodd, hend => by
    have h1 : shortStep n % 2 = 1 := hodd 1 (by omega)
    rw [show a + 2 + m = (a + 1 + m) + 1 by omega, shortBursts_succ, ite_eq_right (by omega),
      Nat.zero_add]
    exact shortBursts_odd_run (a + 1) m (shortStep n) (by omega)
      (fun i hi => hodd (i + 1) (by omega)) hend

/-- Splitting the window after an even term counts every burst once. -/
theorem shortBursts_split : ∀ p m n, shortIter p n % 2 = 0 →
    shortBursts (p + 1 + m) n = shortBursts (p + 1) n + shortBursts m (shortIter (p + 1) n)
  | 0, m, n, h => by
    have h' : n % 2 = 0 := h
    rw [show 0 + 1 + m = m + 1 by omega, shortBursts_succ_of_even h',
      shortBursts_succ_of_even h']
    exact (Nat.zero_add _).symm
  | p + 1, m, n, h => by
    rw [show p + 1 + 1 + m = (p + 1 + m) + 1 by omega, shortBursts_succ,
      shortBursts_succ (p + 1), shortBursts_split p m (shortStep n) h]
    show _ = _ + shortBursts m (shortIter (p + 1) (shortStep n))
    split <;> split <;> omega

/-- From an odd or an even term, the run of terms of the same parity, cut off at `k`. -/
theorem exists_run : ∀ k n, 0 < k → ∃ a, 0 < a ∧ a ≤ k ∧
    (∀ i, i < a → shortIter i n % 2 = n % 2) ∧ (a = k ∨ shortIter a n % 2 ≠ n % 2)
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, n, _ => by
    by_cases hk : k = 0
    · subst hk
      exact ⟨1, by omega, Nat.le_refl _, fun i hi => by rw [show i = 0 by omega]; rfl, Or.inl rfl⟩
    by_cases hs : shortStep n % 2 = n % 2
    · obtain ⟨a, ha0, hak, hrun, hend⟩ := exists_run k (shortStep n) (by omega)
      refine ⟨a + 1, by omega, by omega, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · rfl
        · show shortIter i (shortStep n) % 2 = n % 2
          rw [← hs]
          exact hrun i (by omega)
      · rcases hend with h | h
        · exact Or.inl (by omega)
        · right
          show shortIter a (shortStep n) % 2 ≠ n % 2
          rw [← hs]
          exact h
    · exact ⟨1, by omega, by omega, fun i hi => by rw [show i = 0 by omega]; rfl, Or.inr hs⟩

end Bursts

namespace BurstsChain

theorem shortIter_succ (k n : Nat) : shortIter (k + 1) n = shortStep (shortIter k n) :=
  BurstsLeast.shortIter_add k 1 n

/-! ## The weight `chainW` -/

/-- `chainW 0 = 0` and `chainW (b + 1) = 8 ^ b + 5 * chainW b`, so `3 * chainW b = 8 ^ b - 5 ^ b`:
0, 1, 13, 129, 1157, 9881, … -/
def chainW : Nat → Nat
  | 0 => 0
  | b + 1 => 8 ^ b + 5 * chainW b

theorem chainW_alt : ∀ a, 8 ^ a + 5 * chainW a = 8 * chainW a + 5 ^ a
  | 0 => rfl
  | a + 1 => by
    have ih := chainW_alt a
    show 8 ^ (a + 1) + 5 * (8 ^ a + 5 * chainW a) = 8 * (8 ^ a + 5 * chainW a) + 5 ^ (a + 1)
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem chainW_add (a : Nat) : ∀ b, chainW (a + b) = 8 ^ b * chainW a + 5 ^ a * chainW b
  | 0 => by
    show chainW a = 1 * chainW a + 5 ^ a * 0
    rw [Nat.one_mul, Nat.mul_zero, Nat.add_zero]
  | b + 1 => by
    have ih := chainW_add a b
    have h1 := chainW_alt a
    show 8 ^ (a + b) + 5 * chainW (a + b) =
      8 ^ (b + 1) * chainW a + 5 ^ a * (8 ^ b + 5 * chainW b)
    rw [ih, Nat.pow_add, Nat.pow_succ]
    have h2 : 8 ^ b * (8 ^ a + 5 * chainW a) = 8 ^ b * (8 * chainW a + 5 ^ a) := by rw [h1]
    generalize 8 ^ a = P at h2 ⊢
    generalize 8 ^ b = B at h2 ⊢
    generalize 5 ^ a = Q at h2 ⊢
    generalize chainW a = Wa at h2 ⊢
    generalize chainW b = Wb
    grind

theorem chainW_mono {b R : Nat} (h : b ≤ R) : 5 ^ (R - b) * chainW b ≤ chainW R := by
  have e := chainW_add b (R - b)
  rw [Nat.add_sub_cancel' h] at e
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.le_add_right _ _)

theorem chainW_pos {R : Nat} (h : 0 < R) : 0 < chainW R := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  show 0 < 8 ^ r + 5 * chainW r
  have : 0 < 8 ^ r := Nat.pow_pos (by omega)
  omega

/-! ## Odd terms -/

theorem shortOdd_add : ∀ a k n, shortOdd (a + k) n = shortOdd a n + shortOdd k (shortIter a n)
  | 0, k, n => by
    show shortOdd (0 + k) n = 0 + shortOdd k n
    rw [Nat.zero_add, Nat.zero_add]
  | a + 1, k, n => by
    rw [show a + 1 + k = (a + k) + 1 by omega]
    show (if n % 2 = 0 then 0 else 1) + shortOdd (a + k) (shortStep n) =
      ((if n % 2 = 0 then 0 else 1) + shortOdd a (shortStep n)) +
        shortOdd k (shortIter a (shortStep n))
    rw [shortOdd_add a k (shortStep n), Nat.add_assoc]

theorem shortOdd_of_odd_run : ∀ a n, (∀ i, i < a → shortIter i n % 2 = 1) → shortOdd a n = a
  | 0, _, _ => rfl
  | a + 1, n, h => by
    have h0 : n % 2 = 1 := h 0 (by omega)
    show (if n % 2 = 0 then 0 else 1) + shortOdd a (shortStep n) = a + 1
    rw [ite_eq_right (by omega),
      shortOdd_of_odd_run a (shortStep n) (fun i hi => h (i + 1) (by omega)), Nat.add_comm]

/-- Along a burst of `a` odd terms from `n`, `2 ^ a * (T^a n + 1) = 3 ^ a * (n + 1)`. -/
theorem odd_run : ∀ a n, (∀ i, i < a → shortIter i n % 2 = 1) →
    2 ^ a * (shortIter a n + 1) = 3 ^ a * (n + 1)
  | 0, n, _ => by
    show 1 * (n + 1) = 1 * (n + 1)
    rfl
  | a + 1, n, h => by
    have ih := odd_run a (shortStep n) (fun i hi => h (i + 1) (by omega))
    have h2 := BurstsLeast.two_mul_shortStep_odd (y := n) (h 0 (by omega))
    show 2 ^ (a + 1) * (shortIter a (shortStep n) + 1) = 3 ^ (a + 1) * (n + 1)
    generalize shortIter a (shortStep n) = X at ih ⊢
    generalize shortStep n = z at ih h2
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 2 ^ a * 2 * (X + 1) = 2 * (2 ^ a * (X + 1)) := by grind
      _ = 2 * (3 ^ a * (z + 1)) := by rw [ih]
      _ = 3 ^ a * (2 * (z + 1)) := by grind
      _ = 3 ^ a * (3 * (n + 1)) := by rw [h2]
      _ = 3 ^ a * 3 * (n + 1) := by grind

/-- Along a burst of `a` odd terms from `n`, `2 ^ a ≤ n + 1`. -/
theorem two_pow_le_succ_of_odd_run {a n : Nat} (h : ∀ i, i < a → shortIter i n % 2 = 1) :
    2 ^ a ≤ n + 1 := by
  have hd : 2 ^ a ∣ 3 ^ a * (n + 1) := ⟨shortIter a n + 1, (odd_run a n h).symm⟩
  have hc : Nat.Coprime (2 ^ a) (3 ^ a) := Nat.Coprime.pow a a (by decide)
  exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd)

/-- `2 ^ q * (T^k y + 1) ≤ 3 ^ q * (y + 1)` with `q = shortOdd k y`: the upper bound of Rozier
and Terracol's Theorem 2.4 (`shortIter_remainder_upper`) with `2 ^ q ≤ 2 ^ k`. -/
theorem two_pow_shortOdd_mul_succ_le (k y : Nat) :
    2 ^ shortOdd k y * (shortIter k y + 1) ≤ 3 ^ shortOdd k y * (y + 1) := by
  have h := shortIter_remainder_upper k y
  have hqk : 2 ^ shortOdd k y ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (shortOdd_le k y)
  have hK : 0 < 2 ^ k := Nat.pow_pos (by omega)
  generalize 2 ^ shortOdd k y = Q at h hqk ⊢
  generalize 3 ^ shortOdd k y = P at h ⊢
  generalize 2 ^ k = K at h hqk hK
  generalize shortIter k y = X at h ⊢
  apply Nat.le_of_mul_le_mul_left _ hK
  calc K * (Q * (X + 1)) = Q * (K * X + K) := by grind
    _ ≤ P * (K + Q * y) := h
    _ ≤ P * (K + K * y) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hqk) _)
    _ = K * (P * (y + 1)) := by grind

/-! ## The stretch lemma -/

/-- The burst step: `2 ^ (s + a) ≤ 3 ^ s * M` gives `2 ^ (5 * (s + a)) ≤ 2 ^ (8 * s) * M ^ 5`,
as `3 ^ 5 ≤ 2 ^ 8`. -/
theorem burst_step {s a M : Nat} (h : 2 ^ (s + a) ≤ 3 ^ s * M) :
    2 ^ (5 * (s + a)) ≤ 2 ^ (8 * s) * M ^ 5 := by
  calc 2 ^ (5 * (s + a)) = (2 ^ (s + a)) ^ 5 := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ (3 ^ s * M) ^ 5 := Nat.pow_le_pow_left h 5
    _ = (3 ^ 5) ^ s * M ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s 5, Nat.pow_mul]
    _ ≤ (2 ^ 8) ^ s * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) s)
    _ = 2 ^ (8 * s) * M ^ 5 := by rw [← Nat.pow_mul]

/-- The stretch lemma. If `2 ^ s * (y + 1) ≤ 3 ^ s * M` (a budget of `s` odd steps from `M`),
then over the first `k` terms from `y`, with `b` bursts and `q` odd terms among them,
`2 ^ (5 ^ b * (s + q)) ≤ 2 ^ (8 ^ b * s) * M ^ (5 * chainW b)`. -/
theorem stretch_bound : ∀ k y s M, 2 ^ s * (y + 1) ≤ 3 ^ s * M →
    2 ^ (5 ^ shortBursts k y * (s + shortOdd k y)) ≤
      2 ^ (8 ^ shortBursts k y * s) * M ^ (5 * chainW (shortBursts k y)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro y s M h
  rcases k with _ | k
  · show 2 ^ (5 ^ 0 * (s + 0)) ≤ 2 ^ (8 ^ 0 * s) * M ^ (5 * 0)
    simp
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · -- An even first term only halves.
    have e2 : shortOdd (k + 1) y = shortOdd k (shortStep y) := by
      show (if y % 2 = 0 then 0 else 1) + shortOdd k (shortStep y) = _
      rw [ite_eq_left hy, Nat.zero_add]
    rw [Bursts.shortBursts_succ_of_even hy, e2]
    have := Bursts.shortStep_le_of_even hy
    exact ih k (by omega) (shortStep y) s M
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h)
  · -- A burst of `a` odd terms, then the rest of the window from `z = T^a y`.
    obtain ⟨a, ha0, hak, hrun, hend⟩ := Bursts.exists_run (k + 1) y (by omega)
    have hodd : ∀ i, i < a → shortIter i y % 2 = 1 := fun i hi => (hrun i hi).trans hy
    have hend' : k + 1 - a = 0 ∨ shortIter a y % 2 = 0 := by
      rcases hend with h' | h'
      · left; omega
      · right; omega
    have hk : a + (k + 1 - a) = k + 1 := by omega
    have eb := Bursts.shortBursts_odd_run a (k + 1 - a) y ha0 hodd hend'
    have eq := shortOdd_add a (k + 1 - a) y
    rw [hk] at eb eq
    rw [shortOdd_of_odd_run a y hodd] at eq
    rw [eb, eq]
    have hrun' := odd_run a y hodd
    have h2a := two_pow_le_succ_of_odd_run hodd
    have hlt : k + 1 - a < k + 1 := by omega
    generalize k + 1 - a = r at hlt ⊢
    generalize hz : shortIter a y = z at hrun' ⊢
    -- The budget passes on to `z`, with `a` more odd steps.
    have hbud : 2 ^ (s + a) * (z + 1) ≤ 3 ^ (s + a) * M := by
      calc 2 ^ (s + a) * (z + 1) = 2 ^ s * (2 ^ a * (z + 1)) := by rw [Nat.pow_add, Nat.mul_assoc]
        _ = 3 ^ a * (2 ^ s * (y + 1)) := by rw [hrun', Nat.mul_left_comm]
        _ ≤ 3 ^ a * (3 ^ s * M) := Nat.mul_le_mul_left _ h
        _ = 3 ^ (s + a) * M := by rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm a s]
    have ih' := ih r hlt z (s + a) M hbud
    -- The burst pays for itself.
    have hstep : 2 ^ (5 * (s + a)) ≤ 2 ^ (8 * s) * M ^ 5 := by
      apply burst_step
      calc 2 ^ (s + a) = 2 ^ s * 2 ^ a := Nat.pow_add _ _ _
        _ ≤ 2 ^ s * (y + 1) := Nat.mul_le_mul_left _ h2a
        _ ≤ 3 ^ s * M := h
    generalize shortBursts r z = b at ih' ⊢
    generalize shortOdd r z = q at ih' ⊢
    show 2 ^ (5 ^ (b + 1) * (s + (a + q))) ≤
      2 ^ (8 ^ (b + 1) * s) * M ^ (5 * (8 ^ b + 5 * chainW b))
    calc 2 ^ (5 ^ (b + 1) * (s + (a + q)))
        = (2 ^ (5 ^ b * (s + a + q))) ^ 5 := by
          rw [← Nat.pow_mul, Nat.pow_succ, Nat.add_assoc, Nat.mul_right_comm]
      _ ≤ (2 ^ (8 ^ b * (s + a)) * M ^ (5 * chainW b)) ^ 5 := Nat.pow_le_pow_left ih' 5
      _ = (2 ^ (5 * (s + a))) ^ 8 ^ b * M ^ (5 * (5 * chainW b)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
          congr 2 <;> grind
      _ ≤ (2 ^ (8 * s) * M ^ 5) ^ 8 ^ b * M ^ (5 * (5 * chainW b)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep _)
      _ = 2 ^ (8 ^ (b + 1) * s) * M ^ (5 * (8 ^ b + 5 * chainW b)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
          congr 2 <;> grind

/-! ## The window -/

/-- The least of the first `j` terms is the start or follows an even term, so the bursts before
and after it add up. -/
theorem shortBursts_split_of_min {n j p : Nat} (hp : p < j)
    (hmin : ∀ i, i < j → shortIter p n ≤ shortIter i n) :
    shortBursts j n = shortBursts p n + shortBursts (j - p) (shortIter p n) := by
  rcases p with _ | p'
  · show shortBursts j n = 0 + shortBursts (j - 0) n
    rw [Nat.zero_add, Nat.sub_zero]
  · have heven : shortIter p' n % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (shortIter p' n) with h | h
      · exact h
      · have h1 := Bursts.lt_shortStep_of_odd h
        rw [← shortIter_succ] at h1
        have h2 := hmin p' (by omega)
        omega
    have := Bursts.shortBursts_split p' (j - (p' + 1)) n heven
    rw [show p' + 1 + (j - (p' + 1)) = j by omega] at this
    exact this

/-- A bound with `b` bursts gives the bound with any `R ≥ b`. -/
theorem chain_mono {q b R M : Nat} (h : 2 ^ (5 ^ b * q) ≤ M ^ (5 * chainW b)) (hM : 1 ≤ M)
    (hb : b ≤ R) : 2 ^ (5 ^ R * q) ≤ M ^ (5 * chainW R) := by
  have hw := chainW_mono hb
  calc 2 ^ (5 ^ R * q) = (2 ^ (5 ^ b * q)) ^ 5 ^ (R - b) := by
        rw [← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_cancel' hb]
    _ ≤ (M ^ (5 * chainW b)) ^ 5 ^ (R - b) := Nat.pow_le_pow_left h _
    _ = M ^ (5 * (5 ^ (R - b) * chainW b)) := by
        rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm (chainW b)]
    _ ≤ M ^ (5 * chainW R) := Nat.pow_le_pow_right hM (Nat.mul_le_mul_left _ hw)

/-- **The chain inequality.** If the first `j` terms from `n` end at or above `n`, with at most
`R` bursts and `q` odd terms among them, and `m = T^p n` (`p < j`) is the least of them, then
`2 ^ (5 ^ R * q) ≤ (m + 1) ^ (5 * chainW R)`. -/
theorem two_pow_shortOdd_le_of_min {n j p R : Nat} (hle : n ≤ shortIter j n) (hp : p < j)
    (hmin : ∀ i, i < j → shortIter p n ≤ shortIter i n) (hR : shortBursts j n ≤ R) :
    2 ^ (5 ^ R * shortOdd j n) ≤ (shortIter p n + 1) ^ (5 * chainW R) := by
  have hb := shortBursts_split_of_min hp hmin
  have hq := shortOdd_add p (j - p) n
  have hy := BurstsLeast.shortIter_add p (j - p) n
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hp)] at hq hy
  rw [hb] at hR
  rw [hq]
  generalize shortIter p n = m at hy hR ⊢
  generalize j - p = t at hy hR ⊢
  -- The tail, from `m` to `T^j n`, with no budget.
  have htail := stretch_bound t m 0 (m + 1) (Nat.le_refl _)
  rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at htail
  have hU := two_pow_shortOdd_mul_succ_le t m
  rw [← hy] at hU
  -- `n ≤ T^j n` closes the loop: the odd terms of the tail are a budget for the head.
  have hloop : 2 ^ shortOdd t m * (n + 1) ≤ 3 ^ shortOdd t m * (m + 1) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hU
  have hhead := stretch_bound p n (shortOdd t m) (m + 1) hloop
  generalize shortBursts p n = bh at hhead hR
  generalize shortBursts t m = bt at htail hR
  generalize shortOdd p n = qh at hhead
  generalize shortOdd t m = qt at htail hhead
  apply chain_mono _ (by omega) hR
  calc 2 ^ (5 ^ (bh + bt) * (qh + qt))
      = (2 ^ (5 ^ bh * (qt + qh))) ^ 5 ^ bt := by
        rw [← Nat.pow_mul, Nat.pow_add, Nat.add_comm qh, Nat.mul_right_comm]
    _ ≤ (2 ^ (8 ^ bh * qt) * (m + 1) ^ (5 * chainW bh)) ^ 5 ^ bt := Nat.pow_le_pow_left hhead _
    _ = (2 ^ (5 ^ bt * qt)) ^ 8 ^ bh * (m + 1) ^ (5 * (5 ^ bt * chainW bh)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        congr 2 <;> grind
    _ ≤ ((m + 1) ^ (5 * chainW bt)) ^ 8 ^ bh * (m + 1) ^ (5 * (5 ^ bt * chainW bh)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htail _)
    _ = (m + 1) ^ (5 * chainW (bh + bt)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm bh bt, chainW_add bt bh, Nat.mul_add,
          Nat.mul_assoc, Nat.mul_comm (chainW bt)]

/-- The control: without the growth across bursts the inequality fails. At `(n, j) = (7, 8)`,
with 5 odd terms, 3 bursts and least term 5, `2 ^ (5 ^ 3 * 5) > 6 ^ (5 ^ 3)`, while the chain
inequality `2 ^ 625 ≤ 6 ^ 645` holds. -/
theorem chain_control : 6 ^ (5 ^ 3) < 2 ^ (5 ^ 3 * shortOdd 8 7) ∧
    2 ^ (5 ^ 3 * shortOdd 8 7) ≤ (shortIter 7 7 + 1) ^ (5 * chainW 3) := by
  decide +kernel

end BurstsChain

end Collatz
