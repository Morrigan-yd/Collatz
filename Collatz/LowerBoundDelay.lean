/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.DistinctTerms
public import Collatz.ParadoxDelay

/-!
# The lower bound hypothesis bounds the delay, and so the paradoxical sequences

Two published results, put together.

* O. Rozier (*The 3x+1 problem: a lower bound hypothesis*, 2017), Theorem 4.1: under his lower
  bound hypothesis (`LowerBoundHypothesis`), the delay of `n` (his total stopping time: the least
  `k` with `T^k(n) = 1`, for the shortcut map `T`, which is `shortStep`) is at most
  `γ_H * log n + O(log log n)` for `n ≥ 2`, with `γ_H = 41.677…`. Only a weak form is proved here:
  the delay is at most `α * log n` for some constant `α` (`exists_delay_le_of_lowerBoundHypothesis`),
  which is the delay bound of Rozier and Terracol's Conjecture 6.2.
* Rozier and Terracol (*Paradoxical behavior in Collatz sequences*, 2026, end of Section 6): that
  delay bound leaves only finitely many paradoxical sequences. This is
  `isParadoxical_bounded_of_logGap_of_delay` (`Collatz/ParadoxDelay.lean`), with a polynomial
  lower bound on `L * log 2 - K * log 3` (`LogGap c μ`) in place of Rhin's.

Composed, they give `isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis`. Neither paper
states the composition; it is a corollary of the two.

The delay bound has been formalized before, in a stronger form: O. J. Said Duran's public
repository (Lean, December 2026, no license; read in source, not built or checked here) proves
`TresNiveles.tiempo`: if, for one `C`, the bound of the hypothesis holds at the lengths
`654 * k`, `569 * k` and `449 * k` with exactly `412 * k`, `378 * k` and `330 * k` odd terms, for
every `k > 0` and every start not divisible by 3, then every `x > 0` reaches 1 within
`20929 * ⌊log₂ x⌋ + 20928 * (66 + C ^ 2) + 81` shortcut steps. By our reading it implies
`exists_delay_le_of_lowerBoundHypothesis`, from a weaker hypothesis and with an explicit
constant. We found no earlier statement of the composition, formal or not, in the sources we
searched.

The proof of the delay bound. Let `n ≥ 2`. The hypothesis implies the conjecture (Rozier's
Lemma 3.1, `conjecture_of_lowerBoundHypothesis`), so the shortcut trajectory of `n` reaches 1;
let `d ≥ 1` be the first time, and `q` the number of odd terms among the first `d`. The terms
`n, T n, …, T^d n` are all different, so Rozier's Theorem 2.6 (`two_pow_le_of_distinct'`) gives
`2 ^ (6 * d) ≤ d * 3 ^ (6 * q) * n ^ 6`. The hypothesis at `(n, d)`, with Gibbs' inequality against
the distribution `(3 / 5, 2 / 5)` in place of the entropy (as in `Collatz/LowerBound.lean`), gives
`4 ^ d * 3 ^ q ≤ 5 ^ d * 2 ^ q * n * d ^ C`. The first is strong when few terms are odd, the
second when many are; Rozier splits the cases at the ratio `r_H = 0.609…`. Here the 17th power of
the second times the first, with `2 ^ 17 ≤ 3 ^ 11`, removes `q` altogether:
`2 ^ (40 * d) ≤ 5 ^ (17 * d) * d ^ (17 * C + 1) * n ^ 23`. As `2 ^ 40 > 5 ^ 17`, this bounds `d` by
a constant times `log n` plus a constant times `log d`, hence by a constant times `log n`. The
constant obtained is far above Rozier's `γ_H`, and depends on `C`; only its existence is claimed.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate)

/-- `a + b` shortcut steps are `a` steps followed by `b` steps. -/
private theorem shortIter_add_steps (a b n : ℕ) :
    shortIter (a + b) n = shortIter b (shortIter a n) := by
  rw [shortIter_eq_iterate, shortIter_eq_iterate, shortIter_eq_iterate, iterate_add]

/-- A number that is at most a constant times its logarithm, plus a constant, is bounded:
from `t ≤ A * log t + D` with `A ≥ 0` and `t > 0` follows `t ≤ 2 * (A * log (2 * A + 1) + D)`.
(The same as the private lemma of `Collatz/ParadoxDelay.lean`.) -/
private theorem le_of_le_mul_log_add' {A D t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (h : t ≤ A * Real.log t + D) : t ≤ 2 * (A * Real.log (2 * A + 1) + D) := by
  have hs : 0 < 2 * A + 1 := by linarith
  have h1 : Real.log (t / (2 * A + 1)) ≤ t / (2 * A + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at h1
  have h2 : A * Real.log t ≤ A * (t / (2 * A + 1) + Real.log (2 * A + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have h3 : A * (t / (2 * A + 1)) ≤ t / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hs (by norm_num)]
    nlinarith
  nlinarith

/-- Rozier's bound with constant `C` at `(n, j)`, with Gibbs' inequality against `(3 / 5, 2 / 5)`:
if `q` of the first `j` shortcut terms of `n` are odd, `4 ^ j * 3 ^ q ≤ 5 ^ j * (n * j ^ C) * 2 ^ q`. -/
theorem four_pow_mul_three_pow_le_of_entropyBound {C n j : ℕ} (hb : EntropyBound C n j) :
    4 ^ j * 3 ^ shortOdd j n ≤ 5 ^ j * (n * j ^ C) * 2 ^ shortOdd j n := by
  have hqj := shortOdd_le j n
  unfold EntropyBound at hb
  generalize shortOdd j n = q at hqj hb ⊢
  have h7 := gibbs_three_two_five j q hqj
  have hjj : 0 < j ^ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      decide
    · positivity
  have e1 : 2 ^ (j - q) * 2 ^ q = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hqj]
  have e4 : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have : 4 ^ j * 3 ^ q * j ^ j ≤ 5 ^ j * (n * j ^ C) * 2 ^ q * j ^ j :=
    calc 4 ^ j * 3 ^ q * j ^ j = 2 ^ j * 2 ^ q * (3 ^ q * 2 ^ (j - q) * j ^ j) := by
          rw [e4, ← e1]
          ring
      _ ≤ 2 ^ j * 2 ^ q * (5 ^ j * (q ^ q * (j - q) ^ (j - q))) := by gcongr
      _ = 5 ^ j * 2 ^ q * (2 ^ j * q ^ q * (j - q) ^ (j - q)) := by ring
      _ ≤ 5 ^ j * 2 ^ q * (n * j ^ C * j ^ j) := by gcongr
      _ = 5 ^ j * (n * j ^ C) * 2 ^ q * j ^ j := by ring
  exact Nat.le_of_mul_le_mul_right this hjj

/-- If the shortcut trajectory of `n` first reaches 1 after `d` steps, the terms
`n, T n, …, T^d n` are all different. -/
theorem shortIter_ne_of_first_eq_one {n d : ℕ} (hd : shortIter d n = 1)
    (hmin : ∀ k, k < d → shortIter k n ≠ 1) :
    ∀ a b, a < b → b ≤ d → shortIter a n ≠ shortIter b n := by
  intro a b hab hbd heq
  apply hmin (d - (b - a)) (by omega)
  have e1 : shortIter d n = shortIter (d - b) (shortIter b n) := by
    rw [← shortIter_add_steps]
    congr 1
    omega
  have e2 : shortIter (d - (b - a)) n = shortIter (d - b) (shortIter a n) := by
    rw [← shortIter_add_steps]
    congr 1
    omega
  rw [e2, heq, ← e1, hd]

/-- Rozier's bound with constant `C` at `(n, d)`, together with his Theorem 2.6, when the terms
`n, T n, …, T^d n` are all different: `2 ^ (40 * d) ≤ 5 ^ (17 * d) * (d ^ (17 * C + 1) * n ^ 23)`. -/
theorem two_pow_le_of_entropyBound_of_distinct {C n d : ℕ} (hn : 0 < n) (hd0 : 0 < d)
    (hdist : ∀ a b, a < b → b ≤ d → shortIter a n ≠ shortIter b n)
    (hb : EntropyBound C n d) :
    2 ^ (40 * d) ≤ 5 ^ (17 * d) * (d ^ (17 * C + 1) * n ^ 23) := by
  have hA := two_pow_le_of_distinct' n d hn hd0 hdist
  have hB := four_pow_mul_three_pow_le_of_entropyBound hb
  generalize shortOdd d n = q at hA hB
  have h2 : (2 ^ q) ^ 17 ≤ (3 ^ q) ^ 11 := by
    rw [← pow_mul, ← pow_mul, mul_comm q 17, mul_comm q 11, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) q
  have hY : 0 < (3 ^ q) ^ 17 := by positivity
  have e40 : 2 ^ (40 * d) = (2 ^ d) ^ 40 := by rw [← pow_mul, mul_comm]
  have e4 : 4 ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e6 : 2 ^ (6 * d) = (2 ^ d) ^ 6 := by rw [← pow_mul, mul_comm]
  have e36 : 3 ^ (6 * q) = (3 ^ q) ^ 6 := by rw [← pow_mul, mul_comm]
  have e5 : 5 ^ (17 * d) = (5 ^ d) ^ 17 := by rw [← pow_mul, mul_comm]
  have eC : d ^ (17 * C + 1) = (d ^ C) ^ 17 * d := by rw [pow_succ, ← pow_mul, mul_comm C]
  rw [e4] at hB
  rw [e6, e36] at hA
  rw [e40, e5, eC]
  generalize 2 ^ d = P at hA hB ⊢
  generalize 5 ^ d = F at hB ⊢
  generalize 3 ^ q = Y at hA hB h2 hY
  generalize 2 ^ q = Z at hB h2
  generalize d ^ C = X at hB ⊢
  have : P ^ 40 * Y ^ 17 ≤ F ^ 17 * ((X ^ 17 * d) * n ^ 23) * Y ^ 17 :=
    calc P ^ 40 * Y ^ 17 = (P ^ 2 * Y) ^ 17 * P ^ 6 := by ring
      _ ≤ (F * (n * X) * Z) ^ 17 * (d * Y ^ 6 * n ^ 6) := by gcongr
      _ = F ^ 17 * (n * X) ^ 17 * d * n ^ 6 * Y ^ 6 * Z ^ 17 := by ring
      _ ≤ F ^ 17 * (n * X) ^ 17 * d * n ^ 6 * Y ^ 6 * Y ^ 11 := by gcongr
      _ = F ^ 17 * ((X ^ 17 * d) * n ^ 23) * Y ^ 17 := by ring
  exact Nat.le_of_mul_le_mul_right this hY

/-- **Conditional on Rozier's lower bound hypothesis.** There is a constant `α` such that every
`n ≥ 2` reaches 1 within `α * log n` shortcut steps. -/
theorem exists_delay_le_of_lowerBoundHypothesis (h : LowerBoundHypothesis) :
    ∃ α : ℝ, ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ α * Real.log n ∧ shortIter k n = 1 := by
  have hconj := conjecture_of_lowerBoundHypothesis h
  obtain ⟨C, hC⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set b : ℝ := 40 * Real.log 2 - 17 * Real.log 5 with hbdef
  have hb : 0 < b := by
    have h1 : Real.log ((5 : ℝ) ^ 17) < Real.log ((2 : ℝ) ^ 40) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    rw [hbdef]
    push_cast at h1
    linarith
  set A : ℝ := (17 * C + 1 : ℝ) / b with hAdef
  have hA0 : 0 ≤ A := by positivity
  set K₀ : ℝ := 2 * (A * Real.log (2 * A + 1)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ Real.log (2 * A + 1) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨K₀ / Real.log 2 + 2 * (23 / b), ?_⟩
  intro n hn
  have hex : ∃ k, shortIter k n = 1 := by
    obtain ⟨t, ht⟩ := (reachesOne_iff_exists_iterate (by omega)).mp (hconj n (by omega))
    exact ⟨t, by rw [shortIter_eq_iterate]; exact ht⟩
  classical
  have hd : shortIter (Nat.find hex) n = 1 := Nat.find_spec hex
  have hmin : ∀ k, k < Nat.find hex → shortIter k n ≠ 1 := fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = d at hd hmin
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      simp only [shortIter] at hd
      omega
    · exact h0
  have hw := two_pow_le_of_entropyBound_of_distinct (by omega) hd0
    (shortIter_ne_of_first_eq_one hd hmin) (hC n d (by omega) hd0 (by omega))
  refine ⟨d, ?_, hd⟩
  -- Logarithms.
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hwr : (2 : ℝ) ^ (40 * d) ≤ (5 : ℝ) ^ (17 * d) * ((d : ℝ) ^ (17 * C + 1) * (n : ℝ) ^ 23) := by
    exact_mod_cast hw
  have hl := Real.log_le_log (by positivity) hwr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  -- `d * b ≤ (17 * C + 1) * log d + 23 * log n`.
  have h1 : (d : ℝ) ≤ A * Real.log d + 23 / b * Real.log n := by
    have h2 : (d : ℝ) * b ≤ (17 * C + 1) * Real.log d + 23 * Real.log n := by
      rw [hbdef]
      linarith
    have e : A * Real.log d + 23 / b * Real.log n
        = ((17 * C + 1) * Real.log d + 23 * Real.log n) / b := by
      rw [hAdef]
      field_simp
    rw [e, le_div_iff₀ hb]
    exact h2
  have h3 := le_of_le_mul_log_add' hA0 hdpos h1
  have h4 : K₀ ≤ K₀ / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogn hK₀0
  calc (d : ℝ) ≤ 2 * (A * Real.log (2 * A + 1) + 23 / b * Real.log n) := h3
    _ = K₀ + 2 * (23 / b) * Real.log n := by rw [hK₀]; ring
    _ ≤ K₀ / Real.log 2 * Real.log n + 2 * (23 / b) * Real.log n := by linarith
    _ = (K₀ / Real.log 2 + 2 * (23 / b)) * Real.log n := by ring

/-- **Conditional on `LogGap c μ` and on Rozier's lower bound hypothesis.** The lengths of the
paradoxical sequences are bounded. -/
theorem isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis {c μ : ℝ} (hc : 0 < c)
    (hμ : 0 ≤ μ) (h : LogGap c μ) (hL : LowerBoundHypothesis) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  obtain ⟨α, hα⟩ := exists_delay_le_of_lowerBoundHypothesis hL
  exact isParadoxical_bounded_of_logGap_of_delay hc hμ h hα

end Collatz
