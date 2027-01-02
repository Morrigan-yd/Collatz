/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.LogGapNine
public import Collatz.ParadoxDelay
public import Collatz.HalfOdd
public import Collatz.StoppingTime

/-!
# Polylogarithmic stopping times and the least terms of paradoxical sequences

The hypothesis of this file: every number `y ≥ 2` that ever falls below itself under the
shortcut map `T` does so within `A * (log y) ^ K` steps. It says nothing about a number that
never falls below itself.

* `isParadoxical_min_stays_of_stoppingTime`: under it, every long enough paradoxical sequence has
  a first least term (among its first `j` terms) that never falls below itself.
* `isParadoxical_bounded_iff_conjecture_of_stoppingTime`: hence, under it, the lengths of the
  paradoxical sequences are bounded exactly when every positive number reaches 1.
* `isParadoxical_bounded_of_polylog_delay`: a bound `A * (log y) ^ K` on the number of steps to
  reach 1 gives both the hypothesis and the conjecture, so it bounds the lengths; for `K = 1`
  this is `isParadoxical_bounded_of_delay`.
* `isParadoxical_min_stays_of_logGap_of_stoppingTime`: the first of these with any gap bound
  `LogGap c μ` in place of `logGap_nine`.

The argument (`RecordChain`). Let `(n, j)` be paradoxical, `x = T^i(n)` the first least term among
its first `j` terms, and suppose that `x` falls below itself.

1. `x ≤ j ^ (μ + 1) / (3 * c)` (`isParadoxical_min_le_of_logGap`).
2. The terms from `x` up to `T^j(n) ≥ n ≥ x` do not fall below `x`, so `j - i` is less than the
   number of steps the hypothesis gives for `x`: `j - i < A * (log x) ^ K`.
3. A step at most doubles a number, so `log n ≤ (j - i) * log 2 + log x`.
4. The record lows of the trajectory of `n` down to `x`: from a record `r > x` the next one is
   the first term below `r`, reached within `F` steps, where `F` bounds the hypothesis's number
   of steps for all numbers up to `n`. If the first `s` terms from `r` stay at or above `r` and
   the `q` odd steps among them do not make up for the halvings, then
   `log T^s(r) ≤ log r - (s * log 2 - q * log 3) + q / (3 * r)`, and the gap bound makes this
   at most `log r - c / (2 * F ^ μ)` as soon as `r ≥ 2 * F ^ (μ + 1) / (3 * c)`
   (`log_le_of_first_drop`). Below that threshold the records are distinct whole numbers. The
   potential `F * (2 * F ^ μ / c * log r + min r M)` therefore drops by at least `F` at each
   record (`potential_step`), so `i ≤ F * (2 * F ^ μ / c * log n + M)` (`index_le`).
5. With `u = log j`, all of this makes `j = i + (j - i)` at most a constant times a power of `u`
   (`length_le_polylog`), which fails for large `j` (`exists_polylog_lt`).

No explicit bound is computed; the one the argument gives is astronomically large.
-/

@[expose] public section

namespace Collatz

open CollatzDescent (iterate oddCount)

namespace RecordChain

/-- One step from a record to the next. If the first `s` terms from `y` are at least `y` and
`T^s(y) < y`, then `log T^s(y) ≤ log y - c / (2 * F ^ μ)` for every `F ≥ s` with
`y ≥ 2 * F ^ (μ + 1) / (3 * c)`. -/
theorem log_le_of_first_drop {c μ F : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ) (hF : 1 ≤ F)
    {y s : ℕ} (hy : 0 < y) (hmin : ∀ t, t < s → y ≤ shortIter t y)
    (hdrop : shortIter s y < y) (hsF : (s : ℝ) ≤ F) (hM : 2 * F ^ (μ + 1) / (3 * c) ≤ y) :
    Real.log (shortIter s y) ≤ Real.log y - c / (2 * F ^ μ) := by
  have hup := two_pow_mul_iterate_le y s y (fun t ht => by
    rw [← shortIter_eq_iterate]; exact hmin t ht)
  rw [← shortIter_eq_iterate, ← shortOdd_eq_oddCount] at hup
  have hlow := StoppingTime.three_pow_shortOdd_mul_le s y
  have hqs := shortOdd_le s y
  generalize shortOdd s y = q at hup hlow hqs
  generalize hz : shortIter s y = z at hup hlow hdrop ⊢
  have hz0 : 0 < z := by rw [← hz]; exact shortIter_pos hy s
  have hlt : 3 ^ q < 2 ^ s := by
    have : 3 ^ q * y < 2 ^ s * y :=
      lt_of_le_of_lt hlow (Nat.mul_lt_mul_of_pos_left hdrop (by positivity))
    exact Nat.lt_of_mul_lt_mul_right this
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  have hFμ : 1 ≤ F ^ μ := Real.one_le_rpow hF hμ
  have hc43 := le_log_four_thirds_of_logGap h
  have hl43 : Real.log (4 / 3) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : c / (2 * F ^ μ) ≤ c / 2 := div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have h2 : 2 * z ≤ y := by
      have h1 : 2 ^ s * z ≤ y := by simpa using hup
      have : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs1
      nlinarith
    have h2' : (2 : ℝ) * z ≤ y := by exact_mod_cast h2
    have := Real.log_le_log (by positivity) h2'
    rw [Real.log_mul (by norm_num) hzpos.ne'] at this
    linarith
  · have hgap := h q s hq hlt
    have hcast : (2 : ℝ) ^ s * z * (y : ℝ) ^ q ≤ (3 * (y : ℝ) + 1) ^ q * y := by exact_mod_cast hup
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    have h1 : Real.log (3 * (y : ℝ) + 1) ≤ Real.log 3 + Real.log y + 1 / (3 * y) := by
      have h2 : Real.log ((3 * (y : ℝ) + 1) / (3 * y)) ≤ (3 * (y : ℝ) + 1) / (3 * y) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)] at h2
      have e : (3 * (y : ℝ) + 1) / (3 * y) - 1 = 1 / (3 * y) := by
        field_simp
        ring
      linarith
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hqF : (q : ℝ) ≤ F := le_trans (by exact_mod_cast hqs) hsF
    have h3 := mul_le_mul_of_nonneg_left h1 hqpos.le
    -- `q / (3 y) ≤ c / (2 F ^ μ)`
    have hFμ1 : F ^ (μ + 1) = F ^ μ * F := Real.rpow_add_one (by linarith) μ
    have h4 : (q : ℝ) / (3 * y) ≤ c / (2 * F ^ μ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity), hFμ1] at hM
      nlinarith
    have h5 : c / F ^ μ ≤ c / (q : ℝ) ^ μ :=
      div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hqpos μ)
        (Real.rpow_le_rpow hqpos.le hqF hμ)
    have e6 : c / F ^ μ = 2 * (c / (2 * F ^ μ)) := by field_simp
    have e7 : (q : ℝ) * (1 / (3 * y)) = q / (3 * y) := by ring
    nlinarith

/-- One step of the chain lowers the potential `F * (2 F^μ / c * log y + min y M)` by `F`. -/
theorem potential_step {c μ F : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ) (hF : 1 ≤ F)
    {y s : ℕ} (hy : 0 < y) (hmin : ∀ t, t < s → y ≤ shortIter t y)
    (hdrop : shortIter s y < y) (hsF : (s : ℝ) ≤ F) :
    F * (2 * F ^ μ / c * Real.log (shortIter s y) +
        min (shortIter s y : ℝ) (2 * F ^ (μ + 1) / (3 * c))) + F ≤
      F * (2 * F ^ μ / c * Real.log y + min (y : ℝ) (2 * F ^ (μ + 1) / (3 * c))) := by
  have hz0 : 0 < shortIter s y := shortIter_pos hy s
  have hFμ : 1 ≤ F ^ μ := Real.one_le_rpow hF hμ
  have hk : 0 ≤ 2 * F ^ μ / c := by positivity
  set M := 2 * F ^ (μ + 1) / (3 * c) with hMdef
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have hzpos : (0 : ℝ) < shortIter s y := by exact_mod_cast hz0
  suffices hs : 2 * F ^ μ / c * Real.log (shortIter s y) + min (shortIter s y : ℝ) M + 1 ≤
      2 * F ^ μ / c * Real.log y + min (y : ℝ) M by nlinarith
  by_cases hyM : M ≤ y
  · have hl := log_le_of_first_drop hc hμ h hF hy hmin hdrop hsF hyM
    have h1 : 2 * F ^ μ / c * Real.log (shortIter s y) ≤
        2 * F ^ μ / c * Real.log y - 1 := by
      have := mul_le_mul_of_nonneg_left hl hk
      have e : 2 * F ^ μ / c * (c / (2 * F ^ μ)) = 1 := by field_simp
      nlinarith
    have h2 : min (shortIter s y : ℝ) M ≤ min (y : ℝ) M := by
      rw [min_eq_right hyM]; exact min_le_right _ _
    linarith
  · push Not at hyM
    have hd : (shortIter s y : ℝ) + 1 ≤ y := by exact_mod_cast hdrop
    have hl : Real.log (shortIter s y) ≤ Real.log y := Real.log_le_log hzpos (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hl hk
    have h2 : min (shortIter s y : ℝ) M ≤ shortIter s y := min_le_left _ _
    rw [min_eq_left hyM.le]
    linarith

/-- The chain of record lows from `n` to a strict record low `i`: if every record that lies
at most at `n` falls below itself within `F` steps, then `i` is bounded in terms of `log n`. -/
theorem index_le {c μ F : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ) (hF : 1 ≤ F)
    {n i : ℕ} (hx : 0 < shortIter i n)
    (hrec : ∀ t, t < i → shortIter i n < shortIter t n)
    (hstep : ∀ t, t < i → shortIter t n ≤ n →
      ∃ s : ℕ, (s : ℝ) ≤ F ∧ shortIter s (shortIter t n) < shortIter t n) :
    (i : ℝ) ≤ F * (2 * F ^ μ / c * Real.log n + 2 * F ^ (μ + 1) / (3 * c)) := by
  have hFμ : 1 ≤ F ^ μ := Real.one_le_rpow hF hμ
  set M := 2 * F ^ (μ + 1) / (3 * c) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set Ψ : ℕ → ℝ := fun y => F * (2 * F ^ μ / c * Real.log y + min (y : ℝ) M) with hΨ
  have key : ∀ d p, i - p = d → p ≤ i → shortIter p n ≤ n →
      (i : ℝ) - p + Ψ (shortIter i n) ≤ Ψ (shortIter p n) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hd hpi hpn
      rcases Nat.eq_or_lt_of_le hpi with rfl | hpi'
      · simp
      · set y := shortIter p n with hy
        have hyx : shortIter i n < y := hrec p hpi'
        have hy0 : 0 < y := lt_trans hx hyx
        have hex : ∃ s, shortIter s y < y :=
          ⟨i - p, by rw [hy, ← StoppingTime.shortIter_add, Nat.add_sub_cancel' hpi]; exact hyx⟩
        obtain ⟨s, hsF, hsd⟩ := hstep p hpi' hpn
        classical
        set σ := Nat.find hex with hσ
        have hσd : shortIter σ y < y := Nat.find_spec hex
        have hσs : σ ≤ s := Nat.find_min' hex hsd
        have hσi : σ ≤ i - p :=
          Nat.find_min' hex
            (by rw [hy, ← StoppingTime.shortIter_add, Nat.add_sub_cancel' hpi]; exact hyx)
        have hσmin : ∀ t, t < σ → y ≤ shortIter t y := fun t ht =>
          le_of_not_gt (Nat.find_min hex ht)
        have hσ1 : 1 ≤ σ := by
          rcases Nat.eq_zero_or_pos σ with h0 | h0
          · rw [h0] at hσd; exact absurd hσd (lt_irrefl _)
          · exact h0
        have hσF : (σ : ℝ) ≤ F := le_trans (by exact_mod_cast hσs) hsF
        have hp' : shortIter (p + σ) n = shortIter σ y := by rw [hy, StoppingTime.shortIter_add]
        have hih := ih (i - (p + σ)) (by omega) (p + σ) rfl (by omega)
          (by rw [hp']; exact le_trans hσd.le hpn)
        rw [hp'] at hih
        have hstep' := potential_step hc hμ h hF hy0 hσmin hσd hσF
        have hcast : ((p + σ : ℕ) : ℝ) = p + σ := by push_cast; ring
        rw [hcast] at hih
        show (i : ℝ) - p + Ψ (shortIter i n) ≤ Ψ y
        simp only [hΨ] at hih ⊢
        linarith
  have h0 := key i 0 (by simp) (Nat.zero_le i) le_rfl
  have hx1 : (1 : ℝ) ≤ shortIter i n := by exact_mod_cast hx
  have hΨx : 0 ≤ Ψ (shortIter i n) := by
    simp only [hΨ]
    have : 0 ≤ Real.log (shortIter i n) := Real.log_nonneg hx1
    have : 0 ≤ min (shortIter i n : ℝ) M := le_min (by linarith) hM0
    positivity
  have hΨn : Ψ n ≤ F * (2 * F ^ μ / c * Real.log n + M) := by
    simp only [hΨ]
    have := min_le_right (n : ℝ) M
    have hF0 : 0 ≤ F := by linarith
    nlinarith
  simp only [shortIter, Nat.cast_zero, sub_zero] at h0
  linarith

theorem shortIter_le_two_pow_mul : ∀ (k m : ℕ), shortIter k m ≤ 2 ^ k * m
  | 0, m => by simp [shortIter]
  | k + 1, m => by
    show shortIter k (shortStep m) ≤ 2 ^ (k + 1) * m
    have h1 : shortStep m ≤ 2 * m := by unfold shortStep; split <;> omega
    calc shortIter k (shortStep m) ≤ 2 ^ k * shortStep m := shortIter_le_two_pow_mul k _
      _ ≤ 2 ^ k * (2 * m) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (k + 1) * m := by ring

/-- The core estimate. Under the stopping-time hypothesis, if the first least term `x` of a
paradoxical sequence of length `j ≥ 3` falls below itself, then `j` is at most a polynomial in
`log j`, with a constant and an exponent that depend only on `c`, `μ`, `A` and `K`. -/
theorem length_le_polylog {c μ A : ℝ} {K : ℕ} (hc : 0 < c) (hμ : 0 ≤ μ) (h : LogGap c μ)
    (hA : 0 ≤ A)
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y)
    {n j i : ℕ} (hp : IsParadoxical n j) (hj3 : 3 ≤ j) (hij : i < j)
    (hmin : ∀ t, t < j → shortIter i n ≤ shortIter t n)
    (hrec : ∀ t, t < i → shortIter i n < shortIter t n)
    (hfall : ∃ s, shortIter s (shortIter i n) < shortIter i n) :
    let a := μ + 1 + |Real.log (3 * c)|
    let b := A * a ^ K * Real.log 2 + a
    let d := 1 + A * b ^ K
    let m := ⌈μ⌉₊
    (j : ℝ) ≤ (2 / c * d ^ (m + 1) * b + 2 / (3 * c) * d ^ (m + 2) + A * a ^ K) *
      Real.log j ^ (K * (K + 1) * (m + 2) + K + 1) := by
  intro a b d m
  obtain ⟨hn2, hlt, hle⟩ := hp
  set x := shortIter i n with hxdef
  set u := Real.log j with hu
  set P := K * (K + 1) with hP
  set E := P * (m + 2) + K + 1 with hE
  have hj3' : (3 : ℝ) ≤ j := by exact_mod_cast hj3
  have hu1 : 1 ≤ u := by
    rw [hu, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hu0 : 0 ≤ u := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- The last term is on the trajectory of `x`.
  have hjx : shortIter (j - i) x = shortIter j n := by
    rw [hxdef, ← StoppingTime.shortIter_add]; congr 1; omega
  have hnx : x ≤ n := by simpa [shortIter] using hmin 0 (by omega)
  have hx3 : 2 < x := by
    by_contra hcon
    have := shortIter_le_two (j - i) x (by omega)
    omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjpos : (0 : ℝ) < j := by linarith
  -- Step 1: `log x ≤ a * u`.
  have ha0 : 0 ≤ a := by positivity
  have hlogx : Real.log x ≤ a * u := by
    obtain ⟨i0, hi0, hb⟩ := isParadoxical_min_le_of_logGap hc hμ h ⟨hn2, hlt, hle⟩
    have h1 : (x : ℝ) ≤ (j : ℝ) ^ (μ + 1) / (3 * c) :=
      le_trans (by exact_mod_cast hmin i0 hi0) hb
    have h2 := Real.log_le_log hxpos h1
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hjpos] at h2
    have h3 : -Real.log (3 * c) ≤ |Real.log (3 * c)| * u := by
      have := neg_le_abs (Real.log (3 * c))
      have := abs_nonneg (Real.log (3 * c))
      nlinarith
    have e : a * u = (μ + 1) * u + |Real.log (3 * c)| * u := by ring
    rw [e]
    linarith
  -- Step 2: `j - i < s ≤ A * (log x) ^ K`.
  obtain ⟨s, hsA, hsd⟩ := hs x (by omega) hfall
  have hjis : j - i < s := by
    by_contra hcon
    push Not at hcon
    rcases Nat.lt_or_eq_of_le hcon with hlt' | heq
    · have := hmin (i + s) (by omega)
      rw [StoppingTime.shortIter_add, ← hxdef] at this
      omega
    · rw [heq, hjx] at hsd
      omega
  have hji : ((j - i : ℕ) : ℝ) ≤ A * a ^ K * u ^ K := by
    have h1 : ((j - i : ℕ) : ℝ) ≤ s := by exact_mod_cast hjis.le
    have h2 : Real.log x ^ K ≤ (a * u) ^ K := pow_le_pow_left₀ hlogx0 hlogx K
    rw [mul_pow] at h2
    calc ((j - i : ℕ) : ℝ) ≤ s := h1
      _ ≤ A * Real.log x ^ K := hsA
      _ ≤ A * (a ^ K * u ^ K) := mul_le_mul_of_nonneg_left h2 hA
      _ = A * a ^ K * u ^ K := by ring
  -- Step 3: `log n ≤ b * u ^ (K + 1)`.
  have hb0 : 0 ≤ b := by positivity
  have hlogn : Real.log n ≤ b * u ^ (K + 1) := by
    have h1 : n ≤ 2 ^ (j - i) * x :=
      le_trans hle (hjx ▸ shortIter_le_two_pow_mul (j - i) x)
    have h1' : (n : ℝ) ≤ (2 : ℝ) ^ (j - i) * x := by exact_mod_cast h1
    have h2 := Real.log_le_log hnpos h1'
    rw [Real.log_mul (by positivity) hxpos.ne', Real.log_pow] at h2
    have h3 : u ^ K ≤ u ^ (K + 1) := pow_le_pow_right₀ hu1 (by omega)
    have h4 : u ≤ u ^ (K + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (K + 1) := pow_le_pow_right₀ hu1 (by omega)
    have h5 : ((j - i : ℕ) : ℝ) * Real.log 2 ≤ A * a ^ K * Real.log 2 * u ^ (K + 1) := by
      have : 0 ≤ A * a ^ K := by positivity
      calc ((j - i : ℕ) : ℝ) * Real.log 2 ≤ A * a ^ K * u ^ K * Real.log 2 :=
            mul_le_mul_of_nonneg_right hji hl2.le
        _ ≤ A * a ^ K * u ^ (K + 1) * Real.log 2 := by gcongr
        _ = A * a ^ K * Real.log 2 * u ^ (K + 1) := by ring
    have h6 : a * u ≤ a * u ^ (K + 1) := mul_le_mul_of_nonneg_left h4 ha0
    have e : b * u ^ (K + 1) = A * a ^ K * Real.log 2 * u ^ (K + 1) + a * u ^ (K + 1) := by ring
    linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  -- Step 4: every record at most `n` falls below itself within `F` steps.
  have hd1 : 1 ≤ d := by have : 0 ≤ A * b ^ K := by positivity
                         linarith
  have huP : 1 ≤ u ^ P := one_le_pow₀ hu1
  set F := d * u ^ P with hFdef
  have hF : 1 ≤ F := by nlinarith
  have hstep : ∀ t, t < i → shortIter t n ≤ n →
      ∃ s : ℕ, (s : ℝ) ≤ F ∧ shortIter s (shortIter t n) < shortIter t n := by
    intro t ht htn
    have hyx := hrec t ht
    have hex : ∃ s, shortIter s (shortIter t n) < shortIter t n :=
      ⟨i - t, by rw [← StoppingTime.shortIter_add, Nat.add_sub_cancel' ht.le]; exact hyx⟩
    obtain ⟨s', hs'A, hs'd⟩ := hs (shortIter t n) (by omega) hex
    refine ⟨s', ?_, hs'd⟩
    have hy1 : (1 : ℝ) ≤ shortIter t n := by exact_mod_cast (show 1 ≤ shortIter t n by omega)
    have hyn : (shortIter t n : ℝ) ≤ n := by exact_mod_cast htn
    have h1 : Real.log (shortIter t n) ≤ b * u ^ (K + 1) :=
      le_trans (Real.log_le_log (by linarith) hyn) hlogn
    have h2 : Real.log (shortIter t n) ^ K ≤ (b * u ^ (K + 1)) ^ K :=
      pow_le_pow_left₀ (Real.log_nonneg hy1) h1 K
    have e : (b * u ^ (K + 1)) ^ K = b ^ K * u ^ P := by
      rw [mul_pow, ← pow_mul, hP, mul_comm (K + 1) K]
    have h3 : A * b ^ K ≤ d := by linarith
    calc (s' : ℝ) ≤ A * Real.log (shortIter t n) ^ K := hs'A
      _ ≤ A * (b ^ K * u ^ P) := by rw [← e]; exact mul_le_mul_of_nonneg_left h2 hA
      _ = (A * b ^ K) * u ^ P := by ring
      _ ≤ d * u ^ P := mul_le_mul_of_nonneg_right h3 (by positivity)
  -- Step 5: the chain.
  have hi := index_le hc hμ h hF (show 0 < x by omega) hrec hstep
  have hFm : F ^ μ ≤ F ^ m := by
    have := Real.rpow_le_rpow_of_exponent_le hF (Nat.le_ceil μ)
    rwa [Real.rpow_natCast] at this
  have hFm1 : F ^ (μ + 1) ≤ F ^ (m + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le hF
      (show μ + 1 ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil μ])
    rwa [Real.rpow_natCast] at this
  have hF0 : 0 ≤ F := by linarith
  have hi2 : (i : ℝ) ≤ 2 / c * F ^ (m + 1) * Real.log n + 2 / (3 * c) * F ^ (m + 2) := by
    have h1 : F * (2 * F ^ μ / c * Real.log n) ≤ 2 / c * F ^ (m + 1) * Real.log n := by
      have : F * (2 * F ^ μ / c * Real.log n) = 2 / c * (F * F ^ μ) * Real.log n := by ring
      rw [this, pow_succ, mul_comm (F ^ m) F]
      gcongr
    have h2 : F * (2 * F ^ (μ + 1) / (3 * c)) ≤ 2 / (3 * c) * F ^ (m + 2) := by
      have : F * (2 * F ^ (μ + 1) / (3 * c)) = 2 / (3 * c) * (F * F ^ (μ + 1)) := by ring
      rw [this, show m + 2 = (m + 1) + 1 by ring, pow_succ, mul_comm (F ^ (m + 1)) F]
      gcongr
    linarith
  -- Step 6: collect.
  have huE1 : u ^ (P * (m + 1) + (K + 1)) ≤ u ^ E := pow_le_pow_right₀ hu1 (by rw [hE]; nlinarith)
  have huE2 : u ^ (P * (m + 2)) ≤ u ^ E := pow_le_pow_right₀ hu1 (by omega)
  have huE3 : u ^ K ≤ u ^ E := pow_le_pow_right₀ hu1 (by omega)
  have hT1 : 2 / c * F ^ (m + 1) * Real.log n ≤ 2 / c * d ^ (m + 1) * b * u ^ E := by
    calc 2 / c * F ^ (m + 1) * Real.log n ≤ 2 / c * F ^ (m + 1) * (b * u ^ (K + 1)) := by
          gcongr
      _ = 2 / c * d ^ (m + 1) * b * u ^ (P * (m + 1) + (K + 1)) := by
          rw [hFdef, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ 2 / c * d ^ (m + 1) * b * u ^ E := by gcongr
  have hT2 : 2 / (3 * c) * F ^ (m + 2) ≤ 2 / (3 * c) * d ^ (m + 2) * u ^ E := by
    calc 2 / (3 * c) * F ^ (m + 2) = 2 / (3 * c) * d ^ (m + 2) * u ^ (P * (m + 2)) := by
          rw [hFdef, mul_pow, ← pow_mul]; ring
      _ ≤ 2 / (3 * c) * d ^ (m + 2) * u ^ E := by gcongr
  have hT3 : A * a ^ K * u ^ K ≤ A * a ^ K * u ^ E := by gcongr
  have hjsplit : (j : ℝ) = i + ((j - i : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hjsplit]
  have e : (2 / c * d ^ (m + 1) * b + 2 / (3 * c) * d ^ (m + 2) + A * a ^ K) * u ^ E =
      2 / c * d ^ (m + 1) * b * u ^ E + 2 / (3 * c) * d ^ (m + 2) * u ^ E +
        A * a ^ K * u ^ E := by ring
  rw [e]
  linarith

/-- A polynomial in `log j` is eventually below `j`. -/
theorem exists_polylog_lt (C : ℝ) (E : ℕ) : ∃ J : ℕ, ∀ j : ℕ, J < j → C * Real.log j ^ E < j := by
  have hε : (0 : ℝ) < 1 / (2 * (|C| + 1)) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((Real.isLittleO_pow_log_id_atTop (n := E)).def hε)
  refine ⟨⌈max X 1⌉₊, fun j hj => ?_⟩
  have hjX : max X 1 < j := Nat.lt_of_ceil_lt hj
  have hj1 : (1 : ℝ) < j := lt_of_le_of_lt (le_max_right _ _) hjX
  have h1 := hX j (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hjX))
  simp only [id, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < j by linarith)] at h1
  have h2 : C * Real.log j ^ E ≤ |C| * |Real.log j ^ E| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |C| * |Real.log j ^ E| ≤ |C| * (1 / (2 * (|C| + 1)) * j) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  have h4 : |C| * (1 / (2 * (|C| + 1)) * j) < j := by
    have hC := abs_nonneg C
    rw [show |C| * (1 / (2 * (|C| + 1)) * j) = |C| / (2 * (|C| + 1)) * j by ring]
    have : |C| / (2 * (|C| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

/-- The constant of the stopping-time hypothesis is positive: 2 falls below itself in one step. -/
theorem const_pos {A : ℝ} {K : ℕ}
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) : 0 < A := by
  obtain ⟨s, hsA, hs2⟩ := hs 2 (by norm_num) ⟨1, by decide⟩
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp [shortIter] at hs2
    · exact h0
  have hl : 0 < Real.log 2 ^ K := pow_pos (Real.log_pos (by norm_num)) K
  have h1 : (1 : ℝ) ≤ A * Real.log 2 ^ K := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [e] at hsA
    linarith
  by_contra hA
  push Not at hA
  have : A * Real.log 2 ^ K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA hl.le
  linarith

end RecordChain

/-- **Under `LogGap c μ` and the stopping-time hypothesis**, every long enough paradoxical
sequence has a first least term that never falls below itself. -/
theorem isParadoxical_min_stays_of_logGap_of_stoppingTime {c μ A : ℝ} {K : ℕ} (hc : 0 < c)
    (hμ : 0 ≤ μ) (h : LogGap c μ)
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) :
    ∃ J, ∀ n j, IsParadoxical n j → J < j →
      ∃ i, i < j ∧ (∀ t, t < j → shortIter i n ≤ shortIter t n) ∧
        ∀ s, shortIter i n ≤ shortIter s (shortIter i n) := by
  have hA := (RecordChain.const_pos hs).le
  obtain ⟨J0, hJ0⟩ := RecordChain.exists_polylog_lt
    (2 / c * (1 + A * (A * (μ + 1 + |Real.log (3 * c)|) ^ K * Real.log 2 +
      (μ + 1 + |Real.log (3 * c)|)) ^ K) ^ (⌈μ⌉₊ + 1) *
      (A * (μ + 1 + |Real.log (3 * c)|) ^ K * Real.log 2 + (μ + 1 + |Real.log (3 * c)|)) +
      2 / (3 * c) * (1 + A * (A * (μ + 1 + |Real.log (3 * c)|) ^ K * Real.log 2 +
      (μ + 1 + |Real.log (3 * c)|)) ^ K) ^ (⌈μ⌉₊ + 2) + A * (μ + 1 + |Real.log (3 * c)|) ^ K)
    (K * (K + 1) * (⌈μ⌉₊ + 2) + K + 1)
  refine ⟨max 2 J0, fun n j hp hJ => ?_⟩
  have hj3 : 3 ≤ j := by omega
  classical
  have hex : ∃ t, t < j ∧ ∀ t', t' < j → shortIter t n ≤ shortIter t' n := by
    obtain ⟨t, ht, hmin⟩ := (Finset.range j).exists_min_image (fun t => shortIter t n)
      ⟨0, by simp; omega⟩
    exact ⟨t, by simpa using ht, fun t' ht' => hmin t' (by simpa using ht')⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hrec : ∀ t, t < Nat.find hex → shortIter (Nat.find hex) n < shortIter t n := by
    intro t ht
    have h1 := Nat.find_min hex ht
    push Not at h1
    obtain ⟨t', ht', hlt⟩ := h1 (lt_trans ht (Nat.find_spec hex).1)
    exact lt_of_le_of_lt ((Nat.find_spec hex).2 t' ht') hlt
  have hm := RecordChain.length_le_polylog hc hμ h hA hs hp hj3 (Nat.find_spec hex).1
    (Nat.find_spec hex).2 hrec hcon
  have hlt := hJ0 j (by omega)
  simp only at hm
  linarith

/-- **Conditional on a polylogarithmic bound on stopping times.** If every `y ≥ 2` that falls
below itself at all does so within `A * (log y) ^ K` shortcut steps, then every long enough
paradoxical sequence has a first least term (among its first `j` terms) that never falls below
itself. -/
theorem isParadoxical_min_stays_of_stoppingTime {A : ℝ} {K : ℕ}
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) :
    ∃ J, ∀ n j, IsParadoxical n j → J < j →
      ∃ i, i < j ∧ (∀ t, t < j → shortIter i n ≤ shortIter t n) ∧
        ∀ s, shortIter i n ≤ shortIter s (shortIter i n) :=
  isParadoxical_min_stays_of_logGap_of_stoppingTime (Real.log_pos (by norm_num)) (by norm_num)
    logGap_nine hs

/-- **Conditional on a polylogarithmic bound on stopping times.** Under the hypothesis of the
theorem above, the lengths of the paradoxical sequences are bounded exactly when every positive
number reaches 1. -/
theorem isParadoxical_bounded_iff_conjecture_of_stoppingTime {A : ℝ} {K : ℕ}
    (hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y) :
    (∃ B, ∀ n j, IsParadoxical n j → j ≤ B) ↔ ∀ n, 0 < n → ReachesOne n := by
  refine ⟨conjecture_of_isParadoxical_bounded, fun hconj => ?_⟩
  obtain ⟨J, hJ⟩ := isParadoxical_min_stays_of_stoppingTime hs
  refine ⟨J, fun n j hp => ?_⟩
  by_contra hjJ
  push Not at hjJ
  obtain ⟨i, hij, -, hstay⟩ := hJ n j hp hjJ
  obtain ⟨hn2, -, hle⟩ := hp
  have hjx : shortIter (j - i) (shortIter i n) = shortIter j n := by
    rw [← StoppingTime.shortIter_add]; congr 1; omega
  have hx2 : 2 < shortIter i n := by
    by_contra hcon
    have := shortIter_le_two (j - i) (shortIter i n) (by omega)
    omega
  obtain ⟨t, ht⟩ := (reachesOne_iff_exists_iterate (n := shortIter i n) (by omega)).mp
    (hconj _ (by omega))
  have := hstay t
  rw [shortIter_eq_iterate t, ht] at this
  omega

/-- **Conditional on a polylogarithmic bound on the delay.** If every `n ≥ 2` reaches 1 within
`A * (log n) ^ K` shortcut steps, the lengths of the paradoxical sequences are bounded. -/
theorem isParadoxical_bounded_of_polylog_delay {A : ℝ} {K : ℕ}
    (hd : ∀ n : ℕ, 1 < n → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log n ^ K ∧ shortIter k n = 1) :
    ∃ B, ∀ n j, IsParadoxical n j → j ≤ B := by
  have hs : ∀ y : ℕ, 1 < y → (∃ s, shortIter s y < y) →
      ∃ s : ℕ, (s : ℝ) ≤ A * Real.log y ^ K ∧ shortIter s y < y := fun y hy _ => by
    obtain ⟨k, hk, hk1⟩ := hd y hy
    exact ⟨k, hk, by omega⟩
  refine (isParadoxical_bounded_iff_conjecture_of_stoppingTime hs).mpr fun n hn => ?_
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · obtain ⟨k, -, hk1⟩ := hd n h1
    exact (reachesOne_iff_exists_iterate hn).mpr ⟨k, by rw [← shortIter_eq_iterate]; exact hk1⟩
  · have : n = 1 := by omega
    subst this
    exact ⟨0, rfl⟩

end Collatz
