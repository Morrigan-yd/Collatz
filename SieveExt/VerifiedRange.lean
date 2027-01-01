/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial, Lean Pool contributors
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Certificate/VerifiedRange.lean); changes are listed in PORTING.txt.

module

public import SieveFull.VerifiedRange
public import SieveExt.Certificate.Coefficient
public import SieveExt.Certificate.Cycle
public import SieveExt.CoeffStop
public import SieveExt.NatCycles
public import SieveExt.StoppingTime

/-!
# Bounded Collatz descent, cycles, and coefficient stopping times

The verification of the interval below `434 * 2^24` from the upstream Collatz library
uses a shared kernel-checked sieve for the initial and extended ranges. The resulting
descent bound supports the cycle and coefficient stopping-time estimates.
-/

public section

namespace CollatzBig.Ext

open LeanPool.Collatz Finset

private theorem pow_bound_small : 2 ^ 999 < 3 ^ 631 := by decide +kernel

/-- Any cycle not containing `1` has at least `190537` odd steps. -/
theorem odds_card_ge {n p : ℕ} (hc : IsCycle n p) (hnr : ¬ ReachesOne n) :
    190537 ≤ (odds n p).card :=
  odds_card_ge_of_check2 hc hnr (by norm_num) CollatzBig.Ext.reachesOne_below
    (kall_of_kallFrom_zero Certificate.cycleReplay)

/-- Any cycle not containing `1` has at least `301994` even steps. -/
theorem evens_card_ge {n p : ℕ} (hc : IsCycle n p) (hnr : ¬ ReachesOne n) :
    301994 ≤ (evens n p).card := by
  have hb := CollatzBig.Ext.odds_card_ge hc hnr
  have h := lower_exp (by omega) (three_pow_lt_two_pow hc)
  unfold LP LQ at h
  omega

/-- Any cycle not containing `1` has length at least `492531`. -/
theorem cycle_length_ge {n p : ℕ} (hc : IsCycle n p) (hnr : ¬ ReachesOne n) :
    492531 ≤ p := by
  have h1 := CollatzBig.Ext.odds_card_ge hc hnr
  have h2 := CollatzBig.Ext.evens_card_ge hc hnr
  have := card_evens_add_card_odds n p
  omega

/-- A positive integer that is a periodic point of `T` and does not reach `1` has period at
least `301994`. -/
theorem kstepT_period_ge {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (h : kstepT^[p] n = n)
    (hnr : ¬ ReachesOne n) : 301994 ≤ p :=
  LeanPool.Collatz.kstepT_period_ge (fun _ _ hc hr => CollatzBig.Ext.evens_card_ge hc hr) hn hp h hnr

lemma pow_bound_large : 2 ^ 301993 < 3 ^ 190537 := by decide +kernel

private theorem oddExponent_lt_of_pow_bound {s j limit bound : ℕ} (h : 3 ^ s < 2 ^ j)
    (hj : j ≤ limit) (hbound : 2 ^ limit < 3 ^ bound) : s < bound := by
  have hbelow : 3 ^ s < 2 ^ limit := h.trans_le (Nat.pow_le_pow_right (by decide) hj)
  exact (Nat.pow_lt_pow_iff_right (a := 3) (by decide)).mp (hbelow.trans hbound)

/-- **Coefficient stopping time conjecture up to level 301993.** -/
theorem stops_at_coeff_stop {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hJ : j < 301994)
    (h : 3 ^ oddCount j n < 2 ^ j) : ∃ i, 1 ≤ i ∧ i ≤ j ∧ kstepT^[i] n < n := by
  refine cst_of_tables (fuel := 1000) (F := 1000) (N0 := 131072) (N1 := 7281311744)
    (B0 := 971) (B1 := 190537) (by norm_num) (by norm_num)
    (fun n _ hlt =>
      kallFrom_spec Certificate.coefficientReplay n (Nat.zero_le _) (by simpa using hlt))
    bounded_descent (by decide +kernel)
    (kall_of_kallFrom_zero Certificate.cycleReplay) ?_ hn hj h ?_
  · intro s j' h3 hj'
    have := oddExponent_lt_of_pow_bound (limit := 999) (bound := 631) h3 (by omega)
      pow_bound_small
    omega
  · exact oddExponent_lt_of_pow_bound (limit := 301993) (bound := 190537) h (by omega)
      pow_bound_large

/-- **Terras' periodicity without exceptions** for `k < 301994`. -/
theorem stopsBy_iff_goodSet {k n : ℕ} (hk : k < 301994) (hn : 2 ≤ n) :
    (∃ j ∈ Icc 1 k, kstepT^[j] n < n) ↔ n % 2 ^ k ∈ goodSet k := by
  constructor
  · rintro ⟨j, hj, hd⟩
    rw [mem_Icc] at hj
    simp only [goodSet, mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), j, mem_Icc.2 hj, stopsBy_imp hj.2 hd⟩
  · intro hg
    simp only [goodSet, mem_filter, mem_range] at hg
    obtain ⟨-, j, hj, h3⟩ := hg
    rw [mem_Icc] at hj
    rw [← oddCount_mod hj.2] at h3
    obtain ⟨i, hi, hij, hd⟩ := CollatzBig.Ext.stops_at_coeff_stop hn hj.1 (by omega) h3
    exact ⟨i, mem_Icc.2 ⟨hi, by omega⟩, hd⟩

end CollatzBig.Ext
