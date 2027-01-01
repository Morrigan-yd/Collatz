/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.Bursts
public import Heavy.FewBurstsRuns

/-!
# No paradoxical sequence has at most two bursts

`not_isParadoxical_of_shortBursts_le_two`: a sequence of more than 55,751 steps with at most two
bursts is not paradoxical by `isParadoxical_length_of_shortBursts_le`; up to 55,751 steps the
certificates of `Heavy/FewBurstsRuns.lean` leave only sequences of at most 149 steps whose least
term is at most 3342, so that every term is below `searchBound`, and the search of the same file
finds none of them.
-/

@[expose] public section

namespace Collatz

namespace FewBursts

open CollatzDescent (iterate oddCount)

set_option exponentiation.threshold 4000 in
/-- `(2 ^ 3583 * j ^ 49) ^ 320 < 2 ^ (j * 25)` from `j = 55752` on. -/
theorem poly_lt : ∀ d : ℕ, (2 ^ 3583 * (55752 + d) ^ 49) ^ 320 < 2 ^ ((55752 + d) * 25)
  | 0 => by decide +kernel
  | d + 1 => by
    have ih := poly_lt d
    generalize hx : 55752 + d = x at ih
    have hx' : 55752 + (d + 1) = x + 1 := by omega
    rw [hx']
    -- `(x + 1) ^ 15680 ≤ 2 * x ^ 15680`
    have hb := bernoulli 15680 x (by omega)
    have hxp : 0 < x := by omega
    have h2 : (x + 1) ^ 15680 * x ≤ 2 * x ^ 15680 * x := by
      calc (x + 1) ^ 15680 * x ≤ x ^ 15680 * (x + 2 * 15680) := hb
        _ ≤ x ^ 15680 * (2 * x) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * x ^ 15680 * x := by ring
    have h3 : (x + 1) ^ 15680 ≤ 2 * x ^ 15680 := Nat.le_of_mul_le_mul_right h2 hxp
    have e1 : (2 ^ 3583 * (x + 1) ^ 49) ^ 320 = 2 ^ (3583 * 320) * (x + 1) ^ 15680 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have e2 : (2 ^ 3583 * x ^ 49) ^ 320 = 2 ^ (3583 * 320) * x ^ 15680 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [e2] at ih
    rw [e1, show (x + 1) * 25 = x * 25 + 25 by ring, pow_add]
    generalize 2 ^ (3583 * 320) = A at ih ⊢
    calc A * (x + 1) ^ 15680 ≤ A * (2 * x ^ 15680) := Nat.mul_le_mul_left _ h3
      _ = 2 * (A * x ^ 15680) := by ring
      _ < 2 * 2 ^ (x * 25) := by omega
      _ ≤ 2 ^ (x * 25) * 2 ^ 25 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by norm_num)

end FewBursts

/-- No paradoxical sequence has at most two bursts. -/
theorem not_isParadoxical_of_shortBursts_le_two {n j : ℕ} (h : shortBursts j n ≤ 2) :
    ¬ IsParadoxical n j := by
  intro hp
  have hp' := hp
  obtain ⟨hn2, hlt, hle⟩ := hp'
  have hj1 : 1 ≤ j := StoppingTime.pos_of_three_pow_lt hlt
  rcases Nat.lt_or_ge 55751 j with hJ | hJ
  · -- Too long for two bursts.
    have hlen := isParadoxical_length_of_shortBursts_le (R := 2) hp h
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num, show (2 * 2 + 1) * (8 : ℕ) ^ 2 = 320 by norm_num] at hlen
    obtain ⟨d, rfl⟩ : ∃ d, j = 55752 + d := ⟨j - 55752, by omega⟩
    have := FewBursts.poly_lt d
    omega
  · obtain ⟨qs, hqs1, hqs2, hcert⟩ := FewBursts.cert_all j hj1 hJ
    -- The least of the first `j` terms.
    obtain ⟨p, hpj, hmin⟩ := StoppingTime.exists_min_lt (fun i => shortIter i n) j hj1
    have hm1 : 1 ≤ shortIter p n := Collatz.shortIter_pos (by omega) p
    have hg : 2 ^ (j * 25) ≤ (shortIter p n + 1) ^ 320 := by
      have := Bursts.two_pow_le_of_shortBursts_le' (R := 2) (by omega) hle h hpj.le
      norm_num at this
      exact this
    have hprod : 2 ^ j * shortIter p n ^ shortOdd j n ≤ (3 * shortIter p n + 1) ^ shortOdd j n := by
      have h' := paradoxical_inequalities (n := n) (j := j) (m := shortIter p n) (by omega)
        (by rw [← shortOdd_eq_oddCount]; exact hlt) (by rw [← shortIter_eq_iterate]; exact hle)
        (fun i hi => by rw [← shortIter_eq_iterate]; exact hmin i hi)
      rw [← shortOdd_eq_oddCount] at h'
      exact h'.2
    obtain ⟨hj149, hm⟩ := FewBursts.cert_sound hcert hqs1 hqs2 hlt hg hprod
    -- So every term is below `searchBound`.
    have hterms : ∀ i, i ≤ j → shortIter i n < FewBursts.searchBound := by
      intro i hi
      have hgr := Bursts.growth_of_shortBursts_le (R := 2) hle h hpj.le hi
      norm_num at hgr
      have h1 : (shortIter p n + 1) ^ 64 ≤ 3343 ^ 64 := Nat.pow_le_pow_left (by omega) 64
      have h2 : (3343 : ℕ) ^ 64 ≤ FewBursts.searchBound ^ 25 := by decide +kernel
      have h3 : (shortIter i n + 1) ^ 25 ≤ FewBursts.searchBound ^ 25 := hgr.trans (h1.trans h2)
      have h4 := (Nat.pow_le_pow_iff_left (by norm_num : (25 : ℕ) ≠ 0)).mp h3
      omega
    exact FewBursts.allCovered_root FewBursts.root List.mem_cons_self n j (Nat.mod_one n)
      (Nat.zero_le _) hj149 hterms h hp

end Collatz
