/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Heavy.FewBurstsCheck

/-!
# The runs of a window in cyclic order from its least term

Let the `j` terms `y_i = T^i n` (`T = shortStep`, `i < j`) end at or above their start
(`n ≤ T^j n`), and let `m = y_p` be the least of them. Its *runs* are the maximal blocks of odd
terms among `y_0, …, y_{j-1}`; write each as `(a, B)`, with `a` its number of odd terms and
`B = x + 1` for its first term `x`. Listed in cyclic order, from the run that starts at `m` to
the end of the window and then from the start of the window back to `m`
(`window_runs`, in the form `RunConfig`):

* the list has `shortBursts j n` runs, the first is `(a₁, m + 1)`, and the `a` add up to
  `shortOdd j n`;
* each run has `2 ^ a ≤ B` (`BurstsChain.two_pow_le_succ_of_odd_run`) and `m + 1 ≤ B`;
* *the local chain*: from a run `(a, B)` to the next one `B'` in cyclic order, and from the last
  one back to `m + 1`, `2 ^ (a + 1) * B' ≤ 3 ^ a * B + 2 ^ a` (`Gap1`: after a run comes at least
  one halving), except at the one gap where the window wraps around, where only
  `2 ^ a * B' ≤ 3 ^ a * B` (`Gap0`) holds, by `n ≤ T^j n` (`Chain true`);
* *the budget*: `2 ^ j * ∏ (B - 1) ≤ ∏ (3 ^ a * B - 2 ^ a)`, from the exact identity
  `2 ^ j * T^j n * ∏ (B - 1) = n * ∏ (3 ^ a * B - 2 ^ a)` and `n ≤ T^j n`.

The least term is odd and follows an even term (or is `n`), so the run that starts at `m` is not
split. The lemma for one stretch of the trajectory (`segment`) is proved by induction along its
runs, as `BurstsChain.stretch_bound` is; a run cut off by the end of a stretch keeps its exact
factor, because `2 ^ a * (T^a x + 1) = 3 ^ a * (x + 1)` (`BurstsChain.odd_run`) needs only the
parities of its own terms.

The same list satisfies exact facts (`window_runs7`, in the form `RunConfig7`), which the search
for seven bursts needs:

* each run has `2 ^ a ∣ B`;
* at every gap but the wrap (`SuccG`), `B / 2 ^ a` is odd and the next run starts at the odd part
  of the term after the run: `2 ^ h * (B' - 1) + 1 = 3 ^ a * (B / 2 ^ a)` with `h ≥ 1` and
  `B' - 1` odd, because the term after a run that is not the last of the window is even, and the
  terms up to the next run are halved;
* the wrap (`WrapG`: `2 ^ a ∣ B` and `Gap0`) is the gap after the last run of the stretch from `m`
  to the end of the window, and it is marked: exactly one gap of the list is a `WrapG`
  (`Chain7 true`). The gap from the last run of the stretch before `m` back to `m + 1` is exact,
  because the term before `m` is even.

These come from `segment7`, which is `segment` with the exact facts. At the wrap `B / 2 ^ a` may be
even: the run may be cut off by the end of the window, with an odd term after it.

The budget is the identity of Rozier and Terracol's Theorem 4.2 grouped by runs (Simons and de
Weger, Lemma 4, for cycles); the divisibility behind `2 ^ a ≤ B` and `2 ^ a ∣ B` is C. Hercher's
(2023, Lemma 8). The searches of `Heavy/FewBurstsSearch.lean` and `Heavy/FewBurstsSearch7.lean`
refute such lists.
-/

@[expose] public section

namespace Collatz

namespace FewBursts

/-! ## Lists of runs -/

/-- The product of `B - 1` over a list of runs `(a, B)`. -/
def predProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: L => (p.2 - 1) * predProd L

/-- The product of `3 ^ a * B - 2 ^ a` over a list of runs `(a, B)`. -/
def runProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: L => (3 ^ p.1 * p.2 - 2 ^ p.1) * runProd L

/-- The sum of the `a` over a list of runs `(a, B)`. -/
def oddSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.1 + oddSum L

/-- The `B` of the first run, or `E` if there is none. -/
def headB : List (ℕ × ℕ) → ℕ → ℕ
  | [], E => E
  | p :: _, _ => p.2

/-- A gap with at least one halving, from a run `(a, B)` to a run that starts at `B' - 1`. -/
def Gap1 (a B B' : ℕ) : Prop := 2 ^ (a + 1) * B' ≤ 3 ^ a * B + 2 ^ a

/-- A gap that may have no halving. -/
def Gap0 (a B B' : ℕ) : Prop := 2 ^ a * B' ≤ 3 ^ a * B

/-- `Chain w E L`: every gap of `L`, from each run to the next and from the last to `E`, is a
`Gap1`, except at most one `Gap0` if `w`. -/
def Chain : Bool → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | w, E, p :: L => (Gap1 p.1 p.2 (headB L E) ∧ Chain w E L) ∨
      (w = true ∧ Gap0 p.1 p.2 (headB L E) ∧ Chain false E L)

/-- Every gap of `L`, the last one to `E` included, is a `Gap1`. -/
def ChainS (E : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: L => Gap1 p.1 p.2 (headB L E) ∧ ChainS E L

/-- Every gap of `L` between two of its runs is a `Gap1`, and the last one, to `E`, a `Gap0`. -/
def ChainL (E : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: L => (L = [] → Gap0 p.1 p.2 E) ∧ (L ≠ [] → Gap1 p.1 p.2 (headB L E)) ∧ ChainL E L

/-- The facts that the search refutes: a list of at most `R` runs from a least term `m`, in
cyclic order, with `q` odd terms in all, the local chain and the budget for `P2 = 2 ^ j`. -/
def RunConfig (R q P2 m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∃ a L', L = (a, m + 1) :: L') ∧ L.length ≤ R ∧ oddSum L = q ∧
    (∀ x ∈ L, 1 ≤ x.1 ∧ 2 ^ x.1 ≤ x.2 ∧ m + 1 ≤ x.2) ∧ Chain true (m + 1) L ∧
    P2 * predProd L ≤ runProd L

theorem predProd_append : ∀ L₁ L₂ : List (ℕ × ℕ),
    predProd (L₁ ++ L₂) = predProd L₁ * predProd L₂
  | [], _ => by simp [predProd]
  | p :: L₁, L₂ => by
    simp only [List.cons_append, predProd, predProd_append L₁ L₂]
    ring

theorem runProd_append : ∀ L₁ L₂ : List (ℕ × ℕ), runProd (L₁ ++ L₂) = runProd L₁ * runProd L₂
  | [], _ => by simp [runProd]
  | p :: L₁, L₂ => by
    simp only [List.cons_append, runProd, runProd_append L₁ L₂]
    ring

theorem oddSum_append : ∀ L₁ L₂ : List (ℕ × ℕ), oddSum (L₁ ++ L₂) = oddSum L₁ + oddSum L₂
  | [], _ => by simp [oddSum]
  | p :: L₁, L₂ => by
    simp only [List.cons_append, oddSum, oddSum_append L₁ L₂]
    omega

theorem headB_of_ne_nil {L : List (ℕ × ℕ)} (h : L ≠ []) (E E' : ℕ) : headB L E = headB L E' := by
  cases L with
  | nil => exact absurd rfl h
  | cons p L => rfl

theorem headB_append_of_ne_nil {L₁ : List (ℕ × ℕ)} (h : L₁ ≠ []) (L₂ : List (ℕ × ℕ)) (E E' : ℕ) :
    headB (L₁ ++ L₂) E = headB L₁ E' := by
  cases L₁ with
  | nil => exact absurd rfl h
  | cons p L => rfl

theorem gap1_mono {a B B' B'' : ℕ} (h : Gap1 a B B') (h' : B'' ≤ B') : Gap1 a B B'' :=
  Nat.le_trans (Nat.mul_le_mul_left _ h') h

theorem gap0_mono {a B B' B'' : ℕ} (h : Gap0 a B B') (h' : B'' ≤ B') : Gap0 a B B'' :=
  Nat.le_trans (Nat.mul_le_mul_left _ h') h

theorem ChainS.chain {E : ℕ} : ∀ {L : List (ℕ × ℕ)} (w : Bool), ChainS E L → Chain w E L
  | [], _, _ => trivial
  | _ :: _, w, ⟨h1, h2⟩ => Or.inl ⟨h1, ChainS.chain w h2⟩

theorem ChainL.mono {E E' : ℕ} (hE : E' ≤ E) : ∀ {L : List (ℕ × ℕ)}, ChainL E L → ChainL E' L
  | [], _ => trivial
  | p :: L, ⟨h1, h2, h3⟩ => ⟨fun h => gap0_mono (h1 h) hE,
      fun h => by rw [headB_of_ne_nil h E' E]; exact h2 h, ChainL.mono hE h3⟩

theorem ChainS.mono {E E' : ℕ} (hE : E' ≤ E) : ∀ {L : List (ℕ × ℕ)}, ChainS E L → ChainS E' L
  | [], _ => trivial
  | p :: L, ⟨h1, h2⟩ => by
    refine ⟨?_, ChainS.mono hE h2⟩
    cases L with
    | nil => exact gap1_mono h1 hE
    | cons p' L => exact h1

/-- A stretch whose last gap may be weak, followed by a stretch with strong gaps only, has at
most one weak gap. -/
theorem chain_append {E : ℕ} : ∀ {L₁ L₂ : List (ℕ × ℕ)}, ChainL (headB L₂ E) L₁ → ChainS E L₂ →
    Chain true E (L₁ ++ L₂)
  | [], _, _, h₂ => ChainS.chain true h₂
  | p :: L₁, L₂, ⟨h1, h2, h3⟩, h₂ => by
    by_cases hne : L₁ = []
    · subst hne
      exact Or.inr ⟨rfl, h1 rfl, ChainS.chain false h₂⟩
    · refine Or.inl ⟨?_, chain_append h3 h₂⟩
      show Gap1 p.1 p.2 (headB (L₁ ++ L₂) E)
      rw [headB_append_of_ne_nil hne L₂ E (headB L₂ E)]
      exact h2 hne

/-! ## One stretch of the trajectory -/

theorem two_mul_shortStep_of_even {y : ℕ} (h : y % 2 = 0) : 2 * shortStep y = y := by
  unfold shortStep
  rw [ite_eq_left h]
  omega

/-- **The runs of one stretch** `y, T y, …, T^(k-1) y`, in order: their number and odd terms, the
bounds of each run, the exact product identity, where the first run starts (at most at `y`, at
`y` if `y` is odd, at most at `y / 2` if `y` is even), the local chain inside the stretch with the
gap to `T^k y + 1` at the end, and that gap strong when the stretch ends with an even term. -/
theorem segment : ∀ k y, ∃ L : List (ℕ × ℕ), L.length = shortBursts k y ∧
    oddSum L = shortOdd k y ∧
    (∀ p ∈ L, 1 ≤ p.1 ∧ 2 ^ p.1 ≤ p.2 ∧ ∃ i, i < k ∧ p.2 = shortIter i y + 1) ∧
    2 ^ k * shortIter k y * predProd L = y * runProd L ∧
    headB L (shortIter k y + 1) ≤ y + 1 ∧
    (y % 2 = 0 → 1 ≤ k → 2 * headB L (shortIter k y + 1) ≤ y + 2) ∧
    (y % 2 = 1 → 1 ≤ k → ∃ a L', L = (a, y + 1) :: L') ∧
    ChainL (shortIter k y + 1) L ∧
    (1 ≤ k → shortIter (k - 1) y % 2 = 0 → ChainS (shortIter k y + 1) L) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro y
  rcases k with _ | k
  · refine ⟨[], rfl, rfl, by simp, by simp [shortIter, predProd, runProd],
      by simp [headB, shortIter],
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), trivial,
      fun h => absurd h (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · -- An even first term: the runs are those of the stretch from `T y`.
    obtain ⟨L, h1, h2, h3, h4, h5, -, -, h8, h9⟩ := ih k (by omega) (shortStep y)
    have e : shortIter (k + 1) y = shortIter k (shortStep y) := rfl
    have hT := two_mul_shortStep_of_even hy
    refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, Bursts.shortBursts_succ_of_even hy]
    · rw [h2]
      show _ = (if y % 2 = 0 then 0 else 1) + shortOdd k (shortStep y)
      rw [ite_eq_left hy, Nat.zero_add]
    · intro p hp
      obtain ⟨a1, a2, i, hi, hB⟩ := h3 p hp
      exact ⟨a1, a2, i + 1, by omega, hB⟩
    · rw [e, pow_succ]
      calc 2 ^ k * 2 * shortIter k (shortStep y) * predProd L
          = 2 * (2 ^ k * shortIter k (shortStep y) * predProd L) := by ring
        _ = 2 * (shortStep y * runProd L) := by rw [h4]
        _ = y * runProd L := by rw [← Nat.mul_assoc, hT]
    · rw [e]; omega
    · intro _ _; rw [e]; omega
    · intro h; omega
    · rw [e]; exact h8
    · intro _ hk
      rw [e]
      rcases k with _ | k
      · have : L = [] := List.eq_nil_of_length_eq_zero (by rw [h1]; rfl)
        subst this; trivial
      · exact h9 (by omega) hk
  · -- An odd first term: a run of `a` odd terms, then the stretch from `z = T^a y`.
    obtain ⟨a, ha0, hak, hrun, hend⟩ := Bursts.exists_run (k + 1) y (by omega)
    have hodd : ∀ i, i < a → shortIter i y % 2 = 1 := fun i hi => (hrun i hi).trans hy
    obtain ⟨L, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := ih (k + 1 - a) (by omega) (shortIter a y)
    have hsplit : ∀ i, shortIter (a + i) y = shortIter i (shortIter a y) := fun i =>
      BurstsLeast.shortIter_add a i y
    have eT : shortIter (k + 1) y = shortIter (k + 1 - a) (shortIter a y) := by
      rw [← hsplit]; congr 1; omega
    have hend' : k + 1 - a = 0 ∨ shortIter a y % 2 = 0 := by
      rcases hend with h' | h'
      · left; omega
      · right; omega
    have eb := Bursts.shortBursts_odd_run a (k + 1 - a) y ha0 hodd hend'
    have eq := BurstsChain.shortOdd_add a (k + 1 - a) y
    rw [show a + (k + 1 - a) = k + 1 by omega] at eb eq
    rw [BurstsChain.shortOdd_of_odd_run a y hodd] at eq
    have hrun' := BurstsChain.odd_run a y hodd
    have h2a := BurstsChain.two_pow_le_succ_of_odd_run hodd
    -- The stretch after the run is empty, or starts with an even term.
    have hzeven : 1 ≤ k + 1 - a → shortIter a y % 2 = 0 := fun h => by
      rcases hend' with h' | h'
      · omega
      · exact h'
    -- The gap after the run is strong when the stretch after it is not empty.
    have hgap : 1 ≤ k + 1 - a →
        Gap1 a (y + 1) (headB L (shortIter (k + 1 - a) (shortIter a y) + 1)) :=
      fun h => by
        have := h6 (hzeven h) h
        unfold Gap1
        generalize headB L _ = B' at this ⊢
        calc 2 ^ (a + 1) * B' = 2 ^ a * (2 * B') := by rw [pow_succ]; ring
          _ ≤ 2 ^ a * (shortIter a y + 2) := Nat.mul_le_mul_left _ this
          _ = 2 ^ a * (shortIter a y + 1) + 2 ^ a := by ring
          _ = 3 ^ a * (y + 1) + 2 ^ a := by rw [hrun']
    refine ⟨(a, y + 1) :: L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eb]; simp [h1]
    · rw [eq]; simp [oddSum, h2]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨ha0, h2a, 0, by omega, rfl⟩
      · obtain ⟨a1, a2, i, hi, hB⟩ := h3 p hp
        exact ⟨a1, a2, a + i, by omega, by rw [hsplit]; exact hB⟩
    · rw [eT]
      show 2 ^ (k + 1) * _ * ((y + 1 - 1) * predProd L) =
        y * ((3 ^ a * (y + 1) - 2 ^ a) * runProd L)
      have e3 : 3 ^ a * (y + 1) - 2 ^ a = 2 ^ a * shortIter a y := by
        rw [← hrun', Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      have e2 : 2 ^ (k + 1) = 2 ^ a * 2 ^ (k + 1 - a) := by
        rw [← pow_add]; congr 1; omega
      rw [e3, e2, Nat.add_sub_cancel]
      calc 2 ^ a * 2 ^ (k + 1 - a) * shortIter (k + 1 - a) (shortIter a y) * (y * predProd L)
          = 2 ^ a * y * (2 ^ (k + 1 - a) * shortIter (k + 1 - a) (shortIter a y) * predProd L) := by
            ring
        _ = 2 ^ a * y * (shortIter a y * runProd L) := by rw [h4]
        _ = y * (2 ^ a * shortIter a y * runProd L) := by ring
    · show y + 1 ≤ y + 1; exact Nat.le_refl _
    · intro h; omega
    · intro _ _; exact ⟨a, L, rfl⟩
    · rw [eT]
      refine ⟨fun hL => ?_, fun hL => ?_, h8⟩
      · subst hL
        have : shortIter (k + 1 - a) (shortIter a y) ≤ shortIter a y := by simpa [headB] using h5
        unfold Gap0
        calc 2 ^ a * (shortIter (k + 1 - a) (shortIter a y) + 1)
            ≤ 2 ^ a * (shortIter a y + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 ^ a * (y + 1) := hrun'
      · have hr : 1 ≤ k + 1 - a := by
          by_contra hr
          have : L.length = 0 := by rw [h1, show k + 1 - a = 0 by omega]; rfl
          exact hL (List.eq_nil_of_length_eq_zero this)
        exact hgap hr
    · intro _ hk
      have hr : 1 ≤ k + 1 - a := by
        by_contra hr
        have := hodd k (by omega)
        simp only [Nat.add_sub_cancel] at hk
        omega
      rw [eT]
      refine ⟨hgap hr, h9 hr ?_⟩
      rw [← hsplit, show a + (k + 1 - a - 1) = k + 1 - 1 by omega]
      exact hk

/-! ## The window -/

/-- **The runs of a window in cyclic order from its least term.** If the `j` terms from `n` end at
or above `n`, with at most `R` bursts among them, and `m = T^p n` (`p < j`, `m ≥ 1`) is the least
of them, then their runs, listed from the one that starts at `m`, satisfy `RunConfig` for
`q = shortOdd j n` and `P2 = 2 ^ j`. -/
theorem window_runs {n j p R : ℕ} (hle : n ≤ shortIter j n) (hp : p < j)
    (hmin : ∀ i, i < j → shortIter p n ≤ shortIter i n) (hm : 1 ≤ shortIter p n)
    (hR : shortBursts j n ≤ R) :
    ∃ L, RunConfig R (shortOdd j n) (2 ^ j) (shortIter p n) L := by
  have hn : shortIter p n ≤ n := hmin 0 (by omega)
  have eT : shortIter j n = shortIter (j - p) (shortIter p n) := by
    rw [← BurstsLeast.shortIter_add, Nat.add_sub_cancel' (Nat.le_of_lt hp)]
  generalize hmdef : shortIter p n = m at hmin hm hn eT ⊢
  -- The least term is odd.
  have hmodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exfalso
      have hlt : shortStep m < m := by
        unfold shortStep; rw [ite_eq_left he]; omega
      have hstep : shortIter (p + 1) n = shortStep m := by rw [shortIter_succ', hmdef]
      rcases Nat.lt_or_ge (p + 1) j with h | h
      · have := hmin (p + 1) h
        omega
      · rw [show j = p + 1 by omega] at hle
        omega
    · exact ho
  obtain ⟨Lt, t1, t2, t3, t4, -, -, t7, t8, -⟩ := segment (j - p) m
  obtain ⟨Lh, h1, h2, h3, h4, h5, -, -, -, h9⟩ := segment p n
  obtain ⟨a, Lt', rfl⟩ := t7 hmodd (by omega)
  refine ⟨(a, m + 1) :: Lt' ++ Lh, ⟨a, Lt' ++ Lh, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have e := BurstsChain.shortBursts_split_of_min hp (by rw [hmdef]; exact hmin)
    rw [hmdef] at e
    rw [List.length_append, t1, h1]
    omega
  · have e := BurstsChain.shortOdd_add p (j - p) n
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hp), hmdef] at e
    rw [oddSum_append, t2, h2, e]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a1, a2, i, hi, hB⟩ := t3 x hx
      refine ⟨a1, a2, ?_⟩
      have : m ≤ shortIter (p + i) n := hmin _ (by omega)
      rw [BurstsLeast.shortIter_add, hmdef] at this
      omega
    · obtain ⟨a1, a2, i, hi, hB⟩ := h3 x hx
      exact ⟨a1, a2, by have := hmin i (by omega); omega⟩
  · apply chain_append
    · refine ChainL.mono ?_ t8
      rw [← eT]
      have : headB Lh (m + 1) ≤ n + 1 := by
        have h5' := h5
        rw [hmdef] at h5'
        exact h5'
      omega
    · rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        have : Lh = [] := List.eq_nil_of_length_eq_zero (by rw [h1]; rfl)
        subst this; trivial
      · -- The term before the least term is even.
        have hev : shortIter (p - 1) n % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (shortIter (p - 1) n) with he | ho
          · exact he
          · exfalso
            have h1' := Bursts.lt_shortStep_of_odd ho
            rw [← shortIter_succ', Nat.sub_add_cancel hp0, hmdef] at h1'
            have := hmin (p - 1) (by omega)
            omega
        have := h9 hp0 hev
        rw [hmdef] at this
        exact this
  · -- The budget.
    rw [predProd_append, runProd_append]
    have e2 : 2 ^ j = 2 ^ (j - p) * 2 ^ p := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hp)]
    rw [← eT] at t4
    rw [hmdef] at h4
    generalize predProd ((a, m + 1) :: Lt') = Pt at t4 ⊢
    generalize runProd ((a, m + 1) :: Lt') = Qt at t4 ⊢
    generalize predProd Lh = Ph at h4 ⊢
    generalize runProd Lh = Qh at h4 ⊢
    generalize shortIter j n = Y at t4 hle
    have hkey : 2 ^ j * (Pt * Ph) * (n * m) ≤ Qt * Qh * (n * m) := by
      calc 2 ^ j * (Pt * Ph) * (n * m) ≤ 2 ^ j * (Pt * Ph) * (Y * m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
        _ = (2 ^ (j - p) * Y * Pt) * (2 ^ p * m * Ph) := by rw [e2]; ring
        _ = (m * Qt) * (n * Qh) := by rw [t4, h4]
        _ = Qt * Qh * (n * m) := by ring
    have hnm : 0 < n * m := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_right hkey hnm

/-! ## The exact facts: valuations, successors and the marked wrap -/

/-- The gap from a run `(a, B)` to the next run `B'` when it is not the wrap: `B = 2 ^ a * u` with
`u` odd, and the next run starts at the odd part of `3 ^ a * u - 1`, after `h ≥ 1` halvings. -/
def SuccG (a B B' : ℕ) : Prop :=
  2 ^ a ∣ B ∧ B / 2 ^ a % 2 = 1 ∧ (B' - 1) % 2 = 1 ∧
    ∃ h, 1 ≤ h ∧ 2 ^ h * (B' - 1) + 1 = 3 ^ a * (B / 2 ^ a)

/-- The wrap gap: `2 ^ a ∣ B` and the weak chain. -/
def WrapG (a B B' : ℕ) : Prop := 2 ^ a ∣ B ∧ Gap0 a B B'

/-- `Chain7 w E L`: every gap of `L`, from each run to the next and from the last to `E`, is a
`SuccG`, except exactly one `WrapG` if `w` (and none if not). -/
def Chain7 : Bool → ℕ → List (ℕ × ℕ) → Prop
  | false, _, [] => True
  | true, _, [] => False
  | w, E, p :: L => (SuccG p.1 p.2 (headB L E) ∧ Chain7 w E L) ∨
      (w = true ∧ WrapG p.1 p.2 (headB L E) ∧ Chain7 false E L)

/-- Every gap of `L` between two of its runs is a `SuccG`, and the last one, to `E`, a `WrapG`. -/
def ChainW7 (E : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: L => (L = [] → WrapG p.1 p.2 E) ∧ (L ≠ [] → SuccG p.1 p.2 (headB L E)) ∧ ChainW7 E L

/-- The facts that the seven-burst search refutes: `RunConfig` with the exact valuations and
successors and one marked wrap (`Chain7 true`). -/
def RunConfig7 (R q P2 m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∃ a L', L = (a, m + 1) :: L') ∧ L.length ≤ R ∧ oddSum L = q ∧
    (∀ x ∈ L, 1 ≤ x.1 ∧ m + 1 ≤ x.2) ∧ Chain7 true (m + 1) L ∧ P2 * predProd L ≤ runProd L

theorem ChainW7.mono {E E' : ℕ} (hE : E' ≤ E) : ∀ {L : List (ℕ × ℕ)}, ChainW7 E L → ChainW7 E' L
  | [], _ => trivial
  | p :: L, ⟨h1, h2, h3⟩ => ⟨fun h => ⟨(h1 h).1, gap0_mono (h1 h).2 hE⟩,
      fun h => by rw [headB_of_ne_nil h E' E]; exact h2 h, ChainW7.mono hE h3⟩

/-- The tail, whose last gap is the wrap, followed by the head, with exact gaps only. -/
theorem chain7_append {E : ℕ} : ∀ {L₁ L₂ : List (ℕ × ℕ)}, L₁ ≠ [] → ChainW7 (headB L₂ E) L₁ →
    Chain7 false E L₂ → Chain7 true E (L₁ ++ L₂)
  | [], _, h, _, _ => absurd rfl h
  | p :: L₁, L₂, _, ⟨h1, h2, h3⟩, h₂ => by
    by_cases hne : L₁ = []
    · subst hne
      exact Or.inr ⟨rfl, h1 rfl, h₂⟩
    · refine Or.inl ⟨?_, chain7_append hne h3 h₂⟩
      show SuccG p.1 p.2 (headB (L₁ ++ L₂) E)
      rw [headB_append_of_ne_nil hne L₂ E (headB L₂ E)]
      exact h2 hne

/-- `2 ^ a ∣ y + 1` along a run of `a` odd terms. -/
theorem two_pow_dvd_of_run {a y z : ℕ} (hrun : 2 ^ a * (z + 1) = 3 ^ a * (y + 1)) :
    2 ^ a ∣ y + 1 := by
  have hd : 2 ^ a ∣ 3 ^ a * (y + 1) := ⟨z + 1, hrun.symm⟩
  exact (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hd

/-- The exact successor: after a run `(a, y + 1)` to `z` comes an even `z = 2 ^ s * x'` with `x'`
odd, so the gap is a `SuccG`. -/
theorem succG_of_run {a y z s x' : ℕ} (hrun : 2 ^ a * (z + 1) = 3 ^ a * (y + 1))
    (hz : z % 2 = 0) (hs : 2 ^ s * x' = z) (hx : x' % 2 = 1) : SuccG a (y + 1) (x' + 1) := by
  obtain ⟨u, hu⟩ := two_pow_dvd_of_run hrun
  have hpos : 0 < 2 ^ a := by positivity
  have hdiv : (y + 1) / 2 ^ a = u := by rw [hu, Nat.mul_div_cancel_left _ hpos]
  have hz1 : z + 1 = 3 ^ a * u := by
    have : 2 ^ a * (z + 1) = 2 ^ a * (3 ^ a * u) := by rw [hrun, hu]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have h3 : (3 ^ a) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  refine ⟨⟨u, hu⟩, ?_, by simpa using hx, ?_⟩
  · rw [hdiv]
    have : (3 ^ a * u) % 2 = 1 := by omega
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod] at this
    exact this
  · refine ⟨s, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp at hs; omega
      · exact hs0
    · rw [hdiv, Nat.add_sub_cancel, hs, hz1]

/-- The wrap after a run `(a, y + 1)` to `z`, to any `Y ≤ z`. -/
theorem wrapG_of_run {a y z Y : ℕ} (hrun : 2 ^ a * (z + 1) = 3 ^ a * (y + 1)) (hY : Y ≤ z) :
    WrapG a (y + 1) (Y + 1) :=
  ⟨two_pow_dvd_of_run hrun, Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (le_of_eq hrun)⟩

/-- **The runs of one stretch, exactly**: as `segment`, and besides: if there is no run, the
stretch only halves (`2 ^ k * T^k y = y`); the first run starts at the odd part of `y`; every gap
inside the stretch is a `SuccG`; the gap after the last run, to `T^k y + 1`, is a `WrapG`, and a
`SuccG` when the stretch ends with an even term and `T^k y` is odd. -/
theorem segment7 : ∀ k y, ∃ L : List (ℕ × ℕ), L.length = shortBursts k y ∧
    oddSum L = shortOdd k y ∧
    (∀ p ∈ L, 1 ≤ p.1 ∧ ∃ i, i < k ∧ p.2 = shortIter i y + 1) ∧
    2 ^ k * shortIter k y * predProd L = y * runProd L ∧
    (L = [] → 2 ^ k * shortIter k y = y) ∧
    (∀ p L', L = p :: L' → ∃ s, 2 ^ s * (p.2 - 1) = y ∧ (p.2 - 1) % 2 = 1) ∧
    ChainW7 (shortIter k y + 1) L ∧
    (1 ≤ k → shortIter (k - 1) y % 2 = 0 → shortIter k y % 2 = 1 →
      Chain7 false (shortIter k y + 1) L) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro y
  rcases k with _ | k
  · refine ⟨[], rfl, rfl, by simp, by simp [shortIter, predProd, runProd],
      fun _ => by simp [shortIter], fun _ _ h => absurd h (by simp), trivial,
      fun h => absurd h (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · -- An even first term: the runs are those of the stretch from `T y`.
    obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih k (by omega) (shortStep y)
    have e : shortIter (k + 1) y = shortIter k (shortStep y) := rfl
    have hT := two_mul_shortStep_of_even hy
    refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, Bursts.shortBursts_succ_of_even hy]
    · rw [h2]
      show _ = (if y % 2 = 0 then 0 else 1) + shortOdd k (shortStep y)
      rw [ite_eq_left hy, Nat.zero_add]
    · intro p hp
      obtain ⟨a1, i, hi, hB⟩ := h3 p hp
      exact ⟨a1, i + 1, by omega, hB⟩
    · rw [e, pow_succ]
      calc 2 ^ k * 2 * shortIter k (shortStep y) * predProd L
          = 2 * (2 ^ k * shortIter k (shortStep y) * predProd L) := by ring
        _ = 2 * (shortStep y * runProd L) := by rw [h4]
        _ = y * runProd L := by rw [← Nat.mul_assoc, hT]
    · intro hL
      rw [e, pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, h5 hL, hT]
    · intro p L' hL
      obtain ⟨s, hs1, hs2⟩ := h6 p L' hL
      exact ⟨s + 1, by rw [pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc, hs1, hT], hs2⟩
    · rw [e]; exact h7
    · intro _ hk hY
      rw [e]
      rcases k with _ | k
      · have : L = [] := List.eq_nil_of_length_eq_zero (by rw [h1]; rfl)
        subst this; trivial
      · exact h8 (by omega) hk hY
  · -- An odd first term: a run of `a` odd terms, then the stretch from `z = T^a y`.
    obtain ⟨a, ha0, hak, hrun, hend⟩ := Bursts.exists_run (k + 1) y (by omega)
    have hodd : ∀ i, i < a → shortIter i y % 2 = 1 := fun i hi => (hrun i hi).trans hy
    obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (k + 1 - a) (by omega) (shortIter a y)
    have hsplit : ∀ i, shortIter (a + i) y = shortIter i (shortIter a y) := fun i =>
      BurstsLeast.shortIter_add a i y
    have eT : shortIter (k + 1) y = shortIter (k + 1 - a) (shortIter a y) := by
      rw [← hsplit]; congr 1; omega
    have hend' : k + 1 - a = 0 ∨ shortIter a y % 2 = 0 := by
      rcases hend with h' | h'
      · left; omega
      · right; omega
    have eb := Bursts.shortBursts_odd_run a (k + 1 - a) y ha0 hodd hend'
    have eq := BurstsChain.shortOdd_add a (k + 1 - a) y
    rw [show a + (k + 1 - a) = k + 1 by omega] at eb eq
    rw [BurstsChain.shortOdd_of_odd_run a y hodd] at eq
    have hrun' := BurstsChain.odd_run a y hodd
    have hzeven : 1 ≤ k + 1 - a → shortIter a y % 2 = 0 := fun h => by
      rcases hend' with h' | h'
      · omega
      · exact h'
    have hLnil : k + 1 - a = 0 → L = [] := fun h =>
      List.eq_nil_of_length_eq_zero (by rw [h1, h]; rfl)
    -- The gap after the run, to the next run of the stretch.
    have hnext : ∀ p L', L = p :: L' → SuccG a (y + 1) p.2 := by
      intro p L' hL
      have hr : 1 ≤ k + 1 - a := by
        by_contra hr
        rw [hLnil (by omega)] at hL
        exact absurd hL (by simp)
      obtain ⟨s, hs1, hs2⟩ := h6 p L' hL
      have := succG_of_run hrun' (hzeven hr) hs1 hs2
      rwa [show p.2 - 1 + 1 = p.2 by omega] at this
    refine ⟨(a, y + 1) :: L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eb]; simp [h1]
    · rw [eq]; simp [oddSum, h2]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨ha0, 0, by omega, rfl⟩
      · obtain ⟨a1, i, hi, hB⟩ := h3 p hp
        exact ⟨a1, a + i, by omega, by rw [hsplit]; exact hB⟩
    · rw [eT]
      show 2 ^ (k + 1) * _ * ((y + 1 - 1) * predProd L) =
        y * ((3 ^ a * (y + 1) - 2 ^ a) * runProd L)
      have e3 : 3 ^ a * (y + 1) - 2 ^ a = 2 ^ a * shortIter a y := by
        rw [← hrun', Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      have e2 : 2 ^ (k + 1) = 2 ^ a * 2 ^ (k + 1 - a) := by
        rw [← pow_add]; congr 1; omega
      rw [e3, e2, Nat.add_sub_cancel]
      calc 2 ^ a * 2 ^ (k + 1 - a) * shortIter (k + 1 - a) (shortIter a y) * (y * predProd L)
          = 2 ^ a * y * (2 ^ (k + 1 - a) * shortIter (k + 1 - a) (shortIter a y) * predProd L) := by
            ring
        _ = 2 ^ a * y * (shortIter a y * runProd L) := by rw [h4]
        _ = y * (2 ^ a * shortIter a y * runProd L) := by ring
    · intro h; exact absurd h (by simp)
    · intro p L' hL
      simp only [List.cons.injEq] at hL
      obtain ⟨rfl, -⟩ := hL
      exact ⟨0, by simp, by simpa using hy⟩
    · rw [eT]
      refine ⟨fun hL => ?_, fun hL => ?_, h7⟩
      · subst hL
        have h5' := h5 rfl
        apply wrapG_of_run hrun'
        calc shortIter (k + 1 - a) (shortIter a y)
            ≤ 2 ^ (k + 1 - a) * shortIter (k + 1 - a) (shortIter a y) :=
              Nat.le_mul_of_pos_left _ (by positivity)
          _ = shortIter a y := h5'
      · obtain ⟨p, L', rfl⟩ : ∃ p L', L = p :: L' := by
          cases L with
          | nil => exact absurd rfl hL
          | cons p L' => exact ⟨p, L', rfl⟩
        exact hnext p L' rfl
    · intro _ hk hY
      have hr : 1 ≤ k + 1 - a := by
        by_contra hr
        have := hodd k (by omega)
        simp only [Nat.add_sub_cancel] at hk
        omega
      rw [eT] at hY ⊢
      refine Or.inl ⟨?_, h8 hr ?_ hY⟩
      · cases L with
        | nil =>
          show SuccG a (y + 1) (shortIter (k + 1 - a) (shortIter a y) + 1)
          exact succG_of_run hrun' (hzeven hr) (h5 rfl) hY
        | cons p L' => exact hnext p L' rfl
      · rw [← hsplit, show a + (k + 1 - a - 1) = k + 1 - 1 by omega]
        exact hk

/-- **The runs of a window in cyclic order from its least term, exactly** (`RunConfig7`): as
`window_runs`, with `2 ^ a ∣ B`, the exact valuation and successor at every gap but the wrap, and
the wrap marked. -/
theorem window_runs7 {n j p R : ℕ} (hle : n ≤ shortIter j n) (hp : p < j)
    (hmin : ∀ i, i < j → shortIter p n ≤ shortIter i n) (hm : 1 ≤ shortIter p n)
    (hR : shortBursts j n ≤ R) :
    ∃ L, RunConfig7 R (shortOdd j n) (2 ^ j) (shortIter p n) L := by
  have hn : shortIter p n ≤ n := hmin 0 (by omega)
  have eT : shortIter j n = shortIter (j - p) (shortIter p n) := by
    rw [← BurstsLeast.shortIter_add, Nat.add_sub_cancel' (Nat.le_of_lt hp)]
  generalize hmdef : shortIter p n = m at hmin hm hn eT ⊢
  -- The least term is odd.
  have hmodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exfalso
      have hlt : shortStep m < m := by
        unfold shortStep; rw [ite_eq_left he]; omega
      have hstep : shortIter (p + 1) n = shortStep m := by rw [shortIter_succ', hmdef]
      rcases Nat.lt_or_ge (p + 1) j with h | h
      · have := hmin (p + 1) h
        omega
      · rw [show j = p + 1 by omega] at hle
        omega
    · exact ho
  obtain ⟨Lt, t1, t2, t3, t4, t5, t6, t7, -⟩ := segment7 (j - p) m
  obtain ⟨Lh, h1, h2, h3, h4, h5, h6, -, h8⟩ := segment7 p n
  -- The first run starts at `m`.
  obtain ⟨a, Lt', rfl⟩ : ∃ a Lt', Lt = (a, m + 1) :: Lt' := by
    cases Lt with
    | nil =>
      have := t5 rfl
      have h2p : 2 ∣ 2 ^ (j - p) := dvd_pow_self 2 (by omega)
      have : 2 ∣ m := by rw [← this]; exact Dvd.dvd.mul_right h2p _
      omega
    | cons x Lt' =>
      obtain ⟨s, hs1, hs2⟩ := t6 x Lt' rfl
      have hs0 : s = 0 := by
        rcases Nat.eq_zero_or_pos s with h | h
        · exact h
        · have : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
          have : 2 ∣ m := by rw [← hs1]; exact Dvd.dvd.mul_right this _
          omega
      subst hs0
      refine ⟨x.1, Lt', ?_⟩
      have : x.2 = m + 1 := by simp at hs1; omega
      rw [← this]
  refine ⟨(a, m + 1) :: Lt' ++ Lh, ⟨a, Lt' ++ Lh, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have e := BurstsChain.shortBursts_split_of_min hp (by rw [hmdef]; exact hmin)
    rw [hmdef] at e
    rw [List.length_append, t1, h1]
    omega
  · have e := BurstsChain.shortOdd_add p (j - p) n
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hp), hmdef] at e
    rw [oddSum_append, t2, h2, e]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a1, i, hi, hB⟩ := t3 x hx
      refine ⟨a1, ?_⟩
      have : m ≤ shortIter (p + i) n := hmin _ (by omega)
      rw [BurstsLeast.shortIter_add, hmdef] at this
      omega
    · obtain ⟨a1, i, hi, hB⟩ := h3 x hx
      exact ⟨a1, by have := hmin i (by omega); omega⟩
  · apply chain7_append (by simp)
    · refine ChainW7.mono ?_ t7
      rw [← eT]
      have : headB Lh (m + 1) ≤ n + 1 := by
        cases Lh with
        | nil => simp [headB]; omega
        | cons x Lh' =>
          obtain ⟨s, hs1, -⟩ := h6 x Lh' rfl
          show x.2 ≤ n + 1
          have : x.2 - 1 ≤ n := by
            rw [← hs1]; exact Nat.le_mul_of_pos_left _ (by positivity)
          omega
      omega
    · rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        have : Lh = [] := List.eq_nil_of_length_eq_zero (by rw [h1]; rfl)
        subst this; trivial
      · -- The term before the least term is even.
        have hev : shortIter (p - 1) n % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (shortIter (p - 1) n) with he | ho
          · exact he
          · exfalso
            have h1' := Bursts.lt_shortStep_of_odd ho
            rw [← shortIter_succ', Nat.sub_add_cancel hp0, hmdef] at h1'
            have := hmin (p - 1) (by omega)
            omega
        have := h8 hp0 hev (by rw [hmdef]; exact hmodd)
        rw [hmdef] at this
        exact this
  · -- The budget.
    rw [predProd_append, runProd_append]
    have e2 : 2 ^ j = 2 ^ (j - p) * 2 ^ p := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hp)]
    rw [← eT] at t4
    rw [hmdef] at h4
    generalize predProd ((a, m + 1) :: Lt') = Pt at t4 ⊢
    generalize runProd ((a, m + 1) :: Lt') = Qt at t4 ⊢
    generalize predProd Lh = Ph at h4 ⊢
    generalize runProd Lh = Qh at h4 ⊢
    generalize shortIter j n = Y at t4 hle
    have hkey : 2 ^ j * (Pt * Ph) * (n * m) ≤ Qt * Qh * (n * m) := by
      calc 2 ^ j * (Pt * Ph) * (n * m) ≤ 2 ^ j * (Pt * Ph) * (Y * m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
        _ = (2 ^ (j - p) * Y * Pt) * (2 ^ p * m * Ph) := by rw [e2]; ring
        _ = (m * Qt) * (n * Qh) := by rw [t4, h4]
        _ = Qt * Qh * (n * m) := by ring
    have hnm : 0 < n * m := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_right hkey hnm

end FewBursts

end Collatz
