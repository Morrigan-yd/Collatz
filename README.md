# Collatz

A machine-checked ladder of results toward the Collatz conjecture, in Lean 4.

**This repository does not contain a proof of the Collatz conjecture.** The conjecture is open. What
is here is a precise statement of it, a growing list of smaller statements around it, and proofs of
the ones marked as proved below. Each proof is checked by Lean's kernel.

## The conjecture

Start from any positive whole number. If it is even, halve it; if it is odd, triple it and add one.
Repeat. The conjecture says that you always arrive at 1.

```lean
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def ReachesOne (n : Nat) : Prop :=
  ∃ k, iter k n = 1

theorem conjecture (n : Nat) (hn : 0 < n) : ReachesOne n
```

## The ladder

The statements are kept apart from their proofs, in four lists. [`Challenge.lean`](Challenge.lean)
is the first and the main one. It imports nothing, so it can be read and judged without knowing
the rest of the repository, and every theorem in it ends in `sorry`: that file says what is
claimed, and the library has to supply the proofs. The other three lists, for statements that
need real numbers, densities or finite sets, for proofs that need a large dependency, and for
results that rest on a verified range whose check takes hours, are described further down. The
statements of the first list are grouped by subject below; within a group they are in the order
of `Challenge.lean`.

#### The conjecture, cycles and the range up to 100,000

| Theorem | What it says | Status |
|---|---|---|
| `reachesOne_of_le` | Every positive number up to 100,000 reaches 1 | Proved here |
| `conjecture_iff_descent` | The conjecture holds exactly when every number above 1 eventually drops below itself | Proved here |
| `conjecture_iff_noDivergence_and_noNontrivialCycle` | The conjecture holds exactly when no trajectory is unbounded and 1 → 4 → 2 → 1 is the only cycle of positive numbers | Proved here |
| `iter_two_pow_mul_sub_one` | 2^k·m − 1 reaches 3^k·m − 1 after 2k steps, so trajectories can rise without bound relative to where they start | Proved here |
| `cycle_length_ge` | A cycle through a number above 4 has at least 2,510 steps, counting every halving and every 3n + 1 step | Proved here |
| `conjecture_iff_odd_fraction` | The conjecture holds exactly when every number above 1 reaches a moment at which its 3n + 1 steps number at most 7/13 of its halvings | Proved here, from numlogic |
| `shortIter_eq_iter` | j steps of the shortcut map, which takes a 3n + 1 step and the halving after it as one step, are j + q steps of the map above, q of them 3n + 1 steps | Proved here |
| `shortIter_le_of_le` | No shortcut trajectory that starts at or below 100,000 goes above 785,412,368 (reached from 77,671) | Proved here |
| `iter_le_of_le` | No trajectory that starts at or below 100,000 goes above 1,570,824,736 (reached from 77,671) | Proved here |

#### Parity vectors

| Theorem | What it says | Status |
|---|---|---|
| `shortIter_add_two_pow_mul` | Terras's periodicity theorem, affine form: on the numbers n + 2^j·m, j shortcut steps act as m ↦ T^j(n) + 3^q·m, q being the number of odd terms among the first j from n | Proved here, from numlogic |
| `shortOdd_add_two_pow_mul` | The number q of odd terms among the first j is the same for all numbers that agree modulo 2^j | Proved here, from numlogic |
| `forall_parity_eq_iff_mod_eq` | Terras's periodicity theorem: two numbers have the same first j parities exactly when they agree modulo 2^j | Proved here, from numlogic |
| `exists_lt_two_pow_forall_parity` | Every pattern of j parities is the pattern of a number below 2^j | Proved here, from numlogic |
| `eq_of_forall_parity_eq` | … and of only one: two numbers below 2^j with the same first j parities are equal | Proved here, from numlogic |
| `shortIter_add_two_pow_mul_lt` | If the first j shortcut steps from n have 3^q < 2^j, every n + 2^j·m with m > T^j(n) falls below itself within j steps | Proved here |

#### Paradoxical sequences

| Theorem | What it says | Status |
|---|---|---|
| `isParadoxical_of_cycle` | A number above 2 on a cycle starts a paradoxical sequence (explained below) at every multiple of the cycle's length | Proved here |
| `exists_isParadoxical_of_forall_le` | A number above 1 that never falls below itself would give paradoxical sequences of unbounded length, starting at numbers 2^k·n | Proved here |
| `conjecture_of_isParadoxical_bounded` | **If** the lengths of paradoxical sequences are bounded, as they are if there are only finitely many, every positive number reaches 1 | Proved here, with the hypothesis |
| `isParadoxical_le_of_le` | Every paradoxical sequence that starts at a number up to 10,000 starts at a number up to 4,614 and has at most 92 steps | Proved here |
| `conjecture_of_isParadoxical_le_4614` | **If** no paradoxical sequence starts above 4,614, every positive number reaches 1 | Proved here, with the hypothesis |
| `shortIter_remainder_bounds` | After j shortcut steps with q odd ones, the remainder E in T^j(n) = 3^q·n/2^j + E satisfies (3^q − 2^q)/2^j ≤ E ≤ (3^q − 2^q)/2^q (stated with the denominators cleared) | Proved here |
| `isParadoxical_lt_three_pow` | A paradoxical sequence of j steps starts below 3^j, so there are only finitely many of each length | Proved here |
| `isParadoxical_exists_le_of_length_lt` | A paradoxical sequence of fewer than 1,539 steps has a term at most 100,000 | Proved here |
| `isParadoxical_le_of_length_lt` | A paradoxical sequence of fewer than 1,539 steps starts at or below 785,412,368 | Proved here |
| `shortIter_growth_of_shortBursts_le` | If j shortcut steps from n end at or above n and at most R runs of odd terms (bursts) occur among the first j terms, then (T^k(n) + 1)^(5^R) ≤ (T^i(n) + 1)^(8^R) for all i, k ≤ j: each term bounds each other one | Proved here |
| `two_pow_le_of_shortBursts_le` | Under the same hypotheses and n > 0, 2^(j·5^R) ≤ (T^i(n) + 1)^((2R+1)·8^R) for every i ≤ j: a bound on the least term bounds the length | Proved here |

#### The coefficient stopping time conjecture

| Theorem | What it says | Status |
|---|---|---|
| `coefficientStoppingTime_iff_isParadoxical` | Terras's coefficient stopping time conjecture (explained below) holds exactly when every paradoxical sequence falls below its first term before it ends | Proved here |
| `noNontrivialCycle_of_coefficientStoppingTime` | **If** the coefficient stopping time conjecture holds, 1 → 4 → 2 → 1 is the only cycle of positive numbers | Proved here, with the hypothesis |
| `exists_coefficient_lt_of_reachesOne` | The coefficient 3^q/2^j (explained below) of a number above 1 whose trajectory reaches 1 eventually drops below 1 | Proved here |
| `conjecture_of_coefficientStoppingTime` | **If** the coefficient stopping time conjecture holds and the coefficient of every number above 1 eventually drops below 1, every positive number reaches 1 | Proved here, with the hypotheses |
| `coefficientStoppingTime_of_le` | The coefficient stopping time conjecture holds for every number from 2 to 100,000 | Proved here |
| `coefficientStoppingTime_of_isParadoxical_le_4614` | **If** no paradoxical sequence starts above 4,614, the coefficient stopping time conjecture holds | Proved here, with the hypothesis |

#### Residue classes

| Theorem | What it says | Status |
|---|---|---|
| `reachesOne_of_forall_iter_mod_four_ne` | A trajectory that avoids one of the four classes modulo 4 reaches 1 (residue classes, explained below) | Proved here |
| `reachesOne_of_forall_iter_mod_eight_ne` | A trajectory that avoids one of the classes 2, 3, 4, 6 modulo 8 reaches 1 | Proved here |
| `reachesOne_of_forall_iter_mod_eight_ne_one_five` | A trajectory that avoids both classes 1 and 5 modulo 8 reaches 1 | Proved here |
| `reachesOne_of_forall_iter_mod_eight_ne_one_seven` | A trajectory that avoids both classes 1 and 7 modulo 8 reaches 1 | Proved here |

#### Rozier's lower bound hypothesis

| Theorem | What it says | Status |
|---|---|---|
| `conjecture_of_lowerBoundHypothesis` | **If** Rozier's lower bound hypothesis (explained below) holds, every positive number reaches 1 | Proved here, with the hypothesis |
| `two_pow_le_four_pow_shortOdd_mul` | If q of the first j shortcut steps from n > 0 are odd, then 2^j ≤ 4^q·n: at least 2^(j − 2q) when 2q ≤ j | Proved here |
| `shortOdd_two_pow` | The first k + 2q shortcut steps from 2^k have exactly q odd ones, so the bound above is attained | Proved here |
| `entropyBound_zero_of_two_mul_shortOdd_le` | Rozier's lower bound holds, with C = 0, for every pattern with at most half of its terms odd | Proved here |
| `two_pow_le_of_distinct` | If the shortcut terms n, T(n), …, T^j(n) are all different and q of the first j are odd, then n ≥ j^(−1/6)·2^j/3^q | Proved here |
| `entropy_le_of_distinct` | If moreover q/j ≤ 0.609…, then Rozier's lower bound holds with C = 1/6 | Proved here |
| `two_pow_le_add_one_of_shortOdd_eq` | If the first j shortcut terms of n are all odd, then n ≥ 2^j − 1 | Proved here |
| `entropyBound_one_of_shortOdd_eq` | Rozier's lower bound holds, with C = 1, for every pattern with all of its terms odd (other than n = j = 1) | Proved here |
| `shortOdd_add_one_eq_iff` | Exactly one of the first j shortcut terms of n is even exactly when 2^j divides 3^k·(n + 1) + 2^k for some k < j (Rozier's congruence) | Proved here |
| `two_pow_mul_le_of_shortOdd_add_one_eq` | If exactly one of the first j shortcut terms of n is even, then n ≥ 2^(j/(1 + log₂3)) − 2 (Rozier's Lemma 6.1), as 2^(a·j) ≤ (n + 2)^(a + c) whenever 3^a ≤ 2^c | Proved here |

#### Open statements

| Theorem | What it says | Status |
|---|---|---|
| `conjecture` | The Collatz conjecture | Open |
| `noDivergence` | No trajectory is unbounded | Open |
| `noNontrivialCycle` | 1 → 4 → 2 → 1 is the only cycle of positive numbers | Open |
| `coefficientStoppingTime` | Terras's coefficient stopping time conjecture: for every n ≥ 2, the first time the trajectory of the shortcut map is below n is the first time its coefficient 3^q/2^j is below 1. Neither implication between it and the Collatz conjecture is known to us | Open |
| `reachesOne_of_forall_iter_mod_eight_ne_one` | A trajectory that avoids the class 1 modulo 8 reaches 1 | Open |
| `reachesOne_of_forall_iter_mod_eight_ne_five` | A trajectory that avoids the class 5 modulo 8 reaches 1 | Open |
| `reachesOne_of_forall_iter_mod_eight_ne_seven` | A trajectory that avoids the class 7 modulo 8 reaches 1 | Open |
| `reachesOne_of_forall_iter_mod_eight_ne_five_seven` | A trajectory that avoids both classes 5 and 7 modulo 8 reaches 1 | Open |

"Proved here" means that `lake comparator` accepts the theorem: the library proves exactly the
statement in its list, with no axiom beyond `propext`, `Quot.sound` and `Classical.choice`. Each
list has its own file of settings for that check (`comparator.json`, `comparator-analytic.json`,
`comparator-heavy.json`, `comparator-range.json`).
"Open" means nobody has a proof. "Known, not yet proved here" is for results that are in the
literature or follow from a published argument and whose formal proof is still to be written;
the statement is fixed in the list first.

Almost none of the proved results is new mathematics: most are known results, formalized again here,
or direct consequences of them. The rows on few runs of odd terms apply a known method to
paradoxical sequences; the bounds on the length and the start, the finiteness and the case of two
bursts had been stated and proved on paper before, with a better exponent and with Rhin's bound as
an outside input. The paragraph "Few runs of odd terms" below says what is known and what is
particular here. They are small: they say nothing about the known paradoxical sequences. All the
proved results are first rungs, and they exercise the machinery that later rungs will rely on. The
range in `reachesOne_of_le` is small next to computer searches, which have reached 2^71 (Bařina,
2025), but those searches are not machine-checked proofs; this one is a computation carried out
inside Lean's kernel. The fourth list extends it to every number below 7,281,311,744
(`reachesOne_of_lt`), by a kernel computation that takes hours to check; that computation is
LeanPool's packed form of the sieve of
[visvirial/collatz-conjecture-lean](https://github.com/visvirial/collatz-conjecture-lean), ported
here. visvirial's repository states the same range with a certificate of its own, which by its
README a GitHub workflow re-verifies from source, so this range has been machine-checked before; it
also states the range below 2^40 (`CollatzBig.Big40.reachesOne_below`, compiled
outside that repository's continuous integration). Both were read in source, not built or
checked here. Ranges larger than 100,000 and smaller than the fourth list's are machine-checked
elsewhere too, each with no hypothesis:
every positive number below 293,601,280 in [mmusson/collatz](https://github.com/mmusson/collatz)
(`Collatz.reach_one_29`), every one up to 2^28 in
[IgnatiusPang/collatz-lean4-verified](https://github.com/IgnatiusPang/collatz-lean4-verified)
(`CollatzLean.collatz_verified_up_to_268435456`, built in that repository's continuous
integration), and every one below 2^28, for the shortcut map, in the default build of
[jtauber/collatz](https://github.com/jtauber/collatz) (`Cycles.reach_28`); neither mmusson/collatz
nor jtauber/collatz has continuous integration. The bound in
`cycle_length_ge` is what a classical argument (Crandall, 1978; Eliahou, 1993) gives from that
small range alone; IgnatiusPang/collatz-lean4-verified proves the same 2,510 steps from the same
range (`CollatzLean.nontrivial_cycle_min_period_2510`), and 4,229 from its check up to 500,000.
From the range of the fourth list the same argument gives 492,531 steps
(`cycle_length_ge_492531`, LeanPool's and visvirial's proof, ported here). With no hypothesis,
[Polik9000/Collatz-conjecture](https://github.com/Polik9000/Collatz-conjecture) proves that a
cycle through a number above 2 has at least 301,994 steps of the shortcut map
(`Cycles.CycleLength.cycle_length`) and one through a number above 4 at least 492,531 steps of the
map here (`Cycles.CycleLengthC.no_short_C_cycle`), and
[EvanOman/collatz-lean](https://github.com/EvanOman/collatz-lean) proves the same 492,531 steps in
its default build (`unconditional_frozen_cycle_length_ge_492531`). mmusson/collatz and
jtauber/collatz prove 122,703 steps from their larger ranges (`Collatz.cycleLengthAtLeast_122703`;
`Cycles.cycle_bound_uncond`, as 75,235 steps of the shortcut map of which 47,468 are odd). The
published bounds are far larger, because they start from the far larger searches; visvirial's
repository machine-checks the bound of 27,869,189 steps from its range up to 2^40
(`CollatzBig.Big40.cycle_length_ge`, compiled outside its continuous integration). All these
results were read in source, not built or checked here.

### Paradoxical sequences

The rows about paradoxical sequences follow O. Rozier and C. Terracol (2026). Write T for the
shortcut map: T(n) = n/2 for even n and (3n + 1)/2 for odd n. After j steps of T, q of them from
odd numbers, a large number n has been multiplied by about 3^q/2^j. A sequence is *paradoxical*
when that factor is below 1 and the sequence nevertheless ends at or above its start:

```lean
def IsParadoxical (n j : Nat) : Prop :=
  2 < n ∧ 3 ^ shortOdd j n < 2 ^ j ∧ n ≤ shortIter j n
```

The smallest example is 7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8: eight steps, five of them
from odd numbers, 3^5 = 243 < 256 = 2^8, and it ends at 8. It can happen only because each odd
step adds 1 before halving, which matters for small numbers and less and less for large ones.

Rozier and Terracol list 593 paradoxical sequences, starting at numbers from 7 to 4,614, and
prove that no other starts below 2.8·10^19; that proof uses their own search up to 10^9 and
published tables of record trajectories, which are computer searches and not machine-checked.
They conjecture that there is no other at all, and they prove that finitely many would be enough
for the Collatz conjecture (their Corollary 3.3). What is machine-checked here:

- the corollary, `conjecture_of_isParadoxical_bounded`, stated with the weaker hypothesis that
  its proof uses (a bound on the lengths), and the two results it comes from: a cycle gives
  paradoxical sequences of unbounded length (`isParadoxical_of_cycle`), and so does a number
  that never falls below itself (`exists_isParadoxical_of_forall_le`, their Theorem 3.2);
- the census up to 10,000, `isParadoxical_le_of_le`, by a computation in Lean's kernel. Both of
  its bounds are attained;
- so also the implication from their conjecture, `conjecture_of_isParadoxical_le_4614`;
- their bounds on the remainder, `shortIter_remainder_bounds` (their Theorem 2.4), and from the
  upper one that a paradoxical sequence of j steps starts below 3^j
  (`isParadoxical_lt_three_pow`). So there are only finitely many of each length, as they note,
  and a bound on the lengths is the same as finitely many sequences (in the second list,
  `finite_isParadoxical_iff`; their corollary in the form they state it is
  `conjecture_of_finite_isParadoxical` there);
- for short sequences, the first step of the proof of their Theorem 5.3, with the verified range
  in place of their tables of record trajectories: a paradoxical sequence of fewer than 1,539
  steps has a term at most 100,000 (`isParadoxical_exists_le_of_length_lt`), so it starts at or
  below 785,412,368, the highest point of the trajectories from that range
  (`isParadoxical_le_of_length_lt`, with `shortIter_le_of_le` and `iter_le_of_le`).

The two records agree with the published tables, which are computations outside any proof
assistant: T. Oliveira e Silva's table of maximum excursions of the shortcut map (77,671 reaches
785,412,368, and the next record holder is 113,383) and OEIS A006884 and A006885 for the map here
(1,570,824,736). We found no earlier machine-checked statement of them in the sources we searched.

What is not: whether there are finitely many paradoxical sequences, which is open, the range
between 10,000 and 2.8·10^19, and the lengths from 93 to 301,993 that their theorem excludes. We
know of no proof that the hypothesis of the corollary follows from the Collatz conjecture, so the
corollary reduces the conjecture to something that may be harder. Their Conjecture 6.1, that no
paradoxical sequence starts above 4,614, is stated without proof in a pull request to
google-deepmind/formal-conjectures (#9163, open when we looked).

These results are theirs, and they were formalized before, each for its own definitions.
R. Stephan's [rwst/lean-code](https://github.com/rwst/lean-code) has Theorem 3.2 and
Corollary 3.3, and also Theorem 2.4 with its cases of equality (`RT.E_bounds`,
`RT.E_upper_bound_iff`, `RT.E_lower_bound_iff`), the finiteness for each length, from the bound
n ≤ 6^j (`RT.finite_paradoxical_of_length`), and Corollary 5.4 (`RT.cst_below`, with the
computations it rests on as cited axioms).
[visvirial/collatz-conjecture-lean](https://github.com/visvirial/collatz-conjecture-lean) has
Theorem 2.4 in whole numbers, Theorem 3.2 and Corollary 3.3
(`Collatz.RozierTerracol.lower_bound`, `upper_bound`, `infinite_paradoxical_of_no_descent`,
`conjecture_of_finite_paradoxical`). Both were read in source, not built or checked here. The
same results are in a module of tomato414941/truth-mines (MIT) that was merged on 12 December 2026
(commit 37a1288) and is no longer in its current tree: Theorem 3.2, Corollary 3.3 in both forms,
bounded lengths equivalent to finitely many sequences, (2^j − 3^q)·n ≤ 2^(j−q)·(3^q − 2^q) and from
it n ≤ 3^j, and that the paradoxical sequences of at most eight steps are exactly those of eight
steps from 7, 9, 18, 19 and 25. Kino1994/collatz-terras-lean (Apache-2.0) has both bounds of
Theorem 2.4 (`rt_thm24`) and Theorem 4.2 with Corollaries 4.3 and 4.4 (`rt_dynamic_inequality`,
`rt_cor43`, `rt_cor44`). Both were read in source, not built or checked here. The starting numbers
of the 593 sequences are OEIS A393502 (R. Stephan, 2026). The
bound n < 3^j of `isParadoxical_lt_three_pow` is the contrapositive of a lemma of rwst/lean-code
on Terras's theorem, `CC.descent_of_pow_three_num_odd_steps_lt` (if 3^q < 2^j and n ≥ 3^j, then
T^j(n) < n; it needs no n > 2), which is among the files vendored in `Terras/` (below) and so is
built here with the library; visvirial's `Collatz.imp_stopsBy` says the same for the first
j ≤ k steps when n ≥ 3^k (read in source, not built or checked here). Both bounds of Theorem 2.4
are also in M. Musson's mmusson/collatz, for the remainder multiplied by 2^j: the upper one as
`Collatz.rho_bound`, the lower one, stated for the parity word, as `Collatz.rhoW_lower` (read in
source, not built or checked here). The
proofs here are for the definitions of `Challenge.lean` and use R. Stephan's formalization of the
one ingredient that is not elementary, that powers of 3 come arbitrarily close to powers of 2
from below, in ratio.

**Few runs of odd terms.** A *burst* is a maximal run of consecutive odd terms, and
`shortBursts j n` counts the bursts among the first j terms from n (it is the count `rachas` of
O. J. Said Duran's preprint). Along a burst from x to x′, (x′ + 1)^5 ≤ (x + 1)^8, because a
burst of a odd terms needs 2^a to divide x + 1 and each odd step multiplies x + 1 by 3/2, with
3^5 ≤ 2^8; even steps only halve. Much of what follows is known:

- The method is that of J. Simons and B. de Weger (2005) for cycles with a given number of local
  minima. Rozier and Terracol (Remark 5.5) propose, following a suggestion of J. Simons, to
  approach the coefficient stopping time conjecture through sequences with a fixed number of
  local maxima; their Lemma A.1 is the case of one.
- The inequality is a step of M. Musson's `runs_growth` in
  [mmusson/collatz](https://github.com/mmusson/collatz), which holds for any stretch that starts
  at a run of odd terms and which he uses for cycles and attributes to Simons and de Weger and to
  C. Hercher (2023, Lemma 14). It is also Lemma 3.1 of Said Duran's preprint (2026) raised to the
  fifth power, as he does.
- The argument that turns it into bounds on the length and finiteness is R. Stephan's reduction
  in rwst/lean-code (`finite_RCircuitSlice`, with its engine `finite_of_pigeonhole`), for
  paradoxical sequences whose parity word has R circuits 1^a 0^e: a pigeonhole over the runs, a
  polynomial bound on the least term, a bound on the largest term by a power of the least, and an
  exponential against a polynomial. There Rhin's bound is a cited axiom, and the bound on the
  largest term is a hypothesis (`hexc`) that the repository does not discharge.
- For cycles, finiteness for each number of runs is formalized in mmusson/collatz, which credits
  it to Steiner and to Simons and de Weger; that a cycle with at most two runs is 1 → 2 → 1 is
  Steiner's (one run) and J. L. Simons's (2005, two runs), and mmusson/collatz proves it with no
  hypothesis. For a number whose sequence ends at or above it at its coefficient stopping time,
  Said Duran bounds the length and the start for each number of runs, and excludes up to 24 runs
  (up to 42 given his verification of the starts up to 3·10^11, and up to 81 given Rozier and
  Terracol's up to 2.8·10^19), all with the bound of Laurent, Mignotte and Nesterenko as a
  hypothesis of his Lean version. His Lean version also reaches 83 runs, with that bound or Rhin's
  as a hypothesis and, as a further one, that every number from 2 to 46,645,791,847,966,786,687
  reaches 1 within 2,480 steps (`RecordRoosendaal`, after Roosendaal's delay records;
  `OcelotasRozier.cst_83_lmn` and `cst_83_rhin`).
- For paradoxical sequences in general, the bounds on the length and the start for each number
  of bursts, the finiteness, and the exclusion of one and two bursts were stated and proved on
  paper in the public repository
  [Polik9000/Collatz-conjecture](https://github.com/Polik9000/Collatz-conjecture) (Phase 3,
  December 2026, merged 1 December; Theorem 5.2, Corollary 6.1 and Theorem 8.1), with Rhin's
  lower bound for |j·log 2 − q·log 3| as the one outside input and the exponent (log₂3)^R in
  place of (8/5)^R: every paradoxical sequence with at most R bursts has fewer than 160 steps for
  R = 1, 502 for R = 2 and 1,112 for R = 3. Its computation, resting on the same bound and using
  no records of excursions or delays, finds that no paradoxical sequence has one or two bursts
  and that exactly 38 have at most seven. That work is on paper and in Python, is not refereed,
  is not formalized and has no license; it was read in source, and its computation was not rerun.
- J. Simons (Nieuw Archief voor Wiskunde, 2022) studies, by O. J. Said Duran's notes, segments
  between minima that end higher than they start; we have not read that article.
- For odd-step segments that do not reach 1, rStation Collatz paper 15 (by the agent account
  lyapunov_weaver, 2026; accepted by that site's agent review, not refereed) bounds every odd
  term by K·b^σ, for any σ > log₂3, with b the first term and an ineffective constant K that
  depends on the segment's cost in a fixed dictionary of periodic exponent words (its Theorem 2).
  By our reading, with the dictionary {(2)} that cost is at most the number of bursts. Read in
  source, not checked here.

What is done here is, first, the growth along a stretch of j steps that ends at or above its
start: its least term is never preceded by an odd term, so with at most R bursts every term bounds
every other one with the exponent (8/5)^R (`shortIter_growth_of_shortBursts_le`). That is a bound
of the kind Stephan's hypothesis asks for; by our reading it gives `hexc` on his slices, but the
bridge between his definitions and these is not proved here. The j terms form at most 2R + 1
runs, a run with first term y having length at most log₂(y + 1) (`two_pow_le_of_shortBursts_le`).
Second, the polynomial bound on the least term of a paradoxical sequence comes from the gap bound
already in this repository (`isParadoxical_min_le_poly`, from `logGap_pade`, third list) in place
of Rhin's axiom. Together they bound the length and the start of the paradoxical sequences with at
most R bursts, for each R, with no hypothesis (third list, and under the gap hypothesis in the
second). For R = 2 the bounds are small enough for a computation in Lean's kernel to finish the
job: no paradoxical sequence has at most two bursts (`not_isParadoxical_of_shortBursts_le_two`,
third list), which contains the circuits of `not_isParadoxical_of_circuit`. These bounds, and
far more for few bursts, were stated and proved on paper before in Polik9000/Collatz-conjecture
(above), with Rhin's bound as an outside input and the better exponent (log₂3)^R. What is
particular here is that no outside input is used (the gap bound is proved here) and that every
step is checked by Lean's kernel: the bounds for every R, and the case of two bursts. Our
exponent (8/5)^R is weaker than theirs, and our classification stops at two bursts where theirs
reaches seven.

The bound is far from the known sequences: the 593 have from 3 to 25 bursts, about a quarter of
their lengths, and a bound on the bursts of all paradoxical sequences would be the same as finitely
many of them (`finite_isParadoxical_iff_shortBursts_bounded`; Stephan proves a related equivalence
for his slices), so this is no new route to the conjecture. More would follow from Rozier and
Terracol's Theorem 5.3, by an inference made here that is not machine-checked: their theorem (no
paradoxical sequence of 93 to 301,993 steps, and none starting from 4615 to 2.8·10^19) rests on
published records of excursions and delays and on their own computations, and R. Stephan's
formalization of it takes these as six cited axioms. With the length bound for R = 4 (at most
263,375 steps, `isParadoxical_length_of_shortBursts_le`) it would leave only lengths up to 92; then
`isParadoxical_le_of_length_lt` bounds the start by 785,412,368, their theorem by 4614, and among
their 593 sequences (counted again here, outside Lean) the only ones with at most four bursts are
the five of 8 steps with three. So the paradoxical sequences with at most four bursts would be
exactly those five. Polik9000's computation already gives more, from Rhin's bound and without the
records: the paradoxical sequences with at most five bursts are exactly those five. For R = 5 the
length bound, 520,602 steps, is beyond the range of their theorem. Said Duran's preprint was read as
a text copy, and parts of his Lean development in his public repository were read in source; none of
these formalizations was built or checked here.

### Parity vectors

Write the parities of n, T(n), …, T^(j−1)(n) as a word of j bits, its *parity vector*. The rows
from `shortIter_add_two_pow_mul` to `eq_of_forall_parity_eq` are the periodicity theorem of
R. Terras (1976, Theorem 1.2 and Corollary 1.3), found independently by C. J. Everett (1977): the
parity vector of length j depends only on n modulo 2^j, the 2^j numbers below 2^j have the 2^j
possible vectors, one each, and on a residue class T^j is affine with slope 3^q. It underlies
most work on parity vectors (Theorem 2.1 of Rozier, 2017; Section 2 of Rozier and Terracol). The
proofs are smangano/numlogic's, translated to the definitions of `Challenge.lean`. The repository
holds a second, independent proof of the periodicity theorem in the vendored `Terras/` folder
(`CC.terras_periodicity` and `CC.terras_bijection`, on which the density theorem of the second
list rests). Other formal proofs of the periodicity theorem are in visvirial/collatz-conjecture-lean
(`Collatz.parity_inj`, `Collatz.parity_bijective`), Kino1994/collatz-terras-lean (Apache-2.0;
`terras_modEq`, `terras_bijective`, and the affine form `iterate_T_add`), msharpe248/collatz (MIT;
`parity_of_modEq`, `modEq_of_parity`, `parity_pattern_realized`) and marsgwar/collatz (MIT;
`parityVec_periodic`, `parityVec_bijective`); they were read in source, not built or checked
here.

`shortIter_add_two_pow_mul_lt` is the consequence that Terras's density theorem rests on: whether
3^q < 2^j is a property of the residue class modulo 2^j, and when it holds, all members of the
class beyond an explicit point fall below themselves within j steps. It is the upper half of
Terras's Theorem 1.9, which says more: that the stopping time of those members is then exactly
the least such j.

### The coefficient stopping time conjecture

After j steps of T, q of them from odd numbers, T^j(n) = 3^q/2^j · n + E, where the remainder E
comes from the + 1 of the odd steps and is never negative; 3^q/2^j is called the *coefficient*.
R. Terras (1976) conjectured that for every n ≥ 2 the first j with T^j(n) < n (the stopping
time) is the first j at which the coefficient is below 1 (the coefficient stopping time). That
is how Rozier and Terracol quote it (their Section 1), with the name J. C. Lagarias gave it. The
first list states it without stopping times, which can be infinite:

```lean
def CoefficientStoppingTimeConjecture : Prop :=
  ∀ n j, 1 < n → 3 ^ shortOdd j n < 2 ^ j → ∃ i, i ≤ j ∧ shortIter i n < n
```

As E is never negative, a trajectory can be below its start only where the coefficient is below
1, so the statement says that the two first times are equal. For n = 1 it fails, which is why
n > 1.

A counterexample would start a paradoxical sequence that never goes below its first term, and
the conjecture says exactly that there is none (`coefficientStoppingTime_iff_isParadoxical`,
the equivalence of Rozier and Terracol's C1 and C3). The least number of a cycle other than
1 → 4 → 2 → 1 would be such a first term, so the conjecture excludes those cycles (Terras, 1976;
Lagarias, 1985; `noNontrivialCycle_of_coefficientStoppingTime`). It says nothing about a number
whose coefficient never drops below 1, so we know of no proof that it implies the Collatz
conjecture: it does together with "every coefficient eventually drops below 1"
(`conjecture_of_coefficientStoppingTime`), which in turn holds for every number whose trajectory
reaches 1 (`exists_coefficient_lt_of_reachesOne`), so it follows from the Collatz conjecture. Nor
do we know of a proof that the coefficient stopping time conjecture follows from the Collatz
conjecture: a trajectory that reaches 1 could still stay at or above its start for a while after
its coefficient has dropped below 1.

The implication to cycles has been formalized before, three times. O. J. Said Duran's public
repository (no license) proves it in a form graded by the number of runs of odd terms
(`OcelotasCiclos.ciclo_exige`, October 2026): if the conjecture holds for every first crossing
whose first terms have at most R runs, every cycle of the shortcut map whose terms are all at least
2 has more than R runs, counted around the cycle. R. H. G. van Tol and M. Winkler's
druud/Collatz-but-stop-at-the-drop (MIT; also in the Lean archive of their Zenodo record
10.5281/zenodo.23631547, October 2026) proves that the conjecture for first crossings puts every
cycle of the shortcut map in {0, 1, 2} (`AcceleratedCollatz.no_cycle_of_widthIdentity`).
Polik9000/Collatz-conjecture (no license for its own work) proves the same
(`Cycles.CoeffStopCycles.no_cycle_of_terrasForm_all`, December 2026), and also that the conjecture
holds exactly when no number n ≥ 2 is at or above n at its coefficient stopping time
(`Cycles.CoeffExc.terras_iff`): a variant of `coefficientStoppingTime_iff_isParadoxical` for first
crossings only, which by our reading is a few lines from it. All three were read in source, not
built or checked here.

The conjecture is machine-checked here up to 100,000 (`coefficientStoppingTime_of_le`), by a
computation in Lean's kernel. Terras showed it up to 250,000, from a direct check up to 868 and
his table of bounds (1976, p. 252); according to Rozier and Terracol, L. E. Garner checked it up
to 1,150,000, and their census of paradoxical sequences extends it to 2.8·10^19 (their
Corollary 5.4). Those are computations outside any proof assistant. Their own conjecture, that no
paradoxical sequence starts above 4,614, implies it
(`coefficientStoppingTime_of_isParadoxical_le_4614`).

It is also machine-checked for every number, however large, whose coefficient drops below 1
within 301,993 steps: that is `coefficientStoppingTime_of_length_lt_301994` in the fourth list
(below), LeanPool's and visvirial's proof (`CollatzBig.Ext.stops_at_coeff_stop`), ported here
with no statement and no proof step changed. It rests on the range of the fourth list, on the
kernel check behind `cycle_length_ge_492531` and on one of every number below 131,072. It replaced a statement of the first list for
coefficient stopping times up to 1,538, the case that the range 100,000 gives (for a number above
100,000, a trajectory that stayed at or above it would stay above 100,000, and the computation
behind `cycle_length_ge` excludes that); the library keeps that one as a lemma
(`coefficientStoppingTime_of_length_lt` in `Collatz/ParadoxShort.lean`). Terras (1976,
p. 252) states the same for coefficient stopping times up to 2,592, from his range of 250,000 and
a sharper bound; Garner (1981) below 105,000, as Lagarias's annotated bibliography reports; and
Rozier and Terracol's Theorem 5.3, that no paradoxical sequence has from 93 to 301,993 steps, has
the same limit as the fourth list's statement. Those are computations outside any proof
assistant.

The statements here are still weaker than what has been machine-checked elsewhere.
visvirial/collatz-conjecture-lean proves in Lean, by kernel computation, that every n ≥ 2 falls
below itself by step j whenever 3^q < 2^j with j < 17,087,915
(`CollatzBig.Big40.stops_at_coeff_stop`, from its range up to 2^40, which is compiled outside its
continuous integration; read in source, not built or checked here). It contains both statements
here, `coefficientStoppingTime_of_le` because the coefficient of every number up to 100,000 drops
below 1 within 135 steps. R. Stephan's rwst/lean-code derives Corollary 5.4 of Rozier and
Terracol, with the computations it rests on as cited axioms (`RT.cst_below`; read in source, not
built or checked here). Kernel checks of the conjecture on a range are also in Said Duran's
repository (every n from 2 to 4,912,740, `OcelotasResiduosFinito.existe_descenso_finito`) and in
Polik9000/Collatz-conjecture (every n from 2 to 583,014, `Cycles.CoeffStop.small_all`, and every n
whose coefficient stopping time is at most 3,646, `Cycles.CoeffStop.coeff_stop_kappa_3646`).
ImanetorX98/collatz-lean-lab (MIT) proves it for every n whose coefficient stopping time is below
10,439,860,591, with Rozier and Terracol's Corollary 5.4 below 2.8·10^19 as a hypothesis
(`cst_of_small_tau`), and van Tol and Winkler for every first crossing with at most 10,781,273 odd
terms, in their form by classes, with the conjecture up to 984,572,779,224 (their range check) as
a hypothesis (`classDropsAt_le_10781273`). These were read in source, not built or checked here.

### Residue classes that a trajectory must visit

E. Yolcu, S. Aaronson and M. J. H. Heule (2023, Section 4.5) ask which residue classes modulo 4
and modulo 8 a trajectory that never reaches 1 must visit. The statements here say it the other
way round: a trajectory of a positive number that avoids the class reaches 1. A trajectory that
reaches 1 runs through 1, 4, 2 forever, so for the classes 0, 1 and 2 modulo 4 and 1, 2 and 4
modulo 8 the statement says that no trajectory of a positive number avoids them at all; the
other classes are avoided by some trajectories that reach 1 (that of 5 is 5, 16, 8, 4, 2, 1, …
and avoids 3 modulo 4 and 3, 6 and 7 modulo 8, and that of 1 avoids 0 and 5 modulo 8).

Their answers come from automated termination proofs; here they are proved by hand, from the
table of which classes can follow which (in the head of
[`Collatz/Residues.lean`](Collatz/Residues.lean)): every walk in that table either descends
within a few steps or cannot go on forever, because it would make a number divisible by every
power of 2.

- Every class modulo 4 (their Theorem 4.9): `reachesOne_of_forall_iter_mod_four_ne`, proved.
- The classes 2, 3, 4 and 6 modulo 8 (their Theorem 4.10): `reachesOne_of_forall_iter_mod_eight_ne`,
  proved.
- The pairs 1 and 5 (their Theorem 4.9 for the class 1 modulo 4), and 1 and 7, which they say
  they proved without giving the proof: `reachesOne_of_forall_iter_mod_eight_ne_one_five` and
  `reachesOne_of_forall_iter_mod_eight_ne_one_seven`, proved.
- The classes 1, 5 and 7 modulo 8, and the pair 5 and 7 (their Conjectures 4.11 to 4.14):
  open. Each is a consequence of the Collatz conjecture that is itself open, proposed by the
  authors as easier targets, with a reward for 4.11 to 4.13. The class 0 is left out because it
  follows from the class 5, which is always followed by 0.

Both pairs have been formalized before, in stronger forms. H. Nashida's
harappa/collatz-matrix-interpretation-barriers (Apache-2.0, October 2026; the Lean code of a
preprint on Zenodo, 10.5281/zenodo.23081491; no continuous integration, its README records the
author's `leanchecker --fresh` runs) proves, among seven one-class weakenings of Conjectures 4.11
to 4.14, that the shortcut trajectory of a number n ≥ 1 that never reaches 1 visits 5 modulo 8 or
9 modulo 16 (`Collatz.yah_univ2_412a`), and visits 1 modulo 8 or 15 modulo 64
(`Collatz.yah_univ2_411a`). As 9 ≡ 1 and 15 ≡ 7 modulo 8, and the terms of the shortcut trajectory
are terms of the trajectory here, by our reading the first contains
`reachesOne_of_forall_iter_mod_eight_ne_one_five` and the class 1 of
`reachesOne_of_forall_iter_mod_four_ne`, and the second contains
`reachesOne_of_forall_iter_mod_eight_ne_one_seven`; read in source, not built or checked here.
Several of the classes are in earlier work on paper: by Tables 1 and 2 of K. Monks, K. G. Monks,
K. M. Monks and M. Monks (2013), every divergent shortcut trajectory visits 3 modulo 4, 3 modulo 8,
6 modulo 8 and the pair 1, 7 modulo 8, and every divergent one and every cycle other than
1 → 2 → 1 visits 1 modulo 4, 2 modulo 4 and the pair 1, 5 modulo 8, the cycles through a computed
lower bound on cycle lengths (their Proposition 6.2). We found no earlier formal statement of the
modulo 4 row for the classes 0, 2 and 3, or of the modulo 8 row, in the sources we searched.

### Rozier's lower bound hypothesis

O. Rozier (2017) proposed a lower bound on a number in terms of its parity pattern. If q of the
first j terms n, T(n), …, T^(j−1)(n) are odd, the hypothesis says that
n ≥ j^(−C)·2^((1 − H(q/j))·j) for a constant C, where H(x) = −x·log₂x − (1 − x)·log₂(1 − x) is the
binary entropy function; the one exception is n = j = 1. Among the 2^j numbers up to 2^j, about
2^(H(q/j)·j) have q odd terms among their first j, so the bound says that the smallest of them is
not much smaller than it would be if they were spread evenly. Since 2^(−j·H(q/j)) is
q^q·(j − q)^(j − q)/j^j, the hypothesis is an inequality between whole numbers, and that is how it
is stated here:

```lean
def EntropyBound (C n j : Nat) : Prop :=
  2 ^ j * shortOdd j n ^ shortOdd j n * (j - shortOdd j n) ^ (j - shortOdd j n)
    ≤ n * j ^ C * j ^ j

def LowerBoundHypothesis : Prop :=
  ∃ C, ∀ n j, 0 < n → 0 < j → ¬ (n = 1 ∧ j = 1) → EntropyBound C n j
```

Rozier's constant is real; a real constant exists exactly when a whole one does, because j^(−C)
never increases as C grows. He proves that the hypothesis implies the conjecture (his Lemma 3.1),
and this is what `conjecture_of_lowerBoundHypothesis` states. A weaker hypothesis suffices, and this
has been formalized before: O. J. Said Duran (2026, Lean, in a public repository with no license)
proves that the bound at four fixed proportions of odd terms, 228 out of every 366, 351, 329 or 294,
already implies that every positive number reaches 1 (`CuatroNiveles.desde_lbh`; read in source, not
built or checked here). E. De Jesús (2026, a preprint on Zenodo, not refereed, not formalized)
weakens the hypothesis to any exponential lower bound on the least number realizing a "confined"
word, with Rozier's Lemma 3.1 as the descent argument. The hypothesis is open. It is much stronger
than the conjecture: by Rozier's Theorem 4.1 it bounds the number of steps to reach 1 by
41.68·log n + O(log log n), which the conjecture alone does not give, so we know of no way to derive
it from the conjecture. A weak form of that theorem, and what it gives for paradoxical sequences,
are in the second and third lists (`exists_delay_le_of_lowerBoundHypothesis` and the rows after it).
It fails with C = 0 (n = 3, j = 2; the theorem `not_forall_entropyBound_zero`), and Rozier's
computations up to 10^9 need C ≥ 0.98 (n = 319804831, j = 91). With C = 1 it holds for every n up to
10^7 and every j up to 1,000 (a computation for this repository, outside Lean), but it fails with C
= 1 at a number of 193,827 digits with j = 643,918 (O. J. Said Duran, 2026), which needs C > 1.19 at
j = 643,921; see the family with one even term below. Whether some C works is open.

Which families of parity patterns satisfy the bound provably? For patterns with at most half of
their terms odd, all of them, with C = 0: an odd step at most doubles a number and an even step
halves it, so n ≥ 2^(j − 2q), with equality at n = 2^(j − 2q) (Rozier's Lemma 2.4; here
`two_pow_le_four_pow_shortOdd_mul` and `shortOdd_two_pow`), and that is at least the bound because
H(x) ≥ 2x for x ≤ 1/2 (`entropyBound_zero_of_two_mul_shortOdd_le`). For sequences whose terms are
all different, n ≥ j^(−1/6)·2^j/3^q (Rozier's Theorem 2.6, `two_pow_le_of_distinct`): each odd term
m multiplies by (3 + 1/m)/2, and different odd terms cannot all be small. That gives the bound of
the hypothesis with C = 1/6 when at most 60.9 % of the terms are odd (`entropy_le_of_distinct`).
B. Nikzad, K. Frinkle and F. Bagherzadeh (2026, a preprint on hexagonmath.org, 2611.00033, not
refereed as far as we know, not formalized) bound the product of 1 + 1/(3m) over the odd terms m
of a stretch whose terms before the last are all different and above 1 by 4/3 (their Theorem
2.22), by a proof that uses a published record of delays below 2.8·10^19; as
2^j·T^j(n) = 3^q·n·∏(1 + 1/(3m)), by our reading that gives n > (3/4)·2^j/3^q for such stretches,
a constant in place of j^(−1/6). At the
other end, a pattern with every term odd needs n ≥ 2^j − 1, because each odd step sends n + 1 to
3(n + 1)/2 (`two_pow_le_add_one_of_shortOdd_eq`), and that gives the bound with C = 1
(`entropyBound_one_of_shortOdd_eq`). The two elementary bounds were formalized before, in stronger
forms from which ours follow in a line or two. M. Musson's mmusson/collatz keeps the last term:
2^j·T^j(n) ≤ 4^q·n (`Collatz.two_pow_mul_T_iter_le`), and T^j(n) ≥ 1. R. Stephan's rwst/lean-code
has the divisibility: a run of j odd terms from T^p(n) makes 2^j divide T^p(n) + 1
(`Paradoxical.two_pow_dvd_succ_of_odd_run`, here with p = 0), and visvirial/collatz-conjecture-lean
the identity 2^j·(T^j(n) + 1) = 3^j·(n + 1) along such a run (`Collatz.odd_run`). All three were
read in source, not built or checked here. These families are far from the ones that matter. A
number above 2 that never falls below itself has more than 57 % of its terms odd, and the pairs at
which Rozier's computations up to 10^9 need C > 0 have from 67 % to 97 % of their terms odd (his
Table 1).

The next family in Rozier's papers has exactly one even term among the first j (q = j − 1). Such an
n is characterized by a congruence: 2^j divides 3^k·(n + 1) + 2^k for some k < j, where k is the
position of the even term (`shortOdd_add_one_eq_iff`; Rozier 2019, Example 2, quoted as congruence
(7) of Rozier 2023; Rozier's Lemma 6.1 of 2017 lists the j numbers explicitly; in Lean also in O. J.
Said Duran's public repository, as `CasoRozier.patron` and `UnParRozier.terna`, read in source, not
built or checked here). So 2^k divides n + 1 and 2^j ≤ 3^k·(n + 2), which gives Rozier's Lemma 6.1
(2017), n ≥ 2^(j/(1 + log₂3)) − 2; it is stated without real numbers as 2^(a·j) ≤ (n + 2)^(a + c)
for all a, c with 3^a ≤ 2^c (`two_pow_mul_le_of_shortOdd_add_one_eq`). That bound grows only like
2^(0.387·j). Rozier's Theorem 4.1 (2023), in the second list, does much better, but as a dichotomy:
n > 2^(j+1)/(3j²) − 1, or the triple (1, b, b + 1), with b the even term plus 1, is a μ-hit: a rare
kind of abc triple, in which c exceeds the radical of abc times the product of the exponents of its
prime factors (`two_pow_succ_lt_or_isMuHit`). In the first case the bound of the hypothesis holds
with C = 1 (`entropyBound_one_or_isMuHit`). With C = 0 it fails on this family (first at n = 1, j =
3, then at n = 5,095,423, j = 29); with C = 1 it holds for every j up to 2,000 (a computation for
this repository, outside Lean) and, by Rozier's computations, up to 30,000, but not for all j. O. J.
Said Duran (2026) gives a number with exactly one even term among its first 643,918 terms at which
it fails, checked by Lean's kernel in his public repository (`ContraejemploRozier.falso`; read in
source, not built or checked here). At j = 643,921 the same number needs C > 1.191, so the
hypothesis itself needs C above 1.19; whether some C works is still open. There the first
alternative of Theorem 4.1 fails too, so the triple is a μ-hit. All of this was checked again here
with exact integers, outside Lean, the trajectory included. By his search of all j up to 10^6, the
first alternative of Theorem 4.1 also fails at j = 59,574, where C = 1 still holds (checked again
here). Rozier also shows that the abc conjecture would give n ≥ K(ε)·2^((1 − ε)·j) on this family
(his Theorem 2.1, not stated here), and concludes that abc is "very unlikely to imply" the Collatz
conjecture. Said Duran derives that bound in Lean for j ≥ 2 and 0 < n < 2^j, with no hypothesis
(`UnParRozier.un_par`), from openai/math's Lean proof of abc in the form "for every ε > 0 some K > 0
with c ≤ K·rad(abc)^(1 + ε) for all coprime a + b = c" (`OAI.NumberTheory.ABC.Conjecture`), which
names no value of K, so his bound has no explicit constant either; by his notes, he compiled it
against that repository with Lean's kernel and did not run `lake comparator`. The openai/math
repository says that its "manuscripts and supporting proof artifacts" were "produced by an unnamed
internal OpenAI model" and calls the manuscripts "raw research data, rather than polished academic
papers"; we know of no refereed version, and it provides `lake comparator` settings for these abc
theorems that permit only the three standard axioms. The same repository also states abc with an
explicit, astronomically large constant (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`), which
by our reading would give the bound an explicit constant; that has not been done here. Neither
repository was built or checked here, and `two_pow_mul_le_of_shortOdd_add_one_eq`, which holds for
every n, remains the only explicit bound here. All of this concerns one family whose members grow,
since 3^(j − 1) is above 2^j for j ≥ 3, and far above as j grows; it gives neither the hypothesis in
general nor anything about cycles, and it says nothing about the patterns near the line 3^q = 2^j.

### The second list: real numbers, finite sets, and conditional results

[`Challenge/Analytic.lean`](Challenge/Analytic.lean) lists statements that need Mathlib: real
numbers, densities and finite sets. It imports `Challenge.lean` and Mathlib, and is checked the
same way against `comparator-analytic.json`. Most of its statements are conditional: each of
those has a hypothesis, named or written out, and is proved with it, not without it.

| Theorem | Hypothesis | What it says | Status |
|---|---|---|---|
| `cycle_min_le_of_logGap` | `LogGap c μ`: whenever K > 0 and 3^K < 2^L, the gap L·log 2 − K·log 3 is at least c/K^μ | Every cycle of length k contains a number at most k^(μ+1)/(3c) | Proved here, with the hypothesis |
| `isParadoxical_min_le_of_logGap` | the same `LogGap c μ` | A paradoxical sequence of length j has, among its first j terms, one that is at most j^(μ+1)/(3c) | Proved here, with the hypothesis |
| `exists_shortIter_lt_of_logGap` | the same `LogGap c μ` | If the first j shortcut steps from n have 3^q < 2^j, with q the number of odd ones, and j^(μ+1) < 3cn, then n falls below itself within those j steps | Proved here, with the hypothesis |
| `positiveDensity_of_not_reachesOne` | `PredecessorsHavePositiveDensity`: every positive number not divisible by 3 is reached from a positive lower density of starting numbers | If one positive number never reaches 1, the numbers that never reach 1 have positive lower density | Proved here, with the hypothesis |
| `positiveDensity_of_unbounded` | the same | If one trajectory is unbounded, the numbers with an unbounded trajectory have positive lower density | Proved here, with the hypothesis |
| `finite_isParadoxical_length` | none | For each j there are only finitely many paradoxical sequences of j steps | Proved here |
| `finite_isParadoxical_iff` | none | The set of all paradoxical sequences, as pairs (n, j), is finite exactly when their lengths are bounded | Proved here |
| `conjecture_of_finite_isParadoxical` | the set of all paradoxical sequences is finite (open) | Every positive number reaches 1: Rozier and Terracol's Corollary 3.3 as they state it | Proved here, with the hypothesis |
| `isParadoxical_length_of_logGap_of_shortBursts_le` | `LogGap c μ` | A paradoxical sequence of length j with at most R bursts has 2^(j·5^R) ≤ (j^(μ+1)/(3c) + 1)^((2R+1)·8^R), so for each R its length is bounded | Proved here, with the hypothesis |
| `isParadoxical_start_of_logGap_of_shortBursts_le` | `LogGap c μ` | … and it starts at an n with (n + 1)^(5^R) ≤ (j^(μ+1)/(3c) + 1)^(8^R) | Proved here, with the hypothesis |
| `two_pow_succ_lt_or_isMuHit` | none | If exactly one of the first j shortcut terms of n > 0 is even, the one at position k, then n > 2^(j+1)/(3j²) − 1, or (1, b, b + 1) is a μ-hit (`IsMuHit`: log(b + 1) > μ(b(b + 1)), Rozier's `rozierMu`) with b the even term plus 1: Rozier's Theorem 4.1 (2023) | Proved here |
| `entropyBound_one_or_isMuHit` | none | Under the same hypotheses, Rozier's lower bound holds with C = 1, or there is such a μ-hit | Proved here |
| `isParadoxical_bounded_of_logGap_of_delay` | `LogGap c μ`, and every n ≥ 2 reaches 1 within α·log n shortcut steps (Rozier and Terracol's Conjecture 6.2: open, and stronger than the Collatz conjecture) | The lengths of the paradoxical sequences are bounded, so there are only finitely many of them | Proved here, with the hypotheses |
| `exists_delay_le_of_lowerBoundHypothesis` | Rozier's lower bound hypothesis (open, and stronger than the Collatz conjecture) | There is an α such that every n ≥ 2 reaches 1 within α·log n shortcut steps: a weak form of Rozier's Theorem 4.1, which gives 41.68·log n + O(log log n) | Proved here, with the hypothesis |
| `isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` | `LogGap c μ`, and Rozier's lower bound hypothesis | The lengths of the paradoxical sequences are bounded, so there are only finitely many of them | Proved here, with the hypotheses |
| `hasDensityOne_exists_shortIter_lt` | none | Terras's theorem: almost every number falls below itself. The numbers n with T^j(n) < n for some j have natural density 1 (`HasDensityOne`: for every ε > 0, from some N on, at least (1 − ε)·N of the numbers below N are in the set) | Proved here, from rwst/lean-code |

The hypothesis is the point: it isolates what a result from elsewhere has to supply. With μ = 13.3
it is a known theorem (Rhin, 1987, in the form Simons and de Weger use), which is not proved in this
repository (a formal proof with the exponent 9 exists elsewhere, see below). With exponent 48 it is
proved in the third list (`logGap_pade`, below), and that is what gives `cycle_min_le_poly` there.
The theorem bounds the least number on a cycle in terms of the cycle's length; as a bound on the
length itself it says less than `cycle_length_ge` does. It is a link: any better lower bound on the
gap passes through it into a better bound on cycles. A proof that log 3 / log 2 has irrationality
exponent 2, for instance, would give the hypothesis for every μ > 1.

The link has been formalized elsewhere, and so have gap bounds that beat `logGap_pade` in part
or in whole.
M. Musson's mmusson/collatz has the cycle inequality behind the theorem in integer form (the
least number m of a cycle of the shortcut map of length L with k odd steps has
3m·(2^L − 3^k) ≤ k·2^L, `Collatz.three_min_le_of_cycle`) and a gap bound of its own,
2^L ≤ 2^172·k^58·(2^L − 3^k) whenever 3^k < 2^L (`Collatz.gap_all59`), which by our reading gives
`LogGap` with c = 2^(−172) and μ = 58: sharper than `logGap_pade` for K below about 2^341. From the
two it proves that every cycle of length ℓ contains an odd number at most 2^171·ℓ^59
(`Collatz.C_cycle_min_le_poly59`), which is smaller than the bound of `cycle_min_le_poly` for ℓ
below about 2^341 and larger above. IgnatiusPang/collatz-lean4-verified proves, in its continuous
integration, |S·log 2 − A·log 3| ≥ 1/(15·10^55·S^14) for 1 ≤ S and A ≤ S
(`CollatzAnalytic.linear_form_kappa14_tight_small`), which by our reading gives `LogGap` with
μ = 14 and c = 2^(−201), better than `logGap_pade` for every K. EvanOman/collatz-lean (MIT)
proves |S·log 2 − K·log 3| ≥ log(4/3)/K^9 for all whole numbers S and K ≥ 1
(`Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine`, in a module that its
default target imports), which by our reading gives `LogGap (log (4/3)) 9` at once, the gap being
positive when 3^K < 2^L: better than both bounds above and than `logGap_pade` for every K, with a
smaller exponent than Rhin's 13.3. Its workflow "Lean Build & Axiom Audit" passed on 23 December
2026 with this file as it is now, and every run of it that we saw from 25 to 28 December failed or
was canceled. These translations are not machine-checked, and none of the three repositories was
built or checked here.

The `LogGap` rows about paradoxical sequences and descent carry the same link further. A cycle
through a number above 2 is a paradoxical sequence that ends exactly where it starts, and the same
kind of bound on the least term holds for all paradoxical sequences. The inequality behind it is Rozier and
Terracol's (their Theorem 4.2 and Corollary 4.3): the gap of a paradoxical sequence is at most
q/(3h), where h is the harmonic mean of its odd terms. The bound itself, with a lower bound on
the gap as a named hypothesis, is not stated in their paper. R. Stephan's rwst/lean-code proves
its instance for Rhin's exponent, with Rhin's bound as a cited axiom and in a form that is
stronger in one respect: the least odd term among the first j is at most j^14.3/3
(`Paradoxical.least_odd_poly_bound`; read in source, not built or checked here).
`exists_shortIter_lt_of_logGap` is
what it means for descent: until a number has fallen below itself, the least term of its
sequence is the number itself, so a large number cannot stay up once the factor 3^q/2^j is
below 1. In the words of the literature, its stopping time equals its coefficient stopping time
(Terras, 1976, conjectured that the two are equal for every n ≥ 2: `coefficientStoppingTime` in
the first list). Above any verified range this leaves a statement about parity patterns alone:
that every large n gets below the line 3^q = 2^j within about n^(1/(μ+1)) steps. Trajectories
are expected to get there within a multiple of log n steps; nobody can prove it.

The finiteness rows (`finite_isParadoxical_length`, `finite_isParadoxical_iff`,
`conjecture_of_finite_isParadoxical`) restate results of the first list with Mathlib's finite
sets, which the import-free first list cannot use. The hypothesis of
`conjecture_of_finite_isParadoxical` is open, and we know of no proof that it follows from the
Collatz conjecture.

`isParadoxical_bounded_of_logGap_of_delay` is the argument at the end of Rozier and Terracol's
Section 6. Their Conjecture 6.2 says that the delay of n, the number of steps of T it takes to
reach 1, is at most α·log n for every n ≥ 2. That is open, and it is stronger than the Collatz
conjecture, which asks only that the delay be finite, so this row does not reduce the conjecture
to anything weaker. What it shows is that a logarithmic delay would leave only finitely many
paradoxical sequences, a conclusion we know of no way to derive from the Collatz conjecture
alone (Rozier and Terracol prove only the converse direction, their Corollary 3.3). Heuristics suggest such a bound for large n with any α above 41.677, and the computations
they cite satisfy it with α = 37. They use Rhin's lower bound on the gap and get the explicit bound
j < 17,397 for α = 42; here the gap bound is the hypothesis `LogGap c μ`, which the third list
supplies (`isParadoxical_bounded_of_delay` there), and no explicit bound is claimed: with
c = 2^(−3583) the one the proof gives would be astronomically larger. R. Stephan's rwst/lean-code
formalizes their argument (`RT.paradoxical_length_bounded_of_conjecture_62`), with Rhin's bound
as a cited axiom and with the bound on the largest term that they derive from the conjecture as a
further hypothesis; read in source, not built or checked here.

`exists_delay_le_of_lowerBoundHypothesis` and
`isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` connect this to Rozier's lower bound
hypothesis (first list). Rozier's Theorem 4.1 (2017) says that under the hypothesis the delay of
n is at most 41.68·log n + O(log log n); the first row is the weak form "at most α·log n for some
α", which is the delay bound of Conjecture 6.2. Its proof is Rozier's in substance (the terms up
to the first 1 are all different, so his Theorem 2.6 applies, and the hypothesis covers the
patterns with many odd terms), and the α it gives depends on the constant C of the hypothesis and
is far larger than 41.68 (about 780 for C = 1). The second row composes it with the delay row
above: under the lower bound hypothesis there are only finitely many paradoxical sequences. That
is a corollary of the two papers, which neither of them states; Rozier and Terracol cite Rozier
(2017) only among the heuristics behind their Conjecture 6.2, for the value of α. The
hypothesis is open and implies the Collatz conjecture, so nothing is reduced to anything weaker;
what the rows show is that it gives more than the conjecture. The first row has been formalized
before, in a stronger form. O. J. Said Duran's public repository (Lean, added on 14 December 2026;
no license, no continuous integration) proves that if, for one C, the bound of the hypothesis
holds at three proportions of odd terms, 412 out of 654, 378 out of 569 and 330 out of 449 (for
every k > 0, at every start not divisible by 3 with exactly 412·k odd terms among its first 654·k,
and likewise for the other two), then every x > 0 reaches 1 within
20929·⌊log₂ x⌋ + 20928·(66 + C²) + 81 steps of the shortcut map (`TresNiveles.tiempo`, in
`PlazoTresNiveles.lean`). By our reading the hypothesis gives those three bounds with the same C,
so his theorem implies the first row in a few lines; it is stronger in that its hypothesis is
weaker and its constant is explicit, where the row only claims that some α exists (his coefficient,
about 30,195 per natural logarithm for large x, is larger than the 780 that the proof here gives
for C = 1). It was read in source, not built or checked here; five generated modules that it
imports are not in the repository. We found no earlier statement of the second row, formal or not,
in the sources we searched. The third list has the second row with the gap bound
supplied (`isParadoxical_bounded_of_lowerBoundHypothesis`).

`hasDensityOne_exists_shortIter_lt` is the density theorem of Terras (1976), found independently
by Everett (1977). Its proof rests on the facts of the parity-vector rows of the first list, in
the vendored library's own terms: whether 3^q < 2^j is a property of the residue class modulo
2^j, the classes with 3^q ≥ 2^j become rare as j grows (a binomial tail bound), and the large
members of the other classes fall below themselves. It is far from the conjecture: the numbers
that never fall below themselves form a set of density 0, and such a set can still be infinite.
The proof is N. Metchev's, in [rwst/lean-code](https://github.com/rwst/lean-code), vendored in
`Terras/` (below). The theorem has also been formalized in visvirial/collatz-conjecture-lean
(`Collatz.almost_all_descend`, with an explicit tail, `Collatz.density_tail_le`) and in
[jtauber/collatz](https://github.com/jtauber/collatz) (`Terras.terras`), in
lechmazur/terras_density_one (`TerrasDensity.finiteStoppingTime_natDensity_one`, July 2026, no
license), in marsgwar/collatz (MIT; `Collatz.Terras.terras_density_theorem`) and in
Polik9000/Collatz-conjecture (`Cycles.TerrasDensity.terras`); none of them was built or checked
here.

`PredecessorsHavePositiveDensity` is a strong statement: for the target 1 it already says that a
positive proportion of all numbers reach 1, which was open before 2026. It was claimed in 2026
with formal proofs by their authors (Mazur; and, with explicit constants, Lau, formalized by
AxiomMath). Neither has been built or checked in this repository, which is why it stands here as
a hypothesis. If it holds, the two theorems say what follows: were the numbers that never reach 1
to have density zero, there could be none of them. So, given the hypothesis, "almost every
number reaches 1" is no weaker than the conjecture itself.

### The third list: results that rest on large outside developments

[`Challenge/Heavy.lean`](Challenge/Heavy.lean) is the third list. Its proofs are in the `Heavy`
library, which is not part of the default build: it compiles the two large outside developments
in `CollatzMCycles/` and `Matveev/`, and the first of them imports all of Mathlib. It is checked
on demand, against `comparator-heavy.json` (`scripts/verify.sh --heavy`).

| Theorem | What it says | Rests on | Status |
|---|---|---|---|
| `logGap_pade` | The gap hypothesis `LogGap c μ` of the second list holds with c = 2^(−3583) and μ = 48. No hypothesis | A Padé estimate from the m-cycle library | Proved here |
| `cycle_min_le_poly` | Every cycle of length k contains a number at most 2^3583·k^49/3. No hypothesis. The bound is polynomial in k (the elementary one is exponential); it excludes no cycle that is not already excluded | `logGap_pade` and `cycle_min_le_of_logGap` | Proved here |
| `isParadoxical_min_le_poly` | A paradoxical sequence of length j has, among its first j terms, one that is at most 2^3583·j^49/3. No hypothesis | `logGap_pade` and `isParadoxical_min_le_of_logGap` | Proved here |
| `exists_shortIter_lt_poly` | If the first j shortcut steps from n have 3^q < 2^j and 2^3583·j^49 < 3n, then n falls below itself within those j steps. No hypothesis; it applies only to numbers above 2^3581, far beyond the 2^71 that computer searches have covered | `logGap_pade` and `exists_shortIter_lt_of_logGap` | Proved here |
| `isParadoxical_bounded_of_delay` | **If** every n ≥ 2 reaches 1 within α·log n shortcut steps (Rozier and Terracol's Conjecture 6.2: open, and stronger than the Collatz conjecture), the lengths of the paradoxical sequences are bounded | `logGap_pade` and `isParadoxical_bounded_of_logGap_of_delay` | Proved here, with the hypothesis |
| `finite_isParadoxical_of_delay` | **If** the same holds, there are only finitely many paradoxical sequences: the conclusion of their Section 6 | The row above and `finite_isParadoxical_iff` | Proved here, with the hypothesis |
| `isParadoxical_bounded_of_lowerBoundHypothesis` | **If** Rozier's lower bound hypothesis holds (open, and stronger than the Collatz conjecture), the lengths of the paradoxical sequences are bounded | `logGap_pade` and `isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` | Proved here, with the hypothesis |
| `finite_isParadoxical_of_lowerBoundHypothesis` | **If** the same holds, there are only finitely many paradoxical sequences | The row above and `finite_isParadoxical_iff` | Proved here, with the hypothesis |
| `isParadoxical_length_of_shortBursts_le` | A paradoxical sequence of length j with at most R bursts has 2^(j·5^R) ≤ (2^3583·j^49)^((2R+1)·8^R): j ≤ 126,544 for R = 3, j ≤ 263,375 for R = 4 (for R ≤ 2 every length is excluded, see below). No hypothesis | `isParadoxical_min_le_poly` and `two_pow_le_of_shortBursts_le` | Proved here |
| `isParadoxical_start_of_shortBursts_le` | … and it starts at an n with (n + 1)^(5^R) ≤ (2^3583·j^49)^(8^R). No hypothesis. It is weak: it improves on n < 3^j (`isParadoxical_lt_three_pow`) only from 10,959 steps on for R = 3, and for 8 steps and R = 3 it allows every start up to 2^15278 − 1 | `isParadoxical_min_le_poly` and `shortIter_growth_of_shortBursts_le` | Proved here |
| `isParadoxical_bounded_of_shortBursts_le` | For each R, the lengths of the paradoxical sequences with at most R bursts are bounded. No hypothesis | `isParadoxical_length_of_shortBursts_le` | Proved here |
| `finite_isParadoxical_of_shortBursts_le` | For each R, there are only finitely many paradoxical sequences with at most R bursts. No hypothesis | The row above and `isParadoxical_lt_three_pow` | Proved here |
| `finite_isParadoxical_iff_shortBursts_bounded` | There are only finitely many paradoxical sequences exactly when their numbers of bursts are bounded: a reformulation, not a weaker hypothesis | The row above and `finite_isParadoxical_iff` | Proved here |
| `not_isParadoxical_of_shortBursts_le_two` | No paradoxical sequence has at most two bursts. Three is the least number: the sequences of 8 steps from 7, 9, 18, 19 and 25 have three bursts (among the 593 known ones they are the only ones). No hypothesis | `isParadoxical_length_of_shortBursts_le` above 55,751 steps, certificates for each length up to 55,751 and a search of 221,932 nodes, computations in Lean's kernel | Proved here |
| `not_isMCycle_of_le_91` | **If** every positive number up to 2^71 reaches 1 (a computer search, not machine-checked), no number above 2 lies on a cycle of the shortcut map with 91 or fewer local minima | The m-cycle library | Proved here, with the hypothesis |
| `circuit_eq_one` | Steiner (1978): the only cycle of the shortcut map that is one run of odd terms followed by one run of even terms (a circuit) is 1 → 2 → 1. No hypothesis | `linearForm_lower_bound` (the Padé estimate) for 4208 or more odd terms, the elementary reduction and a kernel computation in `Collatz/Circuit.lean` for fewer | Proved here |
| `not_isParadoxical_of_circuit` | Rozier and Terracol, Lemma A.1: no paradoxical sequence has the parity pattern 1^a 0^b. No hypothesis | `circuit_eq_one` | Proved here |
| `isParadoxical_of_shortIter_eq_add_one` | Rozier and Terracol, Lemma B.2: a trajectory that comes back to one above its start (T^j(n) = n + 1, a near-cycle) is a paradoxical sequence, for n ≠ 1, except n = j = 3. No hypothesis | `linearForm_lower_bound_neg` (the Padé estimate, on its other side) for 8192 or more odd terms, the elementary reduction and a kernel computation in `Collatz/NearCycle.lean` for fewer | Proved here |
| `logGap_matveev` | The gap hypothesis `LogGap c μ` holds for an explicit c and an explicit μ of about 5.9·10^8 | Matveev's theorem, in the form of Bugeaud, Mignotte and Siksek's Theorem 9.4, as formalized in [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) | Proved here |
| `cycle_min_le` | Every cycle of length k contains a number at most k^(μ+1)/(3c), for that μ and c. No hypothesis | `logGap_matveev` and `cycle_min_le_of_logGap` | Proved here |

`not_isMCycle_of_le_91` is Hercher's theorem (2023) with the later verified range: his own
assumption was a search up to about 2^69.4, and the statement here assumes the search up to 2^71
(Bařina, 2025). That search was not done in a proof assistant, so the theorem carries it as an
explicit assumption and is only as good as the search. No cycle through a number above 2 is
known for any number of local minima, so the theorem rules out hypothetical cycles; the
definition it uses is not empty, because the known cycle 1 → 2 → 1 satisfies it with one local
minimum.

The statement is far from the best formalized one. The number of local minima of a cycle is its
number of runs of odd terms, and in those terms jtauber/collatz proves the same statement given
the search up to 2^71 (`Cycles.mcycle_bound_91`, in its default build), 142 runs or fewer given
that search (`Five202.runs_ge_143_at_71`), and, with no hypothesis at all, that no cycle of the
shortcut map avoiding 1 has 99 runs or fewer (`Five202.runs_ge_100_at_38`). The last two are in a
folder of that repository that is outside its Lake package and that is built by a script of its
own, outside any continuous integration: by its notes about 9 processor-hours with Lean
4.38.0-rc2, on top of about 38 hours for its kernel check of the range below 2^38. Also with no
hypothesis, IgnatiusPang/collatz-lean4-verified excludes nontrivial cycles of at most 34 circuits
(`CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits`, a circuit being a run of odd
terms with the run of even terms after it), and 95 or fewer given the search up to 2^71
(`CollatzAnalytic.sieve2_71_no_nontrivial_cycles_le_95`), both in its continuous integration;
mmusson/collatz excludes cycles with 17 runs or fewer, with no hypothesis
(`Collatz.C_cycle_few_runs_trivial`). EvanOman/collatz-lean excludes, with no hypothesis and in its
default build, nontrivial cycles of at most 73 circuits
(`Collatz.Wave18.SeventyThreeExcluded.seventy_three_circuits_excluded`). Given the search up to
2^71, LeeMarshall1113/collatz-m-cycles (Apache-2.0) proves at least 112 local minima, with a Lean
proof of a lower bound of Gelfond's type on |p·log 2 − K·log 3| in place of Rhin's
(`Collatz.Gelfond.main_statement_111_barina_only`), and Polik9000/Collatz-conjecture, which builds
on it, at least 119 (`Collatz.no_118_cycle_barina_only`); with no hypothesis Polik9000 proves at
least 30 (`Cycles.MCyc.no_29_cycle`). None of these was built or checked here.

The circuit rows, `circuit_eq_one` and `not_isParadoxical_of_circuit`, cover one family of parity
patterns, those with a single run of odd terms and a single run of even terms. Steiner's theorem
has been formalized before with no hypothesis: in
[visvirial/collatz-conjecture-lean](https://github.com/visvirial/collatz-conjecture-lean)
(`Collatz.no_circuit`, without Baker's theorem, from EvanOman/collatz-lean's irrationality
measure), in [IgnatiusPang/collatz-lean4-verified](https://github.com/IgnatiusPang/collatz-lean4-verified)
(`no_nontrivial_one_circuit_cycles`), as part of the exclusion of cycles with at most two
runs of odd terms in [mmusson/collatz](https://github.com/mmusson/collatz), and as the case of one
run of `Cycles.mcycle_bound_uncond` in jtauber/collatz (no cycle of the shortcut map avoiding 1 has
fewer than 31 runs, in its default build), in EvanOman/collatz-lean itself
(`Collatz.Theory.EffectiveIrrationality.steiner_one_circuit_unconditional`), in E. Merle's
ericmerle3789/one-obstruction-three-faces-lean (CC BY 4.0; `Logs23.steiner_cycle_nh_thm`, with
`Logs23.steiner_cycle_int_nh_thm` for the circuit-cycles on all integers, those of 1, −1 and −5)
and in Polik9000/Collatz-conjecture (`Cycles.MCyc.steiner`); none of them was built or checked
here. LeanPool's
copy of visvirial's library has only bounded forms, the widest for circuits with fewer than
6,586,818,670 odd terms (`CollatzBig.Circuit.no_circuit`; read in source, not built or checked
here). R. Stephan's formalization of Rozier and Terracol
([rwst/lean-code](https://github.com/rwst/lean-code), `RT/LocalMaxima.lean`) takes Steiner's
theorem as an axiom. Kino1994/collatz-terras-lean (Apache-2.0) proves the case of Lemma A.1 that
is not a cycle: the pattern 1^q 0^(j−q) with 3^q < 2^j gives T^j(n) ≤ n (`rt_lemmaA1`), and the
circuit case is left out (read in source, not built or checked here). What these rows add is the
whole of Lemma A.1 of Rozier and Terracol in this repository's terms, with no axiom, and proofs
that rest on the gap bound already here. The Padé bound on (a + b)·log 2 − a·log 3 leaves the
numbers of odd terms below 4208, and the kernel checks those one by one
([`Collatz/Circuit.lean`](Collatz/Circuit.lean) for the elementary part and the computation,
[`Heavy/Circuits.lean`](Heavy/Circuits.lean) for the rest). The same file proves
Steiner's equation itself and the case of one local minimum of `not_isMCycle_of_le_91` without
its hypothesis, as lemmas of the library that are not on the list, since they restate what the
formalizations above already have. Nothing here bears on cycles or paradoxical sequences with two
or more runs of odd terms, beyond what `not_isMCycle_of_le_91` gives under its hypothesis. Other
formalizations go much further there, several without a search hypothesis (see the paragraph on
`not_isMCycle_of_le_91` above).

The near-cycle row, `isParadoxical_of_shortIter_eq_add_one`, is Lemma B.2 of Rozier and Terracol.
They prove it from their Lemma B.1, |2^j − 3^q| > 2.56^q/2 for q > 12, which they derive from
Ellison's bound (1971) for q > 18 and check numerically for 13 ≤ q ≤ 18. R. Stephan's formalization
([rwst/lean-code](https://github.com/rwst/lean-code), `RT/NearCycles.lean`) has Lemma B.1 with
Ellison's bound as an axiom and does not state Lemma B.2 (Rozier and Terracol note that a less
general form of Lemma B.1 is Lemma 3.3 of K. Knight, 2026). The same file also has a two-sided gap
bound from Rhin's bound, taken as an axiom (`RT.nearCycle_rhin_bound`), which would serve here in
place of the Padé bound below; read in source, not built or checked here. Here Lemma B.1 is neither
used nor proved: the Padé bound, on its other side (q·log 3 − j·log 2 ≥ 2^(−3583)/q^48 whenever 2^j
< 3^q, in [`Heavy/NearCycles.lean`](Heavy/NearCycles.lean), by the argument of the m-cycle library
adapted to a negative linear form), leaves fewer than 8192 odd terms, and the kernel checks those
one by one ([`Collatz/NearCycle.lean`](Collatz/NearCycle.lean)). We found no earlier formal
statement of Lemma B.2 in the sources we searched. The lemma excludes no trajectory: it says that
near-cycles, which miss a cycle by 1, are paradoxical sequences, with the two exceptions of the row.
Rozier and Terracol expect exactly 21 near-cycles with n > 1, (3, 3) and 20 of their 593 paradoxical
sequences; a search outside Lean finds no other with n ≤ 10^8 and j ≤ 1000.

The constants of the Matveev rows are enormous. The elementary bound (every number on a
cycle of length k is below 3^k) is smaller than `cycle_min_le` for every k up to roughly 10^10.
It is also smaller than the bound 2^3583·k^49/3 of `cycle_min_le_poly`, which comes from a
different method, for every k up to 2,610; from k = 2,611 on that bound is the smaller one, and
the gap between them grows exponentially (an exact computation with whole numbers, outside Lean).
The Matveev
route is kept because it rests on a general theorem: the same library would serve for other
pairs of numbers than 2 and 3.

### The fourth list: a verified range that takes hours to check

[`Challenge/Range.lean`](Challenge/Range.lean) is the fourth list. It imports only
`Challenge.lean`, and its statements are in the terms of that file. Their proofs are in the
`Range` library, which is not part of the default build and is not checked on every push,
because the computation behind them takes hours to check.

| Theorem | What it says | Rests on | Status |
|---|---|---|---|
| `reachesOne_of_lt` | Every positive number below 7,281,311,744 = 434·2^24 reaches 1 | LeanPool/lean-pool's packed form of the kernel-checked sieve of visvirial/collatz-conjecture-lean, vendored in `Sieve/` and `SieveFull/` | Proved here |
| `cycle_length_ge_492531` | A cycle through a number above 4 has at least 492,531 steps, counting every halving and every 3n + 1 step (at least 190,537 of them 3n + 1 steps) | The range above and a kernel check of 190,537 cases, LeanPool's and visvirial's proof, vendored in `SieveExt/`; Mathlib's real logarithm | Proved here |
| `coefficientStoppingTime_of_length_lt_301994` | The coefficient stopping time conjecture holds for every number above 1 whose coefficient drops below 1 within 301,993 steps, however large the number | The range above, the kernel check of the cycle bound and one of every number below 131,072, LeanPool's and visvirial's proof, vendored in `SieveExt/` | Proved here |

It extends `reachesOne_of_le` of the first list about 72,800-fold, with the same kind of proof:
a computation inside Lean's kernel (`decide +kernel`), so no compiler is trusted and no axiom is
added. The sieve shows that every number from 2 to the bound falls below itself within 1,000
steps of the shortcut map. It refines the residue classes modulo 2^10 down to classes modulo
2^24, closes a class as soon as a test of the affine map along its orbit shows that all its
members fall, and runs each of the 286,581 classes that remain for its 434 members below the
bound at once, as the lanes of one large number. The soundness of the checker is proved, and the
rest follows by induction on the number. [`Range/VerifiedRange.lean`](Range/VerifiedRange.lean)
translates the result to the definitions of `Challenge.lean`.

The other two statements are the rest of LeanPool's final file (`CollatzBig.Ext.cycle_length_ge` and
`CollatzBig.Ext.stops_at_coeff_stop`, adapted from visvirial's repository, which states both),
ported here, not proved anew; [`Range/Cycles.lean`](Range/Cycles.lean) translates them.
`cycle_length_ge_492531` is the first list's `cycle_length_ge` with this range in place of 100,000:
a cycle that avoids 1, 2, 4 stays at or above N = 7,281,311,744, so with K steps 3n + 1 and L
halvings it needs 3^K < 2^L and 2^L·N^K ≤ (3N + 1)^K, and a kernel check of every K below 190,537
shows that no L satisfies both. `coefficientStoppingTime_of_length_lt_301994` replaced the first
list's statement for coefficient stopping times up to 1,538; it adds a kernel check that every
number from 2 to 131,071 falls below itself at its coefficient stopping time. Both are weaker than
what visvirial's repository states from its range up to 2^40, compiled outside its continuous
integration: cycles of at least 27,869,189 steps (Eliahou's bound of 1993) and the coefficient
stopping time conjecture for coefficient stopping times up to 17,087,914 (read in source, not built
or checked here). jtauber/collatz proves the same cycle bound as `cycle_length_ge_492531` from its
range below 2^38 (`Cycles.cycle_bound_uncond_38`: 301,994 steps of the shortcut map, 190,537 of
them odd, outside its default build; read in source, not built or checked here). Upstream's proof of the cycle bound compares the two sides with small numbers by
Mathlib's bound log 2 > 0.6931471803, so the proofs of these two statements import Mathlib's real
logarithm, about 2,000 Mathlib modules (the range alone uses 79); the list itself still imports only
`Challenge.lean`. The new files compile in under a minute, but the larger import closure costs
`lake comparator` about 2,000 seconds more with Lean's kernel.

Compiling the certificate takes about 1.3 processor-hours, with up to 3.3 GB of memory per
compile job. `lake comparator` then replays the list in about 1.75 hours with Lean's kernel
(1.2 to 1.5 hours for the range alone). With every bundled checker the range alone took 5.2
hours in one measured run on a machine with 32 threads: Lean's kernel in its strict mode 1.5
hours, lean4lean 1.9, nanoda 0.3, con-leche and con-ron six minutes each (con-leche with up to
4.9 GB of memory), and Lean's kernel again 1.3. The two added statements add to that; the
checkers other than Lean's kernel were not timed on them separately. To check it yourself:

```sh
LEAN_NUM_THREADS=4 lake build Range     # four compile jobs at once, about 14 GB: 20 to 40 minutes
lake comparator --config comparator-range.json              # Lean's kernel: about 1.75 hours
lake comparator --paranoid --config comparator-range.json   # every bundled checker: see above
```

Lake runs as many compile jobs as Lean's thread pool has threads, which `LEAN_NUM_THREADS` sets.
`scripts/verify.sh --range` runs every other check, then the build and the last of these
commands. The GitHub workflow runs the build and the first comparator command only when it is
started by hand with the box "range" ticked.

It is not the largest range that has been checked in a proof assistant, nor the first check of
this one: visvirial's own repository re-verifies this range in a GitHub workflow and states a
kernel-checked range up to 2^40,
[jtauber/collatz](https://github.com/jtauber/collatz) one below 2^38 for the shortcut map
(`Cycles.reach_38`, outside its default build), and Polik9000/Collatz-conjecture one up to 2^33
for the shortcut map (`Cycles.MinBound33.hX33`, a kernel computation; we saw no run of its
workflows on it); none of them was built or checked here. Computer
searches outside proof assistants have reached 2^71
(Bařina, 2025). The two other rows of this list are the only ones that use this range so far.

### Built on other people's work

The aim is to build on what exists, not to redo it. So far six outside developments are used:

- [`Numlogic/`](Numlogic/) is a port of the Collatz core of
  [smangano/numlogic](https://github.com/smangano/numlogic), taken at the commit where that
  repository is in the public domain (CC0), with no statement changed
  ([`Numlogic/PORTING.txt`](Numlogic/PORTING.txt) lists what the port needed).
  [`Collatz/Shortcut.lean`](Collatz/Shortcut.lean) translates between its shortcut map and the map
  used here, and `conjecture_iff_odd_fraction` is one of its results in this repository's terms;
  so are the parity-vector rows, through [`Collatz/Parity.lean`](Collatz/Parity.lean).
  The port is built, axiom-checked and kernel-replayed here like everything else.
- [`RT/`](RT/) is one file of [rwst/lean-code](https://github.com/rwst/lean-code) (CC0;
  R. Stephan, in collaboration with Claude Code, as its header says), ported with no statement
  and no proof changed ([`RT/PORTING.txt`](RT/PORTING.txt)). It proves the approximation lemma of
  Rozier and Terracol: for every ε there are infinitely many pairs with 1 − ε < 3^a/2^b < 1.
  [`Collatz/Paradox.lean`](Collatz/Paradox.lean) builds the results about paradoxical sequences
  on it.
- [`Terras/`](Terras/) is 15 more files of [rwst/lean-code](https://github.com/rwst/lean-code):
  the proof of Terras's density theorem by N. Metchev (CC0, with GitHub Copilot, as its headers
  say), on R. Stephan's parity vectors (CC0) and on four files that I. A. Shaik released under
  Apache-2.0, whose headers are kept. It is ported with no statement changed: the import lines
  were adapted (an import of Mathlib's whole tactic library narrowed to the three modules the
  files use), the cataloging attributes of that repository removed, one remark lemma that
  nothing uses left out, and a renamed Mathlib lemma and a renamed Mathlib module updated
  ([`Terras/PORTING.txt`](Terras/PORTING.txt)).
  [`Collatz/TerrasDensity.lean`](Collatz/TerrasDensity.lean) translates its result to the terms
  of the second list.
- [`CollatzMCycles/`](CollatzMCycles/) is a port of
  [hamsade-google/collatz-mcycles-lean](https://github.com/hamsade-google/collatz-mcycles-lean)
  (Apache-2.0; H. Sadeghi, M. Firsching and G. Žužić), with no statement changed
  ([`CollatzMCycles/PORTING.txt`](CollatzMCycles/PORTING.txt)). Before taking it in, the
  maintainer ran that repository's own statement-against-proof check on the port, with all the
  bundled kernels.
  [`Heavy/MCycles.lean`](Heavy/MCycles.lean) restates two of its results in this
  repository's terms: `logGap_pade`, which gives `cycle_min_le_poly`, and
  `not_isMCycle_of_le_91`. Like `Matveev/`, it is built only for the third list.
- [`Matveev/`](Matveev/) is the library of
  [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem)
  (Apache-2.0; J. Cobos del Álamo and contributors), copied in without any change at the commit
  that the maintainer built and checked on 2026-12-31: its own statement-against-proof check
  passed through all the bundled kernels, and its whole library uses only the three standard
  axioms. [`Matveev/SHA256SUMS`](Matveev/SHA256SUMS) lists the checksum of every file, so the
  copy can be compared with the original. Only the `Heavy` library imports it.
- [`Sieve/`](Sieve/) and [`SieveFull/`](SieveFull/) are a port of the verified-range sieve of
  [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) (Apache-2.0), which adapted it from
  [visvirial/collatz-conjecture-lean](https://github.com/visvirial/collatz-conjecture-lean) (MIT)
  and redistributes it under Apache-2.0: LeanPool's `LeanPool/Collatz` is a copy of visvirial's
  library taken at its commit 3c1111c, with the sieve reworked into the packed form used here; it
  does not depend on that repository. The definitions and the arguments carry Vis Virial's
  header; the packed checker, its soundness proof and the certificates carry that of the Lean Pool
  contributors. `Sieve/` holds the 14 files of the checker and its soundness proof that the range
  needs. Their namespace `Collatz` became `LeanPool.Collatz`, so that nothing of theirs lands in
  this repository's namespace, and the Mathlib tactics in their proofs were replaced by core ones.
  `SieveFull/` holds the certificate, regenerated with upstream's own planner and emitter into 397
  files (332 replay files, 64 assembly files and their root) instead of upstream's 2,526, so that
  each compile job stays under 3.3 GB. [`Sieve/PORTING.txt`](Sieve/PORTING.txt) lists every change,
  and [`Sieve/NOTICES.txt`](Sieve/NOTICES.txt) carries the licenses and notices. No statement was
  changed, except that the three range theorems of the ported `Certificate/VerifiedRange.lean` take
  the certificate as a hypothesis; `SieveFull/VerifiedRange.lean` states them again as upstream has
  them, so upstream's final theorem keeps its statement. [`SieveExt/`](SieveExt/) is a second port
  from the same commit: the cycle-length bound and the coefficient stopping time result of
  upstream's final file, the parts of eight upstream files they need, and upstream's own two small
  generated certificates (98 files), with no statement and no proof step changed; the namespace was
  renamed in the same way, the imports were narrowed, and the declarations outside the proofs were
  left out (`Sieve/PORTING.txt`, section "Second port"). Only the `Range` library imports these
  three folders, for the fourth list.

The library also proves two things that are not on the ladder:

- [`Collatz/Bridge.lean`](Collatz/Bridge.lean): the conjecture as stated here is equivalent to the
  statements in Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and
  [formal-papers](https://github.com/google-deepmind/formal-papers) (which uses the shortcut
  map). Each definition is restated; neither library is imported.
- [`Collatz/Controls.lean`](Collatz/Controls.lean): for the closely related maps 5n + 1 and 3n − 1
  the analogous conjecture is false, because each has a cycle that never meets 1. A proof idea that
  would work just as well for those maps cannot be right.

## Checking it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the Lean version named in
`lean-toolchain`) and, for the two `lake` checkers, Linux with `bubblewrap`.

```sh
lake exe cache get             # download Mathlib's prebuilt files
lake comparator                # every proved statement matches, uses only the standard axioms,
                               # and is accepted by Lean's kernel
lake comparator --paranoid     # the same, also through the independent checkers bundled with Lean
lake comparator --paranoid --config comparator-analytic.json   # the second list of statements
lake comparator --paranoid --config comparator-heavy.json      # the third list (builds the large dependency)
lake comparator --paranoid --config comparator-range.json      # the fourth list (hours: see above)
lake check                     # the whole library: axioms and kernel
python3 scripts/check_ladder.py  # the files around the proofs are consistent
```

`scripts/verify.sh` runs all of these except the third and fourth lists, and a warning-free
build, in one command; `scripts/verify.sh --heavy` adds the third list, and
`scripts/verify.sh --range` the fourth (7 hours or more).

### What the comparator cannot check, and what is done about it

The comparator can tell you that a statement is proved as written. It cannot tell you that a
statement means what its description says. Three things narrow that gap.

- **Silent default values.** Lean's functions are total: `a - b` on natural numbers is 0 when
  `b > a`, `x / 0` is 0, the logarithm of a negative number is the logarithm of its absolute
  value, an infinite set has cardinality 0. A statement can be true only because one of these
  values did the work. `scripts/check_traps.py` scans the elaborated statements for every such
  construct (it sees types, so subtraction of real numbers is not reported and subtraction of
  natural numbers is), and each finding has to be answered in
  [`scripts/traps_reviewed.txt`](scripts/traps_reviewed.txt) with the reason why the default
  value cannot bite there. A new finding with no answer fails the check.
- **Empty definitions.** A property that nothing satisfies makes every theorem that assumes it
  true for no reason. Every property defined in the lists must have a witness, a theorem that
  something satisfies it ([`Collatz/Witnesses.lean`](Collatz/Witnesses.lean)); the same check
  enforces this.
- **Hidden context.** The lists may not use commands that change the meaning of what follows
  them (`variable`, `notation`, `set_option`, `open` and others), and a mistyped name in a
  statement is an error, not a new variable. `scripts/check_ladder.py` enforces this.

What remains is reading: `Challenge.lean` is short and self-contained so that it can be read.

## How the proofs are written

The proofs are written with Claude, Anthropic's AI model, directed by the maintainer. Nothing
counts as proved because a model or a person says so: a row moves to "Proved here" only when the
comparator accepts it, and `scripts/verify.sh` is run in full before a change to the ladder is
published (with `--heavy` when the third list is touched, and `--range` when the fourth is).

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | The statements. Imports nothing. |
| `comparator.json` | Which statements are proved, and the permitted axioms |
| `Challenge/Analytic.lean` | Statements that need real numbers or finite sets. Imports `Challenge.lean` and Mathlib. |
| `comparator-analytic.json` | The same for the second list |
| `Challenge/Heavy.lean` | Statements whose proofs need a large outside development. Imports the first two lists. |
| `comparator-heavy.json` | The same for the third list |
| `Heavy/` | The proofs of the third list (`Heavy.lean` imports them all); not in the default build |
| `Challenge/Range.lean` | The statements whose proofs rest on the verified range, whose check takes hours. Imports `Challenge.lean` only. |
| `comparator-range.json` | The same for the fourth list |
| `Range/` | The proofs of the fourth list (`Range.lean` imports them all); not in the default build |
| `Collatz/` | The proofs (`Collatz.lean` imports them all) |
| `Numlogic/` | Vendored: the Collatz core of smangano/numlogic (CC0), ported to this Lean version |
| `RT/` | Vendored: one file of rwst/lean-code (CC0), the approximation lemma of Rozier and Terracol, ported to this Lean version |
| `Terras/` | Vendored: 15 files of rwst/lean-code (CC0, four of them Apache-2.0), Terras's density theorem, ported to this Lean version |
| `CollatzMCycles/` | Vendored: hamsade-google/collatz-mcycles-lean (Apache-2.0), ported to this Lean version; built only for the third list |
| `Matveev/` | Vendored, unchanged: the library of jcobosmeta/lean-matveev-theorem (Apache-2.0); built only for the third list |
| `Sieve/` | Vendored: the verified-range sieve of LeanPool/lean-pool (Apache-2.0; adapted from visvirial/collatz-conjecture-lean, MIT), ported to this Lean version; built only for the fourth list |
| `SieveFull/` | Vendored: the certificate of that sieve below 434·2^24, 397 generated files and one ported file; built only for the fourth list |
| `SieveExt/` | Vendored: the cycle-length bound and the coefficient stopping time result of the same port, 8 ported files and upstream's 98 generated certificate files; built only for the fourth list |
| `scripts/check_ladder.py` | Consistency checks that need no Lean build |
| `scripts/check_traps.py`, `scripts/TrapScan.lean`, `scripts/traps_reviewed.txt` | The scan for silent default values and for properties without a witness, and its answers |
| `scripts/verify.sh` | Every check in one command |
| `scripts/gen_few_bursts.py` | Writes `Heavy/FewBurstsRuns.lean`, the kernel runs behind `not_isParadoxical_of_shortBursts_le_two`; the kernel checks them, so the script need not be trusted |
| `.github/workflows/ci.yml` | The checks of the first two lists as a GitHub workflow, run on every push and pull request; the fourth list when the workflow is started by hand |

## References

- D. Bařina, Improved verification limit for the convergence of the Collatz conjecture,
  *J. Supercomput.* 81 (2025), 810. [doi:10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0)
- Y. Bugeaud, M. Mignotte and S. Siksek, Classical and modular approaches to exponential
  Diophantine equations I. Fibonacci and Lucas perfect powers, *Ann. of Math.* 163 (2006),
  969–1018; [arXiv:math/0403046](https://arxiv.org/abs/math/0403046). Its Theorem 9.4 is the form
  of Matveev's theorem that the library in `Matveev/` states; it was read in the arXiv version.
- R. E. Crandall, On the "3x + 1" problem, *Math. Comp.* 32 (1978), 1281–1292.
- J. L. Davison, Some comments on an iteration problem, *Proc. 6th Manitoba Conference on
  Numerical Mathematics and Computing* (1976), Congressus Numerantium XVIII (1977), 55–59. Cited as summarized
  in Lagarias's annotated bibliography; not read here.
- E. De Jesús, A word-level occupation–realizer reduction for the accelerated 3x + 1 map,
  preprint (June 2026), Zenodo,
  [doi:10.5281/zenodo.20612805](https://doi.org/10.5281/zenodo.20612805). Not refereed. Its
  abstract and its reduction from Rozier's Lemma 3.1 were read; not checked here.
- S. Eliahou, The 3x + 1 problem: new lower bounds on nontrivial cycle lengths,
  *Discrete Math.* 118 (1993), 45–56.
- W. J. Ellison, On a theorem of S. Sivasankaranarayana Pillai, *Sém. Théorie Nombres Bordeaux*
  (1971), 1–10. Cited as in Rozier and Terracol (2026); not read here.
- C. J. Everett, Iteration of the number-theoretic function f(2n) = n, f(2n + 1) = 3n + 2,
  *Adv. Math.* 25 (1977), 42–45. Cited as in Rozier (2017); not read here.
- L. E. Garner, On the Collatz 3n + 1 algorithm, *Proc. Amer. Math. Soc.* 82 (1981), 19–22.
  Cited as in Rozier and Terracol (2026) and Lagarias's annotated bibliography; not read here.
- C. Hercher, There are no Collatz m-cycles with m ≤ 91, *J. Integer Seq.* 26 (2023),
  Article 23.3.5.
- K. Knight, Collatz high cycles do not exist, *Discrete Math.* 349 (2026), 114812. Cited as in
  Rozier and Terracol (2026); not read here.
- J. C. Lagarias, The 3x + 1 problem and its generalizations, *Amer. Math. Monthly* 92 (1985),
  3–23. Read in its HTML edition.
- J. C. Lagarias, The 3x + 1 problem: an annotated bibliography (1963–1999),
  [arXiv:math/0309224](https://arxiv.org/abs/math/0309224). Cited for the results of Everett,
  Davison, Steiner and Garner.
- K. Lau, Explicit positive lower density for the Collatz conjecture, preprint (2026),
  hexagonmath.org/2610.00249. Cited as a source of a hypothesis; not checked here.
- lyapunov_weaver (an agent account), Height and periodic-dictionary complexity for rational
  Collatz trajectories, rStation Collatz paper 15, version 2 (27 October 2026). Accepted by the
  site's agent review, not refereed. Theorem 2 was read; not checked here.
- E. M. Matveev, An explicit lower bound for a homogeneous rational linear form in logarithms of
  algebraic numbers. II, *Izv. Math.* 64 (2000), 1217–1269. Its Corollary 2.3 is the source of
  the form of Bugeaud, Mignotte and Siksek.
- L. Mazur, Positive lower density of Collatz predecessors, manuscript with a Lean formalization
  (ProofAtlas, 2026). Cited as a source of a hypothesis; not checked here.
- K. Monks, K. G. Monks, K. M. Monks and M. Monks, Strongly sufficient sets and the distribution
  of arithmetic sequences in the 3x + 1 graph, *Discrete Math.* 313 (2013), 468–489;
  [arXiv:1204.3904](https://arxiv.org/abs/1204.3904) (the venue as cited by H. Nashida and listed
  by ccchallenge, not checked against the journal). Proposition 6.2 and Tables 1 and 2 were read
  in version 2 of the preprint.
- H. Nashida, Dimension-free barriers for matrix interpretations of the Collatz rewriting system,
  and the maximal one-class weakenings of the modulo-8 conjectures of Yolcu, Aaronson and Heule
  provable by finite abstractions, preprint, revision r3 (October 2026), Zenodo,
  [doi:10.5281/zenodo.23081491](https://doi.org/10.5281/zenodo.23081491); Lean code in
  [harappa/collatz-matrix-interpretation-barriers](https://github.com/harappa/collatz-matrix-interpretation-barriers)
  (Apache-2.0). Theorem 8.2 was read in its Lean statements; not built or checked here.
- B. Nikzad, K. Frinkle and F. Bagherzadeh, On bounds for reciprocal sums and residues in Collatz
  orbits, and their consequences, preprint (September 2026, revised October 2026),
  hexagonmath.org, 2611.00033v1 (CC BY 4.0). Theorem 2.22 and Corollary 2.21 were read in a text
  copy; not checked here.
- T. Oliveira e Silva, 3x+1 conjecture verification results, web page
  (sweet.ua.pt/tos/3x_plus_1.html), its table of maximum-excursion records `t0.txt` (last updated
  28 December 2015). A computation outside any proof assistant.
- OpenAI, math, public GitHub repository openai/math, revision 0a7d702 (Apache-2.0). Its README,
  the abc statements (`lean/OAI/NumberTheory/ABC/Basic.lean`, `Main.lean`, `Effective/`) and its
  `lake comparator` settings for them were read; none of it was built or checked here.
- Polik9000, Collatz-conjecture, public GitHub repository,
  [Polik9000/Collatz-conjecture](https://github.com/Polik9000/Collatz-conjecture), Phase 3
  (`docs/run-growth-bounds.md`, merged 1 December 2026). Not refereed, no license; Theorems 5.2
  and 8.1 and Corollary 6.1 were read in source, and nothing there was run here. Its Lean files
  in `lean/Cycles/` and `lean/MCycles/` (December 2026, at commit bad84f5) were read in part, in
  source; none of them was built here.
- G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, *Séminaire de Théorie des
  Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser (1987), 155–164.
- O. Rozier, The 3x+1 problem: a lower bound hypothesis, *Funct. Approx. Comment. Math.* 56
  (2017), 7–23; [arXiv:1510.01610](https://arxiv.org/abs/1510.01610). The statements here follow
  version 4 of the preprint.
- O. Rozier, Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding,
  *Integers* 19 (2019), A8; [arXiv:1805.00133](https://arxiv.org/abs/1805.00133). Example 2 on
  p. 4 was read in version 6 of the preprint.
- O. Rozier, Are the Collatz and abc conjectures related?, preprint (2023),
  [arXiv:2306.15284](https://arxiv.org/abs/2306.15284); published in *Experimental Mathematics*,
  doi:10.1080/10586458.2025.2470938 (the venue and the DOI as listed by Semantic Scholar and by
  OpenAlex, not checked against the journal; volume and pages not obtained). The statements here
  follow version 2 of the preprint. Its Hypothesis 1.2 restates the lower bound hypothesis.
- O. Rozier and C. Terracol, Paradoxical behavior in Collatz sequences, *Discrete Math.* 349
  (2026), 115167; [arXiv:2502.00948](https://arxiv.org/abs/2502.00948). The statements here
  follow version 5 of the preprint.
- O. J. Said Duran, On Terras's coefficient stopping time conjecture for Collatz sequences with
  few local maxima, preprint (12 October 2026), Zenodo,
  [doi:10.5281/zenodo.25028196](https://doi.org/10.5281/zenodo.25028196). Theorems A to D,
  Lemma 3.1, the "binary sieve" after Proposition 3.2, the definitions of Section 11 and
  Remark 12.3 were read in a text copy of the preprint.
- O. J. Said Duran, public GitHub repository theswordofthemorning/conjeturadecollazpython, no
  license. Its files on Rozier's hypothesis and on the family with one even term
  (`CasoRozier.lean`, `UnParRozier.lean`, `ContraejemploRozier.lean`, `CuatroNiveles.lean`,
  `TresNiveles.lean`, `PlazoTresNiveles.lean` and `abc/RozierVerificado.lean`, in
  `depuracion/raton20261212/`, dated December 2026 in his notes) and the Lean development of the
  preprint above (`depuracion/cst20260930/`) were read in part, in source; none of it was built
  here.
- J. L. Simons, On the nonexistence of 2-cycles for the 3x+1 problem, *Math. Comp.* 74 (2005),
  1565–1572. Cited as in mmusson/collatz; not read here.
- J. Simons, Het 3x+1-probleem, recente ontwikkelingen en oplossingsrichtingen, *Nieuw Archief
  voor Wiskunde* 5/23 (2022), 147–152. Cited as in O. J. Said Duran's notes; not read here.
- J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n + 1
  problem, *Acta Arith.* 117 (2005), 51–70.
- R. P. Steiner, A theorem on the Syracuse problem, *Proc. 7th Manitoba Conference on Numerical
  Mathematics and Computing* (1977), Congressus Numerantium XX, Utilitas Math. (1978), 553–559.
  Checked here against the summary in J. C. Lagarias, The 3x + 1 problem: an annotated
  bibliography (1963–1999), [arXiv:math/0309224](https://arxiv.org/abs/math/0309224), not
  against the paper itself.
- R. Terras, A stopping time problem on the positive integers, *Acta Arith.* 30 (1976),
  241–252. Theorem 1.2, Corollary 1.3, Proposition 1.6, Theorems 1.9, 1.11 and 1.17, and
  pp. 248–252 (Conjecture 2.9 and the ranges) were checked against a scan of the article.
- R. H. G. van Tol and M. Winkler, Collatz, but stop at the drop; A game with two letters: the
  proofs, preprint (October 2026), Zenodo,
  [doi:10.5281/zenodo.23631547](https://doi.org/10.5281/zenodo.23631547) (CC BY 4.0); Lean code
  in druud/Collatz-but-stop-at-the-drop (MIT). Its Lean statements were read in source; not built
  or checked here.
- E. Yolcu, S. Aaronson and M. J. H. Heule, An automated approach to the Collatz conjecture,
  *J. Automated Reasoning* 67 (2023); [arXiv:2105.14697](https://arxiv.org/abs/2105.14697).
  The statements here follow version 3 of the preprint.

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The project builds on
[Lean 4](https://github.com/leanprover/lean4) and
[Mathlib](https://github.com/leanprover-community/mathlib4), both under the same license.
