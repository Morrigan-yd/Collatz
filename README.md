# Collatz

A machine-checked ladder of results around the Collatz conjecture, in Lean 4 and Mathlib.

**This repository does not contain a proof of the Collatz conjecture.** The conjecture is open,
and it is stated here as an open statement. What is here: 108 statements in four lists, of which
100 are proved and 8 are open. A statement counts as proved only when `lake comparator --paranoid`
accepts its proof: the proof has exactly the statement written in the list, uses no axiom beyond
`propext`, `Quot.sound` and `Classical.choice`, and is accepted by Lean's kernel and the
independent checkers bundled with it (see [What "verified" means](#what-verified-means)).

Almost none of the proved results is new mathematics. Most are known theorems, formalized again
for the definitions here, or direct consequences of them; several are ported from other Lean
developments, and many have stronger formal versions elsewhere, which
[Relation to other work](#relation-to-other-work) names.

## The conjecture

Start from a positive whole number. If it is even, halve it; if it is odd, triple it and add one.
Repeat. The conjecture says that you always arrive at 1.

```lean
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def ReachesOne (n : Nat) : Prop :=
  ∃ k, iter k n = 1

theorem conjecture (n : Nat) (hn : 0 < n) : ReachesOne n   -- open
```

## Main results

Each result is named with its theorem and its list (1 to 4, see [The four lists](#the-four-lists)).
"No hypothesis" means that the statement assumes nothing beyond what it says.

- **Verified range.** Every positive number below 7,281,311,744 = 434·2^24 reaches 1, by a
  computation checked in Lean's kernel (`reachesOne_of_lt`, 4; LeanPool's packed form of the
  sieve of visvirial/collatz-conjecture-lean, ported). The import-free first list has the range
  up to 100,000 (`reachesOne_of_le`, 1).
- **Cycle length.** A cycle through a number above 4 has at least 492,531 steps, counting every
  halving and every 3n + 1 step (`cycle_length_ge_492531`, 4, ported), and at least 2,510 from the
  range up to 100,000 alone (`cycle_length_ge`, 1).
- **Terras's coefficient stopping time conjecture** holds for every n > 1, however large, at
  every j < 301,994: if the first j steps of the shortcut map have 3^q < 2^j, the trajectory has
  fallen below n by step j (`coefficientStoppingTime_of_length_lt_301994`, 4, ported). It also
  holds whenever every coefficient before the first drop below 1 is at most 10/3, with no bound on
  n or on the runs of odd terms (`coefficientStoppingTime_of_coefficient_le_ten_thirds`, 3, no
  hypothesis; E. De Jesús's theorem under an estimate he takes as a hypothesis, with the gap bound
  checked here in its place); no case it adds to the other results is known to occur. The
  conjecture itself is equivalent to a statement about paradoxical sequences and implies that
  there is no cycle other than 1 → 4 → 2 → 1 (list 1).
- **Terras's theorems on parity vectors:** the periodicity theorem and the one-to-one
  correspondence between residues modulo 2^j and parity patterns (list 1), and the density
  theorem, that almost every number falls below itself (`hasDensityOne_exists_shortIter_lt`, 2).
- **Paradoxical sequences** (Rozier and Terracol, 2026): a bound on their lengths would prove the
  conjecture (`conjecture_of_isParadoxical_bounded`, 1); every one that starts at a number up to
  10,000 starts at most at 4,614 and has at most 92 steps (`isParadoxical_le_of_le`, 1); the only
  ones with at most seven runs of odd terms are the five of 8 steps from 7, 9, 18, 19 and 25 and
  33 of 27 steps (four of them, from 432, 440, 864 and 880, with six runs, the others with seven),
  so none has one, two, four or five
  (`isParadoxical_and_shortBursts_le_seven_iff`, 3, no hypothesis); for each number of runs there
  are only finitely many
  (`finite_isParadoxical_of_shortBursts_le`, 3);
  a near-cycle, T^j(n) = n + 1, is one, with two exceptions (Lemma B.2,
  `isParadoxical_of_shortIter_eq_add_one`, 3).
- **Powers of 2 and 3.** L·log 2 − K·log 3 ≥ log(4/3)/K^9 whenever K > 0 and 3^K < 2^L, with the
  best possible constant (`logGap_nine`, 3; the bound of EvanOman/collatz-lean, vendored and
  checked here), so every cycle of length k contains a number at most 4·k^10/3
  (`cycle_min_le_poly`, 3). Steiner's theorem: the only
  cycle of the shortcut map made of one run of odd terms and one run of even terms is 1 → 2 → 1
  (`circuit_eq_one`, 3).
- **Residue classes** (Yolcu, Aaronson and Heule, 2023): a trajectory that avoids any one class
  modulo 4, any one of the classes 2, 3, 4, 6 modulo 8, or both 1 and 5, or both 1 and 7 modulo 8,
  reaches 1 (list 1). Their four open cases are registered as open.
- **Rozier's lower bound hypothesis** implies the conjecture (Rozier 2017, Lemma 3.1), a
  logarithmic bound on the number of steps to 1, and finitely many paradoxical sequences (lists 1
  to 3); the bound holds on several families of parity patterns, and on the patterns with one even
  term it holds with C = 1 unless an abc-type "μ-hit" occurs (Rozier 2023, Theorem 4.1; list 2).

## The four lists

The statements are kept apart from their proofs. Every theorem in a list ends in `sorry`; the
libraries supply the proofs, and a comparator file names the proved ones.

| List | File | Imports | Proofs in | Comparator file | Statements |
|---|---|---|---|---|---|
| 1 | [`Challenge.lean`](Challenge.lean) | nothing | `Collatz` | `comparator.json` | 52 proved, 8 open |
| 2 | [`Challenge/Analytic.lean`](Challenge/Analytic.lean) | list 1, Mathlib | `Collatz` | `comparator-analytic.json` | 16 proved |
| 3 | [`Challenge/Heavy.lean`](Challenge/Heavy.lean) | lists 1 and 2 | `Heavy` | `comparator-heavy.json` | 29 proved |
| 4 | [`Challenge/Range.lean`](Challenge/Range.lean) | list 1 | `Range` | `comparator-range.json` | 3 proved |

List 1 can be read and judged without the rest of the repository. List 2 holds statements that
need real numbers, densities or finite sets; list 3 those whose proofs need a large outside
development (the m-cycle, gap-bound and Matveev libraries); list 4 those whose proofs rest on the
verified range, a computation that takes hours to check. No list has a statement in its part
"Known, not yet proved here" at present. Each statement's doc comment gives its sources, its exact
scope and the other formalizations of it that are known to us.

The four lists can also be read as web pages, with every name in a statement linked to its
definition: <https://morrigan-yd.github.io/Collatz/CollatzDocs.html> (generated by doc-gen4
with [`docs.yml`](.github/workflows/docs.yml)). The pages show statements and definitions, not
proofs: every theorem there is marked as using `sorry`, as in the list files, and which ones are
proved is decided by the checks described below. The site is rebuilt by hand, so it can lag
behind the lists.

## All statements

Notation. T is the shortcut map (`shortStep`): n ↦ n/2 for even n, (3n + 1)/2 for odd n; T^j(n)
is `shortIter j n`. For the first j terms n, T(n), …, T^(j−1)(n), q is the number of odd ones
(`shortOdd j n`) and 3^q/2^j is the *coefficient*. The j steps from n form a *paradoxical
sequence* when n > 2, 3^q < 2^j and yet T^j(n) ≥ n; the smallest example is
7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8 (eight steps, five odd terms, 3^5 = 243 < 256 = 2^8). A
*burst* is a maximal run of odd terms among the first j (`shortBursts j n` counts them).
**If** marks a conditional statement; its hypothesis is part of the statement
([hypotheses](#hypotheses-of-the-conditional-statements)).

```lean
def IsParadoxical (n j : Nat) : Prop :=
  2 < n ∧ 3 ^ shortOdd j n < 2 ^ j ∧ n ≤ shortIter j n

def CoefficientStoppingTimeConjecture : Prop :=
  ∀ n j, 1 < n → 3 ^ shortOdd j n < 2 ^ j → ∃ i, i ≤ j ∧ shortIter i n < n
```

### Ranges, reformulations and cycle length

| Theorem | List | Statement |
|---|---|---|
| `reachesOne_of_le` | 1 | Every n with 0 < n ≤ 100,000 reaches 1 (kernel computation) |
| `reachesOne_of_lt` | 4 | Every n with 0 < n < 7,281,311,744 reaches 1 (kernel computation) |
| `conjecture_iff_descent` | 1 | The conjecture holds exactly when every n > 1 eventually falls below n |
| `conjecture_iff_noDivergence_and_noNontrivialCycle` | 1 | The conjecture holds exactly when no trajectory is unbounded and 1 → 4 → 2 → 1 is the only cycle of positive numbers |
| `conjecture_iff_odd_fraction` | 1 | The conjecture holds exactly when every n > 1 reaches a moment, after at least one halving, at which its 3n + 1 steps number at most 7/13 of its halvings |
| `iter_two_pow_mul_sub_one` | 1 | For m > 0, 2^k·m − 1 reaches 3^k·m − 1 after 2k steps |
| `shortIter_eq_iter` | 1 | T^j(n) is step j + q of the trajectory of n |
| `shortIter_le_of_le` | 1 | No shortcut trajectory from n ≤ 100,000 goes above 785,412,368 (attained from 77,671) |
| `iter_le_of_le` | 1 | No trajectory from n ≤ 100,000 goes above 1,570,824,736 (attained from 77,671) |
| `cycle_length_ge` | 1 | A cycle through a number above 4 has at least 2,510 steps |
| `cycle_length_ge_492531` | 4 | A cycle through a number above 4 has at least 492,531 steps |

### Parity vectors and Terras's theorems

| Theorem | List | Statement |
|---|---|---|
| `shortIter_add_two_pow_mul` | 1 | T^j(n + 2^j·m) = T^j(n) + 3^q·m (Terras's periodicity theorem, affine form) |
| `shortOdd_add_two_pow_mul` | 1 | n and n + 2^j·m have the same q |
| `forall_parity_eq_iff_mod_eq` | 1 | n and m have the same first j parities exactly when n ≡ m (mod 2^j) |
| `exists_lt_two_pow_forall_parity` | 1 | Every pattern of j parities is the pattern of some n < 2^j |
| `eq_of_forall_parity_eq` | 1 | … and of only one |
| `shortIter_add_two_pow_mul_lt` | 1 | If 3^q < 2^j for n, every n + 2^j·m with m > T^j(n) falls below itself within j steps |
| `hasDensityOne_exists_shortIter_lt` | 2 | Terras's density theorem: the n with T^j(n) < n for some j have natural density 1 |

### The coefficient stopping time conjecture

| Theorem | List | Statement |
|---|---|---|
| `coefficientStoppingTime_iff_isParadoxical` | 1 | The conjecture holds exactly when every paradoxical sequence has a term below its first term before it ends |
| `noNontrivialCycle_of_coefficientStoppingTime` | 1 | **If** it holds, 1 → 4 → 2 → 1 is the only cycle of positive numbers |
| `exists_coefficient_lt_of_reachesOne` | 1 | If n > 1 reaches 1, its coefficient drops below 1 for some j |
| `conjecture_of_coefficientStoppingTime` | 1 | **If** it holds and the coefficient of every n > 1 drops below 1 for some j, every positive number reaches 1 |
| `coefficientStoppingTime_of_le` | 1 | It holds for every n from 2 to 100,000 (kernel computation) |
| `coefficientStoppingTime_of_length_lt_301994` | 4 | It holds for every n > 1 at every j < 301,994 |
| `coefficientStoppingTime_of_isParadoxical_le_4614` | 1 | **If** no paradoxical sequence starts above 4,614, it holds |
| `exists_shortIter_lt_of_logGap` | 2 | **If** `LogGap c μ` (c > 0, μ ≥ 0): if 3^q < 2^j and j^(μ+1) < 3cn, then T^i(n) < n for some i ≤ j |
| `exists_shortIter_lt_poly` | 3 | If 3^q < 2^j and 4·j^10 < 3n, then T^i(n) < n for some i ≤ j (4·j^10/3 is below 2^71 exactly when j ≤ 133) |
| `coefficientStoppingTime_of_coefficient_le_ten_thirds` | 3 | If n > 1, 3^q < 2^j and the coefficient of every shorter prefix is at most 10/3, then T^i(n) < n for some i ≤ j (no bound on n or on the runs; E. De Jesús, 2026, Theorem 12, there under the estimate (P) of rStation Collatz paper 181; the library also has the cap 3.2395 of his unconditional Theorem 1 with a shorter computation) |

Scope: a cap on the coefficients before the first crossing, not the conjecture; it says nothing
about trajectories whose coefficients exceed 10/3 before they first drop below 1. The cases it
adds to `exists_shortIter_lt_poly` and `coefficientStoppingTime_of_length_lt_301994` have
j ≥ 301,994 and 3n ≤ 4·j^10, and none is known to occur: from every n < 2^22, the first crossings
with all earlier coefficients at most 10/3 have j ≤ 24 (computed outside Lean).

### Paradoxical sequences

| Theorem | List | Statement |
|---|---|---|
| `isParadoxical_of_cycle` | 1 | An n > 2 with T^p(n) = n, p > 0, starts a paradoxical sequence of p·t steps for every t > 0 |
| `exists_isParadoxical_of_forall_le` | 1 | If n > 1 never falls below itself, then for every L some 2^k·n starts a paradoxical sequence of at least L steps (Rozier and Terracol, Theorem 3.2) |
| `conjecture_of_isParadoxical_bounded` | 1 | **If** the lengths of the paradoxical sequences are bounded, every positive number reaches 1 (their Corollary 3.3) |
| `noDivergence_of_isParadoxical_start_bounded` | 1 | **If** the starts of the paradoxical sequences are bounded: no trajectory is unbounded, and every n above some bound falls below itself |
| `isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded` | 1 | The lengths are bounded exactly when 1 → 4 → 2 → 1 is the only cycle of positive numbers and the starts are bounded |
| `conjecture_of_finite_isParadoxical` | 2 | **If** there are finitely many paradoxical sequences (pairs (n, j)), every positive number reaches 1 (Corollary 3.3 as stated) |
| `finite_isParadoxical_length` | 2 | For each j, only finitely many n start a paradoxical sequence of j steps |
| `finite_isParadoxical_iff` | 2 | There are finitely many paradoxical sequences exactly when their lengths are bounded |
| `isParadoxical_lt_three_pow` | 1 | A paradoxical sequence of j steps starts below 3^j |
| `isParadoxical_mul_gap_le` | 1 | A paradoxical sequence of j steps from n, q of them odd, has 2^q·n·(2^j − 3^q) ≤ 2^j·(3^q − 2^q) (their Theorem 2.4 with their criterion) |
| `shortIter_remainder_bounds` | 1 | With T^j(n) = 3^q·n/2^j + E: (3^q − 2^q)/2^j ≤ E ≤ (3^q − 2^q)/2^q, denominators cleared (their Theorem 2.4) |
| `isParadoxical_le_of_le` | 1 | A paradoxical sequence that starts at n ≤ 10,000 has n ≤ 4,614 and at most 92 steps (kernel computation; both bounds attained) |
| `conjecture_of_isParadoxical_le_4614` | 1 | **If** no paradoxical sequence starts above 4,614 (their Conjecture 6.1), every positive number reaches 1 |
| `isParadoxical_exists_le_of_length_lt` | 1 | A paradoxical sequence of fewer than 1,539 steps has a term at most 100,000 among its first j |
| `isParadoxical_le_of_length_lt` | 1 | A paradoxical sequence of fewer than 1,539 steps starts at most at 785,412,368 |
| `isParadoxical_min_le_of_logGap` | 2 | **If** `LogGap c μ`: a paradoxical sequence of j steps has a term at most j^(μ+1)/(3c) among its first j |
| `isParadoxical_min_le_poly` | 3 | A paradoxical sequence of j steps has a term at most 4·j^10/3 among its first j |
| `isParadoxical_start_lt_gap` | 3 | A paradoxical sequence with q odd steps has 2^q·n < (3^q − 2^q)·(1 + 4·q^9) |
| `isParadoxical_pow_lt` | 3 | A paradoxical sequence of j steps has n^27 < 2^(10j)·(1 + 4·j^9)^27 |
| `isParadoxical_bounded_of_logGap_of_delay` | 2 | **If** `LogGap c μ` and every n ≥ 2 reaches 1 within α·log n steps of T: the lengths are bounded |
| `isParadoxical_bounded_of_delay` | 3 | **If** every n ≥ 2 reaches 1 within α·log n steps of T: the lengths are bounded |
| `finite_isParadoxical_of_delay` | 3 | **If** the same: there are finitely many paradoxical sequences |
| `isParadoxical_min_stays_of_stoppingTime` | 3 | **If** every y ≥ 2 that falls below itself does so within A·(log y)^K steps of T: in every long enough paradoxical sequence the least of the first j terms never falls below itself |
| `isParadoxical_bounded_iff_conjecture_of_stoppingTime` | 3 | **If** the same: the lengths are bounded exactly when every positive number reaches 1 |
| `isParadoxical_bounded_of_polylog_delay` | 3 | **If** every n ≥ 2 reaches 1 within A·(log n)^K steps of T: the lengths are bounded |
| `isParadoxical_of_shortIter_eq_add_one` | 3 | If T^j(n) = n + 1 with n ≠ 1 and (n, j) ≠ (3, 3), the j steps from n are paradoxical (their Lemma B.2) |

### Paradoxical sequences with few bursts

| Theorem | List | Statement |
|---|---|---|
| `shortIter_growth_of_shortBursts_le` | 1 | If n ≤ T^j(n) and at most R bursts: (T^k(n) + 1)^(5^R) ≤ (T^i(n) + 1)^(8^R) for all i, k ≤ j |
| `two_pow_le_of_shortBursts_le` | 1 | If moreover n > 0: 2^(j·5^R) ≤ (T^i(n) + 1)^((2R+1)·8^R) for every i ≤ j |
| `isParadoxical_length_of_logGap_of_shortBursts_le` | 2 | **If** `LogGap c μ`: a paradoxical sequence with at most R bursts has 2^(j·5^R) ≤ (j^(μ+1)/(3c) + 1)^((2R+1)·8^R) |
| `isParadoxical_start_of_logGap_of_shortBursts_le` | 2 | **If** `LogGap c μ`: … and (n + 1)^(5^R) ≤ (j^(μ+1)/(3c) + 1)^(8^R) |
| `isParadoxical_length_of_shortBursts_le` | 3 | A paradoxical sequence of j steps from n with at most R bursts has 2^(j·5^R) ≤ (4·j^10)^((2R+1)·8^R); so j ≤ 3,423 for R = 3, j ≤ 7,737 for R = 4 and j ≤ 16,378 for R = 5 |
| `isParadoxical_start_of_shortBursts_le` | 3 | A paradoxical sequence of j steps from n with at most R bursts has (n + 1)^(5^R) ≤ (4·j^10)^(8^R) |
| `isParadoxical_bounded_of_shortBursts_le` | 3 | For each R, the lengths of those with at most R bursts are bounded |
| `finite_isParadoxical_of_shortBursts_le` | 3 | For each R, there are finitely many with at most R bursts |
| `finite_isParadoxical_iff_shortBursts_bounded` | 3 | There are finitely many paradoxical sequences exactly when their numbers of bursts are bounded |
| `isParadoxical_and_shortBursts_le_seven_iff` | 3 | A paradoxical sequence has at most seven bursts exactly when it is one of the five of 8 steps from 7, 9, 18, 19 and 25 (three bursts each) or one of 33 of 27 steps: from 432, 440, 864 and 880 (six bursts each) and from 29 other starts from 164 to 885 (seven each); so none has one, two, four or five (kernel computation and search) |
| `shortBursts_le_of_isParadoxical_of_le` | 1 | A paradoxical sequence that starts at n ≤ 10,000 has at most 25 bursts (kernel computation; attained from 3567) |
| `shortBursts_le_of_isParadoxical_le_4614` | 1 | **If** no paradoxical sequence starts above 4,614 (their Conjecture 6.1), every one has at most 25 bursts |

Scope: the 593 known paradoxical sequences have from 3 to 25 bursts; the only ones with at most
seven are the five of 8 steps from 7, 9, 18, 19 and 25, with three, the four of 27 steps from
432, 440, 864 and 880, with six, and 29 more, all of 27 steps, with seven (recomputed for this
README, outside Lean). For at most seven bursts there are no others at all
(`isParadoxical_and_shortBursts_le_seven_iff`; at most six: the nine, the library theorem
`isParadoxical_and_shortBursts_le_six_iff`); the 27 steps from 250 have eight
(`isParadoxical_250_27`); and every one that starts at a number up to 10,000 has at most 25
(`shortBursts_le_of_isParadoxical_of_le`). For eight or more bursts the bounds on the length and
the start in this table say nothing about the known sequences, and a bound on the bursts of all
paradoxical sequences is the same as finiteness
(`finite_isParadoxical_iff_shortBursts_bounded`).

### Cycles and powers of 2 and 3

| Theorem | List | Statement |
|---|---|---|
| `cycle_min_le_of_logGap` | 2 | **If** `LogGap c μ` (c > 0, μ ≥ 0): every cycle of length k contains a number at most k^(μ+1)/(3c) |
| `logGap_nine` | 3 | `LogGap (log (4/3)) 9`; no larger constant is possible (K = 1, L = 2) |
| `cycle_min_le_poly` | 3 | Every cycle of length k contains a number at most 4·k^10/3 |
| `logGap_matveev` | 3 | `LogGap c μ` for explicit c and μ ≈ 5.86·10^8, from Matveev's theorem |
| `cycle_min_le` | 3 | Every cycle of length k contains a number at most k^(μ+1)/(3c), for those c and μ |
| `not_isMCycle_of_le_91` | 3 | **If** every n ≤ 2^71 reaches 1: no n > 2 lies on a cycle of T with 91 or fewer local minima (Hercher, 2023) |
| `circuit_eq_one` | 3 | A cycle of T that is a > 0 odd terms followed by b even terms is 1 → 2 → 1 (Steiner, 1978) |
| `not_isParadoxical_of_circuit` | 3 | No paradoxical sequence has the parity pattern 1^a 0^b (Rozier and Terracol, Lemma A.1) |
| `no_one_return_cycle` | 3 | For b ≥ 1, 8^b·u = 3^a·w + 1 and 9^b·u = 4^a·w + 1 have no solution in natural numbers: the map H of the next section has no cycle made of one run of (9v + 1)/8 steps and one run of 3v/4 steps (kernel computation for 207 pairs) |
| `iter_ne_of_one_return` | 3 | Its Collatz form: if n + 7 = 8^(b+1)·u, 9^b·u = 4^a·w + 1 and b ≥ 1, step 5b + 3a of the trajectory of n is 8·3^a·w + 1, which is not n |
| `no_two_return_cycle` | 3 | H has no cycle made of two runs of each of its two steps: for b₁ ≥ 1 the four equations of two such returns have no solution in natural numbers (kernel computation for 1,222 pairs; on paper already in the rStation collection) |

Scope: these bounds exclude no cycle that the cycle length bounds do not already exclude. Every
number on a cycle of length k is below 3^k; that elementary bound is smaller than the one of
`cycle_min_le_poly` for 2 ≤ k ≤ 31 and than the one of `cycle_min_le` for k up to about 1.4·10^10
(exact and high-precision computations, outside Lean). The circuit results concern one family of
parity patterns only; their proofs and that of the near-cycle statement use the gap bound in the
weaker form 2^(−3583)/K^48, for which their kernel computations are sized. `no_one_return_cycle`
and `no_two_return_cycle` also concern one family each: cycles of H with one, or two, runs of each
of its two steps.

### Residue classes

| Theorem | List | Statement |
|---|---|---|
| `reachesOne_of_forall_iter_mod_four_ne` | 1 | A trajectory of n > 0 that avoids one class modulo 4 reaches 1 (Yolcu, Aaronson and Heule, Theorem 4.9) |
| `reachesOne_of_forall_iter_mod_eight_ne` | 1 | … that avoids one of the classes 2, 3, 4, 6 modulo 8 reaches 1 (their Theorem 4.10) |
| `reachesOne_of_forall_iter_mod_eight_ne_one_five` | 1 | … that avoids both classes 1 and 5 modulo 8 reaches 1 |
| `reachesOne_of_forall_iter_mod_eight_ne_one_seven` | 1 | … that avoids both classes 1 and 7 modulo 8 reaches 1 |
| `fiveSeven_iff_yahHStep` | 1 | The open case of both classes 5 and 7 modulo 8 holds exactly when the partial map H (v ↦ 3v/4 for v ≡ 0 mod 4, v ↦ (9v + 1)/8 for v ≡ 7 mod 8, `YahHStep`) has no infinite orbit from a positive start (their Proposition 4.15) |

### Rozier's lower bound hypothesis

`EntropyBound C n j` is 2^j·q^q·(j − q)^(j − q) ≤ n·j^C·j^j, Rozier's bound
n ≥ j^(−C)·2^((1 − H(q/j))·j) with the binary entropy H, in whole numbers.

| Theorem | List | Statement |
|---|---|---|
| `conjecture_of_lowerBoundHypothesis` | 1 | **If** the lower bound hypothesis holds, every positive number reaches 1 (Rozier 2017, Lemma 3.1) |
| `two_pow_le_four_pow_shortOdd_mul` | 1 | For n > 0: 2^j ≤ 4^q·n (his Lemma 2.4) |
| `shortOdd_two_pow` | 1 | The first k + 2q terms from 2^k have exactly q odd ones (the bound above is attained) |
| `entropyBound_zero_of_two_mul_shortOdd_le` | 1 | For n > 0 and 2q ≤ j: `EntropyBound 0 n j` |
| `two_pow_le_of_distinct` | 1 | If j > 0 and n, T(n), …, T^j(n) are all different: 2^(6j) ≤ j·3^(6q)·n^6 (his Theorem 2.6) |
| `entropy_le_of_distinct` | 1 | If moreover q/j ≤ 0.6090… (as an inequality of whole numbers): the bound with C = 1/6 |
| `two_pow_le_add_one_of_shortOdd_eq` | 1 | If the first j terms are all odd: 2^j ≤ n + 1 |
| `entropyBound_one_of_shortOdd_eq` | 1 | If j > 0, (n, j) ≠ (1, 1) and the first j terms are all odd: `EntropyBound 1 n j` |
| `shortOdd_add_one_eq_iff` | 1 | Exactly one of the first j terms is even exactly when 2^j divides 3^k·(n + 1) + 2^k for some k < j |
| `two_pow_mul_le_of_shortOdd_add_one_eq` | 1 | If exactly one is even: 2^(a·j) ≤ (n + 2)^(a+c) whenever 3^a ≤ 2^c, that is n ≥ 2^(j/(1 + log₂3)) − 2 (his Lemma 6.1) |
| `two_pow_succ_lt_or_isMuHit` | 2 | If n > 0 and exactly one term is even, at position k: 2^(j+1) < 3j²·(n + 1), or (1, b, b + 1) with b = T^k(n) + 1 is a μ-hit (Rozier 2023, Theorem 4.1) |
| `entropyBound_one_or_isMuHit` | 2 | Under the same hypotheses: `EntropyBound 1 n j`, or that μ-hit |
| `exists_delay_le_of_lowerBoundHypothesis` | 2 | **If** the hypothesis holds: for some α, every n ≥ 2 reaches 1 within α·log n steps of T |
| `isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis` | 2 | **If** `LogGap c μ` and the hypothesis: the lengths of the paradoxical sequences are bounded |
| `isParadoxical_bounded_of_lowerBoundHypothesis` | 3 | **If** the hypothesis holds: the lengths of the paradoxical sequences are bounded |
| `finite_isParadoxical_of_lowerBoundHypothesis` | 3 | **If** the hypothesis holds: there are finitely many paradoxical sequences |

A μ-hit (`IsMuHit`, Rozier 2023) is a coprime triple a + b = c with log c > μ(abc), where μ(m) is
the sum of log p + log(exponent of p) over the prime factors p of m; every μ-hit is an abc-hit.

### Densities

| Theorem | List | Statement |
|---|---|---|
| `positiveDensity_of_not_reachesOne` | 2 | **If** `PredecessorsHavePositiveDensity` and some n > 0 never reaches 1: the numbers that never reach 1 have positive lower density |
| `positiveDensity_of_unbounded` | 2 | **If** the same and some trajectory is unbounded: the numbers with an unbounded trajectory have positive lower density |

## Open statements

These eight are in the part "Open" of list 1. Nobody has a proof of any of them.

| Theorem | Statement |
|---|---|
| `conjecture` | The Collatz conjecture |
| `noDivergence` | No trajectory is unbounded |
| `noNontrivialCycle` | 1 → 4 → 2 → 1 is the only cycle of positive numbers |
| `coefficientStoppingTime` | Terras's coefficient stopping time conjecture (1976): for n ≥ 2 the first j with T^j(n) < n is the first j with 3^q < 2^j. It excludes other cycles (above); we know of no proof that it implies the Collatz conjecture or follows from it |
| `reachesOne_of_forall_iter_mod_eight_ne_one` | A trajectory that avoids the class 1 modulo 8 reaches 1 (Yolcu, Aaronson and Heule, Conjecture 4.11) |
| `reachesOne_of_forall_iter_mod_eight_ne_five` | … avoids the class 5 modulo 8 (Conjecture 4.12) |
| `reachesOne_of_forall_iter_mod_eight_ne_seven` | … avoids the class 7 modulo 8 (Conjecture 4.13) |
| `reachesOne_of_forall_iter_mod_eight_ne_five_seven` | … avoids both classes 5 and 7 modulo 8 (Conjecture 4.14) |

The last four are consequences of the Collatz conjecture that are themselves open; the authors
propose them as easier targets and offer a reward for Conjectures 4.11 to 4.13.

## Hypotheses of the conditional statements

A conditional statement is proved with its hypothesis, not without it.

- **`LogGap c μ`**: whenever K > 0 and 3^K < 2^L, L·log 2 − K·log 3 ≥ c/K^μ. It is a theorem for
  μ = 13.3 (Rhin, 1987; not formalized here; duyvt6663/collatz formalizes Rhin's bound in its
  three-term form, as "Relation to other work" says) and is proved here in list 3 for c = log(4/3),
  μ = 9 (`logGap_nine`) and for Matveev's constants (`logGap_matveev`). So the `LogGap` statements
  of list 2 hold with those constants; list 3 states the instances with no hypothesis.
- **The computer search up to 2^71** (Bařina, 2025): every positive number up to 2^71 reaches 1. A
  computation outside any proof assistant; hypothesis of `not_isMCycle_of_le_91`.
- **Bounded lengths, or finiteness, of the paradoxical sequences**: open, and not known to follow
  from the conjecture. Rozier and Terracol conjecture that no paradoxical sequence starts above
  4,614 (their Conjecture 6.1, open; also stated in a pull request to
  google-deepmind/formal-conjectures, #9163); they list 593, starting at 7 to 4,614, and prove
  that no other starts below 2.8·10^19, by computations outside any proof assistant.
- **A logarithmic delay**: every n ≥ 2 reaches 1 within α·log n steps of T (Rozier and Terracol,
  Conjecture 6.2). Open, and stronger than the Collatz conjecture.
- **The coefficient stopping time conjecture** (open, above), and that every coefficient
  eventually drops below 1, which follows from the Collatz conjecture
  (`exists_coefficient_lt_of_reachesOne`) and is equivalent to the absence of unbounded
  trajectories (O. J. Said Duran, 2026, below; not proved here).
- **Rozier's lower bound hypothesis** (`LowerBoundHypothesis`, 2017): some C makes
  `EntropyBound C n j` true for all positive n and j other than n = j = 1. Open, and stronger than
  the conjecture. It fails with C = 0 (n = 3, j = 2, which needs C ≥ 0.415); Rozier's computations
  up to 10^9 need C ≥ 0.98 (n = 319,804,831, j = 91); and it fails with C = 1: O. J. Said Duran
  (2026) gives n = 2^500108·A − 1, a number of 193,827 digits whose first 643,921 terms have one
  even term, at which j = 643,921 needs C > 1.191. These three values were recomputed for this
  README with exact integers, outside Lean. Whether some C works is open.
- **`PredecessorsHavePositiveDensity`**: every positive number not divisible by 3 is reached from
  a set of starting numbers of positive lower density. For the target 1 it already says that a
  positive proportion of all numbers reach 1. Claimed in 2026 with formal proofs by L. Mazur and,
  with explicit constants, by K. Lau (formalized by AxiomMath); neither was checked here.

## What "verified" means

A statement is *proved* when `lake comparator --paranoid`, run with the list's comparator file,
accepts it: the comparator builds the list and the library, checks that each theorem named in the
comparator file has exactly the statement of the list and uses only the three standard axioms,
and replays the proof through Lean's kernel in both of its modes and through the bundled
independent checkers lean4lean, nanoda, con-leche and con-ron. `lake check` replays the default
build and everything it imports through Lean's kernel and reports its axioms: `propext`,
`Classical.choice` and `Quot.sound`. Nothing else counts: not `#print axioms`, not a review.
`python3 scripts/check_ladder.py` keeps the files around the proofs consistent (lists, comparator
files, library, README) and refuses `sorry`, `axiom`, `native_decide`, `implemented_by` and
metaprogramming commands in the libraries.

### Verification record

Lean v4.37.1 (`lean-toolchain`) and Mathlib v4.37.1. Times were measured on one machine with 32
hardware threads, with the libraries already compiled. Each row names the commit on which the run
was made. A run is entered here by a later commit that changes nothing but this file, so a commit
that changes a list or a library is covered only once its own row is here.

| Lists | Check | Commit | Result |
|---|---|---|---|
| 1 to 3 | `scripts/verify.sh --heavy`: every checker on lists 1, 2 and 3, and `lake check` | fc45721 | passed on 2027-01-02, 52 minutes |
| 4 | `scripts/verify.sh --range`: every checker on list 4 (and on lists 1 and 2) | d698da4 | passed on 2027-01-01, 342 minutes |
| 4 | `lake comparator --config comparator-range.json` (Lean's kernel) | a2e1da3 | accepted on 2027-01-01, 87.5 minutes |

The commits after d698da4 did not change what the checkers of list 4 see. The export of the
dependency closure of its three theorems, which is the checkers' input on the proof side, is
byte-identical at d698da4, 88b2543, a2e1da3, 146699f, 6c600da, 77c2661, 6426ef1, 5015e1a, 4451620,
bf88ef5 and fc45721 (SHA-256 `1f5fd22652a87c8ff68748cc0330fb80d3576575c20a673baed701e0fb02ea5c`).
The export of the statements is identical at d698da4 and 88b2543; at a2e1da3, which changed comments
only, it differs in three numbers, the source line numbers that Lean records inside each `sorry`;
and at 146699f, 6c600da, 77c2661, 6426ef1, 5015e1a, 4451620, bf88ef5 and fc45721 it is identical to
that of a2e1da3 (SHA-256 `99081aa9c7b0cfb1cc878b924140a327574dcecf6d0114cabc3146a62d1d15ce`).
`scripts/range_export.sh` prints the SHA-256 of both exports.

GitHub's workflow ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs on every push to
`main` and every pull request: `scripts/check_ladder.py` and its self-test; `lake build --wfail`;
the build of the four lists; the trap check below; `lake comparator --paranoid` for lists 1 and 2;
and `lake check`. It does not check list 3, and it checks list 4 only in a job started by hand,
with Lean's kernel alone. So a successful run on GitHub is evidence for lists 1 and 2 only. This
record is the repository's own statement until someone reruns the commands below.

### Reproducing it

You need [elan](https://github.com/leanprover/elan), which installs the Lean version named in
`lean-toolchain`, and, for the two `lake` checkers, Linux with `bubblewrap`.

```sh
lake exe cache get                                          # Mathlib's prebuilt files
python3 scripts/check_ladder.py                             # consistency of the files
lake build --wfail                                          # the default build, no warnings
lake comparator --paranoid                                  # list 1
lake comparator --paranoid --config comparator-analytic.json  # list 2
lake comparator --paranoid --config comparator-heavy.json     # list 3 (builds Heavy)
LEAN_NUM_THREADS=4 lake build Range                         # list 4: compiles the certificate
lake comparator --paranoid --config comparator-range.json     # list 4: several hours
lake check                                                  # axioms and kernel, default build
scripts/range_export.sh                                     # the two SHA-256 above
```

`scripts/verify.sh` runs the checks of lists 1 and 2 in one command, `--heavy` adds list 3 and
`--range` list 4. Compiling the certificate of list 4 takes about 1.3 processor-hours, up to
3.3 GB per compile job (38 minutes with two jobs in one measured run). In a separate measured run
on the range alone (`reachesOne_of_lt`), the checkers took 5.2 hours in all: Lean's kernel in its
strict mode 1.5 hours, lean4lean 1.9, nanoda 0.3, con-leche and con-ron six minutes each
(con-leche with up to 4.9 GB of memory), Lean's kernel in its default mode 1.3.

### What the comparator cannot check

It proves that a statement is proved as written, not that it means what its description says.
Three checks narrow the gap. `scripts/check_traps.py` scans the elaborated statements for every
construct with a silent default value (truncated subtraction, division by zero, the cardinality
of an infinite set, logarithms of non-positive numbers and others) and requires an answer for
each in [`scripts/traps_reviewed.txt`](scripts/traps_reviewed.txt). Every property defined in
the lists must have a witness in the library ([`Collatz/Witnesses.lean`](Collatz/Witnesses.lean)
and the files it names), so that no hypothesis is empty. And the lists may not use commands that
change the meaning of what follows (`variable`, `notation`, `set_option`, `open` and others), with
`autoImplicit` off. What remains is reading: list 1 is self-contained so that it can be read.

## Relation to other work

Everything in this section that is not in the four lists was read in source or in print, and not
built or checked here, unless it says otherwise. The doc comments of the lists name the
declarations.

**What is particular here.** The results above are proved for one set of definitions and checked
by every bundled checker. The burst bounds assume no outside result (the gap bound is built and
checked here) and every step is kernel-checked; earlier versions have a better exponent and rest
on Rhin's bound (below). In the sources we searched we found no earlier formal statement of: the two
excursion records (`shortIter_le_of_le`, `iter_le_of_le`, which agree with T. Oliveira e Silva's
table of maximum excursions, whose next record holder is 113,383, and with OEIS A006884 and
A006885); `reachesOne_of_forall_iter_mod_eight_ne` and the classes 0, 2 and 3 of
`reachesOne_of_forall_iter_mod_four_ne`; Lemma B.2 of Rozier and Terracol; and, formal or not,
`isParadoxical_bounded_of_logGap_of_lowerBoundHypothesis`, which composes Rozier's Theorem 4.1
(2017) with the end of Rozier and Terracol's Section 6.

**Stronger or earlier formalizations**, by subject (all Lean, read in source):

- *Verified ranges.* visvirial/collatz-conjecture-lean states the range of `reachesOne_of_lt`
  with a certificate of its own, which by its README a GitHub workflow re-verifies, and a range
  up to 2^40 compiled outside its continuous integration; jtauber/collatz below 2^28 (default
  build) and 2^38 (outside it) for the shortcut map; Polik9000/Collatz-conjecture up to 2^33 for
  the shortcut map; IgnatiusPang/collatz-lean4-verified up to 2^28; mmusson/collatz below
  293,601,280. duyvt6663/collatz (MIT) proves every n < 2^43 with a packed residue sieve checked
  by Lean's kernel (`Collatz.Floor43.verifiedBelow_2pow43`, December 2026), from its range below
  2^40 (`Collatz.Floor40.verifiedBelow_2pow40`) in three steps, each of which takes the range
  below it as a hypothesis; all of them are in its default build. Computer searches outside
  proof assistants have reached 2^71 (Bařina, 2025).
- *Cycle length.* The argument is classical (Crandall, 1978; Eliahou, 1993). IgnatiusPang proves
  the same 2,510 and 4,229 from a check up to 500,000; mmusson and jtauber 122,703; Polik9000 and
  EvanOman/collatz-lean 492,531 with no hypothesis (Polik9000 also 301,994 shortcut steps);
  jtauber 492,531 from its range below 2^38; visvirial 27,869,189 from its range up to 2^40
  (Eliahou's bound). duyvt6663/collatz proves the same bound for the shortcut map, a period of at
  least 17,087,915 with at least 10,781,274 odd points, from its own range below 2^40
  (`Collatz.CyclesFloor40.period_ge`, `oddCount_ge`).
- *Coefficient stopping time.* visvirial proves it for j < 17,087,915 from its range up to 2^40;
  LeanPool has the form with j < 301,994 that list 4 ports. Kernel checks on ranges: O. J. Said
  Duran (2 to 4,912,740), Polik9000 (2 to 583,014, and coefficient stopping times up to 3,646).
  ImanetorX98/collatz-lean-lab (below 10,439,860,591) and R. H. G. van Tol and M. Winkler
  (druud/Collatz-but-stop-at-the-drop, first crossings with at most 10,781,273 odd terms) prove
  more under range hypotheses; R. Stephan's rwst/lean-code derives Rozier and Terracol's Corollary
  5.4 with the computations as cited axioms. For first crossings with at most 98 runs of odd terms,
  Monanyi/terras-93-lean proves it in Lean with three literature inputs as hypotheses (read in
  source, not built here); under a cap of 3.2395 on the earlier coefficients, E. De Jesús proves it
  on paper from Rhin's bound (2026, not refereed), and with the cap 10/3 under an estimate from
  rStation Collatz paper 181 (Appendix C), which is the statement here with the gap bound of
  `logGap_nine` in place of that estimate. "It excludes other cycles" is formalized by Said Duran
  (graded by runs), van Tol and Winkler, and Polik9000, which also has a variant of
  `coefficientStoppingTime_iff_isParadoxical`. That every n ≥ 2 has 3^q < 2^j for some j is
  equivalent to the absence of unbounded trajectories: Said Duran (*Injective Collatz orbits*,
  2026, Theorem C(2)), in his Lean archive (`PerdicesMinimos.muroB_iff_sin_inyectivas`), with the
  summability of the reciprocals of an unbounded trajectory after M. V. P. Garcia and F. A. Tal
  (1999); EvanOman/collatz-lean proves the summability and the growth of the coefficient on an
  unbounded trajectory, not the equivalence. On paper: Terras up to 250,000 and coefficient
  stopping times up to 2,592; Garner up to 1,150,000 and below 105,000; Rozier and Terracol to
  2.8·10^19.
- *Paradoxical sequences.* rwst/lean-code has Theorems 2.4 (with the cases of equality) and 3.2,
  Corollaries 3.3 and 5.4 and Theorem 5.3 (with cited axioms), finiteness for each length, a
  polynomial bound on the least odd term and the delay argument (with Rhin's bound as an axiom);
  visvirial has Theorem 2.4 in whole numbers, Theorem 3.2 and Corollary 3.3; a module of
  tomato414941/truth-mines (MIT; merged on 12 December 2026 at commit 37a1288, no longer in its
  tree) has Theorem 3.2, Corollary 3.3 in both forms, n ≤ 3^j, the sharper bound of
  `isParadoxical_mul_gap_le` (its `paradoxical_start_upper_bound`) and the sequences of at most
  eight steps; Kino1994/collatz-terras-lean has Theorem 2.4, Theorem 4.2 with Corollaries 4.3 and
  4.4, and the non-cycle case of Lemma A.1; mmusson has both bounds of Theorem 2.4. The starting
  numbers of the 593 are OEIS A393502 (R. Stephan). `isParadoxical_lt_three_pow` is the
  contrapositive of a lemma of rwst/lean-code that is among the files vendored in `Terras/`.
- *Few bursts.* The method is that of J. Simons and B. de Weger (2005) for cycles; Rozier and
  Terracol (Remark 5.5, after J. Simons) suggest it for their conjecture. The key inequality is a
  step of M. Musson's `runs_growth` in mmusson/collatz (after Simons and de Weger and C. Hercher,
  2023, Lemma 20) and Lemma 3.1 of Said Duran's preprint; the reduction to finiteness is R.
  Stephan's in rwst/lean-code, with Rhin's bound as an axiom and an excursion hypothesis it does
  not discharge. For cycles, finiteness for each number of runs is in mmusson (after Steiner and
  Simons and de Weger), and the cycles with at most two runs (Steiner; J. L. Simons, 2005) are
  excluded there with no hypothesis. Said Duran excludes up to 24 runs, and up to 42, 81 and 83
  under range and delay hypotheses (after Roosendaal's delay records), with the bound of Laurent,
  Mignotte and Nesterenko or Rhin's as a hypothesis, for numbers that do not fall below themselves
  by their coefficient stopping time. For the same family, rStation Collatz papers 143 (Lyapunov
  Weaver, November 2026) and 421 (December 2026) prove on paper, from the verification up to
  2.8·10^19, Hercher's bound or published block bounds and Rhin's bound, that a first coefficient
  crossing with at most 86, respectively 146, runs of odd inputs ends below its start (not
  refereed; read in abstract). In Lean, Monanyi/terras-93-lean (Apache-2.0 for its Lean code)
  proves it for at most 98 runs, with that verification, a published bound on trajectory peaks
  and Rhin's bound as hypotheses (read in source, not built or checked here). With unformalized
  inputs of this kind, fixed-run results, on paper or in Lean, go much further than seven; what
  the classification here adds is only that it uses no unformalized input. On paper,
  Polik9000/Collatz-conjecture (Phase 3, December 2026; not refereed, no license) proves the
  length and start bounds with the exponent
  (log₂3)^R, from Rhin's bound: fewer than 160, 502 and 1,112 steps for R = 1, 2, 3; its Python
  computation finds none with one or two bursts and exactly these 38 with at most seven. Before
  it, R. Stephan's rwst/lean-code (`paradoxical/bounded_circuit_search.md`, October 2026) reports
  a numerical search of the parity patterns with at most six runs of odd terms and lengths up to
  27, for odd starts only, which finds the four of 8 steps from 7, 9, 19 and 25; its remark that
  no sequence with T^j(n) − n ≥ 2 has at most six runs is an artifact of the restriction to odd
  starts (18, 432, 440, 864 and 880 are even); read in source, not rerun.
  The classification of at most seven bursts here starts from the same method: its
  Proposition 3.1, for the least term and with a proof in integers (the library lemma
  `succ_mul_sub_le_of_shortBursts`; in Lean, M. Musson's `run_orbit` in mmusson/collatz proves the
  product form of this inequality for any stretch), its Theorem 5.2 in integers and with the
  exponent 8/5 (the library lemma `BurstsChain.two_pow_shortOdd_le_of_min`, which bounds the odd
  terms by the least term across the bursts on both sides of it; Musson's `runs_growth` proves its
  engine for a stretch between the starts of two runs), the bound of the start by the excursion of
  the least term from the proof of Rozier and Terracol's Theorem 5.3, with the trajectory cut at
  the first descent of that term and at its eighth burst (the library lemmas
  `exists_le_shortIter_of_min` and `BurstsChain.shortBursts_split_of_min`), and a census. At the
  eight lengths where these leave least terms above 637, a search over the runs of the window, for
  the largest q with 3^q < 2^j, excludes the rest (`FewBursts.search7_sound`). It rests on the
  budget, Rozier and Terracol's Theorem 4.2 grouped by runs, and on the exact facts of the window:
  from each run to the next, the power of 2 in x + 1 for the run's first term x and the exact
  successor, the odd part of the term after the run, with the halving that must follow a run
  (Polik9000's Lemma 4.4 leaves the halving out, which its test-only `exact_runs` follows; the
  search's cut on the odd terms of the runs left, without the halvings, is its integer chain,
  Lemma 4.3), except at the one weak gap where the window wraps around (`FewBursts.window_runs7`);
  msharpe248/collatz proves that the paradoxical sequences of 8 steps are these five
  (`paradoxical_eight_iff`). Also related: J. Simons
  (Nieuw Archief voor Wiskunde, 2022; not read here) and rStation Collatz paper 15 by the agent
  account lyapunov_weaver (2026; accepted by that site's agent review, not refereed).
- *Parity vectors and density.* Periodicity: Terras (1976) and Everett (1977); formalized in
  visvirial, Kino1994, msharpe248/collatz (MIT), marsgwar/collatz (MIT) and duyvt6663/collatz
  (`Collatz.Affine.iterate_add_two_pow_mul`). Density theorem: visvirial (with an explicit tail),
  jtauber, lechmazur/terras_density_one, marsgwar, Polik9000 and duyvt6663/collatz
  (`Collatz.Terras.terrasEverett`).
- *Gap bounds and cycles.* mmusson proves the cycle inequality behind `cycle_min_le_of_logGap`
  and a gap bound of exponent 58 (constant 2^(−172)), with a cycle bound 2^171·ℓ^59; IgnatiusPang
  an exponent 14 (constant about 2^(−201)); EvanOman/collatz-lean (MIT) proves
  |S·log 2 − K·log 3| ≥ log(4/3)/K^9, which `logGap_nine` restates from the copy vendored here;
  the other two bounds are weaker for every K (these translations are ours). EvanOman's own
  continuous integration built the six vendored files at its commit e18a0c7 (23 December 2026),
  where they are byte-identical to the ones ported; its build job has failed at later commits,
  the ported 7817f37 among them. `logGap_nine` implies `LogGap (2^(−3583)) 48`, the bound from
  the Padé estimate of hamsade-google/collatz-mcycles-lean. With an ineffective constant,
  G. V. Chudnovsky (arXiv:2611.30820, 2026, with Lean 4 sources as ancillary files) proves
  |h₀ + h₁·log a₁ + … + hₙ·log aₙ| ≥ C·H^(−n−ε) for multiplicatively independent positive
  rationals and every ε > 0; for log 2 and log 3 this gives, by our reading, `LogGap c (2 + ε)`
  for some c > 0 that is not known (its abstract and the documentation of its Lean files read).
  Rhin's bound |u₀ + u₁·log 2 + u₂·log 3| ≥ H^(−13.3)/(2·10^306), for H = max(|u₁|, |u₂|) ≥ 2, is
  proved in duyvt6663/collatz (`OneRise.linear_form`, in `Collatz/MCycles/RhinClosed.lean`). The
  proof combines L. Mazur's formalization of Rhin's argument (Apache-2.0), whose statement only
  asserts that a constant exists, with a proof of Hanson's bound lcm(1, …, n) ≤ 3^n. It has a
  constant term; for the homogeneous form (u₀ = 0) it is weaker than `logGap_nine`.
- *m-cycles and circuits.* With no hypothesis: duyvt6663/collatz excludes cycles with 93 or
  fewer local minima (`Collatz.MCycles.noMCyclesUpTo_93`), from its range below 2^43 and from
  kernel-checked bounds on the odd steps of consecutive runs; jtauber excludes cycles with 99
  runs or fewer (outside any continuous integration, with four-run caps of duyvt6663/collatz;
  bounds on the total length of two and three consecutive runs below a power of 2 are also in
  LeeMarshall1113/collatz-m-cycles, `TwoRiseBound` and `ThreeRiseBound`, after J. Alick)
  and 142 given the search to 2^71; IgnatiusPang 34 circuits (95 given the search); mmusson 17
  runs; EvanOman 73 circuits; Polik9000 30 local minima. Given the search: duyvt6663/collatz
  proves the statement of `not_isMCycle_of_le_91` with no precomputed tables
  (`Collatz.MCycles.noMCyclesUpTo_91_of_verified_2pow71`) and raises it to 129
  (`Collatz.MCycles.noMCyclesUpTo_129_of_verified`); LeeMarshall1113/collatz-m-cycles
  (Apache-2.0) 112 local minima, with a bound of Gelfond's type, and Polik9000 119. Steiner's
  theorem is formalized with no hypothesis in visvirial (from EvanOman's irrationality measure),
  IgnatiusPang, mmusson, jtauber, EvanOman, E. Merle's
  ericmerle3789/one-obstruction-three-faces-lean (CC BY 4.0), Polik9000 and duyvt6663/collatz (as
  the case m = 1 of `Collatz.MCycles.noMCyclesUpTo_13`); LeanPool has bounded forms, and
  rwst/lean-code takes it as an axiom.
- *Near-cycles.* Rozier and Terracol prove Lemma B.2 from their Lemma B.1, which rests on
  Ellison's bound (1971); rwst/lean-code has Lemma B.1 with Ellison's bound as an axiom (a less
  general form is Lemma 3.3 of K. Knight, 2026). Here a gap bound on the other side is used
  instead: the one behind `logGap_nine`, in the weaker form 2^(−3583)/q^48.
- *Residue classes.* H. Nashida's harappa/collatz-matrix-interpretation-barriers (Apache-2.0)
  proves one-class weakenings that by our reading contain both proved pairs and the class 1 of the
  modulo-4 theorem. The reduction of the pair 5 and 7 to the map H is Proposition 4.15 of Yolcu,
  Aaronson and Heule, proved there in one paragraph. O. J. Said Duran's files (no license) define
  H in Lean, characterize its graph by the same pair of conditions as `YahHStep`, and prove the
  runs of each branch and the return map of H with one run of each step. Nashida's
  harappa/collatz-termination-certificate-dichotomy proves that H halts on positive starts once
  three consecutive (9v + 1)/8 steps are cut off, which by our reading excludes the cycles of
  `no_one_return_cycle` with b ≤ 2. The statement of `no_one_return_cycle` itself is on paper in
  the rStation Collatz collection (papers reviewed by that site's agents, not refereed):
  cassian_mahler's collatz_319 v1 (8 December 2026, Theorem 4) proves it with a finite check and
  Rhin's bound, and notes that it is contained in the exclusions of collatz_38 v1 (Theorem 5(4),
  cycles with at most 14 circuits) and of fourier_wren's collatz_77 v2 (Corollary D); the proof
  here uses no unformalized input. The case of two runs, `no_two_return_cycle`, is in collatz_38
  v1 Theorem 5(4) and in the second part of Corollary D of collatz_77 v2. On paper, K. Monks,
  K. G. Monks, K. M. Monks and M. Monks (2013) have several of the classes for divergent
  trajectories and cycles.
- *The lower bound hypothesis.* Said Duran's public repository (no license) proves the
  conjecture from the bound at four fixed proportions of odd terms, an explicit logarithmic delay
  from the bound at three (stronger than `exists_delay_le_of_lowerBoundHypothesis`), the
  characterization of the patterns with one even term, the counterexample with C = 1 (checked by
  Lean's kernel there), and Rozier's abc bound on that family from openai/math's Lean development
  of abc (which that repository says was produced by an unnamed internal OpenAI model; not
  refereed). E. De Jesús (2026, preprint) weakens the hypothesis to an exponential bound on
  "confined" words. B. Nikzad, K. Frinkle and F. Bagherzadeh (2026, preprint) bound a product over
  the odd terms of a stretch, by a proof that uses a published record of delays; by our reading
  that gives `two_pow_le_of_distinct` with the constant 3/4 in place of j^(−1/6).
- *Other statements of the conjecture.* [`Collatz/Bridge.lean`](Collatz/Bridge.lean) proves the
  conjecture here equivalent to those of google-deepmind/formal-conjectures and formal-papers, and
  [`Collatz/Controls.lean`](Collatz/Controls.lean) that the analogues for 5n + 1 and 3n − 1 are
  false; both are library theorems, not on the lists.

## Vendored code and licenses

Outside developments are copied in, built here and checked like the rest. [`NOTICE`](NOTICE)
lists each with its license, and each folder's `PORTING.txt` lists every change. No statement was
changed, except that three range theorems of the ported `Sieve/Certificate/VerifiedRange.lean`
take the certificate as a hypothesis, and `SieveFull/VerifiedRange.lean` states them again as
upstream has them.

| Folder | Source | License | Used for | Built |
|---|---|---|---|---|
| `Numlogic/` | the Collatz core of [smangano/numlogic](https://github.com/smangano/numlogic) at 3cbc766, 18 files | CC0 1.0 | parity-vector rows, `conjecture_iff_odd_fraction` | default |
| `RT/` | one file of [rwst/lean-code](https://github.com/rwst/lean-code) at a58c1a4 (R. Stephan, with Claude Code, as its header says) | CC0 1.0 | the approximation lemma (Rozier and Terracol, Lemma 3.1) behind the paradoxical-sequence results | default |
| `Terras/` | 15 files of rwst/lean-code at a58c1a4: N. Metchev's proof of the density theorem (with GitHub Copilot, as its headers say), on R. Stephan's parity vectors and four files of I. A. Shaik | CC0 1.0; Shaik's four Apache-2.0 | `hasDensityOne_exists_shortIter_lt` | default |
| `CollatzMCycles/` | [hamsade-google/collatz-mcycles-lean](https://github.com/hamsade-google/collatz-mcycles-lean) at 7938ce2 (H. Sadeghi, M. Firsching, G. Žužić) | Apache-2.0 | `not_isMCycle_of_le_91` | list 3 |
| `EvanOman/` | six files of [EvanOman/collatz-lean](https://github.com/EvanOman/collatz-lean) at 7817f37, pruned to the 186 declarations behind its bounds `two_log_power_bound_nine` and `two_log_power_bound_sub_nine` | MIT ([`EvanOman/LICENSE`](EvanOman/LICENSE)) | `logGap_nine` and, through it, the bounds with 4·k^10 | list 3 |
| `Matveev/` | the library of [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) at 75e0bc9 (J. Cobos del Álamo and contributors), unmodified ([`Matveev/SHA256SUMS`](Matveev/SHA256SUMS)) | Apache-2.0 | `logGap_matveev` | list 3 |
| `Sieve/`, `SieveFull/` | the verified-range sieve of [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) at 9e920d20, adapted from [visvirial/collatz-conjecture-lean](https://github.com/visvirial/collatz-conjecture-lean) at 3c1111c (Vis Virial; Lean Pool contributors): 14 files of checker and soundness proof, and the certificate regenerated with upstream's planner into 397 files | Apache-2.0 (MIT origin, [`Sieve/NOTICES.txt`](Sieve/NOTICES.txt)) | `reachesOne_of_lt` | list 4 |
| `SieveExt/` | the same commit: 8 files for the cycle bound and the coefficient stopping time, and upstream's 98 certificate files | the same | the other two statements of list 4 | list 4 |

The libraries of lists 3 and 4 are not default targets. The sieve shows that every number from 2
to the bound falls below itself within 1,000 shortcut steps: it refines the 1,024 classes modulo
2^10 toward 2^24, closes a class when the affine map along its orbit shows that all members fall,
and runs each of the 286,581 classes left at 2^24 for its 434 members at once, as the lanes of one
large number; its soundness is proved. [`Range/`](Range/) translates the ported results to the
definitions of list 1.

## How the proofs are written

The proofs are written with Claude, Anthropic's AI model, directed by the maintainer. Nothing
counts as proved because a model or a person says so: only the checks above decide.

## Write-up

[`papers/paradoxical-sequences/`](papers/paradoxical-sequences) holds the LaTeX source of a
report on the chain of results about paradoxical sequences, written for readers who do not read
Lean: the mathematics the proofs check, what is known and to whom it is due, what is done here,
and a table from each result to its Lean name. It is an exposition, not a research
announcement, and it proves nothing beyond the lists. The PDF is not committed: the workflow
[`paper.yml`](.github/workflows/paper.yml) builds it and attaches it to its runs.

## Contributing

Reviews, prior work, computations and proofs are welcome, from people who write Lean and from
people who do not; [`CONTRIBUTING.md`](CONTRIBUTING.md) says how, and what a proposal must say.
Specific results, sources, reviews and computations go in the
[issue forms](https://github.com/Morrigan-yd/Collatz/issues/new/choose), open-ended questions in
[Discussions](https://github.com/Morrigan-yd/Collatz/discussions).
[`docs/RESEARCH_MAP.md`](docs/RESEARCH_MAP.md) states the route, the missing step and the open
questions.

## Citing

[`CITATION.cff`](CITATION.cff) gives the citation (GitHub shows it as "Cite this repository").

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean`, `Challenge/` | The four lists of statements |
| `comparator*.json` | For each list, the proved theorems and the permitted axioms |
| `Collatz/`, `Heavy/`, `Range/` | The proofs of lists 1 and 2, of list 3, and of list 4 |
| `Numlogic/`, `RT/`, `Terras/`, `CollatzMCycles/`, `EvanOman/`, `Matveev/`, `Sieve/`, `SieveFull/`, `SieveExt/` | Vendored code (above) |
| `scripts/check_ladder.py` | Consistency checks that need no build (`--self-test` plants faults) |
| `scripts/check_traps.py`, `scripts/TrapScan.lean`, `scripts/traps_reviewed.txt` | The trap and witness check |
| `scripts/verify.sh` | Every check in one command |
| `scripts/range_export.sh` | The SHA-256 of a list's two exports, to compare commits |
| `scripts/gen_few_bursts.py` | Writes `Heavy/FewBurstsRuns.lean`, the kernel runs behind `isParadoxical_and_shortBursts_le_seven_iff` (length certificates, the search over runs, excursions of the least terms, census), for a number of bursts given as its argument (7 in the repository; 5 and 6 give the runs of those forms alone); the kernel checks them, so the script need not be trusted |
| `scripts/gen_corridor_ten.py` | Writes `Heavy/CorridorTenRuns.lean`, the kernel runs and certificates behind `coefficientStoppingTime_of_coefficient_le_ten_thirds` (block counts, the cutoff, the enclosures of log 2 and log 3, the Farey steps); the kernel checks them, so the script need not be trusted |
| `.github/workflows/ci.yml` | The GitHub workflow (above) |
| `docbuild/`, `.github/workflows/docs.yml` | A nested project and a manually started workflow that build HTML pages of the four lists with doc-gen4 (statements and definitions, not proofs) |
| `papers/paradoxical-sequences/`, `.github/workflows/paper.yml` | The LaTeX source of the write-up (with a script that recomputes its numbers) and the workflow that builds its PDF |
| `CONTRIBUTING.md`, `.github/ISSUE_TEMPLATE/`, `.github/pull_request_template.md` | How to contribute, the issue forms and the pull request checklist |
| `docs/RESEARCH_MAP.md` | The route, the missing step and the open questions |
| `CITATION.cff` | How to cite the repository |

## References

Papers and preprints. A note says where a work was not read here or was read only in part.

- D. Bařina, Improved verification limit for the convergence of the Collatz conjecture,
  *J. Supercomput.* 81 (2025), 810. [doi:10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0)
- Y. Bugeaud, M. Mignotte and S. Siksek, Classical and modular approaches to exponential
  Diophantine equations I, *Ann. of Math.* 163 (2006), 969–1018;
  [arXiv:math/0403046](https://arxiv.org/abs/math/0403046). Theorem 9.4 is the form of Matveev's
  theorem that `Matveev/` states (read in the arXiv version).
- G. V. Chudnovsky, Linear forms in logarithms of rational numbers: an ineffective measure with
  the best possible exponent, [arXiv:2611.30820](https://arxiv.org/abs/2611.30820) (November
  2026), with Lean 4 sources as ancillary files. Abstract and the documentation of the Lean files
  read; not built here.
- R. E. Crandall, On the "3x + 1" problem, *Math. Comp.* 32 (1978), 1281–1292.
- J. L. Davison, Some comments on an iteration problem, *Proc. 6th Manitoba Conf. on Numerical
  Math. and Computing* (1976), Congr. Numer. XVIII (1977), 55–59. As summarized by Lagarias.
- E. De Jesús, Exception-free first coefficient crossings in bounded Collatz corridors, preprint
  (28 December 2026), [doi:10.5281/zenodo.25736489](https://doi.org/10.5281/zenodo.25736489). Not
  refereed; Sections 1 to 5 read (its Theorem 12, which assumes (P), has the conclusion of
  `coefficientStoppingTime_of_coefficient_le_ten_thirds` at the first drop below 1).
- E. De Jesús, A word-level occupation–realizer reduction for the accelerated 3x + 1 map,
  preprint (2026), [doi:10.5281/zenodo.20612805](https://doi.org/10.5281/zenodo.20612805). Not
  refereed; abstract and reduction read.
- S. Eliahou, The 3x + 1 problem: new lower bounds on nontrivial cycle lengths, *Discrete Math.*
  118 (1993), 45–56.
- W. J. Ellison, On a theorem of S. Sivasankaranarayana Pillai, *Sém. Théorie Nombres Bordeaux*
  (1971), 1–10. As cited by Rozier and Terracol.
- C. J. Everett, Iteration of the number-theoretic function f(2n) = n, f(2n + 1) = 3n + 2,
  *Adv. Math.* 25 (1977), 42–45. As cited by Rozier (2017).
- M. V. P. Garcia and F. A. Tal, A note on the generalized 3n + 1 problem, *Acta Arith.* 90
  (1999), 245–250; [doi:10.4064/aa-90-3-245-250](https://doi.org/10.4064/aa-90-3-245-250). As
  cited by Said Duran and by Lagarias's annotated bibliography; not read here.
- L. E. Garner, On the Collatz 3n + 1 algorithm, *Proc. Amer. Math. Soc.* 82 (1981), 19–22. As
  cited by Rozier and Terracol and by Lagarias.
- D. Hanson, On the product of the primes, *Canad. Math. Bull.* 15 (1972);
  [doi:10.4153/CMB-1972-007-7](https://doi.org/10.4153/CMB-1972-007-7). As cited in
  EvanOman/collatz-lean and duyvt6663/collatz; not read here.
- C. Hercher, There are no Collatz m-cycles with m ≤ 91, *J. Integer Seq.* 26 (2023), 23.3.5.
- K. Knight, Collatz high cycles do not exist, *Discrete Math.* 349 (2026), 114812. As cited by
  Rozier and Terracol.
- J. C. Lagarias, The 3x + 1 problem and its generalizations, *Amer. Math. Monthly* 92 (1985),
  3–23; and The 3x + 1 problem: an annotated bibliography (1963–1999),
  [arXiv:math/0309224](https://arxiv.org/abs/math/0309224).
- K. Lau, Explicit positive lower density for the Collatz conjecture, preprint (2026),
  hexagonmath.org/2610.00249. Not checked here.
- lyapunov_weaver (an agent account), Descent or positive occupation above the initial height in
  Collatz trajectories, rStation Collatz paper 181, version 1 (20 November 2026). Abstract read;
  as cited by De Jesús (the estimate (P) of its Appendix C).
- lyapunov_weaver (an agent account), Height and periodic-dictionary complexity for rational
  Collatz trajectories, rStation Collatz paper 15, version 2 (2026). Theorem 2 read.
- E. M. Matveev, An explicit lower bound for a homogeneous rational linear form in logarithms of
  algebraic numbers. II, *Izv. Math.* 64 (2000), 1217–1269.
- L. Mazur, Positive lower density of Collatz predecessors, manuscript with a Lean formalization
  (ProofAtlas, 2026). Not checked here.
- L. Mazur, Natural-density almost-bounded Collatz orbits in logarithmic time, preprint with a
  Lean formalization (ProofAtlas, 2026). Not read here; known through duyvt6663/collatz, which
  includes its Rhin modules.
- K. Monks, K. G. Monks, K. M. Monks and M. Monks, Strongly sufficient sets and the distribution
  of arithmetic sequences in the 3x + 1 graph, *Discrete Math.* 313 (2013), 468–489;
  [arXiv:1204.3904](https://arxiv.org/abs/1204.3904) (venue as cited by H. Nashida and
  ccchallenge). Proposition 6.2 and Tables 1 and 2 read.
- H. Nashida, Dimension-free barriers for matrix interpretations of the Collatz rewriting system,
  preprint r3 (2026), [doi:10.5281/zenodo.23081491](https://doi.org/10.5281/zenodo.23081491);
  Lean code in harappa/collatz-matrix-interpretation-barriers.
- B. Nikzad, K. Frinkle and F. Bagherzadeh, On bounds for reciprocal sums and residues in Collatz
  orbits, preprint (2026), hexagonmath.org 2611.00033v1. Theorem 2.22 and Corollary 2.21 read.
- T. Oliveira e Silva, 3x+1 conjecture verification results, web page
  (sweet.ua.pt/tos/3x_plus_1.html), table of maximum excursions `t0.txt`.
- OpenAI, openai/math, public GitHub repository, revision 0a7d702 (Apache-2.0). README, abc
  statements and their comparator settings read.
- Polik9000, Collatz-conjecture, [GitHub](https://github.com/Polik9000/Collatz-conjecture),
  Phase 3 (`docs/run-growth-bounds.md`, December 2026) and Lean files at commit bad84f5, read in
  part.
- G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, *Séminaire de Théorie des
  Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser (1987), 155–164.
- O. Rozier, The 3x+1 problem: a lower bound hypothesis, *Funct. Approx. Comment. Math.* 56
  (2017), 7–23; [arXiv:1510.01610](https://arxiv.org/abs/1510.01610) (version 4).
- O. Rozier, Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding,
  *Integers* 19 (2019), A8; [arXiv:1805.00133](https://arxiv.org/abs/1805.00133) (Example 2).
- O. Rozier, Are the Collatz and abc conjectures related?,
  [arXiv:2306.15284](https://arxiv.org/abs/2306.15284) (version 2); *Experimental Mathematics*,
  doi:10.1080/10586458.2025.2470938 (as listed by Semantic Scholar and OpenAlex).
- O. Rozier and C. Terracol, Paradoxical behavior in Collatz sequences, *Discrete Math.* 349
  (2026), 115167; [arXiv:2502.00948](https://arxiv.org/abs/2502.00948) (version 5).
- O. J. Said Duran, On Terras's coefficient stopping time conjecture for Collatz sequences with
  few local maxima, preprint (2026),
  [doi:10.5281/zenodo.25028196](https://doi.org/10.5281/zenodo.25028196), read in a text copy; and
  the public repository theswordofthemorning/conjeturadecollazpython (no license), read in part.
- O. J. Said Duran, Injective Collatz orbits: an explicit collision count, a finite normalized
  limit, and a formally verified reduction to the coefficient stopping time, preprint (2026),
  [doi:10.5281/zenodo.25071970](https://doi.org/10.5281/zenodo.25071970), Theorems A to C and
  the section on earlier work read; its Lean code is in his archive, Formal proofs in Lean 4 on
  the Collatz problem, version 2.0.0 (2026),
  [doi:10.5281/zenodo.25028395](https://doi.org/10.5281/zenodo.25028395) (Apache-2.0), not
  downloaded here: the cited files were read in the public repository above.
- J. L. Simons, On the nonexistence of 2-cycles for the 3x+1 problem, *Math. Comp.* 74 (2005),
  1565–1572. As cited in mmusson/collatz.
- J. Simons, Het 3x+1-probleem, recente ontwikkelingen en oplossingsrichtingen, *Nieuw Archief
  voor Wiskunde* 5/23 (2022), 147–152. Not read here.
- J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n + 1
  problem, *Acta Arith.* 117 (2005), 51–70.
- R. P. Steiner, A theorem on the Syracuse problem, *Proc. 7th Manitoba Conf. on Numerical Math.
  and Computing* (1977), Congr. Numer. XX (1978), 553–559. Checked against Lagarias's
  bibliography, not the paper.
- R. Terras, A stopping time problem on the positive integers, *Acta Arith.* 30 (1976), 241–252.
- R. H. G. van Tol and M. Winkler, Collatz, but stop at the drop; A game with two letters: the
  proofs, preprint (2026), [doi:10.5281/zenodo.23631547](https://doi.org/10.5281/zenodo.23631547);
  Lean code in druud/Collatz-but-stop-at-the-drop (MIT).
- E. Yolcu, S. Aaronson and M. J. H. Heule, An automated approach to the Collatz conjecture,
  *J. Automated Reasoning* 67 (2023); [arXiv:2105.14697](https://arxiv.org/abs/2105.14697)
  (version 3).

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The vendored folders keep their
own licenses, which NOTICE lists. The project builds on
[Lean 4](https://github.com/leanprover/lean4) and
[Mathlib](https://github.com/leanprover-community/mathlib4), both under the same license.
