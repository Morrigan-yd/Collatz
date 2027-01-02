# Research map

This page says which route the repository follows toward the Collatz conjecture, what of it is
proved, and where it stops. It claims nothing beyond the four lists of statements
([`Challenge.lean`](../Challenge.lean) and the files in [`Challenge/`](../Challenge)); each
theorem is named with its list (1 to 4), and what is on paper or computed outside Lean is marked
as such. Notation and sources are those of the
[README](../README.md): T is the shortcut map, a *paradoxical sequence* is a pair (n, j) with
n > 2, 3^q < 2^j and T^j(n) ≥ n, and a *burst* is a maximal run of odd terms among the first j
terms (`shortBursts j n`).

**Nothing here is a proof of the conjecture.** What would count as progress is described, not
promised, and no plan below is a result.

## The route: paradoxical sequences

The route is that of O. Rozier and C. Terracol (*Paradoxical behavior in Collatz sequences*,
2026). Each step below is a theorem of the lists, checked by `lake comparator --paranoid`.

1. **Finiteness would prove the conjecture.** If there are finitely many paradoxical sequences,
   every positive number reaches 1 (`conjecture_of_finite_isParadoxical`, 2; their Corollary 3.3).
   Finiteness is the same as a bound on their lengths (`finite_isParadoxical_iff`, 2), and a
   bound on the lengths proves the conjecture (`conjecture_of_isParadoxical_bounded`, 1).
2. **Finiteness is a bound on the bursts.** There are finitely many paradoxical sequences exactly
   when some R bounds the number of bursts of every one of them
   (`finite_isParadoxical_iff_shortBursts_bounded`, 3).
3. **Each fixed number of bursts is finite.** For each R there are finitely many paradoxical
   sequences with at most R bursts (`finite_isParadoxical_of_shortBursts_le`, 3), their lengths
   are bounded (`isParadoxical_bounded_of_shortBursts_le`, 3), and the only ones with at most
   seven bursts are the five of 8 steps from 7, 9, 18, 19 and 25, which have three, and 33 of 27
   steps: the four from 432, 440, 864 and 880, which have six, and 29 others, from 164 to 885,
   which have seven. So none has one, two, four or five
   (`isParadoxical_and_shortBursts_le_seven_iff`, 3, a kernel computation and search with no
   hypothesis; the library keeps the statements for at most six bursts, the nine, and for at most
   five as corollaries). The 27 steps from 250 have eight (`isParadoxical_250_27`, a library
   lemma). In the proof, step 4 excludes every length from 65,230 on; below it, one certificate
   per length from the chain inequality and `succ_mul_sub_le_of_shortBursts` excludes the length
   or bounds the least term by 637, except at the eight lengths 65, 149, 233, 317, 401, 485, 550
   and 634. There the runs of odd terms of the window are listed in cyclic order from its least
   term, with the exact passage from each run to the next and the exact integer budget of the
   window: for a run of a odd terms from x, 2^a divides x + 1, and at every gap but the one where
   the window wraps around, x + 1 is 2^a times an odd number and the next run starts at the odd
   part of the term after the run. A depth-first search checked by Lean's kernel (1,528 nodes)
   shows that no list of at most seven runs with a least term above 637 that the chain inequality
   and `succ_mul_sub_le_of_shortBursts` leave satisfies them. The start is then at most a term
   reached within seven bursts from a least term of at most 637, so at most 19,682, and a census
   of the trajectories from 3 to 19,682 finds the 38.
4. **The gap bound and what it gives.** `logGap_nine` (3) proves L·log 2 − K·log 3 ≥
   log(4/3)/K^9 whenever K > 0 and 3^K < 2^L. From it, every paradoxical sequence of j steps has a
   term at most 4·j^10/3 among its first j (`isParadoxical_min_le_poly`, 3). With the growth
   inequality for R bursts (`shortIter_growth_of_shortBursts_le` and
   `two_pow_le_of_shortBursts_le`, 1) this gives 2^(j·5^R) ≤ (4·j^10)^((2R+1)·8^R)
   (`isParadoxical_length_of_shortBursts_le`, 3): at most 429 steps for R = 1, 1,357 for R = 2,
   3,423 for R = 3 and 7,737 for R = 4; and (n + 1)^(5^R) ≤ (4·j^10)^(8^R) for the start
   (`isParadoxical_start_of_shortBursts_le`, 3). Step 3 follows, with `isParadoxical_lt_three_pow`
   (1) bounding the start by 3^j.
5. **The size of the start.** A paradoxical sequence with q odd steps starts below
   (3/2)^q·(1 + 4q^9) (`isParadoxical_start_lt_gap`, 3). It is `isParadoxical_mul_gap_le` (1),
   which is Rozier and Terracol's Theorem 2.4 combined with their criterion for a paradoxical
   sequence, with the gap from `logGap_nine`. `isParadoxical_mul_gap_le` divided by 2^q was
   formalized before as `paradoxical_start_upper_bound` of tomato414941/truth-mines (MIT; a module
   merged on 12 December 2026 at commit 37a1288, no longer in its tree; read in source, not built
   here). In terms of the length alone, n^27 < 2^(10j)·(1 + 4j^9)^27 (`isParadoxical_pow_lt`, 3).
   Read as a lower bound on the length (on paper), `isParadoxical_start_lt_gap` gives
   j > about 2.7095·log2 n, against 0.63·log2 n from the bound 3^j. The bound is explicit but
   vacuous for small starts: in the form j > 2.7095·log2 n − 24.39·log2(log2 n) − 24.4 it says
   nothing new for n < 2^64, and it excludes more lengths than the computation of Rozier and
   Terracol (no paradoxical sequence has from 93 to 301,993 steps) only when log2 n is above about
   111,600.

## The missing step

What is missing is a bound on the number of bursts valid for **all** paradoxical sequences at
once: a fixed R such that every paradoxical sequence has at most R bursts. By step 2 this is not
an easier intermediate statement: it is the same statement as the finiteness of all paradoxical
sequences, which is the finiteness question of Rozier and Terracol itself. It implies the
conjecture (step 1), and it is not known to follow from it. It contains the cycle problem: it
would exclude every cycle of T through a number above 2, since such a cycle gives paradoxical
sequences of every multiple of its length (`isParadoxical_of_cycle`, 1). We know of no route to
it. The classification for at most seven bursts (step 3) is a result for a fixed number of
bursts and changes nothing here.

Its conjectural value is explicit. Every paradoxical sequence that starts at a number up to 10^4
has at most 25 bursts, and the sequence of 92 steps from 3567 has 25
(`shortBursts_le_of_isParadoxical_of_le`, 1, a kernel computation on the census of
`isParadoxical_le_of_le`). If no paradoxical sequence starts above 4614, which is Rozier and
Terracol's Conjecture 6.1, every paradoxical sequence has at most 25 bursts
(`shortBursts_le_of_isParadoxical_le_4614`, 1); that hypothesis gives the conjecture itself as
well (`conjecture_of_isParadoxical_le_4614`, 1). A census of all starts below 10^10 finds the
same 593 sequences and none that starts above 4614 (computed outside Lean; it confirms, and does
not extend, the range of Rozier and Terracol, who exclude other starts below 2.8·10^19 with
computations outside any proof assistant). So 25 is the value the data suggest for R; nothing
here proves that any fixed R works.

**The exact reduction.** The lengths of the paradoxical sequences are bounded, which is the same
as finiteness, exactly when 1 → 4 → 2 → 1 is the only cycle of positive numbers and the starts of
the paradoxical sequences are bounded
(`isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded`, 1). Bounded starts alone
exclude unbounded trajectories (`noDivergence_of_isParadoxical_start_bounded`, 1), but not cycles
through small numbers. So, on paper, a bound on the lengths is the conjecture together with one
more condition: the paradoxical sequences whose start reaches 1 have bounded starts. Whether the
conjecture implies that condition is not known. The control 3x + 5 does not exclude it: on the
data computed, the paradoxical windows of that map whose terms do not repeat number 766 with a
start above 10 and none starting above 23,070, the same for the search limits 2·10^5, 10^6 and
4·10^6 (computed outside Lean), and 3x + 5 refutes a bound on the lengths only through its
cycles. So, as far as computed, 3x + 5 gives no counterexample to the analogous condition.

The existing inequality does not approach it. `shortIter_growth_of_shortBursts_le` compares the
terms of a stretch with at most R bursts through the exponents 5^R and 8^R, so it loses a fixed
factor 8/5 in the exponent for every burst, and the length bounds it gives grow like (8/5)^R.
Read the other way, it forces a paradoxical sequence of j steps to have at least about
log j / log(8/5) bursts, a lower bound that grows only logarithmically in j. The 593 known
paradoxical sequences have from 3 to 25 bursts (the upper end is
`shortBursts_le_of_isParadoxical_of_le`, 1), about a quarter of their lengths (doc comment of
`isParadoxical_length_of_shortBursts_le`); the bounds for a fixed R say nothing about them.

One known inequality does not compound: if n ≤ T^j(n) and μ is at most each of the terms
T(n), …, T^j(n), then (μ + 1)·(2^j − 3^q) ≤ (b + 1)·2^j, where b is the number of bursts. It is
the bound of Simons and de Weger for cycles carried over to these stretches (in a slightly weaker
form, Proposition 3.1 of Polik9000/Collatz-conjecture on paper; in product form `run_orbit` in
mmusson/collatz; here the library lemma `succ_mul_sub_le_of_shortBursts`, used for the
classification of step 3). Its loss is linear in b. But it bounds only the least term, and passing
from the least term to the whole stretch goes through the growth inequality again.

**Short windows.** The inequality of step 5 also counts the starts with short windows. On paper,
applied to the first log2 n parity bits of n, it gives proved upper bounds: up to N, the
starts with a paradoxical window of length at most κ·log2 n number at most
N^(h(κ·log_3 2 − 1.7095) + o(1)) for 2.7095 ≤ κ < 3.502, with h the binary entropy (the exponent
is 0.316 at κ = 2.8 and 0.988 at κ = 3.4), and finitely many for κ < 2.7095; and at most
2^(0.2908·j + o(j)) numbers start a paradoxical sequence of length j. Among the 593 known
sequences the median length is 5.37·log2 n (computed), so these windows are the exception, and
the method stops at 3.502·log2 n (see "What cannot work, and why"). Counts of this kind bound
starts, not lengths: a cycle has fixed starts and unbounded lengths, so they cannot give the
missing step.

**Conditional statements.** The statements here that give finiteness do so from hypotheses that
imply the conjecture by themselves and are open: a logarithmic delay
(`finite_isParadoxical_of_delay`, 3), more generally a polylogarithmic one, every n ≥ 2 reaching
1 within A·(log n)^K steps (`isParadoxical_bounded_of_polylog_delay`, 3, Rozier and Terracol's
argument with a polynomial in the logarithm), and Rozier's lower bound hypothesis
(`finite_isParadoxical_of_lowerBoundHypothesis`, 3). A weaker hypothesis restricts only the
numbers that do fall below themselves: each such y ≥ 2 does so within A·(log y)^K steps. It is
open and not known to imply the conjecture (for K = 1 it needs A ≥ 17.9, as 27 first falls below
itself after 59 steps). Under it, in every paradoxical sequence longer than some J the least of
its first j terms never falls below itself (`isParadoxical_min_stays_of_stoppingTime`, 3), so the
lengths are bounded exactly when every positive number reaches 1
(`isParadoxical_bounded_iff_conjecture_of_stoppingTime`, 3). The argument uses the + 1 of the odd
steps only through sizes, so it holds for 3x + 5 with the analogous hypothesis, conclusion
included; there long paradoxical sequences exist, and they sit on least terms that never fall
below themselves (computations up to 4·10^6, outside Lean). So these statements hand the question
of long paradoxical sequences over to the cycle and divergence problems and add nothing to them.
The bound J is only claimed to exist, and the one the argument gives is astronomically large: for
K = 1 and A = 18 it reaches a contradiction only for lengths above about 10^61.

## What cannot work, and why

**Inequalities between the sizes of the terms.** The identity 2^j·(T^j(n) + 1) = 3^q·(n + 1) + F
with F ≥ 0, and what follows from it and from the gap bound `logGap_nine` (3) by order alone,
such as the library lemmas `succ_mul_sub_le_of_shortBursts` and `exists_le_shortIter_of_min`,
hold for every sequence of positive reals that applies x ↦ x/2 and x ↦ (3x + 1)/2 in a
prescribed order: their proofs use the parity of a term only to choose the map. Every such order
has a unique periodic point among the rationals with odd denominator (J. C. Lagarias, Acta
Arith. 56, 1990, as stated in Lemma 2 of L. Halbeisen and N. Hungerbühler, Acta Arith. 78,
1997), and by its explicit formula that point is positive when the order has an odd step and
3^q < 2^j. Its repetitions satisfy all these inequalities with a bounded least term and any
number of bursts, and the order 1…10…0 gives one burst and any length (checked in exact
arithmetic outside Lean). So no combination of them bounds the bursts, nor the length for one
burst. The bounds for a fixed number of bursts (step 4) rest on an integer fact: a burst of a
odd terms from x needs 2^a to divide x + 1.

**Bounds burst by burst.** That fact, the congruence that fixes the next burst, and the bounds
on the total length of consecutive runs that are kernel-checked at fixed sizes in
LeeMarshall1113/collatz-m-cycles, duyvt6663/collatz and jtauber/collatz (read in source, not
built or checked here) hold as well for 3x + 5, with x + 5 in place of x + 1, whose cycle
19 → 31 → 49 → 76 → 38 → 19 has paradoxical windows with any number of bursts. They serve a
fixed number of bursts only: the growth over k bursts with A odd terms is at most (3/2)^A, so
sharp bounds for k bursts come down to bounds on the total length of k runs, which are known
one size at a time. The classification for at most seven bursts (step 3) is of this kind: in
this proof, using the budget exactly, run by run, with the local chain is what took it from five
bursts to six, and adding the exact passage from each run to the next (the power of 2 in x + 1
and the next run at the odd part of the term after the run) is what took it to seven; neither is
a mechanism uniform in the number of bursts.

**The return gap.** The exact place where integrality enters can be written down, on paper. For a
parity word w of length j with q odd steps and 3^q < 2^j, the j steps act on every number with
that word as x ↦ (3^q·x + B_w)/2^j, with B_w an integer fixed by w. The integers n ≥ 3 with word
w and T^j(n) ≥ n are exactly the n = (B_w − 2^j·d)/(2^j − 3^q) in which d, which is then
T^j(n) − n, satisfies d ≡ B_w·3^(−q) modulo 2^j − 3^q and 0 ≤ d ≤ (B_w − 3·(2^j − 3^q))/2^j
(checked against a direct search on all 7,286,512 such words of length at most 22, outside
Lean). So integrality enters only as "a specific residue modulo 2^j − 3^q is small", and a cycle
is the residue 0. For 3x + 5 the same description holds with 5·B_w in place of B_w. An argument
that uses only the size conditions, and no property of the residue or of the constant 1,
therefore applies to 3x + 5 as well, whose cycles give paradoxical windows with any number of
bursts; such an argument cannot bound the bursts. This rewrites the affine form of T^j and adds
no inequality. What remains is to separate the two maps by the distribution of the residues of
B_w·3^(−q) modulo 2^j − 3^q over all long words, a problem of the same kind as the cycle problem,
which is its residue 0; we know of no inequality on it.

**The density form.** Counting starts through their first log2 n parity bits (see "Short
windows") stops at windows of length 3.502·log2 n. On paper, by a direct computation: for every
κ > 3.502 and k large, at least half of the parity prefixes of length k extend to a word of length
about κ·k that satisfies the inequality defining a paradoxical sequence for every start below
2^k, so a bound that uses the prefix and leaves the rest of the word arbitrary excludes nothing
there. Heuristically, no argument that uses only the first log2 n parity bits and treats the
rest of the word as arbitrary reaches longer windows, since beyond those bits the trajectory is
fixed by n. The natural condition for the longer windows is a return statement: few numbers n
have a trajectory that drops to n^γ and later comes back to n or above. On paper, density zero of
that set for one γ between log_4 3 ≈ 0.79 and 1 would give density zero of the starts of
paradoxical sequences; but if some trajectory diverges, that set has positive lower density for
every γ between 0 and 1, assuming Mazur's predecessor theorem (2026; claimed with a formal proof,
not checked here; it is the hypothesis `PredecessorsHavePositiveDensity` of list 2). So this
route is at least as hard as the divergence half of the conjecture, and a density statement would
still not see cycles. The windows of typical length, about 5.4·log2 n among the known sequences,
are not reached.

**Inverse trees.** For odd d prime to 3, write the inverse tree of a map (the tree of
predecessors) with the inverse odd step z ↦ (2z − d)/3 allowed exactly when 2z ≡ d modulo 3, read
3-adically. Then multiplication by d carries the inverse tree of 3x + 1 at m/d (a rational with
denominator prime to 6) to the inverse tree of 3x + d at m, labels multiplied by d. So the shapes
of the trees of 3x + d are those of 3x + 1 up to a permutation of the residues modulo each power
of 3 (on paper, with a computation outside Lean on all residues modulo 3^14 at depth 13, for d = 5
and d = −1). Each inverse odd step uses one more ternary digit of the root, so a shape of depth r
is a function of the root modulo 3^r (on paper; outside Lean the modulus 3^r is exact for r ≤ 12).
Conversely, for roots prime to 3 a deep enough shape determines the root modulo a given power of 3
(rStation collatz_363, Theorem 1; reviewed by that site's agents, not refereed). An argument that
reads only tree shapes and parity words, and sizes only in a form unchanged when all labels are
multiplied by 5, therefore applies to 3x + 5 as well, whose cycles give paradoxical windows with
any number of bursts, and cannot bound the bursts. What is left is the labeled tree, the integers
themselves, where integrality enters as in the return gap.

**What remains.** An argument for the missing step must use integrality together with a property
that 3x + 5 lacks (in the form of the return gap, a property of those residues); in the arguments
known to us that property is a finite verification, such as the census behind
`isParadoxical_le_of_le` (1) (the corridor cap also ends in one, the range behind
`coefficientStoppingTime_of_length_lt`, and its last step is the one that 3x + 5 fails). With m the
least of the first j terms, there are finitely many paradoxical sequences exactly when some A gives
2^j ≤ m^A for all of them (from `finite_isParadoxical_iff`, 2, and `isParadoxical_min_le_poly`, 3;
not in the lists). A = 19 suffices for the 593 known ones; along the 3x + 5 cycle through 19 no A
does (computed outside Lean). This restates the missing step; it does not bring it closer.

## Open questions

"Prior work" names what the README and the doc comments of the lists credit; the README's
section "Relation to other work" has the details and the references. "Progress" says what would
change this map, not what is expected.

| Question | Proved here | Current limitation | Prior work | What would count as progress |
|---|---|---|---|---|
| The Collatz conjecture (`conjecture`, 1, open) | Reformulations (`conjecture_iff_descent`, `conjecture_iff_noDivergence_and_noNontrivialCycle`, 1); every n < 7,281,311,744 reaches 1 (`reachesOne_of_lt`, 4) | Only reductions and a finite range | Computer searches to 2^71 outside proof assistants (Bařina, 2025); formal ranges of visvirial and others, and every n < 2^43 in duyvt6663/collatz by a kernel computation. The range here is not the largest that is kernel-checked; a larger one is of use here only where a statement of the route needs it | A proof accepted by `lake comparator --paranoid`; short of that, a missing step of this map |
| No unbounded trajectory (`noDivergence`, 1, open) | With `noNontrivialCycle`, equivalent to the conjecture (`conjecture_iff_noDivergence_and_noNontrivialCycle`, 1); almost every number falls below itself (`hasDensityOne_exists_shortIter_lt`, 2); if one trajectory is unbounded, then under a density hypothesis a set of positive lower density is (`positiveDensity_of_unbounded`, 2); if the starts of the paradoxical sequences are bounded, no trajectory is unbounded (`noDivergence_of_isParadoxical_start_bounded`, 1) | "Almost every" is not "every"; the density statement is conditional, and so is the one from bounded starts, whose hypothesis (the qualitative form of Rozier and Terracol's Conjecture 6.1) is open | Terras (1976) and Everett (1977) for the density theorem, formalized in several repositories; "every coefficient eventually drops below 1" (the second hypothesis of `conjecture_of_coefficientStoppingTime`, 1) is equivalent to "no trajectory is unbounded", by O. J. Said Duran (2026, Theorem C(2), in his Lean archive as `PerdicesMinimos.muroB_iff_sin_inyectivas`; the summability step after M. V. P. Garcia and F. A. Tal, 1999), not proved here | A proof; a statement about unbounded trajectories without hypothesis that the lists lack |
| No cycle other than 1 → 4 → 2 → 1 (`noNontrivialCycle`, 1, open) | A cycle through a number above 4 has at least 492,531 steps (`cycle_length_ge_492531`, 4); no cycle with 91 or fewer local minima if every n ≤ 2^71 reaches 1 (`not_isMCycle_of_le_91`, 3); `circuit_eq_one` (3) | The m-cycle result rests on a computation outside any proof assistant; the bounds of `cycle_min_le_poly` exclude no cycle that the length bounds do not | Hercher (2023); m-cycle exclusions without hypothesis in duyvt6663/collatz (93 local minima, from its range below 2^43), jtauber (99 runs, with four-run caps of duyvt6663/collatz), EvanOman (73 circuits) and others | An exclusion of m-cycles with no outside computation, adopted or proved here; a larger cycle length |
| Terras's coefficient stopping time conjecture (`coefficientStoppingTime`, 1, open) | It holds at every j < 301,994 (`coefficientStoppingTime_of_length_lt_301994`, 4), and at every j at which the first j terms have at most seven bursts (`coefficientStoppingTime_of_shortBursts_le_seven`, a library lemma, from `isParadoxical_and_shortBursts_le_seven_iff`, 3), and at every first drop of the coefficient below 1 before which every coefficient is at most 10/3, with no bound on n or on the bursts (`coefficientStoppingTime_of_coefficient_le_ten_thirds`, 3); it is a statement about paradoxical sequences (`coefficientStoppingTime_iff_isParadoxical`, 1) and excludes other cycles (`noNontrivialCycle_of_coefficientStoppingTime`, 1) | Not known to imply the conjecture or to follow from it; the case of at most seven bursts is one fixed number of bursts, not a bound uniform in their number. The cap 10/3 is uniform in the bursts but restricts the coefficients: it says nothing once a coefficient exceeds 10/3 before the first drop below 1, and the cases it adds (j ≥ 301,994 with 3n ≤ 4·j^10) are not known to occur. The argument needs (μ + 1)·log₃(K/3) < 1 for a gap bound with exponent μ, so with `logGap_nine` it stops below the cap 3^(11/10) ≈ 3.348 (De Jesús, Proposition 7) | Terras (1976); visvirial (j < 17,087,915 from its range to 2^40); O. J. Said Duran (no exception with up to 24 runs, with a gap bound as a hypothesis, and up to 42, 81 and 83 under range and delay hypotheses); for a first coefficient crossing, rStation Collatz papers 143 and 421 (at most 86, respectively 146, runs of odd inputs, on paper, from the verification up to 2.8·10^19 and Rhin's bound among other inputs; not refereed) and, in Lean, Monanyi/terras-93-lean (at most 98 runs, with that verification, a published bound on trajectory peaks and Rhin's bound as hypotheses; read in source, not built or checked here); for a cap on the coefficients before a first crossing, E. De Jesús (2026, Zenodo, not refereed): no exception for the cap 3.2395 from Rhin's bound (his Theorem 1), and for 10/3 under the estimate (P) of rStation Collatz paper 181 (his Theorem 12), which the statement here proves with `logGap_nine` in place of (P) | A larger j; more bursts with no hypothesis; a method that does not compound with the number of bursts; a wider corridor cap |
| The four residue classes of Yolcu, Aaronson and Heule (`reachesOne_of_forall_iter_mod_eight_ne_one`, `_ne_five`, `_ne_seven`, `_ne_five_seven`, 1, open) | A trajectory that avoids any one class modulo 4, or one of the classes 2, 3, 4, 6 modulo 8, or both 1 and 5, or both 1 and 7 modulo 8, reaches 1 (`reachesOne_of_forall_iter_mod_four_ne`, `reachesOne_of_forall_iter_mod_eight_ne`, `_one_five`, `_one_seven`, 1). The pair 5 and 7 holds exactly when the partial map H of the same authors (v ↦ 3v/4 for v ≡ 0 mod 4, v ↦ (9v + 1)/8 for v ≡ 7 mod 8, undefined otherwise; `YahHStep`) has no infinite orbit from a positive start (`fiveSeven_iff_yahHStep`, 1); no cycle of H is one run of steps of the second kind followed by one run of the first (`no_one_return_cycle`, 3; in Collatz form `iter_ne_of_one_return`, 3), and none is made of two runs of each of its two steps (`no_two_return_cycle`, 3, which contains the one-run statement) | Consequences of the conjecture that are themselves open. For the pair 5 and 7 positivity is needed: on the integers the cycle −5 → −14 → −7 → −20 → −10 → −5 avoids both classes. Here only the cases of one run and of two runs of each step of the cycles of H are proved, formally; exclusions for more runs are claimed on paper (see "Prior work") with inputs that are not formalized, Rhin's bound and computed floors, and are not proved here; infinite orbits of H are not covered here | Their Conjectures 4.11 to 4.14; the authors propose them as easier targets and offer a reward for 4.11 to 4.13; the reduction to H is their Proposition 4.15, with a sketched proof. O. J. Said Duran's notes (no license; read in source) define H in Lean and prove the runs of each branch and the affine identity of the return map with one run of each kind, without the equivalence. H. Nashida proves in Lean that a trajectory of a positive number that never reaches 1 meets 5 or 7 modulo 8 or 4089 modulo 2^14 (the pair 5 and 7 with one class added), and Nashida's preprint argues (its Theorem 8.3, not formalized) that such one-class additions are the largest that the staged valuation certificates of that work can prove; a second repository by Nashida proves that H halts once three consecutive (9v + 1)/8 steps are cut off, which by our reading excludes the one-run cycles with at most two steps of the second kind (read, not built here). Neither `no_one_return_cycle` nor `no_two_return_cycle` is new: both are on paper in the rStation Collatz collection (papers reviewed by that site's agents, not refereed), where cycles of H are the dimer cycles of the Syracuse map. The one-run case is cassian_mahler's collatz_319 v1 (8 December 2026), Theorem 4, with a finite check and Rhin's bound; both cases are contained in cassian_mahler's collatz_38 v1 (25 October 2026), Theorem 5(4), which excludes the cycles with at most 14 circuits with Rhin's bound and computer checks, and in fourier_wren's collatz_77 v2 (1 November 2026), Corollary D (for two runs its second part), with a floor on the least element from a residue search, Rhin's bound and interval certificates. What is added here is a proof with no unformalized input and no computed floor: `logGap_nine` in place of Rhin's bound, and a finite part checked by Lean's kernel | A proof of any of the four |
| A bound on the bursts of all paradoxical sequences (the missing step) | The equivalence with finiteness (`finite_isParadoxical_iff_shortBursts_bounded`, 3) and the chain above; the reduction to the cycle problem and bounded starts (`isParadoxical_bounded_iff_noNontrivialCycle_and_start_bounded`, 1); at most 25 bursts for the starts up to 10^4 (`shortBursts_le_of_isParadoxical_of_le`, 1), and for all if Conjecture 6.1 holds (`shortBursts_le_of_isParadoxical_le_4614`, 1) | Equivalent to finiteness, and contains the cycle problem; the growth inequality loses a factor 8/5 per burst; the return gap and the density form stop where "What cannot work, and why" says | Rozier and Terracol (Corollary 3.3, Conjecture 6.1); the analogue for cycles in mmusson/collatz; a related equivalence in R. Stephan's rwst/lean-code | An inequality whose loss does not compound with the number of bursts; a lower bound on the number of bursts that grows faster than logarithmically in j |
| Classification for a larger fixed number of bursts | With at most seven bursts: exactly the five of 8 steps from 7, 9, 18, 19 and 25 and 33 of 27 steps, four of them, from 432, 440, 864 and 880, with six bursts and the other 29 with seven (`isParadoxical_and_shortBursts_le_seven_iff`, 3); the statements for at most six bursts (the nine) and at most five stay in the library as corollaries | Eight bursts are not covered here: the sequence of 27 steps from 250 is paradoxical with exactly eight (`isParadoxical_250_27`). It is a classification for a fixed number of bursts, not a bound on the bursts that is uniform in their number | On paper the list is Polik9000/Collatz-conjecture's (Phase 3, Theorem 8.1): from Rhin's bound and an exact computation in Python, none with one or two bursts and exactly these 38 with at most seven (not refereed, no license, not formalized); before it, R. Stephan's rwst/lean-code reports a numerical search of the patterns with at most six runs and lengths up to 27, for odd starts only. With unformalized inputs, results for a fixed number of runs, on paper or in Lean, go much further than seven: for numbers whose sequence does not fall below them by their coefficient stopping time, O. J. Said Duran excludes up to 24 runs, and up to 42, 81 and 83 under range and delay hypotheses, and rStation Collatz papers 143 and 421 prove, from the verification up to 2.8·10^19 and Rhin's bound among other inputs, that a first coefficient crossing with at most 86, respectively 146, runs of odd inputs ends below its start (not refereed), and in Lean Monanyi/terras-93-lean (Apache-2.0 for its Lean code) proves it for at most 98 runs, with that verification, a published bound on trajectory peaks and Rhin's bound as hypotheses (read in source, not built or checked here); for cycles, mmusson/collatz excludes those with at most two runs with no hypothesis (Steiner; J. L. Simons, 2005). The method is that of Simons and de Weger; the budget is Rozier and Terracol's Theorem 4.2 grouped by runs, and 2^a divides x + 1 for a run of a odd terms from x is C. Hercher's Lemma 8. What is added here is only that no unformalized input is used. duyvt6663/collatz: kernel-checked bounds on the odd steps of r consecutive runs from any odd start below 2^N, with no cycle hypothesis (its "rise caps", for example at most 879 odd steps in four runs below 2^852, `Collatz.FourRise.Dyadic.Run852.complete`); a possible tool for more bursts, not the missing step | A method that does not compound with R; it is worth more than one more R, and a classification for eight bursts would be one more R |
| Sharper gap bounds | `logGap_nine` (3), best possible constant for exponent 9; `logGap_matveev` (3) | The exponent 9 enters as 4·j^10 in every bound above; no gap bound changes the factor 8/5 per burst | Rhin (1987, exponent 13.3; formalized in duyvt6663/collatz in the three-term form, with a constant term and an explicit constant, which is weaker than `logGap_nine` in the homogeneous case); EvanOman/collatz-lean (vendored); G. V. Chudnovsky (2026, ineffective constant) | Measured by what it changes downstream: smaller length bounds for a fixed R, a cheaper kernel computation for a classification, a larger j than 133 up to which the threshold 4·j^10/3 of `exists_shortIter_lt_poly` (3) stays below 2^71, or a wider cap in `coefficientStoppingTime_of_coefficient_le_ten_thirds` |
| The hypotheses of the conditional statements | Rozier's lower bound hypothesis implies the conjecture (`conjecture_of_lowerBoundHypothesis`, 1) and finiteness (`finite_isParadoxical_of_lowerBoundHypothesis`, 3); so does a logarithmic delay (`finite_isParadoxical_of_delay`, 3), and a polylogarithmic one (`isParadoxical_bounded_of_polylog_delay`, 3); under a polylogarithmic bound on the stopping times of the numbers that fall below themselves, finiteness is equivalent to the conjecture (`isParadoxical_min_stays_of_stoppingTime`, `isParadoxical_bounded_iff_conjecture_of_stoppingTime`, 3) | The delay hypotheses and the lower bound hypothesis are open and stronger than the conjecture: they are not easier targets. The stopping-time hypothesis is open and not known to imply the conjecture, but the proofs of the statements from it carry over to 3x + 5 with the analogous hypothesis, and they add nothing to the cycle and divergence problems; their bound is astronomically large. The lower bound hypothesis fails with C = 1 (Said Duran's example); whether some C works is open | Rozier (2017, 2023); Rozier and Terracol (Conjecture 6.2, and the delay argument at the end of their Section 6); Said Duran's repository | Results on families of parity patterns, such as `two_pow_succ_lt_or_isMuHit` (2), are supporting results, not steps of the route |

## Proposing work on the map

A proposal for a new statement says which missing step above it addresses and which kind of work
it is: a mechanism uniform in the number of bursts; a classification for a larger fixed number; a
larger verified range, if a statement of the route needs it (larger ranges are already
kernel-checked elsewhere); a conditional statement; an adoption of a stronger result from
elsewhere, or a correction. Proposals that address none of the open questions are not taken up
for now; adoptions and corrections always are. The number of statements is not the measure of
progress. See [`CONTRIBUTING.md`](../CONTRIBUTING.md).
