/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge

/-!
# The Collatz challenge: statements whose proofs are long kernel computations

The fourth list of statements. It imports `Challenge.lean` only: its statements use the
definitions there and nothing else. It does not import the library its proofs depend on (the
vendored certificate in `Sieve/` and `SieveFull/`, the vendored files in `SieveExt/`, and through
them Mathlib). The proofs are in the `Range` library, which is not part of the default build,
because compiling it takes more than an hour of processor time and checking it with
`lake comparator --config comparator-range.json` an hour and a half with Lean's kernel. As in
the other lists, every theorem ends in `sorry` on purpose.
-/

@[expose] public section

namespace Collatz

/-! ## Definitions -/

-- Nothing is defined in this part: the statements use the definitions of `Challenge.lean`.

/-! ## Proved here -/

/-- Every positive number below `7281311744 = 434 * 2 ^ 24` reaches 1. This is the range of the
first list's `reachesOne_of_le` (up to `10 ^ 5`) extended about 72,800-fold, again by a
computation inside Lean's kernel (`decide +kernel`, so no compiler is trusted and no axiom is
added).

The computation is the packed residue sieve of LeanPool/lean-pool at commit 9e920d20, which
adapted visvirial/collatz-conjecture-lean (MIT) at commit 3c1111c4 and redistributes it under
Apache-2.0. The definitions and the residue and descent arguments carry Vis Virial's header (the
final file names the Lean Pool contributors as authors too); the packed checker, its soundness
proof and the certificate carry that of the Lean Pool contributors. The same range is stated in
visvirial's repository (`CollatzBig.Ext.reachesOne_below`, with a certificate of its own), whose
README says a GitHub workflow re-verifies it from source: by that account it has been
machine-checked before (read in source at commit c7d1eb39, not built or checked here).

The sieve shows that every number from 2 to the bound falls below itself within 1000
steps of the shortcut map: the 1,024 residue classes modulo `2 ^ 10` are refined down to
classes modulo `2 ^ 24`, a class is closed as soon as a check of the affine map along its orbit
shows that all its members fall, and each of the 286,581 classes left at `2 ^ 24` is run for its
434 members below the bound at once, as the 434 lanes of one large number. The soundness of the
checker is proved, and the rest follows by induction on the number.

It is vendored in `Sieve/` and `SieveFull/` and ported to this Lean version: the namespace
`Collatz` became `LeanPool.Collatz`, the Mathlib tactics in the proofs were replaced by core ones,
the files that the range does not need were left out, and the certificate was regenerated with
upstream's own planner and emitter into 397 files (332 replay files, 64 assembly files and their
root) instead of upstream's 2,526, with larger files and the heavy classes split into pieces
(`Sieve/PORTING.txt`). No statement was changed, except that the three range theorems of the
ported `Certificate/VerifiedRange.lean` take the certificate as a hypothesis (as
`..._of_replay`); `SieveFull/VerifiedRange.lean` states them again as upstream has them, so
upstream's final theorem, `CollatzBig.Ext.reachesOne_below`, keeps its statement. The library
translates its definitions (Mathlib's `Nat.iterate` of the same step function) to these.

Compiling the certificate takes about 1.3 processor-hours, and `lake comparator` replays it in
about 1.2 to 1.5 hours with Lean's kernel and, in one measured run, in 5.2 hours with every
bundled checker (`--paranoid`), so it is checked on demand and not with every change.

Larger ranges are kernel-checked in other Lean developments: below `2 ^ 43` in duyvt6663/collatz
(MIT), by a packed residue sieve (`Collatz.Floor43.verifiedBelow_2pow43`, December 2026), from its
range below `2 ^ 40` in three steps, each with the range below it as a hypothesis, all in its
default build; below `2 ^ 40` in visvirial's own repository; and, for the shortcut map, below
`2 ^ 38` in jtauber/collatz and up to `2 ^ 33` in Polik9000/Collatz-conjecture
(`Cycles.MinBound33.hX33`). All read in source, not built or checked here. Computer searches outside
proof assistants have reached `2 ^ 71` (Bařina, 2025). -/
theorem reachesOne_of_lt (n : Nat) (hn : 0 < n) (hlt : n < 7281311744) : ReachesOne n := by
  sorry

/-- A cycle through a number above 4 has at least 492,531 steps, counting every halving and every
`3 * n + 1` step: at least 190,537 odd steps and 301,994 halvings. This is the first list's
`cycle_length_ge` (2510 steps) with the range of `reachesOne_of_lt` in place of `10 ^ 5`, by the
same classical argument. A cycle that avoids `1, 2, 4` stays at or above `7281311744 = N`, so
with `K` odd steps and `L` halvings it needs `3 ^ K < 2 ^ L` and
`2 ^ L * N ^ K ≤ (3 * N + 1) ^ K`. A computation in Lean's kernel shows that no `K` below 190,537
allows both, using the convergents 176251/111202 and 301994/190537 of `log 3 / log 2` and
Mathlib's bound `log 2 > 0.6931471803` to compare the two sides with small numbers.

The result is LeanPool's and visvirial's, ported here, not proved anew: it is
`CollatzBig.Ext.cycle_length_ge` of LeanPool/lean-pool at commit 9e920d20, which adapted
visvirial/collatz-conjecture-lean (MIT) at commit 3c1111c4; visvirial's repository states the
same theorem (read in source at commit c7d1eb39). It is vendored in `SieveExt/` with its kernel
check (32 files, `Certificate.cycleReplay`). The library files carry Vis Virial's header, the
generated certificate that of the Lean Pool contributors. The port renamed the namespace `Collatz`
to `LeanPool.Collatz`, narrowed the imports and left out the declarations that the proof does
not use; it changed no statement and no proof step (`Sieve/PORTING.txt`, section "Second port").

The same bound is also proved with no hypothesis in EvanOman/collatz-lean
(`unconditional_frozen_cycle_length_ge_492531`) and Polik9000/Collatz-conjecture
(`Cycles.CycleLengthC.no_short_C_cycle`, and 301,994 shortcut steps in
`Cycles.CycleLength.cycle_length`), and from a range below `2 ^ 38` in jtauber/collatz
(`Cycles.cycle_bound_uncond_38`: 301,994 shortcut steps, 190,537 odd, outside its default build);
read in source, not built or checked here. visvirial's repository also states 27,869,189 steps
(17,087,915 of the shortcut map) from its range up to `2 ^ 40`, compiled outside its continuous
integration (`CollatzBig.Big40.cycle_length_ge`), and duyvt6663/collatz (MIT) a period of at least
17,087,915 for the shortcut map, with 10,781,274 odd points, from its range below `2 ^ 40` in its
default build (`Collatz.CyclesFloor40.period_ge`); read in source, not built or checked here. That
is Eliahou's bound (1993), from computations outside any proof assistant, as are the larger bounds
of larger searches since. -/
theorem cycle_length_ge_492531 (n k : Nat) (hn : 4 < n) (hk : 0 < k) (hcyc : iter k n = n) :
    492531 ≤ k := by
  sorry

/-- The coefficient stopping time conjecture holds for every number `n > 1` whose coefficient
drops below 1 within 301,993 steps: wherever `3 ^ q < 2 ^ j` with `j < 301994`, the trajectory
has fallen below `n` by step `j`. There is no bound on `n`. This statement replaces the first
list's `coefficientStoppingTime_of_length_lt`, the same statement for `j < 1539`, which it
implies; that theorem is kept in the library (`Collatz/ParadoxShort.lean`) as a lemma.

If the trajectory stayed at or above `n` for `j` steps, then `2 ^ j * n ^ q ≤ (3 * n + 1) ^ q`.
For `n < 131072` a kernel check of every number rules that out (each falls below itself at its
coefficient stopping time, within 1000 steps). Up to the range of `reachesOne_of_lt`, every
number falls below itself within 1000 steps, so `j < 1000` and `q < 631`, and the check of the
kind behind `cycle_length_ge_492531`, for the floor 131,072 and fewer than 971 odd steps, leaves
no room. Above the range, that check for the floor `7281311744` needs `q ≥ 190537`, while
`j ≤ 301993` and `2 ^ 301993 < 3 ^ 190537` force `q < 190537`.

The result is LeanPool's and visvirial's, ported here, not proved anew: it is
`CollatzBig.Ext.stops_at_coeff_stop` of LeanPool/lean-pool at commit 9e920d20, which adapted
visvirial/collatz-conjecture-lean (MIT) at commit 3c1111c4; visvirial's repository states the
same theorem (read in source at commit c7d1eb39). It is vendored in `SieveExt/` with its kernel
checks (64 files, `Certificate.coefficientReplay`, and the 32 of `cycle_length_ge_492531`),
ported in the same way, with no statement and no proof step changed. The library files carry
Vis Virial's header, the generated certificates that of the Lean Pool contributors.

visvirial's repository also states it for coefficient stopping times up to 17,087,914, from its
range up to `2 ^ 40`, which is compiled outside its continuous integration
(`CollatzBig.Big40.stops_at_coeff_stop`; read in source, not built or checked here). Terras
(1976, p. 252) stated it for coefficient stopping times up to 2592, and Garner (1981) below
105,000, as Lagarias's annotated bibliography (2003) reports. Rozier and Terracol (2026,
Theorem 5.3) prove that no paradoxical sequence has from 93 to 301,993 steps, the same limit as
here, and (Corollary 5.4) the conjecture for every `n` from 2 to `2.8 * 10 ^ 19`, from their own
search and published tables of record trajectories. Those are computations outside any proof
assistant; this statement is the part that is machine-checked here. With Rozier and Terracol's
Corollary 5.4 below `2.8 * 10 ^ 19` as a hypothesis, ImanetorX98/collatz-lean-lab (MIT) proves
the conjecture for coefficient stopping times below 10,439,860,591 (`cst_of_small_tau`), and
R. H. G. van Tol and M. Winkler (druud/Collatz-but-stop-at-the-drop, MIT) prove it for first
crossings with at most 10,781,273 odd terms given their range check up to 984,572,779,224
(`classDropsAt_le_10781273`); read in source, not built or checked here. -/
theorem coefficientStoppingTime_of_length_lt_301994 (n j : Nat) (hn : 1 < n) (hj : j < 301994)
    (h : 3 ^ shortOdd j n < 2 ^ j) : ∃ i, i ≤ j ∧ shortIter i n < n := by
  sorry

/-! ## Known, not yet proved here -/

-- Nothing is registered in this part at present.

/-! ## Open -/

-- Nothing is registered in this part at present.

end Collatz
