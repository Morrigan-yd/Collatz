/-
Copyright (c) 2026 Morrigan-yd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Challenge.Heavy
import Challenge.Range

/-!
# A scan of the statement lists for values that Lean fills in silently

Lean's functions are total, so an expression that has no meaning in ordinary mathematics still
has a value: `a - b` on natural numbers is `0` when `b > a`, `x / 0` is `0`, `Real.log` of a
negative number is the logarithm of its absolute value, the cardinality of an infinite set is `0`,
and so on. A statement can be proved exactly as written and still not say what its author meant,
because one of these default values did the work.

This file is a tool, not part of any library. It walks the elaborated statements and definitions
of the four lists (`Challenge`, `Challenge.Analytic`, `Challenge.Heavy`, `Challenge.Range`), so
it sees types: `-` on real numbers is not reported, `-` on natural numbers is. It prints one line
per finding.
`scripts/check_traps.py` runs it and requires that every finding is answered in
`scripts/traps_reviewed.txt`.

Lines printed:
* `TRAP|kind|declaration|expression`: a construct with a default value;
* `DECL|theorem or def|name`: every declaration scanned;
* `PRED|name|number of arguments`: every definition that is a proposition;
* `HIDDEN|name`: a declaration whose content the scanner cannot see (none is expected).
-/

open Lean Meta

namespace TrapScan

/-- The modules whose declarations are scanned. -/
def scanned : List Name := [`Challenge, `Challenge.Analytic, `Challenge.Heavy, `Challenge.Range]

/-- Further declarations to scan, by name (the self-test of `check_traps.py` fills this in). -/
def extraNames : List Name := []

/-- Is `e` a numeral other than zero, written as a literal (possibly through a cast)? -/
partial def isNonzeroNumeral (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => n != 0
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then isNonzeroNumeral (e.getArg! 1)
    else if e.isAppOfArity ``Nat.cast 3 then isNonzeroNumeral (e.getArg! 2)
    else if e.isAppOfArity ``OfScientific.ofScientific 5 then isNonzeroNumeral (e.getArg! 2)
    else false

def tyKind (α : Expr) : MetaM String := do
  let α ← whnfR α
  if α.isConstOf ``Nat then return "nat"
  if α.isConstOf ``Int then return "int"
  if α.isAppOf ``Fin then return "fin"
  if α.isConstOf ``PNat then return "pnat"
  if α.isConstOf ``Real then return "real"
  return "other"

/-- Functions that return a default value outside their natural domain. -/
def junkFunctions : List (Name × String) := [
  (`Nat.sub, "nat_sub"), (`Nat.pred, "nat_sub"),
  (`Nat.div, "nat_div"), (`Nat.mod, "mod_zero"),
  (`Int.toNat, "int_toNat"), (`Int.natAbs, "int_natAbs"),
  (`Nat.floor, "floor"), (`Nat.ceil, "floor"),
  (`Real.sqrt, "real_sqrt"), (`Real.logb, "real_log"),
  (`Real.arcsin, "real_clamped"), (`Real.arccos, "real_clamped"),
  (`Real.toNNReal, "real_toNNReal"), (`ENNReal.toReal, "top_to_zero"),
  (`ENNReal.toNNReal, "top_to_zero"), (`ENat.toNat, "top_to_zero"),
  (`Set.ncard, "ncard_infinite"), (`Nat.card, "ncard_infinite"),
  (`Nat.find, "choice"), (`Nat.findGreatest, "choice"),
  (`Classical.choose, "choice"), (`Classical.epsilon, "choice"),
  (`sInf, "inf_sup"), (`sSup, "inf_sup"), (`iInf, "inf_sup"), (`iSup, "inf_sup"),
  (`tsum, "not_summable"), (`deriv, "not_differentiable"),
  (`limUnder, "no_limit"), (`Filter.limsup, "limsup_unbounded"),
  (`Filter.liminf, "limsup_unbounded"),
  (`Nat.log, "nat_log"), (`Nat.clog, "nat_log"), (`Nat.sqrt, "nat_sqrt"),
  (`padicValNat, "valuation_of_zero"), (`padicValInt, "valuation_of_zero"),
  (`Nat.minFac, "minFac_of_one"),
  (`List.head!, "partial_access"), (`List.getLast!, "partial_access"),
  (`Option.get!, "partial_access"), (`List.headD, "partial_access"),
  (`Function.invFun, "choice")]

/-- The kind of trap at the head of `e`, if any. -/
def classify (e : Expr) : MetaM (Option String) := do
  let args := e.getAppArgs
  let some f := e.getAppFn.constName? | return none
  if f == ``HSub.hSub && args.size == 6 then
    match ← tyKind args[0]! with
    | "nat" => return some "nat_sub"
    | "pnat" => return some "pnat_sub"
    | "fin" => return some "fin_wrap"
    | _ => return none
  if (f == ``HAdd.hAdd || f == ``HMul.hMul) && args.size == 6 then
    if (← tyKind args[0]!) == "fin" then return some "fin_wrap" else return none
  if f == ``HDiv.hDiv && args.size == 6 then
    match ← tyKind args[0]! with
    | "nat" => return some "nat_div"
    | "int" => return some "int_div"
    | _ => return if isNonzeroNumeral args[5]! then none else some "div_zero"
  if f == ``HMod.hMod && args.size == 6 then
    return if isNonzeroNumeral args[5]! then none else some "mod_zero"
  if f == ``Inv.inv && args.size == 3 then
    return if isNonzeroNumeral args[2]! then none else some "inv_zero"
  if f == ``HPow.hPow && args.size == 6 then
    let base := args[4]!
    let exponent := args[5]!
    match ← tyKind args[1]! with
    | "real" => return if isNonzeroNumeral base then none else some "real_power"
    | "int" => return if isNonzeroNumeral base then none else some "zpow_zero"
    | "nat" =>
      return if isNonzeroNumeral base || isNonzeroNumeral exponent then none
        else some "zero_pow_zero"
    | _ => return none
  if f == ``Real.log && args.size == 1 then
    return if isNonzeroNumeral args[0]! then none else some "real_log"
  if f == ``Nat.cast && args.size == 3 then
    let a := args[2]!
    -- The checks are nested on purpose: a `←` inside a condition runs before the condition does.
    if a.isAppOfArity ``HSub.hSub 6 then
      if (← tyKind (a.getArg! 0)) == "nat" then return some "cast_of_nat_sub"
    if a.isAppOfArity ``HDiv.hDiv 6 then
      if (← tyKind (a.getArg! 0)) == "nat" then return some "cast_of_nat_div"
    return none
  if f == ``Exists && args.size == 2 then
    -- `∃ x, P x → Q x` is almost always a mistake for `∃ x, P x ∧ Q x`.
    -- The body is an implication if it is a `∀` whose own variable is not used; the variable
    -- bound by `∃` may of course occur in it.
    if let .lam _ _ (.forallE _ _ conclusion _) _ := args[1]! then
      if !conclusion.hasLooseBVar 0 then return some "exists_implies"
    return none
  if f == ``LT.lt && args.size == 4 then
    -- `n < 0` on natural numbers can never hold.
    if (← tyKind args[0]!) == "nat" && args[3]!.nat? == some 0 then return some "nat_lt_zero"
    return none
  match junkFunctions.lookup f with
  | some kind =>
    let arity := (← getConstInfo f).type.getForallBinderNames.length
    return if args.size ≥ arity then some kind else none
  | none => return none

def oneLine (s : String) : String :=
  " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· ≠ ""))

/-- Report every trap in `e`. -/
def scanExpr (decl : Name) (e : Expr) : StateT (Array String) MetaM Unit := do
  let found ← IO.mkRef (#[] : Array String)
  let kinds ← IO.mkRef (#[] : Array String)
  Meta.forEachExpr e fun sub => do
    if let some kind ← classify sub then
      let shown := (← ppExpr sub).pretty 100000
      found.modify (·.push s!"TRAP|{kind}|{decl}|{oneLine shown}")
      kinds.modify (·.push kind)
  -- A table function that occurs without being applied (passed as an argument, say) is not
  -- seen by the walk above; report it by name.
  let seen ← kinds.get
  for c in e.getUsedConstants do
    if let some kind := junkFunctions.lookup c then
      unless seen.contains kind do
        found.modify (·.push s!"TRAP|{kind}|{decl}|{c} (not applied)")
  modify (· ++ (← found.get))

def isUserName (n : Name) : Bool :=
  !n.isInternalDetail && !n.isInternal &&
  n.components.all fun c =>
    let s := c.toString
    !(s.startsWith "_" || s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "proof_")

def run : MetaM Unit := do
  let env ← getEnv
  let mut lines : Array String := #[]
  let mut names : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if scanned.contains env.header.moduleNames[i]! then
      for name in env.header.moduleData[i]!.constNames do
        if isUserName name then names := names.push name
  for name in extraNames do
    names := names.push name
  for name in names.qsort (fun a b => a.toString < b.toString) do
    let info ← getConstInfo name
    match info with
    | .thmInfo t =>
      let (_, found) ← (scanExpr name t.type).run #[]
      lines := lines ++ found
      lines := lines.push s!"DECL|theorem|{name}"
    | .defnInfo d =>
      let (_, found) ← (do scanExpr name d.type; scanExpr name d.value).run #[]
      lines := lines ++ found
      let isPred ← forallTelescope d.type fun xs body => do
        return (body.isProp, xs.size)
      lines := lines.push s!"DECL|def|{name}"
      if isPred.1 then lines := lines.push s!"PRED|{name}|{isPred.2}"
    | .opaqueInfo _ => lines := lines.push s!"HIDDEN|{name}"
    | .axiomInfo _ => lines := lines.push s!"HIDDEN|{name}"
    | _ => pure ()
  let mut seen : Std.HashSet String := {}
  for l in lines do
    unless seen.contains l do
      seen := seen.insert l
      IO.println l

end TrapScan

#eval TrapScan.run
