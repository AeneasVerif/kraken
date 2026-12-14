/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
public meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# Kissat Algebraic `BitVec` Tactic Engine (`Proofs.Lib.KissatBvKitTactics`)

Internal `meta` implementation of `kbv_omega`:
1. Extracts scalar conjuncts from mixed `And` hypotheses and clears all non-scalar local proof
   hypotheses (`Mem 64`, `⋆`, `wp`, `FullHdr`/`ArrVals` invariants, `CNF`, and quantified `List`
   invariants) via `tryClearMany` before normalization.
2. Runs `wnf_omega` as a closed-form algebraic fast-path (`@[wnf]` / `@[wnf_wrap]` + relevance
   `Omega`), falling back to `bv_toNat` normalization + `omega` strictly on the pruned scalar
   context so `Simp` never traverses spatial or quantified hypotheses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

meta section

open Lean Meta Elab Tactic

private def scalarCarriers : List Name :=
  [``Nat, ``Int, ``Bool, ``BitVec, ``Fin, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]

private def isScalarCarrier (α0 : Lean.Expr) : MetaM Bool := do
  let check (α : Lean.Expr) := scalarCarriers.any α.consumeMData.getAppFn.isConstOf
  if check α0 then return true else return check (← whnfR α0)

private partial def isScalarProp (e0 : Lean.Expr) (fuel : Nat := 24) : MetaM Bool := do
  if fuel == 0 then return false
  let check (e : Lean.Expr) : MetaM (Option Bool) := do
    let e := e.consumeMData
    if e.isConstOf ``False || e.isConstOf ``True ||
        e.isAppOfArity ``Nat.lt 2 || e.isAppOfArity ``Nat.le 2 then return some true
    if e.isAppOfArity ``Not 1 then return some (← isScalarProp (e.getArg! 0) (fuel - 1))
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      return some ((← isScalarProp (e.getArg! 0) (fuel - 1)) &&
        (← isScalarProp (e.getArg! 1) (fuel - 1)))
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 || e.isAppOfArity ``LT.lt 4 ||
        e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then
      return some (← isScalarCarrier (e.getArg! 0))
    if let .forallE _ dom body _ := e then
      if body.hasLooseBVars then return some false
      return some ((← isScalarProp dom (fuel - 1)) && (← isScalarProp body (fuel - 1)))
    return none
  if let some res ← check e0 then return res
  let eW ← whnfR e0
  if eW != e0 then if let some res ← check eW then return res
  return false

private partial def collectScalarConjuncts (ty proof : Lean.Expr) (depth : Nat := 6) :
    MetaM (Array (Lean.Expr × Lean.Expr)) := do
  if depth == 0 then return #[]
  if ← isScalarProp ty then return #[(ty, proof)]
  let tyC := ty.consumeMData
  if tyC.isAppOfArity ``And 2 then
    return (← collectScalarConjuncts (tyC.getArg! 0) (← mkAppM ``And.left #[proof]) (depth - 1)) ++
      (← collectScalarConjuncts (tyC.getArg! 1) (← mkAppM ``And.right #[proof]) (depth - 1))
  return #[]

private partial def collectFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectFVars a (collectFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFVars b (collectFVars t acc)
  | .letE _ t v b _ => collectFVars b (collectFVars v (collectFVars t acc))
  | .mdata _ b | .proj _ _ b => collectFVars b acc
  | _ => acc

private def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet := Id.run do
  let mut closed := seeds
  let mut stack := seeds.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some d := lctx.find? fid then
      for f in collectFVars d.type (if d.isLet then collectFVars d.value {} else {}) do
        if !closed.contains f then
          closed := closed.insert f
          stack := stack.push f
  return closed

/-- Project scalar conjuncts from mixed `And` hypotheses and clear all non-scalar proof
hypotheses not referenced by the target or kept scalar facts. -/
public def pruneToScalarGoal (mvar0 : MVarId) : MetaM MVarId := do
  let extraHyps ← mvar0.withContext do
    let mut out : Array Hypothesis := #[]
    let mut idx : Nat := 0
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isAuxDecl || d.isLet then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      if !(← isScalarProp ty) && ty.consumeMData.isAppOfArity ``And 2 then
        let conjs ← collectScalarConjuncts ty d.toExpr
        for (cTy, cPf) in conjs do
          out := out.push {
            userName := Name.mkSimple s!"_kbv_sc_{idx}"
            type := cTy
            value := cPf
          }
          idx := idx + 1
    pure out
  let mvar ←
    if extraHyps.isEmpty then pure mvar0
    else Prod.snd <$> mvar0.assertHypotheses extraHyps
  mvar.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvar.getType)
    let mut seeds := collectFVars tgt {}
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      if d.binderInfo == .instImplicit then
        seeds := seeds.insert d.fvarId
      else
        let ty ← instantiateMVars d.type
        if (← isProp ty) && (← isScalarProp ty) then
          seeds := seeds.insert d.fvarId
    let keep := depClosure lctx seeds
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then
        toClear := toClear.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

private partial def introLeadingLets (g0 : MVarId) : MetaM MVarId := do
  let tgt := (← g0.withContext (instantiateMVars (← g0.getType))).cleanupAnnotations
  if let .letE _ _ val body _ := tgt then
    let g1 ← g0.withContext (g0.replaceTargetDefEq (body.instantiate1 val))
    introLeadingLets g1
  else
    return g0

private def isFastWnfConst (nm : Name) : Bool :=
  nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``And ||
  nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
  nm == ``Nat.lt || nm == ``Nat.le || nm == ``Nat || nm == ``BitVec || nm == ``Bool ||
  nm == ``Bool.true || nm == ``Bool.false ||
  nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul ||
  nm == ``HDiv.hDiv || nm == ``HMod.hMod || nm == ``HAnd.hAnd ||
  nm == ``HOr.hOr || nm == ``HXor.hXor ||
  nm == ``HShiftLeft.hShiftLeft || nm == ``HShiftRight.hShiftRight ||
  nm == ``Complement.complement || nm == ``OfNat.ofNat ||
  nm == ``BitVec.toNat || nm == ``BitVec.ofNat || nm == ``BitVec.setWidth ||
  nm == ``BitVec.ult || nm == ``BitVec.ule || nm == ``List.length ||
  (`inst).isPrefixOf nm || (`Nat.inst).isPrefixOf nm || (`BitVec.inst).isPrefixOf nm

private def isFastWnfTarget (tgt : Lean.Expr) : Bool :=
  (tgt.find? fun
    | .const nm _ => !isFastWnfConst nm
    | _ => false).isNone

public def natAndMaskSimprocImpl : Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  unless e0.isAppOfArity ``HAnd.hAnd 6 do return .continue
  let x := e0.getArg! 4
  let cE := e0.getArg! 5
  let some c ← Meta.getNatValue? cE | return .continue
  let kp1 := c + 1
  let k := Nat.log2 kp1
  unless 2 ^ k == kp1 do return .continue
  let rhs ← mkAppM ``HMod.hMod #[x, mkNatLit kp1]
  let pf := mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) x (mkNatLit k)
  let eqTy ← mkEq e rhs
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf eqTy) }

private def kbvFallbackConsts : List Name := [
  ``BitVec.ushiftRight_eq', ``BitVec.shiftLeft_eq',
  ``BitVec.toNat_ushiftRight, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_and,
  ``Nat.shiftRight_eq_div_pow, ``Nat.shiftLeft_eq,
  ``LeanQbe.T.bv_toNat_and_two_pow_sub_one, ``Nat.and_two_pow_sub_one_eq_mod
]

private def runBitvecSimpWildcard (extraConsts : List Name := [])
    (extraSimprocs : List Name := []) : TacticM Unit := do
  let mut thms ← Elab.Tactic.Omega.bitvec_to_nat.getTheorems
  for c in extraConsts do thms ← thms.addConst c
  let mut sps : Simp.Simprocs := {}
  if let some pExt ← Simp.getSimprocExtension? `bitvec_to_nat then sps ← pExt.getSimprocs
  for sp in extraSimprocs do sps ← sps.add sp true
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false, implicitDefEqProofs := false })
    (simpTheorems := #[thms])
  try let _ ← simpLocation ctx #[sps] none .wildcard catch _ => pure ()

private def tryCloseKbv (tac : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  try tac; if (← getUnsolvedGoals).isEmpty then return true else restoreState saved; return false
  catch _ => restoreState saved; return false

public def evalKbvOmegaImpl (maskSimproc : Name) : TacticM Unit := do
  let g1 ← pruneToScalarGoal (← introLeadingLets (← getMainGoal))
  replaceMainGoal [g1]
  if isFastWnfTarget (← g1.withContext (instantiateMVars (← g1.getType))) then
    if ← tryCloseKbv (FC.Wnf.evalTacWnfOmega
        (mkNode ``FC.Wnf.tacWnfOmega #[mkAtom "wnf_omega", mkNullNode])) then return
  if ← tryCloseKbv (do
      runBitvecSimpWildcard; if !(← getUnsolvedGoals).isEmpty then Elab.Tactic.Omega.omegaDefault)
    then return
  let dCtx ← Simp.mkContext (config := { failIfUnchanged := false })
  try dsimpLocation dCtx #[] .wildcard catch _ => pure ()
  if (← getUnsolvedGoals).isEmpty then return
  runBitvecSimpWildcard kbvFallbackConsts [maskSimproc, `Nat.reduceMod, `Nat.reducePow]
  for g in ← getUnsolvedGoals do setGoals [g]; Elab.Tactic.Omega.omegaDefault
  setGoals []

public def evalGrindKbvOmegaImpl (maskSimproc : Name) :
    Lean.Elab.Tactic.Grind.GrindTacticM Unit := do
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let m1 ← pruneToScalarGoal g.mvarId
  let rem ← Tactic.run m1 (evalKbvOmegaImpl maskSimproc)
  if !rem.isEmpty then
    throwError "kbv_omega: failed to close goal"
  Lean.Elab.Tactic.Grind.replaceMainGoal []

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
