/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public meta import Lean.Elab.Tactic
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public meta import Lean.Elab.Tactic.Grind.Basic
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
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

private def isScalarCarrier (α0 : Lean.Expr) : MetaM Bool := do
  let check (α : Lean.Expr) : Bool :=
    let fn := α.consumeMData.getAppFn
    fn.isConstOf ``Nat || fn.isConstOf ``Int || fn.isConstOf ``Bool ||
    fn.isConstOf ``BitVec || fn.isConstOf ``Fin || fn.isConstOf ``UInt8 ||
    fn.isConstOf ``UInt16 || fn.isConstOf ``UInt32 || fn.isConstOf ``UInt64 ||
    fn.isConstOf ``USize
  if check α0 then return true
  return check (← whnfR α0)

private partial def isScalarProp (e0 : Lean.Expr) (fuel : Nat := 24) : MetaM Bool := do
  if fuel == 0 then return false
  let check (e : Lean.Expr) : MetaM (Option Bool) := do
    let e := e.consumeMData
    if e.isConstOf ``False || e.isConstOf ``True then return some true
    if e.isAppOfArity ``Not 1 then
      return some (← isScalarProp (e.getArg! 0) (fuel - 1))
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      if !(← isScalarProp (e.getArg! 0) (fuel - 1)) then return some false
      return some (← isScalarProp (e.getArg! 1) (fuel - 1))
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
      return some (← isScalarCarrier (e.getArg! 0))
    if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
        e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then
      return some (← isScalarCarrier (e.getArg! 0))
    if e.isAppOfArity ``Nat.lt 2 || e.isAppOfArity ``Nat.le 2 then
      return some true
    if let .forallE _ dom body _ := e then
      if body.hasLooseBVars then return some false
      if !(← isScalarProp dom (fuel - 1)) then return some false
      return some (← isScalarProp body (fuel - 1))
    return none
  if let some res ← check e0 then return res
  let eW ← whnfR e0
  if eW != e0 then
    if let some res ← check eW then return res
  return false

private partial def collectScalarConjuncts (ty proof : Lean.Expr) (depth : Nat := 6) :
    MetaM (Array (Lean.Expr × Lean.Expr)) := do
  if depth == 0 then return #[]
  if ← isScalarProp ty then
    return #[(ty, proof)]
  let tyC := ty.consumeMData
  if tyC.isAppOfArity ``And 2 then
    let lTy := tyC.getArg! 0
    let rTy := tyC.getArg! 1
    let lPf ← mkAppM ``And.left #[proof]
    let rPf ← mkAppM ``And.right #[proof]
    let lArr ← collectScalarConjuncts lTy lPf (depth - 1)
    let rArr ← collectScalarConjuncts rTy rPf (depth - 1)
    return lArr ++ rArr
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

public def evalKbvOmegaImpl (maskSimproc : Name) : TacticM Unit := do
  let g0 ← introLeadingLets (← getMainGoal)
  let g1 ← pruneToScalarGoal g0
  replaceMainGoal [g1]
  let tgt ← g1.withContext (instantiateMVars (← g1.getType))
  if isFastWnfTarget tgt then
    let saved ← saveState
    try
      evalTactic (← `(tactic| wnf_omega))
      if (← getUnsolvedGoals).isEmpty then return
      restoreState saved
    catch _ =>
      restoreState saved
  let saved2 ← saveState
  try
    evalTactic (← `(tactic|
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *); omega)))
    if (← getUnsolvedGoals).isEmpty then return
    restoreState saved2
  catch _ =>
    restoreState saved2
  let spIdent := mkIdent maskSimproc
  evalTactic (← `(tactic| (try dsimp only at *)))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| (try simp -implicitDefEqProofs only [
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    LeanQbe.T.bv_toNat_and_two_pow_sub_one, Nat.and_two_pow_sub_one_eq_mod,
    $spIdent:ident, Nat.reduceMod, Nat.reducePow, bitvec_to_nat] at *)))
  let remGoals ← getUnsolvedGoals
  for g in remGoals do
    setGoals [g]
    evalTactic (← `(tactic| omega))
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
