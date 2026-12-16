module

public import LeanQbe.T.Wasm.BulkLowerCore
public import LeanQbe.T.Wasm.BulkLowerWf
public import LeanQbe.T.Wasm.BulkLowerSupport
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.PeelTactics
meta import Lean.Meta.Match.MatcherApp.Basic
meta import LeanQbe.T.Wasm.BulkLowerCore
meta import LeanQbe.T.Wasm.BulkLowerWf
meta import LeanQbe.T.Wasm.BulkLowerSupport
meta import LeanQbe.T.Module

/-!
# Proof Automation for WebAssembly Lowering & Memory Safety (`LeanQbe.T.Wasm.WasmTactics`)

Centralizes reusable proof automation for `LeanQbe.T.Wasm`:
* `[grind =]` / `[grind →]` attribute packs for `VStack` operations, `maskGet`, `CheckedBnd`,
  `SValRel`, and monotonicity lemmas (`ArgRel.mono`, `TRel_ArgRel_mono`, `LabsRel.mono`,
  `StkRel.mono`, `LabRel.mono`).
* `wasm_trap` and recursive `wasm_pop_all` tactics peeling nested `Option`/`List`/`if` guards
  across `Wf`, `TFlat.supportsSource`, `wp`, `callsOk`, and `take_eq` goals.
* `expr_congr!` automating `congrArg`/`funext` congruences on `Expr` and `Blocks`.
* `wasm_seq_fused!` unifying fused `next` instruction dispatch across `Lower*` and `Safety*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

/-! ## 1. `grind` Attribute Packs (`VStack`, `maskGet`, `CheckedBnd`, Monotonicity) -/

@[grind =] public theorem popAny_cons (t : Option WValTy) (rest : List (Option WValTy))
    (u : Bool) : popAny ⟨t :: rest, u⟩ = some (t, ⟨rest, u⟩) := rfl
@[grind =] public theorem popAny_nil (u : Bool) :
    popAny ⟨[], u⟩ = if u then some (none, ⟨[], u⟩) else none := rfl
@[grind =] public theorem popExpect_some (e t : WValTy) (rest : List (Option WValTy))
    (u : Bool) : popExpect e ⟨some t :: rest, u⟩ = if t == e then some ⟨rest, u⟩ else none := rfl
@[grind =] public theorem popExpect_none (e : WValTy) (rest : List (Option WValTy))
    (u : Bool) : popExpect e ⟨none :: rest, u⟩ = some ⟨rest, u⟩ := rfl
@[grind =] public theorem popExpect_nil (e : WValTy) (u : Bool) :
    popExpect e ⟨[], u⟩ = if u then some ⟨[], u⟩ else none := rfl
@[grind =] public theorem popListRev_nil (s : VStack) : popListRev [] s = some s := rfl
@[grind =] public theorem popListRev_cons (t : WValTy) (ts : List WValTy) (s : VStack) :
    popListRev (t :: ts) s = (popExpect t s).bind (popListRev ts) := rfl
@[grind =] public theorem validateEnd_eq (expected : List WValTy) (s : VStack) :
    validateEnd expected s = ((popList expected s).map (·.vals.isEmpty)).getD false := by
  dsimp only [validateEnd]; cases popList expected s <;> rfl
@[grind =] public theorem maskGet_nil (i : Nat) : maskGet [] i = false := rfl
@[grind =] public theorem maskGet_zero (b : Bool) (bs : List Bool) : maskGet (b :: bs) 0 = b := rfl
@[grind =] public theorem maskGet_succ (b : Bool) (bs : List Bool) (i : Nat) :
    maskGet (b :: bs) (i + 1) = maskGet bs i := rfl
@[grind =] public theorem lookupLocalAux_nil (i : Nat) : lookupLocalAux [] i = 0 := rfl
@[grind =] public theorem lookupLocalAux_cons (j e : Nat) (rest : List (Nat × Nat)) (i : Nat) :
    lookupLocalAux ((j, e) :: rest) i = if j == i then e else lookupLocalAux rest i := rfl
@[grind =] public theorem recordLocalAux_nil (i e : Nat) :
    recordLocalAux [] i e = [(i, e)] := rfl
@[grind =] public theorem recordLocalAux_cons (j old : Nat) (rest : List (Nat × Nat))
    (i e : Nat) : recordLocalAux ((j, old) :: rest) i e =
      if j == i then (j, max old e) :: rest else (j, old) :: recordLocalAux rest i e := rfl
@[grind =] public theorem invalidateLocalAux_nil (i : Nat) :
    invalidateLocalAux i [] = [] := rfl
@[grind =] public theorem invalidateLocalAux_cons (i j e : Nat) (rest : List (Nat × Nat)) :
    invalidateLocalAux i ((j, e) :: rest) =
      if j == i then invalidateLocalAux i rest else (j, e) :: invalidateLocalAux i rest := rfl
@[grind =] public theorem filterMaskLocals_nil (mask : List Bool) :
    filterMaskLocals mask [] = [] := rfl
@[grind =] public theorem filterMaskLocals_cons (mask : List Bool) (j e : Nat)
    (rest : List (Nat × Nat)) : filterMaskLocals mask ((j, e) :: rest) =
      if maskGet mask j then filterMaskLocals mask rest
      else (j, e) :: filterMaskLocals mask rest := rfl

attribute [grind =]
  popList pushList
  CheckedBnd.empty CheckedBnd.lookupLocal CheckedBnd.recordLocal
  CheckedBnd.recordConst CheckedBnd.invalidate

attribute [grind →]
  SValRel.bndTarget_eq SValRel.i32Origin_eq

attribute [grind <=]
  ArgRel.mono TRel_ArgRel_mono SValRel.mono StkRel.mono LabRel.mono LabsRel.mono

/-! ## 2. Trap Closing, Recursive Option/Guard Peeling, and Congruence Tactics -/

public section

/-- Close any trap, `none`, `false`, `trivial`, or `rfl` branch across `Wf`, `supportsSource`,
`wp`, `callsOk`, and `take_eq` goals. -/
syntax (name := wasmTrapTac) "wasm_trap" : tactic
/-- Automatically discharge `congrArg` / `funext` pyramids on `Expr` and `Blocks`. -/
syntax (name := exprCongrTac) "expr_congr!" : tactic
/-- Execute one outer `if` membrane guard or `Option` pop/lookup peel step. -/
syntax (name := wasmPeelStepTac) "wasm_peel_step" : tactic
/-- Recursively peel outer `if` membrane guards and `Option` pops/lookups, discharging all
`none`/`false` trap branches via `wasm_trap`. -/
syntax (name := wasmPopAllTac) "wasm_pop_all" : tactic
/-- Unified fused `next` instruction dispatcher inside `lowerSeq_*_aux`. -/
syntax (name := wasmSeqFusedTac)
  "wasm_seq_fused!" fcRecipeArg "," Lean.Parser.Tactic.elimTarget "," ident "," tacticSeq : tactic

fc_simp_set! wasmTrapSimpSet := [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, mkTrapExpr]
fc_recipe! wasmTrapCloseR := "first
  | exact True.intro | exact rfl | assumption | exact ‹_› | exact htrap | exact htrap _ _
  | (apply mkTrapExpr_wf; assumption) | (apply mkTrapExpr_ss; assumption)"
fc_recipe! wasmTrapR := "(try dsimp only); first
  | frecipe LeanQbe.T.Wasm.wasmTrapCloseR
  | (fsimp [wasmTrapSimpSet]; frecipe LeanQbe.T.Wasm.wasmTrapCloseR)
  | (simp_all only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte];
     frecipe LeanQbe.T.Wasm.wasmTrapCloseR)"
fc_recipe! exprCongrR := "repeat' first | rfl | assumption |
  (apply funext; intro _; frecipe LeanQbe.T.Wasm.exprCongrR) | congr 1"
fc_recipe! wasmPopAllR := "repeat wasm_peel_step"
fc_recipe! wasmDsimpR := "try dsimp only"
fc_recipe! wasmCasesPostR := "(focus (wasm_trap; done)); try dsimp only"
fc_recipe! wasmRelPostR :=
  "(focus ((simp [_hn1, _hn2] <;> wasm_trap); done)); simp only [_hp1, _hp2]; try dsimp only"
fc_recipe! wasmRel4R := "
  rcases _hrel with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, _, _⟩
  frecipe LeanQbe.T.Wasm.wasmRelPostR"
fc_recipe! wasmRel5R := "
  rcases _hrel with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _, _hp1, _hp2, _, _⟩
  frecipe LeanQbe.T.Wasm.wasmRelPostR"
fc_recipe! wasmRel2R := "
  rcases _hrel with ⟨_hn1, _hn2⟩ | ⟨_, _, _hp1, _hp2, _⟩
  frecipe LeanQbe.T.Wasm.wasmRelPostR"
fc_recipe! wasmRel0R := "
  rcases _hrel with ⟨_hn1, _hn2⟩ | ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _hp1, _hp2, _⟩
  frecipe LeanQbe.T.Wasm.wasmRelPostR"
fc_recipe! wasmIteWfR (hm) :=
  "(focus ((simp [$hm] <;> wasm_trap); done)); simp only [$hm, ↓reduceIte]"
fc_recipe! wasmIteR (hm) := "
  (focus (simp only [$hm, Bool.false_eq_true, ↓reduceIte]; wasm_trap; done))
  simp only [$hm, ↓reduceIte]"
fc_recipe! wasmAndSplitR (h) := "simp only [Bool.and_eq_true] at $h"
fc_recipe! wasmSeqFbR (hfb) := "first | exact $hfb _ | exact $hfb _ _ _"

end

meta section

open Lean Meta Elab Tactic

private def wasmRunRecipe (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent (`LeanQbe.T.Wasm ++ nm)) args

private def findLocalPred (p : Lean.Expr → MetaM Bool) : MetaM (Option FVarId) := do
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← p (← instantiateMVars ldecl.type) then return some ldecl.fvarId
  return none

private def extractPrimaryExpr (tgt : Lean.Expr) : Option (Name × Lean.Expr) :=
  let t := tgt.consumeMData; let args := t.getAppArgs
  if t.isAppOf ``LeanQbe.T.Wf && args.size ≥ 2 then some (``LeanQbe.T.Wf, args[args.size - 2]!)
  else if t.isAppOfArity ``Eq 3 then
    if args[0]!.consumeMData.isAppOf ``Bool && args[2]! == mkConst ``Bool.true then
      let lhs := args[1]!.consumeMData; let lArgs := lhs.getAppArgs
      if lhs.isAppOf ``LeanQbe.T.TFlat.supportsSource && lArgs.size ≥ 1 then
        let tf := lArgs[lArgs.size - 1]!.consumeMData; let tArgs := tf.getAppArgs
        if tf.isAppOf ``LeanQbe.T.toTFlat && tArgs.size ≥ 3 then
          some (``LeanQbe.T.TFlat.supportsSource, tArgs[tArgs.size - 3]!)
        else none
      else none
    else some (``Eq, args[1]!)
  else if t.isAppOf ``LeanQbe.T.wp && args.size ≥ 2 then some (``LeanQbe.T.wp, args[args.size - 2]!)
  else if t.isAppOf ``LeanQbe.T.Expr.callsOk && args.size ≥ 1 then
    some (``LeanQbe.T.Expr.callsOk, args[args.size - 1]!)
  else none

private def findRelFor (pred : Lean.Expr → Bool) (target : Lean.Expr) : MetaM (Option FVarId) := do
  let target := (← instantiateMVars target).consumeMData
  findLocalPred fun ty => do
    let ty := ty.consumeMData; let args := ty.getAppArgs
    return pred ty && args.size ≥ 2 && (args[args.size - 2]!.consumeMData == target)

private def isStkRelTy (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``StkRel ||
    (ty.isAppOf ``ListRel && ty.getAppArgs.any fun a => a.consumeMData.isAppOf ``SValRel)

private partial def unwrapNestedDiscr (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Option.some 2 then unwrapNestedDiscr e.getAppArgs[1]!
  else if e.isAppOfArity ``Prod.mk 4 then
    let snd := e.getAppArgs[3]!.consumeMData
    if snd.isFVar || snd.isAppOf ``Prod.mk || snd.isAppOf ``List.cons then unwrapNestedDiscr snd
    else e
  else if e.isAppOfArity ``List.cons 3 then unwrapNestedDiscr e.getAppArgs[2]!
  else e

private def getDiscrs (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``Option.casesOn || e.isAppOf ``List.casesOn then
    let args := e.getAppArgs
    if args.size ≥ 3 then return #[unwrapNestedDiscr args[2]!]
  if let some ma ← Meta.matchMatcherApp? e then return ma.discrs.map unwrapNestedDiscr
  return #[]

private def evalCasesTrap (scrut : Lean.Expr) : TacticM Unit := do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  let sgs ←
    if scrut.isFVar then g.cases scrut.fvarId!
    else let (fvs, g1) ← g.generalize #[{ expr := scrut }]; g1.cases fvs[0]!
  setGoals (sgs.toList.map (·.mvarId))
  wasmRunRecipe `wasmCasesPostR
  setGoals ((← getGoals) ++ tail)

private def evalPeelRel (relExpr : Lean.Expr) (recipeNm : Name) : TacticM Unit := do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  let (_, g1) ← (← g.assert `_hrel (← g.withContext (inferType relExpr)) relExpr).intro1P
  setGoals [g1]; wasmRunRecipe recipeNm
  setGoals ((← getGoals) ++ tail)

private def peelWfScrut (scrut : Lean.Expr) : TacticM Bool := do
  let scrut := scrut.consumeMData
  let args := scrut.getAppArgs
  if scrut.isAppOfArity ``pop32 2 || scrut.isAppOfArity ``pop64 2 then
    if let some fv ← findRelFor isStkRelTy args[1]! then
      evalPeelRel (← mkAppM (if scrut.isAppOf ``pop32 then ``pop32_rel else ``pop64_rel)
        #[.fvar fv]) `wasmRel4R; return true
  if scrut.isAppOfArity ``popExpectS 3 || scrut.isAppOfArity ``popArgsAux 3 then
    if let some fv ← findRelFor isStkRelTy args[2]! then
      evalPeelRel (← mkAppM (if scrut.isAppOf ``popExpectS then ``popExpectS_rel
        else ``popArgsAux_rel) #[args[1]!, .fvar fv]) `wasmRel4R; return true
  if scrut.isAppOfArity ``pop32WithOrigin 2 then
    if let some fv ← findRelFor isStkRelTy args[1]! then
      evalPeelRel (← mkAppM ``pop32WithOrigin_rel #[.fvar fv]) `wasmRel5R; return true
  if scrut.isAppOfArity ``getLocal 4 then
    if let some fv ← findRelFor (·.isAppOf ``LeanQbe.T.TRel) args[2]! then
      evalPeelRel (← mkAppM ``getLocal_rel #[args[1]!, args[3]!, .fvar fv]) `wasmRel2R; return true
  if scrut.isAppOfArity ``setLocal 5 then
    if let some fLocs ← findRelFor (·.isAppOf ``LeanQbe.T.TRel) args[2]! then
      let sv := args[4]!.consumeMData
      if let some fSv ← findLocalPred fun ty => do
          let ty := ty.consumeMData
          return ty.isAppOf ``SValRel && ty.getAppArgs.any (·.consumeMData == sv) then
        evalPeelRel (← mkAppM ``setLocal_rel #[args[1]!, args[3]!, .fvar fLocs, .fvar fSv])
          `wasmRel2R; return true
  if scrut.isAppOf ``GetElem?.getElem? && args.size ≥ 7 then
    if let some fLabs ← findRelFor (·.isAppOf ``LabsRel) args[5]! then
      evalPeelRel (← mkAppM ``LabsRel_getElem?_rel #[.fvar fLabs, args[6]!]) `wasmRel0R; return true
  if (← inferType scrut).consumeMData.isAppOf ``List then
    if let some fStk ← findRelFor isStkRelTy scrut then
      return ← tryTactic (evalCasesTrap (.fvar fStk))
  if (scrut.isAppOf ``WBlockTy.resolve || scrut.isAppOf ``GetElem?.getElem?) && scrut.hasFVar then
    evalCasesTrap scrut; return true
  return false

private def evalByCasesIte (hm : Name) (cond : Lean.Expr) (wfMode : Bool) : TacticM Unit := do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  let (gPos, gNeg) ← g.withContext do
    match ← synthInstance? (← mkAppM ``Decidable #[cond]) with
    | some dec => g.byCasesDec cond dec hm
    | none => g.byCases cond hm
  setGoals [gNeg.mvarId, gPos.mvarId]
  wasmRunRecipe (if wfMode then `wasmIteWfR else `wasmIteR) #[mkIdent hm]
  setGoals ((← getGoals) ++ tail)

private def peelOneWf (e : Lean.Expr) : TacticM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then evalByCasesIte `hm e.getAppArgs[1]! true; return true
  for scrut in ← getDiscrs e do if ← peelWfScrut scrut then return true
  return false

private def unaryScrutFns : List Name := [
  ``pop32, ``pop64, ``popExpectS, ``popArgsAux, ``pop32WithOrigin, ``popAny,
  ``getLocal, ``setLocal, ``WBlockTy.resolve, ``GetElem?.getElem?
]

private def peelUnaryScrut (keepEq : Bool) (scrut : Lean.Expr) : TacticM Bool := do
  let scrut := scrut.consumeMData
  if unaryScrutFns.any (scrut.isAppOf ·) then
    let g :: tail ← getGoals | return false
    let before ← g.withContext getLCtx
    let (fvs, g1) ← g.generalize #[{ expr := scrut, hName? := if keepEq then some `_hp else none }]
    let sgs ← g1.cases fvs[0]!
    let some sg0 := sgs[0]? | return false
    setGoals [sg0.mvarId]; wasmRunRecipe `wasmTrapR
    unless (← getGoals).isEmpty do throwError "peelUnaryScrut: trap branch not closed"
    setGoals (sgs.toList.tail.map (·.mvarId))
    for _ in [:6] do
      let found ← withMainContext do
        let mut res : Option FVarId := none
        for decl in ← getLCtx do
          if !decl.isImplementationDetail && !before.contains decl.fvarId then
            if (← Meta.whnf decl.type).consumeMData.isAppOf ``Prod then
              res := some decl.fvarId; break
        return res
      let some fv := found | break
      replaceMainGoal ((← withMainContext do (← getMainGoal).cases fv).map (·.mvarId) |>.toList)
    wasmRunRecipe `wasmDsimpR; setGoals ((← getGoals) ++ tail); return true
  if scrut.hasFVar && (← inferType scrut).consumeMData.isAppOf ``List then
    return ← tryTactic (evalCasesTrap scrut)
  return false

private def trySubstHmem (hmem : FVarId) (hmfName : Name) (splitAnd : Bool) : TacticM Bool := do
  let st ← saveState
  try
    if splitAnd then wasmRunRecipe `wasmAndSplitR #[mkIdent hmfName]
    let g ← getMainGoal
    let g' ← g.withContext do
      let some d := (← getLCtx).findFromUserName? hmfName | throwError "no hmf"
      let rhs ← if splitAnd then mkAppM ``And.left #[d.toExpr] else pure d.toExpr
      let pf ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[.fvar hmem], rhs]
      let (hhm, g1) ← (← g.assert `_hhm (← inferType pf) pf).intro1
      return (← observing? (Meta.subst g1 hhm)).getD g1
    replaceMainGoal [g']; return true
  catch _ => restoreState st; return false

private def peelOneUnary (mode : Name) (e : Lean.Expr) : TacticM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then
    let cond := e.getAppArgs[1]!
    if mode == ``LeanQbe.T.wp then
      if let some hmem ← findLocalPred fun ty => do
          let ty := ty.consumeMData
          return ty.isAppOfArity ``Eq 3 &&
            ty.getAppArgs[1]!.consumeMData.isAppOf ``WLowerCtx.hasMem then
        evalByCasesIte `_hmf cond false
        if !(← trySubstHmem hmem `_hmf false) then let _ ← trySubstHmem hmem `_hmf true
        return true
    evalByCasesIte `_hm cond false; return true
  let keepEq := mode == ``LeanQbe.T.wp || mode == ``LeanQbe.T.Expr.callsOk
  for scrut in ← getDiscrs e do if ← peelUnaryScrut keepEq scrut then return true
  return false

private def fusedCtors : List Name := [``WInstr.br_if, ``WInstr.select, ``WInstr.if_]

@[tactic wasmTrapTac] public def evalWasmTrap : Tactic := fun _ => wasmRunRecipe `wasmTrapR
@[tactic exprCongrTac] public def evalExprCongr : Tactic := fun _ => wasmRunRecipe `exprCongrR
@[tactic wasmPopAllTac] public def evalWasmPopAll : Tactic := fun _ => wasmRunRecipe `wasmPopAllR

@[tactic wasmPeelStepTac] public def evalWasmPeelStep : Tactic := fun _ => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let some (mode, expr) := extractPrimaryExpr tgt | failure
  let expr := expr.consumeMData.headBeta
  unless ← (if mode == ``LeanQbe.T.Wf then peelOneWf expr else peelOneUnary mode expr) do failure

@[tactic wasmSeqFusedTac] public def evalWasmSeqFused : Tactic := fun stx => do
  let (hfbStx, restStx, rest'Name, tacStx) := (stx[1], stx[3], stx[5].getId, stx[7])
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  let some [g1, g2] ← splitTarget? g | throwError "wasm_seq_fused!: split failed"
  setGoals [g2]; wasmRunRecipe `wasmSeqFbR #[hfbStx]
  let rem ← getGoals
  let restTerm : Term := ⟨if restStx.getNumArgs ≥ 2 then restStx[1] else restStx⟩
  let restE ← g1.withContext (Term.elabTerm restTerm none)
  let alts := #[{}, { varNames := [`next, rest'Name] }]
  let sgs ←
    if restE.isFVar then g1.cases restE.fvarId! alts
    else let (fvs, g1') ← g1.generalize #[{ expr := restE }]; g1'.cases fvs[0]! alts
  let [sgNil, sgCons] := sgs.toList | throwError "wasm_seq_fused!: expected List"
  setGoals [sgNil.mvarId]; wasmRunRecipe `wasmSeqFbR #[hfbStx]
  let mut out ← getGoals
  for sg in ← sgCons.mvarId.cases sgCons.fields[0]!.fvarId! do
    setGoals [sg.mvarId]
    if sg.ctorName.any (fusedCtors.contains ·) then wasmRunRecipe `wasmDsimpR; evalTactic tacStx
    else wasmRunRecipe `wasmSeqFbR #[hfbStx]
    out := out ++ (← getGoals)
  setGoals (out ++ rem ++ tail)

end

end LeanQbe.T.Wasm
