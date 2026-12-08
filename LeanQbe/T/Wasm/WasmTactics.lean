module

public import LeanQbe.T.Wasm.BulkLower
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.PeelTactics
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import LeanQbe.T.Wasm.BulkLower

/-!
# Proof Automation for WebAssembly Lowering & Memory Safety (`LeanQbe.T.Wasm.WasmTactics`)

Centralizes reusable proof automation for `LeanQbe.T.Wasm`:
* `[grind =]` / `[grind →]` attribute packs for `VStack` operations, `maskGet`, `CheckedBnd`,
  `SValRel`, and monotonicity lemmas (`ArgRel.mono`, `TRel_ArgRel_mono`, `LabsRel.mono`,
  `StkRel.mono`, `LabRel.mono`).
* `wasm_trap` and recursive `wasm_pop_all` tactics peeling nested `Option`/`List`/`if` guards
  across `Wf`, `TFlat.supportsSource`, `wp`, `callsOk`, and `take_eq` goals.
* `expr_congr!` automating `congrArg`/`funext` congruences on `Expr` and `Blocks`.
* `wasm_dispatch!` and `wasm_seq_dispatch!` unifying the `5×` 25-constructor `WInstr` case splits
  and `5×` `List WInstr` strong-induction dispatch across `Lower.lean` and `Safety.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

/-! ## 1. `grind` Attribute Packs (`VStack`, `maskGet`, `CheckedBnd`, Monotonicity) -/

attribute [grind =]
  popAny popExpect popListRev popList pushList validateEnd
  maskGet lookupLocalAux recordLocalAux invalidateLocalAux filterMaskLocals
  CheckedBnd.empty CheckedBnd.lookupLocal CheckedBnd.recordLocal
  CheckedBnd.recordConst CheckedBnd.invalidate

attribute [grind →]
  SValRel.bndTarget_eq SValRel.i32Origin_eq

attribute [grind <=]
  ArgRel.mono TRel_ArgRel_mono SValRel.mono StkRel.mono LabRel.mono LabsRel.mono

/-! ## 2. Trap Closing, Recursive Option/Guard Peeling, and Congruence Tactics -/

/-- Close any trap, `none`, `false`, `trivial`, or `rfl` branch across `Wf`, `supportsSource`,
`wp`, `callsOk`, and `take_eq` goals. -/
macro "wasm_trap" : tactic => `(tactic| (
  (try dsimp only)
  first
  | exact True.intro
  | exact rfl
  | assumption
  | exact ‹_›
  | exact htrap
  | exact htrap _ _
  | (apply mkTrapExpr_wf; assumption)
  | (apply mkTrapExpr_ss; assumption)
  | (simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, mkTrapExpr]
     first
     | exact True.intro
     | exact rfl
     | exact htrap
     | exact htrap _ _
     | assumption
     | (apply mkTrapExpr_wf; assumption)
     | (apply mkTrapExpr_ss; assumption))
  | (simp_all only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
     first
     | exact True.intro
     | exact rfl
     | exact htrap
     | exact htrap _ _
     | assumption
     | (apply mkTrapExpr_wf; assumption)
     | (apply mkTrapExpr_ss; assumption))))

/-- Automatically discharge `congrArg` / `funext` pyramids on `Expr` and `Blocks`. -/
syntax "expr_congr!" : tactic

macro_rules
  | `(tactic| expr_congr!) => `(tactic| (
      repeat' first
      | rfl
      | assumption
      | (apply funext; intro _; expr_congr!)
      | congr 1))

section MetaTactics

open Lean Meta Elab Tactic

private meta def isNamedApp (e : Lean.Expr) (nm : Name) : Bool :=
  e.consumeMData.isAppOf nm

private meta def findLocalPred (p : Lean.Expr → MetaM Bool) : MetaM (Option FVarId) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let ty ← instantiateMVars ldecl.type
      if ← p ty then
        return some ldecl.fvarId
  return none

private meta def extractPrimaryExpr (tgt : Lean.Expr) : Option (Name × Lean.Expr) :=
  let t := tgt.consumeMData
  let args := t.getAppArgs
  if t.isAppOf ``LeanQbe.T.Wf && args.size ≥ 2 then
    some (``LeanQbe.T.Wf, args[args.size - 2]!)
  else if t.isAppOfArity ``Eq 3 then
    if args[0]!.consumeMData.isAppOf ``Bool && args[2]! == mkConst ``Bool.true then
      let lhs := args[1]!.consumeMData
      let lArgs := lhs.getAppArgs
      if lhs.isAppOf ``LeanQbe.T.TFlat.supportsSource && lArgs.size ≥ 1 then
        let tf := lArgs[lArgs.size - 1]!.consumeMData
        let tArgs := tf.getAppArgs
        if tf.isAppOf ``LeanQbe.T.toTFlat && tArgs.size ≥ 3 then
          some (``LeanQbe.T.TFlat.supportsSource, tArgs[tArgs.size - 3]!)
        else none
      else none
    else
      some (``Eq, args[1]!)
  else if t.isAppOf ``LeanQbe.T.wp && args.size ≥ 2 then
    some (``LeanQbe.T.wp, args[args.size - 2]!)
  else if t.isAppOf ``LeanQbe.T.Expr.callsOk && args.size ≥ 1 then
    some (``LeanQbe.T.Expr.callsOk, args[args.size - 1]!)
  else
    none

private meta def runTrap : TacticM Unit := do
  evalTactic (← `(tactic| wasm_trap))

private meta def findStkRel (stk : Lean.Expr) : MetaM (Option FVarId) := do
  let stk := (← instantiateMVars stk).consumeMData
  findLocalPred fun ty => do
    let ty := ty.consumeMData
    let args := ty.getAppArgs
    let isStk := ty.isAppOf ``StkRel ||
      (ty.isAppOf ``ListRel && args.any fun a =>
        let a := a.consumeMData
        a.isAppOf ``SValRel)
    return isStk && args.size ≥ 2 && (args[args.size - 2]!.consumeMData == stk)

private meta def findTRel (locs : Lean.Expr) : MetaM (Option FVarId) := do
  let locs := (← instantiateMVars locs).consumeMData
  findLocalPred fun ty => do
    let ty := ty.consumeMData
    let args := ty.getAppArgs
    return ty.isAppOf ``LeanQbe.T.TRel && args.size ≥ 2 &&
      (args[args.size - 2]!.consumeMData == locs)

private meta def findLabsRel (labs : Lean.Expr) : MetaM (Option FVarId) := do
  let labs := (← instantiateMVars labs).consumeMData
  findLocalPred fun ty => do
    let ty := ty.consumeMData
    let args := ty.getAppArgs
    return ty.isAppOf ``LabsRel && args.size ≥ 2 && (args[args.size - 2]!.consumeMData == labs)

private meta partial def unwrapNestedDiscr (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Option.some 2 then
    unwrapNestedDiscr e.getAppArgs[1]!
  else if e.isAppOfArity ``Prod.mk 4 then
    let snd := e.getAppArgs[3]!.consumeMData
    if snd.isFVar || snd.isAppOf ``Prod.mk || snd.isAppOf ``List.cons then
      unwrapNestedDiscr snd
    else e
  else if e.isAppOfArity ``List.cons 3 then
    unwrapNestedDiscr e.getAppArgs[2]!
  else
    e

private meta def getDiscrs (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``Option.casesOn || e.isAppOf ``List.casesOn then
    let args := e.getAppArgs
    if args.size ≥ 3 then return #[unwrapNestedDiscr args[2]!]
  if let some ma ← Meta.matchMatcherApp? e then
    return ma.discrs.map unwrapNestedDiscr
  return #[]

private meta def peelWfScrut (scrut : Lean.Expr) : TacticM Bool := do
  let scrut := scrut.consumeMData
  if scrut.isAppOfArity ``pop32 2 || scrut.isAppOfArity ``pop64 2 then
    let relNm := if scrut.isAppOf ``pop32 then ``pop32_rel else ``pop64_rel
    if let some fvar ← findStkRel scrut.getAppArgs[1]! then
      let hStx ← Term.exprToSyntax (.fvar fvar); let relId := mkIdent relNm
      evalTactic (← `(tactic| (
        rcases $relId $hStx with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, _, _⟩
        · simp [_hn1, _hn2] <;> wasm_trap
        simp only [_hp1, _hp2]; try dsimp only)))
      return true
  if scrut.isAppOfArity ``popExpectS 3 || scrut.isAppOfArity ``popArgsAux 3 then
    let args := scrut.getAppArgs
    let relNm := if scrut.isAppOf ``popExpectS then ``popExpectS_rel else ``popArgsAux_rel
    if let some fvar ← findStkRel args[2]! then
      let hStx ← Term.exprToSyntax (.fvar fvar); let relId := mkIdent relNm
      let arg0 ← Term.exprToSyntax args[1]!
      evalTactic (← `(tactic| (
        rcases $relId $arg0 $hStx with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, _, _⟩
        · simp [_hn1, _hn2] <;> wasm_trap
        simp only [_hp1, _hp2]; try dsimp only)))
      return true
  if scrut.isAppOfArity ``pop32WithOrigin 2 then
    if let some fvar ← findStkRel scrut.getAppArgs[1]! then
      let hStx ← Term.exprToSyntax (.fvar fvar)
      evalTactic (← `(tactic| (
        rcases pop32WithOrigin_rel $hStx with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _, _hp1, _hp2, _, _⟩
        · simp [_hn1, _hn2] <;> wasm_trap
        simp only [_hp1, _hp2]; try dsimp only)))
      return true
  if scrut.isAppOfArity ``getLocal 4 then
    let args := scrut.getAppArgs
    if let some fvar ← findTRel args[2]! then
      let hStx ← Term.exprToSyntax (.fvar fvar)
      let ltStx ← Term.exprToSyntax args[1]!; let idxStx ← Term.exprToSyntax args[3]!
      evalTactic (← `(tactic| (
        rcases getLocal_rel $ltStx $idxStx $hStx with ⟨_hn1, _hn2⟩ | ⟨_, _, _hp1, _hp2, _⟩
        · simp [_hn1, _hn2] <;> wasm_trap
        simp only [_hp1, _hp2]; try dsimp only)))
      return true
  if scrut.isAppOfArity ``setLocal 5 then
    let args := scrut.getAppArgs
    if let some fLocs ← findTRel args[2]! then
      let sv := args[4]!.consumeMData
      if let some fSv ← findLocalPred fun ty => do
          let ty := ty.consumeMData
          return ty.isAppOf ``SValRel && ty.getAppArgs.any (·.consumeMData == sv) then
        let hLocs ← Term.exprToSyntax (.fvar fLocs)
        let hSv ← Term.exprToSyntax (.fvar fSv)
        let ltStx ← Term.exprToSyntax args[1]!; let idxStx ← Term.exprToSyntax args[3]!
        evalTactic (← `(tactic| (
          rcases setLocal_rel $ltStx $idxStx $hLocs $hSv with
            ⟨_hn1, _hn2⟩ | ⟨_, _, _hp1, _hp2, _⟩
          · simp [_hn1, _hn2] <;> wasm_trap
          simp only [_hp1, _hp2]; try dsimp only)))
        return true
  if scrut.isAppOf ``GetElem?.getElem? then
    let args := scrut.getAppArgs
    if args.size ≥ 7 then
      if let some fLabs ← findLabsRel args[5]! then
        let hLabs ← Term.exprToSyntax (.fvar fLabs)
        let dStx ← Term.exprToSyntax args[6]!
        evalTactic (← `(tactic| (
          rcases LabsRel_getElem?_rel $hLabs $dStx with
            ⟨_hn1, _hn2⟩ | ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _hp1, _hp2, _⟩
          · simp [_hn1, _hn2] <;> wasm_trap
          simp only [_hp1, _hp2]; try dsimp only)))
        return true
  if (← inferType scrut).consumeMData.isAppOf ``List then
    if let some fStk ← findStkRel scrut then
      let hStx ← Term.exprToSyntax (.fvar fStk)
      let et ← `(Lean.Parser.Tactic.elimTarget| $hStx:term)
      return ← tryTactic do
        evalTactic (← `(tactic| (
          cases $et
          · wasm_trap
          try dsimp only)))
  if scrut.isAppOf ``WBlockTy.resolve || scrut.isAppOf ``GetElem?.getElem? then
    if !scrut.hasFVar then return false
    let scStx ← Term.exprToSyntax scrut
    let et ← `(Lean.Parser.Tactic.elimTarget| $scStx:term)
    evalTactic (← `(tactic| (
      cases $et
      · wasm_trap
      try dsimp only)))
    return true
  return false

private meta def peelOneWf (e : Lean.Expr) : TacticM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then
    let condStx ← Term.exprToSyntax e.getAppArgs[1]!
    evalTactic (← `(tactic| (
      by_cases hm : $condStx
      rotate_left
      · simp [hm] <;> wasm_trap
      simp only [hm, ↓reduceIte])))
    return true
  for scrut in ← getDiscrs e do
    if ← peelWfScrut scrut then return true
  return false

private meta def peelUnaryScrut (keepEq : Bool) (scrut : Lean.Expr) : TacticM Bool := do
  let scrut := scrut.consumeMData
  if scrut.isAppOf ``pop32 || scrut.isAppOf ``pop64 || scrut.isAppOf ``popExpectS ||
     scrut.isAppOf ``popArgsAux || scrut.isAppOf ``pop32WithOrigin || scrut.isAppOf ``popAny ||
     scrut.isAppOf ``getLocal || scrut.isAppOf ``setLocal ||
     scrut.isAppOf ``WBlockTy.resolve || scrut.isAppOf ``GetElem?.getElem? then
    let scStx ← Term.exprToSyntax scrut
    let et ← `(Lean.Parser.Tactic.elimTarget| $scStx:term)
    let before ← getLCtx
    if keepEq then
      evalTactic (← `(tactic| (
        cases _hp : $scStx:term
        · wasm_trap)))
    else
      evalTactic (← `(tactic| (
        cases $et
        · wasm_trap)))
    for _ in [:6] do
      let found ← withMainContext do
        let mut res : Option FVarId := none
        for decl in ← getLCtx do
          if !decl.isImplementationDetail && !before.contains decl.fvarId then
            if (← Meta.whnf decl.type).consumeMData.isAppOf ``Prod then
              res := some decl.fvarId
              break
        return res
      let some fv := found | break
      let sgs ← withMainContext do (← getMainGoal).cases fv
      replaceMainGoal (sgs.map (·.mvarId) |>.toList)
    evalTactic (← `(tactic| try dsimp only))
    return true
  if scrut.hasFVar && (← inferType scrut).consumeMData.isAppOf ``List then
    let scStx ← Term.exprToSyntax scrut
    let et ← `(Lean.Parser.Tactic.elimTarget| $scStx:term)
    return ← tryTactic do
      evalTactic (← `(tactic| (
        cases $et
        · wasm_trap
        try dsimp only)))
  return false

private meta def peelOneUnary (mode : Name) (e : Lean.Expr) : TacticM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then
    let cond := e.getAppArgs[1]!
    let condStx ← Term.exprToSyntax cond
    if mode == ``LeanQbe.T.wp then
      if let some hmem ← findLocalPred fun ty => do
          let ty := ty.consumeMData
          return ty.isAppOfArity ``Eq 3 &&
            ty.getAppArgs[1]!.consumeMData.isAppOf ``WLowerCtx.hasMem then
        let hmemStx ← Term.exprToSyntax (.fvar hmem)
        evalTactic (← `(tactic| (
          by_cases _hmf : $condStx
          rotate_left
          · simp only [_hmf, Bool.false_eq_true, ↓reduceIte]; wasm_trap
          simp only [_hmf, ↓reduceIte]
          first
          | (have _hhm := (Eq.symm $hmemStx).trans _hmf; try subst _hhm)
          | (simp only [Bool.and_eq_true] at _hmf
             have _hhm := (Eq.symm $hmemStx).trans _hmf.1; try subst _hhm)
          | skip)))
        return true
    evalTactic (← `(tactic| (
      by_cases _hm : $condStx
      rotate_left
      · simp only [_hm, Bool.false_eq_true, ↓reduceIte]; wasm_trap
      simp only [_hm, ↓reduceIte])))
    return true
  let keepEq := mode == ``LeanQbe.T.wp || mode == ``LeanQbe.T.Expr.callsOk
  for scrut in ← getDiscrs e do
    if ← peelUnaryScrut keepEq scrut then return true
  return false

/-- Recursively peel outer `if` membrane guards and `Option` pops/lookups, discharging all
`none`/`false` trap branches via `wasm_trap`. -/
elab "wasm_peel_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  let some (mode, expr) := extractPrimaryExpr tgt | failure
  let expr := expr.consumeMData.headBeta
  let ok ←
    if mode == ``LeanQbe.T.Wf then peelOneWf expr
    else peelOneUnary mode expr
  if !ok then failure

end MetaTactics

macro "wasm_pop_all" : tactic => `(tactic| repeat wasm_peel_step)

/-- Unified `WInstr` 25-constructor dispatcher across `Lower.lean` and `Safety.lean`. -/
private meta def runWasmDispatch (instr : Lean.TSyntax `Lean.Parser.Tactic.elimTarget)
    (tac : Option (Lean.TSyntax `Lean.Parser.Tactic.tacticSeq)) :
    Lean.Elab.Tactic.TacticM Unit := do
  let fnId := Lean.mkIdent `LeanQbe.T.Wasm.lowerSimpleInstr
  match tac with
  | none =>
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      cases $instr <;> simp only [$fnId:ident] <;> (try wasm_trap) <;> try wasm_pop_all)))
  | some t =>
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      cases $instr <;> simp only [$fnId:ident] <;> (try wasm_trap) <;>
        (try (wasm_pop_all; ($t); done)))))

elab "wasm_dispatch!" instr:Lean.Parser.Tactic.elimTarget : tactic =>
  runWasmDispatch instr none

elab "wasm_dispatch!" instr:Lean.Parser.Tactic.elimTarget "," t:tacticSeq : tactic =>
  runWasmDispatch instr (some t)

/-- Unified fused `next` instruction dispatcher inside `lowerSeq_*_aux`. -/
syntax "wasm_seq_fused!" ident "," Lean.Parser.Tactic.elimTarget "," ident "," tacticSeq : tactic

macro_rules
  | `(tactic| wasm_seq_fused! $hfb:ident, $rest, $rest':ident, $tac:tacticSeq) => `(tactic| (
      split
      · cases $rest with
        | nil => first | exact $hfb _ | exact $hfb _ _ _
        | cons next $rest' =>
          cases next with
          | br_if _ | select | if_ _ _ _ => dsimp only; ($tac)
          | _ => first | exact $hfb _ | exact $hfb _ _ _
      · first | exact $hfb _ | exact $hfb _ _ _))

end LeanQbe.T.Wasm
