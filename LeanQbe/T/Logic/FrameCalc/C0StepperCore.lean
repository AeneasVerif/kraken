module

import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperTactics
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Sym.Simp
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# `framecalc` `Ty.vec k f64` C0 Stepper Extension (`C0StepperCore`)

Extends `C0StepperTactics` with O(1) `array64`-backed vector load/store stepping
(`stepLoadVecF64` / `stepStoreVecF64`) for `Ty.vec k f64` (`k > 0`), while delegating all scalar
loads/stores, `c0_hstep`, joins, and `fcall`/`fcall_tbl` to `C0StepperTactics`.
-/

set_option autoImplicit false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-- The value of an argument: `Arg.var x` / `Arg.imm v` with tuple projections reduced. -/
private def argVal (a : Expr) : Sym.SymM Expr := do
  let v ← if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    pure a.appArg!
  else withDefault do
    let v ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let v ← withReducible (whnf v)
    match ← unfoldDefinition? v with
    | some v' => whnfCore v'
    | none => pure v
  FC.normMemSym v

private def array64Footprint (m addr lanes : Expr) :
    FC.GrindContextM (Expr × Expr × Expr × Expr) := do
  let (ysTy, RTy) ← FC.withCtx do
    let ysTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 64))
    let RTy ← mkArrow (← inferType m) (mkSort .zero)
    pure (ysTy, RTy)
  let ys ← FC.newUnknown ysTy `ys
  let R ← FC.newUnknown RTy `R
  let (gTy, lTy) ← FC.withCtx do
    let sepE ← mkAppM ``Std.ExtHashMap.sep #[mkApp2 (mkConst ``LeanQbe.T.array64) addr ys, R]
    pure (mkApp sepE m, ← mkEq (← mkAppM ``List.length #[ys]) lanes)
  let hlen ← FC.newPure lTy
  let g ← FC.newUnknown gTy `h_mem (kind := .syntheticOpaque)
  return (ys, R, g, hlen)

private def stepLoadVecF64 (wpArgs : Array Expr) (t : Expr) (d : Nat) (a k : Expr)
    (using? : Option Expr) : FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let addr ← FC.withCtx (Elab.Tactic.Grind.liftGrindM (argVal a))
  let (ys, R, g, hlen) ← array64Footprint m addr (mkNatLit (2 ^ d))
  let (hyp, steps) ← FC.frameTaskGoalWithHyp g.mvarId! using?
  let (ys, R) ← FC.withCtx do return (← instantiateMVars ys, ← instantiateMVars R)
  FC.Store.keepOpening { bs := ys, R, hmem := g, hlen, steps, hyp := some hyp }
  let (hl, v) ← FC.withCtx do
    let dLit := mkNatLit d
    let hw ← FC.Head.vecF64BoundProof d
    let hlen' ← mkExpectedTypeHint hlen
      (← mkEq (← mkAppM ``List.length #[ys]) (← mkAppM ``HPow.hPow #[mkNatLit 2, dLit]))
    let hl ← mkAppM ``FC.Head.loadVal_vecF64_of_array64 #[g, hlen', hw]
    pure (hl, FC.Head.evalVecF64OfList d ys)
  let cont ← FC.newCont (← FC.withCtx do
    return mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k v).headBeta m)
  FC.withCtx do
    let lhs ← mkAppM ``LeanQbe.T.loadVal #[m, t, ← mkAppM ``LeanQbe.T.Arg.val #[a]]
    let hl' ← mkExpectedTypeHint hl (← mkEq lhs (← mkAppM ``Option.some #[v]))
    return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl', cont]

private def stepStoreVecF64 (wpArgs : Array Expr) (t : Expr) (d : Nat) (v a k : Expr)
    (using? : Option Expr) : FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, val) ← FC.withCtx do
    pure (← Elab.Tactic.Grind.liftGrindM (argVal a), ← Elab.Tactic.Grind.liftGrindM (argVal v))
  let lanes := mkNatLit (2 ^ d)
  FC.ensureHeapFacts m
  let hyps ← FC.spatialHyps m
  let tryHyps (cands : Array FC.SpatialHyp) : FC.GrindContextM (Array FC.Store.Framed) := do
    let mut framed : Array FC.Store.Framed := #[]
    for hyp in cands do
      let fvar := Expr.fvar hyp.fvarId
      if let some u := using? then unless hyp.pf == u || fvar == u do continue
      match ← FC.choice do
        let (ys, R, g, hlen) ← array64Footprint m addr lanes
        let steps ← FC.frameTaskGoal g.mvarId! (some fvar)
        let (ys, R) ← FC.withCtx do return (← instantiateMVars ys, ← instantiateMVars R)
        return ({ bs := ys, R, hmem := g, hlen, steps, hyp := some fvar } : FC.Store.Framed) with
      | .ok x => framed := framed.push x
      | .error _ => pure ()
    return framed
  let framed ← if using?.isSome then tryHyps hyps else do
    let f1 ← tryHyps (hyps.filter (!·.isContains))
    if !f1.isEmpty then pure f1 else tryHyps (hyps.filter (·.isContains))
  let some f0 := framed[0]? |
    throwError "fstep: no array64 hypothesis frames vector store at {addr}"
  let dLit := mkNatLit d
  let (hok, newMem) ← FC.withCtx do
    let hw ← FC.Head.vecF64BoundProof d
    let hlen' ← mkExpectedTypeHint f0.hlen
      (← mkEq (← mkAppM ``List.length #[f0.bs]) (← mkAppM ``HPow.hPow #[mkNatLit 2, dLit]))
    let hok ← mkAppM ``FC.Head.storeOk_vecF64_of_array64 #[f0.hmem, hlen', hw]
    pure (hok, ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val])
  let m' ← FC.addLet (← MonadQuotation.addMacroScope `m') (← FC.withCtx (inferType m)) newMem
  let (lenProp, hLenVal) ← FC.withCtx do
    let xsV := mkApp2 (mkConst ``FC.Head.vecF64ToList) dLit val
    let prop ← mkEq (← mkAppM ``List.length #[xsV]) lanes
    let pf ← mkExpectedTypeHint (← mkAppM ``FC.Head.vecF64ToList_length #[dLit, val]) prop
    pure (prop, pf)
  FC.addFact lenProp hLenVal
  for f in framed do
    let hst ← FC.withCtx do
      let hw ← FC.Head.vecF64BoundProof d
      let hlen' ← mkExpectedTypeHint f.hlen
        (← mkEq (← mkAppM ``List.length #[f.bs]) (← mkAppM ``HPow.hPow #[mkNatLit 2, dLit]))
      mkAppM ``FC.Head.storeMem_vecF64_array64 #[f.hmem, hlen', hw, val]
    let hrep ← FC.repackIn f.steps hst
    let hrep ← FC.withCtx do
      let ty ← instantiateMVars (← inferType hrep)
      if ty.appArg! == m' then pure hrep else mkExpectedTypeHint hrep (mkApp ty.appFn! m')
    let h ← FC.atomizeHyp hrep
    let hTy ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
    discard <| FC.addHave `hm hTy h
  let cont ← FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m')
  FC.withCtx do
    let hok' ← mkExpectedTypeHint hok
      (← mkAppM ``LeanQbe.T.storeOk #[m, t, ← mkAppM ``LeanQbe.T.Arg.val #[a]])
    return mkAppN (mkConst ``wp_store_of) #[rs, Γ, Q, X, t, v, a, k, m, hok', cont]

private inductive VecStepResult where
  | stepped (goals : List Meta.Grind.Goal)
  | notSteppable
  | stuck (report : MessageData)

private def runVecMemStep (g : Meta.Grind.Goal) (k : FC.GrindContextM Expr) :
    GrindTacticM VecStepResult := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    return .stepped (← FC.runSessionOn g {} k)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    return .stuck e.toMessageData

private def tryVecF64Step (g : Meta.Grind.Goal) (using? : Option Expr := none) :
    GrindTacticM (Option VecStepResult) := g.mvarId.withContext do
  if let some (args, e) ← wpHead? g.mvarId then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      if let some d ← FC.Head.tyVecF64Depth? ea[3]! then
        if d > 0 then
          return some (← runVecMemStep g (stepLoadVecF64 args ea[3]! d ea[4]! ea[5]! using?))
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      if let some d ← FC.Head.tyVecF64Depth? ea[3]! then
        if d > 0 then
          return some (← runVecMemStep g
            (stepStoreVecF64 args ea[3]! d ea[4]! ea[5]! ea[6]! using?))
  return none

private def foldPkChains (g : Meta.Grind.Goal) (entryFVars : Std.HashSet FVarId) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let (mNew?, lctxChanged) ← Elab.Tactic.Grind.liftGrindM <|
    FC.foldPkOnGoal g.mvarId .wildcard (egoal? := some g) (entryFVars? := some entryFVars)
  match mNew? with
  | none => return none
  | some mNew =>
    if mNew == g.mvarId then
      return some g
    else if lctxChanged then
      let g' ← Elab.Tactic.Grind.liftGrindM do
        let g0 ← Meta.Grind.mkGoal mNew
        let d ← mNew.getDecl
        Meta.Grind.GoalM.run' g0 <|
          withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
      return some g'
    else
      return some { g with mvarId := mNew }

private def stepOneGoal (g : Meta.Grind.Goal) (unrollGroup : Bool) :
    GrindTacticM VecStepResult := do
  if let some r ← tryVecF64Step g then
    return r
  if !unrollGroup then
    if let some (_, e) ← g.mvarId.withContext (wpHead? g.mvarId) then
      if e.isAppOf ``LeanQbe.T.Expr.group then
        return .notSteppable
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    Elab.Tactic.Grind.setGoals [g]
    runFstepImpl none
    return .stepped (← Elab.Tactic.Grind.getGoals)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    if (← e.toMessageData.toString) == "fstep: nothing to step" then
      return .notSteppable
    return .stuck e.toMessageData

public def runFstepVecImpl (u : Option Term) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let using? ← g.mvarId.withContext do u.mapM (fun t => FC.elabUsing t)
  match ← tryVecF64Step g using? with
  | some (.stepped gs) => Elab.Tactic.Grind.replaceMainGoal gs
  | some .notSteppable => throwError "fstep: nothing to step"
  | some (.stuck report) => throwError report
  | none => runFstepImpl u

public def runFstepsVecImpl (unrollGroup : Bool) (budget : Nat) : GrindTacticM Unit := do
  let mut fuel := 10000
  let mut todo ← Elab.Tactic.Grind.getGoals
  let mut done : List Meta.Grind.Goal := []
  let doFoldPk := FC.framecalc.foldPk.get (← getOptions)
  let entryFVars ← if doFoldPk then
    todo.foldlM (init := ({} : Std.HashSet FVarId)) fun acc g => do
      let d ← g.mvarId.getDecl
      return d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
  else
    pure {}
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail!
    if ← g.mvarId.isAssigned then continue
    let kind ← g.mvarId.withContext do
      match ← wpHead? g.mvarId with
      | some (_, e) => addMessageContext m!"{e.getAppFn}"
      | none => addMessageContext m!"{(← instantiateMVars (← g.mvarId.getType)).getAppFn}"
    let mark : Except Exception VecStepResult → MessageData
      | .ok (.stepped gs) => m!"{kind} ⟶ {gs.length} goal(s)"
      | .ok .notSteppable => m!"{kind}: not steppable"
      | .ok (.stuck _) => m!"{kind}: stuck"
      | .error _ => m!"{kind}: failed"
    let h0 ← IO.getNumHeartbeats
    let r ← withTraceNode `fstep (fun r => return mark r) do
      let r ← stepOneGoal g unrollGroup
      let used := ((← IO.getNumHeartbeats) - h0) / 1000
      if budget > 0 && used > budget then
        throwError "fsteps: a step on{indentD kind}\nused {used}k heartbeats, over \
          fstep.stepBudget = {budget}k"
      match r with
      | .stepped gs =>
        for g' in gs do trace[fstep] "{MessageData.ofGoal g'.mvarId}"
      | .stuck report =>
        trace[fstep] "{report}"
      | .notSteppable => pure ()
      return r
    match r with
    | .stepped gs => todo := gs ++ todo
    | .notSteppable =>
      if doFoldPk then
        if let some g' ← foldPkChains g entryFVars then
          done := done ++ [g']
      else
        done := done ++ [g]
    | .stuck _ => done := done ++ [g]
  Elab.Tactic.Grind.setGoals (done ++ todo)

end FC.C0Stepper

end
