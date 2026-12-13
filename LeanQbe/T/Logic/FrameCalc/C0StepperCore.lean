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

public meta section

namespace FC.C0Stepper

open Lean

register_option framecalc.jnzGrindPrune : Bool := {
  defValue := false
  descr := "framecalc: use in-session zero-split Grind E-graph refutation to prune dead .jnz arms"
}

register_option framecalc.autoFocusWs : Bool := {
  defValue := true
  descr := "framecalc: focus Ws.At slots on demand during fsteps and auto-unfocus at boundaries"
}

end FC.C0Stepper

end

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
    runFstepImpl none (normExit := false)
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

private def stepMemLoadStoreInfo? (m : MVarId) : Sym.SymM (Option (Expr × Expr × Bool)) :=
  m.withContext do
    if let some (args, e) ← wpHead? m then
      if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
        let ea := e.getAppArgs
        return some (args[5]!, ← argVal ea[4]!, false)
      if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
        let ea := e.getAppArgs
        return some (args[5]!, ← argVal ea[5]!, true)
    else if (← getEnv).contains `FC.Head.head_wpRo_roAddr then
      if let some (ra, e) ← wpRoHead? m then
        if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
          return some (ra[6]!, ← argVal (e.getArg! 4), false)
        if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
          return some (ra[6]!, ← argVal (e.getArg! 5), true)
      else if let some (ra, e) ← wpRoIndHead? m then
        if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
          return some (ra[7]!, ← argVal (e.getArg! 4), false)
        if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
          return some (ra[7]!, ← argVal (e.getArg! 5), true)
    return none

private def isWsUnfocusBoundary (m : MVarId) (unrollGroup : Bool) : MetaM Bool := m.withContext do
  let checkHead (e : Expr) : Bool :=
    e.isAppOf ``LeanQbe.T.Expr.jump || e.isAppOf ``LeanQbe.T.Expr.ret ||
    e.isAppOf ``LeanQbe.T.Expr.call || e.isAppOf ``LeanQbe.T.Expr.callTable ||
    e.isAppOf ``LeanQbe.T.Expr.callInd || e.isAppOf ``LeanQbe.T.Expr.exit ||
    e.isAppOf ``LeanQbe.T.Expr.hlt || (!unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group)
  if let some (_, e) ← wpHead? m then
    return checkHead e
  if (← getEnv).contains `FC.Head.head_wpRo_roAddr then
    if let some (_, e) ← wpRoHead? m then return checkHead e
    if let some (_, e) ← wpRoIndHead? m then return checkHead e
  return true

private def unfocusGoalWs (g : Meta.Grind.Goal) (openedWs : Array FC.StepWsFocusToken)
    (doFoldPk : Bool) (entryFVars : Std.HashSet FVarId) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let g1 ← if doFoldPk then
      match ← foldPkChains g entryFVars with
      | some g' => pure g'
      | none => return none
    else pure g
  if openedWs.isEmpty then return some g1
  let parent := (← g1.mvarId.getDecl).lctx
  let mUnf ← (← FC.postStepWsUnfocusHookRef.get) g1.mvarId openedWs
  if mUnf == g1.mvarId then return some g1
  return some (← childGoal g1 parent mUnf)

public def runFstepsVecImpl (unrollGroup : Bool) (budget : Nat) : GrindTacticM Unit := do
  let mut fuel := 10000
  let initGoals ← Elab.Tactic.Grind.getGoals
  let mut hoistedQ? : Option (FVarId × Expr) := none
  let initGoals ← match initGoals with
    | [g0] =>
      let (g0', hq?) ← hoistWpPostForFsteps? g0
      hoistedQ? := hq?
      pure [g0']
    | gs => pure gs
  let mut todo : List (Meta.Grind.Goal × Array FC.StepWsFocusToken) :=
    initGoals.map (·, #[])
  let mut done : List Meta.Grind.Goal := []
  let doFoldPk := FC.framecalc.foldPk.get (← getOptions)
  let doAutoFocusWs := framecalc.autoFocusWs.get (← getOptions)
  let entryFVars ← if doFoldPk then
    initGoals.foldlM (init := ({} : Std.HashSet FVarId)) fun acc g => do
      let d ← g.mvarId.getDecl
      return d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
  else
    pure {}
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let (g0, openedWs0) := todo.head!
    todo := todo.tail!
    if ← g0.mvarId.isAssigned then continue
    -- At joins, calls, returns, groups (when nogrp), or non-wp boundaries, fold any
    -- on-demand focused `Ws.Rest` slices cleanly back into `Ws.At` before stepping/exiting.
    let (g, openedWs) ←
      if !openedWs0.isEmpty && (← isWsUnfocusBoundary g0.mvarId unrollGroup) then
        match ← unfocusGoalWs g0 openedWs0 doFoldPk entryFVars with
        | some gUnf => pure (gUnf, #[])
        | none => continue
      else pure (g0, openedWs0)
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
    let (r, nextOpenedWs) ← withTraceNode `fstep (fun r => return mark (r.map (·.1))) do
      let mut resPair? : Option (VecStepResult × Array FC.StepWsFocusToken) := none
      if doAutoFocusWs then
        if let some (memE, addr, isStore) ←
            Elab.Tactic.Grind.liftGrindM (stepMemLoadStoreInfo? g.mvarId) then
          let bPre : Elab.Tactic.Grind.SavedState ← saveState
          let parent := (← g.mvarId.getDecl).lctx
          if let some (mFoc, openedWs') ←
              (← FC.preStepWsFocusHookRef.get) g memE addr isStore openedWs then
            let gFoc ← childGoal g parent mFoc
            let rFoc ← stepOneGoal gFoc unrollGroup
            match rFoc with
            | .stepped gs => resPair? := some (.stepped gs, openedWs')
            | _ => restoreState bPre
      let (r, outOpened) ← match resPair? with
        | some p => pure p
        | none => pure (← stepOneGoal g unrollGroup, openedWs)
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
      return (r, outOpened)
    match r with
    | .stepped gs => todo := (gs.map (·, nextOpenedWs)) ++ todo
    | .notSteppable =>
      let m' ← Tactic.run g.mvarId (do setGoals [← FC.Head.normStoppedGoal (← getMainGoal)])
      let g := match m' with | [m1] => { g with mvarId := m1 } | _ => g
      let g ← match hoistedQ? with
        | some (qFv, Q) => unhoistWpPostAtExit g qFv Q
        | none => pure g
      if let some g' ← unfocusGoalWs g nextOpenedWs doFoldPk entryFVars then
        done := done ++ [g']
    | .stuck _ =>
      let m' ← Tactic.run g.mvarId (do setGoals [← FC.Head.normStoppedGoal (← getMainGoal)])
      let g := match m' with | [m1] => { g with mvarId := m1 } | _ => g
      let g ← match hoistedQ? with
        | some (qFv, Q) => unhoistWpPostAtExit g qFv Q
        | none => pure g
      if let some g' ← unfocusGoalWs g nextOpenedWs false entryFVars then
        done := done ++ [g']
  let mut todoGoals := todo.map (·.1)
  if let some (qFv, Q) := hoistedQ? then
    todoGoals ← todoGoals.mapM (unhoistWpPostAtExit · qFv Q)
  Elab.Tactic.Grind.setGoals (done ++ todoGoals)

/-! ## In-`Grind` `Expr.jnz` Stepping + `FastPropBv` / Zero-Split `Grind` Dead-Branch Pruning -/

private initialize jnzCondThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none

private def jnzCondThmNames : Array Name := #[
  ``LeanQbe.T.bv_c0_ult_true, ``LeanQbe.T.bv_c0_ult_false,
  ``LeanQbe.T.bv_c0_ule_true, ``LeanQbe.T.bv_c0_ule_false,
  ``LeanQbe.T.bv_c0_beq_true, ``LeanQbe.T.bv_c0_beq_false,
  ``LeanQbe.T.bv_c0_bne_true, ``LeanQbe.T.bv_c0_bne_false,
  ``LeanQbe.T.bv_c0_lt, ``LeanQbe.T.bv_c0_le,
  ``LeanQbe.T.bv_c0_zext8_64, ``LeanQbe.T.bv_c0_zext16_64,
  ``LeanQbe.T.bv_c0_zext32_64, ``LeanQbe.T.bv_c0_zext8_32,
  ``LeanQbe.T.bv_c0_zext16_32,
  ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul, ``BitVec.toNat_ofNat,
  ``BitVec.toNat_setWidth, ``BitVec.toNat_ofBool, ``BitVec.toNat_ofFin,
  ``Nat.add_mod_mod, ``Nat.mod_add_mod,
  ``BitVec.signExtend_eq_setWidth_of_msb_false,
  ``decide_eq_true_eq, ``decide_eq_false_iff_not,
  ``Bool.not_eq_true, ``Bool.not_eq_false,
  ``ne_eq, ``eq_self
]

private def getJnzCondThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← jnzCondThmsRef.get then return thms
  let mut thms : Sym.Simp.Theorems := {}
  for d in jnzCondThmNames do
    try thms := thms.insert (← Sym.Simp.mkTheoremFromDecl d) catch _ => pure ()
  jnzCondThmsRef.set (some thms)
  return thms

private def normJnzCondSym (ty : Expr) : Sym.SymM (Expr × Option Expr) := do
  let thms ← getJnzCondThms
  let methods : Sym.Simp.Methods := {
    pre := Sym.Simp.simpControl
    post := thms.rewrite
  }
  let e0 ← instantiateMVars ty
  let ePre ← Sym.preprocessExpr e0
  match ← Sym.simp ePre methods (config := { maxSteps := 32 }) with
  | .rfl _ _ => return (e0, none)
  | .step e' h _ _ =>
    let e' ← instantiateMVars e'
    let h ← instantiateMVars h
    if e'.hasExprMVar || h.hasExprMVar then return (e0, none)
    return (e', some h)

private def normWpExprHeadMeta (m : MVarId) : MetaM MVarId := m.withContext do
  let ty0 ← instantiateMVars (← m.getType)
  let ty := ty0.consumeMData.headBeta.consumeMData
  if let some v := FC.Head.wpView? ty then
    let e' ← FC.Head.whnfHeadExpr v.e
    if e' != v.e || ty != ty0 then
      let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! v.exprIdx e')
      return ← m.change ty' (checkDefEq := false)
  else if ty != ty0 then
    return ← m.change ty (checkDefEq := false)
  return m

private def jnzPruneGrindConfig (base : Lean.Grind.Config) : Lean.Grind.Config :=
  { FC.addrGrindConfig base with
    splits := 0, ematch := 0, instances := 0,
    splitIte := false, splitMatch := false, splitImp := false }

private def tryRefuteJnzArmInGrind (cg : Meta.Grind.Goal) :
    GrindTacticM Bool := do
  let saved ← saveState
  try
    let decl ← cg.mvarId.getDecl
    let mFalse ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False) .syntheticOpaque
    let gFalse : Meta.Grind.Goal := { cg with mvarId := mFalse.mvarId! }
    let solved ← withReader (fun c => { c with ctx.config := jnzPruneGrindConfig c.ctx.config }) <|
      Elab.Tactic.Grind.liftGrindM do return (← Meta.Grind.solve gFalse).isNone
    unless solved do
      restoreState saved
      return false
    let falsePf ← instantiateMVars mFalse
    if falsePf.hasSyntheticSorry || falsePf.hasExprMVar then
      restoreState saved
      return false
    let tgt ← cg.mvarId.withContext (instantiateMVars (← cg.mvarId.getType))
    cg.mvarId.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt falsePf)
    return true
  catch _ =>
    restoreState saved
    return false

private def tryRefuteJnzArmHeadBound (arm1 : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let decl ← arm1.getDecl
    let mFalse ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False) .syntheticOpaque
    let gs ← Term.TermElabM.run' <| Tactic.run mFalse.mvarId! FC.Head.runHeadBound
    unless gs.isEmpty do
      restoreState saved
      return false
    let falsePf ← instantiateMVars mFalse
    if falsePf.hasSyntheticSorry || falsePf.hasExprMVar then
      restoreState saved
      return false
    let tgt ← arm1.withContext (instantiateMVars (← arm1.getType))
    arm1.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt falsePf)
    return true
  catch _ =>
    restoreState saved
    return false

private def stepJnzGoalCore? (g : Meta.Grind.Goal) (wpArgs : Array Expr) (e : Expr) :
    GrindTacticM (Option (List Meta.Grind.Goal)) := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
    let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
    let vc := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.Ty.bool) c
    let parent := (← g.mvarId.getDecl).lctx
    let (h1, h2) ← g.mvarId.withContext <|
      FC.Head.assignHead2 g.mvarId ``FC.Head.head_wp_jnz
        #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (mkConst ``Bool) vc]
    let closeBoolNoConfusion (arm : MVarId) : MetaM Unit := do
      let (hcId, arm1) ← arm.intro `hc
      arm1.withContext do
        let tgt ← instantiateMVars (← arm1.getType)
        arm1.assign (← mkAppOptM ``Bool.noConfusion #[some tgt, none, none, some (.fvar hcId)])
    let processArm (arm : MVarId) (wantVal : Bool) :
        GrindTacticM (Option Meta.Grind.Goal) := do
      if (wantVal && vc.isConstOf ``Bool.false) || (!wantVal && vc.isConstOf ``Bool.true) then
        closeBoolNoConfusion arm
        return none
      let (hcId0, arm0) ← arm.intro `hc
      let stepArm? ← Elab.Tactic.Grind.liftGrindM <| arm0.withContext do
        let hcTy0 ← instantiateMVars (← hcId0.getType)
        let (hcTy1, hEq?) ← normJnzCondSym hcTy0
        let pfHc1 : Expr := match hEq? with
          | some hEq => mkApp4 (mkConst ``Eq.mp [Level.zero]) hcTy0 hcTy1 hEq (.fvar hcId0)
          | none => .fvar hcId0
        if hcTy1.isConstOf ``False then
          let tgt ← instantiateMVars (← arm0.getType)
          arm0.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pfHc1)
          return none
        if let some inner := hcTy1.not? then
          if let some (_, la, ra) := inner.eq? then
            let isSame ← if la == ra then pure true
              else if !la.hasFVar && !ra.hasFVar && !la.hasMVar && !ra.hasMVar then
                withNewMCtxDepth (withDefault (isDefEq la ra))
              else pure false
            if isSame then
              let pfFalse := mkApp pfHc1 (← mkEqRefl la)
              let tgt ← instantiateMVars (← arm0.getType)
              arm0.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pfFalse)
              return none
        return some (hcTy1, hEq?, pfHc1)
      let some (hcTy, hEq?, pfHc1) := stepArm? | return none
      let fp? ← arm0.withContext (FC.FastProp.fastProp? g hcTy)
      if let some (false, npf) := fp? then
        arm0.withContext do
          let tgt ← instantiateMVars (← arm0.getType)
          arm0.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt (mkApp npf pfHc1))
        return none
      let arm1 ← Elab.Tactic.Grind.liftGrindM <| match hEq? with
        | some _ => do
          let mAss ← arm0.assert `hc hcTy pfHc1
          let mClr ← mAss.tryClear hcId0
          return (← mClr.intro1P).2
        | none => pure arm0
      let useGrindPrune := framecalc.jnzGrindPrune.get (← getOptions)
      if fp?.isNone && !useGrindPrune then
        if ← Elab.Tactic.Grind.liftGrindM (tryRefuteJnzArmHeadBound arm1) then
          return none
      let armNorm ← normWpExprHeadMeta arm1
      let cg ← childGoal g parent armNorm
      if fp?.isNone && useGrindPrune then
        if ← tryRefuteJnzArmInGrind cg then
          return none
      return some cg
    let mut out : List Meta.Grind.Goal := []
    if let some g1 ← processArm h1 true then out := out ++ [g1]
    if let some g2 ← processArm h2 false then out := out ++ [g2]
    return some out
  catch _ =>
    restoreState b
    return none

initialize jnzStepHookRef.set stepJnzGoalCore?

end FC.C0Stepper

end
