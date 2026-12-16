module

public import LeanQbe.T.Logic.FrameCalc.HeadOpRules
public import LeanQbe.T.Logic.C0StepRules
public meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepRules
public meta import LeanQbe.T.Logic.FrameCalc.HeadExpr
public meta import LeanQbe.T.Logic.FrameCalc.HeadLet

/-!
# `FrameCalc.HeadCore`: `O(1)` Head Stepper & Call Primitives

Core symbolic head-stepper loop (`headStepOnce`, `headSteps`, `c0_hstep*`, `c0_hcall`)
decoupled from legacy head-step modules, `C0StepTactics`, and `Kraken.SeparationTactics`.
Legacy `headMemSolveRes` is registered into `headMemSolverRef` by compatibility shims.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC.HeadCore

open Lean Meta Elab Tactic

public meta section

initialize registerTraceClass `c0_hstep

/-- Re-exported `O(1)` `Blocks.get` peeler for `C0Stepper` and `TailrecLoop`. -/
abbrev peelBlocksGet := FC.Head.peelBlocksGet

/-- Configuration controlling `Expr.group` unrolling, `Expr.jnz` splitting/pruning, strict
memory diagnostics, and whether memory side-goal solving falls back to `c0_bound`. -/
structure HeadStepConfig where
  unrollGroup : Bool := true
  splitJnz : Bool := true
  pruneJnz : Bool := true
  strictMem : Bool := false
  useBound : Bool := true
  stepMem : Bool := true

/-- Result of a single head-stepper attempt. -/
inductive HeadStepRes where
  | progressed
  | stuck
  | memFailed (msg : String)

/-- Memory side-goal solver hook registered by compatibility layers. -/
abbrev HeadMemSolver := Bool → MVarId → Lean.Expr → Bool → TacticM (Except String Unit)

/-- Legacy `load`/`store` side-goal solver; overwritten at initialize time when registered. -/
initialize headMemSolverRef : IO.Ref HeadMemSolver ←
  IO.mkRef fun _ _ _ _ =>
    return .error "headMemSolve: no memory solver registered"

end

meta section

private structure HCEnv where
  tacCtx : Tactic.Context
  tacSt  : IO.Ref Tactic.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev HeadM := ReaderT HCEnv BaseIO

@[noinline] private def withHCEnv {α : Type} (k : HeadM α) : TacticM α :=
  fun tacCtx tacSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { tacCtx, tacSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def withMVarCtx {α : Type} (g : MVarId) (k : MetaM α) :
    MetaM α := g.withContext k

@[noinline, nospecialize] private def catchTac {α : Type} (d : α) (k : TacticM α) :
    HeadM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.tacCtx e.tacSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchMeta {α : Type} (d : α) (k : MetaM α) :
    HeadM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def withGoalMetaH {α : Type} (g : MVarId) (d : α) (k : MetaM α) :
    HeadM α :=
  catchMeta d (withMVarCtx g k)

@[noinline] private def failTac {α : Type} (msg : String) : TacticM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def failH (msg : String) : HeadM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.errRef.set (some (.error e.cCtx.ref (MessageData.ofFormat msg)))

@[noinline] private def checkSysH : HeadM Unit := fun e => do
  if (← e.errRef.get).isSome then return ()
  match ← (Core.checkSystem "c0_hsteps" e.cCtx e.cSt).toBaseIO with
  | .ok () => pure ()
  | .error ex => e.errRef.set (some ex)

@[noinline] private def instMeta (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (g : MVarId) (v : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline] private def isAssignedH (g : MVarId) : HeadM Bool := fun e =>
  return ((← e.mSt.get).mctx.getExprAssignmentCore? g).isSome

@[noinline] private def getGoalsH : HeadM (List MVarId) := fun e =>
  return (← e.tacSt.get).goals

@[noinline] private def setGoalsH (gs : List MVarId) : HeadM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.tacSt.modify fun s => { s with goals := gs }

private structure HCSaved where
  core  : Core.State
  metaS : Meta.State
  termS : Elab.Term.State
  tacS  : Tactic.State

@[noinline] private def saveH : HeadM HCSaved := fun e => do
  return {
    core := ← e.cSt.get
    metaS := ← e.mSt.get
    termS := ← e.tSt.get
    tacS := ← e.tacSt.get
  }

@[noinline] private def restoreH (s : HCSaved) : HeadM Unit := fun e => do
  e.cSt.set s.core
  e.mSt.set s.metaS
  e.tSt.set s.termS
  e.tacSt.set s.tacS

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

@[noinline] private def addTraceCore (cls : Name) (msg : String) : CoreM Unit :=
  addTrace cls (MessageData.ofFormat msg)

@[noinline] private def traceH (msg : String) : HeadM Unit := fun e => do
  if (← e.errRef.get).isSome then return ()
  let enabled ← match ← (isTracingCore `c0_hstep e.cCtx e.cSt).toBaseIO with
    | Except.ok b => pure b
    | Except.error _ => pure false
  if enabled then
    let _ ← (addTraceCore `c0_hstep msg e.cCtx e.cSt).toBaseIO

private def jnzSimpConsts : List Name := [
  ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.not_eq_true, ``Bool.not_eq_false,
  ``beq_iff_eq, ``bne_iff_ne, ``ne_eq]

private def closeDecideOne (gi : MVarId) : MetaM Bool := do
  let some pf ← withMVarCtx gi (FC.Head.proveClosedDecide? (← gi.getType)) | return false
  assignMV gi pf
  return true

private def proveDecideAnd3Go (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let [g1, g23] ← g.apply (mkConst ``And.intro) | s.restore; return false
    let [g2, g3] ← g23.apply (mkConst ``And.intro) | s.restore; return false
    if !(← closeDecideOne g1) then s.restore; return false
    if !(← closeDecideOne g2) then s.restore; return false
    if !(← closeDecideOne g3) then s.restore; return false
    return true
  catch _ => s.restore; return false

private def addSimpConsts : List Name → SimpTheorems → MetaM SimpTheorems
  | [], thms => pure thms
  | c :: cs, thms => do
    let thms' ← thms.addConst c
    addSimpConsts cs thms'

private def simpFVarOnly (g : MVarId) (fv : FVarId) (consts : List Name)
    (ext? : Option Name := none) : MetaM (Option (FVarId × MVarId)) := withMVarCtx g do
  let thms ← addSimpConsts (Elab.Tactic.simpOnlyBuiltins ++ consts) ({} : SimpTheorems)
  let mut allThms : Array SimpTheorems := #[thms]
  let mut sps : Simp.SimprocsArray := #[]
  if let some extNm := ext? then
    if let some ext ← getSimpExtension? extNm then allThms := allThms.push (← ext.getTheorems)
    if let some pExt ← Simp.getSimprocExtension? extNm then sps := sps.push (← pExt.getSimprocs)
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := allThms)
    (congrTheorems := ← getSimpCongrTheorems)
  try return (← simpLocalDecl g fv ctx sps).1 catch _ => return some (fv, g)

private def tryCloseFVarContraGo (g : MVarId) (fv : FVarId) : MetaM Bool := withMVarCtx g do
  let ty := (← instMeta (← fv.getType)).consumeMData
  let tgt ← instMeta (← g.getType)
  let hc := Expr.fvar fv
  let close (pf : Lean.Expr) : MetaM Bool := do
    assignMV g (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pf); pure true
  if ty.isConstOf ``False then close hc
  else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).consumeMData.isConstOf ``Bool then
    let la := (ty.getArg! 1).consumeMData; let ra := (ty.getArg! 2).consumeMData
    if (la.isConstOf ``Bool.true && ra.isConstOf ``Bool.false) ||
       (la.isConstOf ``Bool.false && ra.isConstOf ``Bool.true) then
      assignMV g (mkApp4 (mkConst ``Bool.noConfusion [Level.zero]) tgt la ra hc); pure true
    else pure false
  else if ty.not?.map (·.consumeMData) == some (mkConst ``True) then
    close (mkApp hc (mkConst ``True.intro))
  else
    let neArgs? :=
      if ty.isAppOfArity ``Ne 3 then some (ty.getArg! 1, ty.getArg! 2)
      else match ty.not? with
        | some e =>
          let e := e.consumeMData
          if e.isAppOfArity ``Eq 3 then some (e.getArg! 1, e.getArg! 2) else none
        | none => none
    match neArgs? with
    | some (la, ra) =>
      let same ← if la == ra then pure true
        else withNewMCtxDepth <|
          if !la.hasFVar && !ra.hasFVar && !la.hasMVar && !ra.hasMVar then
            withDefault (isDefEq la ra)
          else withReducible (isDefEq la ra)
      if same then close (mkApp hc (← mkEqRefl la)) else pure false
    | none => pure false

private def processJnzArmH (pruneJnz : Bool) (arm : MVarId) : HeadM (Option MVarId) := do
  let (hcId, arm') ← catchMeta (default, arm) (arm.intro `hc)
  let some (hcId1, arm1) ← catchMeta none (simpFVarOnly arm' hcId jnzSimpConsts (some `bv_c0))
    | return none
  setGoalsH [arm1]
  if pruneJnz then
    if ← catchMeta false (tryCloseFVarContraGo arm1 hcId1) then
      setGoalsH []; return none
    let sPrune ← saveH
    let ok ← fun ev => do
      if (← ev.errRef.get).isSome then return false
      let exfRes ← (arm1.exfalso ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
      match exfRes with
      | Except.error _ => return false
      | Except.ok exfG =>
        ev.tacSt.modify fun s => { s with goals := [exfG] }
        let bRes ← (FC.Head.runHeadBound
          ev.tacCtx ev.tacSt ev.tCtx ev.tSt ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
        match bRes with
        | Except.error _ => return false
        | Except.ok () => return (← ev.tacSt.get).goals.isEmpty
    if !ok then restoreH sPrune
  return (← getGoalsH).head?

private def clearStaleMemLoop (m0 : Lean.Expr) (decls : Array (Option LocalDecl)) :
    Nat → MVarId → MetaM MVarId
  | 0, g => pure g
  | i + 1, g => do
    match decls[i]! with
    | none => clearStaleMemLoop m0 decls i g
    | some d =>
      let isStale ← withMVarCtx g do
        let t ← instMeta d.type
        return t.isAppOf ``Std.ExtHashMap.sep && t.appArg! == m0
      let g' ← if isStale then g.tryClear d.fvarId else pure g
      clearStaleMemLoop m0 decls i g'

private def clearStaleMem (g0 : MVarId) (m0 : Lean.Expr) : MetaM MVarId := do
  let .fvar mId := m0 | return g0
  let decls ← withMVarCtx g0 do return (← getLCtx).decls.toArray
  let g ← clearStaleMemLoop m0 decls decls.size g0
  g.tryClear mId

private def isJoinPremise (xs : Array Lean.Expr) (concl : Lean.Expr) (jId : FVarId) :
    MetaM Bool := do
  if xs.size < 1 then return false
  let prem ← inferType xs[xs.size - 1]!
  let isStackDone := xs.size == 3 && prem.isAppOfArity ``Exists 2 &&
    (match prem.getArg! 1 with
     | .lam _ _ body _ =>
       body.isAppOfArity ``And 2 &&
       let sepApp := body.getArg! 0
       sepApp.getAppFn.isConstOf ``Std.ExtHashMap.sep && sepApp.getAppNumArgs ≥ 3 &&
         (sepApp.getArg! (sepApp.getAppNumArgs - 3)).isAppOf ``Eq &&
         (sepApp.getArg! (sepApp.getAppNumArgs - 2)).isAppOf ``LeanQbe.T.region
     | _ => false)
  return concl.getAppFn.isFVarOf jId &&
    (prem.isAppOf ``LeanQbe.T.wp || prem.isAppOf ``LeanQbe.T.wpRo ||
      prem.isAppOf ``LeanQbe.T.wpRoInd || isStackDone)

private def findJoinHypLoop (jId : FVarId) (decls : Array (Option LocalDecl)) :
    Nat → MetaM (Option Lean.Expr)
  | 0 => pure none
  | i + 1 => do
    match decls[i]! with
    | none => findJoinHypLoop jId decls i
    | some d =>
      let ok ← forallTelescopeReducing d.type (fun xs concl => isJoinPremise xs concl jId)
      if ok then return some d.toExpr
      findJoinHypLoop jId decls i

private def findJoinHyp (g : MVarId) (jId : FVarId) : MetaM (Option Lean.Expr) :=
  withMVarCtx g do
  let decls := (← getLCtx).decls.toArray
  findJoinHypLoop jId decls decls.size

private def findLenHypLoop (lenProp : Lean.Expr) (decls : Array (Option LocalDecl)) :
    Nat → MetaM (Option Lean.Expr)
  | 0 => pure none
  | i + 1 => do
    match decls[i]! with
    | none => findLenHypLoop lenProp decls i
    | some dl =>
      if dl.isImplementationDetail then findLenHypLoop lenProp decls i
      else if ← withNewMCtxDepth (withDefault (isDefEq (← instMeta dl.type) lenProp)) then
        return some dl.toExpr
      else findLenHypLoop lenProp decls i

private def tryReclaimLoop (g : MVarId) (mOut p size : Lean.Expr)
    (decls : Array (Option LocalDecl)) : Nat → MetaM (Option MVarId)
  | 0 => pure none
  | i + 1 => do
    match decls[i]! with
    | none => tryReclaimLoop g mOut p size decls i
    | some d =>
      if d.isImplementationDetail then tryReclaimLoop g mOut p size decls i
      else
        let dTy ← instMeta d.type
        if !(dTy.getAppFn.isConstOf ``Std.ExtHashMap.sep && dTy.getAppNumArgs ≥ 3) then
          tryReclaimLoop g mOut p size decls i
        else
          let dMem := dTy.getArg! (dTy.getAppNumArgs - 1)
          let lhs := dTy.getArg! (dTy.getAppNumArgs - 3)
          if !(lhs.isAppOfArity ``LeanQbe.T.bytes 2) then
            tryReclaimLoop g mOut p size decls i
          else if !(← withNewMCtxDepth (withReducible (isDefEq dMem mOut))) then
            tryReclaimLoop g mOut p size decls i
          else if !(← withNewMCtxDepth (withDefault (isDefEq (lhs.getArg! 0) p))) then
            tryReclaimLoop g mOut p size decls i
          else
            let lenProp ← mkEq (← mkAppM ``List.length #[lhs.getArg! 1]) size
            match ← findLenHypLoop lenProp decls decls.size with
            | none => tryReclaimLoop g mOut p size decls i
            | some hlen =>
              let s ← saveState
              let res? ← try
                let pf ← mkAppM ``FC.Head.reclaim_stackalloc_of_framed #[d.toExpr, hlen]
                let [gCont] ← g.apply pf | s.restore; pure none
                let (_, gCont') ← gCont.intro `m'
                let (_, gCont'') ← gCont'.intro `hm'
                pure (some gCont'')
              catch _ => s.restore; pure none
              match res? with
              | some gDone => pure (some gDone)
              | none => tryReclaimLoop g mOut p size decls i

private def tryReclaimStackalloc (g : MVarId) (ty : Lean.Expr) : MetaM (Option MVarId) :=
  withMVarCtx g do
    unless ty.isAppOfArity ``Exists 2 do return none
    let .lam _ _ body _ := ty.getArg! 1 | return none
    unless body.isAppOfArity ``And 2 do return none
    let sepApp := body.getArg! 0
    unless sepApp.getAppFn.isConstOf ``Std.ExtHashMap.sep && sepApp.getAppNumArgs ≥ 3 do
      return none
    let regApp := sepApp.getArg! (sepApp.getAppNumArgs - 2)
    let mOut := sepApp.getArg! (sepApp.getAppNumArgs - 1)
    unless regApp.isAppOfArity ``LeanQbe.T.region 2 do return none
    let decls := (← getLCtx).decls.toArray
    tryReclaimLoop g mOut (regApp.getArg! 0) (regApp.getArg! 1) decls decls.size

private def mkValsRefl (ts args : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let vs := FC.Head.reduceSmall (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.vals) ts args)
  let tupTy := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Tup)
    (Lean.mkConst ``LeanQbe.T.Ty) (Lean.mkConst ``LeanQbe.T.Val) ts
  (vs, FC.Head.mkRefl0 tupTy vs)

private def stepPreWpMeta (g : MVarId) (ty : Lean.Expr) : MetaM (Option MVarId) :=
  withMVarCtx g do
  if ty.isAppOfArity ``And 2 then
    let lhs := (ty.getArg! 0).consumeMData.headBeta
    if lhs.isAppOfArity ``LE.le 4 && (lhs.getArg! 0).consumeMData.isConstOf ``Nat then
      if let some hlePf ← FC.Head.proveClosedDecide? lhs then
        let rhs := ty.getArg! 1
        let hp ← mkFreshExprSyntheticOpaqueMVar rhs
        assignMV g (Lean.mkAppN (Lean.mkConst ``FC.Head.head_strip_le)
          #[lhs.getArg! 2, lhs.getArg! 3, rhs, hlePf, hp])
        return some hp.mvarId!
    return none
  let fnIdx? :=
    if ty.isAppOf ``LeanQbe.T.Func.wp && ty.getAppNumArgs ≥ 4 then some (``LeanQbe.T.Func.wp, 3)
    else if ty.isAppOf ``LeanQbe.T.Func.wpRo && ty.getAppNumArgs ≥ 5 then
      some (``LeanQbe.T.Func.wpRo, 4)
    else if ty.isAppOf ``LeanQbe.T.Func.wpRoInd && ty.getAppNumArgs ≥ 6 then
      some (``LeanQbe.T.Func.wpRoInd, 5)
    else none
  let some (fnNm, idx) := fnIdx? | return none
  let arg := (ty.getArg! idx).consumeMData
  if idx == 3 && arg.isAppOfArity ``LeanQbe.T.Fn.body 1 then
    if let some fnC := arg.appArg!.consumeMData.getAppFn.constName? then
      let thms ← ({} : SimpTheorems).addDeclToUnfold fnC
      let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
        (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      return (← dsimpGoal g ctx #[] (simplifyTarget := true)).1
  let some c := arg.getAppFn.constName? | return none
  let g1 ← Meta.unfoldTarget g fnNm
  return some (← Meta.unfoldTarget g1 c)

private def finishStoreMeta (hk : MVarId) (m : Lean.Expr) : MetaM (List MVarId) := do
  let (_, hk') ← hk.intro `m
  let (hMemId, hk'') ← hk'.intro `hm
  let hasEmp ← withMVarCtx hk'' do
    let hmTy ← instMeta (← hMemId.getType)
    return hmTy.isAppOf ``Std.ExtHashMap.sep &&
      (FC.Head.sepClauses hmTy.appFn!).any (·.consumeMData.isConstOf ``Std.ExtHashMap.emp)
  if hasEmp then
    match ← simpFVarOnly hk'' hMemId [``Std.ExtHashMap.sep_emp] with
    | some (_, hk''') => return [← clearStaleMem hk''' m]
    | none => return []
  return [← clearStaleMem hk'' m]

private def exprNs : Name := `LeanQbe.T.Expr

@[noinline] private def stepPureWpMeta (g : MVarId)
    (wpArgs : Array Lean.Expr) (ctor : String) (e : Lean.Expr) :
    MetaM (Option (List MVarId)) := withMVarCtx g do
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let n := e.getAppNumArgs
  match ctor, n with
  | "jump", 6 =>
    let ts := e.getArg! 3; let L := e.getArg! 4; let args := e.getArg! 5
    let L' := FC.Head.reduceSmall L
    let (vs, hvs) := mkValsRefl ts args
    let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_jump
      #[Γ, rs, Q, X, m, ts, L, L', args, vs,
        FC.Head.mkRefl0 (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Cont) ts) L', hvs]
    return some [hk]
  | "ret", 4 =>
    let args := e.getArg! 3
    let (vs, hvs) := mkValsRefl rs args
    let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_ret #[Γ, rs, Q, X, m, args, vs, hvs]
    return some [hk]
  | "exit", 6 =>
    let f := e.getArg! 3; let as := e.getArg! 4; let args := e.getArg! 5
    let (vs, hvs) := mkValsRefl as args
    let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_exit
      #[Γ, rs, Q, X, m, as, f, args, vs, hvs]
    return some [hk]
  | "stackalloc", 8 =>
    let size := e.getArg! 3; let align := e.getArg! 4; let ts := e.getArg! 5
    let body := e.getArg! 6; let k := e.getArg! 7
    let (hOk, hBody) ← FC.Head.assignHead2 g ``FC.Head.head_wp_stackalloc_direct
      #[Γ, rs, Q, X, m, ts, size, align, body, k]
    let (_, gBody) ← hBody.intros
    if ← proveDecideAnd3Go hOk then return some [gBody] else return some [hOk, gBody]
  | _, _ => return none

@[noinline] private def stepLetHeadH (g : MVarId) (wpArgs : Array Lean.Expr)
    (e : Lean.Expr) : HeadM HeadStepRes := do
  if e.getAppNumArgs != 6 then return .stuck
  let s ← saveH
  let res? ← fun ev => do
    let act := g.withContext (FC.Head.stepLetHead g wpArgs (e.getArg! 4) (e.getArg! 5))
    match ← (act ev.tacCtx ev.tacSt ev.tCtx ev.tSt ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO with
    | Except.ok r => return r
    | Except.error _ => return none
  match res? with
  | some gs => setGoalsH gs; return .progressed
  | none => restoreH s; return .stuck

@[noinline] private def stepGroupHeadH (unrollGroup : Bool) (g : MVarId)
    (e : Lean.Expr) : HeadM HeadStepRes := do
  if !unrollGroup || e.getAppNumArgs != 6 then return .stuck
  let .lam _ _ b _ := (e.getArg! 4).consumeMData | return .stuck
  if b.hasLooseBVars then return .stuck
  let isSingle ← withGoalMetaH g false do
    let s1 ← whnfR (e.getArg! 3)
    return s1.isAppOfArity ``List.cons 3 && (← whnfR (s1.getArg! 2)).isAppOfArity ``List.nil 1
  if !isSingle then return .stuck
  let gNorm ← catchTac g (FC.Head.normStoppedGoal g)
  let gs? ← catchMeta none do
    let [g'] ← gNorm.apply (mkConst ``LeanQbe.T.wp_unroll_group) | return none
    let (_, g1) ← g'.intro `J
    let (_, g2) ← g1.intro `hJ
    return some [g2]
  match gs? with
  | some gs => setGoalsH gs; return .progressed
  | none => return .stuck

@[noinline] private def stepLoadHeadH (cfg : HeadStepConfig) (g : MVarId)
    (wpArgs : Array Lean.Expr) (e : Lean.Expr) : HeadM HeadStepRes := do
  if !cfg.stepMem || e.getAppNumArgs != 6 then return .stuck
  let memSolve ← headMemSolverRef.get
  let s ← saveH
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let t := e.getArg! 3; let a := e.getArg! 4; let k := e.getArg! 5
  let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
  let (hl, hk) ← withGoalMetaH g (default, default) do
    let vMVar ← mkFreshExprMVar (some (FC.Head.mkValTy t))
    FC.Head.assignHead2 g ``FC.Head.head_wp_load
      #[Γ, rs, Q, X, m, t, a, addr, k, vMVar,
        FC.Head.mkRefl0 (FC.Head.mkBvTy (mkNatLit 64)) addr]
  match ← catchTac (.error "headMemSolve error") (memSolve true hl addr cfg.useBound) with
  | .ok () => setGoalsH [hk]; return .progressed
  | .error msg => restoreH s; return .memFailed msg

@[noinline] private def stepStoreHeadH (cfg : HeadStepConfig) (g : MVarId)
    (wpArgs : Array Lean.Expr) (e : Lean.Expr) : HeadM HeadStepRes := do
  if !cfg.stepMem || e.getAppNumArgs != 7 then return .stuck
  let memSolve ← headMemSolverRef.get
  let s ← saveH
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let t := e.getArg! 3; let v := e.getArg! 4; let a := e.getArg! 5; let k := e.getArg! 6
  let val := FC.Head.reduceArgVal t v
  let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
  let (hs, hk) ← withGoalMetaH g (default, default) do
    let memTy ← inferType m
    let memPredTy := Lean.Expr.forallE `m memTy (.sort Level.zero) .default
    let pMVar ← mkFreshExprMVar (some memPredTy)
    let rMVar ← mkFreshExprMVar (some memPredTy)
    FC.Head.assignHead2 g ``FC.Head.head_wp_store
      #[Γ, rs, Q, X, m, t, v, a, val, addr, k, pMVar, rMVar,
        FC.Head.mkRefl0 (FC.Head.mkValTy t) val,
        FC.Head.mkRefl0 (FC.Head.mkBvTy (mkNatLit 64)) addr]
  match ← catchTac (.error "headMemSolve error") (memSolve false hs addr cfg.useBound) with
  | .ok () =>
    let gs ← catchMeta [] (finishStoreMeta hk m)
    setGoalsH gs
    return .progressed
  | .error msg => restoreH s; return .memFailed msg

@[noinline] private def stepJnzHeadH (cfg : HeadStepConfig) (g : MVarId)
    (wpArgs : Array Lean.Expr) (e : Lean.Expr) : HeadM HeadStepRes := do
  if !cfg.splitJnz || e.getAppNumArgs != 6 then return .stuck
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
  let vc := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.Ty.bool) c
  let (h1, h2) ← withGoalMetaH g (default, default) do
    FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
      #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (Lean.mkConst ``Bool) vc]
  let g1? ← processJnzArmH cfg.pruneJnz h1
  let g2? ← processJnzArmH cfg.pruneJnz h2
  setGoalsH (g1?.toList ++ g2?.toList)
  return .progressed

private def stepNonWpMeta (g : MVarId) (ty : Lean.Expr) : MetaM (Option (List MVarId)) := do
  if let some gCont ← tryReclaimStackalloc g ty then
    return some [gCont]
  if let .fvar jId := (FC.Head.reduceSmall ty.getAppFn).consumeMData then
    if let some h ← findJoinHyp g jId then
      let s ← saveState
      try return some (← g.apply h)
      catch _ => s.restore; return none
  return none

private def headStepOnceResH (cfg : HeadStepConfig) : HeadM HeadStepRes := do
  let g :: _ ← getGoalsH | return .stuck
  let ty ← withGoalMetaH g default do
    return (← instMeta (← g.getType)).consumeMData.headBeta.consumeMData
  if let some g' ← catchMeta none (stepPreWpMeta g ty) then
    setGoalsH [g']; return .progressed
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let wpArgs := ty.getAppArgs
    let e ← withGoalMetaH g wpArgs[4]! (FC.Head.whnfHeadExpr wpArgs[4]!)
    match e.getAppFn.constName? with
    | some (.str p ctor) =>
      if p != exprNs then return .stuck
      match ctor with
      | "let_" => return ← stepLetHeadH g wpArgs e
      | "load" => return ← stepLoadHeadH cfg g wpArgs e
      | "store" => return ← stepStoreHeadH cfg g wpArgs e
      | "jnz" => return ← stepJnzHeadH cfg g wpArgs e
      | "group" => return ← stepGroupHeadH cfg.unrollGroup g e
      | _ =>
        match ← catchMeta none (stepPureWpMeta g wpArgs ctor e) with
        | some gs => setGoalsH gs; return .progressed
        | none => return .stuck
    | _ => return .stuck
  match ← catchMeta none (stepNonWpMeta g ty) with
  | some gs => setGoalsH gs; return .progressed
  | none => return .stuck

private def normRemainingGoals : List MVarId → Array MVarId → HeadM (Array MVarId)
  | [], out => pure out
  | g :: gs, out => do
    if ← isAssignedH g then normRemainingGoals gs out
    else
      let g' ← catchTac g (FC.Head.normStoppedGoal g)
      normRemainingGoals gs (out.push g')

private def headStepsWorklist (cfg : HeadStepConfig) :
    Nat → Nat → List MVarId → Array MVarId → Bool → Option String →
    HeadM (Bool × Option String)
  | 0, _, todo, out, anyP, err? => do
    let out' ← normRemainingGoals todo out
    setGoalsH out'.toList
    return (anyP, err?)
  | _, _, [], out, anyP, err? => do
    setGoalsH out.toList
    return (anyP, err?)
  | ops + 1, rem, g :: gs, out, anyP, err? => fun ev => do
    if (← ev.errRef.get).isSome then return (anyP, err?)
    checkSysH ev
    if ← isAssignedH g ev then
      headStepsWorklist cfg ops rem gs out anyP err? ev
    else if rem == 0 then
      let g' ← catchTac g (FC.Head.normStoppedGoal g) ev
      headStepsWorklist cfg ops 0 gs (out.push g') anyP err? ev
    else
      setGoalsH [g] ev
      match ← headStepOnceResH cfg ev with
      | .progressed =>
        let subGs ← getGoalsH ev
        headStepsWorklist cfg ops (rem - 1) (subGs ++ gs) out true err? ev
      | .stuck =>
        let g' ← catchTac g (FC.Head.normStoppedGoal g) ev
        headStepsWorklist cfg ops rem gs (out.push g') anyP err? ev
      | .memFailed msg =>
        traceH msg ev
        if cfg.strictMem then
          failH msg ev
          return (anyP, some msg)
        let err?' := match err? with | some _ => err? | none => some msg
        let g' ← catchTac g (FC.Head.normStoppedGoal g) ev
        headStepsWorklist cfg ops rem gs (out.push g') anyP err?' ev

private def headStepsLoopH (cfg : HeadStepConfig) (fuel : Nat) :
    HeadM (Bool × Option String) := do
  if fuel == 0 then return (false, none)
  checkSysH
  let gs ← getGoalsH
  headStepsWorklist cfg (fuel + 65536) fuel gs #[] false none

private def stepCallHeadMeta (g : MVarId) : MetaM (Option MVarId) := withMVarCtx g do
  let ty := (← instMeta (← g.getType)).consumeMData.headBeta.consumeMData
  let some v := FC.Head.wpView? ty | return none
  let Γ := v.Γ; let rs := v.rs; let Q := v.Q; let X := v.X; let m := v.m
  let e ← FC.Head.whnfHeadExpr v.e
  unless e.isAppOfArity ``LeanQbe.T.Expr.call 9 do return none
  let f := e.getArg! 3; let as := e.getArg! 4; let bs := e.getArg! 5
  let args := e.getArg! 6; let k := e.getArg! 7; let hint := e.getArg! 8
  let (vs, hvs) := mkValsRefl as args
  let (callLem, callRetLem, pfx) : Name × Name × Array Lean.Expr := match v.kind, v.ro?, v.Ψ? with
    | .wpRo, some ro, _ => (`FC.Head.head_wpRo_call, `FC.Head.head_wpRo_call_ret, #[ro, Γ])
    | .wpRoInd, some ro, some Ψ =>
      (`FC.Head.head_wpRoInd_call, `FC.Head.head_wpRoInd_call_ret, #[ro, Γ, Ψ])
    | _, _, _ => (``FC.Head.head_wp_call, ``FC.Head.head_wp_call_ret, #[Γ])
  let k0 := k.consumeMData.headBeta.consumeMData
  if let .lam rName _ kBody rBi := k0 then
    let kBody' := kBody.consumeMData
    if kBody'.isAppOfArity ``LeanQbe.T.Expr.ret 4 then
      let retArgsRaw := kBody'.getArg! 3
      let bsTupTy := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Tup)
        (Lean.mkConst ``LeanQbe.T.Ty) (Lean.mkConst ``LeanQbe.T.Val) bs
      let retK := Lean.Expr.lam rName bsTupTy retArgsRaw rBi
      let mTy ← inferType m
      let postTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Post) bs
      let (outPost, lhsPost) ← withLocalDecl rName rBi bsTupTy fun rFVar =>
        withLocalDeclD `m' mTy fun mFVar => do
          let retVals := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.vals) rs
            (retArgsRaw.instantiate1 rFVar)
          let outP ← mkLambdaFVars #[rFVar, mFVar]
            (Lean.mkApp2 Q (FC.Head.reduceSmall retVals) mFVar)
          let lhsP ← mkLambdaFVars #[rFVar, mFVar] (Lean.mkApp2 Q retVals mFVar)
          return (outP, lhsP)
      if ← isDefEq lhsPost outPost then
        return some (← FC.Head.assignHead1 g callRetLem
          (pfx ++ #[rs, Q, X, m, as, bs, hint, f, args, vs, retK, outPost, hvs,
            FC.Head.mkRefl0 postTy outPost]))
  return some (← FC.Head.assignHead1 g callLem
    (pfx ++ #[rs, Q, X, m, as, bs, hint, f, args, vs, k, hvs]))

private def headStepOnceGo (cfg : HeadStepConfig) : TacticM Bool := do
  match ← withHCEnv (headStepOnceResH cfg) with
  | .progressed =>
    setGoals (← (← getUnsolvedGoals).mapM FC.Head.normStoppedGoal)
    return true
  | .stuck => return false
  | .memFailed msg => failTac msg

private def headStepOrThrow (cfg : HeadStepConfig) (tag : String) : TacticM Unit := do
  unless ← headStepOnceGo cfg do failTac (tag ++ ": no step applies")

private def runHeadSplit (useBound : Bool := true) : TacticM Unit :=
  focus do
    let _ ← withHCEnv (headStepsLoopH { unrollGroup := false, splitJnz := false, useBound } 2000)
    let _ ← headStepOnceGo { unrollGroup := false, splitJnz := true, pruneJnz := false, useBound }

end

public meta section

/-- Invoke `LeanQbe.T.t_wp_unfold` with zero syntax quotation. -/
def runWpUnfold : TacticM Unit :=
  FC.Head.evalTacticStr "t_wp_unfold"

/-- Close a 3-way conjunction goal `A ∧ B ∧ C` (e.g. `StackAllocOk`) via `proveClosedDecide?`. -/
def proveDecideAnd3 (g : MVarId) : MetaM Bool := proveDecideAnd3Go g

/-- Close `g` (`: Prop`) in `O(1)` if `fv` is directly contradictory (`False`, `true = false` /
`false = true`, `a ≠ a`, or `¬ True`) without scanning `lctx` via `contradictionCore`. -/
def tryCloseFVarContra (g : MVarId) (fv : FVarId) : MetaM Bool := tryCloseFVarContraGo g fv

/-- Intro `hc`, normalize `jnz` condition with `bv_c0`, and optionally prune dead branch. -/
def processJnzArm (pruneJnz : Bool) (arm : MVarId) : TacticM (Option MVarId) :=
  withHCEnv (processJnzArmH pruneJnz arm)

/-- Single `O(1)` symbolic-execution step on the main goal (zero `MVarId.change` on straight-line
`let_` / `load` / `store` / `jnz` / `jump` / `ret` / `exit` steps). -/
def headStepOnceRes (cfg : HeadStepConfig := {}) : TacticM HeadStepRes :=
  withHCEnv (headStepOnceResH cfg)

/-- Single `O(1)` step on the main goal; `false` if stuck, throws on unmatched memory goal. -/
def headStepOnce (cfg : HeadStepConfig := {}) : TacticM Bool := headStepOnceGo cfg

/-- Loop `headStepOnceRes` up to `fuel` total steps across all branches, normalizing stopped
goals once. -/
def headStepsLoop (cfg : HeadStepConfig) (fuel : Nat) :
    TacticM (Bool × Option String) :=
  withHCEnv (headStepsLoopH cfg fuel)

/-- Repeatedly run `headStepOnceRes` up to `fuel` steps, normalizing stopped goals once. -/
def headSteps (cfg : HeadStepConfig := {}) (fuel : Nat := 10000) : TacticM Unit := do
  let (progressed, err?) ← withHCEnv (headStepsLoopH cfg fuel)
  if !progressed then
    if let some msg := err? then failTac msg

/-- Single `O(1)` head step for `Expr.call f args k`: emits `head_wp_call_ret` when `k` is a
direct tail `Expr.ret` (simplifying `vals` cleanly for forwarding wrappers), else `head_wp_call`. -/
def stepCallHead : TacticM Bool := do
  let g ← FC.Head.normStoppedGoal (← getMainGoal)
  replaceMainGoal [g]
  match ← stepCallHeadMeta g with
  | some hk => setGoals [hk]; return true
  | none => return false

-- `O(1)` head-only C0 step tactics (`c0_hstep*`, `c0_hsteps*`, `c0_hfast*`, `c0_hsplit*`).
elab "c0_hstep" : tactic => headStepOrThrow {} "c0_hstep"
elab "c0_hstep_np" : tactic => headStepOrThrow { pruneJnz := false } "c0_hstep_np"
elab "c0_hsteps" : tactic => headSteps {} 10000
elab "c0_hsteps!" : tactic => headSteps { strictMem := true } 10000
elab "c0_hfast" : tactic => headSteps { pruneJnz := false } 10000
elab "c0_hsteps_np" : tactic => headSteps { pruneJnz := false } 10000
elab "c0_hsteps_nogrp" : tactic => headSteps { unrollGroup := false } 10000
elab "c0_hfast_nogrp" : tactic => headSteps { unrollGroup := false, pruneJnz := false } 10000
elab "c0_hsplit" : tactic => runHeadSplit true
elab "c0_hstep_nobound" : tactic =>
  headStepOrThrow { pruneJnz := false, useBound := false } "c0_hstep_nobound"
elab "c0_hsteps_nobound" : tactic => headSteps { useBound := false } 10000
elab "c0_hsteps_nogrp_nobound" : tactic =>
  headSteps { unrollGroup := false, useBound := false } 10000
elab "c0_hfast_nobound" : tactic => headSteps { pruneJnz := false, useBound := false } 10000
elab "c0_hfast_nogrp_nobound" : tactic =>
  headSteps { unrollGroup := false, pruneJnz := false, useBound := false } 10000
elab "c0_hsplit_nobound" : tactic => runHeadSplit false
elab "c0_hcall" h:term : tactic => do
  unless ← stepCallHead do
    failTac "c0_hcall: goal is not a `wp … (.call …)` call site"
  evalApplyLikeTactic (fun g e => g.apply e (term? := some (MessageData.ofExpr e))) h

/-- `O(1)` head-only straight-line `wp` stepper stopping cleanly before `jnz`, `group`, `load`,
`store`, and calls with zero `Meta.Grind` spinup (never invokes legacy `headMemSolverRef`). -/
def runFstepsStraight (strict : Bool := false) (fuel : Nat := 10000) : TacticM Unit := do
  let (progressed, _) ← withHCEnv (headStepsLoopH
    { unrollGroup := false, splitJnz := false, stepMem := false } fuel)
  if strict && !progressed then
    failTac "fsteps_straight!: no straight-line step applies"

syntax (name := tacFstepsStraight) "fsteps_straight" : tactic
syntax (name := tacFstepsStraightBang) "fsteps_straight!" : tactic
@[tactic tacFstepsStraight] def evalTacFstepsStraight : Tactic := fun _ =>
  runFstepsStraight false 10000
@[tactic tacFstepsStraightBang] def evalTacFstepsStraightBang : Tactic := fun _ =>
  runFstepsStraight true 10000

end

end FC.HeadCore
