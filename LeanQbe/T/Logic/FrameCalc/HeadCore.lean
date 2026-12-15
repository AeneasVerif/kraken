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

public meta section

namespace FC.HeadCore

open Lean Meta Elab Tactic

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

private def jnzSimpConsts : List Name := [
  ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.not_eq_true, ``Bool.not_eq_false,
  ``beq_iff_eq, ``bne_iff_ne, ``ne_eq]

/-- Invoke `LeanQbe.T.t_wp_unfold` with zero syntax quotation. -/
def runWpUnfold : TacticM Unit :=
  FC.Head.evalTacticStr "t_wp_unfold"

/-- Close a 3-way conjunction goal `A ∧ B ∧ C` (e.g. `StackAllocOk`) via `proveClosedDecide?`. -/
def proveDecideAnd3 (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let [g1, g23] ← g.apply (mkConst ``And.intro) | s.restore; return false
    let [g2, g3] ← g23.apply (mkConst ``And.intro) | s.restore; return false
    for gi in [g1, g2, g3] do
      let some pf ← gi.withContext (FC.Head.proveClosedDecide? (← gi.getType))
        | s.restore; return false
      gi.assign pf
    return true
  catch _ => s.restore; return false

private def simpFVarOnly (g : MVarId) (fv : FVarId) (consts : List Name)
    (ext? : Option Name := none) : MetaM (Option (FVarId × MVarId)) := g.withContext do
  let thms ← (Elab.Tactic.simpOnlyBuiltins ++ consts).foldlM (·.addConst ·) ({} : SimpTheorems)
  let mut allThms : Array SimpTheorems := #[thms]
  let mut sps : Simp.SimprocsArray := #[]
  if let some extNm := ext? then
    if let some ext ← getSimpExtension? extNm then allThms := allThms.push (← ext.getTheorems)
    if let some pExt ← Simp.getSimprocExtension? extNm then sps := sps.push (← pExt.getSimprocs)
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := allThms)
    (congrTheorems := ← getSimpCongrTheorems)
  try return (← simpLocalDecl g fv ctx sps).1 catch _ => return some (fv, g)

/-- Close `g` (`: Prop`) in `O(1)` if `fv` is directly contradictory (`False`, `true = false` /
`false = true`, `a ≠ a`, or `¬ True`) without scanning `lctx` via `contradictionCore`. -/
def tryCloseFVarContra (g : MVarId) (fv : FVarId) : MetaM Bool := g.withContext do
  let ty := (← instantiateMVars (← fv.getType)).consumeMData
  let tgt ← instantiateMVars (← g.getType)
  let hc := Expr.fvar fv
  let close (pf : Lean.Expr) : MetaM Bool := do
    g.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pf); pure true
  if ty.isConstOf ``False then close hc
  else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).consumeMData.isConstOf ``Bool then
    let la := (ty.getArg! 1).consumeMData; let ra := (ty.getArg! 2).consumeMData
    if (la.isConstOf ``Bool.true && ra.isConstOf ``Bool.false) ||
       (la.isConstOf ``Bool.false && ra.isConstOf ``Bool.true) then
      g.assign (mkApp4 (mkConst ``Bool.noConfusion [Level.zero]) tgt la ra hc); pure true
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

/-- Intro `hc`, normalize `jnz` condition with `bv_c0`, and optionally prune dead branch. -/
def processJnzArm (pruneJnz : Bool) (arm : MVarId) : TacticM (Option MVarId) := do
  let (hcId, arm') ← arm.intro `hc
  let some (hcId1, arm1) ← simpFVarOnly arm' hcId jnzSimpConsts (some `bv_c0) | return none
  setGoals [arm1]
  if pruneJnz then
    if ← tryCloseFVarContra arm1 hcId1 then setGoals []; return none
    let sPrune ← saveState
    try
      setGoals [← arm1.exfalso]
      FC.Head.runHeadBound
      if !(← getUnsolvedGoals).isEmpty then sPrune.restore
    catch _ => sPrune.restore
  return (← getUnsolvedGoals).head?

private def clearStaleMem (g0 : MVarId) (m0 : Lean.Expr) : MetaM MVarId := do
  let .fvar mId := m0 | return g0
  let mut g := g0
  let decls ← g.withContext do return (← getLCtx).decls.toArray.reverse
  for d in decls do
    let some d := d | continue
    let isStale ← g.withContext do
      let t ← instantiateMVars d.type
      return t.isAppOf ``Std.ExtHashMap.sep && t.appArg! == m0
    if isStale then g ← g.tryClear d.fvarId
  g.tryClear mId

private def findJoinHyp (g : MVarId) (jId : FVarId) : MetaM (Option Lean.Expr) := g.withContext do
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    let ok ← forallTelescopeReducing d.type fun xs concl => do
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
    if ok then return some d.toExpr
  return none

private def tryReclaimStackalloc (g : MVarId) (ty : Lean.Expr) : MetaM (Option MVarId) :=
  g.withContext do
    unless ty.isAppOfArity ``Exists 2 do return none
    let .lam _ _ body _ := ty.getArg! 1 | return none
    unless body.isAppOfArity ``And 2 do return none
    let sepApp := body.getArg! 0
    unless sepApp.getAppFn.isConstOf ``Std.ExtHashMap.sep && sepApp.getAppNumArgs ≥ 3 do
      return none
    let regApp := sepApp.getArg! (sepApp.getAppNumArgs - 2)
    let mOut := sepApp.getArg! (sepApp.getAppNumArgs - 1)
    unless regApp.isAppOfArity ``LeanQbe.T.region 2 do return none
    let p := regApp.getArg! 0
    let size := regApp.getArg! 1
    for d in (← getLCtx).decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let dTy ← instantiateMVars d.type
      unless dTy.getAppFn.isConstOf ``Std.ExtHashMap.sep && dTy.getAppNumArgs ≥ 3 do continue
      let dMem := dTy.getArg! (dTy.getAppNumArgs - 1)
      unless ← withNewMCtxDepth (withReducible (isDefEq dMem mOut)) do continue
      let lhs := dTy.getArg! (dTy.getAppNumArgs - 3)
      unless lhs.isAppOfArity ``LeanQbe.T.bytes 2 do continue
      let p' := lhs.getArg! 0
      let bs := lhs.getArg! 1
      unless ← withNewMCtxDepth (withDefault (isDefEq p' p)) do continue
      let lenProp ← mkEq (← mkAppM ``List.length #[bs]) size
      let mut hlen? : Option Lean.Expr := none
      for dl in (← getLCtx).decls.toArray.reverse do
        let some dl := dl | continue
        if dl.isImplementationDetail then continue
        if ← withNewMCtxDepth (withDefault (isDefEq (← instantiateMVars dl.type) lenProp)) then
          hlen? := some dl.toExpr; break
      let some hlen := hlen? | continue
      let s ← saveState
      try
        let pf ← mkAppM ``FC.Head.reclaim_stackalloc_of_framed #[d.toExpr, hlen]
        let [gCont] ← g.apply pf | s.restore; continue
        let (_, gCont') ← gCont.intro `m'
        let (_, gCont'') ← gCont'.intro `hm'
        return some gCont''
      catch _ => s.restore
    return none

private def mkValsRefl (ts args : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let vs := FC.Head.reduceSmall (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.vals) ts args)
  let tupTy := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Tup)
    (Lean.mkConst ``LeanQbe.T.Ty) (Lean.mkConst ``LeanQbe.T.Val) ts
  (vs, FC.Head.mkRefl0 tupTy vs)

private def stepPreWpMeta (g : MVarId) (ty : Lean.Expr) : MetaM (Option MVarId) := g.withContext do
  if ty.isAppOfArity ``And 2 then
    let lhs := (ty.getArg! 0).consumeMData.headBeta
    if lhs.isAppOfArity ``LE.le 4 && (lhs.getArg! 0).consumeMData.isConstOf ``Nat then
      if let some hlePf ← FC.Head.proveClosedDecide? lhs then
        let rhs := ty.getArg! 1
        let hp ← mkFreshExprSyntheticOpaqueMVar rhs
        g.assign (Lean.mkAppN (Lean.mkConst ``FC.Head.head_strip_le)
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
  let hasEmp ← hk''.withContext do
    let hmTy ← instantiateMVars (← hMemId.getType)
    return hmTy.isAppOf ``Std.ExtHashMap.sep &&
      (FC.Head.sepClauses hmTy.appFn!).any (·.consumeMData.isConstOf ``Std.ExtHashMap.emp)
  if hasEmp then
    match ← simpFVarOnly hk'' hMemId [``Std.ExtHashMap.sep_emp] with
    | some (_, hk''') => return [← clearStaleMem hk''' m]
    | none => return []
  return [← clearStaleMem hk'' m]

/-- Single `O(1)` symbolic-execution step on the main goal (zero `MVarId.change` on straight-line
`let_` / `load` / `store` / `jnz` / `jump` / `ret` / `exit` steps). -/
def headStepOnceRes (cfg : HeadStepConfig := {}) : TacticM HeadStepRes := withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  -- 1-2. Strip closed `a ≤ b ∧ P` or unfold `Func.wp` / `wpRo` / `wpRoInd`
  if let some g' ← stepPreWpMeta g ty then
    setGoals [g']; return .progressed
  -- 3. Dispatch on head constructor of `wp Γ Q X e m`
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let wpArgs := ty.getAppArgs
    let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
    let X := wpArgs[3]!; let m := wpArgs[5]!
    let e ← FC.Head.whnfHeadExpr wpArgs[4]!
    let memSolve ← headMemSolverRef.get
    match e.getAppFn.constName? with
    | some ``LeanQbe.T.Expr.let_ =>
      if e.getAppNumArgs != 6 then return .stuck
      let s ← saveState
      try
        match ← FC.Head.stepLetHead g wpArgs (e.getArg! 4) (e.getArg! 5) with
        | some gs => setGoals gs; return .progressed
        | none => s.restore; return .stuck
      catch _ => s.restore; return .stuck
    | some ``LeanQbe.T.Expr.load =>
      if !cfg.stepMem || e.getAppNumArgs != 6 then return .stuck
      let s ← saveState
      let t := e.getArg! 3; let a := e.getArg! 4; let k := e.getArg! 5
      let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
      let vMVar ← mkFreshExprMVar (some (FC.Head.mkValTy t))
      let (hl, hk) ← FC.Head.assignHead2 g ``FC.Head.head_wp_load
        #[Γ, rs, Q, X, m, t, a, addr, k, vMVar,
          FC.Head.mkRefl0 (FC.Head.mkBvTy (mkNatLit 64)) addr]
      match ← memSolve true hl addr cfg.useBound with
      | .ok () => setGoals [hk]; return .progressed
      | .error msg => s.restore; return .memFailed msg
    | some ``LeanQbe.T.Expr.store =>
      if !cfg.stepMem || e.getAppNumArgs != 7 then return .stuck
      let s ← saveState
      let t := e.getArg! 3; let v := e.getArg! 4; let a := e.getArg! 5; let k := e.getArg! 6
      let val := FC.Head.reduceArgVal t v
      let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
      let memTy ← inferType m
      let memPredTy := Lean.Expr.forallE `m memTy (.sort Level.zero) .default
      let pMVar ← mkFreshExprMVar (some memPredTy)
      let rMVar ← mkFreshExprMVar (some memPredTy)
      let (hs, hk) ← FC.Head.assignHead2 g ``FC.Head.head_wp_store
        #[Γ, rs, Q, X, m, t, v, a, val, addr, k, pMVar, rMVar,
          FC.Head.mkRefl0 (FC.Head.mkValTy t) val,
          FC.Head.mkRefl0 (FC.Head.mkBvTy (mkNatLit 64)) addr]
      match ← memSolve false hs addr cfg.useBound with
      | .ok () => setGoals (← finishStoreMeta hk m); return .progressed
      | .error msg => s.restore; return .memFailed msg
    | some ``LeanQbe.T.Expr.jnz =>
      if !cfg.splitJnz || e.getAppNumArgs != 6 then return .stuck
      let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
      let vc := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.Ty.bool) c
      let (h1, h2) ← FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
        #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (Lean.mkConst ``Bool) vc]
      setGoals ((← processJnzArm cfg.pruneJnz h1).toList ++
        (← processJnzArm cfg.pruneJnz h2).toList)
      return .progressed
    | some ``LeanQbe.T.Expr.jump =>
      if e.getAppNumArgs != 6 then return .stuck
      let ts := e.getArg! 3; let L := e.getArg! 4; let args := e.getArg! 5
      let L' := FC.Head.reduceSmall L
      let (vs, hvs) := mkValsRefl ts args
      let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_jump
        #[Γ, rs, Q, X, m, ts, L, L', args, vs,
          FC.Head.mkRefl0 (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Cont) ts) L', hvs]
      setGoals [hk]; return .progressed
    | some ``LeanQbe.T.Expr.ret =>
      if e.getAppNumArgs != 4 then return .stuck
      let args := e.getArg! 3
      let (vs, hvs) := mkValsRefl rs args
      let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_ret #[Γ, rs, Q, X, m, args, vs, hvs]
      setGoals [hk]; return .progressed
    | some ``LeanQbe.T.Expr.exit =>
      if e.getAppNumArgs != 6 then return .stuck
      let f := e.getArg! 3; let as := e.getArg! 4; let args := e.getArg! 5
      let (vs, hvs) := mkValsRefl as args
      let hk ← FC.Head.assignHead1 g ``FC.Head.head_wp_exit
        #[Γ, rs, Q, X, m, as, f, args, vs, hvs]
      setGoals [hk]; return .progressed
    | some ``LeanQbe.T.Expr.stackalloc =>
      if e.getAppNumArgs != 8 then return .stuck
      let size := e.getArg! 3; let align := e.getArg! 4; let ts := e.getArg! 5
      let body := e.getArg! 6; let k := e.getArg! 7
      let (hOk, hBody) ← FC.Head.assignHead2 g ``FC.Head.head_wp_stackalloc_direct
        #[Γ, rs, Q, X, m, ts, size, align, body, k]
      let (_, gBody) ← hBody.intros
      if ← proveDecideAnd3 hOk then setGoals [gBody] else setGoals [hOk, gBody]
      return .progressed
    | some ``LeanQbe.T.Expr.group =>
      if cfg.unrollGroup && e.getAppNumArgs == 6 then
        if let .lam _ _ b _ := (e.getArg! 4).consumeMData then
          if !b.hasLooseBVars then
            let s1 ← whnfR (e.getArg! 3)
            let isSingle :=
              s1.isAppOfArity ``List.cons 3 &&
              (← whnfR (s1.getArg! 2)).isAppOfArity ``List.nil 1
            if isSingle then
              let [g'] ← (← FC.Head.normStoppedGoal g).apply (mkConst ``LeanQbe.T.wp_unroll_group)
                | return .stuck
              let (_, g1) ← g'.intro `J
              let (_, g2) ← g1.intro `hJ
              setGoals [g2]
              return .progressed
      return .stuck
    | _ => return .stuck
  -- 4. Unfold join-continuation hypothesis `hJ` or auto-reclaim `stackalloc` `done`
  if let some gCont ← tryReclaimStackalloc g ty then
    setGoals [gCont]; return .progressed
  if let .fvar jId := (FC.Head.reduceSmall ty.getAppFn).consumeMData then
    if let some h ← findJoinHyp g jId then
      let s ← saveState
      try let gs ← g.apply h; setGoals gs; return .progressed
      catch _ => s.restore; return .stuck
  return .stuck

/-- Single `O(1)` step on the main goal; `false` if stuck, throws on unmatched memory goal. -/
def headStepOnce (cfg : HeadStepConfig := {}) : TacticM Bool := do
  match ← headStepOnceRes cfg with
  | .progressed =>
    setGoals (← (← getUnsolvedGoals).mapM FC.Head.normStoppedGoal)
    return true
  | .stuck => return false
  | .memFailed msg => throwError msg

private partial def headStepsLoopRef (cfg : HeadStepConfig) (fuelRef : IO.Ref Nat) :
    TacticM (Bool × Option String) := do
  Core.checkSystem "c0_hsteps"
  let mut out : Array MVarId := #[]
  let mut anyProgressed := false
  let mut firstMemErr : Option String := none
  for g in ← getUnsolvedGoals do
    if ← g.isAssigned then continue
    let rem ← fuelRef.get
    if rem == 0 then
      out := out.push (← FC.Head.normStoppedGoal g)
      continue
    Core.checkSystem "c0_hsteps"
    setGoals [g]
    match ← headStepOnceRes cfg with
    | .progressed =>
      fuelRef.set (rem - 1)
      anyProgressed := true
      let (_, subErr) ← headStepsLoopRef cfg fuelRef
      if firstMemErr.isNone then firstMemErr := subErr
      out := out ++ (← getUnsolvedGoals)
    | .stuck => out := out.push (← FC.Head.normStoppedGoal g)
    | .memFailed msg =>
      trace[c0_hstep] "{msg}"
      if cfg.strictMem then throwError msg
      if firstMemErr.isNone then firstMemErr := some msg
      out := out.push (← FC.Head.normStoppedGoal g)
  setGoals out.toList
  return (anyProgressed, firstMemErr)

/-- Loop `headStepOnceRes` up to `fuel` total steps across all branches, normalizing stopped
goals once. -/
def headStepsLoop (cfg : HeadStepConfig) (fuel : Nat) :
    TacticM (Bool × Option String) := do
  if fuel == 0 then return (false, none)
  let fuelRef ← IO.mkRef fuel
  headStepsLoopRef cfg fuelRef

/-- Repeatedly run `headStepOnceRes` up to `fuel` steps, normalizing stopped goals once. -/
def headSteps (cfg : HeadStepConfig := {}) (fuel : Nat := 10000) : TacticM Unit := do
  let (progressed, err?) ← headStepsLoop cfg fuel
  if !progressed then
    if let some msg := err? then throwError msg

private def runHeadSplit (useBound : Bool := true) : TacticM Unit :=
  focus do
    let _ ← headStepsLoop { unrollGroup := false, splitJnz := false, useBound } 2000
    let _ ← headStepOnce { unrollGroup := false, splitJnz := true, pruneJnz := false, useBound }

private def stepCallHeadMeta (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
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

/-- Single `O(1)` head step for `Expr.call f args k`: emits `head_wp_call_ret` when `k` is a
direct tail `Expr.ret` (simplifying `vals` cleanly for forwarding wrappers), else `head_wp_call`. -/
def stepCallHead : TacticM Bool := do
  let g ← FC.Head.normStoppedGoal (← getMainGoal)
  replaceMainGoal [g]
  match ← stepCallHeadMeta g with
  | some hk => setGoals [hk]; return true
  | none => return false

private def headStepOrThrow (cfg : HeadStepConfig) (tag : String) : TacticM Unit := do
  unless ← headStepOnce cfg do throwError "{tag}: no step applies"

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
    throwError "c0_hcall: goal is not a `wp … (.call …)` call site"
  evalApplyLikeTactic (fun g e => g.apply e (term? := some m!"`{e}`")) h

/-- `O(1)` head-only straight-line `wp` stepper stopping cleanly before `jnz`, `group`, `load`,
`store`, and calls with zero `Meta.Grind` spinup (never invokes legacy `headMemSolverRef`). -/
def runFstepsStraight (strict : Bool := false) (fuel : Nat := 10000) : TacticM Unit := do
  let (progressed, _) ← headStepsLoop
    { unrollGroup := false, splitJnz := false, stepMem := false } fuel
  if strict && !progressed then
    throwError "fsteps_straight!: no straight-line step applies"

syntax (name := tacFstepsStraight) "fsteps_straight" : tactic
syntax (name := tacFstepsStraightBang) "fsteps_straight!" : tactic
@[tactic tacFstepsStraight] def evalTacFstepsStraight : Tactic := fun _ =>
  runFstepsStraight false 10000
@[tactic tacFstepsStraightBang] def evalTacFstepsStraightBang : Tactic := fun _ =>
  runFstepsStraight true 10000

end FC.HeadCore

end
