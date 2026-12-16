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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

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

private structure SEnv where
  gtCtx  : Lean.Elab.Tactic.Grind.Context
  gtSt   : IO.Ref Lean.Elab.Tactic.Grind.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev StepM := ReaderT SEnv BaseIO

private structure GCEnv where
  fRef   : IO.Ref FC.FrameState
  gtCtx  : Lean.Elab.Tactic.Grind.Context
  gtSt   : IO.Ref Lean.Elab.Tactic.Grind.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev VecM := ReaderT GCEnv BaseIO

@[noinline, nospecialize] private def withMVarCtx {α : Type} (m : MVarId) (k : MetaM α) :
    MetaM α := m.withContext k

@[noinline, nospecialize] private def withMVarCtxSym {α : Type} (m : MVarId) (k : Sym.SymM α) :
    Sym.SymM α := m.withContext k

@[noinline] private def withSEnv {α : Type} (k : StepM α) : GrindTacticM α :=
  fun gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def withGCEnv {α : Type} (k : VecM α) : FC.GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def catchGT {α : Type} (d : α) (k : GrindTacticM α) :
    StepM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchMetaS {α : Type} (d : α) (k : MetaM α) :
    StepM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchGrindS {α : Type} (d : α) (k : Meta.Grind.GrindM α) :
    StepM α := catchGT d (Elab.Tactic.Grind.liftGrindM k)

@[noinline, nospecialize] private def catchGC {α : Type} (d : α) (k : FC.GrindContextM α) :
    VecM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchCtxMetaV {α : Type} (d : α) (k : MetaM α) :
    VecM α := fun e => do
  if (← e.errRef.get).isSome then return d
  let s ← e.fRef.get
  match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (g : MVarId) (v : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline] private def isAssignedS (g : MVarId) : StepM Bool := fun e =>
  return ((← e.mSt.get).mctx.getExprAssignmentCore? g).isSome

@[noinline] private def failS (md : MessageData) : StepM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.errRef.set (some (.error e.cCtx.ref md))

@[noinline] private def failV (md : MessageData) : VecM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.errRef.set (some (.error e.cCtx.ref md))

@[noinline] private def failGT {α : Type} (md : MessageData) : GrindTacticM α := do
  throw (.error (← getRef) md)

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

@[noinline] private def addTraceCore (cls : Name) (md : MessageData) : CoreM Unit :=
  addTrace cls md

private def collectTraceChildren (traces : PersistentArray TraceElem) :
    Nat → Nat → Array MessageData → Array MessageData
  | 0, _, acc => acc
  | rem + 1, i, acc => collectTraceChildren traces rem (i + 1) (acc.push traces[i]!.msg)

@[noinline] private def finishTraceCore (cls : Name) (oldTraces : PersistentArray TraceElem)
    (msg : MessageData) : MetaM Unit := do
  let newTraces := (← getThe Core.State).traceState.traces
  let children := collectTraceChildren newTraces newTraces.size 0 (Array.mkEmpty newTraces.size)
  let msg ← addMessageContext msg
  let node : TraceElem := {
    ref := ← getRef
    msg := .trace { cls, collapsed := true } msg children
  }
  modifyThe Core.State fun s =>
    { s with traceState := { s.traceState with traces := oldTraces.push node } }

@[noinline, nospecialize] private def traceNodeS {α : Type} (cls : Name)
    (header : Except Exception α → MessageData) (k : StepM α) : StepM α := fun ev => do
  if (← ev.errRef.get).isSome then return ← k ev
  let enabled ← match ← (isTracingCore cls ev.cCtx ev.cSt).toBaseIO with
    | Except.ok b => pure b
    | Except.error ex => ev.errRef.set (some ex); pure false
  if !enabled then return ← k ev
  let oldTraces := (← ev.cSt.get).traceState.traces
  ev.cSt.modify fun s => { s with traceState := { s.traceState with traces := {} } }
  let val ← k ev
  let errSaved ← ev.errRef.get
  let res : Except Exception α := match errSaved with
    | some ex => .error ex
    | none => .ok val
  let _ ← (finishTraceCore cls oldTraces (header res) ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
  return val

@[noinline] private def traceFstepS (md : MessageData) : StepM Unit := fun e => do
  if (← e.errRef.get).isSome then return ()
  let enabled ← match ← (isTracingCore `fstep e.cCtx e.cSt).toBaseIO with
    | Except.ok b => pure b
    | Except.error _ => pure false
  if enabled then
    let _ ← (addTraceCore `fstep md e.cCtx e.cSt).toBaseIO

private def traceGoalsLoop : List Meta.Grind.Goal → StepM Unit
  | [] => pure ()
  | g' :: gs => do
    traceFstepS (MessageData.ofGoal g'.mvarId)
    traceGoalsLoop gs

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
    VecM (Expr × Expr × Expr × Expr) := do
  let (ysTy, RTy) ← catchCtxMetaV (default, default) do
    let ysTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 64))
    let RTy ← mkArrow (← inferType m) (mkSort .zero)
    pure (ysTy, RTy)
  let ys ← catchGC default (FC.newUnknown ysTy `ys)
  let R ← catchGC default (FC.newUnknown RTy `R)
  let (gTy, lTy) ← catchCtxMetaV (default, default) do
    let sepE ← mkAppM ``Std.ExtHashMap.sep #[mkApp2 (mkConst ``LeanQbe.T.array64) addr ys, R]
    pure (mkApp sepE m, ← mkEq (← mkAppM ``List.length #[ys]) lanes)
  let hlen ← catchGC default (FC.newPure lTy)
  let g ← catchGC default (FC.newUnknown gTy `h_mem (kind := .syntheticOpaque))
  return (ys, R, g, hlen)

@[noinline] private def mkVecF64LenProof (d : Nat) (bs hlen : Expr) :
    MetaM (Expr × Expr) := do
  let dLit := mkNatLit d
  let hw ← FC.Head.vecF64BoundProof d
  let hlen' ← mkExpectedTypeHint hlen
    (← mkEq (← mkAppM ``List.length #[bs]) (← mkAppM ``HPow.hPow #[mkNatLit 2, dLit]))
  return (hw, hlen')

private def stepLoadVecF64 (wpArgs : Array Expr) (t : Expr) (d : Nat) (a k : Expr)
    (using? : Option Expr) : VecM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let addr ← catchGC default (FC.withCtx (Elab.Tactic.Grind.liftGrindM (argVal a)))
  let (ys, R, g, hlen) ← array64Footprint m addr (mkNatLit (2 ^ d))
  let (hyp, steps) ← catchGC (default, #[]) (FC.frameTaskGoalWithHyp g.mvarId! using?)
  let (ys, R) ← catchCtxMetaV (ys, R) do return (← instMeta ys, ← instMeta R)
  catchGC () (FC.Store.keepOpening { bs := ys, R, hmem := g, hlen, steps, hyp := some hyp })
  let (hl, v) ← catchCtxMetaV (default, default) do
    let (hw, hlen') ← mkVecF64LenProof d ys hlen
    let hl ← mkAppM ``FC.Head.loadVal_vecF64_of_array64 #[g, hlen', hw]
    pure (hl, FC.Head.evalVecF64OfList d ys)
  let cont ← catchGC default (FC.newCont
    (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k v).headBeta m))
  catchCtxMetaV default do
    let lhs ← mkAppM ``LeanQbe.T.loadVal #[m, t, ← mkAppM ``LeanQbe.T.Arg.val #[a]]
    let hl' ← mkExpectedTypeHint hl (← mkEq lhs (← mkAppM ``Option.some #[v]))
    return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl', cont]

private def tryFrameHypLoop (m addr lanes : Expr) (using? : Option Expr)
    (cands : Array FC.SpatialHyp) :
    Nat → Nat → Array FC.Store.Framed → VecM (Array FC.Store.Framed)
  | 0, _, acc => pure acc
  | rem + 1, i, acc => do
    if h : i < cands.size then
      let hyp := cands[i]
      let fvar := Expr.fvar hyp.fvarId
      let skip := match using? with
        | some u => !(hyp.pf == u || fvar == u)
        | none => false
      if skip then
        tryFrameHypLoop m addr lanes using? cands rem (i + 1) acc
      else
        let errD : Except Exception FC.Store.Framed := .error (.error .missing .nil)
        let res ← catchGC errD <| FC.choice do
          let (ys, R, g, hlen) ← withGCEnv (array64Footprint m addr lanes)
          let steps ← FC.frameTaskGoal g.mvarId! (some fvar)
          let (ys, R) ← FC.withCtx do return (← instMeta ys, ← instMeta R)
          return ({ bs := ys, R, hmem := g, hlen, steps, hyp := some fvar } : FC.Store.Framed)
        let acc' := match res with
          | .ok x => acc.push x
          | .error _ => acc
        tryFrameHypLoop m addr lanes using? cands rem (i + 1) acc'
    else pure acc

private def repackFramedLoop (d : Nat) (val m' : Expr) (framed : Array FC.Store.Framed) :
    Nat → Nat → VecM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    if h : i < framed.size then
      let f := framed[i]
      let hst ← catchCtxMetaV default do
        let (hw, hlen') ← mkVecF64LenProof d f.bs f.hlen
        mkAppM ``FC.Head.storeMem_vecF64_array64 #[f.hmem, hlen', hw, val]
      let hrep ← catchGC default (FC.repackIn f.steps hst)
      let hrep ← catchCtxMetaV hrep do
        let ty ← instMeta (← inferType hrep)
        if ty.appArg! == m' then pure hrep else mkExpectedTypeHint hrep (mkApp ty.appFn! m')
      let h ← catchGC hrep (FC.atomizeHyp hrep)
      let hTy ← catchCtxMetaV default do return (← instMeta (← inferType h)).headBeta
      let _ ← catchGC default (FC.addHave `hm hTy h)
      repackFramedLoop d val m' framed rem (i + 1)

private def stepStoreVecF64 (wpArgs : Array Expr) (t : Expr) (d : Nat) (v a k : Expr)
    (using? : Option Expr) : VecM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, val) ← catchGC (default, default) <| FC.withCtx do
    pure (← Elab.Tactic.Grind.liftGrindM (argVal a), ← Elab.Tactic.Grind.liftGrindM (argVal v))
  let lanes := mkNatLit (2 ^ d)
  catchGC () (FC.ensureHeapFacts m)
  let hyps ← catchGC #[] (FC.spatialHyps m)
  let framed ← if using?.isSome then
    tryFrameHypLoop m addr lanes using? hyps hyps.size 0 #[]
  else
    let nonCont := hyps.filter (!·.isContains)
    let f1 ← tryFrameHypLoop m addr lanes none nonCont nonCont.size 0 #[]
    if !f1.isEmpty then pure f1
    else
      let cont := hyps.filter (·.isContains)
      tryFrameHypLoop m addr lanes none cont cont.size 0 #[]
  let some f0 := framed[0]? | do
    failV (MessageData.ofFormat "fstep: no array64 hypothesis frames vector store at " ++
      MessageData.ofExpr addr)
    return default
  let dLit := mkNatLit d
  let (hok, newMem) ← catchCtxMetaV (default, default) do
    let (hw, hlen') ← mkVecF64LenProof d f0.bs f0.hlen
    let hok ← mkAppM ``FC.Head.storeOk_vecF64_of_array64 #[f0.hmem, hlen', hw]
    pure (hok, ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val])
  let mTy ← catchCtxMetaV default (inferType m)
  let mName ← catchGC `m' (MonadQuotation.addMacroScope `m')
  let m' ← catchGC default (FC.addLet mName mTy newMem)
  let (lenProp, hLenVal) ← catchCtxMetaV (default, default) do
    let xsV := mkApp2 (mkConst ``FC.Head.vecF64ToList) dLit val
    let prop ← mkEq (← mkAppM ``List.length #[xsV]) lanes
    let pf ← mkExpectedTypeHint (← mkAppM ``FC.Head.vecF64ToList_length #[dLit, val]) prop
    pure (prop, pf)
  catchGC () (FC.addFact lenProp hLenVal)
  repackFramedLoop d val m' framed framed.size 0
  let cont ← catchGC default (FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m'))
  catchCtxMetaV default do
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
    GrindTacticM (Option VecStepResult) := do
  let wp? ← withMVarCtx g.mvarId (wpHead? g.mvarId)
  if let some (args, e) := wp? then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      if let some d ← withMVarCtx g.mvarId (FC.Head.tyVecF64Depth? ea[3]!) then
        if d > 0 then
          return some (← runVecMemStep g
            (withGCEnv (stepLoadVecF64 args ea[3]! d ea[4]! ea[5]! using?)))
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      if let some d ← withMVarCtx g.mvarId (FC.Head.tyVecF64Depth? ea[3]!) then
        if d > 0 then
          return some (← runVecMemStep g
            (withGCEnv (stepStoreVecF64 args ea[3]! d ea[4]! ea[5]! ea[6]! using?)))
  return none

private def stepOneGoal (g : Meta.Grind.Goal) (unrollGroup : Bool) :
    GrindTacticM VecStepResult := do
  if let some r ← tryVecF64Step g then
    return r
  if !unrollGroup then
    if let some (_, e) ← withMVarCtx g.mvarId (wpHead? g.mvarId) then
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
  | some .notSteppable => failGT (MessageData.ofFormat "fstep: nothing to step")
  | some (.stuck report) => failGT report
  | none => runFstepImpl u

private def extractLoadStore? (memE e : Expr) : Sym.SymM (Option (Expr × Expr × Bool)) := do
  if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    return some (memE, ← argVal (e.getArg! 4), false)
  if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    return some (memE, ← argVal (e.getArg! 5), true)
  return none

private def stepMemLoadStoreInfo? (m : MVarId) : Sym.SymM (Option (Expr × Expr × Bool)) :=
  withMVarCtxSym m do
    if let some (args, e) ← wpHead? m then
      return ← extractLoadStore? args[5]! e
    if (← getEnv).contains `FC.Head.head_wpRo_roAddr then
      if let some (ra, e) ← wpRoHead? m then
        return ← extractLoadStore? ra[6]! e
      if let some (ra, e) ← wpRoIndHead? m then
        return ← extractLoadStore? ra[7]! e
    return none

private def isWsUnfocusBoundary (m : MVarId) (unrollGroup : Bool) : MetaM Bool :=
  withMVarCtx m do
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
    (doFoldPk : Bool) (entryFVars : Std.HashSet FVarId) (pruneDeadConts : Bool := false) :
    StepM (Option Meta.Grind.Goal) := do
  let g1 ← if doFoldPk || pruneDeadConts then
      match ← catchGT none (foldPkChains g entryFVars (doFoldPk := doFoldPk)
          (pruneDeadConts := pruneDeadConts) (foldOnWp := !openedWs.isEmpty)) with
      | some g' => pure g'
      | none => return none
    else pure g
  if openedWs.isEmpty then return some g1
  let parent := (← catchMetaS default g1.mvarId.getDecl).lctx
  let hook ← FC.postStepWsUnfocusHookRef.get
  let mUnf ← catchMetaS g1.mvarId (hook g1.mvarId openedWs)
  if mUnf == g1.mvarId then return some g1
  return some (← catchGT g1 (childGoal g1 parent mUnf))

private structure FstepsCfg where
  unrollGroup      : Bool
  budget           : Nat
  doFoldPk         : Bool
  doPruneDeadConts : Bool
  doAutoFocusWs    : Bool
  entryFVars       : Std.HashSet FVarId
  hoistedQ?        : Option (FVarId × Expr)

private def finishStoppedGoal (cfg : FstepsCfg) (g : Meta.Grind.Goal)
    (openedWs : Array FC.StepWsFocusToken) (doFold : Bool) : StepM (Option Meta.Grind.Goal) := do
  let m' ← catchGT [g.mvarId]
    (Tactic.run g.mvarId (do setGoals [← FC.Head.normStoppedGoal (← getMainGoal)]))
  let g := match m' with | [m1] => { g with mvarId := m1 } | _ => g
  let g ← match cfg.hoistedQ? with
    | some (qFv, Q) => catchGT g (unhoistWpPostAtExit g qFv Q)
    | none => pure g
  unfocusGoalWs g openedWs doFold cfg.entryFVars cfg.doPruneDeadConts

private def runOneTracedStep (cfg : FstepsCfg) (g : Meta.Grind.Goal)
    (openedWs : Array FC.StepWsFocusToken) (kind : MessageData) :
    StepM (VecStepResult × Array FC.StepWsFocusToken) := do
  let h0 ← IO.getNumHeartbeats
  let mark : Except Exception (VecStepResult × Array FC.StepWsFocusToken) → MessageData
    | .ok (.stepped gs, _) =>
      kind ++ MessageData.ofFormat (" ⟶ " ++ toString gs.length ++ " goal(s)")
    | .ok (.notSteppable, _) => kind ++ MessageData.ofFormat ": not steppable"
    | .ok (.stuck _, _) => kind ++ MessageData.ofFormat ": stuck"
    | .error _ => kind ++ MessageData.ofFormat ": failed"
  traceNodeS `fstep mark do
    let mut resPair? : Option (VecStepResult × Array FC.StepWsFocusToken) := none
    if cfg.doAutoFocusWs then
      if let some (memE, addr, isStore) ← catchGrindS none (stepMemLoadStoreInfo? g.mvarId) then
        let pair? ← catchGT none do
          let bPre : Elab.Tactic.Grind.SavedState ← saveState
          let parent := (← g.mvarId.getDecl).lctx
          if let some (mFoc, openedWs') ←
              (← FC.preStepWsFocusHookRef.get) g memE addr isStore openedWs then
            let gFoc ← childGoal g parent mFoc
            let rFoc ← stepOneGoal gFoc cfg.unrollGroup
            match rFoc with
            | .stepped gs => return some (.stepped gs, openedWs')
            | _ => restoreState bPre; return none
          return none
        resPair? := pair?
    let (r, outOpened) ← match resPair? with
      | some p => pure p
      | none => pure (← catchGT .notSteppable (stepOneGoal g cfg.unrollGroup), openedWs)
    let used := ((← IO.getNumHeartbeats) - h0) / 1000
    if cfg.budget > 0 && used > cfg.budget then
      failS (MessageData.ofFormat "fsteps: a step on" ++ indentD kind ++
        MessageData.ofFormat ("\nused " ++ toString used ++ "k heartbeats, over " ++
          "fstep.stepBudget = " ++ toString cfg.budget ++ "k"))
    match r with
    | .stepped gs => traceGoalsLoop gs
    | .stuck report => traceFstepS report
    | .notSteppable => pure ()
    return (r, outOpened)

private def fstepsLoop (cfg : FstepsCfg) :
    Nat → List (Meta.Grind.Goal × Array FC.StepWsFocusToken) → Array Meta.Grind.Goal →
    StepM (Array Meta.Grind.Goal × List (Meta.Grind.Goal × Array FC.StepWsFocusToken))
  | 0, todo, done => pure (done, todo)
  | _, [], done => pure (done, [])
  | fuel + 1, (g0, openedWs0) :: rest, done => fun ev => do
    if (← ev.errRef.get).isSome then return (done, (g0, openedWs0) :: rest)
    if ← isAssignedS g0.mvarId ev then
      fstepsLoop cfg fuel rest done ev
    else
      let unfocusRes? ←
        if !openedWs0.isEmpty &&
            (← catchMetaS false (isWsUnfocusBoundary g0.mvarId cfg.unrollGroup) ev) then
          match ← unfocusGoalWs g0 openedWs0 cfg.doFoldPk cfg.entryFVars false ev with
          | some gUnf => pure (some (gUnf, #[]))
          | none => pure none
        else pure (some (g0, openedWs0))
      match unfocusRes? with
      | none => fstepsLoop cfg fuel rest done ev
      | some (g, openedWs) =>
        let kind ← catchMetaS .nil (withMVarCtx g.mvarId do
          match ← wpHead? g.mvarId with
          | some (_, e) => addMessageContext (MessageData.ofExpr e.getAppFn)
          | none =>
            addMessageContext (MessageData.ofExpr (← instMeta (← g.mvarId.getType)).getAppFn)) ev
        let (r, nextOpenedWs) ← runOneTracedStep cfg g openedWs kind ev
        if (← ev.errRef.get).isSome then return (done, rest)
        match r with
        | .stepped gs =>
          fstepsLoop cfg fuel ((gs.map (·, nextOpenedWs)) ++ rest) done ev
        | .notSteppable =>
          let done' ← match ← finishStoppedGoal cfg g nextOpenedWs cfg.doFoldPk ev with
            | some g' => pure (done.push g')
            | none => pure done
          fstepsLoop cfg fuel rest done' ev
        | .stuck _ =>
          let done' ← match ← finishStoppedGoal cfg g nextOpenedWs false ev with
            | some g' => pure (done.push g')
            | none => pure done
          fstepsLoop cfg fuel rest done' ev

private def collectEntryFVars :
    List Meta.Grind.Goal → Std.HashSet FVarId → StepM (Std.HashSet FVarId)
  | [], acc => pure acc
  | g :: gs, acc => do
    let d ← catchMetaS default g.mvarId.getDecl
    let acc' := d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
    collectEntryFVars gs acc'

private def unhoistTodoList (qFv : FVarId) (Q : Expr) :
    List Meta.Grind.Goal → Array Meta.Grind.Goal → StepM (Array Meta.Grind.Goal)
  | [], acc => pure acc
  | g :: gs, acc => do
    let g' ← catchGT g (unhoistWpPostAtExit g qFv Q)
    unhoistTodoList qFv Q gs (acc.push g')

private def runFstepsVecCore (unrollGroup : Bool) (budget : Nat) : StepM Unit := fun ev => do
  let initGoals0 ← catchGT [] Elab.Tactic.Grind.getGoals ev
  let (initGoals, hoistedQ?) ← match initGoals0 with
    | [g0] =>
      let (g0', hq?) ← catchGT (g0, none) (hoistWpPostForFsteps? g0) ev
      pure ([g0'], hq?)
    | gs => pure (gs, none)
  let opts := ev.cCtx.options
  let doFoldPk := FC.framecalc.foldPk.get opts
  let doPruneDeadConts := FC.framecalc.pruneDeadConts.get opts
  let doAutoFocusWs := framecalc.autoFocusWs.get opts
  let entryFVars ← if doFoldPk || doPruneDeadConts then
    collectEntryFVars initGoals {} ev
  else pure {}
  let cfg : FstepsCfg := {
    unrollGroup, budget, doFoldPk, doPruneDeadConts, doAutoFocusWs, entryFVars, hoistedQ?
  }
  let (done, todo) ← fstepsLoop cfg 10000 (initGoals.map (·, #[])) #[] ev
  if (← ev.errRef.get).isSome then return ()
  let todoGoals0 := todo.map (·.1)
  let todoGoals ← match hoistedQ? with
    | some (qFv, Q) => pure (← unhoistTodoList qFv Q todoGoals0 #[] ev).toList
    | none => pure todoGoals0
  catchGT () (Elab.Tactic.Grind.setGoals (done.toList ++ todoGoals)) ev

public def runFstepsVecImpl (unrollGroup : Bool) (budget : Nat) : GrindTacticM Unit :=
  withSEnv (runFstepsVecCore unrollGroup budget)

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

private def insertJnzThms : Nat → Nat → Sym.Simp.Theorems → MetaM Sym.Simp.Theorems
  | 0, _, thms => pure thms
  | rem + 1, i, thms => do
    let thms' ← try pure (thms.insert (← Sym.Simp.mkTheoremFromDecl jnzCondThmNames[i]!))
      catch _ => pure thms
    insertJnzThms rem (i + 1) thms'

private def getJnzCondThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← jnzCondThmsRef.get then return thms
  let thms ← insertJnzThms jnzCondThmNames.size 0 {}
  jnzCondThmsRef.set (some thms)
  return thms

private def normJnzCondSym (ty : Expr) : Sym.SymM (Expr × Option Expr) := do
  let thms ← getJnzCondThms
  let methods : Sym.Simp.Methods := {
    pre := Sym.Simp.simpControl
    post := thms.rewrite
  }
  let e0 ← instMeta ty
  let ePre ← Sym.preprocessExpr e0
  match ← Sym.simp ePre methods (config := { maxSteps := 32 }) with
  | .rfl _ _ => return (e0, none)
  | .step e' h _ _ =>
    let e' ← instMeta e'
    let h ← instMeta h
    if e'.hasExprMVar || h.hasExprMVar then return (e0, none)
    return (e', some h)

private def normWpExprHeadMeta (m : MVarId) : MetaM MVarId := withMVarCtx m do
  let ty0 ← instMeta (← m.getType)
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
    let falsePf ← instMeta mFalse
    if falsePf.hasSyntheticSorry || falsePf.hasExprMVar then
      restoreState saved
      return false
    let tgt ← withMVarCtx cg.mvarId (instMeta (← cg.mvarId.getType))
    assignMV cg.mvarId (mkApp2 (mkConst ``False.elim [Level.zero]) tgt falsePf)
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
    let falsePf ← instMeta mFalse
    if falsePf.hasSyntheticSorry || falsePf.hasExprMVar then
      restoreState saved
      return false
    let tgt ← withMVarCtx arm1 (instMeta (← arm1.getType))
    assignMV arm1 (mkApp2 (mkConst ``False.elim [Level.zero]) tgt falsePf)
    return true
  catch _ =>
    restoreState saved
    return false

private def closeBoolNoConfusion (arm : MVarId) : MetaM Unit := do
  let (hcId, arm1) ← arm.intro `hc
  withMVarCtx arm1 do
    let tgt ← instMeta (← arm1.getType)
    assignMV arm1 (← mkAppOptM ``Bool.noConfusion #[some tgt, none, none, some (.fvar hcId)])

private def stepJnzArmCondGrind (arm0 : MVarId) (hcId0 : FVarId) :
    Meta.Grind.GrindM (Option (Expr × Option Expr × Expr)) := withMVarCtxSym arm0 do
  let hcTy0 ← instMeta (← hcId0.getType)
  let (hcTy1, hEq?) ← normJnzCondSym hcTy0
  let pfHc1 : Expr := match hEq? with
    | some hEq => mkApp4 (mkConst ``Eq.mp [Level.zero]) hcTy0 hcTy1 hEq (.fvar hcId0)
    | none => .fvar hcId0
  if hcTy1.isConstOf ``False then
    let tgt ← instMeta (← arm0.getType)
    assignMV arm0 (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pfHc1)
    return none
  if let some inner := hcTy1.not? then
    if let some (_, la, ra) := inner.eq? then
      let isSame ← if la == ra then pure true
        else if !la.hasFVar && !ra.hasFVar && !la.hasMVar && !ra.hasMVar then
          withNewMCtxDepth (withDefault (isDefEq la ra))
        else pure false
      if isSame then
        let pfFalse := mkApp pfHc1 (← mkEqRefl la)
        let tgt ← instMeta (← arm0.getType)
        assignMV arm0 (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pfFalse)
        return none
  return some (hcTy1, hEq?, pfHc1)

private def processJnzArmS (g : Meta.Grind.Goal) (parent : LocalContext) (vc : Expr)
    (arm : MVarId) (wantVal : Bool) : StepM (Option Meta.Grind.Goal) := fun ev => do
  if (wantVal && vc.isConstOf ``Bool.false) || (!wantVal && vc.isConstOf ``Bool.true) then
    catchMetaS () (closeBoolNoConfusion arm) ev
    return none
  let (hcId0, arm0) ← catchMetaS (default, arm) (arm.intro `hc) ev
  let some (hcTy, hEq?, pfHc1) ← catchGrindS none (stepJnzArmCondGrind arm0 hcId0) ev
    | return none
  let fp? ← catchGT none (arm0.withContext (FC.FastProp.fastProp? g hcTy)) ev
  if let some (false, npf) := fp? then
    catchMetaS () (withMVarCtx arm0 do
      let tgt ← instMeta (← arm0.getType)
      assignMV arm0 (mkApp2 (mkConst ``False.elim [Level.zero]) tgt (mkApp npf pfHc1))) ev
    return none
  let arm1 ← match hEq? with
    | some _ => catchMetaS arm0 (do
      let mAss ← arm0.assert `hc hcTy pfHc1
      let mClr ← mAss.tryClear hcId0
      return (← mClr.intro1P).2) ev
    | none => pure arm0
  let useGrindPrune := framecalc.jnzGrindPrune.get ev.cCtx.options
  if fp?.isNone && !useGrindPrune then
    if ← catchMetaS false (tryRefuteJnzArmHeadBound arm1) ev then
      return none
  let armNorm ← catchMetaS arm1 (normWpExprHeadMeta arm1) ev
  let cg ← catchGT g (childGoal g parent armNorm) ev
  if fp?.isNone && useGrindPrune then
    if ← catchGT false (tryRefuteJnzArmInGrind cg) ev then
      return none
  return some cg

private def stepJnzGoalCore? (g : Meta.Grind.Goal) (wpArgs : Array Expr) (e : Expr) :
    GrindTacticM (Option (List Meta.Grind.Goal)) := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    withSEnv do
      let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
      let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
      let vc := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.Ty.bool) c
      let parent := (← catchMetaS default g.mvarId.getDecl).lctx
      let (h1, h2) ← catchMetaS (default, default) <| withMVarCtx g.mvarId <|
        FC.Head.assignHead2 g.mvarId ``FC.Head.head_wp_jnz
          #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (mkConst ``Bool) vc]
      let g1? ← processJnzArmS g parent vc h1 true
      let g2? ← processJnzArmS g parent vc h2 false
      return some (g1?.toList ++ g2?.toList)
  catch _ =>
    restoreState b
    return none

initialize jnzStepHookRef.set stepJnzGoalCore?

end FC.C0Stepper

end
