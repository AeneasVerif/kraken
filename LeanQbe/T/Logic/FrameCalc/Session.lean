module

public import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.AC
public import LeanQbe.T.Logic.FrameCalc.Steps
public meta import LeanQbe.T.Logic.FrameCalc.Steps
public import LeanQbe.T.Logic.FrameCalc.Registry
public meta import LeanQbe.T.Logic.FrameCalc.Registry
public import LeanQbe.T.Logic.FrameCalc.FastProp
public meta import LeanQbe.T.Logic.FrameCalc.FastProp
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Elab.Tactic.Grind.Main
public meta import Lean.Meta.Tactic.Grind.Main
public meta import Lean.Meta.Tactic.Grind.ProveEq
public meta import Lean.Meta.Tactic.Grind.Intro
public meta import Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr
public meta import Lean.Meta.Tactic.Grind.Arith.Cutsat.Search
public meta import Lean.Meta.Tactic.Grind.Solve

/-!
# `framecalc` session monad, E-graph and solver queries

Manages the shared context, unknowns, binders, solver queries, guards, proof checks, and
exit. Provides `GrindContextM`, `FrameState`, `Config`, `Binder`, `Search`,
`dischargeRuleHyps`, `closePures`, `checkStandIns`, `exit`, and `isHeapFact` (needed by
`addLet`/`addHave` below `Heap`). Builds on `AC`, `Steps`, and `Registry`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

initialize registerTraceClass `framecalc
initialize registerTraceClass `framecalc.search (inherited := true)
initialize registerTraceClass `framecalc.match (inherited := true)
initialize registerTraceClass `framecalc.solver (inherited := true)
initialize registerTraceClass `framecalc.ctx (inherited := true)
initialize registerTraceClass `framecalc.repack (inherited := true)
initialize registerTraceClass `framecalc.check (inherited := true)

register_option framecalc.check : Bool := {
  defValue := false
  descr := "framecalc: type-check every proof at the kernel step that built it (gate G1)"
}

register_option framecalc.fastProp : Bool := {
  defValue := true
  descr := "use fast E-graph Nat/BitVec decision path before Grind solvers"
}

/-! ## `GrindContextM` -/

structure Config where
  check    : Bool := false
  fastProp : Bool := true
  maxSteps : Nat := 64
  extra    : Array RuleEntry := #[]
  disabled : Array Name := #[]
  /-- `framecalc using h`: the hypothesis spatial goals are framed from -/
  using?   : Option Expr := none
  /-- root goals that are continuations (e.g. after a `kstep`): never peeled, never treated as
  coupled side goals, always returned -/
  contRoots : Array MVarId := #[]
  deriving Inhabited

/-- An existential opened on the root (rule 2). -/
structure Opened where
  x      : Expr
  hx     : Expr
  ex     : Expr
  origin : MessageData

/-- A binder framecalc added to the shared context: an opened existential (rule 2), a local
definition (`let`, from a client such as a stepper), or a proof fact (`have`). The root proof is
wrapped in these, innermost last, when the session exits. -/
inductive Binder where
  | ex (o : Opened)
  | letB (x : Expr)
  /-- a proof fact `x : P` with proof `v`, introduced as a hypothesis (`have`): its proof is never
  displayed, unfolded or internalised -/
  | haveB (x v : Expr)

/-- Matching state for one spatial goal against one hypothesis. -/
structure Search where
  goal     : MVarId
  mem      : Expr
  hypName  : MessageData
  src      : Array Expr
  srcPf    : Expr
  /-- target atoms; the frame unknown, if any, is last -/
  tgt      : Array Expr
  hasFrame : Bool
  /-- each `canon T' mem → canon T mem`, newest last -/
  tgtImps  : Array Expr := #[]
  tgtTree  : Expr
  tgtTreeEq : Pf := none
  steps    : Array Step := #[]
  /-- fingerprints of the (source, target) atom lists seen so far: a rule step that returns to one
  (an equation and a forward rule undoing each other) is not progress -/
  seen     : Array UInt64 := #[]
  deriving Inhabited

structure FrameState where
  lctx      : LocalContext
  insts     : LocalInstances
  egoal     : Meta.Grind.Goal
  sc?       : Option SepCtx := none
  cfg       : Config := {}
  unknowns  : Array MVarId := #[]
  standIns  : Array (MVarId × MVarId) := #[]
  binders   : Array Binder := #[]
  /-- continuation goals of a client (e.g. the stepper): residual, never discharged -/
  conts     : Array MVarId := #[]
  tasks     : Array MVarId := #[]
  predEqs   : Array MVarId := #[]
  pures     : Array MVarId := #[]
  cur?      : Option Search := none
  /-- pure facts proved by the solvers in this session: pending goals are checked by several
  passes (coupling, `need`, exit), and the same side goal must not cost a solver run each time -/
  memo      : Std.HashMap Expr Expr := {}
  /-- pure facts the solvers failed on since the E-graph last changed -/
  failed    : Std.HashSet Expr := {}
  /-- `List` equalities `proveListEqFromLCtx?` failed on since `egoal` or `lctx` last changed -/
  listEqFailed : Std.HashSet Expr := {}
  /-- monotonic counter incremented whenever `egoal` gains a fact or `lctx` changes -/
  egEpoch   : Nat := 0
  /-- pure declarations from the initial context not yet internalised into `egoal` (lazy
  context internalisation for isolated / fresh Grind goals) -/
  pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none

def FrameState.opened (s : FrameState) : Array Opened :=
  s.binders.filterMap fun | .ex o => some o | _ => none

/-- One shared, growing context with an E-graph on top of `GrindTacticM` (§3.3). -/
abbrev GrindContextM := StateRefT FrameState GrindTacticM

def withCtx {α} (k : GrindContextM α) : GrindContextM α := do
  let s ← get
  withLCtx s.lctx s.insts k

/-- Hash-cons `e` in the session's `Sym` table (§13). Structurally equal subterms become
pointer-equal, so pointer-keyed caches (`instantiateMVars`, the kernel, `transform`, Grind's
internaliser) visit each subterm once: proofs built step by step stay linear as DAGs, however large
they are as trees. The table lives in the Grind state, which steppers keep across sessions, so
sharing spans the whole proof. Pure hash-consing (`shareCommonWithoutChecks`): no reducible
unfolding or projection folding, terms keep their spelling. -/
def share (e : Expr) : GrindContextM Expr := do
  let e ← instantiateMVars e
  if e.hasLooseBVars then return e
  Lean.Elab.Tactic.Grind.liftGrindM (Sym.shareCommonWithoutChecks e)

def getSC : GrindContextM SepCtx := do
  let some sc := (← get).sc? | throwError "framecalc: no heap goal"
  return sc

def ensureSC (memTy : Expr) : GrindContextM SepCtx := do
  if let some sc := (← get).sc? then return sc
  let sc ← mkSepCtx memTy
  modify fun s => { s with sc? := some sc }
  return sc

/-- G1: type-check a proof against the statement a helper claims. Metavariable-free proofs go
through the Lean kernel (the prototype's bug B1 was a kernel rejection); proofs that still mention
unknowns are checked by `inferType` and `isDefEq` without assigning existing metavariables. -/
def checkPf (helper : String) (pf : Expr) (expected : Expr) : GrindContextM Unit := do
  unless (← get).cfg.check do return
  withTraceNode `framecalc.check (fun _ => return m!"{helper}") do
    withCtx do
      let pf ← instantiateMVars pf
      let expected ← instantiateMVars expected
      if !pf.hasMVar && !expected.hasMVar then
        let env ← getEnv
        -- declarations made by tactics (`cases`, `obtain`) may mention assigned metavariables
        let lctx ← instantiateLCtxMVars (← getLCtx)
        match Lean.Kernel.check env lctx pf with
        | .error e =>
          let msg := e.toMessageData (← getOptions)
          throwError "framecalc G1 ({helper}): kernel rejected the proof\n{msg}"
        | .ok ty =>
          unless Lean.Kernel.isDefEqGuarded env lctx ty expected do
            throwError "framecalc G1 ({helper}): proof of{indentExpr ty}\n\
              claimed as{indentExpr expected}"
      else
        withNewMCtxDepth do
          let ty ← inferType pf
          unless ← isDefEq ty expected do
            throwError "framecalc G1 ({helper}): proof of{indentExpr ty}\n\
              claimed as{indentExpr expected}"

def checkEq (helper : String) (h : Pf) (lhs rhs : Expr) : GrindContextM Unit := do
  if let some h := h then checkPf helper h (← mkEq lhs rhs)

/-- A fresh private metavariable in the current context (rule 1). -/
def newUnknown (ty : Expr) (userName : Name := .anonymous) (kind := MetavarKind.natural) :
    GrindContextM Expr := do
  let s ← get
  let mv ← mkFreshExprMVarAt s.lctx s.insts ty kind userName
  modify fun s => { s with unknowns := s.unknowns.push mv.mvarId! }
  return mv

/-- A new pending pure goal (residual unless something closes it). -/
def newPure (ty : Expr) : GrindContextM Expr := do
  -- synthetic opaque: never assigned by unification, and kept (delayed) when the root wraps
  -- opened binders around it, so residual goals survive as goals
  let g ← newUnknown ty (kind := .syntheticOpaque)
  modify fun s => { s with pures := s.pures.push g.mvarId! }
  return g

def isUnknown (e : Expr) : GrindContextM Bool := do
  let .mvar id := e | return false
  return (← get).unknowns.contains id && !(← id.isAssigned)

/-- Replace metavariables in `e` according to `m`. -/
def substMVars (m : Std.HashMap MVarId Expr) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if m.isEmpty || !e.hasMVar then return e
  return e.replace fun
    | .mvar id => m[id]?
    | _ => none

/-! ### Rule 2: opening an existential on the root -/

/-- Give every pending private metavariable the current (extended) context in place, and drop
assigned ones. This is sound because the session's context only grows, and each root is assigned
once at exit wrapped in every binder added during the session, so a value given to an unknown may
mention any variable of the final context. Choice points restore the metavariable context, which
undoes the extension on backtracking. -/
def extendUnknowns : GrindContextM Unit := do
  let s ← get
  let mut fresh : Array MVarId := #[]
  for u in s.unknowns do
    if ← u.isAssigned then continue
    u.modifyDecl fun d => { d with lctx := s.lctx, localInstances := s.insts }
    fresh := fresh.push u
  set { s with unknowns := fresh }

/-- Local definitions of list type are data (buffers and their slices): the E-graph does not learn
`x = v` for them. Modules reason about them structurally and through length facts; a solver that
could rewrite a named buffer to its definition would pick the definition as representative, and
every certificate would spell out the buffer's whole update history as a tree, doubling with each
store (§13). -/
def isDataTy (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isAppOf ``List

/-- Does `e` contain a list update/constructor expression whose internalisation would link opaque
buffer variables (`pk_h : pk = L`) into update trees (§13)? -/
def isDataUpdateExpr (e : Expr) : Bool :=
  (e.find? fun sub =>
    let fn := sub.getAppFn
    fn.isConstOf ``HAppend.hAppend || fn.isConstOf ``List.append ||
    fn.isConstOf ``List.take || fn.isConstOf ``List.drop ||
    fn.isConstOf ``List.cons || fn.isConstOf ``List.map ||
    fn.isConstOf ``List.reverse).isSome

/-- Should an equation `lhs = rhs` at type `α` be skipped from the E-graph?
Data-type (`List`) equations where either side is a slice/append/cons/map/reverse expression are
skipped so `pk_h : pk = xs.take … ++ …` never links opaque buffer variables into exponential update
trees (§13). Non-slice `List` equalities such as `tr' = tr`, `s'.vals = s.vals`, and
`pk = xs.set i v` are safe to internalise. -/
def skipDataEq (α lhs rhs : Expr) : MetaM Bool := do
  if !(← isDataTy α) then return false
  return isDataUpdateExpr lhs || isDataUpdateExpr rhs

/-- Add a pure fact to the E-graph (pure facts only; spatial facts never enter it). Update
equations between data (`skipDataEq`) are not facts for it either. -/
def addFact (prop proof : Expr) : GrindContextM Unit := do
  let s ← get
  if let some (α, lhs, rhs) := prop.eq? then
    if ← withLCtx s.lctx s.insts (skipDataEq α lhs rhs) then return
  modify fun s => { s with failed := {}, listEqFailed := {}, egEpoch := s.egEpoch + 1 }
  let s ← get
  let g ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' s.egoal do
    let r ← Meta.Grind.preprocess prop
    let pf ← r.getProof
    Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) prop r.expr pf proof)
  modify fun s => { s with egoal := g }

private def pushBinder (lctx : LocalContext) (b : Binder) : GrindContextM Unit := do
  let s ← get
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, binders := s.binders.push b, listEqFailed := {},
    egoal := { s.egoal with mvarId := egMVar.mvarId! }, egEpoch := s.egEpoch + 1 }
  extendUnknowns

/-- Retire a hypothesis from the session's context (mark it `.implDetail`) and give pending
unknowns the updated context. A retired hypothesis has been superseded by a more informative one in
the context. -/
def retireHyp (h : Expr) : GrindContextM Unit := do
  let .fvar id := h | return
  let s ← get
  unless s.lctx.contains id do return
  let lctx := s.lctx.setKind id .implDetail
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, egoal := { s.egoal with mvarId := egMVar.mvarId! }, egEpoch := s.egEpoch + 1 }
  extendUnknowns

/-- Open `h : ∃ x, p x` on the still-unassigned root (rule 2). Returns `(x, hx)`. -/
def openExists (h : Expr) (origin : MessageData) (name? : Option Name := none) :
    GrindContextM (Expr × Expr) :=
  withTraceNode `framecalc.ctx (fun
    | .ok (x, _) => withCtx <| addMessageContext m!"openExists: {x}"
    | .error _ => return m!"openExists: failed") do
    let hTy ← withCtx do
      let t ← whnfR (← instantiateMVars (← inferType h))
      if t.isAppOfArity ``Exists 2 then pure t else whnfD t
    let_expr Exists α p := hTy |
      throwError "framecalc: openExists on a non-existential{indentExpr hTy}"
    let α ← share α
    let p ← share p
    let baseName := name?.getD <| match p with
      | .lam n .. => n
      | _ => `x
    let xName ← MonadQuotation.addMacroScope baseName
    let hxName ← MonadQuotation.addMacroScope (baseName.appendAfter "_h")
    let s ← get
    let xId ← mkFreshFVarId
    let lctx := s.lctx.mkLocalDecl xId xName α
    let x := mkFVar xId
    let hxTy := (mkApp p x).headBeta
    let hxId ← mkFreshFVarId
    let lctx := lctx.mkLocalDecl hxId hxName hxTy
    let hx := mkFVar hxId
    pushBinder lctx (.ex { x, hx, ex := h, origin })
    return (x, hx)

def curSearch : GrindContextM Search := do
  let some c := (← get).cur? | throwError "framecalc: no active search"
  return c

/-- Is `ty` a heap fact `P m` (kept out of the E-graph)? -/
def isHeapFact (ty : Expr) : MetaM Bool := do
  unless ty.isApp do return false
  if ty.isAppOfArity ``Eq 3 then return false
  isMemTy (← inferType ty.appArg!)

/-- Pure (non-spatial) hypotheses only enter the E-graph. -/
def isSpatialHyp (ty : Expr) : MetaM Bool := do
  if ty.isAppOf ``LeanQbe.T.FC.contains then return true
  isHeapFact ty

/-- Internalise the pure declarations of `lctx` that are not in `known`: hypotheses as facts,
local definitions as `x = v`. -/
def internaliseDecls (lctx known : LocalContext) : Meta.Grind.GoalM Unit := do
  for d in lctx do
    if d.isImplementationDetail then continue
    if known.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if ← isProp ty then
      if ← isSpatialHyp ty then continue
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then continue
      -- a proof-valued `let` is a fact like any hypothesis
      let r ← Meta.Grind.preprocess ty
      let pf ← r.getProof
      Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) ty r.expr pf d.toExpr)
    else if let some v := d.value? then
      if ← isDataTy ty then continue
      -- local definitions: the E-graph learns `x = v`
      let v ← instantiateMVars v
      unless v.hasExprMVar do
        try
          let eq ← mkEq d.toExpr v
          let r ← Meta.Grind.preprocess eq
          let pf ← r.getProof
          let prf := mkApp4 (mkConst ``Eq.mp [Level.zero]) eq r.expr pf (← mkEqRefl d.toExpr)
          Meta.Grind.add r.expr prf
        catch _ => pure ()

/-- Internalise any pending pure declarations from the initial context into `egoal` once. -/
def ensureInternalised : GrindContextM Unit := do
  let some (pendLctx, _pendInsts, known) := (← get).pendingDecls? | return
  modify fun s => { s with pendingDecls? := none, failed := {}, listEqFailed := {} }
  let s ← get
  let g ← withTraceNode `framecalc.ctx (fun _ => return m!"internalise context") do
    Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' s.egoal <|
      withLCtx s.lctx s.insts (internaliseDecls pendLctx known)
  modify fun s => { s with egoal := g }

/-- Add a local definition `n : ty := val` to the shared context (a `let` in the root proof). The
E-graph learns `n = val` (or the fact itself, for a pure proposition). -/
def addLet (n : Name) (ty val : Expr) : GrindContextM Expr :=
  withTraceNode `framecalc.ctx (fun _ => return m!"addLet: {n}") do
    let ty ← share ty
    let val ← share val
    let id ← mkFreshFVarId
    let x := mkFVar id
    pushBinder ((← get).lctx.mkLetDecl id n ty val) (.letB x)
    withCtx do
      if ← isProp ty then
        unless (← isHeapFact ty) || ty.hasExprMVar do
          try addFact ty x catch _ => pure ()
      else unless val.hasExprMVar || (← isDataTy ty) do
        try addFact (← mkEq x val) (← mkEqRefl x) catch _ => pure ()
    return x

/-- Add a proof fact `n : ty` with proof `val` as a hypothesis (`have` in the root proof): the
E-graph learns the fact; the proof is never displayed, unfolded or internalised. -/
def addHave (n : Name) (ty val : Expr) : GrindContextM Expr :=
  withTraceNode `framecalc.ctx (fun _ => return m!"addHave: {n}") do
    let n ← if n.hasMacroScopes then pure n else MonadQuotation.addMacroScope n
    let ty ← share ty
    let val ← share val
    let id ← mkFreshFVarId
    let x := mkFVar id
    pushBinder ((← get).lctx.mkLocalDecl id n ty) (.haveB x val)
    withCtx do
      unless (← isHeapFact ty) || ty.hasExprMVar do
        try addFact ty x catch _ => pure ()
    return x

/-! ### Choice points (rule 5) -/

/-- Restore `(s0, b0)`, preserving solver `memo` and `failed` when neither `egoal` nor `lctx`
changed since `s0`. If lazy context internalisation ran inside the rolled-back branch, re-run
`ensureInternalised` at `s0` so subsequent sibling branches do not repeat it. -/
def rollbackTo (s0 : FrameState) (b0 : Lean.Elab.Tactic.Grind.SavedState) : GrindContextM Unit := do
  let cur ← get
  let triggeredInit := s0.pendingDecls?.isSome && cur.pendingDecls?.isNone
  (restoreState b0 : GrindTacticM Unit)
  if cur.egEpoch == s0.egEpoch && cur.lctx.decls.size == s0.lctx.decls.size then
    set { s0 with memo := cur.memo, failed := cur.failed, listEqFailed := cur.listEqFailed }
  else
    set s0
  if triggeredInit then
    ensureInternalised

/-- Run `k`; on `none` or an exception, restore the monad state. -/
def commitWhenSomeF? {α} (k : GrindContextM (Option α)) : GrindContextM (Option α) := do
  let s ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  try
    match ← k with
    | some a => return some a
    | none =>
      rollbackTo s b
      return none
  catch e =>
    rollbackTo s b
    throw e

def choice {α} (k : GrindContextM α) : GrindContextM (Except Exception α) := do
  let s ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  try
    return .ok (← k)
  catch e =>
    rollbackTo s b
    return .error e

/-! ## Pure reasoning: E-graph and solvers, no E-matching -/

/-- `a = b` from the E-graph without triggering lazy context internalisation. -/
private def egraphEqRaw? (a b : Expr) : GrindContextM (Option Expr) := do
  let s ← get
  let (r, g) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run s.egoal do
    Meta.Grind.proveEq? a b
  modify fun s => { s with egoal := g }
  return r

/-- `a = b` from the E-graph (congruence closure and propagation only). -/
def egraphEq? (a b : Expr) : GrindContextM (Option Expr) := do
  if let some h ← egraphEqRaw? a b then return some h
  if (← get).pendingDecls?.isSome then
    ensureInternalised
    return ← egraphEqRaw? a b
  return none

/-- Evaluate a `Nat`-typed expression `e` against the session's E-graph (read-only). -/
def evalNatViaEGraph? (e : Expr) : GrindContextM (Option (Nat × Option Expr)) := do
  if let some r ← FastProp.evalNatViaEGraph? (← get).egoal e then
    return some r
  if (← get).pendingDecls?.isSome then
    ensureInternalised
    return ← FastProp.evalNatViaEGraph? (← get).egoal e
  return none

/-- True for non-dependent user record structures (excluding primitive/container wrappers, classes,
zero-field structures, and dependent structures whose constructors cannot use `mkCongr`). -/
def isRecordStruct (env : Environment) (sName : Name) : Bool :=
  if sName == ``BitVec || sName == ``Fin || sName == ``UInt8 || sName == ``UInt16 ||
      sName == ``UInt32 || sName == ``UInt64 || sName == ``USize || sName == ``Subtype ||
      sName == ``Array || sName == ``String || sName == ``ByteArray || sName == ``Prod ||
      sName == ``PProd || sName == ``And || sName == ``ULift || sName == ``PLift ||
      sName == `Std.ExtHashMap then
    false
  else if !isStructure env sName || isClass env sName then
    false
  else
    let ctor := getStructureCtor env sName
    if ctor.numFields == 0 then
      false
    else
      let rec nonDep : Nat → Expr → Bool
        | 0, .forallE _ _ b _ => !b.hasLooseBVar 0 && nonDep 0 b
        | 0, _ => true
        | k + 1, .forallE _ _ b _ => nonDep k b
        | _, _ => false
      nonDep ctor.numParams ctor.type

/-- True if `e` is a kernel projection or projection-function application on a record struct. -/
private def isRecordProj (env : Environment) (e : Expr) : Bool :=
  match e with
  | .proj sName _ _ => isRecordStruct env sName
  | _ => match e.getAppFn with
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some info =>
        e.getAppNumArgs == info.numParams + 1 && isRecordStruct env info.ctorName.getPrefix
      | none => false
    | _ => false

/-- Bounded O(1) reduction of struct projection chains over setters/constructors (e.g.
`(S.set_f s v).g ↦ s.g` or `((Outer.set_b_q s v).b).q ↦ v`). Only reduces projections on
record structs (`isRecordStruct`), never `BitVec`/`Fin`/`Subtype`. -/
partial def reduceRecordProjChain? (e : Expr) (fuel : Nat := 256) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let env ← getEnv
  let proj? : Option (Nat × Expr) := match e with
    | .proj sName idx t => if isRecordStruct env sName then some (idx, t) else none
    | _ =>
      match e.getAppFn with
      | .const fnName _ =>
        match env.getProjectionFnInfo? fnName with
        | some info =>
          if e.getAppNumArgs == info.numParams + 1 &&
              isRecordStruct env info.ctorName.getPrefix then
            some (info.i, e.appArg!)
          else none
        | none => none
      | _ => none
  let some (projIdx, target) := proj? | return none
  let t := (← reduceRecordProjChain? target (fuel - 1)).getD target
  if t.isFVar || t.isMVar then
    if t == target then return none
    return some (match e with | .proj sName idx _ => .proj sName idx t | _ => mkApp e.appFn! t)
  let mut cur := t
  for _ in [:8] do
    if let .const fnName _ := cur.getAppFn then
      if let some (.ctorInfo ci) := env.find? fnName then
        let args := cur.getAppArgs
        if args.size == ci.numParams + ci.numFields && projIdx < ci.numFields then
          let fv := args[ci.numParams + projIdx]!
          return some ((← reduceRecordProjChain? fv (fuel - 1)).getD fv)
        break
    match ← withDefault (unfoldDefinition? cur) with
    | some cur' => cur := cur'.headBeta
    | none => break
  if t != target then
    return some (match e with | .proj sName idx _ => .proj sName idx t | _ => mkApp e.appFn! t)
  return none

/-- Prove a pure proposition by contradiction on a copy of the E-graph with Grind's search
(normaliser, `[grind hom]` rules, ring, CutSat, case splits) and E-matching off. -/
def solverProve? (prop : Expr) : GrindContextM (Option Expr) := do
  let prop ← instantiateMVars prop
  let cacheable := !prop.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[prop]? then
      trace[framecalc.solver] "memo: {prop}"
      return some pf
    if (← get).failed.contains prop then
      trace[framecalc.solver] "memo (failed): {prop}"
      return none
  if let some (_, a, b) := prop.eq? then
    let a'? ← reduceRecordProjChain? a
    let b'? ← reduceRecordProjChain? b
    if a'?.isSome || b'?.isSome then
      let a' := a'?.getD a
      let b' := b'?.getD b
      if a' == b' then
        let pf ← share (← mkExpectedTypeHint (← mkEqRefl a') prop)
        if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
        return some pf
      if a' != a || b' != b then
        let prop' ← mkEq a' b'
        match ← solverProveNoProj? prop' true with
        | some pf' =>
          let pf ← share (← mkExpectedTypeHint pf' prop)
          checkPf "reduceProj" pf prop
          if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
          return some pf
        | none =>
          if cacheable then modify fun s => { s with failed := s.failed.insert prop }
          return none
  solverProveNoProj? prop false
where
  solverProveNoProj? (prop : Expr) (checkMemo : Bool) : GrindContextM (Option Expr) := do
    let cacheable := !prop.hasExprMVar
    if checkMemo && cacheable then
      if let some pf := (← get).memo[prop]? then
        trace[framecalc.solver] "memo: {prop}"
        return some pf
      if (← get).failed.contains prop then
        trace[framecalc.solver] "memo (failed): {prop}"
        return none
    let tryFastProp : GrindContextM (Option (Option Expr)) := do
      unless (← get).cfg.fastProp do return none
      let some (ok, pf) ← FastProp.fastProp? (← get).egoal prop | return none
      if ok then
        checkPf "fastProp" pf prop
        let pf ← share pf
        trace[framecalc.solver] "fast: {prop}"
        if cacheable then
          modify fun s => { s with memo := s.memo.insert prop pf }
        return some (some pf)
      else
        checkPf "fastProp (refuted)" pf (mkNot prop)
        trace[framecalc.solver] "fast (refuted): {prop}"
        if cacheable then
          modify fun s => { s with failed := s.failed.insert prop }
        return some none
    match ← tryFastProp with
    | some r => return r
    | none => pure ()
    if (← get).pendingDecls?.isSome then
      ensureInternalised
      match ← tryFastProp with
      | some r => return r
      | none => pure ()
    let r ← withTraceNode `framecalc.solver (fun
      | .ok (some _) => withCtx <| addMessageContext m!"proved: {prop}"
      | _ => withCtx <| addMessageContext m!"failed: {prop}") do
      solverProveCore? prop
    if cacheable then
      match r with
      | some pf => modify fun s => { s with memo := s.memo.insert prop pf }
      | none => modify fun s => { s with failed := s.failed.insert prop }
    return r
  solverProveCore? (prop : Expr) : GrindContextM (Option Expr) := do
    let s ← get
    let p ← mkFreshExprMVarAt s.lctx s.insts prop
    let g := { s.egoal with mvarId := p.mvarId! }
    let ka := fun _ => throwError "framecalc: solver action not applicable"
    let kp := fun goal => return Meta.Grind.ActionResult.stuck [goal]
    let ok ← try
      -- Grind's own search (normaliser, hom rules, ring, CutSat, case splits) with E-matching off
      withReader (fun c => { c with ctx.config := { c.ctx.config with ematch := 0 } }) <|
      Lean.Elab.Tactic.Grind.liftGrindM do
        match ← (Meta.Grind.Action.intros 0 >> Meta.Grind.Action.assertAll) g ka kp with
        | .closed _ => return true
        | .stuck [g] => return (← Meta.Grind.solve g).isNone
        | .stuck _ => return false
      catch _ => pure false
    unless ok do return none
    let pf ← instantiateMVars p
    if pf.hasExprMVar then return none
    return some (← share pf)

/-- Try `FastProp.fastBitVecEq?` on `a = b`; returns `some (some pf)` if proved,
`some none` if refuted, or `none` if undecided / not a `BitVec`. -/
private def tryFastBitVecEq? (a b : Expr) : GrindContextM (Option (Option Expr)) := do
  unless (← get).cfg.fastProp do return none
  let some w := FastProp.bitVecWidth? (← inferType a) | return none
  unless FastProp.bitVecWidth? (← inferType b) == some w do return none
  let some (ok, pf) ← FastProp.fastBitVecEq? (← get).egoal w a b | return none
  if ok then
    checkPf "fastBitVecEq" pf (← mkEq a b)
    return some (some (← share pf))
  else
    checkPf "fastBitVecEq (refuted)" pf (mkNot (← mkEq a b))
    return some none

/-- View `lhs ++ rhs` (with the standard `List` `HAppend` instance) or `List.append lhs rhs`. -/
def listAppendView? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let listTy := e.getArg! 0
    if listTy.isAppOfArity ``List 1 &&
        e.getArg! 1 == listTy && e.getArg! 2 == listTy then
      let u := listTy.getAppFn.constLevels![0]!
      let α := listTy.appArg!
      let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
        (mkApp (mkConst ``List.instAppend [u]) α)
      if e.getArg! 3 == stdInst then
        some (e.getArg! 4, e.getArg! 5)
      else none
    else none
  else if e.isAppOfArity ``List.append 3 then
    some (e.getArg! 1, e.getArg! 2)
  else
    none

/-- Collect `e` and any nested `List.take`/`List.drop` base subterms into `(seen, out)`. -/
private partial def addSliceSubterms (seen : Std.HashSet Expr) (out : Array Expr) (e : Expr) :
    Std.HashSet Expr × Array Expr :=
  let (seen, out) := if seen.contains e then (seen, out) else (seen.insert e, out.push e)
  if e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 then
    addSliceSubterms seen out (e.getArg! 2)
  else
    (seen, out)

mutual
/-- Prove equality of two terms of a Lean `structure` type without unfolding outer `toBytes`
wrappers: fast `withDefault` defEq (`rfl`), else expand to `S.mk ...` and compare differing fields
recursively via `proveArgEq?`. -/
private partial def proveStructEq? (lhs rhs : Expr) (useSolver : Bool)
    (allowListFallback : Bool := true) : GrindContextM (Option Pf) := do
  if (lhs.isFVar || lhs.isMVar) && (rhs.isFVar || rhs.isMVar) then return none
  let ty ← whnfR (← inferType lhs)
  let .const sName us := ty.getAppFn | return none
  let env ← getEnv
  unless isRecordStruct env sName do return none
  if ← withNewMCtxDepth (withDefault (isDefEq lhs rhs)) then return some none
  let ctor := getStructureCtor env sName
  let lW ← withDefault (whnf lhs)
  let rW ← withDefault (whnf rhs)
  let ctorArgs? (e : Expr) : Option (Array Expr) :=
    if e.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then some e.getAppArgs else none
  let etaArgs (e : Expr) (params : Array Expr) : MetaM (Array Expr) := do
    let flds := getStructureFields env sName
    flds.foldlM (init := params) fun acc f => return acc.push (← mkProjection e f)
  let (lArgs, rArgs) ← match ctorArgs? lW, ctorArgs? rW with
    | some la, some ra => pure (la, ra)
    | some la, none => pure (la, ← etaArgs rhs la[:ctor.numParams])
    | none, some ra => pure (← etaArgs lhs ra[:ctor.numParams], ra)
    | none, none => return none
  unless lArgs.size == rArgs.size do return none
  let mut pf ← mkEqRefl (mkAppN (mkConst ctor.name us) lArgs[:ctor.numParams])
  let mut anyPf := false
  for i in [ctor.numParams : lArgs.size] do
    let ai := lArgs[i]!
    let bi := rArgs[i]!
    if ai == bi then
      pf ← mkCongrFun pf ai
    else
      let ai' := (← reduceRecordProjChain? ai).getD ai
      let bi' := (← reduceRecordProjChain? bi).getD bi
      if ai' == bi' then
        pf ← mkCongr pf (← mkExpectedTypeHint (← mkEqRefl ai') (← mkEq ai bi))
      else if (isRecordProj env ai' || isRecordProj env bi') &&
          (← withNewMCtxDepth (withDefault (isDefEq ai' bi'))) then
        pf ← mkCongr pf (← mkExpectedTypeHint (← mkEqRefl ai') (← mkEq ai bi))
      else
        let some h? ← proveArgEq? ai' bi' useSolver allowListFallback | return none
        match h? with
        | none => pf ← mkCongr pf (← mkExpectedTypeHint (← mkEqRefl ai') (← mkEq ai bi))
        | some h =>
          let h' ← if ai' == ai && bi' == bi then pure h
            else mkExpectedTypeHint h (← mkEq ai bi)
          pf ← mkCongr pf h'; anyPf := true
  if !anyPf then return some none
  return some (some (← share (← mkExpectedTypeHint pf (← mkEq lhs rhs))))

/-- Prove `x = y` when identical, already in the same E-graph class (read-only), or matching
`List.take`/`List.drop` slices of equivalent lists at provably equal `Nat` indices. When
`rootMap?` is provided, E-graph class misses are rejected in O(1) without entering `GoalM`. -/
private partial def proveSliceCongr? (rootMap? : Option (Std.HashMap Expr Expr)) (x y : Expr) :
    GrindContextM (Option Pf) := do
  if x == y then return some none
  let checkSlice (op : Name) : GrindContextM (Option Pf) := do
    unless x.isAppOfArity op 3 && y.isAppOfArity op 3 do return none
    let α := x.getArg! 0
    if α != y.getArg! 0 then return none
    let some hl? ← proveSliceCongr? rootMap? (x.getArg! 2) (y.getArg! 2) | return none
    let some hn? ← proveArgEq? (x.getArg! 1) (y.getArg! 1) true false | return none
    let fn := mkApp (mkConst op x.getAppFn.constLevels!) α
    let pf ← match hn?, hl? with
      | none, none => return some none
      | some hn, none => mkCongrFun (← mkCongrArg fn hn) (x.getArg! 2)
      | none, some hl => mkCongrArg (mkApp fn (x.getArg! 1)) hl
      | some hn, some hl => mkCongr (← mkCongrArg fn hn) hl
    return some (some pf)
  if x.isAppOfArity ``List.take 3 && y.isAppOfArity ``List.take 3 then
    return ← checkSlice ``List.take
  if x.isAppOfArity ``List.drop 3 && y.isAppOfArity ``List.drop 3 then
    return ← checkSlice ``List.drop
  if let some rootMap := rootMap? then
    let some rx := rootMap[x]? | return none
    let some ry := rootMap[y]? | return none
    if rx != ry then return none
  if let some h ← FastProp.egraphSameClass? (← get).egoal x y then
    return some (some h)
  return none

/-- Prove `List.take n ab = b` when `ab = lhs ++ rhs` (possibly left-nested). -/
private partial def proveTakeAppend? (elemTy n ab b : Expr) : GrindContextM (Option Expr) := do
  let some (lhs, rhs) := listAppendView? ab | return none
  if let some hLhs? ← proveSliceCongr? none lhs b then
    let lhsLen ← mkAppM ``List.length #[lhs]
    if let some hLen? ← proveArgEq? lhsLen n true false then
      let hLen ← match hLen? with
        | some h => pure h
        | none => mkEqRefl lhsLen
      let h1 ← mkAppOptM ``List.take_left' #[some elemTy, some lhs, some rhs, some n, some hLen]
      let pf ← match hLhs? with
        | none => pure h1
        | some hLhs => mkEqTrans h1 hLhs
      return some pf
  if (listAppendView? lhs).isSome then
    if let some hInner ← proveTakeAppend? elemTy n lhs b then
      let lhsLen ← mkAppM ``List.length #[lhs]
      let leProp ← mkAppM ``LE.le #[n, lhsLen]
      if let some hLe ← solverProve? leProp then
        let hOuter ← mkAppOptM ``List.take_append_of_le_length
          #[some elemTy, some lhs, some rhs, some n, some hLe]
        return some (← mkEqTrans hOuter hInner)
  return none

/-- Prove `List.drop n ab = b` when `ab = lhs ++ rhs` and `lhs.length = n`. -/
private partial def proveDropAppend? (elemTy n ab b : Expr) : GrindContextM (Option Expr) := do
  let some (lhs, rhs) := listAppendView? ab | return none
  let some hRhs? ← proveSliceCongr? none rhs b | return none
  let lhsLen ← mkAppM ``List.length #[lhs]
  let some hLen? ← proveArgEq? lhsLen n true false | return none
  let hLen ← match hLen? with
    | some h => pure h
    | none => mkEqRefl lhsLen
  let h1 ← mkAppOptM ``List.drop_left' #[some elemTy, some lhs, some rhs, some n, some hLen]
  let pf ← match hRhs? with
    | none => pure h1
    | some hRhs => mkEqTrans h1 hRhs
  return some pf

/-- Prove `a = b` when `a` is `List.take n (lhs ++ rhs)` or `List.drop n (lhs ++ rhs)`. -/
private partial def proveTakeDropAppend? (a b : Expr) : GrindContextM (Option Expr) := do
  let pf? ←
    if a.isAppOfArity ``List.take 3 then
      proveTakeAppend? (a.getArg! 0) (a.getArg! 1) (a.getArg! 2) b
    else if a.isAppOfArity ``List.drop 3 then
      proveDropAppend? (a.getArg! 0) (a.getArg! 1) (a.getArg! 2) b
    else pure none
  let some pf := pf? | return none
  return some (← mkExpectedTypeHint pf (← mkEq a b))

/-- Prove `a = b` where `a` is `List.take n l` or `List.drop n l` using `h : l = lhs ++ rhs`. -/
private partial def proveTakeDropViaEq? (a b h l r : Expr) : GrindContextM (Option Expr) := do
  unless (listAppendView? r).isSome do return none
  if a.isAppOfArity ``List.take 3 && a.getArg! 2 == l then
    let some h2 ← proveTakeAppend? (a.getArg! 0) (a.getArg! 1) r b | return none
    let h1 ← mkCongrArg a.appFn! h
    return some (← mkExpectedTypeHint (← mkEqTrans h1 h2) (← mkEq a b))
  if a.isAppOfArity ``List.drop 3 && a.getArg! 2 == l then
    let some h2 ← proveDropAppend? (a.getArg! 0) (a.getArg! 1) r b | return none
    let h1 ← mkCongrArg a.appFn! h
    return some (← mkExpectedTypeHint (← mkEqTrans h1 h2) (← mkEq a b))
  return none

/-- Last-resort fallback for `List`-typed equalities kept out of the E-graph by `skipDataEq`
(`big.take 32 = xs`, `big.drop 32 = ys`, `big = xs ++ rest`, and `(lhs ++ rhs).take/drop`).
Never mutates `egoal` and batches E-graph root lookups into a single read-only query. -/
private partial def proveListEqFromLCtx? (aTy a b : Expr) : GrindContextM (Option Expr) := do
  if let some pf ← proveTakeDropAppend? a b then return some pf
  if let some pf ← proveTakeDropAppend? b a then return some (← mkEqSymm pf)
  let lctx ← getLCtx
  let mut dataEqs : Array (Expr × Expr × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let some (α, l, r) := ty.eq? | continue
    if α != aTy then
      if α.isConstOf ``Nat || α.isAppOf ``BitVec then continue
      unless (← whnfR α) == aTy do continue
    if l == a && r == b then return some d.toExpr
    if r == a && l == b then return some (← mkEqSymm d.toExpr)
    if isDataUpdateExpr l || isDataUpdateExpr r then
      dataEqs := dataEqs.push (d.toExpr, l, r)
  if dataEqs.isEmpty then return none
  let mut seen : Std.HashSet Expr := {}
  let mut queryExprs : Array Expr := #[]
  (seen, queryExprs) := addSliceSubterms seen queryExprs a
  (seen, queryExprs) := addSliceSubterms seen queryExprs b
  for (_, l, r) in dataEqs do
    (seen, queryExprs) := addSliceSubterms seen queryExprs l
    (seen, queryExprs) := addSliceSubterms seen queryExprs r
  let roots ← FastProp.egraphRoots (← get).egoal queryExprs
  let mut rootMap : Std.HashMap Expr Expr := {}
  for i in [0:queryExprs.size] do
    if let some rt := roots[i]! then
      rootMap := rootMap.insert queryExprs[i]! rt
  let rootMap? := some rootMap
  let aSlice := a.isAppOfArity ``List.take 3 || a.isAppOfArity ``List.drop 3
  let bSlice := b.isAppOfArity ``List.take 3 || b.isAppOfArity ``List.drop 3
  for (h, l, r) in dataEqs do
    if let some ha? ← proveSliceCongr? rootMap? a l then
      if let some hb? ← proveSliceCongr? rootMap? r b then
        let pf ← pTrans ha? (← pTrans (some h) hb?)
        return some (← pGet pf a)
    if let some ha? ← proveSliceCongr? rootMap? a r then
      if let some hb? ← proveSliceCongr? rootMap? l b then
        let pf ← pTrans ha? (← pTrans (some (← mkEqSymm h)) hb?)
        return some (← pGet pf a)
    if aSlice then
      if let some pf ← proveTakeDropViaEq? a b h l r then return some pf
      if (listAppendView? l).isSome && a.getArg! 2 == r then
        if let some pf ← proveTakeDropViaEq? a b (← mkEqSymm h) r l then return some pf
    if bSlice then
      if let some pf ← proveTakeDropViaEq? b a h l r then return some (← mkEqSymm pf)
      if (listAppendView? l).isSome && b.getArg! 2 == r then
        if let some pf ← proveTakeDropViaEq? b a (← mkEqSymm h) r l then
          return some (← mkEqSymm pf)
  return none

/-- Equality of two atom arguments: identical, memo, E-graph, fast affine `BitVec`, structure
equality, read-only `FastProp`, then solvers (with local `List`-equality fallback). -/
partial def proveArgEq? (a b : Expr) (useSolver := true) (allowListFallback := true) :
    GrindContextM (Option Pf) := withCtx do
  if a == b then return some none
  let eqProp ← mkEq a b
  let cacheable := !eqProp.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[eqProp]? then
      return some (some pf)
  let mut triedEGraph := false
  if (← get).pendingDecls?.isNone then
    triedEGraph := true
    if let some h ← egraphEqRaw? a b then return some (some h)
  match ← tryFastBitVecEq? a b with
  | some (some pf) => return some (some pf)
  | some none => return none
  | none => pure ()
  let env ← getEnv
  if a.isApp && b.isApp && a.appFn! == b.appFn! && a.appFn!.isConst then
    let a1 := a.appArg!
    let b1 := b.appArg!
    if let .const sName _ := (← whnfR (← inferType a1)).getAppFn then
      if isRecordStruct env sName then
        if let some h? ← proveStructEq? a1 b1 useSolver allowListFallback then
          match h? with
          | none => return some none
          | some h =>
            let pf ← share (← mkCongrArg a.appFn! h)
            checkPf "proveStructEq" pf eqProp
            return some (some pf)
  if let .const sName _ := (← whnfR (← inferType a)).getAppFn then
    if isRecordStruct env sName then
      if let some h? ← proveStructEq? a b useSolver allowListFallback then
        if let some h := h? then checkPf "proveStructEq" h eqProp
        return some h?
  if !triedEGraph then
    if (← get).pendingDecls?.isSome then
      ensureInternalised
    if let some h ← egraphEqRaw? a b then return some (some h)
    match ← tryFastBitVecEq? a b with
    | some (some pf) => return some (some pf)
    | some none => return none
    | none => pure ()
  if !useSolver then
    if (← get).cfg.fastProp then
      if let some (ok, pf) ← FastProp.fastProp? (← get).egoal eqProp then
        if ok then
          checkPf "fastProp" pf eqProp
          let pf ← share pf
          if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
          return some (some pf)
        else
          checkPf "fastProp (refuted)" pf (mkNot eqProp)
          if cacheable then modify fun s => { s with failed := s.failed.insert eqProp }
          return none
    return none
  if let some h ← solverProve? eqProp then return some (some h)
  if allowListFallback && (!cacheable || !(← get).listEqFailed.contains eqProp) then
    let aTy ← whnfR (← inferType a)
    if aTy.isAppOf ``List then
      if let some h ← proveListEqFromLCtx? aTy a b then
        let h ← share h
        checkPf "proveListEqFromLCtx" h eqProp
        if cacheable then
          modify fun s => { s with memo := s.memo.insert eqProp h, failed := s.failed.erase eqProp }
        return some (some h)
      if cacheable then
        modify fun s => { s with listEqFailed := s.listEqFailed.insert eqProp }
  trace[framecalc.match] "undecided: {a} = {b}"
  return none
end

/-- Run a tactic on a side goal in the current context. -/
def runTac? (goalTy : Expr) (tac : Syntax) (ctx? : Option (LocalContext × LocalInstances) := none) :
    GrindContextM (Option Expr) := withCtx do
  let s ← get
  let (lctx, insts) := ctx?.getD (s.lctx, s.insts)
  let mv ← mkFreshExprMVarAt lctx insts goalTy .syntheticOpaque
  let r ← (observing? do
    let gs ← Term.withoutErrToSorry <|
      Tactic.run mv.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
    unless gs.isEmpty do throwError "unsolved" : TermElabM (Option Unit))
  match r with
  | some _ =>
    let pf ← instantiateMVars mv
    if pf.hasSyntheticSorry then return none
    return some pf
  | none => return none

/-- Discharger helpers offered to procs (§3.6): memo, assumption, FastProp, solvers, a tactic. -/
def discharge? (prop : Expr) (tac? : Option Syntax := none) :
    GrindContextM (Option Expr) := withCtx do
  let prop ← instantiateMVars prop
  let cacheable := !prop.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[prop]? then
      return some pf
  let lctx ← getLCtx
  if let some h := lctx.findDecl? fun d =>
      if !d.isImplementationDetail && d.type == prop then some d.toExpr else none then
    return some h
  if (← get).cfg.fastProp then
    if let some (true, pf) ← FastProp.fastProp? (← get).egoal prop then
      checkPf "fastProp" pf prop
      let pf ← share pf
      if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
      return some pf
  let propSpatial ← isSpatialHyp prop
  if let some h ← lctx.findDeclM? fun d => do
      if d.isImplementationDetail then return none
      if !(← isProp d.type) then return none
      if !propSpatial && (← isSpatialHyp d.type) then return none
      if ← withReducible (isDefEq d.type prop) then return some d.toExpr else return none then
    return some h
  if let some h ← solverProve? prop then return some h
  if let some tac := tac? then return ← runTac? prop tac
  return none

/-- Pending pure goals whose statement mentions `u` (coupled lengths). -/
def pendingMentioning (u : Expr) : GrindContextM (Array Expr) := do
  let .mvar id := u | return #[]
  let mut out := #[]
  for p in (← get).pures do
    if ← p.isAssigned then continue
    let ty ← instantiateMVars (← p.getType)
    if ty.hasAnyMVar (· == id) then out := out.push ty
  return out

/-- Side conditions of an instantiated rule (§15). **Guards** (every hypothesis not marked
`FC.Later`) are proved now (assumption, the session solvers, then an auto-param tactic) or the
rule does not fire; a guard never becomes a residual goal, so guards are the trigger conditions that
keep recursive rules from unfolding without end. **Obligations** (`FC.Later P`) are proved now if
they can be, else queued as residual goals unless refuted. Data arguments not determined by matching
become unknowns when `unknowns` (backward rules). Returns the blocking conditions. -/
def dischargeRuleHyps (xs : Array Expr) (unknowns := false) :
    GrindContextM (Array MessageData) := do
  let mut blocked := #[]
  for x in xs do
    let id := x.mvarId!
    if ← id.isAssigned then continue
    let ty ← instantiateMVars (← id.getType)
    let ty' := ty.consumeTypeAnnotations
    unless ← withCtx (isProp ty') do
      -- a data argument the matched side does not determine (`bs` in `bytes a bs → region a n`,
      -- applied backward): a private unknown, solved by later matching like a target's `?bs`
      if unknowns && !ty'.hasExprMVar then
        id.assign (← newUnknown ty')
      else
        blocked := blocked.push m!"cannot infer argument {x} : {ty'}"
      continue
    let later := ty'.isAppOfArity ``LeanQbe.T.FC.Later 1
    let body := if later then ty'.appArg! else ty'
    if body.hasExprMVar then
      -- undecidable before matching: an obligation waits, a guard does not fire
      if later then id.assign (← newPure body)
      else blocked := blocked.push m!"{body} (guard mentions unknowns)"
      continue
    if let some pf ← discharge? body then
      id.assign pf
      continue
    if let some (.const tacDecl _) := ty.getAutoParamTactic? then
      let stx ← match evalSyntaxConstant (← getEnv) (← getOptions) tacDecl with
        | .ok s => pure s
        | .error e => throwError e
      if let some pf ← runTac? body stx then
        id.assign pf
        continue
    if later then
      if (← solverProve? (mkNot body)).isNone then
        id.assign (← newPure body)
        continue
    blocked := blocked.push m!"{body}{if later then m!"" else m!" (guard)"}"
  return blocked

/-- Rule 4: a stand-in's value must be in scope for its caller-created metavariable. Checked when
a spatial goal is finished (so the hypothesis choice can backtrack) and again at exit, where the
values are assigned. -/
def checkStandIns (assign : Bool) : GrindContextM Unit := do
  let s ← get
  for (c, p) in s.standIns do
    let v ← instantiateMVars (mkMVar p)
    -- local definitions are transparent: expand them before the scope check
    let v ← withCtx (zetaReduce v)
    if v == mkMVar p then
      if assign then p.assign (mkMVar c)
      continue
    let cDecl ← c.getDecl
    let fvs := (collectFVars {} v).fvarIds
    for fv in fvs do
      unless cDecl.lctx.contains fv do
        let some o := s.opened.find? (fun o => o.x.fvarId! == fv || o.hx.fvarId! == fv)
          | throwError "framecalc: value for {mkMVar c} is out of scope{indentExpr v}"
        let n := cDecl.userName
        withCtx <| throwError "framecalc: caller-created metavariable ?{n} would need the \
          witness {o.x} opened from {o.origin}; open that hypothesis before creating this goal \
          (rule 4)"
    if assign then
      unless ← withCtx (isDefEq (mkMVar c) v) do
        throwError "framecalc: cannot assign {mkMVar c} := {v}"

/-! ## Entry and exit (rules 1, 3, 4) -/

/-- Close pending pure goals with `discharge?` or reflexivity; the rest are residual. -/
def closePures : GrindContextM (Array MVarId) := do
  let s ← get
  let mut residual := #[]
  for p in s.pures do
    if ← p.isAssigned then continue
    let ty ← instantiateMVars (← p.getType)
    let mut done := false
    if let some pf ← discharge? ty then
      p.assign pf
      done := true
    if !done then
      if let some (_, a, b) := ty.eq? then
        if ← withCtx (withReducible (isDefEq a b)) then
          p.assign (← withCtx (mkEqRefl a))
          done := true
    if !done then residual := residual.push p
  -- client continuations are residual by construction
  let conts ← s.conts.filterM fun g => return !(← g.isAssigned)
  return conts ++ residual

def exit (roots : Array (MVarId × Expr)) : GrindContextM (Array MVarId) :=
  withTraceNode `framecalc (fun
    | .ok res => return m!"exit: {res.size} residual goal(s)"
    | .error _ => return m!"exit: failed") do
    let residual ← closePures
    let s ← get
    -- rule 4: stand-ins back to caller metavariables
    checkStandIns (assign := true)
    -- rule 3: assign each root exactly once
    for (r, sk) in roots do
      let mut pf ← instantiateMVars sk
      let rTy ← instantiateMVars (← r.getType)
      let bad ← (← getMVarsNoDelayed pf).filterM fun m => do
        return !(residual.contains m) && (s.unknowns.contains m)
      unless bad.isEmpty do
        throwError "framecalc: unresolved unknowns {bad.map mkMVar} in{indentExpr rTy}"
      for b in s.binders.reverse do
        pf ← withCtx do
          match b with
          | .ex o =>
            let lam ← mkLambdaFVars #[o.x, o.hx] pf
            mkAppM ``Exists.elim #[o.ex, lam]
          | .letB x => mkLetFVars #[x] pf
          | .haveB x v => return mkApp (← mkLambdaFVars #[x] pf) v
      checkPf "root" pf rTy
      -- shared (§13): later instantiation and the kernel visit each subterm once
      r.assign (← share pf)
    return residual

end FC
