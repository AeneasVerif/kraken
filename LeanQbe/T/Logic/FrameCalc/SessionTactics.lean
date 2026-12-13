module

import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.AC
import LeanQbe.T.Logic.FrameCalc.Steps
public meta import LeanQbe.T.Logic.FrameCalc.Steps
import LeanQbe.T.Logic.FrameCalc.Registry
public meta import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Logic.FrameCalc.FastProp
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
# `framecalc` session monad, E-graph and solver engine (`SessionTactics`)

Internal `meta` implementation of `FC.GrindContextM`, `FrameState`, E-graph/solver queries,
and session exit, imported via `public meta import` by `LeanQbe.T.Logic.FrameCalc.Session`
so compiled `meta` IR (`Lean.IR.declMapExt`) stays out of non-`meta` proof imports of
`Session.olean`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Address Indexing, Relevance Components and Telemetry -/

/-- Caller category for `solverProve?` telemetry. -/
inductive SolverCaller where
  | array
  | bytes
  | match
  | rule
  | discharge
  | other
  deriving BEq, Inhabited, Repr

/-- Solver configuration mode for `solverProveCore?`. -/
inductive SolverMode where
  | general
  | addr
  deriving BEq, Inhabited

/-- Per-session / global counters for `trace.framecalc.addr` and unit tests. -/
structure AddrStats where
  candidates       : Nat := 0
  candidatesPruned : Nat := 0
  procs            : Nat := 0
  solverArray      : Nat := 0
  solverBytes      : Nat := 0
  solverMatch      : Nat := 0
  solverRule       : Nat := 0
  solverDischarge  : Nat := 0
  solverOther      : Nat := 0
  memoHits         : Nat := 0
  failedHits       : Nat := 0
  addFactResets    : Nat := 0
  addrGrindSolved  : Nat := 0
  addrGrindRescued : Nat := 0
  addrGrindFailed  : Nat := 0
  distinctRejects  : Nat := 0
  pruneFalsePrunes : Nat := 0
  deriving Inhabited, Repr

/-- Union-find over `FVarId`s for Tier 3 relevance components. -/
structure FVarUnionFind where
  parent : Std.HashMap FVarId FVarId := {}
  rank   : Std.HashMap FVarId Nat := {}
  deriving Inhabited


/-- Per-session address index, invalidated lazily when `egEpoch` changes. -/
structure AddrIndex where
  epoch      : Nat := 0
  baseKey    : Std.HashMap Expr Expr := {}
  pinnedLit  : Std.HashMap Expr Bool := {}
  srcHash?   : Option UInt64 := none
  srcBuckets : Std.HashMap Expr (Array Nat) := {}
  deriving Inhabited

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
  /-- a hidden local hypothesis `x : P` whose scope is closed by `wrap (fun x => pf)` at exit
  (used by fused load/store lemmas that pass framing proofs once without duplicating them). -/
  | wrapB (x : Expr) (wrap : Expr → MetaM Expr)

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

/-- Cached metavariable-instantiated `LocalContext` state for G1 kernel checks (`checkPf`). -/
inductive CheckedLCtx where
  | dirty
  | cleanSelf
  | clean (lc : LocalContext)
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
  /-- cached mvar-free `LocalContext` for `checkPf` (G1), avoiding O(N) `instantiateLCtxMVars`
  rebuilds on every kernel check -/
  checkedLCtx : CheckedLCtx := .dirty
  /-- per-epoch E-graph address root & bucket index (`AddrCanon`) -/
  addr?       : Option AddrIndex := none
  /-- incremental relevance union-find over local variables from pure facts -/
  comps       : FVarUnionFind := {}
  compsSeeded : Bool := false
  /-- current caller tag for `solverProve?` telemetry -/
  solverCaller : SolverCaller := .other
  /-- per-session address/solver telemetry counters -/
  addrStats   : AddrStats := {}


/-- One shared, growing context with an E-graph on top of `GrindTacticM` (§3.3). -/
abbrev GrindContextM := StateRefT FrameState GrindTacticM

initialize addrDistinctHookRef : IO.Ref (Expr → Expr → GrindContextM Bool) ←
  IO.mkRef fun _ _ => pure false

initialize addrMayAliasBv64HookRef : IO.Ref (Expr → Expr → GrindContextM Bool) ←
  IO.mkRef fun _ _ => pure true

initialize addrMayOwnHookRef : IO.Ref (Expr → Expr → GrindContextM Bool) ←
  IO.mkRef fun _ _ => pure true

initialize addrMayOwnAddrHookRef : IO.Ref (Expr → Expr → GrindContextM Bool) ←
  IO.mkRef fun _ _ => pure true

initialize addrBaseBucketKeyHookRef : IO.Ref (Expr → GrindContextM (Option Expr)) ←
  IO.mkRef fun _ => pure none

initialize addrRingEqHookRef : IO.Ref (Expr → Expr → Bool → GrindContextM (Option Expr)) ←
  IO.mkRef fun _ _ _ => pure none

initialize addrMayAlignEGraphHookRef : IO.Ref (Expr → Expr → GrindContextM Bool) ←
  IO.mkRef fun _ _ => pure false

initialize listSetChainEqHookRef :
    IO.Ref (Expr → Expr → Expr → (Expr → Expr → GrindContextM (Option Expr)) →
      GrindContextM (Option Expr)) ←
  IO.mkRef fun _ _ _ _ => pure none

initialize dischargeEqHookRef : IO.Ref (Expr → Expr → GrindContextM (Option Expr)) ←
  IO.mkRef fun _ _ => pure none

end FC

end

meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

public def AddrStats.totalSolverCalls (s : AddrStats) : Nat :=
  s.solverArray + s.solverBytes + s.solverMatch +
    s.solverRule + s.solverDischarge + s.solverOther

private def AddrStats.bumpSolver (s : AddrStats) (c : SolverCaller) : AddrStats :=
  match c with
  | .array     => { s with solverArray := s.solverArray + 1 }
  | .bytes     => { s with solverBytes := s.solverBytes + 1 }
  | .match     => { s with solverMatch := s.solverMatch + 1 }
  | .rule      => { s with solverRule := s.solverRule + 1 }
  | .discharge => { s with solverDischarge := s.solverDischarge + 1 }
  | .other     => { s with solverOther := s.solverOther + 1 }

initialize addrStatsRef : IO.Ref AddrStats ← IO.mkRef {}

public def resetAddrStats : IO Unit := addrStatsRef.set {}

public def getAddrStats : IO AddrStats := addrStatsRef.get


private partial def FVarUnionFind.find (uf : FVarUnionFind) (x : FVarId) : FVarId × FVarUnionFind :=
  match uf.parent[x]? with
  | none => (x, uf)
  | some p =>
    if p == x then (x, uf)
    else
      let (r, uf') := uf.find p
      (r, { uf' with parent := uf'.parent.insert x r })

private partial def FVarUnionFind.root (uf : FVarUnionFind) (x : FVarId) : FVarId :=
  match uf.parent[x]? with
  | none => x
  | some p => if p == x then x else uf.root p

private def FVarUnionFind.union (uf : FVarUnionFind) (x y : FVarId) : FVarUnionFind :=
  let (rx, uf) := uf.find x
  let (ry, uf) := uf.find y
  if rx == ry then uf
  else
    let kx := uf.rank[rx]?.getD 0
    let ky := uf.rank[ry]?.getD 0
    if kx < ky then { uf with parent := uf.parent.insert rx ry }
    else if ky < kx then { uf with parent := uf.parent.insert ry rx }
    else { parent := uf.parent.insert ry rx, rank := uf.rank.insert rx (kx + 1) }

private def FVarUnionFind.unionAll (uf : FVarUnionFind) (fvs : Array FVarId) : FVarUnionFind :=
  if h : fvs.size ≤ 1 then uf
  else
    let r0 := fvs[0]
    (fvs.extract 1 fvs.size).foldl (fun acc fv => acc.union r0 fv) uf

public def FVarUnionFind.sameComponent (uf : FVarUnionFind) (xs ys : Array FVarId) : Bool :=
  if xs.isEmpty || ys.isEmpty then false
  else
    let xRoots := xs.map uf.root
    ys.any fun y => xRoots.contains (uf.root y)


initialize clearAddrCachesHookRef : IO.Ref (Array (IO Unit)) ← IO.mkRef #[]

public def registerAddrCacheClearer (k : IO Unit) : IO Unit :=
  clearAddrCachesHookRef.modify (·.push k)

public def clearAddrCaches : IO Unit := do
  for k in ← clearAddrCachesHookRef.get do k

public def FrameState.opened (s : FrameState) : Array Opened :=
  s.binders.filterMap fun | .ex o => some o | _ => none


public def recordAddrStat (f : AddrStats → AddrStats) : GrindContextM Unit := do
  modify fun s => { s with addrStats := f s.addrStats }
  addrStatsRef.modify f

public def recordFalsePrune (msg : MessageData) : GrindContextM Unit := do
  recordAddrStat fun st => { st with pruneFalsePrunes := st.pruneFalsePrunes + 1 }
  trace[framecalc.addr] "PRUNE_CHECK FALSE PRUNE: {msg}"
  logWarning m!"framecalc.addr.pruneCheck: FALSE PRUNE: {msg}"

public def withSolverCaller {α} (c : SolverCaller) (k : GrindContextM α) : GrindContextM α := do
  let prev := (← get).solverCaller
  modify fun s => { s with solverCaller := c }
  try k finally modify fun s => { s with solverCaller := prev }

public def withCtx {α} (k : GrindContextM α) : GrindContextM α := do
  let s ← get
  withLCtx s.lctx s.insts k

/-- Hash-cons `e` in the session's `Sym` table (§13). Structurally equal subterms become
pointer-equal, so pointer-keyed caches (`instantiateMVars`, the kernel, `transform`, Grind's
internaliser) visit each subterm once: proofs built step by step stay linear as DAGs, however large
they are as trees. The table lives in the Grind state, which steppers keep across sessions, so
sharing spans the whole proof. Pure hash-consing (`shareCommonWithoutChecks`): no reducible
unfolding or projection folding, terms keep their spelling. -/
public def share (e : Expr) : GrindContextM Expr := do
  let e ← instantiateMVars e
  if e.hasLooseBVars then return e
  Lean.Elab.Tactic.Grind.liftGrindM (Sym.shareCommonWithoutChecks e)

public def getSC : GrindContextM SepCtx := do
  let some sc := (← get).sc? | throwError "framecalc: no heap goal"
  return sc

public def ensureSC (memTy : Expr) : GrindContextM SepCtx := do
  if let some sc := (← get).sc? then return sc
  let sc ← mkSepCtx memTy
  modify fun s => { s with sc? := some sc }
  return sc

private def lctxHasMVar (lctx : LocalContext) : Bool :=
  lctx.any fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))

/-- Return `s.lctx` with metavariables instantiated, using the O(1) `CheckedLCtx` cache whenever
no declaration in `lctx` contains metavariables. -/
private def getCheckedLCtx : GrindContextM LocalContext := do
  let s ← get
  match s.checkedLCtx with
  | .cleanSelf => return s.lctx
  | .clean lc => return lc
  | .dirty =>
    if !lctxHasMVar s.lctx then
      modify fun s => { s with checkedLCtx := .cleanSelf }
      return s.lctx
    let lc ← instantiateLCtxMVars s.lctx
    let next : CheckedLCtx := if lctxHasMVar lc then .dirty else .clean lc
    modify fun s => { s with checkedLCtx := next }
    return lc

/-- G1: type-check a proof against the statement a helper claims. Metavariable-free proofs go
through the Lean kernel (the prototype's bug B1 was a kernel rejection); proofs that still mention
unknowns are checked by `inferType` and `isDefEq` without assigning existing metavariables. -/
public def checkPf (helper : String) (pf : Expr) (expected : Expr) : GrindContextM Unit := do
  unless (← get).cfg.check do return
  withTraceNode `framecalc.check (fun _ => return m!"{helper}") do
    withCtx do
      let pf ← instantiateMVars pf
      let expected ← instantiateMVars expected
      if !pf.hasMVar && !expected.hasMVar then
        let env ← getEnv
        -- declarations made by tactics (`cases`, `obtain`) may mention assigned metavariables
        let lctx ← getCheckedLCtx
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

public def checkEq (helper : String) (h : Pf) (lhs rhs : Expr) : GrindContextM Unit := do
  if let some h := h then checkPf helper h (← mkEq lhs rhs)

/-- A fresh private metavariable in the current context (rule 1). -/
public def newUnknown (ty : Expr) (userName : Name := .anonymous) (kind := MetavarKind.natural) :
    GrindContextM Expr := do
  let s ← get
  let mv ← mkFreshExprMVarAt s.lctx s.insts ty kind userName
  modify fun s => { s with unknowns := s.unknowns.push mv.mvarId! }
  return mv

/-- A new pending pure goal (residual unless something closes it). -/
public def newPure (ty : Expr) : GrindContextM Expr := do
  -- synthetic opaque: never assigned by unification, and kept (delayed) when the root wraps
  -- opened binders around it, so residual goals survive as goals
  let g ← newUnknown ty (kind := .syntheticOpaque)
  modify fun s => { s with pures := s.pures.push g.mvarId! }
  return g

public def isUnknown (e : Expr) : GrindContextM Bool := do
  let .mvar id := e | return false
  return (← get).unknowns.contains id && !(← id.isAssigned)

/-- Replace metavariables in `e` according to `m`. -/
public def substMVars (m : Std.HashMap MVarId Expr) (e : Expr) : MetaM Expr := do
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
private def extendUnknowns : GrindContextM Unit := do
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
private def isDataTy (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isAppOf ``List

/-- Does `e` contain a list update/constructor expression whose internalisation would link opaque
buffer variables (`pk_h : pk = L`) into update trees (§13)? -/
public def isDataUpdateExpr (e : Expr) : Bool :=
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
private def skipDataEq (α lhs rhs : Expr) : MetaM Bool := do
  if !(← isDataTy α) then return false
  return isDataUpdateExpr lhs || isDataUpdateExpr rhs

/-- Is `ty` a heap fact `P m` (kept out of the E-graph)? -/
public def isHeapFact (ty : Expr) : MetaM Bool := do
  unless ty.isApp do return false
  if ty.isAppOfArity ``Eq 3 then return false
  isMemTy (← inferType ty.appArg!)

/-- Pure (non-spatial) hypotheses only enter the E-graph. -/
public def isSpatialHyp (ty : Expr) : MetaM Bool := do
  if ty.isAppOf ``LeanQbe.T.FC.contains then return true
  isHeapFact ty

private def mentionsMemOrWp (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``Std.ExtHashMap ||
    sub.isConstOf `LeanQbe.T.Mem ||
    sub.isConstOf `Kraken.Mem ||
    sub.isConstOf `LeanQbe.T.wp ||
    sub.isConstOf `LeanQbe.T.Func.wp ||
    sub.isConstOf `LeanQbe.T.Post ||
    sub.isConstOf `LeanQbe.T.XPost).isSome

/-- Add the free variables of a pure non-quantified, non-spatial proposition to `uf`. -/
private partial def addPurePropToComps (uf : FVarUnionFind) (prop : Expr) :
    MetaM FVarUnionFind := do
  let prop := prop.consumeMData
  if prop.isAppOfArity ``And 2 then
    let uf ← addPurePropToComps uf (prop.getArg! 0)
    return ← addPurePropToComps uf (prop.getArg! 1)
  if let .forallE _ _ b _ := prop then
    if b.hasLooseBVar 0 then return uf
  if mentionsMemOrWp prop then return uf
  if ← isSpatialHyp prop then return uf
  return uf.unionAll (collectFVars {} prop).fvarIds

private partial def isContOrWpHyp (lctx : LocalContext) (ty : Expr) : Bool :=
  let rec strip : Expr → Expr | .forallE _ _ b _ | .mdata _ b => strip b | e => e
  let fn := (strip ty).getAppFn.consumeMData
  fn.isConstOf `LeanQbe.T.wp || fn.isConstOf `LeanQbe.T.wpRo || fn.isConstOf `LeanQbe.T.wpRoInd ||
  fn.isConstOf `LeanQbe.T.Func.wp || fn.isConstOf `LeanQbe.T.Func.wpRo ||
  fn.isConstOf `LeanQbe.T.Func.wpRoInd || fn.isConstOf `LeanQbe.T.Env.Has ||
  (fn.isFVar && (lctx.find? fn.fvarId!).any fun d =>
    let dt := d.type.cleanupAnnotations
    dt.isAppOf `LeanQbe.T.Cont || dt.isAppOf `LeanQbe.T.Post || dt.isConstOf `LeanQbe.T.XPost)

/-- Seed `FVarUnionFind` from pure declarations and non-data `let` bindings in `lctx`. -/
private def seedCompsFromLCtx (lctx : LocalContext) (uf0 : FVarUnionFind := {}) :
    MetaM FVarUnionFind := do
  let mut uf := uf0
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if ← isProp ty then
      if ← isSpatialHyp ty then continue
      if isContOrWpHyp lctx ty then continue
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then continue
      uf ← addPurePropToComps uf ty
    else if let some v := d.value? then
      if ← isDataTy ty then continue
      if (← isMemTy ty) || (← isHeapPredTy ty) || ty.isForall || mentionsMemOrWp ty then
        continue
      let v ← instantiateMVars v
      unless v.hasExprMVar do
        uf := uf.unionAll (#[d.fvarId] ++ (collectFVars {} v).fvarIds)
  return uf

/-- Ensure `s.comps` has been seeded from `s.lctx` (needed in `sym =>` mode where `internaliseDecls`
never runs). -/
public def ensureCompsSeeded : GrindContextM Unit := do
  if (← get).compsSeeded then return
  let s ← get
  let uf ← withCtx (seedCompsFromLCtx s.lctx s.comps)
  modify fun st => { st with comps := uf, compsSeeded := true }

/-- Add a pure fact to the E-graph (pure facts only; spatial facts never enter it). Update
equations between data (`skipDataEq`) are not facts for it either. -/
public def addFact (prop proof : Expr) : GrindContextM Unit := do
  let s ← get
  if let some (α, lhs, rhs) := prop.eq? then
    if ← withLCtx s.lctx s.insts (skipDataEq α lhs rhs) then return
  let uf ← withLCtx s.lctx s.insts (addPurePropToComps s.comps prop)
  recordAddrStat fun st => { st with addFactResets := st.addFactResets + 1 }
  modify fun s => { s with
    failed := {}, listEqFailed := {}, egEpoch := s.egEpoch + 1,
    comps := uf, addr? := none }
  let s ← get
  let g ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' s.egoal do
    let r ← Meta.Grind.preprocess prop
    let pf ← r.getProof
    Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) prop r.expr pf proof)
  modify fun s => { s with egoal := g }

private def pushBinder (lctx : LocalContext) (b : Binder)
    (checkedLCtx : CheckedLCtx) : GrindContextM Unit := do
  let s ← get
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, binders := s.binders.push b, listEqFailed := {}, checkedLCtx,
    egoal := { s.egoal with mvarId := egMVar.mvarId! },
    egEpoch := s.egEpoch + 1, addr? := none }
  extendUnknowns

/-- Retire a hypothesis from the session's context (mark it `.implDetail`) and give pending
unknowns the updated context. A retired hypothesis has been superseded by a more informative one in
the context. -/
public def retireHyp (h : Expr) : GrindContextM Unit := do
  let .fvar id := h | return
  let s ← get
  unless s.lctx.contains id do return
  let lctx := s.lctx.setKind id .implDetail
  let checkedLCtx := match s.checkedLCtx with
    | .cleanSelf => .cleanSelf
    | .clean lc => .clean (lc.setKind id .implDetail)
    | .dirty => .dirty
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, checkedLCtx, egoal := { s.egoal with mvarId := egMVar.mvarId! },
    egEpoch := s.egEpoch + 1, addr? := none }
  extendUnknowns

/-- Open `h : ∃ x, p x` on the still-unassigned root (rule 2). Returns `(x, hx)`. -/
public def openExists (h : Expr) (origin : MessageData) (name? : Option Name := none) :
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
    let checkedLCtx := match s.checkedLCtx with
      | .cleanSelf => if !α.hasMVar && !hxTy.hasMVar then .cleanSelf else .dirty
      | .clean lc =>
        if !α.hasMVar && !hxTy.hasMVar then
          .clean ((lc.mkLocalDecl xId xName α).mkLocalDecl hxId hxName hxTy)
        else .dirty
      | .dirty => .dirty
    pushBinder lctx (.ex { x, hx, ex := h, origin }) checkedLCtx
    return (x, hx)

public def curSearch : GrindContextM Search := do
  let some c := (← get).cur? | throwError "framecalc: no active search"
  return c

/-- Internalise the pure declarations of `lctx` that are not in `known`, returning the updated
relevance union-find `FVarUnionFind`. -/
private def internaliseDeclsWithComps (lctx known : LocalContext) (uf0 : FVarUnionFind := {}) :
    Meta.Grind.GoalM FVarUnionFind := do
  let mut uf := uf0
  for d in lctx do
    if d.isImplementationDetail then continue
    if known.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if ← isProp ty then
      if ← isSpatialHyp ty then continue
      if isContOrWpHyp lctx ty then continue
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then continue
      uf ← addPurePropToComps uf ty
      -- a proof-valued `let` is a fact like any hypothesis
      let r ← Meta.Grind.preprocess ty
      let pf ← r.getProof
      Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) ty r.expr pf d.toExpr)
    else if let some v := d.value? then
      if ← isDataTy ty then continue
      let v ← instantiateMVars v
      unless v.hasExprMVar do
        unless (← isMemTy ty) || (← isHeapPredTy ty) || ty.isForall || mentionsMemOrWp ty do
          uf := uf.unionAll (#[d.fvarId] ++ (collectFVars {} v).fvarIds)
        -- local definitions: the E-graph learns `x = v`
        try
          let eq ← mkEq d.toExpr v
          let r ← Meta.Grind.preprocess eq
          let pf ← r.getProof
          let prf := mkApp4 (mkConst ``Eq.mp [Level.zero]) eq r.expr pf (← mkEqRefl d.toExpr)
          Meta.Grind.add r.expr prf
        catch _ => pure ()
  return uf

/-- Internalise the pure declarations of `lctx` that are not in `known`: hypotheses as facts,
local definitions as `x = v`. -/
public def internaliseDecls (lctx known : LocalContext) : Meta.Grind.GoalM Unit := do
  discard <| internaliseDeclsWithComps lctx known {}

/-- Internalise any pending pure declarations from the initial context into `egoal` once. -/
public def ensureInternalised : GrindContextM Unit := do
  let some (pendLctx, _pendInsts, known) := (← get).pendingDecls? | return
  modify fun s => { s with pendingDecls? := none, failed := {}, listEqFailed := {} }
  let s ← get
  let (uf, g) ← withTraceNode `framecalc.ctx (fun _ => return m!"internalise context") do
    Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run s.egoal <|
      withLCtx s.lctx s.insts (internaliseDeclsWithComps pendLctx known s.comps)
  modify fun s => { s with egoal := g, comps := uf, compsSeeded := true, addr? := none }

/-- Add a local definition `n : ty := val` to the shared context (a `let` in the root proof). The
E-graph learns `n = val` (or the fact itself, for a pure proposition) unless `implDetail := true`.
When `implDetail := true`, the declaration is marked `.implDetail` so user-visible goal contexts
and `rename_i` counts are unaffected while the final proof term shares `val` via `Expr.letE`. -/
public def addLet (n : Name) (ty val : Expr) (implDetail : Bool := false) :
    GrindContextM Expr :=
  withTraceNode `framecalc.ctx (fun _ => return m!"addLet: {n}") do
    let ty ← share ty
    let val ← share val
    let id ← mkFreshFVarId
    let x := mkFVar id
    let s ← get
    let mkLc (lc : LocalContext) : LocalContext :=
      let lc' := lc.mkLetDecl id n ty val
      if implDetail then lc'.setKind id .implDetail else lc'
    let checkedLCtx := match s.checkedLCtx with
      | .cleanSelf => if !ty.hasMVar && !val.hasMVar then .cleanSelf else .dirty
      | .clean lc =>
        if !ty.hasMVar && !val.hasMVar then .clean (mkLc lc) else .dirty
      | .dirty => .dirty
    pushBinder (mkLc s.lctx) (.letB x) checkedLCtx
    unless implDetail do
      withCtx do
        if ← isProp ty then
          unless (← isHeapFact ty) || ty.hasExprMVar do
            try addFact ty x catch _ => pure ()
        else unless val.hasExprMVar || (← isDataTy ty) || (← isHeapPredTy ty) do
          try addFact (← mkEq x val) (← mkEqRefl x) catch _ => pure ()
    return x

/-- Add a hidden `.implDetail` local hypothesis `n : ty` closed at session exit by
`wrap (fun x => body)` (and cleared from residual goals if unused). -/
public def addImplWrap (n : Name) (ty : Expr) (wrap : Expr → MetaM Expr) :
    GrindContextM Expr :=
  withTraceNode `framecalc.ctx (fun _ => return m!"addImplWrap: {n}") do
    let n ← if n.hasMacroScopes then pure n else MonadQuotation.addMacroScope n
    let ty ← share ty
    let id ← mkFreshFVarId
    let x := mkFVar id
    let s ← get
    let mkLc (lc : LocalContext) : LocalContext :=
      (lc.mkLocalDecl id n ty).setKind id .implDetail
    let checkedLCtx := match s.checkedLCtx with
      | .cleanSelf => if !ty.hasMVar then .cleanSelf else .dirty
      | .clean lc => if !ty.hasMVar then .clean (mkLc lc) else .dirty
      | .dirty => .dirty
    pushBinder (mkLc s.lctx) (.wrapB x wrap) checkedLCtx
    return x

/-- Add a proof fact `n : ty` with proof `val` as a hypothesis (`have` in the root proof): the
E-graph learns the fact; the proof is never displayed, unfolded or internalised. -/
public def addHave (n : Name) (ty val : Expr) : GrindContextM Expr :=
  withTraceNode `framecalc.ctx (fun _ => return m!"addHave: {n}") do
    let n ← if n.hasMacroScopes then pure n else MonadQuotation.addMacroScope n
    let ty ← share ty
    let val ← share val
    let id ← mkFreshFVarId
    let x := mkFVar id
    let s ← get
    let checkedLCtx := match s.checkedLCtx with
      | .cleanSelf => if !ty.hasMVar then .cleanSelf else .dirty
      | .clean lc => if !ty.hasMVar then .clean (lc.mkLocalDecl id n ty) else .dirty
      | .dirty => .dirty
    pushBinder (s.lctx.mkLocalDecl id n ty) (.haveB x val) checkedLCtx
    withCtx do
      unless (← isHeapFact ty) || ty.hasExprMVar do
        try addFact ty x catch _ => pure ()
    return x

/-! ### Choice points (rule 5) -/

/-- Restore `(s0, b0)`, preserving solver `memo` and `failed` when neither `egoal` nor `lctx`
changed since `s0`. If lazy context internalisation ran inside the rolled-back branch, re-run
`ensureInternalised` at `s0` so subsequent sibling branches do not repeat it. -/
public def rollbackTo (s0 : FrameState) (b0 : Lean.Elab.Tactic.Grind.SavedState) :
    GrindContextM Unit := do
  let cur ← get
  let triggeredInit := s0.pendingDecls?.isSome && cur.pendingDecls?.isNone
  (restoreState b0 : GrindTacticM Unit)
  if cur.egEpoch == s0.egEpoch && cur.lctx.decls.size == s0.lctx.decls.size then
    set { s0 with
      memo := cur.memo, failed := cur.failed, listEqFailed := cur.listEqFailed,
      addr? := cur.addr?, comps := cur.comps, compsSeeded := cur.compsSeeded,
      addrStats := cur.addrStats }
  else
    set { s0 with addrStats := cur.addrStats }
  if triggeredInit then
    ensureInternalised

/-- Run `k`; on `none` or an exception, restore the monad state. -/
public def commitWhenSomeF? {α} (k : GrindContextM (Option α)) : GrindContextM (Option α) := do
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

public def choice {α} (k : GrindContextM α) : GrindContextM (Except Exception α) := do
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
public def egraphEq? (a b : Expr) : GrindContextM (Option Expr) := do
  if let some h ← egraphEqRaw? a b then return some h
  if (← get).pendingDecls?.isSome then
    ensureInternalised
    return ← egraphEqRaw? a b
  return none

/-- Evaluate a `Nat`-typed expression `e` against the session's E-graph (read-only). -/
public def evalNatViaEGraph? (e : Expr) : GrindContextM (Option (Nat × Option Expr)) := do
  if let some r ← FastProp.evalNatViaEGraph? (← get).egoal e then
    return some r
  if (← get).pendingDecls?.isSome then
    ensureInternalised
    return ← FastProp.evalNatViaEGraph? (← get).egoal e
  return none

/-- True for non-dependent user record structures (excluding primitive/container wrappers, classes,
zero-field structures, and dependent structures whose constructors cannot use `mkCongr`). -/
public def isRecordStruct (env : Environment) (sName : Name) : Bool :=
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

/-- View a kernel projection `.proj sName idx t` or projection-function application
`S.f p... t` on a non-dependent record struct (`isRecordStruct`). Returns
`(sName, projIdx, target, mkProj)`. -/
public def recordProjView? (env : Environment) (e : Expr) :
    Option (Name × Nat × Expr × (Expr → Expr)) :=
  match e with
  | .proj sName idx t =>
    if isRecordStruct env sName then some (sName, idx, t, fun t' => .proj sName idx t')
    else none
  | _ =>
    match e.getAppFn with
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some info =>
        match env.find? info.ctorName with
        | some (.ctorInfo ci) =>
          let sName := ci.induct
          if e.getAppNumArgs == info.numParams + 1 && isRecordStruct env sName then
            let fn := e.appFn!
            some (sName, info.i, e.appArg!, fun t' => mkApp fn t')
          else none
        | _ => none
      | none => none
    | _ => none

/-- True if `a` and `b` project the same chain of record-struct field indices from syntactically
identical base targets (differing at most between raw `.proj` and projection-function `S.f`). -/
private partial def sameRecordProj (env : Environment) (a b : Expr) : Bool :=
  match recordProjView? env a, recordProjView? env b with
  | some (s1, i1, t1, _), some (s2, i2, t2, _) =>
    s1 == s2 && i1 == i2 && (t1 == t2 || sameRecordProj env t1 t2)
  | _, _ => false

/-- Replace raw kernel projections `.proj S idx x` on monomorphic 0-param record structs with the
corresponding projection-function application `projFn x` (resolved via `getProjFnForField?` so
`private` fields use their real constant name, and leaving `.proj` unchanged when universe-
polymorphic or unexported). -/
private partial def foldRecordProjs (env : Environment) (e : Expr) : Expr :=
  e.replace fun sub =>
    match sub with
    | .proj sName idx x =>
      if isRecordStruct env sName then
        let ctor := getStructureCtor env sName
        if ctor.numParams == 0 && ctor.levelParams.isEmpty then
          let flds := getStructureFields env sName
          if h : idx < flds.size then
            match getProjFnForField? env sName flds[idx] with
            | some projFn =>
              if env.contains projFn then
                some (mkApp (mkConst projFn) (foldRecordProjs env x))
              else none
            | none => none
          else none
        else none
      else none
    | _ => none

/-- Build a proof of `mkProj a = mkProj b` from `h : a = b` with exact syntactic endpoints
(no beta redexes, works uniformly for both `.proj` and projection-function applications). -/
private def mkProjCongr (mkProj : Expr → Expr) (a b h : Expr) : MetaM Expr := do
  let aTy ← inferType a
  let pa := mkProj a
  let pTy ← inferType pa
  let uA ← getLevel aTy
  let uP ← getLevel pTy
  let motive := mkLambda `x .default aTy (mkApp3 (mkConst ``Eq [uP]) pTy pa (mkProj (mkBVar 0)))
  let refl := mkApp2 (mkConst ``Eq.refl [uP]) pTy pa
  return mkApp6 (mkConst ``Eq.ndrec [Level.zero, uA]) aTy a motive refl b h

/-- Perform one depth-1 proof-producing reduction step `mkProj t = val` without ever running
`isDefEq` on `t`'s value arguments (e.g. `sPrev` or `h + 768#64`) in either Meta or the kernel. -/
private def reduceRecordProjStep? (sName : Name) (projIdx : Nat) (mkProj : Expr → Expr)
    (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let fn := t.getAppFn
  let .const fnName _ := fn | return none
  let args := t.getAppArgs
  if let some (.ctorInfo ci) := env.find? fnName then
    if ci.induct == sName && args.size == ci.numParams + ci.numFields &&
        projIdx < ci.numFields then
      let fi := ci.numParams + projIdx
      let fv := args[fi]!
      let fTy ← inferType fv
      -- Abstract `fv` to an opaque bound variable so RHS never shares head `mkProj` (avoiding
      -- structural congruence `S.mk ... =?= s` and sibling `BitVec.add` unfolding in the kernel).
      let pf ← withLocalDeclD `vVar fTy fun vVar => do
        let tAbs := mkAppN fn (args.set! fi vVar)
        let stepEq ← mkEq (mkProj tAbs) vVar
        let stepTy ← mkForallFVars #[vVar] stepEq
        let stepPf ← mkLambdaFVars #[vVar] (← mkEqRefl vVar)
        return mkApp (mkLambda `step .default stepTy (mkApp (mkBVar 0) fv)) stepPf
      return some (fv, pf)
    return none
  let rec abstractArgs (i : Nat) (fnTy : Expr) (mixed absVars absArgs : Array Expr) :
      MetaM (Option (Expr × Expr)) := do
    if h : i < args.size then
      let .forallE n dom body _ ← whnfR fnTy | return none
      let arg := args[i]
      if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) then
        withLocalDeclD n dom fun v =>
          abstractArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
      else
        abstractArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
    else
      let tAbs := mkAppN fn mixed
      let mut cur := tAbs
      let mut rhsAbs? : Option Expr := none
      for _ in [:8] do
        if let .const cName _ := cur.getAppFn then
          if let some (.ctorInfo ci) := env.find? cName then
            let cArgs := cur.getAppArgs
            if ci.induct == sName && cArgs.size == ci.numParams + ci.numFields &&
                projIdx < ci.numFields then
              rhsAbs? := some cArgs[ci.numParams + projIdx]!
            break
        match ← withDefault (unfoldDefinition? cur) with
        | some cur' => cur := cur'.headBeta
        | none => break
      let some rhsAbs0 := rhsAbs? | return none
      let ctor := getStructureCtor env sName
      let rhsAbs1 ← match rhsAbs0 with
        | .proj pName pIdx x =>
          if pName == sName && pIdx == projIdx then
            if ctor.numParams == 0 && ctor.levelParams.isEmpty then
              pure (mkProj x)
            else if ← withNewMCtxDepth (isDefEq (← inferType x) (← inferType tAbs)) then
              pure (mkProj x)
            else
              pure rhsAbs0
          else pure rhsAbs0
        | _ => pure rhsAbs0
      let rhsAbs := foldRecordProjs env rhsAbs1
      let stepEq ← mkEq (mkProj tAbs) rhsAbs
      let stepTy ← mkForallFVars absVars stepEq
      let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
      let pf := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
      let val := rhsAbs.replaceFVars absVars absArgs
      return some (val, pf)
  abstractArgs 0 (← inferType fn) #[] #[] #[]

/-- Proof-producing reduction of struct projection chains over setters/constructors (e.g.
`(S.set_f s v).g ↦ s.g` or `((Outer.set_b_q s v).b).q ↦ v`). Returns `(val', eqPf)` where
`eqPf : e = val'` is a chain of O(depth) depth-1 kernel proofs that abstract setter arguments,
never invoking `isDefEq` on sibling field values (such as `h + 768#64` or `1#64 <<< 28`). Only
reduces projections on record structs (`isRecordStruct`), never `BitVec`/`Fin`/`Subtype`. -/
public partial def reduceRecordProjChainProof? (e : Expr) (fuel : Nat := 512)
    (unfoldLets : Bool := false) (unfoldAfterStep : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let env ← getEnv
  let some (sName, projIdx, target, mkProj) := recordProjView? env e | return none
  let (t, hTarget?) ←
    match ← reduceRecordProjChainProof? target (fuel - 1) unfoldLets unfoldAfterStep with
    | some (t', ht) => pure (t', some (← mkProjCongr mkProj target t' ht))
    | none => pure (target, none)
  if t.isMVar then
    return hTarget?.map fun h => (mkProj t, h)
  let tStep ← if unfoldLets && t.isFVar then
      let mut cur := t
      for _ in [:8] do
        let .fvar id := cur | break
        let some val ← id.getValue? | break
        cur := val
      pure cur
    else pure t
  if tStep.isFVar || tStep.isMVar then
    return hTarget?.map fun h => (mkProj t, h)
  match ← reduceRecordProjStep? sName projIdx mkProj tStep with
  | some (val1, hStep0) =>
    let hStep ← if tStep == t then pure hStep0
      else mkExpectedTypeHint hStep0 (← mkEq (mkProj t) val1)
    let h1 ← match hTarget? with
      | some ht => mkEqTrans ht hStep
      | none => pure hStep
    let unfNext := unfoldLets || unfoldAfterStep
    match ← reduceRecordProjChainProof? val1 (fuel - 1) unfNext unfoldAfterStep with
    | some (val2, h2) => return some (val2, ← mkEqTrans h1 h2)
    | none => return some (val1, h1)
  | none =>
    return hTarget?.map fun h => (mkProj t, h)

/-- Peel `BitVec.ofInt w (Int.ofBytes (Int.toBytes k (BitVec.toInt w x)))` (when `w = 8 * k`)
via `BitVec.ofInt_ofBytes_toBytes`, then reduce any record projection chain on `x`. Handles both
direct record projections and `cell*_of_bytes`-decoded record slices in O(depth) without calling
Grind or running `isDefEq` on sibling fields. -/
private def reduceRecordProjOrDecodeProof? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``BitVec.ofInt 2 then
    if let some w := (e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit? then
      let arg := e.getArg! 1
      if arg.isAppOfArity ``Int.ofBytes 1 then
        let bs := arg.appArg!
        if bs.isAppOfArity ``Int.toBytes 2 then
          if let some k := (bs.getArg! 0).nat? <|> (bs.getArg! 0).rawNatLit? then
            if w == 8 * k then
              let vInt := bs.getArg! 1
              if vInt.isAppOfArity ``BitVec.toInt 2 &&
                  ((vInt.getArg! 0).nat? <|> (vInt.getArg! 0).rawNatLit?) == some w then
                let x := vInt.getArg! 1
                let wLit := e.getArg! 0
                let kLit := bs.getArg! 0
                let hDec := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
                  wLit kLit (← mkEqRefl wLit) x
                match ← reduceRecordProjChainProof? x (unfoldLets := true) with
                | some (x', hx) => return some (x', ← mkEqTrans hDec hx)
                | none => return some (x, hDec)
  reduceRecordProjChainProof? e (unfoldLets := true)

/-! ## Record View Preservation (`R2`) & View-Equality Congruence -/

private def isRecordViewFn? (env : Environment) (fnName : Name) : MetaM Bool := do
  unless ← isReducible fnName do return false
  let some (.defnInfo di) := env.find? fnName | return false
  let .lam _ dom body _ := di.value | return false
  let some sName := dom.getAppFn.constName? | return false
  unless isRecordStruct env sName do return false
  let some (.ctorInfo ci) := body.getAppFn.constName?.bind env.find? | return false
  return isRecordStruct env ci.induct

private def isCtorVal (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ => match env.find? nm with | some (.ctorInfo _) => true | _ => false
  | _ => false

private partial def findUpdateBase? (env : Environment) (sName : Name) (t : Expr)
    (letFuel : Nat := 8) : MetaM (Option (Expr × Expr)) := do
  if let .letE _ _ val body _ := t then
    if letFuel == 0 then return none
    return ← findUpdateBase? env sName (body.instantiate1 val) (letFuel - 1)
  if t.isFVar then
    if letFuel == 0 then return none
    let some val ← t.fvarId!.getValue? | return none
    return ← findUpdateBase? env sName val (letFuel - 1)
  let fn := t.getAppFn
  let .const fnName _ := fn | return none
  let args := t.getAppArgs
  if let some (.ctorInfo ci) := env.find? fnName then
    if ci.induct == sName && args.size == ci.numParams + ci.numFields then
      for j in [:ci.numFields] do
        if let some (pS, pIdx, base, _) := recordProjView? env args[ci.numParams + j]! then
          if pS == sName && pIdx == j then
            return some (t, base)
    return none
  for arg in args do
    let argTy ← whnfR (← inferType arg)
    if argTy.getAppFn.constName? == some sName then
      return some (t, arg)
  return none

private def unfoldToRecordCtor? (env : Environment) (sName : Name) (cur0 : Expr)
    (steps : Nat := 8) : MetaM (Option (Array Expr × ConstructorVal)) := do
  let mut cur := cur0
  for _ in [:steps] do
    if let .const cName _ := cur.getAppFn then
      if let some (.ctorInfo ci) := env.find? cName then
        let cArgs := cur.getAppArgs
        if ci.induct == sName && cArgs.size == ci.numParams + ci.numFields then
          return some (cArgs, ci)
        return none
    match ← withDefault (unfoldDefinition? cur) with
    | some cur' => cur := cur'.headBeta
    | none => return none
  return none

private def checkViewPreserved? (viewAppFn : Expr) (sName : Name)
    (origT tUnfolded base : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let sTy ← inferType base
  let fn := tUnfolded.getAppFn
  let args := tUnfolded.getAppArgs
  withLocalDeclD `sVar sTy fun sVar => do
    let rec abstractSetterArgs (i : Nat) (fnTy : Expr) (mixed absVars absArgs : Array Expr) :
        MetaM (Option (Expr × Expr)) := do
      if h : i < args.size then
        let .forallE n dom body _ ← whnfR fnTy | return none
        let arg := args[i]
        if arg == base then
          abstractSetterArgs (i + 1) (body.instantiate1 sVar) (mixed.push sVar) absVars absArgs
        else if let some (pS, _, pBase, mkP) := recordProjView? env arg then
          if pS == sName && pBase == base then
            let argAbs := mkP sVar
            abstractSetterArgs (i + 1) (body.instantiate1 argAbs)
              (mixed.push argAbs) absVars absArgs
          else if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
              !isCtorVal env arg then
            withLocalDeclD n dom fun v =>
              abstractSetterArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
          else
            abstractSetterArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
        else if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
            !isCtorVal env arg then
          withLocalDeclD n dom fun v =>
            abstractSetterArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
        else
          abstractSetterArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
      else
        let tAbs := mkAppN fn mixed
        let some _ ← unfoldToRecordCtor? env sName tAbs | return none
        let lhsAbs := mkApp viewAppFn tAbs
        let rhsAbs := mkApp viewAppFn sVar
        let some lhsUnf ← withDefault (unfoldDefinition? lhsAbs) | return none
        let some rhsUnf ← withDefault (unfoldDefinition? rhsAbs) | return none
        let lhsUnf := lhsUnf.headBeta
        let rhsUnf := rhsUnf.headBeta
        let lFn := lhsUnf.getAppFn
        let rFn := rhsUnf.getAppFn
        unless lFn == rFn do return none
        let lArgs := lhsUnf.getAppArgs
        let rArgs := rhsUnf.getAppArgs
        unless lArgs.size == rArgs.size do return none
        for j in [:lArgs.size] do
          let la := lArgs[j]!
          let ra := rArgs[j]!
          if la == ra then continue
          let la' := match ← reduceRecordProjChainProof? la (unfoldLets := true) with
            | some (x, _) => x | none => la
          let ra' := match ← reduceRecordProjChainProof? ra (unfoldLets := true) with
            | some (x, _) => x | none => ra
          unless sameRecordProj env la' ra' do return none
        let stepEq ← mkEq lhsAbs rhsAbs
        let stepTy ← mkForallFVars absVars stepEq
        let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
        let pf0 := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
        let res := mkApp viewAppFn base
        let pf ← if origT == tUnfolded then pure pf0
          else mkExpectedTypeHint pf0 (← mkEq (mkApp viewAppFn origT) res)
        return some (res, pf)
    abstractSetterArgs 0 (← inferType fn) #[] #[sVar] #[base]

/-- Reduce a chain of view-preserving record updates inside `π t`:
`π ((h.set_f v1).set_g v2) ↦ π h`. -/
private partial def reduceDirectViewChain? (e : Expr) (fuel : Nat := 16) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 || !e.isApp then return none
  let env ← getEnv
  let some fnName := e.getAppFn.constName? | return none
  unless ← isRecordViewFn? env fnName do return none
  let t := e.appArg!
  let tTy ← whnfR (← inferType t)
  let some sName := tTy.getAppFn.constName? | return none
  unless isRecordStruct env sName do return none
  let some (tUnf, base) ← findUpdateBase? env sName t | return none
  let some (res, pf1) ← checkViewPreserved? e.appFn! sName t tUnf base | return none
  match ← reduceDirectViewChain? res (fuel - 1) with
  | some (res2, pf2) => return some (res2, ← mkEqTrans pf1 pf2)
  | none => return some (res, pf1)

private partial def recordProjPath? (env : Environment) (e : Expr) :
    Option (Name × List (Name × Nat) × Expr × (Expr → Expr)) :=
  match recordProjView? env e with
  | none => none
  | some (sName, idx, t, mkOuter) =>
    match recordProjPath? env t with
    | some (rootS, path, base, mkInner) =>
      some (rootS, path ++ [(sName, idx)], base, fun x => mkOuter (mkInner x))
    | none =>
      some (sName, [(sName, idx)], t, mkOuter)

private structure ViewEdge where
  viewFn  : Name
  viewApp : Expr
  lhs     : Expr
  rhs     : Expr
  pf      : Expr

private inductive ProjStepProof where
  | direct (pf : Expr)
  | ctorField (vTy : Expr) (vStruct : Name) (vIdx : Nat) (eqPf : Expr)
  | viewField (viewApp : Expr) (vStruct : Name) (vIdx : Nat) (eqPf : Expr)

private structure DirectProjEdge where
  path : List (Name × Nat)
  lhs  : Expr
  rhs  : Expr
  hl?  : Option Expr := none
  hr?  : Option Expr := none
  step : ProjStepProof

private def unfoldEqAlias? (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Eq 3 then return e
  let some fnName := e.getAppFn.constName? | return e
  if (← getEnv).find? fnName |>.any (·.hasValue) then
    if let some unf ← withDefault (unfoldDefinition? e) then
      let unf := unf.headBeta
      if unf.isAppOfArity ``Eq 3 then return unf
  return e

private def mkProjEdgeEqPf (sTy : Expr) (mkPath : Expr → Expr) (e : DirectProjEdge)
    (rev : Bool) : MetaM Expr := do
  let midPf ← match e.step with
    | .direct pf => pure pf
    | .ctorField vTy vStruct vIdx eqPf =>
      let projLam := Expr.lam `v vTy (Expr.proj vStruct vIdx (.bvar 0)) .default
      mkCongrArg projLam eqPf
    | .viewField viewApp vStruct vIdx eqPf =>
      withLocalDeclD `x1 sTy fun x1 =>
        withLocalDeclD `x2 sTy fun x2 => do
          let vTy ← inferType (mkApp viewApp x1)
          let vEqTy ← mkEq (mkApp viewApp x1) (mkApp viewApp x2)
          withLocalDeclD `hv vEqTy fun hv => do
            let projLam := Expr.lam `v vTy (Expr.proj vStruct vIdx (.bvar 0)) .default
            let bodyPf ← mkCongrArg projLam hv
            let bodyEq ← mkEq (mkPath x1) (mkPath x2)
            let bodyPf' ← mkExpectedTypeHint bodyPf bodyEq
            let lam ← mkLambdaFVars #[x1, x2, hv] bodyPf'
            return mkApp3 lam e.lhs e.rhs eqPf
  let fwdPf ← pGet (← pTrans (← pSymm e.hl?) (← pTrans (some midPf) e.hr?)) (mkPath e.lhs)
  let fwdPf ← mkExpectedTypeHint fwdPf (← mkEq (mkPath e.lhs) (mkPath e.rhs))
  if rev then mkEqSymm fwdPf else pure fwdPf

/-- Collect view-equality edges `π lhs = π rhs` and unified projection-equality edges
(from direct field equations, `CfgEq`/`ViewEq` aliases, unfolded view-constructor equations,
and `Prop`-structure frame hypotheses) for `outerStruct`. -/
private partial def collectViewEdges (outerStruct : Name) :
    GrindContextM (Array ViewEdge × Array DirectProjEdge) := withCtx do
  let env ← getEnv
  let lctx ← getLCtx
  let addReducedProjPair (lRaw rRaw : Expr) (step : ProjStepProof)
      (pEdges : Array DirectProjEdge) : MetaM (Array DirectProjEdge) := do
    let (lp, hlp?) ← match ← reduceRecordProjChainProof? lRaw (unfoldLets := true) with
      | some (x, h) => pure (x, some h) | none => pure (lRaw, none)
    let (rp, hrp?) ← match ← reduceRecordProjChainProof? rRaw (unfoldLets := true) with
      | some (x, h) => pure (x, some h) | none => pure (rRaw, none)
    if let (some (sA, pathA, baseA, _), some (sB, pathB, baseB, _)) :=
        (recordProjPath? env lp, recordProjPath? env rp) then
      if sA == outerStruct && sB == outerStruct && pathA == pathB && baseA != baseB then
        return pEdges.push
          { path := pathA, lhs := baseA, rhs := baseB, hl? := hlp?, hr? := hrp?, step }
    return pEdges
  let pushEq (ty proof : Expr) (edges : Array ViewEdge × Array DirectProjEdge) :
      MetaM (Array ViewEdge × Array DirectProjEdge) := do
    let tyW ← unfoldEqAlias? ty
    let some (eqTy, l0, r0) := tyW.eq? | return edges
    let mut (vEdges, pEdges) := edges
    let (lv, hlv?) ← match ← reduceDirectViewChain? l0 with
      | some (x, h) => pure (x, some h) | none => pure (l0, none)
    let (rv, hrv?) ← match ← reduceDirectViewChain? r0 with
      | some (x, h) => pure (x, some h) | none => pure (r0, none)
    if lv.isApp && rv.isApp && lv.appFn! == rv.appFn! then
      if let some vn := lv.getAppFn.constName? then
        if ← isRecordViewFn? env vn then
          let sTy ← whnfR (← inferType lv.appArg!)
          if sTy.getAppFn.constName? == some outerStruct then
            let pf ← pGet (← pTrans (← pSymm hlv?) (← pTrans (some proof) hrv?)) lv
            let lhsB := lv.appArg!
            let rhsB := rv.appArg!
            vEdges := vEdges.push
              { viewFn := vn, viewApp := lv.appFn!, lhs := lhsB, rhs := rhsB, pf }
            if lhsB != rhsB then
              if let some unf ← withDefault (unfoldDefinition? lv) then
                let unf := unf.headBeta
                if let some (.ctorInfo ci) := unf.getAppFn.constName?.bind env.find? then
                  let args := unf.getAppArgs
                  for j in [:ci.numFields] do
                    let fj := args[ci.numParams + j]!
                    if let some (pS, pathF, _, _) := recordProjPath? env fj then
                      if pS == outerStruct then
                        pEdges := pEdges.push {
                          path := pathF, lhs := lhsB, rhs := rhsB,
                          step := .viewField lv.appFn! ci.induct j pf }
            return (vEdges, pEdges)
    if let some (.ctorInfo ci) := l0.getAppFn.constName?.bind env.find? then
      if isStructure env ci.induct && !isClass env ci.induct &&
          r0.isAppOfArity ci.name (ci.numParams + ci.numFields) &&
          l0.getAppNumArgs == ci.numParams + ci.numFields then
        let lArgs := l0.getAppArgs
        let rArgs := r0.getAppArgs
        for j in [:ci.numFields] do
          pEdges ← addReducedProjPair lArgs[ci.numParams + j]! rArgs[ci.numParams + j]!
            (.ctorField eqTy ci.induct j proof) pEdges
        return (vEdges, pEdges)
    pEdges ← addReducedProjPair l0 r0 (.direct proof) pEdges
    return (vEdges, pEdges)
  let rec collectHyp (ty proof : Expr) (depth : Nat)
      (edges : Array ViewEdge × Array DirectProjEdge) :
      MetaM (Array ViewEdge × Array DirectProjEdge) := do
    if ty.isAppOfArity ``Eq 3 then
      return ← pushEq ty proof edges
    if depth > 0 then
      if let .const sName _ := ty.getAppFn then
        if isStructure env sName && !isClass env sName then
          let ctor := getStructureCtor env sName
          if ctor.numFields ≤ 16 && (ty.getAppArgs.any (·.isFVar)) then
            let mut acc := edges
            for j in [:ctor.numFields] do
              let projPf := Expr.proj sName j proof
              let projTy ← instantiateMVars (← inferType projPf)
              if ← isProp projTy then
                acc ← collectHyp projTy projPf (depth - 1) acc
            return acc
    pushEq ty proof edges
  let mut edges : Array ViewEdge × Array DirectProjEdge := (#[], #[])
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if mentionsMemOrWp ty then continue
    unless ← isProp ty do continue
    edges ← collectHyp ty d.toExpr 2 edges
  return edges

/-- Find a proof of `π baseA = π baseB` by BFS over collected view-equality edges. -/
private def findViewEqBfs? (viewFn : Name) (edges : Array ViewEdge) (baseA baseB : Expr) :
    MetaM (Option Expr) := do
  if baseA == baseB then return none
  let mut visited : Array Expr := #[baseA]
  let mut queue : Array (Expr × Option Expr) := #[(baseA, none)]
  let mut head := 0
  while head < queue.size do
    let (cur, pf?) := queue[head]!
    head := head + 1
    for e in edges do
      if e.viewFn != viewFn then continue
      if e.lhs == cur then
        let stepPf ← pGet (← pTrans pf? (some e.pf)) (mkApp e.viewApp baseA)
        if e.rhs == baseB then return some stepPf
        unless visited.contains e.rhs do
          visited := visited.push e.rhs
          queue := queue.push (e.rhs, some stepPf)
      else if e.rhs == cur then
        let sym ← mkEqSymm e.pf
        let stepPf ← pGet (← pTrans pf? (some sym)) (mkApp e.viewApp baseA)
        if e.lhs == baseB then return some stepPf
        unless visited.contains e.lhs do
          visited := visited.push e.lhs
          queue := queue.push (e.lhs, some stepPf)
  return none

/-- Find a proof of `mkPath baseA = mkPath baseB` by BFS over unified projection edges, building
proofs lazily only along the winning path. -/
private def findProjEqBfs? (sTy : Expr) (path : List (Name × Nat)) (mkPath : Expr → Expr)
    (edges : Array DirectProjEdge) (baseA baseB : Expr) : MetaM (Option Expr) := do
  if baseA == baseB then return none
  let mut visited : Array Expr := #[baseA]
  let mut queue : Array (Expr × Array (DirectProjEdge × Bool)) := #[(baseA, #[])]
  let mut head := 0
  let mut winChain? : Option (Array (DirectProjEdge × Bool)) := none
  while head < queue.size && winChain?.isNone do
    let (cur, chain) := queue[head]!
    head := head + 1
    for e in edges do
      if e.path != path then continue
      if e.lhs == cur then
        let nextChain := chain.push (e, false)
        if e.rhs == baseB then winChain? := some nextChain; break
        unless visited.contains e.rhs do
          visited := visited.push e.rhs
          queue := queue.push (e.rhs, nextChain)
      else if e.rhs == cur then
        let nextChain := chain.push (e, true)
        if e.lhs == baseB then winChain? := some nextChain; break
        unless visited.contains e.lhs do
          visited := visited.push e.lhs
          queue := queue.push (e.lhs, nextChain)
  let some winChain := winChain? | return none
  let mut pf? : Option Expr := none
  for (e, rev) in winChain do
    let stepPf ← mkProjEdgeEqPf sTy mkPath e rev
    pf? ← pTrans pf? (some stepPf)
  return some (← pGet pf? (mkPath baseA))

/-- Prove `π a = π b` when `π` is a record view and `a`, `b` are connected by local view
equalities or view-preserving record updates. -/
private def proveViewAppEq? (a b : Expr) : GrindContextM (Option Expr) := withCtx do
  let env ← getEnv
  let (a', ha?) ← match ← reduceDirectViewChain? a with
    | some (x, h) => pure (x, some h) | none => pure (a, none)
  let (b', hb?) ← match ← reduceDirectViewChain? b with
    | some (x, h) => pure (x, some h) | none => pure (b, none)
  if a' == b' then
    return some (← pGet (← pTrans ha? (← pSymm hb?)) a)
  unless a'.isApp && b'.isApp && a'.appFn! == b'.appFn! do return none
  let some vn := a'.getAppFn.constName? | return none
  unless ← isRecordViewFn? env vn do return none
  let sTy ← whnfR (← inferType a'.appArg!)
  let some sName := sTy.getAppFn.constName? | return none
  let (edges, _) ← collectViewEdges sName
  let some hView ← findViewEqBfs? vn edges a'.appArg! b'.appArg! | return none
  return some (← pGet (← pTrans ha? (← pTrans (some hView) (← pSymm hb?))) a)

/-- Prove `a = b` when `a` and `b` project the same path from two `outerStruct` values connected
by a local view equality (`h.CfgEq h'` or unfolded `CfgEq`) or direct projection equality
(`RestoreBumpHdrFrame`) in O(1). -/
private def proveProjViaViewEq? (a b : Expr) : GrindContextM (Option Expr) := withCtx do
  let env ← getEnv
  let some (sA, pathA, baseA, mkPath) := recordProjPath? env a | return none
  let some (sB, pathB, baseB, _) := recordProjPath? env b | return none
  unless sA == sB && pathA == pathB && baseA != baseB do return none
  let (edges, projEdges) ← collectViewEdges sA
  let sTy ← inferType baseA
  if !projEdges.isEmpty then
    if let some pf ← findProjEqBfs? sTy pathA mkPath projEdges baseA baseB then
      return some (← mkExpectedTypeHint pf (← mkEq a b))
  if edges.isEmpty then return none
  let mut seenViews : Array Name := #[]
  for e in edges do
    if seenViews.contains e.viewFn then continue
    seenViews := seenViews.push e.viewFn
    let fieldIdx? ← withLocalDeclD `x sTy fun x => do
      let some unf ← withDefault (unfoldDefinition? (mkApp e.viewApp x)) | return none
      let unf := unf.headBeta
      let some (.ctorInfo ci) := unf.getAppFn.constName?.bind env.find? | return none
      let args := unf.getAppArgs
      let targetP := mkPath x
      for j in [:ci.numFields] do
        let fj := args[ci.numParams + j]!
        if sameRecordProj env fj targetP then
          return some (ci.induct, j)
      return none
    let some (vStruct, vIdx) := fieldIdx? | continue
    let some hView ← findViewEqBfs? e.viewFn edges baseA baseB | continue
    let pf ← withLocalDeclD `x1 sTy fun x1 =>
      withLocalDeclD `x2 sTy fun x2 => do
        let vTy ← inferType (mkApp e.viewApp x1)
        let vEqTy ← mkEq (mkApp e.viewApp x1) (mkApp e.viewApp x2)
        withLocalDeclD `hv vEqTy fun hv => do
          let projLam := Expr.lam `v vTy (Expr.proj vStruct vIdx (.bvar 0)) .default
          let bodyPf ← mkCongrArg projLam hv
          let bodyEq ← mkEq (mkPath x1) (mkPath x2)
          let bodyPf' ← mkExpectedTypeHint bodyPf bodyEq
          let lam ← mkLambdaFVars #[x1, x2, hv] bodyPf'
          return mkApp3 lam baseA baseB hView
    return some (← mkExpectedTypeHint pf (← mkEq a b))
  return none

/-- Bounded Grind config for address-equality and offset-bound queries (no E-matching or splits). -/
public def addrGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    hom := true
    ematch := 0
    branches := 0
    splits := 0
    splitIte := false
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

/-- Prove a pure proposition by contradiction on a copy of the E-graph with Grind's search
(normaliser, `[grind hom]` rules, ring, CutSat, case splits) and E-matching off. -/
public def solverProve? (prop : Expr) (mode : SolverMode := .general) :
    GrindContextM (Option Expr) := do
  let prop ← instantiateMVars prop
  let cacheable := !prop.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[prop]? then
      recordAddrStat fun st => { st with memoHits := st.memoHits + 1 }
      trace[framecalc.solver] "memo: {prop}"
      return some pf
    if (← get).failed.contains prop then
      recordAddrStat fun st => { st with failedHits := st.failedHits + 1 }
      trace[framecalc.solver] "memo (failed): {prop}"
      return none
  let propW ← if prop.isAppOfArity ``Eq 3 then pure prop else withCtx do
    let u ← unfoldEqAlias? prop
    if u.isAppOfArity ``Eq 3 then pure u else whnfR prop
  if let some (_, a, b) := propW.eq? then
    let wrapW (pf : Expr) : MetaM Expr :=
      if propW == prop then pure pf else mkExpectedTypeHint pf prop
    if let some pf ← proveViewAppEq? a b then
      let pf ← withCtx do share (← wrapW pf)
      checkPf "reduceView" pf prop
      if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
      return some pf
    let (a'?, b'?) ← withCtx do
      pure (← reduceRecordProjOrDecodeProof? a, ← reduceRecordProjOrDecodeProof? b)
    if a'?.isSome || b'?.isSome then
      let (a', ha?) := match a'? with | some (x, h) => (x, some h) | none => (a, none)
      let (b', hb?) := match b'? with | some (x, h) => (x, some h) | none => (b, none)
      if a' == b' then
        let pf ← withCtx do share (← wrapW (← pGet (← pTrans ha? (← pSymm hb?)) a))
        checkPf "reduceProj" pf prop
        if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
        return some pf
      if sameRecordProj (← getEnv) a' b' then
        let pf ← withCtx do
          let hMid ← mkExpectedTypeHint (← mkEqRefl b') (← mkEq a' b')
          share (← wrapW (← pGet (← pTrans ha? (← pTrans (some hMid) (← pSymm hb?))) a))
        checkPf "reduceProj" pf prop
        if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
        return some pf
      if let some hMid ← proveProjViaViewEq? a' b' then
        let pf ← withCtx do
          share (← wrapW (← pGet (← pTrans ha? (← pTrans (some hMid) (← pSymm hb?))) a))
        checkPf "reduceProjView" pf prop
        if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
        return some pf
      if a' != a || b' != b then
        let prop' ← withCtx (mkEq a' b')
        match ← solverProveNoProj? prop' true with
        | some pf' =>
          let pf ← withCtx do
            share (← wrapW (← pGet (← pTrans ha? (← pTrans (some pf') (← pSymm hb?))) a))
          checkPf "reduceProj" pf prop
          if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
          return some pf
        | none =>
          if cacheable then modify fun s => { s with failed := s.failed.insert prop }
          return none
    else if let some pf ← proveProjViaViewEq? a b then
      let pf ← withCtx do share (← wrapW pf)
      checkPf "reduceProjView" pf prop
      if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
      return some pf
  solverProveNoProj? prop false
where
  solverProveNoProj? (prop : Expr) (checkMemo : Bool) : GrindContextM (Option Expr) := do
    let cacheable := !prop.hasExprMVar
    if checkMemo && cacheable then
      if let some pf := (← get).memo[prop]? then
        recordAddrStat fun st => { st with memoHits := st.memoHits + 1 }
        trace[framecalc.solver] "memo: {prop}"
        return some pf
      if (← get).failed.contains prop then
        recordAddrStat fun st => { st with failedHits := st.failedHits + 1 }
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
      solverProveCore? prop mode
    if cacheable then
      match r with
      | some pf => modify fun s => { s with memo := s.memo.insert prop pf }
      | none => modify fun s => { s with failed := s.failed.insert prop }
    return r
  runCoreConfig (prop : Expr) (mkCfg : Lean.Grind.Config → Lean.Grind.Config) :
      GrindContextM (Option Expr) := do
    Core.checkSystem "framecalc.solver"
    let s ← get
    let p ← mkFreshExprMVarAt s.lctx s.insts prop
    let g := { s.egoal with mvarId := p.mvarId! }
    let ka := fun _ => throwError "framecalc: solver action not applicable"
    let kp := fun goal => return Meta.Grind.ActionResult.stuck [goal]
    let ok ← try
      withReader (fun c => { c with ctx.config := mkCfg c.ctx.config }) <|
      Lean.Elab.Tactic.Grind.liftGrindM do
        match ← (Meta.Grind.Action.intros 0 >> Meta.Grind.Action.assertAll) g ka kp with
        | .closed _ => return true
        | .stuck [g] =>
          Core.checkSystem "framecalc.solver"
          return (← Meta.Grind.solve g).isNone
        | .stuck _ => return false
      catch _ => pure false
    Core.checkSystem "framecalc.solver"
    unless ok do return none
    let pf ← instantiateMVars p
    if pf.hasExprMVar then return none
    return some (← share pf)
  solverProveCore? (prop : Expr) (mode : SolverMode) : GrindContextM (Option Expr) := do
    Core.checkSystem "framecalc.solver"
    let caller := (← get).solverCaller
    recordAddrStat fun st => st.bumpSolver caller
    let generalCfg (c : Lean.Grind.Config) : Lean.Grind.Config :=
      { c with ematch := 0, splits := min c.splits 8, branches := min c.branches 256 }
    let addrFallbackCfg (c : Lean.Grind.Config) : Lean.Grind.Config :=
      { c with ematch := 0, splits := min c.splits 6, branches := min c.branches 128 }
    match mode with
    | .general =>
      runCoreConfig prop generalCfg
    | .addr =>
      let opts ← getOptions
      let boundedFirst := framecalc.addr.boundedFirst.get opts
      let allowFull := framecalc.addr.fullSolverFallback.get opts
      if boundedFirst || !allowFull then
        if let some pf ← runCoreConfig prop (addrGrindConfig ·) then
          recordAddrStat fun st => { st with addrGrindSolved := st.addrGrindSolved + 1 }
          return some pf
      if allowFull then
        if let some pf ← runCoreConfig prop addrFallbackCfg then
          recordAddrStat fun st =>
            if boundedFirst then { st with addrGrindRescued := st.addrGrindRescued + 1 }
            else { st with addrGrindSolved := st.addrGrindSolved + 1 }
          if boundedFirst then
            trace[framecalc.addr] "fullSolverFallback rescued ({repr caller}): {prop}"
          return some pf
      recordAddrStat fun st => { st with addrGrindFailed := st.addrGrindFailed + 1 }
      return none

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
public def listAppendView? (e : Expr) : Option (Expr × Expr) :=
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

/-- Classification of a 2-arg record setter `fn : S → F → S`: updates field `idx` directly to `v`,
or updates nested field `idx` via `innerFn (s.idx) v`. -/
private inductive SetterUpdate where
  | direct (idx : Nat)
  | nested (idx : Nat) (innerFn : Expr)

/-- Recognize a non-dependent 2-arg setter `fn : S → F → S` for a monomorphic 0-param record
struct `sName` whose definition unfolds in ≤ 8 steps on opaque `(sVar, vVar)` to `S.mk` modifying
a single field `idx` either directly (`vVar`) or via `innerFn sVar.idx vVar`. Returns
`(vTy, upd)`. -/
private def analyzeSetter2? (env : Environment) (sName : Name) (sTy fn : Expr) :
    MetaM (Option (Expr × SetterUpdate)) := do
  let ctor := getStructureCtor env sName
  if ctor.numParams != 0 || !ctor.levelParams.isEmpty then return none
  let .const _ _ := fn | return none
  let .forallE _ dom1 body1 _ ← whnfR (← inferType fn) | return none
  if body1.hasLooseBVar 0 || dom1 != sTy then return none
  let .forallE _ vTy retTy _ ← whnfR body1 | return none
  if retTy.hasLooseBVar 0 || retTy != sTy then return none
  withLocalDeclD `sVar sTy fun sVar =>
    withLocalDeclD `vVar vTy fun vVar => do
      let mut cur := mkApp2 fn sVar vVar
      let mut cArgs? : Option (Array Expr) := none
      for _ in [:8] do
        if let .const cName _ := cur.getAppFn then
          if let some (.ctorInfo ci) := env.find? cName then
            let cArgs := cur.getAppArgs
            if ci.induct == sName && cArgs.size == ci.numFields then
              cArgs? := some cArgs
            break
        match ← withDefault (unfoldDefinition? cur) with
        | some cur' => cur := cur'.headBeta
        | none => break
      let some cArgs := cArgs? | return none
      let isSProj (i : Nat) (u : Expr) : Bool :=
        match recordProjView? env u with
        | some (sn, idx, t, _) => sn == sName && idx == i && t == sVar
        | none => false
      let mut upd? : Option SetterUpdate := none
      for i in [:cArgs.size] do
        let u := cArgs[i]!
        if isSProj i u then
          continue
        if upd?.isSome then return none
        if u == vVar then
          upd? := some (.direct i)
        else if u.isApp && u.appArg! == vVar && u.appFn!.isApp &&
            isSProj i u.appFn!.appArg! then
          let innerFn := u.appFn!.appFn!
          if innerFn.containsFVar sVar.fvarId! || innerFn.containsFVar vVar.fvarId! then
            return none
          upd? := some (.nested i innerFn)
        else
          return none
      let some upd := upd? | return none
      return some (vTy, upd)

/-- Extract the `numFields` non-dependent field types of a monomorphic 0-param structure
constructor in O(F) without calling `inferType` on field expressions. -/
private def ctorFieldTypes? (ctor : ConstructorVal) : Option (Array Expr) :=
  let rec go (k : Nat) (ty : Expr) (acc : Array Expr) : Option (Array Expr) :=
    match k, ty with
    | 0, _ => some acc
    | k + 1, .forallE _ dom body _ =>
      if body.hasLooseBVar 0 then none else go k body (acc.push dom)
    | _, _ => none
  go ctor.numFields ctor.type #[]

/-- Flatten a chain of 2-arg record setters `S.set_k (... (S.set_1 base v_1) ...) v_k` into a
single constructor `S.mk f_0 ... f_{F-1}` with a chunked O(N) proof (chunks of ≤ 16 setters).
Every chunk abstracts its setter value arguments and all `F` incoming fields (or `base` on the
initial non-constructor chunk) as opaque bound variables, keeping each chunk strictly O(F + 16)
and ensuring the kernel never runs `isDefEq` on sibling field values (e.g. `h + 768#64`,
`1#64 <<< 28`). -/
private def flattenSetterChainProof? (sName : Name) (us : List Level) (sTy e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let ctor := getStructureCtor env sName
  if ctor.numParams != 0 || !ctor.levelParams.isEmpty then return none
  let some fieldTys := ctorFieldTypes? ctor | return none
  let mut setterCache : Std.HashMap Name (Option (Expr × SetterUpdate)) := {}
  let mut revSteps : Array (Expr × Expr × Expr × SetterUpdate) := #[]
  let mut cur := e
  for _ in [:512] do
    unless cur.isApp && cur.appFn!.isApp do break
    let fn := cur.appFn!.appFn!
    let .const fnName _ := fn | break
    let res? ← match setterCache[fnName]? with
      | some r => pure r
      | none =>
        let r ← analyzeSetter2? env sName sTy fn
        setterCache := setterCache.insert fnName r
        pure r
    let some (vTy, upd) := res? | break
    revSteps := revSteps.push (fn, cur.appArg!, vTy, upd)
    cur := cur.appFn!.appArg!
  if revSteps.isEmpty then return none
  let base := cur
  let steps := revSteps.reverse
  let mkC := mkConst ctor.name us
  let baseIsMk := base.isAppOfArity ctor.name ctor.numFields
  let mkEtaFields (x : Expr) : Array Expr :=
    (Array.range ctor.numFields).map (Expr.proj sName · x)
  let mut curFields : Array Expr :=
    if baseIsMk then base.getAppArgs else mkEtaFields base
  let applyUpd (fs : Array Expr) (upd : SetterUpdate) (v : Expr) : Array Expr :=
    match upd with
    | .direct idx => fs.set! idx v
    | .nested idx innerFn => fs.set! idx (mkApp2 innerFn fs[idx]! v)
  let chunkSize := 16
  let mut curPf? : Option Expr := none
  let mut start := 0
  while start < steps.size do
    let stop := min (start + chunkSize) steps.size
    let chunk := steps[start:stop].toArray
    let hLift? ← match curPf? with
      | none => pure none
      | some hPrev =>
        let mut h := hPrev
        for (fn, vArg, _, _) in chunk do
          h ← mkCongrFun (← mkCongrArg fn h) vArg
        pure (some h)
    let mut nextFields := curFields
    for (_, vArg, _, upd) in chunk do
      nextFields := applyUpd nextFields upd vArg
    let rec buildChunk (idx : Nat) (absVars absArgs : Array Expr)
        (lhsAcc : Expr) (rhsFields : Array Expr) : MetaM Expr := do
      if h : idx < chunk.size then
        let (fn, vArg, vTy, upd) := chunk[idx]
        withLocalDeclD `vVar vTy fun vVar =>
          buildChunk (idx + 1) (absVars.push vVar) (absArgs.push vArg)
            (mkApp2 fn lhsAcc vVar) (applyUpd rhsFields upd vVar)
      else
        let rhsAbs := mkAppN mkC rhsFields
        let stepEq ← mkEq lhsAcc rhsAbs
        let stepTy ← mkForallFVars absVars stepEq
        let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
        return mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
    let hChunk ←
      if start == 0 && !baseIsMk then
        withLocalDeclD `sVar sTy fun sVar =>
          buildChunk 0 #[sVar] #[base] sVar (mkEtaFields sVar)
      else
        let rec absAllFields (i : Nat) (absVars absArgs fs : Array Expr) : MetaM Expr := do
          if h : i < fs.size then
            withLocalDeclD `fVar fieldTys[i]! fun fVar =>
              absAllFields (i + 1) (absVars.push fVar) (absArgs.push fs[i]) (fs.set! i fVar)
          else
            buildChunk 0 absVars absArgs (mkAppN mkC fs) fs
        absAllFields 0 #[] #[] curFields
    curPf? ← match hLift? with
      | some hl => pure (some (← mkEqTrans hl hChunk))
      | none => pure (some hChunk)
    curFields := nextFields
    start := stop
  let some finalPf := curPf? | return none
  return some (mkAppN mkC curFields, finalPf)

mutual
/-- Prove equality of two terms of a Lean `structure` type without unfolding outer `toBytes`
wrappers: reduce record projections via proof-producing `reduceRecordProjChainProof?`, flatten
2-arg setter chains in O(N) chunks via `flattenSetterChainProof?`, try fast reducible defEq
(`rfl`), else expand to `S.mk ...` and compare differing fields recursively via `proveArgEq?`.
Never calls `withDefault isDefEq` across setter chains (avoiding `Nat.ble` `maxRecDepth`
crashes). -/
private partial def proveStructEq? (lhs rhs : Expr) (useSolver : Bool)
    (allowListFallback : Bool := true) : GrindContextM (Option Pf) := do
  if (lhs.isFVar || lhs.isMVar) && (rhs.isFVar || rhs.isMVar) then return none
  let ty ← whnfR (← inferType lhs)
  let .const sName us := ty.getAppFn | return none
  let env ← getEnv
  unless isRecordStruct env sName do return none
  let (lhs', hl1?) ← match ← reduceRecordProjChainProof? lhs (unfoldLets := true) with
    | some (x, h) => pure (x, some h)
    | none => pure (lhs, none)
  let (rhs', hr1?) ← match ← reduceRecordProjChainProof? rhs (unfoldLets := true) with
    | some (x, h) => pure (x, some h)
    | none => pure (rhs, none)
  if lhs' == rhs' then
    let pf? ← pTrans hl1? (← pSymm hr1?)
    return some (← pf?.mapM share)
  let (lhs', hl?) ← match ← flattenSetterChainProof? sName us ty lhs' with
    | some (x, h) => pure (x, ← pTrans hl1? (some h))
    | none => pure (lhs', hl1?)
  let (rhs', hr?) ← match ← flattenSetterChainProof? sName us ty rhs' with
    | some (x, h) => pure (x, ← pTrans hr1? (some h))
    | none => pure (rhs', hr1?)
  if lhs' == rhs' then
    let pf? ← pTrans hl? (← pSymm hr?)
    return some (← pf?.mapM share)
  if ← withNewMCtxDepth (withReducible (isDefEq lhs' rhs')) then
    let pf? ← pTrans hl? (← pSymm hr?)
    return some (← pf?.mapM share)
  let ctor := getStructureCtor env sName
  let lW ← withDefault (whnf lhs')
  let rW ← withDefault (whnf rhs')
  let ctorArgs? (e : Expr) : Option (Array Expr) :=
    if e.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then some e.getAppArgs else none
  let etaArgs (e : Expr) (params : Array Expr) : Array Expr :=
    params ++ (Array.range ctor.numFields).map (Expr.proj sName · e)
  let (lArgs, rArgs) ← match ctorArgs? lW, ctorArgs? rW with
    | some la, some ra => pure (la, ra)
    | some la, none => pure (la, etaArgs rhs' la[:ctor.numParams])
    | none, some ra => pure (etaArgs lhs' ra[:ctor.numParams], ra)
    | none, none => return none
  unless lArgs.size == rArgs.size do return none
  let mut pf ← mkEqRefl (mkAppN (mkConst ctor.name us) lArgs[:ctor.numParams])
  let mut anyPf := false
  for i in [ctor.numParams : lArgs.size] do
    let ai := lArgs[i]!
    let bi := rArgs[i]!
    if ai == bi || sameRecordProj env ai bi then
      pf ← mkCongrFun pf ai
    else
      let (ai', hai?) ← match ← reduceRecordProjChainProof? ai (unfoldLets := true) with
        | some (x, h) => pure (x, some h)
        | none => pure (ai, none)
      let (bi', hbi?) ← match ← reduceRecordProjChainProof? bi (unfoldLets := true) with
        | some (x, h) => pure (x, some h)
        | none => pure (bi, none)
      if ai' == bi' then
        match ← pTrans hai? (← pSymm hbi?) with
        | none => pf ← mkCongrFun pf ai
        | some h => pf ← mkCongr pf h; anyPf := true
      else if sameRecordProj env ai' bi' then
        let hMid ← mkExpectedTypeHint (← mkEqRefl bi') (← mkEq ai' bi')
        let hField ← pGet (← pTrans hai? (← pTrans (some hMid) (← pSymm hbi?))) ai
        pf ← mkCongr pf hField
        if hai?.isSome || hbi?.isSome then anyPf := true
      else
        let some h? ← proveArgEq? ai' bi' useSolver allowListFallback | return none
        match ← pTrans hai? (← pTrans h? (← pSymm hbi?)) with
        | none => pf ← mkCongrFun pf ai
        | some h => pf ← mkCongr pf h; anyPf := true
  if !anyPf && hl?.isNone && hr?.isNone then return some none
  let midPf ← mkExpectedTypeHint pf (← mkEq lhs' rhs')
  let totalPf ← pGet (← pTrans hl? (← pTrans (some midPf) (← pSymm hr?))) lhs
  return some (some (← share totalPf))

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
  if dataEqs.isEmpty then
    return ← (← listSetChainEqHookRef.get) aTy a b proveTakeDropAppend?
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
  (← listSetChainEqHookRef.get) aTy a b proveTakeDropAppend?

/-- Equality of two atom arguments: identical, memo, E-graph, fast affine `BitVec`, structure
equality, read-only `FastProp`, then solvers (with local `List`-equality fallback). -/
public partial def proveArgEq? (a b : Expr) (useSolver := true) (allowListFallback := true) :
    GrindContextM (Option Pf) := withCtx do
  if a == b then return some none
  let eqProp ← mkEq a b
  let cacheable := !eqProp.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[eqProp]? then
      recordAddrStat fun st => { st with memoHits := st.memoHits + 1 }
      return some (some pf)
  let mut triedEGraph := false
  if (← get).pendingDecls?.isNone then
    triedEGraph := true
    if let some h ← egraphEqRaw? a b then return some (some h)
  match ← tryFastBitVecEq? a b with
  | some (some pf) => return some (some pf)
  | some none => return none
  | none => pure ()
  if framecalc.canonAddr.get (← getOptions) then
    if let some pf ← (← addrRingEqHookRef.get) a b useSolver then
      checkPf "ringEq" pf eqProp
      let pf ← share pf
      if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
      return some (some pf)
  let env ← getEnv
  if a.isApp && b.isApp && a.appFn! == b.appFn! then
    if let some vn := a.getAppFn.constName? then
      if ← isRecordViewFn? env vn then
        if let some pf ← proveViewAppEq? a b then
          let pf ← share pf
          checkPf "reduceView" pf eqProp
          if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
          return some (some pf)
  if (recordProjView? env a).isSome || (recordProjView? env b).isSome ||
      a.isAppOfArity ``BitVec.ofInt 2 || b.isAppOfArity ``BitVec.ofInt 2 then
    let a'? ← reduceRecordProjOrDecodeProof? a
    let b'? ← reduceRecordProjOrDecodeProof? b
    if a'?.isSome || b'?.isSome then
      let (a', ha?) := match a'? with | some (x, h) => (x, some h) | none => (a, none)
      let (b', hb?) := match b'? with | some (x, h) => (x, some h) | none => (b, none)
      if a' == b' then
        let pf ← share (← pGet (← pTrans ha? (← pSymm hb?)) a)
        checkPf "reduceProj" pf eqProp
        if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
        return some (some pf)
      if sameRecordProj env a' b' then
        let hMid ← mkExpectedTypeHint (← mkEqRefl b') (← mkEq a' b')
        let pf ← share (← pGet (← pTrans ha? (← pTrans (some hMid) (← pSymm hb?))) a)
        checkPf "reduceProj" pf eqProp
        if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
        return some (some pf)
      if let some hMid ← proveProjViaViewEq? a' b' then
        let pf ← share (← pGet (← pTrans ha? (← pTrans (some hMid) (← pSymm hb?))) a)
        checkPf "reduceProjView" pf eqProp
        if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
        return some (some pf)
      if a' != a || b' != b then
        if let some h? ← proveArgEq? a' b' useSolver allowListFallback then
          let pf ← share (← pGet (← pTrans ha? (← pTrans h? (← pSymm hb?))) a)
          checkPf "reduceProj" pf eqProp
          if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
          return some (some pf)
        return none
    else if let some pf ← proveProjViaViewEq? a b then
      let pf ← share pf
      checkPf "reduceProjView" pf eqProp
      if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
      return some (some pf)
  if a.isAppOfArity ``Int.toBytes 2 && b.isAppOfArity ``Int.toBytes 2 &&
      a.getArg! 0 == b.getArg! 0 then
    let aInt := a.getArg! 1
    let bInt := b.getArg! 1
    if aInt.isAppOfArity ``BitVec.toInt 2 && bInt.isAppOfArity ``BitVec.toInt 2 &&
        aInt.getArg! 0 == bInt.getArg! 0 then
      if let some h? ← proveArgEq? (aInt.getArg! 1) (bInt.getArg! 1)
          useSolver allowListFallback then
        match h? with
        | none => return some none
        | some h =>
          let hInt ← mkCongrArg aInt.appFn! h
          let pf ← share (← mkCongrArg a.appFn! hInt)
          checkPf "proveToBytesBvEq" pf eqProp
          return some (some pf)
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
  if a.isAppOfArity `LeanQbe.T.FC.Ext.SetLens.set 6 ||
      b.isAppOfArity `LeanQbe.T.FC.Ext.SetLens.set 6 then
    if ← withNewMCtxDepth (withDefault (isDefEq a b)) then
      let pf ← share (← mkExpectedTypeHint (← mkEqRefl b) eqProp)
      checkPf "setLensSetEq" pf eqProp
      if cacheable then modify fun s => { s with memo := s.memo.insert eqProp pf }
      return some (some pf)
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
  let aTy ← inferType a
  let isBv64 := FastProp.bitVecWidth? aTy == some 64 ||
    FastProp.bitVecWidth? (← whnfR aTy) == some 64
  if isBv64 then
    let mayAlias ← (← addrMayAliasBv64HookRef.get) a b
    unless mayAlias do
      if framecalc.addr.pruneCheck.get (← getOptions) then
        if let some h ← solverProve? eqProp (mode := .addr) then
          recordFalsePrune m!"proveArgEq? pruned {a} = {b} but solver proved it"
          return some (some h)
      return none
  let mode : SolverMode := if isBv64 then .addr else .general
  if let some h ← solverProve? eqProp (mode := mode) then return some (some h)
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
private def runTac? (goalTy : Expr) (tac : Syntax)
    (ctx? : Option (LocalContext × LocalInstances) := none) :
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
public partial def discharge? (prop : Expr) (tac? : Option Syntax := none)
    (structDepth : Nat := 2) :
    GrindContextM (Option Expr) := withCtx do
  let prop ← instantiateMVars prop
  let cacheable := !prop.hasExprMVar
  if cacheable then
    if let some pf := (← get).memo[prop]? then
      recordAddrStat fun st => { st with memoHits := st.memoHits + 1 }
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
  let curCaller := (← get).solverCaller
  let mode : SolverMode :=
    if curCaller == .array || curCaller == .bytes then .addr else .general
  let solverCall := solverProve? prop (mode := mode)
  let solverRes ←
    if curCaller == .other then withSolverCaller .discharge solverCall else solverCall
  if let some h := solverRes then return some h
  let propEq ← unfoldEqAlias? prop
  if let some (eqTy, a, b) := propEq.eq? then
    if !a.hasExprMVar && !b.hasExprMVar then
      let hasLetRef (e : Expr) : Bool :=
        (e.find? fun s => s.isFVar && ((lctx.find? s.fvarId!).any (·.isLet))).isSome
      if hasLetRef a || hasLetRef b then
        if ← withNewMCtxDepth (withReducible (isDefEq a b)) then
          let pf ← share (← mkExpectedTypeHint (← mkEqRefl a) prop)
          if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
          return some pf
      if let some pf ← (← dischargeEqHookRef.get) a b then
        let pf ← share (← if propEq == prop then pure pf else mkExpectedTypeHint pf prop)
        checkPf "dischargeEqHook" pf prop
        if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
        return some pf
    if let .const sName _ := (← whnfR eqTy).getAppFn then
      if isRecordStruct (← getEnv) sName then
        if let some h? ← proveStructEq? a b true false then
          let pf ← share (← if propEq == prop then pGet h? a
            else mkExpectedTypeHint (← pGet h? a) prop)
          checkPf "dischargeStructEq" pf prop
          if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
          return some pf
  if structDepth > 0 && !prop.hasExprMVar then
    let env ← getEnv
    if let .const sName us := prop.getAppFn then
      if isStructure env sName && !isClass env sName && (← isProp prop) then
        let ctor := getStructureCtor env sName
        if ctor.numFields > 0 && ctor.numFields ≤ 16 &&
            prop.getAppNumArgs == ctor.numParams then
          let pf? ← (do
            let ctorApp := mkAppN (mkConst ctor.name us) prop.getAppArgs
            let mut curTy ← inferType ctorApp
            let mut curPf := ctorApp
            for _ in [:ctor.numFields] do
              let .forallE _ dom body _ ← whnfR curTy | return none
              if body.hasLooseBVar 0 || !(← isProp dom) then return none
              let some fPf ← discharge? dom none (structDepth - 1) | return none
              curPf := mkApp curPf fPf
              curTy := body
            return some curPf)
          if let some pf := pf? then
            checkPf "dischargeStruct" pf prop
            let pf ← share pf
            if cacheable then modify fun s => { s with memo := s.memo.insert prop pf }
            return some pf
  if let some tac := tac? then return ← runTac? prop tac
  return none

/-- Pending pure goals whose statement mentions `u` (coupled lengths). -/
public def pendingMentioning (u : Expr) : GrindContextM (Array Expr) := do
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
public def dischargeRuleHyps (xs : Array Expr) (unknowns := false) :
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
public def checkStandIns (assign : Bool) : GrindContextM Unit := do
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
public def closePures : GrindContextM (Array MVarId) := do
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

public def exit (roots : Array (MVarId × Expr)) : GrindContextM (Array MVarId) :=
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
          | .wrapB x wrap => do
            let lam ← mkLambdaFVars #[x] pf
            wrap lam
      -- shared (§13): later instantiation and the kernel visit each subterm once
      pf ← share pf
      checkPf "root" pf rTy
      r.assign pf
    -- Prune unused `.implDetail` helper binders (`let` / `wrapB`) from residual continuation goals
    -- so user tactics like `clear` never trip over hidden dependencies.
    let mut implFVars : Array FVarId := #[]
    for b in s.binders do
      match b with
      | .letB x | .wrapB x _ =>
        if let some d := s.lctx.find? x.fvarId! then
          if d.kind == .implDetail then
            implFVars := implFVars.push x.fvarId!
      | _ => pure ()
    if implFVars.isEmpty then
      return residual
    Lean.Elab.Tactic.Grind.liftGrindM <| residual.mapM fun m => do
      let mut cur := m
      for id in implFVars.reverse do
        cur ← cur.tryClear id
      return cur


end FC

end
