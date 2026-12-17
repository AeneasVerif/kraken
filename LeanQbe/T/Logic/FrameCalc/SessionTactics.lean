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
public import LeanQbe.T.Logic.FrameCalc.MetaUtil

/-!
# `framecalc` session monad, E-graph and solver engine (`SessionTactics`)

Internal `meta` implementation of `FC.GrindContextM`, `FrameState`, E-graph/solver queries,
and session exit, imported via `public meta import` by `LeanQbe.T.Logic.FrameCalc.Session`
so compiled `meta` IR (`Lean.IR.declMapExt`) stays out of non-`meta` proof imports of
`Session.olean`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Address Indexing, Relevance Components and Telemetry -/

/-- Caller category for `solverProve?` telemetry. -/
inductive SolverCaller where
  | array | bytes | match | rule | discharge | other

instance instInhabitedSolverCaller : Inhabited SolverCaller := ⟨.other⟩

instance instBEqSolverCaller : BEq SolverCaller :=
  ⟨fun a b =>
    let idx (c : SolverCaller) : Nat := c.casesOn 0 1 2 3 4 5
    idx a == idx b⟩

instance instReprSolverCaller : Repr SolverCaller :=
  ⟨fun c _ => c.casesOn
    "FC.SolverCaller.array" "FC.SolverCaller.bytes" "FC.SolverCaller.match"
    "FC.SolverCaller.rule" "FC.SolverCaller.discharge" "FC.SolverCaller.other"⟩

/-- Solver configuration mode for `solverProveCore?`. -/
inductive SolverMode where
  | general | addr

instance instInhabitedSolverMode : Inhabited SolverMode := ⟨.general⟩

instance instBEqSolverMode : BEq SolverMode :=
  ⟨fun a b =>
    let idx (m : SolverMode) : Nat := m.casesOn 0 1
    idx a == idx b⟩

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

instance instInhabitedAddrStats : Inhabited AddrStats := ⟨{}⟩

instance instReprAddrStats : Repr AddrStats :=
  ⟨fun s _ => Std.Format.text
    s!"\{ candidates := {s.candidates}, candidatesPruned := {s.candidatesPruned}, \
      procs := {s.procs}, solverArray := {s.solverArray}, solverBytes := {s.solverBytes}, \
      solverMatch := {s.solverMatch}, solverRule := {s.solverRule}, \
      solverDischarge := {s.solverDischarge}, solverOther := {s.solverOther}, \
      memoHits := {s.memoHits}, failedHits := {s.failedHits}, \
      addFactResets := {s.addFactResets}, addrGrindSolved := {s.addrGrindSolved}, \
      addrGrindRescued := {s.addrGrindRescued}, addrGrindFailed := {s.addrGrindFailed}, \
      distinctRejects := {s.distinctRejects}, pruneFalsePrunes := {s.pruneFalsePrunes} }"⟩

/-- Union-find over `FVarId`s for Tier 3 relevance components. -/
structure FVarUnionFind where
  parent : Std.HashMap FVarId FVarId := {}
  rank   : Std.HashMap FVarId Nat := {}

instance instInhabitedFVarUnionFind : Inhabited FVarUnionFind := ⟨{}⟩

/-- Per-session address index, invalidated lazily when `egEpoch` changes. -/
structure AddrIndex where
  epoch      : Nat := 0
  baseKey    : Std.HashMap Expr Expr := {}
  pinnedLit  : Std.HashMap Expr Bool := {}
  srcHash?   : Option UInt64 := none
  srcBuckets : Std.HashMap Expr (Array Nat) := {}

instance instInhabitedAddrIndex : Inhabited AddrIndex := ⟨{}⟩

/-! ## `GrindContextM` -/

structure Config where
  check     : Bool := false
  fastProp  : Bool := true
  maxSteps  : Nat := 64
  extra     : Array RuleEntry := #[]
  disabled  : Array Name := #[]
  /-- `framecalc using h`: the hypothesis spatial goals are framed from -/
  using?    : Option Expr := none
  /-- root goals that are continuations (e.g. after a `kstep`): never peeled, never treated as
  coupled side goals, always returned -/
  contRoots : Array MVarId := #[]

instance instInhabitedConfig : Inhabited Config := ⟨{}⟩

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
  | haveB (x v : Expr)
  | wrapB (x : Expr) (wrap : Expr → MetaM Expr)

/-- Matching state for one spatial goal against one hypothesis. -/
structure Search where
  goal      : MVarId
  mem       : Expr
  hypName   : MessageData
  src       : Array Expr
  srcPf     : Expr
  tgt       : Array Expr
  hasFrame  : Bool
  tgtImps   : Array Expr := #[]
  tgtTree   : Expr
  tgtTreeEq : Pf := none
  steps     : Array Step := #[]
  seen      : Array UInt64 := #[]

instance instInhabitedSearch : Inhabited Search :=
  ⟨{ goal := default, mem := default, hypName := default, src := #[], srcPf := default,
     tgt := #[], hasFrame := false, tgtTree := default }⟩

/-- Cached metavariable-instantiated `LocalContext` state for G1 kernel checks (`checkPf`). -/
inductive CheckedLCtx where
  | dirty | cleanSelf | clean (lc : LocalContext)

instance instInhabitedCheckedLCtx : Inhabited CheckedLCtx := ⟨.dirty⟩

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
open FC.MetaUtil (instExpr mvarType isAssignedMVar assignMVar arrFold arrAny arrFindSome
  arrFoldMeta arrFindSomeMeta foldLCtxMeta findLCtxMeta? isTracingCore finishTraceMeta)

/-! ## Compact Monomorphic Helpers & Structural Loops -/

@[noinline] private def instExprGC (e : Expr) : GrindContextM Expr := instExpr e
@[noinline] private def freshFVarId : MetaM FVarId := mkFreshFVarId
@[noinline] private def failGC {α : Type} (msg : MessageData) : GrindContextM α := throwError msg
@[noinline] private def failStrGC {α : Type} (s : String) : GrindContextM α := do
  throw (.error (← getRef) (MessageData.ofFormat s))
@[noinline] private def liftGrind {α : Type} (k : Meta.Grind.GrindM α) : GrindContextM α :=
  Lean.Elab.Tactic.Grind.liftGrindM k
@[noinline] private def withTraceGC {α : Type} (cls : Name)
    (msg : Except Exception α → GrindContextM MessageData) (k : GrindContextM α) :
    GrindContextM α := withTraceNode cls msg k
@[noinline] private def traceGC (cls : Name) (mkMsg : Unit → GrindContextM MessageData) :
    GrindContextM Unit := do
  if ← isTracingEnabledFor cls then addTrace cls (← mkMsg ())
private def foldArrGCGo {α β : Type} (xs : Array α) (f : β → α → GrindContextM β) (i : Nat) :
    Nat → β → GrindContextM β
  | 0, acc => pure acc
  | r + 1, acc => do
    if h : i < xs.size then foldArrGCGo xs f (i + 1) r (← f acc xs[i]) else pure acc
@[noinline] public def foldArrGC {α β : Type} (xs : Array α) (init : β)
    (f : β → α → GrindContextM β) : GrindContextM β := foldArrGCGo xs f 0 xs.size init
@[noinline] private def instLCtx (lc : LocalContext) : MetaM LocalContext := do
  let step (acc : LocalContext) (d : LocalDecl) : MetaM LocalContext :=
    match d with
    | .cdecl i id n ty bi k => do
      if !ty.hasMVar then return acc
      let ty' ← instExpr ty
      return acc.modifyLocalDecl id fun _ => .cdecl i id n ty' bi k
    | .ldecl i id n ty val nd k => do
      if !ty.hasMVar && !val.hasMVar then return acc
      let ty' ← instExpr ty; let val' ← instExpr val
      return acc.modifyLocalDecl id fun _ => .ldecl i id n ty' val' nd k
  foldLCtxMeta lc lc step false false

public def AddrStats.totalSolverCalls (s : AddrStats) : Nat :=
  s.solverArray + s.solverBytes + s.solverMatch +
    s.solverRule + s.solverDischarge + s.solverOther
@[noinline] private def AddrStats.bumpSolver (s : AddrStats) (c : SolverCaller) : AddrStats :=
  { s with
    solverArray := s.solverArray + if c == .array then 1 else 0
    solverBytes := s.solverBytes + if c == .bytes then 1 else 0
    solverMatch := s.solverMatch + if c == .match then 1 else 0
    solverRule := s.solverRule + if c == .rule then 1 else 0
    solverDischarge := s.solverDischarge + if c == .discharge then 1 else 0
    solverOther := s.solverOther + if c == .other then 1 else 0 }

initialize addrStatsRef : IO.Ref AddrStats ← IO.mkRef {}

public def resetAddrStats : IO Unit := addrStatsRef.set {}
public def getAddrStats : IO AddrStats := addrStatsRef.get

private def fvarFindGo : Nat → FVarUnionFind → FVarId → FVarId × FVarUnionFind
  | 0, uf, x => (x, uf)
  | fuel + 1, uf, x =>
    match uf.parent[x]? with
    | none => (x, uf)
    | some p =>
      if p == x then (x, uf)
      else
        let (r, uf') := fvarFindGo fuel uf p
        (r, { uf' with parent := uf'.parent.insert x r })
private def fvarRootGo : Nat → FVarUnionFind → FVarId → FVarId
  | 0, _, x => x
  | fuel + 1, uf, x =>
    match uf.parent[x]? with
    | none => x
    | some p => if p == x then x else fvarRootGo fuel uf p
private def FVarUnionFind.find (uf : FVarUnionFind) (x : FVarId) : FVarId × FVarUnionFind :=
  fvarFindGo (uf.parent.size + 1) uf x
private def FVarUnionFind.root (uf : FVarUnionFind) (x : FVarId) : FVarId :=
  fvarRootGo (uf.parent.size + 1) uf x
@[noinline] private def FVarUnionFind.union (uf : FVarUnionFind) (x y : FVarId) : FVarUnionFind :=
  let (rx, uf) := uf.find x
  let (ry, uf) := uf.find y
  if rx == ry then uf
  else
    let kx := uf.rank[rx]?.getD 0; let ky := uf.rank[ry]?.getD 0
    if kx < ky then { uf with parent := uf.parent.insert rx ry }
    else if ky < kx then { uf with parent := uf.parent.insert ry rx }
    else { parent := uf.parent.insert ry rx, rank := uf.rank.insert rx (kx + 1) }
@[noinline] private def FVarUnionFind.unionAll (uf : FVarUnionFind) (fvs : Array FVarId) :
    FVarUnionFind :=
  if h : fvs.size ≤ 1 then uf
  else
    let r0 := fvs[0]
    arrFold fvs uf fun acc fv => if fv == r0 then acc else acc.union r0 fv

public def FVarUnionFind.sameComponent (uf : FVarUnionFind) (xs ys : Array FVarId) : Bool :=
  if xs.isEmpty || ys.isEmpty then false
  else
    let xRoots := arrFold xs #[] fun acc x => acc.push (uf.root x)
    arrAny ys fun y => let ry := uf.root y; arrAny xRoots (· == ry)

initialize clearAddrCachesHookRef : IO.Ref (Array (IO Unit)) ← IO.mkRef #[]

public def registerAddrCacheClearer (k : IO Unit) : IO Unit :=
  clearAddrCachesHookRef.modify (·.push k)
private def runIOArrGo (ks : Array (IO Unit)) (i : Nat) : Nat → IO Unit
  | 0 => pure ()
  | r + 1 => do
    if h : i < ks.size then ks[i]; runIOArrGo ks (i + 1) r

public def clearAddrCaches : IO Unit := do
  let ks ← clearAddrCachesHookRef.get
  runIOArrGo ks 0 ks.size

public def FrameState.opened (s : FrameState) : Array Opened :=
  arrFold s.binders #[] fun acc b => match b with | .ex o => acc.push o | _ => acc

@[noinline] public def recordAddrStat (f : AddrStats → AddrStats) : GrindContextM Unit := do
  modify fun s => { s with addrStats := f s.addrStats }
  addrStatsRef.modify f

public def recordFalsePrune (msg : MessageData) : GrindContextM Unit := do
  recordAddrStat fun st => { st with pruneFalsePrunes := st.pruneFalsePrunes + 1 }
  traceGC `framecalc.addr fun _ => pure m!"PRUNE_CHECK FALSE PRUNE: {msg}"
  (logWarning m!"framecalc.addr.pruneCheck: FALSE PRUNE: {msg}" : CoreM Unit)

public def withSolverCaller {α} (c : SolverCaller) (k : GrindContextM α) : GrindContextM α := do
  let prev := (← get).solverCaller
  modify fun s => { s with solverCaller := c }
  try k finally modify fun s => { s with solverCaller := prev }

@[noinline] public def withCtx {α} (k : GrindContextM α) : GrindContextM α := do
  let s ← get
  withLCtx s.lctx s.insts k

/-- 1-arg `BaseIO` monad collapse for `GrindContextM`, shared across `FrameCalc` engines. -/
public structure GCEnv where
  fRef   : IO.Ref FrameState
  gtCtx  : Lean.Elab.Tactic.Grind.Context
  gtSt   : IO.Ref Lean.Elab.Tactic.Grind.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)
public abbrev GCFast := ReaderT GCEnv BaseIO
@[noinline, nospecialize] public def withGCEnv {α : Type} (k : GCFast α) : GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res
@[noinline, nospecialize] public def catchGC {α : Type} (d : α) (k : GrindContextM α) :
    GCFast α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d
@[noinline, nospecialize] public def catchCtxGC {α : Type} (d : α) (k : GrindContextM α) :
    GCFast α := catchGC d (withCtx k)
@[noinline, nospecialize] public def catchMetaGC {α : Type} (d : α) (k : MetaM α) : GCFast α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d
@[noinline, nospecialize] public def catchCtxMetaGC {α : Type} (d : α) (k : MetaM α) : GCFast α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    let s ← e.fRef.get
    match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d
@[noinline] public def instGCFast (e : Expr) : GCFast Expr := fun ev => do
  if (← ev.errRef.get).isSome || !e.hasMVar then return e
  let s ← ev.mSt.get
  let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
  ev.mSt.set { s with mctx := mctx' }
  return e'
@[noinline] public def checkSysGC (tag : String) : GCFast Unit := fun e => do
  if (← e.errRef.get).isSome then return ()
  match ← (Core.checkSystem tag e.cCtx e.cSt).toBaseIO with
  | .ok () => pure ()
  | .error ex => e.errRef.set (some ex)
@[noinline, nospecialize] public def traceNodeGCFn {α : Type} (cls : Name)
    (header : Except Exception α → GCFast MessageData) (k : GCFast α) : GCFast α := fun ev => do
  if (← ev.errRef.get).isSome then return ← k ev
  let enabled ← match ← (isTracingCore cls ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error ex => ev.errRef.set (some ex); pure false
  if !enabled then return ← k ev
  let oldTraces := (← ev.cSt.get).traceState.traces
  ev.cSt.modify fun s => { s with traceState := { s.traceState with traces := {} } }
  let val ← k ev
  let errSaved ← ev.errRef.get
  let res : Except Exception α := match errSaved with | some ex => .error ex | none => .ok val
  ev.errRef.set none
  let msg ← header res ev
  let s ← ev.fRef.get
  let _ ← (withLCtx s.lctx s.insts (finishTraceMeta cls oldTraces msg)
    ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
  if errSaved.isSome then ev.errRef.set errSaved
  return val

/-- Hash-cons `e` in the session's `Sym` table (§13). Structurally equal subterms become
pointer-equal, so pointer-keyed caches (`instantiateMVars`, the kernel, `transform`, Grind's
internaliser) visit each subterm once: proofs built step by step stay linear as DAGs, however large
they are as trees. The table lives in the Grind state, which steppers keep across sessions, so
sharing spans the whole proof. Pure hash-consing (`shareCommonWithoutChecks`): no reducible
unfolding or projection folding, terms keep their spelling. -/
@[noinline] public def share (e : Expr) : GrindContextM Expr := do
  let e ← instExprGC e
  if e.hasLooseBVars then return e
  liftGrind (Sym.shareCommonWithoutChecks e)

public def getSC : GrindContextM SepCtx := do
  let some sc := (← get).sc? | failStrGC "framecalc: no heap goal"
  return sc

public def ensureSC (memTy : Expr) : GrindContextM SepCtx := do
  if let some sc := (← get).sc? then return sc
  let sc ← mkSepCtx memTy
  modify fun s => { s with sc? := some sc }
  return sc
private def lctxHasMVar (lctx : LocalContext) : Bool :=
  lctx.any fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))
private def getCheckedLCtx : GrindContextM LocalContext := do
  let s ← get
  match s.checkedLCtx with
  | .cleanSelf => return s.lctx
  | .clean lc => return lc
  | .dirty =>
    if !lctxHasMVar s.lctx then
      modify fun s => { s with checkedLCtx := .cleanSelf }
      return s.lctx
    let lc ← instLCtx s.lctx
    let next : CheckedLCtx := if lctxHasMVar lc then .dirty else .clean lc
    modify fun s => { s with checkedLCtx := next }
    return lc

/-- G1: type-check a proof against the statement a helper claims. Metavariable-free proofs go
through the Lean kernel (the prototype's bug B1 was a kernel rejection); proofs that still mention
unknowns are checked by `inferType` and `isDefEq` without assigning existing metavariables. -/
@[noinline] public def checkPf (helper : String) (pf : Expr) (expected : Expr) :
    GrindContextM Unit := do
  unless (← get).cfg.check do return
  withTraceGC `framecalc.check (fun _ => return m!"{helper}") do
    withCtx do
      let pf ← instExprGC pf; let expected ← instExprGC expected
      if !pf.hasMVar && !expected.hasMVar then
        let env ← getEnv; let lctx ← getCheckedLCtx
        match Lean.Kernel.check env lctx pf with
        | .error e =>
          let msg := e.toMessageData (← getOptions)
          failGC m!"framecalc G1 ({helper}): kernel rejected the proof\n{msg}"
        | .ok ty =>
          unless Lean.Kernel.isDefEqGuarded env lctx ty expected do
            failGC m!"framecalc G1 ({helper}): proof of{indentExpr ty}\n\
              claimed as{indentExpr expected}"
      else
        withNewMCtxDepth do
          let ty ← inferType pf
          unless ← isDefEq ty expected do
            failGC m!"framecalc G1 ({helper}): proof of{indentExpr ty}\n\
              claimed as{indentExpr expected}"

public def checkEq (helper : String) (h : Pf) (lhs rhs : Expr) : GrindContextM Unit := do
  if let some h := h then checkPf helper h (← mkEq lhs rhs)
@[noinline] private def memoInsert (prop pf : Expr) : GrindContextM Unit :=
  modify fun s => { s with memo := s.memo.insert prop pf }
@[noinline] private def failedInsert (prop : Expr) : GrindContextM Unit :=
  modify fun s => { s with failed := s.failed.insert prop }
@[noinline] private def memoLookup? (prop : Expr) (cacheable : Bool) :
    GrindContextM (Option Expr) := do
  if !cacheable then return none
  if let some pf := (← get).memo[prop]? then
    recordAddrStat fun st => { st with memoHits := st.memoHits + 1 }
    return some pf
  return none
@[noinline] private def shareCheckMemo (tag : String) (prop pf : Expr) (cacheable : Bool) :
    GrindContextM Expr := do
  let pf ← share pf
  checkPf tag pf prop
  if cacheable then memoInsert prop pf
  return pf

/-- A fresh private metavariable in the current context (rule 1). -/
public def newUnknown (ty : Expr) (userName : Name := .anonymous) (kind := MetavarKind.natural) :
    GrindContextM Expr := do
  let s ← get
  let mv ← mkFreshExprMVarAt s.lctx s.insts ty kind userName
  modify fun s => { s with unknowns := s.unknowns.push mv.mvarId! }
  return mv

/-- A new pending pure goal (residual unless something closes it). -/
public def newPure (ty : Expr) : GrindContextM Expr := do
  let g ← newUnknown ty (kind := .syntheticOpaque)
  modify fun s => { s with pures := s.pures.push g.mvarId! }
  return g

public def isUnknown (e : Expr) : GrindContextM Bool := do
  let .mvar id := e | return false
  return arrAny (← get).unknowns (· == id) && !(← isAssignedMVar id)

/-- Replace metavariables in `e` according to `m`. -/
public def substMVars (m : Std.HashMap MVarId Expr) (e : Expr) : MetaM Expr := do
  let e ← instExpr e
  if m.isEmpty || !e.hasMVar then return e
  return e.replace fun | .mvar id => m[id]? | _ => none

/-! ### Rule 2: opening an existential on the root -/

private def extendUnknowns : GrindContextM Unit := do
  let s ← get
  let fresh ← arrFoldMeta s.unknowns #[] fun acc u => do
    if ← isAssignedMVar u then return acc
    u.modifyDecl fun d => { d with lctx := s.lctx, localInstances := s.insts }
    return acc.push u
  set { s with unknowns := fresh }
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
@[noinline] private def mentionsMemOrWp (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .const (.str (.str .anonymous a) b) _ =>
      (a == "Std" && b == "ExtHashMap") || (a == "Kraken" && b == "Mem")
    | .const (.str (.str (.str .anonymous a) b) c) _ =>
      a == "LeanQbe" && b == "T" &&
        (c == "Mem" || c == "wp" || c == "Post" || c == "XPost")
    | .const (.str (.str (.str (.str .anonymous a) b) c) d) _ =>
      a == "LeanQbe" && b == "T" && c == "Func" && d == "wp"
    | _ => false).isSome
private def addPurePropToCompsGo : Nat → FVarUnionFind → Expr → MetaM FVarUnionFind
  | 0, uf, _ => pure uf
  | fuel + 1, uf, prop => do
    let prop := prop.consumeMData
    if prop.isAppOfArity ``And 2 then
      let uf ← addPurePropToCompsGo fuel uf (prop.getArg! 0)
      return ← addPurePropToCompsGo fuel uf (prop.getArg! 1)
    if let .forallE _ _ b _ := prop then
      if b.hasLooseBVar 0 then return uf
    if mentionsMemOrWp prop then return uf
    if ← isSpatialHyp prop then return uf
    return uf.unionAll (collectFVars {} prop).fvarIds
private def addPurePropToComps (uf : FVarUnionFind) (prop : Expr) : MetaM FVarUnionFind :=
  addPurePropToCompsGo 128 uf prop
private def stripForallMData : Expr → Expr
  | .forallE _ _ b _ | .mdata _ b => stripForallMData b
  | e => e
private def isContOrWpHyp (lctx : LocalContext) (ty : Expr) : Bool :=
  let fn := (stripForallMData ty).getAppFn.consumeMData
  let isWp := match fn with
    | .const (.str (.str (.str .anonymous a) b) c) _ =>
      a == "LeanQbe" && b == "T" && (c == "wp" || c == "wpRo" || c == "wpRoInd")
    | .const (.str (.str (.str (.str .anonymous a) b) c) d) _ =>
      a == "LeanQbe" && b == "T" &&
        ((c == "Func" && (d == "wp" || d == "wpRo" || d == "wpRoInd")) ||
         (c == "Env" && d == "Has"))
    | _ => false
  isWp || (fn.isFVar && (lctx.find? fn.fvarId!).any fun d =>
    let dt := d.type.cleanupAnnotations
    dt.isAppOf `LeanQbe.T.Cont || dt.isAppOf `LeanQbe.T.Post || dt.isConstOf `LeanQbe.T.XPost)
private def seedCompsFromLCtx (lctx : LocalContext) (uf0 : FVarUnionFind := {}) :
    MetaM FVarUnionFind :=
  foldLCtxMeta lctx uf0 fun uf d => do
    let ty ← instExpr d.type
    if ty.hasExprMVar then return uf
    if ← isProp ty then
      if ← isSpatialHyp ty then return uf
      if isContOrWpHyp lctx ty then return uf
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then return uf
      addPurePropToComps uf ty
    else if let some v := d.value? then
      if ← isDataTy ty then return uf
      if (← isMemTy ty) || (← isHeapPredTy ty) || ty.isForall || mentionsMemOrWp ty then return uf
      let v ← instExpr v
      if v.hasExprMVar then return uf
      return uf.unionAll (#[d.fvarId] ++ (collectFVars {} v).fvarIds)
    else return uf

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
    failed := {}, listEqFailed := {}, egEpoch := s.egEpoch + 1, comps := uf, addr? := none }
  let s ← get
  let g ← liftGrind <| Meta.Grind.GoalM.run' s.egoal do
    let r ← Meta.Grind.preprocess prop
    let pf ← r.getProof
    Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) prop r.expr pf proof)
  modify fun s => { s with egoal := g }
@[noinline] private def pushBinder (lctx : LocalContext) (b : Binder)
    (checkedLCtx : CheckedLCtx) : GrindContextM Unit := do
  let s ← get
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, binders := s.binders.push b, listEqFailed := {}, checkedLCtx,
    egoal := { s.egoal with mvarId := egMVar.mvarId! },
    egEpoch := s.egEpoch + 1, addr? := none }
  extendUnknowns
private def updCheckedLCtx (c : CheckedLCtx) (ok : Bool) (f : LocalContext → LocalContext) :
    CheckedLCtx :=
  match c with
  | .cleanSelf => if ok then .cleanSelf else .dirty
  | .clean lc => if ok then .clean (f lc) else .dirty
  | .dirty => .dirty

/-- Retire a hypothesis from the session's context (mark it `.implDetail`) and give pending
unknowns the updated context. -/
public def retireHyp (h : Expr) : GrindContextM Unit := do
  let .fvar id := h | return
  let s ← get
  unless s.lctx.contains id do return
  let lctx := s.lctx.setKind id .implDetail
  let checkedLCtx := updCheckedLCtx s.checkedLCtx true (·.setKind id .implDetail)
  let egMVar ← mkFreshExprMVarAt lctx s.insts (mkConst ``False)
  set { s with
    lctx, checkedLCtx, egoal := { s.egoal with mvarId := egMVar.mvarId! },
    egEpoch := s.egEpoch + 1, addr? := none }
  extendUnknowns

/-- Open `h : ∃ x, p x` on the still-unassigned root (rule 2). Returns `(x, hx)`. -/
public def openExists (h : Expr) (origin : MessageData) (name? : Option Name := none) :
    GrindContextM (Expr × Expr) :=
  withTraceGC `framecalc.ctx (fun
    | .ok (x, _) => withCtx <| addMessageContext m!"openExists: {x}"
    | .error _ => return m!"openExists: failed") do
    let hTy ← withCtx do
      let t ← whnfR (← instExpr (← inferType h))
      if t.isAppOfArity ``Exists 2 then pure t else whnfD t
    let_expr Exists α p := hTy |
      failGC m!"framecalc: openExists on a non-existential{indentExpr hTy}"
    let α ← share α; let p ← share p
    let baseName := name?.getD <| match p with | .lam n .. => n | _ => `x
    let xName ← MonadQuotation.addMacroScope baseName
    let hxName ← MonadQuotation.addMacroScope (baseName.appendAfter "_h")
    let s ← get
    let xId ← freshFVarId; let hxId ← freshFVarId
    let x := mkFVar xId; let hx := mkFVar hxId
    let hxTy := (mkApp p x).headBeta
    let mkLc (lc : LocalContext) := (lc.mkLocalDecl xId xName α).mkLocalDecl hxId hxName hxTy
    let checkedLCtx := updCheckedLCtx s.checkedLCtx (!α.hasMVar && !hxTy.hasMVar) mkLc
    pushBinder (mkLc s.lctx) (.ex { x, hx, ex := h, origin }) checkedLCtx
    return (x, hx)

public def curSearch : GrindContextM Search := do
  let some c := (← get).cur? | failStrGC "framecalc: no active search"
  return c
private def addInternalisedItemGo (items : Array (Bool × Expr × Expr)) (i : Nat) :
    Nat → Meta.Grind.GoalM Unit
  | 0 => pure ()
  | r + 1 => do
    if h : i < items.size then
      let (isP, a, b) := items[i]
      if isP then
        let rr ← Meta.Grind.preprocess a
        let pf ← rr.getProof
        Meta.Grind.add rr.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) a rr.expr pf b)
      else
        try
          let eq ← mkEq a b
          let rr ← Meta.Grind.preprocess eq
          let pf ← rr.getProof
          Meta.Grind.add rr.expr
            (mkApp4 (mkConst ``Eq.mp [Level.zero]) eq rr.expr pf (← mkEqRefl a))
        catch _ => pure ()
      addInternalisedItemGo items (i + 1) r
private def internaliseDeclsWithComps (lctx known : LocalContext) (uf0 : FVarUnionFind := {}) :
    Meta.Grind.GoalM FVarUnionFind := do
  let (uf, items) ←
    foldLCtxMeta lctx (uf0, (#[] : Array (Bool × Expr × Expr))) fun (uf, its) d => do
    if known.contains d.fvarId then return (uf, its)
    let ty ← instExpr d.type
    if ty.hasExprMVar then return (uf, its)
    if ← isProp ty then
      if ← isSpatialHyp ty then return (uf, its)
      if isContOrWpHyp lctx ty then return (uf, its)
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then return (uf, its)
      let uf ← addPurePropToComps uf ty
      return (uf, its.push (true, ty, d.toExpr))
    else if let some v := d.value? then
      if ← isDataTy ty then return (uf, its)
      let v ← instExpr v
      if v.hasExprMVar then return (uf, its)
      let uf ← if (← isMemTy ty) || (← isHeapPredTy ty) || ty.isForall || mentionsMemOrWp ty then
          pure uf
        else pure (uf.unionAll (#[d.fvarId] ++ (collectFVars {} v).fvarIds))
      return (uf, its.push (false, d.toExpr, v))
    else return (uf, its)
  addInternalisedItemGo items 0 items.size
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
  let (uf, g) ← withTraceGC `framecalc.ctx (fun _ => return m!"internalise context") do
    liftGrind <| Meta.Grind.GoalM.run s.egoal <|
      withLCtx s.lctx s.insts (internaliseDeclsWithComps pendLctx known s.comps)
  modify fun s => { s with egoal := g, comps := uf, compsSeeded := true, addr? := none }

/-- Add a local definition `n : ty := val` to the shared context (a `let` in the root proof). -/
public def addLet (n : Name) (ty val : Expr) (implDetail : Bool := false) :
    GrindContextM Expr :=
  withTraceGC `framecalc.ctx (fun _ => return m!"addLet: {n}") do
    let ty ← share ty; let val ← share val
    let id ← freshFVarId; let x := mkFVar id
    let s ← get
    let mkLc (lc : LocalContext) : LocalContext :=
      let lc' := lc.mkLetDecl id n ty val
      if implDetail then lc'.setKind id .implDetail else lc'
    let checkedLCtx := updCheckedLCtx s.checkedLCtx (!ty.hasMVar && !val.hasMVar) mkLc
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
  withTraceGC `framecalc.ctx (fun _ => return m!"addImplWrap: {n}") do
    let n ← if n.hasMacroScopes then pure n else MonadQuotation.addMacroScope n
    let ty ← share ty; let id ← freshFVarId; let x := mkFVar id
    let s ← get
    let mkLc (lc : LocalContext) : LocalContext := (lc.mkLocalDecl id n ty).setKind id .implDetail
    let checkedLCtx := updCheckedLCtx s.checkedLCtx (!ty.hasMVar) mkLc
    pushBinder (mkLc s.lctx) (.wrapB x wrap) checkedLCtx
    return x

/-- Add a proof fact `n : ty` with proof `val` as a hypothesis (`have` in the root proof). -/
public def addHave (n : Name) (ty val : Expr) : GrindContextM Expr :=
  withTraceGC `framecalc.ctx (fun _ => return m!"addHave: {n}") do
    let n ← if n.hasMacroScopes then pure n else MonadQuotation.addMacroScope n
    let ty ← share ty; let val ← share val
    let id ← freshFVarId; let x := mkFVar id
    let s ← get
    let mkLc (lc : LocalContext) := lc.mkLocalDecl id n ty
    let checkedLCtx := updCheckedLCtx s.checkedLCtx (!ty.hasMVar) mkLc
    pushBinder (mkLc s.lctx) (.haveB x val) checkedLCtx
    withCtx do
      unless (← isHeapFact ty) || ty.hasExprMVar do
        try addFact ty x catch _ => pure ()
    return x

/-! ### Choice points (rule 5) -/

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
  if triggeredInit then ensureInternalised

/-- Run `k`; on `none` or an exception, restore the monad state. -/
public def commitWhenSomeF? {α} (k : GrindContextM (Option α)) : GrindContextM (Option α) := do
  let s ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  try
    match ← k with
    | some a => return some a
    | none => rollbackTo s b; return none
  catch e => rollbackTo s b; throw e

public def choice {α} (k : GrindContextM α) : GrindContextM (Except Exception α) := do
  let s ← get
  let b : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
  try return .ok (← k)
  catch e => rollbackTo s b; return .error e

/-! ## Pure reasoning: E-graph and solvers, no E-matching -/

private def egraphEqRaw? (a b : Expr) : GrindContextM (Option Expr) := do
  let s ← get
  let (r, g) ← liftGrind <| Meta.Grind.GoalM.run s.egoal do Meta.Grind.proveEq? a b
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
  if let some r ← FastProp.evalNatViaEGraph? (← get).egoal e then return some r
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
private def sameRecordProjGo (env : Environment) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match recordProjView? env a, recordProjView? env b with
    | some (s1, i1, t1, _), some (s2, i2, t2, _) =>
      s1 == s2 && i1 == i2 && (t1 == t2 || sameRecordProjGo env fuel t1 t2)
    | _, _ => false
private def sameRecordProj (env : Environment) (a b : Expr) : Bool :=
  sameRecordProjGo env 64 a b
private def foldRecordProjsGo (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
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
                  some (mkApp (mkConst projFn) (foldRecordProjsGo env fuel x))
                else none
              | none => none
            else none
          else none
        else none
      | _ => none
private def foldRecordProjs (env : Environment) (e : Expr) : Expr :=
  foldRecordProjsGo env 64 e
private def mkProjCongr (mkProj : Expr → Expr) (a b h : Expr) : MetaM Expr := do
  let aTy ← inferType a; let pa := mkProj a; let pTy ← inferType pa
  let uA ← getLevel aTy; let uP ← getLevel pTy
  let motive := mkLambda `x .default aTy (mkApp3 (mkConst ``Eq [uP]) pTy pa (mkProj (mkBVar 0)))
  let refl := mkApp2 (mkConst ``Eq.refl [uP]) pTy pa
  return mkApp6 (mkConst ``Eq.ndrec [Level.zero, uA]) aTy a motive refl b h
private def unfoldToRecordCtorGo (env : Environment) (sName : Name) :
    Nat → Expr → MetaM (Option (Array Expr × ConstructorVal))
  | 0, _ => return none
  | k + 1, cur => do
    if let .const cName _ := cur.getAppFn then
      if let some (.ctorInfo ci) := env.find? cName then
        let cArgs := cur.getAppArgs
        if ci.induct == sName && cArgs.size == ci.numParams + ci.numFields then
          return some (cArgs, ci)
        return none
    match ← withDefault (unfoldDefinition? cur) with
    | some cur' => unfoldToRecordCtorGo env sName k cur'.headBeta
    | none => return none
private def unfoldToRecordCtor? (env : Environment) (sName : Name) (cur0 : Expr)
    (steps : Nat := 8) : MetaM (Option (Array Expr × ConstructorVal)) :=
  unfoldToRecordCtorGo env sName steps cur0
@[noinline] private def finishProjArgs (env : Environment) (sName : Name) (projIdx : Nat)
    (mkProj : Expr → Expr) (fn : Expr) (mixed absVars absArgs : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let tAbs := mkAppN fn mixed
  let some (cArgs, ci) ← unfoldToRecordCtor? env sName tAbs 8 | return none
  if projIdx ≥ ci.numFields then return none
  let rhsAbs0 := cArgs[ci.numParams + projIdx]!
  let ctor := getStructureCtor env sName
  let rhsAbs1 ← match rhsAbs0 with
    | .proj pName pIdx x =>
      if pName == sName && pIdx == projIdx then
        if ctor.numParams == 0 && ctor.levelParams.isEmpty then pure (mkProj x)
        else if ← withNewMCtxDepth (isDefEq (← inferType x) (← inferType tAbs)) then
          pure (mkProj x)
        else pure rhsAbs0
      else pure rhsAbs0
    | _ => pure rhsAbs0
  let rhsAbs := foldRecordProjs env rhsAbs1
  let stepTy ← mkForallFVars absVars (← mkEq (mkProj tAbs) rhsAbs)
  let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
  let pf := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
  return some (rhsAbs.replaceFVars absVars absArgs, pf)
private def abstractProjArgsGo (env : Environment) (sName : Name) (projIdx : Nat)
    (mkProj : Expr → Expr) (fn : Expr) (args : Array Expr) (i : Nat) :
    Nat → Expr → Array Expr → Array Expr → Array Expr → MetaM (Option (Expr × Expr))
  | 0, _, mixed, absVars, absArgs =>
    finishProjArgs env sName projIdx mkProj fn mixed absVars absArgs
  | rem + 1, fnTy, mixed, absVars, absArgs => do
    if h : i < args.size then
      let .forallE n dom body _ ← whnfR fnTy | return none
      let arg := args[i]
      if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) then
        withLocalDeclD n dom fun v =>
          abstractProjArgsGo env sName projIdx mkProj fn args (i + 1) rem body
            (mixed.push v) (absVars.push v) (absArgs.push arg)
      else
        abstractProjArgsGo env sName projIdx mkProj fn args (i + 1) rem
          (body.instantiate1 arg) (mixed.push arg) absVars absArgs
    else finishProjArgs env sName projIdx mkProj fn mixed absVars absArgs
@[noinline] private def reduceRecordProjStep? (sName : Name) (projIdx : Nat)
    (mkProj : Expr → Expr) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv; let fn := t.getAppFn
  let .const fnName _ := fn | return none
  let args := t.getAppArgs
  if let some (.ctorInfo ci) := env.find? fnName then
    if ci.induct == sName && args.size == ci.numParams + ci.numFields &&
        projIdx < ci.numFields then
      let fi := ci.numParams + projIdx; let fv := args[fi]!; let fTy ← inferType fv
      let pf ← withLocalDeclD `vVar fTy fun vVar => do
        let tAbs := mkAppN fn (args.set! fi vVar)
        let stepTy ← mkForallFVars #[vVar] (← mkEq (mkProj tAbs) vVar)
        let stepPf ← mkLambdaFVars #[vVar] (← mkEqRefl vVar)
        return mkApp (mkLambda `step .default stepTy (mkApp (mkBVar 0) fv)) stepPf
      return some (fv, pf)
    return none
  abstractProjArgsGo env sName projIdx mkProj fn args 0 args.size (← inferType fn) #[] #[] #[]
private def unfoldFVarLets : Nat → Expr → MetaM Expr
  | 0, cur => pure cur
  | k + 1, cur => do
    let .fvar id := cur | return cur
    let some val ← id.getValue? | return cur
    unfoldFVarLets k val
@[noinline] private def reduceRecordProjChainStep
    (recP : Expr → Bool → Bool → MetaM (Option (Expr × Expr)))
    (e : Expr) (unfoldLets unfoldAfterStep : Bool) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let some (sName, projIdx, target, mkProj) := recordProjView? env e | return none
  let (t, hTarget?) ← match ← recP target unfoldLets unfoldAfterStep with
    | some (t', ht) => pure (t', some (← mkProjCongr mkProj target t' ht))
    | none => pure (target, none)
  if t.isMVar then return hTarget?.map fun h => (mkProj t, h)
  let tStep ← if unfoldLets && t.isFVar then unfoldFVarLets 8 t else pure t
  if tStep.isFVar || tStep.isMVar then return hTarget?.map fun h => (mkProj t, h)
  match ← reduceRecordProjStep? sName projIdx mkProj tStep with
  | some (val1, hStep0) =>
    let hStep ← if tStep == t then pure hStep0
      else mkExpectedTypeHint hStep0 (← mkEq (mkProj t) val1)
    let h1 ← match hTarget? with | some ht => mkEqTrans ht hStep | none => pure hStep
    match ← recP val1 (unfoldLets || unfoldAfterStep) unfoldAfterStep with
    | some (val2, h2) => return some (val2, ← mkEqTrans h1 h2)
    | none => return some (val1, h1)
  | none => return hTarget?.map fun h => (mkProj t, h)
private def reduceRecordProjChainGo : Nat → Expr → Bool → Bool → MetaM (Option (Expr × Expr))
  | 0, _, _, _ => return none
  | fuel + 1, e, u1, u2 => reduceRecordProjChainStep (reduceRecordProjChainGo fuel) e u1 u2

/-- Proof-producing reduction of struct projection chains over setters/constructors. -/
public def reduceRecordProjChainProof? (e : Expr) (fuel : Nat := 512)
    (unfoldLets : Bool := false) (unfoldAfterStep : Bool := false) :
    MetaM (Option (Expr × Expr)) :=
  reduceRecordProjChainGo fuel e unfoldLets unfoldAfterStep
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
                let x := vInt.getArg! 1; let wLit := e.getArg! 0; let kLit := bs.getArg! 0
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
private def findCtorBaseField (env : Environment) (sName : Name) (args : Array Expr)
    (numParams j : Nat) : Nat → Option Expr
  | 0 => none
  | r + 1 =>
    match recordProjView? env args[numParams + j]! with
    | some (pS, pIdx, base, _) =>
      if pS == sName && pIdx == j then some base
      else findCtorBaseField env sName args numParams (j + 1) r
    | none => findCtorBaseField env sName args numParams (j + 1) r
private def findArgOfStruct (sName : Name) (args : Array Expr) (i : Nat) :
    Nat → MetaM (Option Expr)
  | 0 => pure none
  | r + 1 => do
    if h : i < args.size then
      let argTy ← whnfR (← inferType args[i])
      if argTy.getAppFn.constName? == some sName then return some args[i]
      findArgOfStruct sName args (i + 1) r
    else pure none
private def findUpdateBaseGo (env : Environment) (sName : Name) :
    Nat → Expr → MetaM (Option (Expr × Expr))
  | fuel, t => do
    match t with
    | .letE _ _ val body _ =>
      match fuel with
      | 0 => return none
      | f + 1 => findUpdateBaseGo env sName f (body.instantiate1 val)
    | .fvar id =>
      match fuel with
      | 0 => return none
      | f + 1 =>
        let some val ← id.getValue? | return none
        findUpdateBaseGo env sName f val
    | _ =>
      let fn := t.getAppFn
      let .const fnName _ := fn | return none
      let args := t.getAppArgs
      if let some (.ctorInfo ci) := env.find? fnName then
        if ci.induct == sName && args.size == ci.numParams + ci.numFields then
          return (findCtorBaseField env sName args ci.numParams 0 ci.numFields).map (t, ·)
        return none
      return (← findArgOfStruct sName args 0 args.size).map (t, ·)
private def checkViewArgsMatchGo (env : Environment) (lArgs rArgs : Array Expr) (j : Nat) :
    Nat → MetaM Bool
  | 0 => pure true
  | r + 1 => do
    if h : j < lArgs.size then
      let la := lArgs[j]; let ra := rArgs[j]!
      if la == ra then checkViewArgsMatchGo env lArgs rArgs (j + 1) r
      else
        let la' := match ← reduceRecordProjChainProof? la (unfoldLets := true) with
          | some (x, _) => x | none => la
        let ra' := match ← reduceRecordProjChainProof? ra (unfoldLets := true) with
          | some (x, _) => x | none => ra
        if sameRecordProj env la' ra' then checkViewArgsMatchGo env lArgs rArgs (j + 1) r
        else pure false
    else pure true
@[noinline] private def finishSetterArgs (env : Environment) (viewAppFn : Expr) (sName : Name)
    (origT tUnfolded base sVar fn : Expr) (mixed absVars absArgs : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let tAbs := mkAppN fn mixed
  let some _ ← unfoldToRecordCtor? env sName tAbs | return none
  let lhsAbs := mkApp viewAppFn tAbs; let rhsAbs := mkApp viewAppFn sVar
  let some lhsUnf ← withDefault (unfoldDefinition? lhsAbs) | return none
  let some rhsUnf ← withDefault (unfoldDefinition? rhsAbs) | return none
  let lhsUnf := lhsUnf.headBeta; let rhsUnf := rhsUnf.headBeta
  unless lhsUnf.getAppFn == rhsUnf.getAppFn do return none
  let lArgs := lhsUnf.getAppArgs; let rArgs := rhsUnf.getAppArgs
  unless lArgs.size == rArgs.size do return none
  unless ← checkViewArgsMatchGo env lArgs rArgs 0 lArgs.size do return none
  let stepTy ← mkForallFVars absVars (← mkEq lhsAbs rhsAbs)
  let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
  let pf0 := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
  let res := mkApp viewAppFn base
  let pf ← if origT == tUnfolded then pure pf0
    else mkExpectedTypeHint pf0 (← mkEq (mkApp viewAppFn origT) res)
  return some (res, pf)
private def abstractSetterArgsGo (env : Environment) (viewAppFn : Expr) (sName : Name)
    (origT tUnfolded base sVar fn : Expr) (args : Array Expr) (i : Nat) :
    Nat → Expr → Array Expr → Array Expr → Array Expr → MetaM (Option (Expr × Expr))
  | 0, _, mixed, absVars, absArgs =>
    finishSetterArgs env viewAppFn sName origT tUnfolded base sVar fn mixed absVars absArgs
  | rem + 1, fnTy, mixed, absVars, absArgs => do
    if h : i < args.size then
      let .forallE n dom body _ ← whnfR fnTy | return none
      let arg := args[i]
      if arg == base then
        abstractSetterArgsGo env viewAppFn sName origT tUnfolded base sVar fn args (i + 1) rem
          (body.instantiate1 sVar) (mixed.push sVar) absVars absArgs
      else
        let projHit? := match recordProjView? env arg with
          | some (pS, _, pBase, mkP) =>
            if pS == sName && pBase == base then some (mkP sVar) else none
          | none => none
        match projHit? with
        | some argAbs =>
          abstractSetterArgsGo env viewAppFn sName origT tUnfolded base sVar fn args (i + 1) rem
            (body.instantiate1 argAbs) (mixed.push argAbs) absVars absArgs
        | none =>
          if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
              !isCtorVal env arg then
            withLocalDeclD n dom fun v =>
              abstractSetterArgsGo env viewAppFn sName origT tUnfolded base sVar fn args (i + 1) rem
                body (mixed.push v) (absVars.push v) (absArgs.push arg)
          else
            abstractSetterArgsGo env viewAppFn sName origT tUnfolded base sVar fn args (i + 1) rem
              (body.instantiate1 arg) (mixed.push arg) absVars absArgs
    else finishSetterArgs env viewAppFn sName origT tUnfolded base sVar fn mixed absVars absArgs
@[noinline] private def checkViewPreserved? (viewAppFn : Expr) (sName : Name)
    (origT tUnfolded base : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv; let sTy ← inferType base
  let fn := tUnfolded.getAppFn; let args := tUnfolded.getAppArgs
  withLocalDeclD `sVar sTy fun sVar => do
    abstractSetterArgsGo env viewAppFn sName origT tUnfolded base sVar fn args 0 args.size
      (← inferType fn) #[] #[sVar] #[base]
private def reduceDirectViewChainGo : Nat → Expr → MetaM (Option (Expr × Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    unless e.isApp do return none
    let env ← getEnv
    let some fnName := e.getAppFn.constName? | return none
    unless ← isRecordViewFn? env fnName do return none
    let t := e.appArg!
    let some sName := (← whnfR (← inferType t)).getAppFn.constName? | return none
    unless isRecordStruct env sName do return none
    let some (tUnf, base) ← findUpdateBaseGo env sName 8 t | return none
    let some (res, pf1) ← checkViewPreserved? e.appFn! sName t tUnf base | return none
    match ← reduceDirectViewChainGo fuel res with
    | some (res2, pf2) => return some (res2, ← mkEqTrans pf1 pf2)
    | none => return some (res, pf1)
private def recordProjPathGo (env : Environment) :
    Nat → Expr → Option (Name × List (Name × Nat) × Expr × (Expr → Expr))
  | 0, _ => none
  | fuel + 1, e =>
    match recordProjView? env e with
    | none => none
    | some (sName, idx, t, mkOuter) =>
      match recordProjPathGo env fuel t with
      | some (rootS, path, base, mkInner) =>
        some (rootS, path ++ [(sName, idx)], base, fun x => mkOuter (mkInner x))
      | none => some (sName, [(sName, idx)], t, mkOuter)
private def recordProjPath? (env : Environment) (e : Expr) := recordProjPathGo env 64 e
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
private def mkViewFieldCongrPf (sTy viewApp : Expr) (vStruct : Name) (vIdx : Nat)
    (mkPath : Expr → Expr) (lhs rhs eqPf : Expr) : MetaM Expr :=
  withLocalDeclD `x1 sTy fun x1 =>
    withLocalDeclD `x2 sTy fun x2 => do
      let vTy ← inferType (mkApp viewApp x1)
      let vEqTy ← mkEq (mkApp viewApp x1) (mkApp viewApp x2)
      withLocalDeclD `hv vEqTy fun hv => do
        let projLam := Expr.lam `v vTy (Expr.proj vStruct vIdx (.bvar 0)) .default
        let bodyPf ← mkCongrArg projLam hv
        let bodyPf' ← mkExpectedTypeHint bodyPf (← mkEq (mkPath x1) (mkPath x2))
        let lam ← mkLambdaFVars #[x1, x2, hv] bodyPf'
        return mkApp3 lam lhs rhs eqPf
private def mkProjEdgeEqPf (sTy : Expr) (mkPath : Expr → Expr) (e : DirectProjEdge)
    (rev : Bool) : MetaM Expr := do
  let midPf ← match e.step with
    | .direct pf => pure pf
    | .ctorField vTy vStruct vIdx eqPf =>
      mkCongrArg (Expr.lam `v vTy (Expr.proj vStruct vIdx (.bvar 0)) .default) eqPf
    | .viewField viewApp vStruct vIdx eqPf =>
      mkViewFieldCongrPf sTy viewApp vStruct vIdx mkPath e.lhs e.rhs eqPf
  let fwdPf ← pGet (← pTrans (← pSymm e.hl?) (← pTrans (some midPf) e.hr?)) (mkPath e.lhs)
  let fwdPf ← mkExpectedTypeHint fwdPf (← mkEq (mkPath e.lhs) (mkPath e.rhs))
  if rev then mkEqSymm fwdPf else pure fwdPf
private def addReducedProjPair (env : Environment) (outerStruct : Name) (lRaw rRaw : Expr)
    (step : ProjStepProof) (pEdges : Array DirectProjEdge) : MetaM (Array DirectProjEdge) := do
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
private def addViewFieldEdgesGo (env : Environment) (outerStruct : Name)
    (viewApp lhsB rhsB pf : Expr) (vStruct : Name) (args : Array Expr) (numParams j : Nat) :
    Nat → Array DirectProjEdge → Array DirectProjEdge
  | 0, acc => acc
  | r + 1, acc =>
    let acc' := match recordProjPath? env args[numParams + j]! with
      | some (pS, pathF, _, _) =>
        if pS == outerStruct then
          acc.push { path := pathF, lhs := lhsB, rhs := rhsB,
                     step := .viewField viewApp vStruct j pf }
        else acc
      | none => acc
    addViewFieldEdgesGo env outerStruct viewApp lhsB rhsB pf vStruct args numParams (j + 1) r acc'
private def addCtorFieldEdgesGo (env : Environment) (outerStruct : Name) (eqTy proof : Expr)
    (vStruct : Name) (lArgs rArgs : Array Expr) (numParams j : Nat) :
    Nat → Array DirectProjEdge → MetaM (Array DirectProjEdge)
  | 0, acc => pure acc
  | r + 1, acc => do
    let acc' ← addReducedProjPair env outerStruct lArgs[numParams + j]! rArgs[numParams + j]!
      (.ctorField eqTy vStruct j proof) acc
    addCtorFieldEdgesGo env outerStruct eqTy proof vStruct lArgs rArgs numParams (j + 1) r acc'
private def pushViewEq (env : Environment) (outerStruct : Name) (ty proof : Expr)
    (edges : Array ViewEdge × Array DirectProjEdge) :
    MetaM (Array ViewEdge × Array DirectProjEdge) := do
  let tyW ← unfoldEqAlias? ty
  let some (eqTy, l0, r0) := tyW.eq? | return edges
  let (vEdges0, pEdges0) := edges
  let (lv, hlv?) ← match ← reduceDirectViewChainGo 16 l0 with
    | some (x, h) => pure (x, some h) | none => pure (l0, none)
  let (rv, hrv?) ← match ← reduceDirectViewChainGo 16 r0 with
    | some (x, h) => pure (x, some h) | none => pure (r0, none)
  if lv.isApp && rv.isApp && lv.appFn! == rv.appFn! then
    if let some vn := lv.getAppFn.constName? then
      if ← isRecordViewFn? env vn then
        if (← whnfR (← inferType lv.appArg!)).getAppFn.constName? == some outerStruct then
          let pf ← pGet (← pTrans (← pSymm hlv?) (← pTrans (some proof) hrv?)) lv
          let lhsB := lv.appArg!; let rhsB := rv.appArg!
          let vEdges := vEdges0.push
            { viewFn := vn, viewApp := lv.appFn!, lhs := lhsB, rhs := rhsB, pf }
          let pEdges ← if lhsB != rhsB then
              match ← withDefault (unfoldDefinition? lv) with
              | some unf =>
                let unf := unf.headBeta
                match unf.getAppFn.constName?.bind env.find? with
                | some (.ctorInfo ci) =>
                  pure (addViewFieldEdgesGo env outerStruct lv.appFn! lhsB rhsB pf ci.induct
                    unf.getAppArgs ci.numParams 0 ci.numFields pEdges0)
                | _ => pure pEdges0
              | none => pure pEdges0
            else pure pEdges0
          return (vEdges, pEdges)
  if let some (.ctorInfo ci) := l0.getAppFn.constName?.bind env.find? then
    if isStructure env ci.induct && !isClass env ci.induct &&
        r0.isAppOfArity ci.name (ci.numParams + ci.numFields) &&
        l0.getAppNumArgs == ci.numParams + ci.numFields then
      let pEdges ← addCtorFieldEdgesGo env outerStruct eqTy proof ci.induct
        l0.getAppArgs r0.getAppArgs ci.numParams 0 ci.numFields pEdges0
      return (vEdges0, pEdges)
  let pEdges ← addReducedProjPair env outerStruct l0 r0 (.direct proof) pEdges0
  return (vEdges0, pEdges)
private def collectStructFieldHyps (sName : Name) (proof : Expr)
    (recH : Expr → Expr → (Array ViewEdge × Array DirectProjEdge) →
      MetaM (Array ViewEdge × Array DirectProjEdge))
    (j : Nat) : Nat → (Array ViewEdge × Array DirectProjEdge) →
    MetaM (Array ViewEdge × Array DirectProjEdge)
  | 0, acc => pure acc
  | r + 1, acc => do
    let projPf := Expr.proj sName j proof
    let projTy ← instExpr (← inferType projPf)
    let acc' ← if ← isProp projTy then recH projTy projPf acc else pure acc
    collectStructFieldHyps sName proof recH (j + 1) r acc'
private def collectViewHypGo (env : Environment) (outerStruct : Name) :
    Nat → Expr → Expr → (Array ViewEdge × Array DirectProjEdge) →
    MetaM (Array ViewEdge × Array DirectProjEdge)
  | depth, ty, proof, edges => do
    if ty.isAppOfArity ``Eq 3 then return ← pushViewEq env outerStruct ty proof edges
    match depth with
    | d + 1 =>
      if let .const sName _ := ty.getAppFn then
        if isStructure env sName && !isClass env sName then
          let ctor := getStructureCtor env sName
          if ctor.numFields ≤ 16 && arrAny ty.getAppArgs (·.isFVar) then
            return ← collectStructFieldHyps sName proof
              (collectViewHypGo env outerStruct d) 0 ctor.numFields edges
    | 0 => pure ()
    pushViewEq env outerStruct ty proof edges
@[noinline] private def collectViewEdges (outerStruct : Name) :
    GrindContextM (Array ViewEdge × Array DirectProjEdge) := withCtx do
  let env ← getEnv; let lctx ← getLCtx
  foldLCtxMeta lctx ((#[] : Array ViewEdge), (#[] : Array DirectProjEdge)) fun edges d => do
    let ty ← instExpr d.type
    if ty.hasExprMVar || mentionsMemOrWp ty then return edges
    unless ← isProp ty do return edges
    collectViewHypGo env outerStruct 2 ty d.toExpr edges
private def findViewEqBfsStep (viewFn : Name) (edges : Array ViewEdge) (baseA baseB cur : Expr)
    (pf? : Option Expr) (i : Nat) :
    Nat → Array Expr → Array (Expr × Option Expr) →
    MetaM (Sum Expr (Array Expr × Array (Expr × Option Expr)))
  | 0, vis, q => pure (.inr (vis, q))
  | r + 1, vis, q => do
    if h : i < edges.size then
      let e := edges[i]
      if e.viewFn == viewFn && (e.lhs == cur || e.rhs == cur) then
        let (nxt, edgePf) ←
          if e.lhs == cur then pure (e.rhs, e.pf) else pure (e.lhs, ← mkEqSymm e.pf)
        let stepPf ← pGet (← pTrans pf? (some edgePf)) (mkApp e.viewApp baseA)
        if nxt == baseB then return .inl stepPf
        let (vis', q') := if arrAny vis (· == nxt) then (vis, q)
          else (vis.push nxt, q.push (nxt, some stepPf))
        findViewEqBfsStep viewFn edges baseA baseB cur pf? (i + 1) r vis' q'
      else findViewEqBfsStep viewFn edges baseA baseB cur pf? (i + 1) r vis q
    else pure (.inr (vis, q))
private def findViewEqBfsLoop (viewFn : Name) (edges : Array ViewEdge) (baseA baseB : Expr)
    (head : Nat) : Nat → Array Expr → Array (Expr × Option Expr) → MetaM (Option Expr)
  | 0, _, _ => pure none
  | rem + 1, vis, q => do
    if h : head < q.size then
      let (cur, pf?) := q[head]
      match ← findViewEqBfsStep viewFn edges baseA baseB cur pf? 0 edges.size vis q with
      | .inl pf => pure (some pf)
      | .inr (vis', q') => findViewEqBfsLoop viewFn edges baseA baseB (head + 1) rem vis' q'
    else pure none
private def findViewEqBfs? (viewFn : Name) (edges : Array ViewEdge) (baseA baseB : Expr) :
    MetaM (Option Expr) :=
  if baseA == baseB then pure none
  else findViewEqBfsLoop viewFn edges baseA baseB 0 (edges.size + 1) #[baseA] #[(baseA, none)]
private def findProjEqBfsStep (path : List (Name × Nat)) (edges : Array DirectProjEdge)
    (baseB cur : Expr) (chain : Array (DirectProjEdge × Bool)) (i : Nat) :
    Nat → Array Expr → Array (Expr × Array (DirectProjEdge × Bool)) →
    Sum (Array (DirectProjEdge × Bool)) (Array Expr × Array (Expr × Array (DirectProjEdge × Bool)))
  | 0, vis, q => .inr (vis, q)
  | r + 1, vis, q =>
    if h : i < edges.size then
      let e := edges[i]
      if e.path == path && (e.lhs == cur || e.rhs == cur) then
        let (nxt, rev) := if e.lhs == cur then (e.rhs, false) else (e.lhs, true)
        let nc := chain.push (e, rev)
        if nxt == baseB then .inl nc
        else
          let (vis', q') := if arrAny vis (· == nxt) then (vis, q)
            else (vis.push nxt, q.push (nxt, nc))
          findProjEqBfsStep path edges baseB cur chain (i + 1) r vis' q'
      else findProjEqBfsStep path edges baseB cur chain (i + 1) r vis q
    else .inr (vis, q)
private def findProjEqBfsLoop (path : List (Name × Nat)) (edges : Array DirectProjEdge)
    (baseB : Expr) (head : Nat) :
    Nat → Array Expr → Array (Expr × Array (DirectProjEdge × Bool)) →
    Option (Array (DirectProjEdge × Bool))
  | 0, _, _ => none
  | rem + 1, vis, q =>
    if h : head < q.size then
      let (cur, chain) := q[head]
      match findProjEqBfsStep path edges baseB cur chain 0 edges.size vis q with
      | .inl win => some win
      | .inr (vis', q') => findProjEqBfsLoop path edges baseB (head + 1) rem vis' q'
    else none
private def findProjEqBfs? (sTy : Expr) (path : List (Name × Nat)) (mkPath : Expr → Expr)
    (edges : Array DirectProjEdge) (baseA baseB : Expr) : MetaM (Option Expr) := do
  if baseA == baseB then return none
  let some winChain :=
    findProjEqBfsLoop path edges baseB 0 (edges.size + 1) #[baseA] #[(baseA, #[])] | return none
  let pf? ← arrFoldMeta winChain (none : Option Expr) fun pf? (e, rev) => do
    pTrans pf? (some (← mkProjEdgeEqPf sTy mkPath e rev))
  return some (← pGet pf? (mkPath baseA))
private def proveViewAppEq? (a b : Expr) : GrindContextM (Option Expr) := withCtx do
  let env ← getEnv
  let (a', ha?) ← match ← reduceDirectViewChainGo 16 a with
    | some (x, h) => pure (x, some h) | none => pure (a, none)
  let (b', hb?) ← match ← reduceDirectViewChainGo 16 b with
    | some (x, h) => pure (x, some h) | none => pure (b, none)
  if a' == b' then return some (← pGet (← pTrans ha? (← pSymm hb?)) a)
  unless a'.isApp && b'.isApp && a'.appFn! == b'.appFn! do return none
  let some vn := a'.getAppFn.constName? | return none
  unless ← isRecordViewFn? env vn do return none
  let some sName := (← whnfR (← inferType a'.appArg!)).getAppFn.constName? | return none
  let (edges, _) ← collectViewEdges sName
  let some hView ← findViewEqBfs? vn edges a'.appArg! b'.appArg! | return none
  return some (← pGet (← pTrans ha? (← pTrans (some hView) (← pSymm hb?))) a)
private def findViewProjFieldIdx (env : Environment) (args : Array Expr) (numParams : Nat)
    (targetP : Expr) (j : Nat) : Nat → Option Nat
  | 0 => none
  | r + 1 =>
    if sameRecordProj env args[numParams + j]! targetP then some j
    else findViewProjFieldIdx env args numParams targetP (j + 1) r
private def proveProjViaViewEdgesGo (env : Environment) (sTy : Expr) (mkPath : Expr → Expr)
    (edges : Array ViewEdge) (a b baseA baseB : Expr) (i : Nat) :
    Nat → Array Name → MetaM (Option Expr)
  | 0, _ => pure none
  | r + 1, seenViews => do
    if h : i < edges.size then
      let e := edges[i]
      if arrAny seenViews (· == e.viewFn) then
        proveProjViaViewEdgesGo env sTy mkPath edges a b baseA baseB (i + 1) r seenViews
      else
        let seenViews := seenViews.push e.viewFn
        let fieldIdx? ← withLocalDeclD `x sTy fun x => do
          let some unf ← withDefault (unfoldDefinition? (mkApp e.viewApp x)) | return none
          let unf := unf.headBeta
          let some (.ctorInfo ci) := unf.getAppFn.constName?.bind env.find? | return none
          return (findViewProjFieldIdx env unf.getAppArgs ci.numParams
            (mkPath x) 0 ci.numFields).map (ci.induct, ·)
        match fieldIdx? with
        | some (vStruct, vIdx) =>
          match ← findViewEqBfs? e.viewFn edges baseA baseB with
          | some hView =>
            let pf ← mkViewFieldCongrPf sTy e.viewApp vStruct vIdx mkPath baseA baseB hView
            return some (← mkExpectedTypeHint pf (← mkEq a b))
          | none =>
            proveProjViaViewEdgesGo env sTy mkPath edges a b baseA baseB (i + 1) r seenViews
        | none =>
          proveProjViaViewEdgesGo env sTy mkPath edges a b baseA baseB (i + 1) r seenViews
    else pure none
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
  proveProjViaViewEdgesGo env sTy mkPath edges a b baseA baseB 0 edges.size #[]

/-- Bounded Grind config for address-equality and offset-bound queries (no E-matching or splits). -/
public def addrGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    hom := true, ematch := 0, branches := 0, splits := 0, splitIte := false, splitMatch := false,
    splitIndPred := false, splitImp := false, ext := false, funext := false, mbtc := false }
@[noinline] private def tryReduceProjEq? (prop a b : Expr) (wrapW : Expr → MetaM Expr)
    (cacheable : Bool) (fallback : Expr → Expr → GrindContextM (Option (Option Expr))) :
    GrindContextM (Option (Option Expr)) := do
  let (a'?, b'?) ← withCtx do
    pure (← reduceRecordProjOrDecodeProof? a, ← reduceRecordProjOrDecodeProof? b)
  if a'?.isSome || b'?.isSome then
    let (a', ha?) := match a'? with | some (x, h) => (x, some h) | none => (a, none)
    let (b', hb?) := match b'? with | some (x, h) => (x, some h) | none => (b, none)
    let finish (tag : String) (hMid? : Option Expr) : GrindContextM (Option (Option Expr)) := do
      let pf ← withCtx do
        let p ← match hMid? with
          | some hm => pTrans ha? (← pTrans (some hm) (← pSymm hb?))
          | none => pTrans ha? (← pSymm hb?)
        wrapW (← pGet p a)
      return some (some (← shareCheckMemo tag prop pf cacheable))
    if a' == b' then return ← finish "reduceProj" none
    if sameRecordProj (← getEnv) a' b' then
      let hMid ← withCtx (mkExpectedTypeHint (← mkEqRefl b') (← mkEq a' b'))
      return ← finish "reduceProj" (some hMid)
    if let some hMid ← proveProjViaViewEq? a' b' then
      return ← finish "reduceProjView" (some hMid)
    if a' != a || b' != b then
      match ← fallback a' b' with
      | some hMid? => return ← finish "reduceProj" hMid?
      | none => return some none
    return none
  else if let some pf ← proveProjViaViewEq? a b then
    let pf ← withCtx (wrapW pf)
    return some (some (← shareCheckMemo "reduceProjView" prop pf cacheable))
  return none
@[noinline] private def runCoreConfig (prop : Expr)
    (mkCfg : Lean.Grind.Config → Lean.Grind.Config) : GrindContextM (Option Expr) := do
  Core.checkSystem "framecalc.solver"
  let s ← get
  let p ← mkFreshExprMVarAt s.lctx s.insts prop
  let g := { s.egoal with mvarId := p.mvarId! }
  let ka := fun _ => throwError "framecalc: solver action not applicable"
  let kp := fun goal => return Meta.Grind.ActionResult.stuck [goal]
  let ok ← try
    withReader (fun c => { c with ctx.config := mkCfg c.ctx.config }) <|
    liftGrind do
      match ← (Meta.Grind.Action.intros 0 >> Meta.Grind.Action.assertAll) g ka kp with
      | .closed _ => return true
      | .stuck [g] =>
        Core.checkSystem "framecalc.solver"
        return (← Meta.Grind.solve g).isNone
      | .stuck _ => return false
    catch _ => pure false
  Core.checkSystem "framecalc.solver"
  unless ok do return none
  let pf ← instExprGC p
  if pf.hasExprMVar then return none
  return some (← share pf)
@[noinline] private def bumpAddrGrind (which : Nat) : GrindContextM Unit :=
  recordAddrStat fun st =>
    { st with
      addrGrindSolved := st.addrGrindSolved + if which == 0 then 1 else 0
      addrGrindRescued := st.addrGrindRescued + if which == 1 then 1 else 0
      addrGrindFailed := st.addrGrindFailed + if which == 2 then 1 else 0 }
@[noinline] private def solverProveCore? (prop : Expr) (mode : SolverMode) :
    GrindContextM (Option Expr) := do
  Core.checkSystem "framecalc.solver"
  let caller := (← get).solverCaller
  recordAddrStat fun st => st.bumpSolver caller
  let generalCfg (c : Lean.Grind.Config) : Lean.Grind.Config :=
    { c with ematch := 0, splits := min c.splits 8, branches := min c.branches 256 }
  let addrFallbackCfg (c : Lean.Grind.Config) : Lean.Grind.Config :=
    { c with ematch := 0, splits := min c.splits 6, branches := min c.branches 128 }
  match mode with
  | .general => runCoreConfig prop generalCfg
  | .addr =>
    let opts ← getOptions
    let boundedFirst := framecalc.addr.boundedFirst.get opts
    let allowFull := framecalc.addr.fullSolverFallback.get opts
    if boundedFirst || !allowFull then
      if let some pf ← runCoreConfig prop (addrGrindConfig ·) then
        bumpAddrGrind 0; return some pf
    if allowFull then
      if let some pf ← runCoreConfig prop addrFallbackCfg then
        bumpAddrGrind (if boundedFirst then 1 else 0)
        if boundedFirst then
          traceGC `framecalc.addr fun _ =>
            pure m!"fullSolverFallback rescued ({repr caller}): {prop}"
        return some pf
    bumpAddrGrind 2; return none
@[noinline] private def tryFastPropSession? (prop : Expr) (cacheable : Bool) :
    GrindContextM (Option (Option Expr)) := do
  unless (← get).cfg.fastProp do return none
  let some (ok, pf) ← FastProp.fastProp? (← get).egoal prop | return none
  if ok then
    checkPf "fastProp" pf prop
    let pf ← share pf
    traceGC `framecalc.solver fun _ => pure m!"fast: {prop}"
    if cacheable then memoInsert prop pf
    return some (some pf)
  else
    checkPf "fastProp (refuted)" pf (mkNot prop)
    traceGC `framecalc.solver fun _ => pure m!"fast (refuted): {prop}"
    if cacheable then failedInsert prop
    return some none
@[noinline] private def solverProveNoProj? (prop : Expr) (mode : SolverMode) (checkMemo : Bool) :
    GrindContextM (Option Expr) := do
  let cacheable := !prop.hasExprMVar
  if checkMemo && cacheable then
    if let some pf ← memoLookup? prop true then
      traceGC `framecalc.solver fun _ => pure m!"memo: {prop}"
      return some pf
    if (← get).failed.contains prop then
      recordAddrStat fun st => { st with failedHits := st.failedHits + 1 }
      traceGC `framecalc.solver fun _ => pure m!"memo (failed): {prop}"
      return none
  if let some r ← tryFastPropSession? prop cacheable then return r
  if (← get).pendingDecls?.isSome then
    ensureInternalised
    if let some r ← tryFastPropSession? prop cacheable then return r
  let r ← withTraceGC `framecalc.solver (fun
    | .ok (some _) => withCtx <| addMessageContext m!"proved: {prop}"
    | _ => withCtx <| addMessageContext m!"failed: {prop}") do
    solverProveCore? prop mode
  if cacheable then
    match r with | some pf => memoInsert prop pf | none => failedInsert prop
  return r

/-- Prove a pure proposition by contradiction on a copy of the E-graph with Grind's search
(normaliser, `[grind hom]` rules, ring, CutSat, case splits) and E-matching off. -/
public def solverProve? (prop : Expr) (mode : SolverMode := .general) :
    GrindContextM (Option Expr) := do
  let prop ← instExprGC prop
  let cacheable := !prop.hasExprMVar
  if cacheable then
    if let some pf ← memoLookup? prop true then
      traceGC `framecalc.solver fun _ => pure m!"memo: {prop}"
      return some pf
    if (← get).failed.contains prop then
      recordAddrStat fun st => { st with failedHits := st.failedHits + 1 }
      traceGC `framecalc.solver fun _ => pure m!"memo (failed): {prop}"
      return none
  let propW ← if prop.isAppOfArity ``Eq 3 then pure prop else withCtx do
    let u ← unfoldEqAlias? prop
    if u.isAppOfArity ``Eq 3 then pure u else whnfR prop
  if let some (_, a, b) := propW.eq? then
    let wrapW (pf : Expr) : MetaM Expr :=
      if propW == prop then pure pf else mkExpectedTypeHint pf prop
    if let some pf ← proveViewAppEq? a b then
      let pf ← withCtx (wrapW pf)
      return some (← shareCheckMemo "reduceView" prop pf cacheable)
    if let some res ← tryReduceProjEq? prop a b wrapW cacheable (fun a' b' => do
        let prop' ← withCtx (mkEq a' b')
        match ← solverProveNoProj? prop' mode true with
        | some pf' => return some (some pf')
        | none =>
          if cacheable then failedInsert prop
          return none) then
      return res
  solverProveNoProj? prop mode false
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
private def addSliceSubtermsGo : Nat → Array Expr → Expr → Array Expr
  | 0, out, _ => out
  | fuel + 1, out, e =>
    let out := if arrAny out (· == e) then out else out.push e
    if e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 then
      addSliceSubtermsGo fuel out (e.getArg! 2)
    else out
private inductive SetterUpdate where
  | direct (idx : Nat)
  | nested (idx : Nat) (innerFn : Expr)
private def scanSetterFieldsGo (env : Environment) (sName : Name) (sVar vVar : Expr)
    (cArgs : Array Expr) (i : Nat) : Nat → Option SetterUpdate → Option SetterUpdate
  | 0, upd? => upd?
  | r + 1, upd? =>
    if h : i < cArgs.size then
      let u := cArgs[i]
      let isSProj (idx0 : Nat) (e0 : Expr) : Bool :=
        match recordProjView? env e0 with
        | some (sn, idx, t, _) => sn == sName && idx == idx0 && t == sVar
        | none => false
      if isSProj i u then scanSetterFieldsGo env sName sVar vVar cArgs (i + 1) r upd?
      else if upd?.isSome then none
      else if u == vVar then
        scanSetterFieldsGo env sName sVar vVar cArgs (i + 1) r (some (.direct i))
      else if u.isApp && u.appArg! == vVar && u.appFn!.isApp && isSProj i u.appFn!.appArg! then
        let innerFn := u.appFn!.appFn!
        if innerFn.containsFVar sVar.fvarId! || innerFn.containsFVar vVar.fvarId! then none
        else scanSetterFieldsGo env sName sVar vVar cArgs (i + 1) r (some (.nested i innerFn))
      else none
    else upd?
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
      let some (cArgs, ci) ← unfoldToRecordCtor? env sName (mkApp2 fn sVar vVar) 8 | return none
      if ci.numParams != 0 || cArgs.size != ci.numFields then return none
      let some upd := scanSetterFieldsGo env sName sVar vVar cArgs 0 cArgs.size none | return none
      return some (vTy, upd)
private def ctorFieldTypes? (ctor : ConstructorVal) : Option (Array Expr) :=
  let rec go (k : Nat) (ty : Expr) (acc : Array Expr) : Option (Array Expr) :=
    match k, ty with
    | 0, _ => some acc
    | k + 1, .forallE _ dom body _ =>
      if body.hasLooseBVar 0 then none else go k body (acc.push dom)
    | _, _ => none
  go ctor.numFields ctor.type #[]
private def applySetterUpd (fs : Array Expr) (upd : SetterUpdate) (v : Expr) : Array Expr :=
  match upd with
  | .direct idx => fs.set! idx v
  | .nested idx innerFn => fs.set! idx (mkApp2 innerFn fs[idx]! v)
private def collectSetterStepsGo (env : Environment) (sName : Name) (sTy : Expr) :
    Nat → Expr → Array (Name × Option (Expr × SetterUpdate)) →
    Array (Expr × Expr × Expr × SetterUpdate) →
    MetaM (Expr × Array (Expr × Expr × Expr × SetterUpdate))
  | 0, cur, _, revSteps => pure (cur, revSteps)
  | k + 1, cur, cache, revSteps => do
    unless cur.isApp && cur.appFn!.isApp do return (cur, revSteps)
    let fn := cur.appFn!.appFn!
    let .const fnName _ := fn | return (cur, revSteps)
    let hit? := arrFindSome cache fun p => if p.1 == fnName then some p.2 else none
    let (res?, cache) ← match hit? with
      | some r => pure (r, cache)
      | none =>
        let r ← analyzeSetter2? env sName sTy fn
        pure (r, cache.push (fnName, r))
    let some (vTy, upd) := res? | return (cur, revSteps)
    collectSetterStepsGo env sName sTy k cur.appFn!.appArg! cache
      (revSteps.push (fn, cur.appArg!, vTy, upd))
@[noinline] private def finishSetterChunk (mkC : Expr) (absVars absArgs : Array Expr)
    (lhsAcc : Expr) (rhsFields : Array Expr) : MetaM Expr := do
  let rhsAbs := mkAppN mkC rhsFields
  let stepTy ← mkForallFVars absVars (← mkEq lhsAcc rhsAbs)
  let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
  return mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
private def buildSetterChunkGo (mkC : Expr) (chunk : Array (Expr × Expr × Expr × SetterUpdate))
    (idx : Nat) : Nat → Array Expr → Array Expr → Expr → Array Expr → MetaM Expr
  | 0, absVars, absArgs, lhsAcc, rhsFields =>
    finishSetterChunk mkC absVars absArgs lhsAcc rhsFields
  | rem + 1, absVars, absArgs, lhsAcc, rhsFields => do
    if h : idx < chunk.size then
      let (fn, vArg, vTy, upd) := chunk[idx]
      withLocalDeclD `vVar vTy fun vVar =>
        buildSetterChunkGo mkC chunk (idx + 1) rem (absVars.push vVar) (absArgs.push vArg)
          (mkApp2 fn lhsAcc vVar) (applySetterUpd rhsFields upd vVar)
    else finishSetterChunk mkC absVars absArgs lhsAcc rhsFields
private def absAllFieldsGo (mkC : Expr) (fieldTys : Array Expr)
    (chunk : Array (Expr × Expr × Expr × SetterUpdate)) (i : Nat) :
    Nat → Array Expr → Array Expr → Array Expr → MetaM Expr
  | 0, absVars, absArgs, fs =>
    buildSetterChunkGo mkC chunk 0 chunk.size absVars absArgs (mkAppN mkC fs) fs
  | rem + 1, absVars, absArgs, fs => do
    if h : i < fs.size then
      withLocalDeclD `fVar fieldTys[i]! fun fVar =>
        absAllFieldsGo mkC fieldTys chunk (i + 1) rem
          (absVars.push fVar) (absArgs.push fs[i]) (fs.set! i fVar)
    else buildSetterChunkGo mkC chunk 0 chunk.size absVars absArgs (mkAppN mkC fs) fs
private def flattenChunksGo (sName : Name) (sTy mkC : Expr) (numFields : Nat)
    (fieldTys : Array Expr) (steps : Array (Expr × Expr × Expr × SetterUpdate))
    (base : Expr) (baseIsMk : Bool) (start : Nat) :
    Nat → Array Expr → Option Expr → MetaM (Array Expr × Option Expr)
  | 0, curFields, curPf? => pure (curFields, curPf?)
  | rem + 1, curFields, curPf? => do
    if start ≥ steps.size then return (curFields, curPf?)
    let stop := min (start + 16) steps.size
    let chunk := steps[start:stop].toArray
    let hLift? ← match curPf? with
      | none => pure none
      | some hPrev =>
        some <$> arrFoldMeta chunk hPrev fun h (fn, vArg, _, _) => do
          mkCongrFun (← mkCongrArg fn h) vArg
    let nextFields := arrFold chunk curFields fun fs (_, vArg, _, upd) => applySetterUpd fs upd vArg
    let hChunk ←
      if start == 0 && !baseIsMk then
        withLocalDeclD `sVar sTy fun sVar =>
          buildSetterChunkGo mkC chunk 0 chunk.size #[sVar] #[base] sVar
            ((Array.range numFields).map (Expr.proj sName · sVar))
      else absAllFieldsGo mkC fieldTys chunk 0 curFields.size #[] #[] curFields
    let nextPf ← match hLift? with
      | some hl => mkEqTrans hl hChunk
      | none => pure hChunk
    flattenChunksGo sName sTy mkC numFields fieldTys steps base baseIsMk stop rem
      nextFields (some nextPf)
@[noinline] private def flattenSetterChainProof? (sName : Name) (us : List Level) (sTy e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let env ← getEnv; let ctor := getStructureCtor env sName
  if ctor.numParams != 0 || !ctor.levelParams.isEmpty then return none
  let some fieldTys := ctorFieldTypes? ctor | return none
  let (base, revSteps) ← collectSetterStepsGo env sName sTy 512 e #[] #[]
  if revSteps.isEmpty then return none
  let steps := revSteps.reverse
  let mkC := mkConst ctor.name us
  let baseIsMk := base.isAppOfArity ctor.name ctor.numFields
  let initFields : Array Expr :=
    if baseIsMk then base.getAppArgs else (Array.range ctor.numFields).map (Expr.proj sName · base)
  let (curFields, curPf?) ← flattenChunksGo sName sTy mkC ctor.numFields fieldTys steps base
    baseIsMk 0 (steps.size + 1) initFields none
  let some finalPf := curPf? | return none
  return some (mkAppN mkC curFields, finalPf)
private def proveStructFieldsGo (env : Environment)
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (lArgs rArgs : Array Expr) (useSolver allowListFallback : Bool) (i : Nat) :
    Nat → Expr → Bool → GrindContextM (Option (Expr × Bool))
  | 0, pf, anyPf => pure (some (pf, anyPf))
  | rem + 1, pf, anyPf => do
    if h : i < lArgs.size then
      let ai := lArgs[i]; let bi := rArgs[i]!
      if ai == bi || sameRecordProj env ai bi then
        proveStructFieldsGo env proveEq lArgs rArgs useSolver allowListFallback
          (i + 1) rem (← mkCongrFun pf ai) anyPf
      else
        let (ai', hai?) ← match ← reduceRecordProjChainProof? ai (unfoldLets := true) with
          | some (x, h) => pure (x, some h) | none => pure (ai, none)
        let (bi', hbi?) ← match ← reduceRecordProjChainProof? bi (unfoldLets := true) with
          | some (x, h) => pure (x, some h) | none => pure (bi, none)
        let (pf', anyPf') ←
          if ai' == bi' then
            match ← pTrans hai? (← pSymm hbi?) with
            | none => pure (← mkCongrFun pf ai, anyPf)
            | some h => pure (← mkCongr pf h, true)
          else if sameRecordProj env ai' bi' then
            let hMid ← mkExpectedTypeHint (← mkEqRefl bi') (← mkEq ai' bi')
            let hField ← pGet (← pTrans hai? (← pTrans (some hMid) (← pSymm hbi?))) ai
            pure (← mkCongr pf hField, anyPf || hai?.isSome || hbi?.isSome)
          else
            let some h? ← proveEq ai' bi' useSolver allowListFallback | return none
            match ← pTrans hai? (← pTrans h? (← pSymm hbi?)) with
            | none => pure (← mkCongrFun pf ai, anyPf)
            | some h => pure (← mkCongr pf h, true)
        proveStructFieldsGo env proveEq lArgs rArgs useSolver allowListFallback
          (i + 1) rem pf' anyPf'
    else pure (some (pf, anyPf))

/-- Prove equality of two terms of a Lean `structure` type without unfolding outer `toBytes`
wrappers, never calling `withDefault isDefEq` across setter chains (avoiding `Nat.ble`
recursion-depth crashes). -/
@[noinline] private def proveStructEq?
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (lhs rhs : Expr) (useSolver : Bool) (allowListFallback : Bool := true) :
    GrindContextM (Option Pf) := do
  if (lhs.isFVar || lhs.isMVar) && (rhs.isFVar || rhs.isMVar) then return none
  let ty ← whnfR (← inferType lhs)
  let .const sName us := ty.getAppFn | return none
  let env ← getEnv
  unless isRecordStruct env sName do return none
  let (lhs', hl1?) ← match ← reduceRecordProjChainProof? lhs (unfoldLets := true) with
    | some (x, h) => pure (x, some h) | none => pure (lhs, none)
  let (rhs', hr1?) ← match ← reduceRecordProjChainProof? rhs (unfoldLets := true) with
    | some (x, h) => pure (x, some h) | none => pure (rhs, none)
  if lhs' == rhs' then
    return some (← (← pTrans hl1? (← pSymm hr1?)).mapM share)
  let (lhs', hl?) ← match ← flattenSetterChainProof? sName us ty lhs' with
    | some (x, h) => pure (x, ← pTrans hl1? (some h)) | none => pure (lhs', hl1?)
  let (rhs', hr?) ← match ← flattenSetterChainProof? sName us ty rhs' with
    | some (x, h) => pure (x, ← pTrans hr1? (some h)) | none => pure (rhs', hr1?)
  if lhs' == rhs' then
    return some (← (← pTrans hl? (← pSymm hr?)).mapM share)
  if ← withNewMCtxDepth (withReducible (isDefEq lhs' rhs')) then
    return some (← (← pTrans hl? (← pSymm hr?)).mapM share)
  let ctor := getStructureCtor env sName
  let lW ← withDefault (whnf lhs'); let rW ← withDefault (whnf rhs')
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
  let pf0 ← mkEqRefl (mkAppN (mkConst ctor.name us) lArgs[:ctor.numParams])
  let some (pf, anyPf) ← proveStructFieldsGo env proveEq lArgs rArgs useSolver allowListFallback
    ctor.numParams (lArgs.size - ctor.numParams) pf0 false | return none
  if !anyPf && hl?.isNone && hr?.isNone then return some none
  let midPf ← mkExpectedTypeHint pf (← mkEq lhs' rhs')
  let totalPf ← pGet (← pTrans hl? (← pTrans (some midPf) (← pSymm hr?))) lhs
  return some (some (← share totalPf))
private def proveSliceCongrGo
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (rootMap? : Option (Array (Expr × Expr))) : Nat → Expr → Expr → GrindContextM (Option Pf)
  | 0, _, _ => pure none
  | fuel + 1, x, y => do
    if x == y then return some none
    let checkSlice (op : Name) : GrindContextM (Option Pf) := do
      unless x.isAppOfArity op 3 && y.isAppOfArity op 3 do return none
      let α := x.getArg! 0
      if α != y.getArg! 0 then return none
      let some hl? ← proveSliceCongrGo proveEq rootMap? fuel (x.getArg! 2) (y.getArg! 2)
        | return none
      let some hn? ← proveEq (x.getArg! 1) (y.getArg! 1) true false | return none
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
      let some rx := arrFindSome rootMap (fun p => if p.1 == x then some p.2 else none)
        | return none
      let some ry := arrFindSome rootMap (fun p => if p.1 == y then some p.2 else none)
        | return none
      if rx != ry then return none
    if let some h ← FastProp.egraphSameClass? (← get).egoal x y then return some (some h)
    return none
private def proveTakeAppendGo
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf)) :
    Nat → Expr → Expr → Expr → Expr → GrindContextM (Option Expr)
  | 0, _, _, _, _ => pure none
  | fuel + 1, elemTy, n, ab, b => do
    let some (lhs, rhs) := listAppendView? ab | return none
    if let some hLhs? ← proveSliceCongrGo proveEq none 64 lhs b then
      let lhsLen ← mkAppM ``List.length #[lhs]
      if let some hLen? ← proveEq lhsLen n true false then
        let hLen ← match hLen? with | some h => pure h | none => mkEqRefl lhsLen
        let h1 ← mkAppOptM ``List.take_left' #[some elemTy, some lhs, some rhs, some n, some hLen]
        let pf ← match hLhs? with | none => pure h1 | some hLhs => mkEqTrans h1 hLhs
        return some pf
    if (listAppendView? lhs).isSome then
      if let some hInner ← proveTakeAppendGo proveEq fuel elemTy n lhs b then
        let lhsLen ← mkAppM ``List.length #[lhs]
        if let some hLe ← solverProve? (← mkAppM ``LE.le #[n, lhsLen]) then
          let hOuter ← mkAppOptM ``List.take_append_of_le_length
            #[some elemTy, some lhs, some rhs, some n, some hLe]
          return some (← mkEqTrans hOuter hInner)
    return none
private def proveDropAppend?
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (elemTy n ab b : Expr) : GrindContextM (Option Expr) := do
  let some (lhs, rhs) := listAppendView? ab | return none
  let some hRhs? ← proveSliceCongrGo proveEq none 64 rhs b | return none
  let lhsLen ← mkAppM ``List.length #[lhs]
  let some hLen? ← proveEq lhsLen n true false | return none
  let hLen ← match hLen? with | some h => pure h | none => mkEqRefl lhsLen
  let h1 ← mkAppOptM ``List.drop_left' #[some elemTy, some lhs, some rhs, some n, some hLen]
  match hRhs? with | none => pure (some h1) | some hRhs => some <$> mkEqTrans h1 hRhs
private def proveTakeDropAppend?
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (a b : Expr) : GrindContextM (Option Expr) := do
  let pf? ←
    if a.isAppOfArity ``List.take 3 then
      proveTakeAppendGo proveEq 64 (a.getArg! 0) (a.getArg! 1) (a.getArg! 2) b
    else if a.isAppOfArity ``List.drop 3 then
      proveDropAppend? proveEq (a.getArg! 0) (a.getArg! 1) (a.getArg! 2) b
    else pure none
  let some pf := pf? | return none
  return some (← mkExpectedTypeHint pf (← mkEq a b))
private def proveTakeDropViaEq?
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (a b h l r : Expr) : GrindContextM (Option Expr) := do
  unless (listAppendView? r).isSome do return none
  if a.isAppOfArity ``List.take 3 && a.getArg! 2 == l then
    let some h2 ← proveTakeAppendGo proveEq 64 (a.getArg! 0) (a.getArg! 1) r b | return none
    return some (← mkExpectedTypeHint (← mkEqTrans (← mkCongrArg a.appFn! h) h2) (← mkEq a b))
  if a.isAppOfArity ``List.drop 3 && a.getArg! 2 == l then
    let some h2 ← proveDropAppend? proveEq (a.getArg! 0) (a.getArg! 1) r b | return none
    return some (← mkExpectedTypeHint (← mkEqTrans (← mkCongrArg a.appFn! h) h2) (← mkEq a b))
  return none
private def tryDataEqsGo
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (rootMap? : Option (Array (Expr × Expr))) (a b : Expr) (aSlice bSlice : Bool)
    (dataEqs : Array (Expr × Expr × Expr)) (i : Nat) : Nat → GrindContextM (Option Expr)
  | 0 => pure none
  | rem + 1 => do
    if h : i < dataEqs.size then
      let (hPf, l, r) := dataEqs[i]
      if let some ha? ← proveSliceCongrGo proveEq rootMap? 64 a l then
        if let some hb? ← proveSliceCongrGo proveEq rootMap? 64 r b then
          return some (← pGet (← pTrans ha? (← pTrans (some hPf) hb?)) a)
      if let some ha? ← proveSliceCongrGo proveEq rootMap? 64 a r then
        if let some hb? ← proveSliceCongrGo proveEq rootMap? 64 l b then
          return some (← pGet (← pTrans ha? (← pTrans (some (← mkEqSymm hPf)) hb?)) a)
      if aSlice then
        if let some pf ← proveTakeDropViaEq? proveEq a b hPf l r then return some pf
        if (listAppendView? l).isSome && a.getArg! 2 == r then
          if let some pf ← proveTakeDropViaEq? proveEq a b (← mkEqSymm hPf) r l then
            return some pf
      if bSlice then
        if let some pf ← proveTakeDropViaEq? proveEq b a hPf l r then
          return some (← mkEqSymm pf)
        if (listAppendView? l).isSome && b.getArg! 2 == r then
          if let some pf ← proveTakeDropViaEq? proveEq b a (← mkEqSymm hPf) r l then
            return some (← mkEqSymm pf)
      tryDataEqsGo proveEq rootMap? a b aSlice bSlice dataEqs (i + 1) rem
    else pure none
private def zipRootsGo (qs : Array Expr) (rs : Array (Option Expr)) (i : Nat) :
    Nat → Array (Expr × Expr) → Array (Expr × Expr)
  | 0, acc => acc
  | rem + 1, acc =>
    if h : i < qs.size then
      let acc' := match rs.getD i none with | some rt => acc.push (qs[i], rt) | none => acc
      zipRootsGo qs rs (i + 1) rem acc'
    else acc
@[noinline] private def proveListEqFromLCtx?
    (proveEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (aTy a b : Expr) : GrindContextM (Option Expr) := do
  if let some pf ← proveTakeDropAppend? proveEq a b then return some pf
  if let some pf ← proveTakeDropAppend? proveEq b a then return some (← mkEqSymm pf)
  let scanRes ← foldLCtxMeta (← getLCtx) (Sum.inr (#[] : Array (Expr × Expr × Expr))) fun st d => do
    match st with
    | .inl pf => return .inl pf
    | .inr dataEqs =>
      let ty ← instExpr d.type
      if ty.hasExprMVar then return .inr dataEqs
      let some (α, l, r) := ty.eq? | return .inr dataEqs
      if α != aTy then
        if α.isConstOf ``Nat || α.isAppOf ``BitVec then return .inr dataEqs
        unless (← whnfR α) == aTy do return .inr dataEqs
      if l == a && r == b then return .inl d.toExpr
      if r == a && l == b then return .inl (← mkEqSymm d.toExpr)
      if isDataUpdateExpr l || isDataUpdateExpr r then
        return .inr (dataEqs.push (d.toExpr, l, r))
      return .inr dataEqs
  match scanRes with
  | .inl pf => return some pf
  | .inr dataEqs =>
    if dataEqs.isEmpty then
      return ← (← listSetChainEqHookRef.get) aTy a b (proveTakeDropAppend? proveEq)
    let q0 := addSliceSubtermsGo 64 (addSliceSubtermsGo 64 #[] a) b
    let queryExprs := arrFold dataEqs q0 fun q (_, l, r) =>
      addSliceSubtermsGo 64 (addSliceSubtermsGo 64 q l) r
    let roots ← FastProp.egraphRoots (← get).egoal queryExprs
    let rootMap? := some (zipRootsGo queryExprs roots 0 queryExprs.size #[])
    let aSlice := a.isAppOfArity ``List.take 3 || a.isAppOfArity ``List.drop 3
    let bSlice := b.isAppOfArity ``List.take 3 || b.isAppOfArity ``List.drop 3
    if let some pf ← tryDataEqsGo proveEq rootMap? a b aSlice bSlice dataEqs 0 dataEqs.size then
      return some pf
    (← listSetChainEqHookRef.get) aTy a b (proveTakeDropAppend? proveEq)
@[noinline] private def markListEqFailed (eqProp : Expr) : GrindContextM Unit :=
  modify fun s => { s with listEqFailed := s.listEqFailed.insert eqProp }
@[noinline] private def eraseFailedMemo (eqProp : Expr) : GrindContextM Unit :=
  modify fun s => { s with failed := s.failed.erase eqProp }
@[noinline] private def proveArgEqStructPath?
    (recEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (env : Environment) (eqProp a b : Expr) (useSolver allowListFallback cacheable : Bool) :
    GrindContextM (Option (Option Pf)) := do
  if a.isApp && b.isApp && a.appFn! == b.appFn! then
    if let some vn := a.getAppFn.constName? then
      if ← isRecordViewFn? env vn then
        if let some pf ← proveViewAppEq? a b then
          return some (some (some (← shareCheckMemo "reduceView" eqProp pf cacheable)))
  if (recordProjView? env a).isSome || (recordProjView? env b).isSome ||
      a.isAppOfArity ``BitVec.ofInt 2 || b.isAppOfArity ``BitVec.ofInt 2 then
    if let some res ← tryReduceProjEq? eqProp a b pure cacheable
        (fun a' b' => recEq a' b' useSolver allowListFallback) then
      return some (res.map some)
  if a.isAppOfArity ``Int.toBytes 2 && b.isAppOfArity ``Int.toBytes 2 &&
      a.getArg! 0 == b.getArg! 0 then
    let aInt := a.getArg! 1; let bInt := b.getArg! 1
    if aInt.isAppOfArity ``BitVec.toInt 2 && bInt.isAppOfArity ``BitVec.toInt 2 &&
        aInt.getArg! 0 == bInt.getArg! 0 then
      if let some h? ← recEq (aInt.getArg! 1) (bInt.getArg! 1) useSolver allowListFallback then
        match h? with
        | none => return some (some none)
        | some h =>
          let pf ← share (← mkCongrArg a.appFn! (← mkCongrArg aInt.appFn! h))
          checkPf "proveToBytesBvEq" pf eqProp
          return some (some (some pf))
  if a.isApp && b.isApp && a.appFn! == b.appFn! && a.appFn!.isConst then
    let a1 := a.appArg!; let b1 := b.appArg!
    if let .const sName _ := (← whnfR (← inferType a1)).getAppFn then
      if isRecordStruct env sName then
        if let some h? ← proveStructEq? recEq a1 b1 useSolver allowListFallback then
          match h? with
          | none => return some (some none)
          | some h =>
            let pf ← share (← mkCongrArg a.appFn! h)
            checkPf "proveStructEq" pf eqProp
            return some (some (some pf))
  if let .const sName _ := (← whnfR (← inferType a)).getAppFn then
    if isRecordStruct env sName then
      if let some h? ← proveStructEq? recEq a b useSolver allowListFallback then
        if let some h := h? then checkPf "proveStructEq" h eqProp
        return some (some h?)
  if a.isAppOfArity `LeanQbe.T.FC.Ext.SetLens.set 6 ||
      b.isAppOfArity `LeanQbe.T.FC.Ext.SetLens.set 6 then
    if ← withNewMCtxDepth (withDefault (isDefEq a b)) then
      let pf ← mkExpectedTypeHint (← mkEqRefl b) eqProp
      return some (some (some (← shareCheckMemo "setLensSetEq" eqProp pf cacheable)))
  return none
@[noinline] private def proveArgEqStep
    (recEq : Expr → Expr → Bool → Bool → GrindContextM (Option Pf))
    (a b : Expr) (useSolver allowListFallback : Bool) : GrindContextM (Option Pf) := withCtx do
  if a == b then return some none
  let eqProp ← mkEq a b
  let cacheable := !eqProp.hasExprMVar
  if let some pf ← memoLookup? eqProp cacheable then return some (some pf)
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
      return some (some (← shareCheckMemo "ringEq" eqProp pf cacheable))
  if let some res ← proveArgEqStructPath? recEq (← getEnv) eqProp a b
      useSolver allowListFallback cacheable then
    return res
  if !triedEGraph then
    if (← get).pendingDecls?.isSome then ensureInternalised
    if let some h ← egraphEqRaw? a b then return some (some h)
    match ← tryFastBitVecEq? a b with
    | some (some pf) => return some (some pf)
    | some none => return none
    | none => pure ()
  if !useSolver then
    match ← tryFastPropSession? eqProp cacheable with
    | some (some pf) => return some (some pf)
    | _ => return none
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
      if let some h ← proveListEqFromLCtx? recEq aTy a b then
        let h ← shareCheckMemo "proveListEqFromLCtx" eqProp h cacheable
        if cacheable then eraseFailedMemo eqProp
        return some (some h)
      if cacheable then markListEqFailed eqProp
  traceGC `framecalc.match fun _ => pure m!"undecided: {a} = {b}"
  return none
private def proveArgEqGo : Nat → Expr → Expr → Bool → Bool → GrindContextM (Option Pf)
  | 0, _, _, _, _ => pure none
  | fuel + 1, a, b, u, l => proveArgEqStep (proveArgEqGo fuel) a b u l

/-- Equality of two atom arguments: identical, memo, E-graph, fast affine `BitVec`, structure
equality, read-only `FastProp`, then solvers (with local `List`-equality fallback). -/
public def proveArgEq? (a b : Expr) (useSolver := true) (allowListFallback := true) :
    GrindContextM (Option Pf) := proveArgEqGo 128 a b useSolver allowListFallback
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
    let pf ← instExprGC mv
    if pf.hasSyntheticSorry then return none
    return some pf
  | none => return none
private def dischargeStructFieldsGo (recDisch : Expr → GrindContextM (Option Expr)) :
    Nat → Expr → Expr → GrindContextM (Option Expr)
  | 0, curPf, _ => pure (some curPf)
  | r + 1, curPf, curTy => do
    let .forallE _ dom body _ ← whnfR curTy | return none
    if body.hasLooseBVar 0 || !(← isProp dom) then return none
    let some fPf ← recDisch dom | return none
    dischargeStructFieldsGo recDisch r (mkApp curPf fPf) body
@[noinline] private def dischargeStep (recDisch? : Option (Expr → GrindContextM (Option Expr)))
    (prop : Expr) (tac? : Option Syntax) : GrindContextM (Option Expr) := withCtx do
  let prop ← instExprGC prop
  let cacheable := !prop.hasExprMVar
  if let some pf ← memoLookup? prop cacheable then return some pf
  let lctx ← getLCtx
  if let some h ← findLCtxMeta? lctx (fun d =>
      pure (if d.type == prop then some d.toExpr else none)) then
    return some h
  if (← get).cfg.fastProp then
    if let some (true, pf) ← FastProp.fastProp? (← get).egoal prop then
      return some (← shareCheckMemo "fastProp" prop pf cacheable)
  let propSpatial ← isSpatialHyp prop
  if let some h ← findLCtxMeta? lctx fun d => do
      if !(← isProp d.type) then return none
      if !propSpatial && (← isSpatialHyp d.type) then return none
      if ← withReducible (isDefEq d.type prop) then return some d.toExpr else return none then
    return some h
  let curCaller := (← get).solverCaller
  let mode : SolverMode := if curCaller == .array || curCaller == .bytes then .addr else .general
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
          if cacheable then memoInsert prop pf
          return some pf
      if let some pf ← (← dischargeEqHookRef.get) a b then
        let pf ← if propEq == prop then pure pf else mkExpectedTypeHint pf prop
        return some (← shareCheckMemo "dischargeEqHook" prop pf cacheable)
    if let .const sName _ := (← whnfR eqTy).getAppFn then
      if isRecordStruct (← getEnv) sName then
        if let some h? ← proveStructEq? (fun a b u l => proveArgEq? a b u l) a b true false then
          let pf ← if propEq == prop then pGet h? a else mkExpectedTypeHint (← pGet h? a) prop
          return some (← shareCheckMemo "dischargeStructEq" prop pf cacheable)
  if let some recDisch := recDisch? then
    if !prop.hasExprMVar then
      let env ← getEnv
      if let .const sName us := prop.getAppFn then
        if isStructure env sName && !isClass env sName && (← isProp prop) then
          let ctor := getStructureCtor env sName
          if ctor.numFields > 0 && ctor.numFields ≤ 16 &&
              prop.getAppNumArgs == ctor.numParams then
            let ctorApp := mkAppN (mkConst ctor.name us) prop.getAppArgs
            if let some pf ← dischargeStructFieldsGo recDisch ctor.numFields
                ctorApp (← inferType ctorApp) then
              return some (← shareCheckMemo "dischargeStruct" prop pf cacheable)
  if let some tac := tac? then return ← runTac? prop tac
  return none
private def dischargeGo : Nat → Expr → Option Syntax → GrindContextM (Option Expr)
  | 0, prop, tac? => dischargeStep none prop tac?
  | d + 1, prop, tac? => dischargeStep (some (fun p => dischargeGo d p none)) prop tac?

/-- Discharger helpers offered to procs (§3.6): memo, assumption, FastProp, solvers, a tactic. -/
public def discharge? (prop : Expr) (tac? : Option Syntax := none) (structDepth : Nat := 2) :
    GrindContextM (Option Expr) := dischargeGo structDepth prop tac?

/-- Pending pure goals whose statement mentions `u` (coupled lengths). -/
public def pendingMentioning (u : Expr) : GrindContextM (Array Expr) := do
  let .mvar id := u | return #[]
  arrFoldMeta (← get).pures #[] fun out p => do
    if ← isAssignedMVar p then return out
    let ty ← mvarType p
    return if ty.hasAnyMVar (· == id) then out.push ty else out

/-- Side conditions of an instantiated rule (§15). -/
public def dischargeRuleHyps (xs : Array Expr) (unknowns := false) :
    GrindContextM (Array MessageData) :=
  foldArrGC xs #[] fun blocked x => do
    let id := x.mvarId!
    if ← isAssignedMVar id then return blocked
    let ty ← mvarType id
    let ty' := ty.consumeTypeAnnotations
    unless ← withCtx (isProp ty') do
      if unknowns && !ty'.hasExprMVar then
        assignMVar id (← newUnknown ty'); return blocked
      return blocked.push m!"cannot infer argument {x} : {ty'}"
    let later := ty'.isAppOfArity ``LeanQbe.T.FC.Later 1
    let body := if later then ty'.appArg! else ty'
    if body.hasExprMVar then
      if later then assignMVar id (← newPure body); return blocked
      return blocked.push m!"{body} (guard mentions unknowns)"
    if let some pf ← discharge? body then assignMVar id pf; return blocked
    if let some (.const tacDecl _) := ty.getAutoParamTactic? then
      let stx ← match evalSyntaxConstant (← getEnv) (← getOptions) tacDecl with
        | .ok s => pure s | .error e => failGC e
      if let some pf ← runTac? body stx then assignMVar id pf; return blocked
    if later then
      if (← solverProve? (mkNot body)).isNone then assignMVar id (← newPure body); return blocked
    return blocked.push m!"{body}{if later then m!"" else m!" (guard)"}"
private def checkStandInFVarsGo (s : FrameState) (c : MVarId) (cDecl : MetavarDecl)
    (v : Expr) (fvs : Array FVarId) (i : Nat) : Nat → GrindContextM Unit
  | 0 => pure ()
  | rem + 1 => do
    if h : i < fvs.size then
      let fv := fvs[i]
      unless cDecl.lctx.contains fv do
        let some o := arrFindSome s.opened (fun o =>
            if o.x.fvarId! == fv || o.hx.fvarId! == fv then some o else none) |
          failGC m!"framecalc: value for {mkMVar c} is out of scope{indentExpr v}"
        let n := cDecl.userName
        withCtx <| failGC m!"framecalc: caller-created metavariable ?{n} would need the \
          witness {o.x} opened from {o.origin}; open that hypothesis before creating this goal \
          (rule 4)"
      checkStandInFVarsGo s c cDecl v fvs (i + 1) rem

/-- Rule 4: a stand-in's value must be in scope for its caller-created metavariable. -/
public def checkStandIns (assign : Bool) : GrindContextM Unit := do
  let s ← get
  foldArrGC s.standIns () fun _ (c, p) => do
    let v ← withCtx (zetaReduce (← instExprGC (mkMVar p)))
    if v == mkMVar p then
      if assign then assignMVar p (mkMVar c)
      return ()
    let cDecl ← c.getDecl
    let fvs := (collectFVars {} v).fvarIds
    checkStandInFVarsGo s c cDecl v fvs 0 fvs.size
    if assign then
      unless ← withCtx (isDefEq (mkMVar c) v) do
        failGC m!"framecalc: cannot assign {mkMVar c} := {v}"

/-! ## Entry and exit (rules 1, 3, 4) -/

/-- Close pending pure goals with `discharge?` or reflexivity; the rest are residual. -/
public def closePures : GrindContextM (Array MVarId) := do
  let s ← get
  let residual ← foldArrGC s.pures #[] fun res p => do
    if ← isAssignedMVar p then return res
    let ty ← mvarType p
    if let some pf ← discharge? ty then assignMVar p pf; return res
    if let some (_, a, b) := ty.eq? then
      if ← withCtx (withReducible (isDefEq a b)) then
        assignMVar p (← withCtx (mkEqRefl a)); return res
    return res.push p
  let conts ← arrFoldMeta s.conts #[] fun acc g => do
    return if ← isAssignedMVar g then acc else acc.push g
  return conts ++ residual
private def wrapBindersRevGo (bs : Array Binder) (i : Nat) : Expr → GrindContextM Expr
  | pf =>
    match i with
    | 0 => pure pf
    | k + 1 => do
      if h : k < bs.size then
        let pf' ← withCtx do
          match bs[k] with
          | .ex o => mkAppM ``Exists.elim #[o.ex, ← mkLambdaFVars #[o.x, o.hx] pf]
          | .letB x => mkLetFVars #[x] pf
          | .haveB x v => return mkApp (← mkLambdaFVars #[x] pf) v
          | .wrapB x wrap => wrap (← mkLambdaFVars #[x] pf)
        wrapBindersRevGo bs k pf'
      else pure pf
private def clearImplFVarsRevGo (fvs : Array FVarId) (i : Nat) : MVarId → MetaM MVarId
  | cur =>
    match i with
    | 0 => pure cur
    | k + 1 => do clearImplFVarsRevGo fvs k (← cur.tryClear fvs[k]!)

public def exit (roots : Array (MVarId × Expr)) : GrindContextM (Array MVarId) :=
  withTraceGC `framecalc (fun
    | .ok res => return m!"exit: {res.size} residual goal(s)"
    | .error _ => return m!"exit: failed") do
    let residual ← closePures
    let s ← get
    checkStandIns (assign := true)
    foldArrGC roots () fun _ (r, sk) => do
      let pf0 ← instExprGC sk
      let rTy ← mvarType r
      let mvs ← getMVarsNoDelayed pf0
      let bad := arrFold mvs #[] fun acc m =>
        if !(arrAny residual (· == m)) && arrAny s.unknowns (· == m) then acc.push m else acc
      unless bad.isEmpty do
        let badE := arrFold bad #[] fun acc m => acc.push (mkMVar m)
        failGC m!"framecalc: unresolved unknowns {badE} in{indentExpr rTy}"
      let pf ← share (← wrapBindersRevGo s.binders s.binders.size pf0)
      checkPf "root" pf rTy
      assignMVar r pf
    let implFVars := arrFold s.binders #[] fun acc b =>
      match b with
      | .letB x | .wrapB x _ =>
        match s.lctx.find? x.fvarId! with
        | some d => if d.kind == .implDetail then acc.push x.fvarId! else acc
        | none => acc
      | _ => acc
    if implFVars.isEmpty then return residual
    liftGrind <| arrFoldMeta residual #[] fun acc m => do
      return acc.push (← clearImplFVarsRevGo implFVars implFVars.size m)

end FC

end
