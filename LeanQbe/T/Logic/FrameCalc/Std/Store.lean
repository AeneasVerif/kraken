module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public meta import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import Kraken.SeparationMem

/-!
# `framecalc` standard module: `Store`

Framing for memory accesses `[a, a + n)` and post-store heap transport (`Mem.storeInt_sep` +
repack + buffer naming):

* `frameAccess`: frame `(Eq (?bs.At a) ⋆ ?R) m` with `?bs.length = n` from the unique framing
  hypothesis about `m` (or `using?`).
* `frameAccessAll`: frame the access against every full-heap hypothesis about `m`.
* `postFacts`: compute repacked post-store facts (`Mem.storeInt_sep` + repack) without adding
  them to the context.
* `addPostFacts`: add each post-store fact with its updated lists named (`FC.atomizeHyp`,
  then `addHave`), for sessions that own their continuation goal.
* `storeHeap`: heap procedure for `Mem.storeInt`, using `frameAccessAll` and `postFacts`
  (without naming).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC.Store

open Lean Meta

public meta section

/-- An access `[a, a + n)` of heap `m` framed from one hypothesis. -/
structure Framed where
  bs    : Expr                -- the bytes at `a`
  R     : Expr                -- the frame
  hmem  : Expr                -- `(Eq (bs.At a) ⋆ R) m`
  hlen  : Expr                -- `bs.length = n`
  steps : Array FC.Step       -- the trace, for repack
  hyp   : Option Expr := none -- the winning hypothesis about `m`

end

meta section

private structure StEnv where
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

private abbrev StoreM := ReaderT StEnv BaseIO

@[noinline] private def withStEnv {α : Type} (k : StoreM α) : FC.GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def catchGC {α : Type} (d : α) (k : FC.GrindContextM α) :
    StoreM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchCtxMeta {α : Type} (d : α) (k : MetaM α) :
    StoreM α := fun e => do
  if (← e.errRef.get).isSome then return d
  let s ← e.fRef.get
  match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline] private def instS (e : Expr) : StoreM Expr := fun ev => do
  if (← ev.errRef.get).isSome || !e.hasMVar then return e
  let s ← ev.mSt.get
  let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
  ev.mSt.set { s with mctx := mctx' }
  return e'

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

@[noinline] private def addTraceCore (cls : Name) (msg : MessageData) : MetaM Unit :=
  addTrace cls msg

@[noinline] private def traceMatchS (mkMsg : Unit → MessageData) : StoreM Unit := fun ev => do
  if (← ev.errRef.get).isSome then return ()
  let enabled ← match ← (isTracingCore `framecalc.match ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  if enabled then
    let s ← ev.fRef.get
    let _ ← (withLCtx s.lctx s.insts (addTraceCore `framecalc.match (mkMsg ()))
      ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO

private def allStepsReplayable : List FC.Step → Bool
  | [] => true
  | st :: rest => st.replay.isSome && allStepsReplayable rest

private def splitContainsHyps :
    List FC.SpatialHyp → Array FC.SpatialHyp → Array FC.SpatialHyp →
    Array FC.SpatialHyp × Array FC.SpatialHyp
  | [], full, cont => (full, cont)
  | h :: rest, full, cont =>
    if h.isContains then splitContainsHyps rest full (cont.push h)
    else splitContainsHyps rest (full.push h) cont

/-- Private unknowns `?bs`, `?R` and goals `(bytes a ?bs ⋆ ?R) m`, `?bs.length = n`. -/
private def footprintS (m a n : Expr) : StoreM (Expr × Expr × Expr × Expr) := do
  let bsTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let RTy ← catchCtxMeta default (do mkArrow (← inferType m) (mkSort .zero))
  let bs ← catchGC default (FC.newUnknown bsTy `bs)
  let R ← catchGC default (FC.newUnknown RTy `R)
  let (gTy, lTy) ← catchCtxMeta (default, default) do
    let bytesAtom := mkApp2 (mkConst ``LeanQbe.T.bytes) a bs
    let sepE ← mkAppM ``Std.ExtHashMap.sep #[bytesAtom, R]
    pure (mkApp sepE m, ← mkEq (← mkAppM ``List.length #[bs]) n)
  let hlen ← catchGC default (FC.newPure lTy)
  let g ← catchGC default (FC.newUnknown gTy `h_mem (kind := .syntheticOpaque))
  return (bs, R, g, hlen)

private def frameAccessS (m a n : Expr) (using? : Option Expr) : StoreM Framed := do
  let (bs, R, g, hlen) ← footprintS m a n
  let (hyp, steps) ← catchGC (default, #[]) (FC.frameTaskGoalWithHyp g.mvarId! using?)
  return { bs := ← instS bs, R := ← instS R, hmem := g, hlen, steps, hyp := some hyp }

private def tryHypsLoop (m a n : Expr) (using? : Option Expr) :
    List FC.SpatialHyp → Array Framed → StoreM (Array Framed)
  | [], acc => pure acc
  | hyp :: rest, acc => do
    let fvar := Expr.fvar hyp.fvarId
    let skip := match using? with
      | some u => !(hyp.pf == u || fvar == u)
      | none => false
    if skip then tryHypsLoop m a n using? rest acc
    else
      let r? ← catchGC none (some <$> FC.choice (withStEnv do
        let (bs, R, g, hlen) ← footprintS m a n
        let steps ← catchGC #[] (FC.frameTaskGoal g.mvarId! (some fvar))
        let bs ← instS bs; let R ← instS R
        return ({ bs, R, hmem := g, hlen, steps, hyp := some fvar } : Framed)))
      let some r := r? | return acc
      let acc' ← match r with
        | .ok x => pure (acc.push x)
        | .error e =>
          traceMatchS fun () =>
            MessageData.ofFormat "access framing from " ++ MessageData.ofExpr fvar ++
              MessageData.ofFormat " failed:" ++ indentD e.toMessageData
          pure acc
      tryHypsLoop m a n using? rest acc'

private def frameAccessAllS (m a n : Expr) (using? : Option Expr) : StoreM (Array Framed) := do
  catchGC () (FC.ensureHeapFacts m)
  let hyps ← catchGC #[] (FC.spatialHyps m)
  if using?.isSome then
    return ← tryHypsLoop m a n using? hyps.toList #[]
  let (fullHyps, containsHyps) := splitContainsHyps hyps.toList #[] #[]
  let framed ← tryHypsLoop m a n none fullHyps.toList #[]
  if !framed.isEmpty || containsHyps.isEmpty then return framed
  tryHypsLoop m a n none containsHyps.toList #[]

private def addHeapFactS (h : Expr) : StoreM Unit := do
  let hTy := (← instS (← catchCtxMeta default (inferType h))).headBeta
  let _ ← catchGC default (FC.addHave `hm hTy h)

private def repackPostFactS (n v post : Expr) (f : Framed) (hst0 : Expr) : StoreM Expr := do
  let rewriteRes ← catchGC none <| FC.withCtx do
    let newBs ← mkAppM ``Int.toBytes #[n, v]
    Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeReplaceSym? f.bs newBs)
  let hst ← match rewriteRes with
    | some (_, hres) =>
      catchCtxMeta hst0 (mkAppM ``LeanQbe.T.FC.sep_bytes_eq_left_bytes #[hres, hst0])
    | none => pure hst0
  let hrep ← catchGC hst (FC.repackIn f.steps hst)
  let hrepTy ← instS (← catchCtxMeta default (inferType hrep))
  if hrepTy.appArg! == post then pure hrep
  else catchCtxMeta hrep (mkExpectedTypeHint hrep (mkApp hrepTy.appFn! post))

private def postFactsLoop (m a n v post : Expr) :
    List Framed → Array Expr → StoreM (Array Expr)
  | [], acc => pure acc
  | f :: rest, acc => do
    let hst ← catchCtxMeta default
      (mkAppM ``LeanQbe.T.FC.storeInt_bytes_sep #[a, n, f.bs, f.R, m, f.hmem, f.hlen, v])
    let pf ← repackPostFactS n v post f hst
    postFactsLoop m a n v post rest (acc.push pf)

private def addFactsLoop (atomize : Bool) : List Expr → StoreM Unit
  | [] => pure ()
  | h :: rest => do
    let h ← if atomize then catchGC h (FC.atomizeHyp h) else pure h
    addHeapFactS h
    addFactsLoop atomize rest

end

public meta section

/-- Frame the access from the one hypothesis about `m` that frames it (or from `using?`). -/
def frameAccess (m a n : Expr) (using? : Option Expr := none) : FC.GrindContextM Framed :=
  withStEnv (frameAccessS m a n using?)

/-- Frame the access from every full-heap hypothesis about `m` that frames it (only `using?`, if
given). When `using?` is omitted, full-heap hypotheses are tried first so a store does not
duplicate post-store facts from read-only containment (`m =*> P`) hypotheses; if no full-heap
hypothesis frames the access, containment hypotheses are tried as fallback. Hypotheses that do
not frame are traced (`framecalc.match`), not errors. -/
def frameAccessAll (m a n : Expr) (using? : Option Expr := none) :
    FC.GrindContextM (Array Framed) :=
  withStEnv (frameAccessAllS m a n using?)

/-- Persist irreversible openings from a load's trace: if every step is undoable, do nothing;
otherwise replay the trace on the unchanged footprint fact, add the opened hypothesis to the
context, and retire the superseded local hypothesis. -/
def keepOpening (f : Framed) : FC.GrindContextM Unit :=
  withStEnv do
    if allStepsReplayable f.steps.toList then return ()
    addHeapFactS (← catchGC default (FC.repackIn f.steps f.hmem))
    if let some h@(.fvar _) := f.hyp then catchGC () (FC.retireHyp h)

/-- Repack a post-store proof `hst : (bytes a (Int.toBytes n v) ⋆ f.R) post` along `f.steps`. -/
def repackPostFact (n v post : Expr) (f : Framed) (hst0 : Expr) : FC.GrindContextM Expr :=
  withStEnv (repackPostFactS n v post f hst0)

/-- Compute the proof of the repacked post-store fact about `post` for each framed access
(`storeInt_bytes_sep`, repacked to the hypothesis's shape), without adding anything to the context.
`post` must be definitionally equal to `Mem.storeInt m a n v`. -/
def postFacts (m a n v post : Expr) (framed : Array Framed) : FC.GrindContextM (Array Expr) :=
  withStEnv (postFactsLoop m a n v post framed.toList (Array.mkEmpty framed.size))

/-- Repack a pre-built post-store proof `hst` for a single framed access, atomize updated lists,
and add the resulting heap hypothesis `hm` to the context. -/
def repackAndAddPost (n v post : Expr) (f : Framed) (hst : Expr) : FC.GrindContextM Unit :=
  withStEnv do
    let h ← repackPostFactS n v post f hst
    addHeapFactS (← catchGC h (FC.atomizeHyp h))

/-- For each framed access, add the corresponding fact about the post-store heap to the context
with its updated lists named (`FC.atomizeHyp`, then `addHave`). For sessions that own their
continuation goal (the steppers). -/
def addPostFacts (m a n v post : Expr) (framed : Array Framed) : FC.GrindContextM Unit :=
  withStEnv do
    let facts ← postFactsLoop m a n v post framed.toList (Array.mkEmpty framed.size)
    addFactsLoop true facts.toList

/-- Heap procedure for `Mem.storeInt`: adds repacked post-store facts without naming updated
buffers. A heap procedure runs inside a framing call whose goals may contain metavariables
created by the caller, and a witness opened there would be out of scope for them (rule 4); a
client that needs named buffers transports stores in its own session, as the steppers do. -/
@[framecalc_heap Mem.storeInt] def storeHeap : FC.HeapProc := fun mem =>
  withStEnv do
    let #[_, m, a, n, v] := mem.getAppArgs | return false
    let framed ← frameAccessAllS m a n none
    if framed.isEmpty then return false
    let facts ← postFactsLoop m a n v mem framed.toList (Array.mkEmpty framed.size)
    addFactsLoop false facts.toList
    return true

end

end FC.Store
