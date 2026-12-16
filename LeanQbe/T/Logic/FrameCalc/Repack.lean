module

public import LeanQbe.T.Logic.FrameCalc.Rules
public meta import LeanQbe.T.Logic.FrameCalc.Rules

/-!
# `framecalc` session-level repack

Replays a search trace in reverse on an updated heap within `GrindContextM`, normalising
atoms first and discharging replay hypotheses. Provides `replayTrace` and `repackIn`.
Builds on `LeanQbe.T.Logic.FrameCalc.Rules`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

meta section

private structure REnv where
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

private abbrev RepackM := ReaderT REnv BaseIO

@[noinline] private def withREnv {α : Type} (k : RepackM α) : GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def catchGC {α : Type} (d : α) (k : GrindContextM α) :
    RepackM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchCtxMeta {α : Type} (d : α) (k : MetaM α) :
    RepackM α := fun e => do
  if (← e.errRef.get).isSome then return d
  let s ← e.fRef.get
  match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | .ok v => return v
  | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchCtxSym {α : Type} (d : α) (k : Sym.SymM α) :
    RepackM α :=
  catchGC d (withCtx (Elab.Tactic.Grind.liftGrindM k))

@[noinline] private def instR (e : Expr) : RepackM Expr := fun ev => do
  if (← ev.errRef.get).isSome || !e.hasMVar then return e
  let s ← ev.mSt.get
  let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
  ev.mSt.set { s with mctx := mctx' }
  return e'

private def instArrR (arr : Array Expr) : Nat → Nat → Array Expr → RepackM (Array Expr)
  | 0, _, acc => pure acc
  | rem + 1, i, acc => do
    let e' ← instR arr[i]!
    instArrR arr rem (i + 1) (acc.push e')

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

@[noinline] private def addTraceCore (cls : Name) (msg : MessageData) : MetaM Unit :=
  addTrace cls msg

@[noinline] private def traceRepackR (mkMsg : Unit → MessageData) : RepackM Unit := fun ev => do
  if (← ev.errRef.get).isSome then return ()
  let enabled ← match ← (isTracingCore `framecalc.repack ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  if enabled then
    let s ← ev.fRef.get
    let _ ← (withLCtx s.lctx s.insts (addTraceCore `framecalc.repack (mkMsg ()))
      ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO

private def collectTraceChildren (traces : PersistentArray TraceElem) :
    Nat → Nat → Array MessageData → Array MessageData
  | 0, _, acc => acc
  | rem + 1, i, acc => collectTraceChildren traces rem (i + 1) (acc.push traces[i]!.msg)

@[noinline] private def finishTraceMeta (cls : Name) (oldTraces : PersistentArray TraceElem)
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

@[noinline, nospecialize] private def traceNodeR {α : Type} (cls : Name)
    (header : MessageData) (k : RepackM α) : RepackM α := fun ev => do
  if (← ev.errRef.get).isSome then return ← k ev
  let enabled ← match ← (isTracingCore cls ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error ex => ev.errRef.set (some ex); pure false
  if !enabled then return ← k ev
  let oldTraces := (← ev.cSt.get).traceState.traces
  ev.cSt.modify fun s => { s with traceState := { s.traceState with traces := {} } }
  let val ← k ev
  let s ← ev.fRef.get
  let _ ← (withLCtx s.lctx s.insts (finishTraceMeta cls oldTraces header)
    ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
  return val

private def filterNormRules (rs : Array RuleEntry) :
    Nat → Nat → Array RuleEntry → Array RuleEntry
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let r := rs[i]!
    filterNormRules rs rem (i + 1) (if r.kind == .norm then acc.push r else acc)

private def normAtomsLoop (normRules : Array RuleEntry) (atoms0 : Array Expr) :
    Nat → Nat → Array Expr → Array Pf → Bool → RepackM (Array Expr × Array Pf × Bool)
  | 0, _, atoms, hs, changed => pure (atoms, hs, changed)
  | rem + 1, i, atoms, hs, changed => do
    match ← catchGC none (normOneAtom normRules atoms0[i]!) with
    | some (_, a', eq') =>
      normAtomsLoop normRules atoms0 rem (i + 1) (atoms.set! i a') (hs.set! i (some eq')) true
    | none =>
      normAtomsLoop normRules atoms0 rem (i + 1) atoms hs changed

private def replayStepsBackLoop (steps : Array Step) : Nat → RState → RepackM RState
  | 0, rs => pure rs
  | i + 1, rs => do
    let st := steps[i]!
    match st.replay with
    | none =>
      traceRepackR fun () =>
        MessageData.ofFormat "stopped at " ++ st.describe ++ MessageData.ofFormat " (irreversible)"
      return rs
    | some r =>
      match ← catchCtxSym none (r rs) with
      | some (rs', hyps) =>
        let blocked ← if hyps.isEmpty then pure #[] else catchGC #[] (dischargeRuleHyps hyps)
        if blocked.isEmpty then
          traceRepackR fun () => MessageData.ofFormat "replayed " ++ st.describe
          let atoms' ← instArrR rs'.atoms rs'.atoms.size 0 (Array.mkEmpty rs'.atoms.size)
          let pf' ← instR rs'.pf
          replayStepsBackLoop steps i { rs' with atoms := atoms', pf := pf' }
        else
          traceRepackR fun () =>
            MessageData.ofFormat "stopped at " ++ st.describe ++ MessageData.ofFormat ": " ++
              MessageData.joinSep blocked.toList ", "
          return rs
      | none =>
        traceRepackR fun () => MessageData.ofFormat "stopped at " ++ st.describe
        return rs

private def replayTraceCore (sc : SepCtx) (trace : Array Step) (h : Expr) : RepackM Expr := do
  let rules ← catchGC #[] allRules
  let normRules := filterNormRules rules rules.size 0 #[]
  let ty ← instR (← catchCtxMeta default (inferType h))
  let mem := ty.appArg!
  let (atoms0, eq) ← catchCtxSym (#[], none) (sc.toCanon ty.appFn!)
  let (atoms, hs, changed) ←
    if normRules.isEmpty then
      pure (atoms0, Array.replicate atoms0.size (none : Pf), false)
    else
      normAtomsLoop normRules atoms0 atoms0.size 0 atoms0 (Array.replicate atoms0.size none) false
  let rs0 ← catchCtxSym ({ atoms := #[], pf := h, mem } : RState) do
    let hn ← sc.atomsCongr atoms0 atoms hs
    let (atoms', hc) ← if changed then sc.toCanon (sc.canon atoms) else pure (atoms, none)
    let htot ← pTrans eq (← pTrans hn hc)
    pure { atoms := atoms', pf := ← castHeap h htot mem, mem }
  let rsFinal ← replayStepsBackLoop trace trace.size rs0
  instR rsFinal.pf

end

public meta section

/-! ## Repack closure -/

/-- Replay a trace in reverse on `h : (P' ⋆ F) m'` (§3.9). Stops at the first step that cannot
replay and returns the heap as far as it got. -/
def replayTrace (sc : SepCtx) (trace : Array Step) (h : Expr) :
    GrindContextM Expr :=
  withREnv <| traceNodeR `framecalc.repack
    (MessageData.ofFormat ("repack: " ++ toString trace.size ++ " steps"))
    (replayTraceCore sc trace h)

/-- In-session repack (§3.9): replay a trace on `h : (P' ⋆ F) m'` in the shared context. -/
def repackIn (steps : Array Step) (h : Expr) : GrindContextM Expr := do
  replayTrace (← getSC) steps h

/-- Active `(asExpr, subExpr, remExpr)` carve buffer during an `fcall v2` run (`none` outside). -/
initialize recordedArrSetCarvesRef : IO.Ref (Option (Array (Expr × Expr × Expr))) ←
  IO.mkRef none

def recordArrSetCarve (asExpr subExpr remExpr : Expr) : IO Unit := do
  if (← recordedArrSetCarvesRef.get).isSome then
    recordedArrSetCarvesRef.modify (·.map (·.push (asExpr, subExpr, remExpr)))

/-- Hook for domain post-call heap merging when `replayTrace` leaves split `ArrSet`s unmerged
(takes `d.toExpr`, `carves`, returns `some (pf', ty')`). -/
initialize postHeapMergeFallbackHookRef :
    IO.Ref (Expr → Array (Expr × Expr × Expr) → GrindContextM (Option (Expr × Expr))) ←
  IO.mkRef fun _ _ => pure none

/-- Hook extracting newly synthesized data bundle terms (e.g. `ArrVals.mk` / `ArrVals.ofFn`) in
post-call repacked types that should be cleanly `let`-bound and internalized. -/
initialize postHeapLetExtractHookRef : IO.Ref (Expr → Array (Name × Expr)) ←
  IO.mkRef fun _ => #[]

/-- Hook predicate for domain-specific protected spatial heads (e.g. `ArrSet`, `arrAtom`)
that `fsteps`/`normSpatialPred` should preserve without unfolding. -/
initialize protectedSpatialHeadHookRef : IO.Ref (Name → Bool) ←
  IO.mkRef fun _ => false

/-- Register an additional predicate recognizing protected spatial head constants. -/
def registerProtectedSpatialHead (p : Name → Bool) : IO Unit :=
  protectedSpatialHeadHookRef.modify fun prev n => prev n || p n

/-- Hook fallback for closing domain-specific pure side-goals in `fcall!` (e.g. `ArrLensOk`,
`∀ a ∈ tags, ...`). -/
initialize fcallPureCloserHookRef : IO.Ref (Expr → GrindContextM (Option Expr)) ←
  IO.mkRef fun _ => pure none

/-- Register a fallback structural closer for pure side-goals in `fcall!`. -/
def registerFcallPureCloser (f : Expr → GrindContextM (Option Expr)) : IO Unit :=
  fcallPureCloserHookRef.modify fun prev e => do
    if let some pf ← prev e then return some pf
    f e

/-- Token recording a pre-call workspace slice focus performed before `fcall`/`fcall!`, consumed on
return to auto-unfocus the post-call spatial hypothesis back into `Ws.At`. -/
structure PreFocusToken where
  oldFVarId : FVarId
  newFVarId : FVarId
  hypName   : Name
  wsLens    : Expr
  tags      : Array Expr

/-- Pre-call hook (registered by `FrameCalcExt.StateLens`) that focuses matched `Ws.At` slices in a
normalized call-spec goal `gSpec` before spatial framing. -/
initialize preHeapFocusHookRef :
    IO.Ref (MVarId → MetaM (MVarId × Array PreFocusToken)) ←
  IO.mkRef fun g => pure (g, #[])

/-- Register a pre-call workspace focus hook for `fcall` / `fcall!`. -/
def registerPreHeapFocus (f : MVarId → MetaM (MVarId × Array PreFocusToken)) : IO Unit :=
  preHeapFocusHookRef.modify fun prev g => do
    let (g1, t1) ← prev g
    let (g2, t2) ← f g1
    return (g2, t1 ++ t2)

/-- Post-call hook (registered by `FrameCalcExt.StateLens`) that folds focused workspace slices
(`Ws.Rest`) back into `Ws.At` on continuation goals after `repackPostHeap`. -/
initialize postHeapUnfocusHookRef :
    IO.Ref (MVarId → LocalContext → Array PreFocusToken → MetaM MVarId) ←
  IO.mkRef fun g _ _ => pure g

/-- Register a post-call workspace unfocus hook for `fcall` / `fcall!`. -/
def registerPostHeapUnfocus
    (f : MVarId → LocalContext → Array PreFocusToken → MetaM MVarId) : IO Unit :=
  postHeapUnfocusHookRef.modify fun prev g parent toks => do
    let g1 ← prev g parent toks
    f g1 parent toks

/-- Token recording a workspace lens opened on-demand by `fsteps` during `.load`/`.store`. -/
structure StepWsFocusToken where
  wsLens : Expr

/-- Pre-step on-demand workspace focus hook (registered by `FrameCalcExt.StateLens`): given
`(g, mem, addr, isStore, openedWs)`, if `addr` uniquely targets an unfocused slot in a `Ws.At`
(or an already-opened `Ws.Rest` whose lens is in `openedWs`), focuses that slot in-place (hiding
the old hyp via `.implDetail`) and returns `some (mNew, openedWs')`. -/
initialize preStepWsFocusHookRef :
    IO.Ref (Meta.Grind.Goal → Expr → Expr → Bool → Array StepWsFocusToken →
      MetaM (Option (MVarId × Array StepWsFocusToken))) ←
  IO.mkRef fun _ _ _ _ _ => pure none

/-- Register the pre-step on-demand workspace focus hook for `fsteps`. -/
def registerPreStepWsFocus
    (f : Meta.Grind.Goal → Expr → Expr → Bool → Array StepWsFocusToken →
      MetaM (Option (MVarId × Array StepWsFocusToken))) : IO Unit :=
  preStepWsFocusHookRef.set f

/-- Post-step auto-unfocus hook (registered by `FrameCalcExt.StateLens`): folds every active
`Ws.Rest` whose lens is in `openedWs` cleanly back into `Ws.At` (hiding the old hyp via
`.implDetail`). -/
initialize postStepWsUnfocusHookRef :
    IO.Ref (MVarId → Array StepWsFocusToken → MetaM MVarId) ←
  IO.mkRef fun m _ => pure m

/-- Register the post-step auto-unfocus hook for `fsteps`. -/
def registerPostStepWsUnfocus
    (f : MVarId → Array StepWsFocusToken → MetaM MVarId) : IO Unit :=
  postStepWsUnfocusHookRef.set f

/-- Hook (registered by `FrameCalcExt.StateLens`) allowing `floop_inv` / `fjoin` auto-framing to
focus specific slice atoms out of a `Ws.At` in a spatial hypothesis `d` when the user's invariant
mentions only those slices. Takes `(mvarId, hypFVarId, invAtoms, boundFVars)` and returns
`some (mNew, focusedHypFVarId)` if all unmatched atoms were uniquely focused out of a `Ws.At`. -/
initialize focusWsForInvHookRef :
    IO.Ref (MVarId → FVarId → Array Expr → Array FVarId → MetaM (Option (MVarId × FVarId))) ←
  IO.mkRef fun _ _ _ _ => pure none

/-- Register the `floop_inv`/`fjoin` workspace pre-focus hook. -/
def registerFocusWsForInv
    (f : MVarId → FVarId → Array Expr → Array FVarId → MetaM (Option (MVarId × FVarId))) :
    IO Unit :=
  focusWsForInvHookRef.set f

end

end FC
