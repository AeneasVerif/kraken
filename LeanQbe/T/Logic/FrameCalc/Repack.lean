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

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Repack closure -/

/-- Replay a trace in reverse on `h : (P' ⋆ F) m'` (§3.9). Stops at the first step that cannot
replay and returns the heap as far as it got. -/
def replayTrace (sc : SepCtx) (trace : Array Step) (h : Expr) :
    GrindContextM Expr :=
  withTraceNode `framecalc.repack (fun _ => return m!"repack: {trace.size} steps") do
    let normRules := (← allRules).filter (·.kind == .norm)
    let mut rs : RState ← do
      let ty ← withCtx do instantiateMVars (← inferType h)
      let mem := ty.appArg!
      let (atoms0, eq) ← withCtx (sc.toCanon ty.appFn!)
      -- the trace speaks the normalised spelling (Pass 0); normalise the changed heap the same way
      let mut atoms := atoms0
      let mut hs : Array Pf := Array.replicate atoms0.size none
      unless normRules.isEmpty do
        for i in [0:atoms0.size] do
          if let some (_, a', eq') ← normOneAtom normRules atoms0[i]! then
            atoms := atoms.set! i a'
            hs := hs.set! i (some eq')
      withCtx do
        let hn ← sc.atomsCongr atoms0 atoms hs
        let (atoms, hc) ←
          if hs.any Option.isSome then sc.toCanon (sc.canon atoms) else pure (atoms, none)
        pure { atoms, pf := ← castHeap h (← pTrans eq (← pTrans hn hc)) mem, mem }
    for st in trace.reverse do
      let some r := st.replay
        | trace[framecalc.repack] "stopped at {st.describe} (irreversible)"
          break
      match ← withCtx (Elab.Tactic.Grind.liftGrindM (r rs)) with
      | some (rs', hyps) =>
        let blocked ← if hyps.isEmpty then pure #[] else dischargeRuleHyps hyps
        if blocked.isEmpty then
          trace[framecalc.repack] "replayed {st.describe}"
          rs := ← withCtx do
            let atoms' ← rs'.atoms.mapM instantiateMVars
            pure { rs' with atoms := atoms', pf := ← instantiateMVars rs'.pf }
        else
          let msg := MessageData.joinSep blocked.toList ", "
          trace[framecalc.repack] "stopped at {st.describe}: {msg}"
          break
      | none =>
        trace[framecalc.repack] "stopped at {st.describe}"
        break
    withCtx (instantiateMVars rs.pf)

/-- In-session repack (§3.9): replay a trace on `h : (P' ⋆ F) m'` in the shared context. -/
def repackIn (steps : Array Step) (h : Expr) : GrindContextM Expr := do
  let sc ← getSC
  replayTrace sc steps h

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

end FC
