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

public meta section

namespace FC.Store

open Lean Meta

/-- An access `[a, a + n)` of heap `m` framed from one hypothesis. -/
structure Framed where
  bs    : Expr                -- the bytes at `a`
  R     : Expr                -- the frame
  hmem  : Expr                -- `(Eq (bs.At a) ⋆ R) m`
  hlen  : Expr                -- `bs.length = n`
  steps : Array FC.Step       -- the trace, for repack
  hyp   : Option Expr := none -- the winning hypothesis about `m`

/-- Private unknowns `?bs`, `?R` and goals `(bytes a ?bs ⋆ ?R) m`, `?bs.length = n`. -/
private def footprint (m a n : Expr) : FC.GrindContextM (Expr × Expr × Expr × Expr) := do
  let (bsTy, RTy) ← FC.withCtx do
    let bsTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    let RTy ← mkArrow (← inferType m) (mkSort .zero)
    pure (bsTy, RTy)
  let bs ← FC.newUnknown bsTy `bs
  let R ← FC.newUnknown RTy `R
  let (gTy, lTy) ← FC.withCtx do
    let bytesAtom := mkApp2 (mkConst ``LeanQbe.T.bytes) a bs
    let sepE ← mkAppM ``Std.ExtHashMap.sep #[bytesAtom, R]
    pure (mkApp sepE m, ← mkEq (← mkAppM ``List.length #[bs]) n)
  let hlen ← FC.newPure lTy
  let g ← FC.newUnknown gTy `h_mem (kind := .syntheticOpaque)
  return (bs, R, g, hlen)

/-- Frame the access from the one hypothesis about `m` that frames it (or from `using?`). -/
def frameAccess (m a n : Expr) (using? : Option Expr := none) : FC.GrindContextM Framed := do
  let (bs, R, g, hlen) ← footprint m a n
  let (hyp, steps) ← FC.frameTaskGoalWithHyp g.mvarId! using?
  let (bs, R) ← FC.withCtx do return (← instantiateMVars bs, ← instantiateMVars R)
  return { bs, R, hmem := g, hlen, steps, hyp := some hyp }

/-- Frame the access from every full-heap hypothesis about `m` that frames it (only `using?`, if
given). When `using?` is omitted, full-heap hypotheses are tried first so a store does not
duplicate post-store facts from read-only containment (`m =*> P`) hypotheses; if no full-heap
hypothesis frames the access, containment hypotheses are tried as fallback. Hypotheses that do
not frame are traced (`framecalc.match`), not errors. -/
def frameAccessAll (m a n : Expr) (using? : Option Expr := none) :
    FC.GrindContextM (Array Framed) := do
  FC.ensureHeapFacts m
  let hyps ← FC.spatialHyps m
  let tryHyps (cands : Array FC.SpatialHyp) : FC.GrindContextM (Array Framed) := do
    let mut framed : Array Framed := #[]
    for hyp in cands do
      let fvar := Expr.fvar hyp.fvarId
      if let some u := using? then
        unless hyp.pf == u || fvar == u do continue
      let r ← FC.choice do
        let (bs, R, g, hlen) ← footprint m a n
        let steps ← FC.frameTaskGoal g.mvarId! (some fvar)
        let (bs, R) ← FC.withCtx do return (← instantiateMVars bs, ← instantiateMVars R)
        return ({ bs, R, hmem := g, hlen, steps, hyp := some fvar } : Framed)
      match r with
      | .ok x => framed := framed.push x
      | .error e =>
        trace[framecalc.match] "access framing from {fvar} failed:{indentD e.toMessageData}"
    return framed
  if using?.isSome then
    return ← tryHyps hyps
  let fullHyps := hyps.filter (!·.isContains)
  let containsHyps := hyps.filter (·.isContains)
  let framed ← tryHyps fullHyps
  if !framed.isEmpty || containsHyps.isEmpty then
    return framed
  tryHyps containsHyps

/-- Persist irreversible openings from a load's trace: if every step is undoable, do nothing;
otherwise replay the trace on the unchanged footprint fact, add the opened hypothesis to the
context, and retire the superseded local hypothesis. -/
def keepOpening (f : Framed) : FC.GrindContextM Unit := do
  if f.steps.all (·.replay.isSome) then return
  let h' ← FC.repackIn f.steps f.hmem
  let hTy ← FC.withCtx do return (← instantiateMVars (← inferType h')).headBeta
  discard <| FC.addHave `hm hTy h'
  if let some h@(.fvar _) := f.hyp then
    FC.retireHyp h

/-- Repack a post-store proof `hst : (bytes a (Int.toBytes n v) ⋆ f.R) post` along `f.steps`. -/
def repackPostFact (n v post : Expr) (f : Framed) (hst0 : Expr) : FC.GrindContextM Expr := do
  let mut hst := hst0
  if let some (_, hres) ← FC.withCtx do
      let newBs ← mkAppM ``Int.toBytes #[n, v]
      Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeReplaceSym? f.bs newBs) then
    hst ← FC.withCtx (mkAppM ``LeanQbe.T.FC.sep_bytes_eq_left_bytes #[hres, hst])
  let hrep ← FC.repackIn f.steps hst
  let hrepTy ← FC.withCtx do return (← instantiateMVars (← inferType hrep))
  if hrepTy.appArg! == post then
    pure hrep
  else
    let hTy := mkApp hrepTy.appFn! post
    FC.withCtx (mkExpectedTypeHint hrep hTy)

/-- Compute the proof of the repacked post-store fact about `post` for each framed access
(`storeInt_bytes_sep`, repacked to the hypothesis's shape), without adding anything to the context.
`post` must be definitionally equal to `Mem.storeInt m a n v`. -/
def postFacts (m a n v post : Expr) (framed : Array Framed) : FC.GrindContextM (Array Expr) := do
  framed.mapM fun f => do
    let hst ← FC.withCtx do
      mkAppM ``LeanQbe.T.FC.storeInt_bytes_sep #[a, n, f.bs, f.R, m, f.hmem, f.hlen, v]
    repackPostFact n v post f hst

/-- Repack a pre-built post-store proof `hst` for a single framed access, atomize updated lists,
and add the resulting heap hypothesis `hm` to the context. -/
def repackAndAddPost (n v post : Expr) (f : Framed) (hst : Expr) : FC.GrindContextM Unit := do
  let h ← repackPostFact n v post f hst
  let h ← FC.atomizeHyp h
  let hTy ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
  discard <| FC.addHave `hm hTy h

/-- For each framed access, add the corresponding fact about the post-store heap to the context
with its updated lists named (`FC.atomizeHyp`, then `addHave`). For sessions that own their
continuation goal (the steppers). -/
def addPostFacts (m a n v post : Expr) (framed : Array Framed) : FC.GrindContextM Unit := do
  for h in ← postFacts m a n v post framed do
    let h ← FC.atomizeHyp h
    let hTy ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
    discard <| FC.addHave `hm hTy h

/-- Heap procedure for `Mem.storeInt`: adds repacked post-store facts without naming updated
buffers. A heap procedure runs inside a framing call whose goals may contain metavariables
created by the caller, and a witness opened there would be out of scope for them (rule 4); a
client that needs named buffers transports stores in its own session, as the steppers do. -/
@[framecalc_heap Mem.storeInt] def storeHeap : FC.HeapProc := fun mem => do
  let #[_, m, a, n, v] := mem.getAppArgs | return false
  let framed ← frameAccessAll m a n
  if framed.isEmpty then return false
  for h in ← postFacts m a n v mem framed do
    let hTy ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
    discard <| FC.addHave `hm hTy h
  return true

end FC.Store
