module

public import LeanQbe.T.Logic.FrameCalc.Rules
public meta import LeanQbe.T.Logic.FrameCalc.Rules
public import LeanQbe.T.Logic.FrameCalc.Heap
public meta import LeanQbe.T.Logic.FrameCalc.Heap

/-!
# `framecalc` goal framing

Peels root goals, selects and frames spatial hypotheses, proves predicate equalities, and
defines the two session bodies. Provides `peel`, `startSearch`, `solveTask`, `frameTaskGoal`,
`newCont`, `solvePredEq`, `frameRoots`, and `sessionM`. Builds on `Rules` and `Heap`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Peeling root goals -/

/-- Peel `∃`, `∧` and `m =*> P` off a root goal type into private unknowns (rule 1). -/
partial def peel (ty : Expr) : GrindContextM Expr := withCtx do
  Core.checkSystem "framecalc.frame"
  -- `have`/`show` leave annotations on goals
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let ty' ← whnfR ty
  match_expr ty' with
  | Exists α p =>
    let n := match p with
      | .lam n .. => n
      | _ => `w
    let w ← newUnknown α n
    let body ← peel (mkApp p w).headBeta
    let u ← getLevel α
    return mkApp4 (mkConst ``Exists.intro [u]) α p w body
  | And a b =>
    let pa ← peel a
    let pb ← peel b
    return mkApp4 (mkConst ``And.intro) a b pa pb
  | _ =>
    if ty'.isAppOf ``LeanQbe.T.FC.contains then
      let some ty'' ← unfoldDefinition? ty' | throwError "framecalc: cannot unfold{indentExpr ty'}"
      let pf ← peel ty''
      return pf
    if let some (_, l, _) := ty'.eq? then
      let α ← inferType l
      if let .forallE _ d b _ := (← whnfR α) then
        if !b.hasLooseBVars && b.isProp && (← isMemTy d) then
          discard <| ensureSC d
          let g ← newUnknown ty (kind := .syntheticOpaque)
          modify fun s => { s with predEqs := s.predEqs.push g.mvarId! }
          return g
    if let some (_, m) ← spatialView? ty then
      discard <| ensureSC (← inferType m)
      let g ← newUnknown ty (kind := .syntheticOpaque)
      modify fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    newPure ty

def startSearch (goal : MVarId) (hyp : Expr) (hypTy : Expr) (isContains : Bool) :
    GrindContextM Unit := do
  let sc ← getSC
  let (hypPf, hypPred) ← if isContains then do
      let (_, hF) ← openExists hyp m!"{hyp}"
      retireHyp hyp
      let ty ← withCtx do instantiateMVars (← inferType hF)
      pure (hF, ty.appFn!)
    else pure (hyp, hypTy.appFn!)
  let goalTy ← instantiateMVars (← goal.getType)
  let mem := goalTy.appArg!
  let tgtTree := goalTy.appFn!
  withCtx do
    let (src, hs) ← sc.toCanon hypPred
    let srcPf ← castHeap hypPf hs mem
    let (T0, ht) ← sc.toCanon (← instantiateMVars tgtTree)
    -- move the frame unknown, if any, to the end
    let mut frameIdx := none
    for j in [0:T0.size] do
      if ← isUnknown T0[j]! then
        if frameIdx.isSome then throwError "framecalc: more than one frame unknown in the goal"
        frameIdx := some j
    let (T, imps) ← match frameIdx with
      | some j =>
        if j == T0.size - 1 then pure (T0, #[]) else do
          let order := ((List.range T0.size).filter (· != j)).toArray.push j
          let h ← sc.permute T0 order
          let T := order.map (T0[·]!)
          let imp ← withLocalDeclD `h (mkApp (sc.canon T) mem) fun hh => do
            mkLambdaFVars #[hh] (← castHeap hh (← pSymm h) mem)
          pure (T, #[imp])
      | none => pure (T0, #[])
    modify fun s => { s with cur? := some {
      goal, mem, hypName := m!"{hyp}", src, srcPf, tgt := T, hasFrame := frameIdx.isSome,
      tgtImps := imps, tgtTree, tgtTreeEq := ht } }

private partial def splitSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepAtoms e.appArg! (splitSepAtoms e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    acc
  else
    acc.push e

private def hypPredExpr (hyp : SpatialHyp) : Expr :=
  if hyp.isContains then hyp.ty.appArg! else hyp.ty.appFn!

private def atomHitScore (s t : Expr) : Nat :=
  let aff := affinity s t
  let hd := if (headName? s).isSome && headName? s == headName? t then 4 else 0
  let eq := if s == t then 16 else 0
  aff + hd + eq

private def scoreAtomsAgainstTarget (srcAtoms tgtAtoms : Array Expr) : Nat := Id.run do
  let mut used := Array.replicate srcAtoms.size false
  let mut total := 0
  for t in tgtAtoms do
    if t.isMVar then continue
    let mut bestIdx? : Option Nat := none
    let mut bestScore := 0
    for i in [0:srcAtoms.size] do
      if used[i]! then continue
      let sc := atomHitScore srcAtoms[i]! t
      if sc > bestScore then
        bestScore := sc
        bestIdx? := some i
    if let some i := bestIdx? then
      used := used.set! i true
      total := total + bestScore
  return total

private def countOverAbsorbed (restAtoms tgtAtoms : Array Expr) : Nat := Id.run do
  let expTgts := tgtAtoms.filter (!·.isMVar)
  let mut n := 0
  for s in restAtoms do
    if s.isFVar || s.isMVar then continue
    if expTgts.any fun t => affinity s t ≥ 8 then
      n := n + 1
  return n

private structure WinScore where
  negUnsolvedPures : Int
  negOverAbsorbed  : Int
  negRewriteSteps  : Int
  exactAtomHits    : Int
  deriving BEq, Inhabited

private def WinScore.gt (a b : WinScore) : Bool :=
  a.negUnsolvedPures > b.negUnsolvedPures ||
  (a.negUnsolvedPures == b.negUnsolvedPures &&
    (a.negOverAbsorbed > b.negOverAbsorbed ||
    (a.negOverAbsorbed == b.negOverAbsorbed &&
      (a.negRewriteSteps > b.negRewriteSteps ||
      (a.negRewriteSteps == b.negRewriteSteps && a.exactAtomHits > b.exactAtomHits)))))

/-- Solve one spatial goal from a single hypothesis (one hypothesis per spatial goal, §3.5). Every
hypothesis about the heap is tried (rule 5: each attempt from the same saved state). Exactly one
must frame the goal; two or more is an error unless `using h` selects one (§12) or
`framecalc.rankHyps` (or `forceRank`) finds a strictly dominant winner. Returns the winning
hypothesis and the trace of the winning attempt. -/
def solveTask (goal : MVarId) (using? : Option Expr := none) (forceRank : Bool := false) :
    GrindContextM (Expr × Array Step) :=
  withTraceNode `framecalc.search (fun _ => withCtx do
    let goalTy ← instantiateMVars (← goal.getType)
    addMessageContext m!"{goalTy}") do
    let goalTy ← instantiateMVars (← goal.getType)
    let mem := goalTy.appArg!
    ensureHeapFacts mem
    let cfgUsing := (← get).cfg.using?
    let using? := using?.orElse fun _ => cfgUsing
    let mut hyps ← spatialHyps mem
    if let some u := using? then
      hyps := hyps.filter fun h => h.pf == u || Expr.fvar h.fvarId == u
      if hyps.isEmpty then
        withCtx <| throwError "framecalc: {u} is not a hypothesis about {mem}"
    -- identical hypotheses (an invariant destructured twice) are one candidate
    let mut seenTys : Array Expr := #[]
    let mut uniq : Array SpatialHyp := #[]
    for hyp in hyps do
      let ty ← instantiateMVars hyp.ty
      unless seenTys.contains ty do
        seenTys := seenTys.push ty
        uniq := uniq.push hyp
    let tgtAtoms := splitSepAtoms goalTy.appFn!
    -- Always-on syntactic pre-ordering so the best candidate runs first in traces
    let preScores := uniq.mapIdx fun i h =>
      (i, scoreAtomsAgainstTarget (splitSepAtoms (hypPredExpr h)) tgtAtoms)
    let preOrder := preScores.qsort fun a b =>
      a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
    hyps := preOrder.filterMap fun p => uniq[p.1]?
    if hyps.isEmpty then
      withCtx do
        let nm ← Lean.Elab.Tactic.Grind.liftGrindM (normMemSym mem)
        let mut seen : Array MessageData := #[]
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          if let some (_, m) ← spatialView? (← instantiateMVars d.type) then
            let m' ← Lean.Elab.Tactic.Grind.liftGrindM (normMemSym m)
            seen := seen.push m!"{d.userName}: {m'}"
        let seenMsg := MessageData.joinSep seen.toList "\n"
        throwError "framecalc: no hypothesis about the heap{indentExpr nm}\n\
          for{indentExpr goalTy}\nheaps with hypotheses:{indentD seenMsg}"
    let mut s0 ← get
    let b0 : Lean.Elab.Tactic.Grind.SavedState ← (saveState : GrindTacticM _)
    let mut errs : Array MessageData := #[]
    let mut wins : Array (Expr × Lean.Elab.Tactic.Grind.SavedState × FrameState × Array Step ×
      WinScore) := #[]
    for hyp in hyps do
      Core.checkSystem "framecalc.frame"
      rollbackTo s0 b0
      s0 ← get
      let fvar := Expr.fvar hyp.fvarId
      try
        let (steps, restAtoms, tgtImpsCount) ← withTraceNode `framecalc.search (fun
          | .ok _ => withCtx <| addMessageContext m!"from {fvar}: framed"
          | .error _ => withCtx <| addMessageContext m!"from {fvar}: failed") do
          startSearch goal hyp.pf hyp.ty hyp.isContains
          runSearchWithInfo
        let st ← get
        let unsolved ← st.pures.foldlM (init := 0) fun acc p => do
          return if ← p.isAssigned then acc else acc + 1
        let srcAtoms := splitSepAtoms (← instantiateMVars (hypPredExpr hyp))
        let rewriteSteps := (if steps.size > 0 then steps.size - 1 else 0) + tgtImpsCount
        let wScore : WinScore := {
          negUnsolvedPures := -(unsolved : Int)
          negOverAbsorbed := -(countOverAbsorbed restAtoms tgtAtoms : Int)
          negRewriteSteps := -(rewriteSteps : Int)
          exactAtomHits := (scoreAtomsAgainstTarget srcAtoms tgtAtoms : Int)
        }
        wins := wins.push (fvar, ← (saveState : GrindTacticM _), st, steps, wScore)
      catch e => errs := errs.push m!"from {fvar}:{indentD e.toMessageData}"
    match wins with
    | #[(h, b, st, steps, _)] =>
      (restoreState b : GrindTacticM Unit)
      set st
      return (h, steps)
    | #[] =>
      rollbackTo s0 b0
      let errMsg := MessageData.joinSep errs.toList "\n"
      throwError "framecalc: no hypothesis frames{indentExpr goalTy}\n{errMsg}"
    | _ =>
      let doRank := forceRank || FC.framecalc.rankHyps.get (← getOptions)
      if doRank then
        let scoredWins := wins.mapIdx fun i w => (i, w.2.2.2.2)
        let sortedWins := scoredWins.qsort fun a b =>
          WinScore.gt a.2 b.2 || (!WinScore.gt b.2 a.2 && a.1 < b.1)
        if h : 1 < sortedWins.size then
          let bestPair := sortedWins[0]
          let secondPair := sortedWins[1]
          if WinScore.gt bestPair.2 secondPair.2 then
            if let some (bfvar, bstate, bst, bsteps, _) := wins[bestPair.1]? then
              (restoreState bstate : GrindTacticM Unit)
              set bst
              return (bfvar, bsteps)
      rollbackTo s0 b0
      let winMsg := MessageData.joinSep (wins.toList.map (m!"{·.1}")) ", "
      throwError "framecalc: several hypotheses frame{indentExpr goalTy}\n\
        {winMsg}; select one with `framecalc using h`"

/-- Client API: frame a spatial goal `g` (a private, synthetic-opaque unknown of type `P m`) in
the current session, optionally from a given hypothesis. Returns the winning hypothesis and the
trace (for repack). -/
def frameTaskGoalWithHyp (g : MVarId) (using? : Option Expr := none) :
    GrindContextM (Expr × Array Step) := do
  let ty ← instantiateMVars (← g.getType)
  let some (_, m) ← withCtx (spatialView? ty) |
    throwError "framecalc: not a heap goal{indentExpr ty}"
  discard <| ensureSC (← withCtx (inferType m))
  modify fun s => { s with tasks := s.tasks.push g }
  solveTask g using?

/-- Client API: frame a spatial goal `g` (a private, synthetic-opaque unknown of type `P m`) in
the current session, optionally from a given hypothesis. Returns the trace (for repack). -/
def frameTaskGoal (g : MVarId) (using? : Option Expr := none) : GrindContextM (Array Step) :=
  return (← frameTaskGoalWithHyp g using?).2

/-- Client API: a continuation goal, residual by construction. -/
def newCont (ty : Expr) : GrindContextM Expr := do
  let g ← newUnknown ty (kind := .syntheticOpaque)
  modify fun s => { s with conts := s.conts.push g.mvarId! }
  return g

/-- `H = P`: AC with atom equalities through the E-graph (replacement for `ecancel`). -/
def solvePredEq (g : MVarId) : GrindContextM Unit :=
  withTraceNode `framecalc.search (fun
    | .ok _ => withCtx do addMessageContext m!"solvePredEq: {← instantiateMVars (← g.getType)}"
    | .error _ => return m!"solvePredEq: failed") do
    withCtx do
      let sc ← getSC
      let ty ← instantiateMVars (← g.getType)
      let some (_, lhs, rhs) := ty.eq? | throwError "framecalc: not an equation"
      let (L, hl) ← sc.toCanon lhs
      let (R, hr) ← sc.toCanon rhs
      unless L.size == R.size do
        if let some m ← matchExtraFrame? lhs rhs then
          let pf ← pGet m.pf lhs
          checkPf "predEq" pf ty
          g.assign pf
          return
        throwError "framecalc: {L.size} atoms on the left, {R.size} on the right"
      let mut used := Array.replicate L.size false
      let mut σ := #[]
      let mut hs := #[]
      for t in R do
        Core.checkSystem "framecalc.frame"
        let mut found := false
        for i in [0:L.size] do
          if used[i]! then continue
          match ← matchAtom L[i]! t with
          | .ok m =>
            σ := σ.push i; hs := hs.push m.pf; used := used.set! i true; found := true
            break
          | .error _ => pure ()
        unless found do throwError "framecalc: no left atom matches {t}"
      let hperm ← sc.permute L σ
      let ha ← sc.atomsCongr (σ.map (L[·]!)) R hs
      let eq ← pTrans hl (← pTrans hperm (← pTrans ha (← pSymm hr)))
      let pf ← pGet eq lhs
      checkPf "predEq" pf ty
      g.assign pf

/-- The body of a framecalc call on a root goal list. -/
def frameRoots (roots : List MVarId) : GrindContextM (Array (MVarId × Expr)) :=
  withTraceNode `framecalc (fun _ => return m!"framecalc: {roots.length} goal(s)") do
    -- rule 4: private stand-ins for caller-created metavariables
    let mut map : Std.HashMap MVarId Expr := {}
    for r in roots do
      let ty ← instantiateMVars (← r.getType)
      for mv in ← getMVarsNoDelayed ty do
        if roots.contains mv || map.contains mv then continue
        let d ← mv.getDecl
        if d.kind.isSyntheticOpaque then continue
        let ty' ← substMVars map d.type
        let p ← newUnknown ty' d.userName
        map := map.insert mv p
        modify fun s => { s with standIns := s.standIns.push (mv, p.mvarId!) }
    let mut rootSks := #[]
    for r in roots do
      let ty ← substMVars map (← instantiateMVars (← r.getType))
      let sk ← if (← get).cfg.contRoots.contains r then newCont ty else peel ty
      rootSks := rootSks.push (r, sk)
    for g in (← get).predEqs do solvePredEq g
    for g in (← get).tasks do
      discard <| solveTask g
    let s ← get
    -- a root that is neither a heap goal nor proved by the solvers is an error, not a silent no-op
    if s.tasks.isEmpty && s.predEqs.isEmpty then
      let residual ← closePures
      for (_, sk) in rootSks do
        if let .mvar id := sk then
          if s.pures.contains id && residual.contains id then
            let ty ← instantiateMVars (← id.getType)
            throwError "framecalc: not a heap goal (no `P m` part), \
              and the solvers do not prove it:{indentExpr ty}"
    return rootSks

/-- The body of a client session (§12): `k` builds the root's proof skeleton from private goals. -/
def sessionM (root : MVarId) (k : GrindContextM Expr) : GrindContextM (Array (MVarId × Expr)) :=
  withTraceNode `framecalc (fun _ => return m!"session") do
    return #[(root, ← k)]

end FC
