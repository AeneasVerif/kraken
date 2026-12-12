module

public import LeanQbe.T.Logic.FrameCalc.Frame
public meta import LeanQbe.T.Logic.FrameCalc.Frame
public import LeanQbe.T.Logic.FrameCalc.Repack
public meta import LeanQbe.T.Logic.FrameCalc.Repack
public meta import Lean.Elab.Tactic.Location

/-!
# `framecalc` session runners, public API and tactic syntax

Runs sessions on an ambient or isolated Grind E-graph and elaborates `framecalc` in both `by`
and `sym =>` modes. Provides `runOn`, `runFreshInAmbient`, `runIsolated`, `runFrame`,
`frameMeta`, `runSessionOn`, `runSession`, and the `framecalc` tactic syntax.
Builds on `Frame` and `Repack`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

/-- Run a framecalc body on a Grind goal: `body` returns the roots with their proof skeletons,
`exit` assigns them once, and the residual goals are returned as Grind goals carrying the
session's final E-graph. -/
def runOn (g : Meta.Grind.Goal) (cfg : Config) (body : GrindContextM (Array (MVarId × Expr)))
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (internaliseResiduals : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let opts ← getOptions
  let cfg := { cfg with
    check := cfg.check || framecalc.check.get opts
    fastProp := cfg.fastProp && framecalc.fastProp.get opts }
  let decl ← g.mvarId.getDecl
  let st : FrameState := {
    lctx := decl.lctx, insts := decl.localInstances, egoal := g, cfg, pendingDecls? }
  let (residual, st') ← (do
    let roots ← body
    let residual ← exit roots
    if internaliseResiduals && !residual.isEmpty then
      ensureInternalised
    return residual).run st
  if ← isTracingEnabledFor `framecalc.addr then
    let as := st'.addrStats
    trace[framecalc.addr] "stats: cands={as.candidates} pruned={as.candidatesPruned} \
      procs={as.procs} solver(arr={as.solverArray},bytes={as.solverBytes},match={as.solverMatch},\
      rule={as.solverRule},disch={as.solverDischarge},other={as.solverOther},\
      total={as.totalSolverCalls}) memo={as.memoHits} failed={as.failedHits} \
      resets={as.addFactResets} addrOk={as.addrGrindSolved} rescue={as.addrGrindRescued} \
      addrFail={as.addrGrindFailed} distinct={as.distinctRejects} falsePrune={as.pruneFalsePrunes}"
  return residual.toList.map fun m => { st'.egoal with mvarId := m }

/-! ## Isolated and ambient-fresh `GrindTacticM` runners -/

/-- Run `body` on a fresh `Meta.Grind.Goal` inside the ambient `GrindTacticM` (reusing the
ambient `Sym.State`, `Grind.Params`, and `Grind.Methods`), with lazy context internalisation.
If residual goals are returned to `sym =>`, ensures pending pure hypotheses are internalised. -/
def runFreshInAmbient (root : MVarId) (cfg : Config)
    (body : GrindContextM (Array (MVarId × Expr))) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let decl ← root.getDecl
  let eg ← Elab.Tactic.Grind.liftGrindM do
    let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
    Meta.Grind.mkGoal pm.mvarId!
  runOn eg cfg body (pendingDecls? := some (decl.lctx, decl.localInstances, {}))
    (internaliseResiduals := true)

/-- A fresh Grind goal for `root` with lazy context internalisation (`by` mode). In `sym =>`
mode the ambient goal's E-graph is used instead (`runSessionOn` / `runFreshInAmbient`). -/
def runIsolated {α} (root : MVarId) (k : Meta.Grind.Goal → GrindTacticM α) : TermElabM α := do
  let params ← Meta.Grind.mkDefaultParams {}
  let decl ← root.getDecl
  let (ctx, state, egoal) ← Meta.Grind.GrindM.run (params := params) do
    let methods ← Meta.Grind.getMethods
    let grindCtx ← readThe Meta.Grind.Context
    let symCtx ← readThe Sym.Context
    let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
    let g ← Meta.Grind.mkGoal pm.mvarId!
    let ctx : Elab.Tactic.Grind.Context := {
      elaborator := `framecalc, ctx := grindCtx, sctx := symCtx, methods, params, sym := true }
    return (ctx, ({ grindState := ← get, symState := ← getThe Sym.State, goals := [] } :
      Elab.Tactic.Grind.State), g)
  let (a, _) ← Elab.Tactic.Grind.GrindTacticM.run (k egoal) ctx state
  clearAddrCaches
  return a

/-! ## Public API -/

/-- Frame a root goal list on an E-graph goal (`sym =>` mode). -/
def runFrame (roots : List MVarId) (egoal : Meta.Grind.Goal) (cfg : Config := {}) :
    GrindTacticM (List Meta.Grind.Goal) := do
  if roots.isEmpty then throwError "framecalc: no goals"
  runOn egoal cfg (frameRoots roots)

/-- Frame a root goal list on a fresh E-graph (`by` mode and `MetaM` callers; rule 7 of §9:
siblings share one context). -/
def frameMeta (roots : List MVarId) (cfg : Config := {}) : TermElabM (List MVarId) := do
  let some r0 := roots.head? | throwError "framecalc: no goals"
  let decl ← r0.getDecl
  runIsolated r0 fun eg =>
    return (← runOn eg cfg (frameRoots roots)
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))).map (·.mvarId)

/-- Run a client session (§12) on a Grind goal, in `sym =>` mode: the session starts from the
goal's E-graph and the ambient `Sym` state (hash-consing table, caches), and its continuation goals
carry the E-graph it ended with, which covers every local definition and binder it added. A stepper
therefore never rebuilds an E-graph: each step adds only its own declarations (§13). -/
def runSessionOn (g : Meta.Grind.Goal) (cfg : Config) (k : GrindContextM Expr) :
    GrindTacticM (List Meta.Grind.Goal) :=
  runOn g cfg (sessionM g.mvarId k)

/-- `runSessionOn` from `by` mode, on a fresh E-graph for `root`. -/
def runSession (root : MVarId) (cfg : Config) (k : GrindContextM Expr) :
    TermElabM (List MVarId) := do
  let decl ← root.getDecl
  runIsolated root fun eg =>
    return (← runOn { eg with mvarId := root } cfg (sessionM root k)
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))).map (·.mvarId)

/-! ## Tactic syntax -/

declare_syntax_cat fcRule
syntax ident : fcRule
syntax "→ " ident : fcRule
syntax "← " ident : fcRule
syntax "-" ident : fcRule

/-- Elaborate a `using` term completely, running pending tactic blocks such as `‹…›`. -/
def elabUsing (t : Term) : TermElabM Expr := do
  let e ← Term.withSynthesize (Term.elabTerm t none)
  instantiateMVars e

/-- Resolve an `fcRule` identifier in the local context first (latest non-implementation-detail
local declaration matching `id.getId`), falling back to a global declaration. -/
private def elabRuleEntry (id : Ident) (kind : RuleKind) : TermElabM RuleEntry :=
  withRef id do
    let name := id.getId
    let lctx ← getLCtx
    if let some d := lctx.findDeclRev? fun d =>
        if !d.isImplementationDetail && d.userName == name then some d else none then
      analyzeRuleExpr d.userName d.toExpr kind none
    else
      analyzeRule (← realizeGlobalConstNoOverload id) kind none

def elabConfig (u : Option Term) (rs : Option (Syntax.TSepArray `fcRule ",")) :
    TermElabM Config := do
  let mut extra := #[]
  let mut disabled := #[]
  if let some rs := rs then
    for r in rs.getElems do
      match r with
      | `(fcRule| → $id:ident) =>
        extra := extra.push (← elabRuleEntry id .fwd)
      | `(fcRule| ← $id:ident) =>
        extra := extra.push (← elabRuleEntry id .bwd)
      | `(fcRule| - $id:ident) => disabled := disabled.push (← realizeGlobalConstNoOverload id)
      | `(fcRule| $id:ident) =>
        extra := extra.push (← elabRuleEntry id .eqn)
      | _ => pure ()
  let using? ← u.mapM elabUsing
  let opts ← getOptions
  return {
    extra, disabled, using?,
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }

/-- Roots: the main goal plus every other goal sharing a metavariable with it. -/
def rootsFor (gs : List MVarId) : MetaM (List MVarId) := do
  let some g := gs.head? | return []
  let mvs ← getMVarsNoDelayed (← instantiateMVars (← g.getType))
  let mut out := [g]
  for h in gs.tail do
    let hm ← getMVarsNoDelayed (← instantiateMVars (← h.getType))
    if hm.any (mvs.contains ·) then out := out ++ [h]
  return out

/-- Frame the main goal and every other goal that shares a metavariable with it, on a fresh
E-graph built from the pure hypotheses. -/
syntax (name := tacFramecalc) "framecalc" (" using " term:max)? (" [" fcRule,* "]")? : tactic

@[tactic tacFramecalc] def evalTacFramecalc : Tactic := fun stx => do
  let `(tactic| framecalc $[using $u]? $[[$rs,*]]?) := stx | throwUnsupportedSyntax
  let gs ← getUnsolvedGoals
  if gs.isEmpty then throwNoGoalsToBeSolved
  let roots ← rootsFor gs
  let cfg ← gs.head!.withContext (elabConfig u rs)
  let residual ← frameMeta roots cfg
  setGoals (residual ++ gs.filter (!roots.contains ·))

/-! ### `sym =>` mode: the ambient goal's E-graph -/

private def runGrindFramecalc (u : Option Term)
    (rs : Option (Syntax.TSepArray `fcRule ",")) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let cfg ← g.mvarId.withContext (elabConfig u rs)
  let res ← runFrame [g.mvarId] g cfg
  Elab.Tactic.Grind.replaceMainGoal res

/-- Frame the main goal only, on that goal's existing E-graph, without re-internalising the
local context. -/
syntax (name := grindFramecalc) "framecalc" (" using " term:max)? (" [" fcRule,* "]")? : grind

/-- Alias for `framecalc` in `sym =>` mode (reuses the ambient E-graph directly). -/
syntax (name := grindFframe) "fframe" (" using " term:max)? (" [" fcRule,* "]")? : grind

@[grind_tactic grindFramecalc] def evalGrindFramecalc : GrindTactic := fun stx => do
  let `(grind| framecalc $[using $u]? $[[$rs,*]]?) := stx | throwUnsupportedSyntax
  runGrindFramecalc u rs

@[grind_tactic grindFframe] def evalGrindFframe : GrindTactic := fun stx => do
  let `(grind| fframe $[using $u]? $[[$rs,*]]?) := stx | throwUnsupportedSyntax
  runGrindFramecalc u rs

/-! ## Post-store `pk` folding (`fold_pk`, `foldPkOnGoal`) -/

/-- True if `e` has an atomized list-update shape (`List.set` or `... ++ List.drop ...`). -/
def isReplacedShape (e : Expr) : Bool :=
  let e0 := e.consumeMData
  !e0.hasLooseBVars &&
    (e0.isAppOfArity ``List.set 4 ||
      ((e0.isAppOfArity ``HAppend.hAppend 6 || e0.isAppOfArity ``List.append 3) &&
        e0.appArg!.consumeMData.isAppOfArity ``List.drop 3))

/-- Hook for canonicalizing `List.set` index expressions (registered by `Std/List.lean`). -/
abbrev FoldPkIdxCanon := MVarId → Expr → Meta.Grind.GrindM (Expr × Option Expr)

initialize foldPkIdxCanonHookRef :
    IO.Ref (Option Meta.Grind.Goal → Meta.Grind.GrindM FoldPkIdxCanon) ←
  IO.mkRef fun _ => pure fun _ e => pure (e, none)

private def isPkLenHyp (ty : Expr) : Bool :=
  match ty.consumeMData.eq? with
  | some (_, l, _) =>
    let l0 := l.consumeMData
    l0.isAppOfArity ``List.length 2 && l0.appArg!.consumeMData.isFVar
  | none => false

private def hasEGraphSelfLoop (egoal : Meta.Grind.Goal) (pk : Expr) :
    Meta.Grind.GrindM Bool := do
  let pkId := pk.fvarId!
  let (res, _) ← Meta.Grind.GoalM.run egoal do
    let key ← Meta.Grind.shareCommon pk
    unless ← Meta.Grind.alreadyInternalized key do return false
    Meta.Grind.foldEqc key false fun node acc => do
      if acc then return true
      return node.self.consumeMData != pk && node.self.containsFVar pkId
  return res

private partial def canonListSetIndices? (canonIdx : FoldPkIdxCanon) (mvarId : MVarId)
    (e : Expr) : Meta.Grind.GrindM (Expr × Option Expr) := do
  let e0 := e.consumeMData
  let wrapMData (rhs : Expr) (pf : Expr) : MetaM Expr := do
    mkExpectedTypeHint pf (← mkEq e rhs)
  if e0.isAppOfArity ``List.set 4 then
    let fn := e0.getAppFn
    let α := e0.getArg! 0
    let xs := e0.getArg! 1
    let idx := e0.getArg! 2
    let val := e0.getArg! 3
    let (xs', hxs?) ← canonListSetIndices? canonIdx mvarId xs
    let (idx', hidx?) ← canonIdx mvarId idx
    if hxs?.isNone && hidx?.isNone then
      return (e, none)
    let (rhs, pf) ← mvarId.withContext do
      let fnα := mkApp fn α
      let pf ← match hxs?, hidx? with
        | some hxs, none =>
          mkCongrFun (← mkCongrFun (← mkCongrArg fnα hxs) idx) val
        | none, some hidx =>
          mkCongrFun (← mkCongrArg (mkApp fnα xs) hidx) val
        | some hxs, some hidx =>
          mkCongrFun (← mkCongr (← mkCongrArg fnα hxs) hidx) val
        | none, none => unreachable!
      let rhs := mkApp3 fnα xs' idx' val
      pure (rhs, ← wrapMData rhs pf)
    return (rhs, some pf)
  if e0.isAppOfArity ``List.take 3 || e0.isAppOfArity ``List.drop 3 ||
      e0.isAppOfArity ``List.cons 3 then
    let xs := e0.getArg! 2
    let (xs', hxs?) ← canonListSetIndices? canonIdx mvarId xs
    let some hxs := hxs? | return (e, none)
    let (rhs, pf) ← mvarId.withContext do
      let rhs := mkApp e0.appFn! xs'
      let pf ← mkCongrArg e0.appFn! hxs
      pure (rhs, ← wrapMData rhs pf)
    return (rhs, some pf)
  if listAppendView? e0 |>.isSome then
    let lhs := e0.appFn!.appArg!
    let rhs0 := e0.appArg!
    let (lhs', hl?) ← canonListSetIndices? canonIdx mvarId lhs
    let (rhs', hr?) ← canonListSetIndices? canonIdx mvarId rhs0
    if hl?.isNone && hr?.isNone then return (e, none)
    let (res, pf) ← mvarId.withContext do
      let pre := e0.appFn!.appFn!
      let pf ← match hl?, hr? with
        | some hl, none => mkCongrFun (← mkCongrArg pre hl) rhs0
        | none, some hr => mkCongrArg (mkApp pre lhs) hr
        | some hl, some hr => mkCongr (← mkCongrArg pre hl) hr
        | none, none => unreachable!
      let res := mkApp2 pre lhs' rhs'
      pure (res, ← wrapMData res pf)
    return (res, some pf)
  return (e, none)

private def topoSortPkEqs (eqs : Array (FVarId × FVarId × Expr)) :
    Array (FVarId × FVarId × Expr) := Id.run do
  let mut remaining := eqs
  let mut out := #[]
  while !remaining.isEmpty do
    let mut picked? : Option Nat := none
    for i in [:remaining.size] do
      let pkId := remaining[i]!.1
      let mut referenced := false
      for j in [:remaining.size] do
        if i != j && remaining[j]!.2.2.containsFVar pkId then
          referenced := true
          break
      if !referenced then
        picked? := some i
        break
    let some idx := picked? | break
    out := out.push remaining[idx]!
    remaining := remaining.eraseIdx! idx
  return out

private def mkFoldPkSimpCtx (hpk : Expr) (originName : Name) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  thms ← thms.add (.other originName) #[] hpk
  let congr ← Meta.getSimpCongrTheorems
  Simp.mkContext
    (config := {
      zeta := false, zetaDelta := false, beta := false, eta := false,
      iota := false, proj := false, decide := false, arith := false,
      implicitDefEqProofs := false, failIfUnchanged := false
    })
    (simpTheorems := #[thms])
    (congrTheorems := congr)

private def rewriteExprWithHpk (mvarId : MVarId) (e hpk : Expr) (originName : Name) :
    MetaM (Option (Expr × Expr)) := mvarId.withContext do
  if let some rr ← observing? (mvarId.rewrite e hpk) then
    if rr.mvarIds.isEmpty && rr.eNew != e then
      return some (rr.eNew, rr.eqProof)
  let ctx ← mkFoldPkSimpCtx hpk originName
  let (r, _) ← Meta.simp e ctx
  if r.expr != e then
    return some (r.expr, ← r.getProof)
  return none

private def collectPkEqs (mvarId : MVarId) (egoal? : Option Meta.Grind.Goal)
    (entryFVars? : Option (Std.HashSet FVarId)) :
    Meta.Grind.GrindM (Array (FVarId × FVarId × Expr)) := do
  let lctx ← mvarId.withContext getLCtx
  let mut raw : Array (FVarId × FVarId × Expr) := #[]
  for d? in lctx.decls.toList.reverse do
    let some d := d? | continue
    if d.isImplementationDetail || d.isLet then continue
    if entryFVars?.any (·.contains d.fvarId) then continue
    let ty ← mvarId.withContext do instantiateMVars d.type
    let some (α, lhs, rhs) := ty.eq? | continue
    let .fvar pkId := lhs.consumeMData | continue
    let some pkDecl := lctx.find? pkId | continue
    if pkDecl.isLet then continue
    if let some entry := entryFVars? then
      if entry.contains pkId then continue
      if pkDecl.userName.eraseMacroScopes != `pk then continue
    unless (← mvarId.withContext (whnfR α)).isAppOfArity ``List 1 do continue
    let rhs ← mvarId.withContext do instantiateMVars rhs
    unless isReplacedShape rhs do continue
    if rhs.containsFVar pkId then continue
    if let some eg := egoal? then
      if ← mvarId.withContext (hasEGraphSelfLoop eg (.fvar pkId)) then continue
    raw := raw.push (pkId, d.fvarId, rhs)
  return topoSortPkEqs raw

/-- Fold `pk = L` equations (newest-first in topological order) into the target and/or pure
hypotheses of `mvarId`, canonicalizing `List.set` indices via `foldPkIdxCanonHookRef`.
Returns `(newMVarId?, lctxChanged)`. -/
def foldPkOnGoal (mvarId : MVarId) (loc : Location := .targets #[] true)
    (egoal? : Option Meta.Grind.Goal := none)
    (entryFVars? : Option (Std.HashSet FVarId) := none) :
    Meta.Grind.GrindM (Option MVarId × Bool) := do
  let mut eqs ← collectPkEqs mvarId egoal? entryFVars?
  if eqs.isEmpty then
    return (some mvarId, false)
  let pkEqIds0 : Std.HashSet FVarId :=
    eqs.foldl (init := {}) fun acc (_, hId, _) => acc.insert hId
  let (simplifyTarget, hypIds0) ← mvarId.withContext do
    match loc with
    | .targets hyps st =>
      let mut ids := #[]
      let lctx ← getLCtx
      for hStx in hyps do
        let some d := lctx.findFromUserName? hStx.getId
          | throwError "fold_pk: unknown hypothesis `{hStx}`"
        ids := ids.push d.fvarId
      pure (st, ids)
    | .wildcard =>
      let mut ids := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.isLet || d.isAuxDecl then continue
        if entryFVars?.any (·.contains d.fvarId) then continue
        if pkEqIds0.contains d.fvarId then continue
        let ty ← instantiateMVars d.type
        if !(← isProp ty) || isPkLenHyp ty || (← isSpatialHyp ty) then continue
        ids := ids.push d.fvarId
      pure (true, ids)
  let mut hypIds := hypIds0
  let canonIdx ← mvarId.withContext <| (← foldPkIdxCanonHookRef.get) egoal?
  let mut cur := mvarId
  let mut lctxChanged := false
  for i in [:eqs.size] do
    let (pkId, hpkId, _) := eqs[i]!
    let hpkInfo? ← cur.withContext do
      let some d := (← getLCtx).find? hpkId | return none
      let some (_, _, rhs) := (← instantiateMVars d.type).eq? | return none
      return some (d.toExpr, d.userName, ← instantiateMVars rhs)
    let some (hpkPf, hpkName, rhs) := hpkInfo? | continue
    let canonMVar := if !lctxChanged then egoal?.map (·.mvarId) |>.getD cur else cur
    let (_, hL?) ← canonListSetIndices? canonIdx canonMVar rhs
    let hpkCanon ← cur.withContext do
      match hL? with
      | some hL => mkEqTrans hpkPf hL
      | none => pure hpkPf
    if simplifyTarget then
      let tgt ← cur.withContext do instantiateMVars (← cur.getType)
      if tgt.containsFVar pkId then
        if let some (eNew, eqPf) ← rewriteExprWithHpk cur tgt hpkCanon hpkName then
          if eNew.isTrue then
            let u ← cur.withContext (getLevel tgt)
            cur.assign (mkApp4 (mkConst ``Eq.mpr [u]) tgt eNew eqPf (mkConst ``True.intro))
            return (none, lctxChanged)
          cur ← cur.replaceTargetEq eNew eqPf
    for j in [:hypIds.size] do
      let fid := hypIds[j]!
      let ty? ← cur.withContext do
        let some d := (← getLCtx).find? fid | return none
        let ty ← instantiateMVars d.type
        return if ty.containsFVar pkId then some ty else none
      let some ty := ty? | continue
      if let some (tyNew, eqPf) ← rewriteExprWithHpk cur ty hpkCanon hpkName then
        let res ← cur.replaceLocalDecl fid tyNew eqPf
        cur := res.mvarId
        lctxChanged := true
        let subst := res.subst
        for k in [j + 1 : hypIds.size] do
          if let .fvar newId := subst.get hypIds[k]! then
            hypIds := hypIds.set! k newId
        for k in [i + 1 : eqs.size] do
          let (p, h, r) := eqs[k]!
          let p' := match subst.get p with | .fvar n => n | _ => p
          let h' := match subst.get h with | .fvar n => n | _ => h
          eqs := eqs.set! k (p', h', r)
  return (some cur, lctxChanged)

/-- Fold post-store `pk = L` chains newest-first into the goal (generalizing `rw_pk_sets`). -/
syntax (name := tacFoldPk) "fold_pk" (ppSpace Parser.Tactic.location)? : tactic

/-- Fold post-store `pk = L` chains newest-first inside `sym =>` mode. -/
syntax (name := grindFoldPk) "fold_pk" (ppSpace Parser.Tactic.location)? : grind

@[tactic tacFoldPk] def evalTacFoldPk : Tactic := fun stx => do
  let loc := expandOptLocation stx[1]
  let mvarId ← getMainGoal
  let params ← Meta.Grind.mkDefaultParams {
    ematch := 0, branches := 0, splits := 0, splitIte := false,
    splitMatch := false, splitIndPred := false, splitImp := false,
    ext := false, funext := false, mbtc := false
  }
  let (mNew?, _) ← Meta.Grind.GrindM.run (params := params) (foldPkOnGoal mvarId loc)
  replaceMainGoal mNew?.toList

@[grind_tactic grindFoldPk] def evalGrindFoldPk : GrindTactic := fun stx => do
  let loc := expandOptLocation stx[1]
  let g ← Elab.Tactic.Grind.getMainGoal
  let (mNew?, lctxChanged) ← Elab.Tactic.Grind.liftGrindM <|
    foldPkOnGoal g.mvarId loc (egoal? := some g)
  match mNew? with
  | none => Elab.Tactic.Grind.replaceMainGoal []
  | some mNew =>
    if mNew == g.mvarId then
      Elab.Tactic.Grind.replaceMainGoal [g]
    else if lctxChanged then
      let g' ← Elab.Tactic.Grind.liftGrindM do
        let g0 ← Meta.Grind.mkGoal mNew
        let d ← mNew.getDecl
        Meta.Grind.GoalM.run' g0 <|
          withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
      Elab.Tactic.Grind.replaceMainGoal [g']
    else
      Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := mNew }]

/-! ## Reflective `O(N)` `⋆`-permutation tactics (`sep_perm`, `fperm`) -/

/-- Prove `P = Q`, `P m = Q m`, or `P m ↔ Q m` by `O(N)` reflective `⋆`-permutation. -/
partial def proveSepPermExpr? (tgt0 : Expr) : MetaM (Option Expr) := do
  let tgt := (← instantiateMVars tgt0).cleanupAnnotations
  if let some (eqTy, lhs, rhs) := tgt.eq? then
    let eqTyW ← whnfR eqTy
    if let .forallE _ memTy body _ := eqTyW then
      if !body.hasLooseBVars && body.isProp && (← isMemTy memTy) then
        let sc ← mkSepCtx memTy
        let some pf? ← sc.provePermEq? lhs rhs | return none
        let pf ← pGet pf? lhs
        return some (← mkExpectedTypeHint pf tgt0)
    if let (some (pL, mL), some (pR, mR)) := (← spatialView? lhs, ← spatialView? rhs) then
      if mL == mR || (← withNewMCtxDepth (isDefEq mL mR)) then
        let sc ← mkSepCtx (← inferType mL)
        let some pf? ← sc.provePermEq? pL pR | return none
        let hPQ ← pGet pf? pL
        let hApp ←
          if mL == mR then mkCongrFun hPQ mL
          else mkCongr hPQ (← mkExpectedTypeHint (← mkEqRefl mR) (← mkEq mL mR))
        return some (← mkExpectedTypeHint hApp tgt0)
  if tgt.isAppOfArity ``Iff 2 then
    let propEq ← mkEq (tgt.getArg! 0) (tgt.getArg! 1)
    let some hEq ← proveSepPermExpr? propEq | return none
    return some (← mkExpectedTypeHint (← mkAppM ``iff_of_eq #[hEq]) tgt0)
  return none

private def checkSepPermKernelIfEnabled (label : String) (g : MVarId) (pf tgt : Expr) :
    MetaM Unit := do
  unless framecalc.check.get (← getOptions) do return
  g.withContext do
    let pf ← instantiateMVars pf
    let tgt ← instantiateMVars tgt
    if !pf.hasMVar && !tgt.hasMVar then
      let env ← getEnv
      let lctx ← instantiateLCtxMVars (← getLCtx)
      match Lean.Kernel.check env lctx pf with
      | .error e =>
        throwError "{label} G1: kernel rejected proof\n{e.toMessageData (← getOptions)}"
      | .ok ty =>
        unless Lean.Kernel.isDefEqGuarded env lctx ty tgt do
          throwError "{label} G1: proof of{indentExpr ty}\nclaimed as{indentExpr tgt}"

def runSepPermGoal (g : MVarId) : MetaM Unit := g.withContext do
  let tgt0 ← instantiateMVars (← g.getType)
  let some pf ← proveSepPermExpr? tgt0
    | throwError "sep_perm: goal is not a `⋆`-permutation equality:{indentExpr tgt0}"
  checkSepPermKernelIfEnabled "sep_perm" g pf tgt0
  g.assign pf

def runFpermGoal (g : MVarId) (hStx? : Option Term) : TermElabM Unit := g.withContext do
  let tgt0 ← instantiateMVars (← g.getType)
  let tgt := tgt0.cleanupAnnotations
  if hStx?.isNone then
    if let some pf ← proveSepPermExpr? tgt0 then
      checkSepPermKernelIfEnabled "fperm" g pf tgt0
      g.assign pf
      return
  let some (qPred, mem) ← spatialView? tgt
    | throwError "fperm: expected spatial goal `Q m`, got{indentExpr tgt0}"
  let sc ← mkSepCtx (← inferType mem)
  if let some hStx := hStx? then
    let hPf ← elabUsing hStx
    let hTy := (← instantiateMVars (← inferType hPf)).cleanupAnnotations
    let some (pPred, hMem) ← spatialView? hTy
      | throwError "fperm: `{hStx}` is not a spatial fact:{indentExpr hTy}"
    unless hMem == mem || (← withNewMCtxDepth (isDefEq hMem mem)) do
      throwError "fperm: memory `{hMem}` of `{hStx}` does not match goal memory `{mem}`"
    let some eq? ← sc.provePermEq? pPred qPred
      | throwError "fperm: `{pPred}` is not a `⋆`-permutation of `{qPred}`"
    let pf ← mkExpectedTypeHint (← castHeap hPf eq? hMem) tgt0
    checkSepPermKernelIfEnabled "fperm" g pf tgt0
    g.assign pf
  else
    for d? in (← getLCtx).decls.toList.reverse do
      let some d := d? | continue
      if d.isImplementationDetail then continue
      let dTy := (← instantiateMVars d.type).cleanupAnnotations
      let some (pPred, dMem) ← spatialView? dTy | continue
      unless dMem == mem || (← withNewMCtxDepth (isDefEq dMem mem)) do continue
      if let some eq? ← sc.provePermEq? pPred qPred then
        let pf ← mkExpectedTypeHint (← castHeap d.toExpr eq? dMem) tgt0
        checkSepPermKernelIfEnabled "fperm" g pf tgt0
        g.assign pf
        return
    throwError "fperm: no spatial hypothesis in context is a `⋆`-permutation of{indentExpr tgt0}"

/-- Close a `P = Q` (or `P m = Q m` / `P m ↔ Q m`) `⋆`-tree permutation goal in `O(N)`. -/
syntax (name := tacSepPerm) "sep_perm" : tactic

/-- Close a `P = Q` `⋆`-tree permutation goal inside `sym =>` mode in `O(N)`. -/
syntax (name := grindSepPerm) "sep_perm" : grind

/-- Close `Q m` from `h : P m` (or a matching spatial hypothesis in context) by `O(N)`
`⋆`-permutation without `sep_cast h (by ac_rfl)`. -/
syntax (name := tacFperm) "fperm" (ppSpace colGt term)? : tactic

/-- Close `Q m` from `h : P m` (or a matching spatial hypothesis in context) inside `sym =>` mode
by `O(N)` `⋆`-permutation. -/
syntax (name := grindFperm) "fperm" (ppSpace colGt term)? : grind

@[tactic tacSepPerm] def evalTacSepPerm : Tactic := fun _ => do
  let g ← getMainGoal
  runSepPermGoal g
  replaceMainGoal []

@[grind_tactic grindSepPerm] def evalGrindSepPerm : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  runSepPermGoal g.mvarId
  Elab.Tactic.Grind.replaceMainGoal []

@[tactic tacFperm] def evalTacFperm : Tactic := fun stx => do
  let `(tactic| fperm $[$h?]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  runFpermGoal g h?
  replaceMainGoal []

@[grind_tactic grindFperm] def evalGrindFperm : GrindTactic := fun stx => do
  let `(grind| fperm $[$h?]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  runFpermGoal g.mvarId h?
  Elab.Tactic.Grind.replaceMainGoal []

end FC
