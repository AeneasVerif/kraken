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
  let mut canonIdx? : Option FoldPkIdxCanon := none
  let mut cur := mvarId
  let mut lctxChanged := false
  for i in [:eqs.size] do
    let (pkId, hpkId, _) := eqs[i]!
    let usedInTgt ← if simplifyTarget then
        cur.withContext do return (← instantiateMVars (← cur.getType)).containsFVar pkId
      else pure false
    let usedInHyps ← if usedInTgt then pure true else
      cur.withContext do
        let lc ← getLCtx
        hypIds.anyM fun fid => do
          let some d := lc.find? fid | return false
          return (← instantiateMVars d.type).containsFVar pkId
    if !usedInTgt && !usedInHyps then continue
    let hpkInfo? ← cur.withContext do
      let some d := (← getLCtx).find? hpkId | return none
      let some (_, _, rhs) := (← instantiateMVars d.type).eq? | return none
      return some (d.toExpr, d.userName, ← instantiateMVars rhs)
    let some (hpkPf, hpkName, rhs) := hpkInfo? | continue
    let canonIdx ← match canonIdx? with
      | some f => pure f
      | none =>
        let f ← cur.withContext <| (← foldPkIdxCanonHookRef.get) egoal?
        canonIdx? := some f
        pure f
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

/-! ## Reflective `O(N)` `⋆`-permutation & framing tactics (`sep_perm`, `fperm`, `sep_frame`) -/

/-- Transparency-guarded memory comparison: never triggers default-transparency `isDefEq`.
When `allowAssignTarget := true` and `mem` is an assignable metavariable (e.g. `{m}` in
`probe_step_facts ... (by fperm hm)`), assigns `mem := hMem` safely. -/
def sameMemSafe? (m1 m2 : Expr) (allowAssignTarget : Bool := false) : MetaM Bool := do
  let m1 ← instantiateMVars m1
  let m2 ← instantiateMVars m2
  if m1 == m2 then return true
  if allowAssignTarget then
    if let .mvar id := m2.cleanupAnnotations then
      if ← id.isAssignable then
        return ← withReducibleZeta (isDefEq m2 m1)
  if ← withNewMCtxDepth (withReducibleZeta (isDefEq m1 m2)) then return true
  withNewMCtxDepth (withReducibleInstancesZeta (isDefEq m1 m2))

/-- Wrap `pf` in `mkExpectedTypeHint` only when its inferred type is not already syntactically
equal to `tgt`, avoiding duplicate copies of large goal expressions in `.olean.private`. -/
def ensureExpectedType (pf tgt : Expr) : MetaM Expr := do
  let tgt ← instantiateMVars tgt
  if (← instantiateMVars (← inferType pf)) == tgt then return pf
  mkExpectedTypeHint pf tgt

/-- Transport `hPf : pPred hMem` to `pPred mem` when `hMem` and `mem` are safely defeq. -/
private def castHeapMem (hPf pPred hMem mem : Expr) : MetaM Expr := do
  if hMem == mem then return hPf
  let hEq ← mkExpectedTypeHint (← mkEqRefl mem) (← mkEq hMem mem)
  mkEqMP (← mkCongrArg pPred hEq) hPf

/-- Resolve `[d1, d2, ...]` explicit unfold targets: local `let` bindings become `FVarId`s,
global constants become `Name`s. -/
def elabUnfoldTargets (ids : Array Ident) : TermElabM (Array Name × Array FVarId) := do
  let mut consts : Array Name := #[]
  let mut lets : Array FVarId := #[]
  let lctx ← getLCtx
  for id in ids do
    let isLet? ← withRef id do
      let name := id.getId
      if let some d := lctx.findDeclRev? fun d =>
          if !d.isImplementationDetail && d.isLet && d.userName == name then some d else none then
        return Sum.inl d.fvarId
      else
        return Sum.inr (← realizeGlobalConstNoOverload id)
    match isLet? with
    | .inl fv => lets := lets.push fv
    | .inr nm => consts := consts.push nm
  return (consts, lets)

/-- Prove `P = Q`, `P m = Q m`, or `P m ↔ Q m` by `O(N)` kernel-safe reflective `⋆`-permutation,
returning structured mismatch diagnostics on failure. -/
partial def proveSepPermExprWithDiag? (tgt0 : Expr)
    (unfoldConsts : Array Name := #[]) (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := true)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) :
    MetaM (Except (Option PermDiag) Expr) := do
  let tgt := (← instantiateMVars tgt0).cleanupAnnotations
  if let some (eqTy, lhs, rhs) := tgt.eq? then
    let eqTyW ← whnfR eqTy
    if let .forallE _ memTy body _ := eqTyW then
      if !body.hasLooseBVars && body.isProp && (← isMemTy memTy) then
        let sc ← mkSepCtx memTy
        match ← sc.provePermEqWithDiag? lhs rhs (allowReducible := true)
            unfoldConsts unfoldLets allowFrameMVar (extraAtomMatch? := extraAtomMatch?) with
        | .ok pf? =>
          let pf ← pGet pf? (← instantiateMVars lhs)
          return .ok (← ensureExpectedType pf tgt0)
        | .error diag => return .error (some diag)
    if let (some (pL, mL), some (pR, mR)) := (← spatialView? lhs, ← spatialView? rhs) then
      if ← sameMemSafe? mL mR then
        let sc ← mkSepCtx (← inferType mL)
        match ← sc.provePermEqWithDiag? pL pR (allowReducible := true)
            unfoldConsts unfoldLets allowFrameMVar (extraAtomMatch? := extraAtomMatch?) with
        | .ok pf? =>
          let hPQ ← pGet pf? (← instantiateMVars pL)
          let hApp ←
            if mL == mR then mkCongrFun hPQ mL
            else mkCongr hPQ (← mkExpectedTypeHint (← mkEqRefl mR) (← mkEq mL mR))
          return .ok (← ensureExpectedType hApp tgt0)
        | .error diag => return .error (some diag)
  if tgt.isAppOfArity ``Iff 2 then
    let propEq ← mkEq (tgt.getArg! 0) (tgt.getArg! 1)
    match ← proveSepPermExprWithDiag? propEq unfoldConsts unfoldLets allowFrameMVar
        extraAtomMatch? with
    | .ok hEq =>
      return .ok (← ensureExpectedType (← mkAppM ``iff_of_eq #[hEq]) tgt0)
    | .error d => return .error d
  return .error none

/-- Prove `P = Q`, `P m = Q m`, or `P m ↔ Q m` by `O(N)` kernel-safe reflective `⋆`-permutation. -/
partial def proveSepPermExpr? (tgt0 : Expr)
    (unfoldConsts : Array Name := #[]) (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := true) : MetaM (Option Expr) := do
  match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets allowFrameMVar with
  | .ok pf => return some pf
  | .error _ => return none

def checkKernelPfIfEnabled (label : String) (pf tgt : Expr) : MetaM Unit := do
  unless framecalc.check.get (← getOptions) do return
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

def checkSepPermKernelIfEnabled (label : String) (g : MVarId) (pf tgt : Expr) :
    MetaM Unit :=
  g.withContext (checkKernelPfIfEnabled label pf tgt)

def runSepPermGoalCore (g : MVarId) (unfoldConsts : Array Name := #[])
    (unfoldLets : Array FVarId := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "sep_perm") : MetaM Unit := g.withContext do
  let tgt0 ← instantiateMVars (← g.getType)
  match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets (allowFrameMVar := true)
      extraAtomMatch? with
  | .ok pf =>
    let tgtInst ← instantiateMVars tgt0
    checkSepPermKernelIfEnabled label g pf tgtInst
    g.assign pf
  | .error (some diag) =>
    throwError "{label}: goal is not a `⋆`-permutation equality (reducible transparency):\
      {indentExpr tgt0}{formatPermDiag diag label}"
  | .error none =>
    throwError "{label}: goal is not a `⋆`-permutation equality:{indentExpr tgt0}"

def runSepPermGoal (g : MVarId) : MetaM Unit :=
  runSepPermGoalCore g

def runSepPermGoalStx (g : MVarId) (unfoldIds : Array Ident := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "sep_perm") : TermElabM Unit :=
  g.withContext do
    let (consts, lets) ← elabUnfoldTargets unfoldIds
    runSepPermGoalCore g consts lets extraAtomMatch? label

/-- Solve spatial target `qPred mem` from either an explicit proof term or context search
using `O(N)` kernel-safe reflective permutation (with optional partial frame `?F`). -/
def solveFpermSpatialExpr (label : String) (tgt0 qPred mem : Expr)
    (hPf? : Option (Expr × String)) (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) : MetaM Expr := do
  let sc ← mkSepCtx (← inferType mem)
  if let some (hPf, hDesc) := hPf? then
    let hTy := (← instantiateMVars (← inferType hPf)).cleanupAnnotations
    let some (pPred, hMem) ← spatialView? hTy
      | throwError "{label}: `{hDesc}` is not a spatial fact:{indentExpr hTy}"
    unless ← sameMemSafe? hMem mem (allowAssignTarget := true) do
      throwError "{label}: memory `{hMem}` of `{hDesc}` does not match goal memory `{mem}`"
    let mem ← instantiateMVars mem
    match ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
        unfoldConsts unfoldLets (allowFrameMVar := true) (extraAtomMatch? := extraAtomMatch?) with
    | .ok eq? =>
      let hPfM ← castHeapMem hPf pPred hMem mem
      ensureExpectedType (← castHeap hPfM eq? mem) tgt0
    | .error diag =>
      throwError "{label}: `{hDesc}` is not a `⋆`-permutation of goal:\
        {formatPermDiag diag label hDesc}"
  else
    let mut firstSameMem? : Option (LocalDecl × Expr) := none
    for d? in (← getLCtx).decls.toList.reverse do
      let some d := d? | continue
      if d.isImplementationDetail then continue
      let dTy := (← instantiateMVars d.type).cleanupAnnotations
      let some (pPred, dMem) ← spatialView? dTy | continue
      unless ← sameMemSafe? dMem mem do continue
      if firstSameMem?.isNone then firstSameMem? := some (d, pPred)
      let saved ← saveState
      match ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
          unfoldConsts unfoldLets (allowFrameMVar := true) (computeDiag := false)
          (extraAtomMatch? := extraAtomMatch?) with
      | .ok eq? =>
        let hPfM ← castHeapMem d.toExpr pPred dMem mem
        return ← ensureExpectedType (← castHeap hPfM eq? mem) tgt0
      | .error _ => restoreState saved
    if let some (d, pPred) := firstSameMem? then
      if let .error diag ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
          unfoldConsts unfoldLets (allowFrameMVar := true) (computeDiag := true)
          (extraAtomMatch? := extraAtomMatch?) then
        throwError "{label}: no spatial hypothesis in context matches{indentExpr tgt0}\n\
          closest hypothesis `{d.userName}` mismatch:\
          {formatPermDiag diag label d.userName.toString}"
    throwError "{label}: no spatial hypothesis in context is a `⋆`-permutation of{indentExpr tgt0}"

/-- Solve `Q m`, `m =*> Q`, `∃ F, (Q ⋆ F) m`, or `P = Q` via `O(N)` `SepTree` permutation. -/
def solveFpermTargetExpr (label : String) (tgt0 : Expr) (hPf? : Option (Expr × String))
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) : MetaM Expr := do
  let tgt0 ← instantiateMVars tgt0
  let tgt := tgt0.cleanupAnnotations
  if hPf?.isNone then
    match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets (allowFrameMVar := true)
        extraAtomMatch? with
    | .ok pf => return pf
    | .error (some diag) =>
      throwError "{label}: equality goal is not a `⋆`-permutation:{indentExpr tgt0}\
        {formatPermDiag diag label}"
    | .error none => pure ()
  if tgt.isAppOf ``LeanQbe.T.FC.contains && tgt.getAppNumArgs ≥ 2 then
    let args := tgt.getAppArgs
    let mem := args[args.size - 2]!
    let pPred := args[args.size - 1]!
    let sc ← mkSepCtx (← inferType mem)
    let fMV ← mkFreshExprMVar sc.predTy (userName := `F)
    let sepPred := sc.mkSep pPred fMV
    let pfSep ← solveFpermSpatialExpr label (mkApp sepPred mem) sepPred mem hPf?
      unfoldConsts unfoldLets extraAtomMatch?
    return ← ensureExpectedType (← mkAppM ``LeanQbe.T.FC.contains_of_sep #[pfSep]) tgt0
  if tgt.isAppOfArity ``Exists 2 then
    let α := tgt.getArg! 0
    let p := tgt.getArg! 1
    if ← isHeapPredTy α then
      let fMV ← mkFreshExprMVar α (userName := `F)
      let body := (mkApp p fMV).headBeta
      if let some (qPred, mem) ← spatialView? body.cleanupAnnotations then
        let pfBody ← solveFpermSpatialExpr label body qPred mem hPf?
          unfoldConsts unfoldLets extraAtomMatch?
        let u ← getLevel α
        return ← ensureExpectedType
          (mkApp4 (mkConst ``Exists.intro [u]) α p (← instantiateMVars fMV) pfBody) tgt0
  let some (qPred, mem) ← spatialView? tgt
    | throwError "{label}: expected spatial goal `Q m`, got{indentExpr tgt0}"
  solveFpermSpatialExpr label tgt0 qPred mem hPf? unfoldConsts unfoldLets extraAtomMatch?

def runFpermGoal (g : MVarId) (hStx? : Option Term) (unfoldIds : Array Ident := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "fperm") : TermElabM Unit := g.withContext do
  let (unfoldConsts, unfoldLets) ← elabUnfoldTargets unfoldIds
  let hPf? ← hStx?.mapM fun hStx => do
    let pf ← elabUsing hStx
    return (← instantiateMVars pf, (toString hStx.raw.prettyPrint).trimAscii.toString)
  let tgt0 ← instantiateMVars (← g.getType)
  let pf ← solveFpermTargetExpr label tgt0 hPf? unfoldConsts unfoldLets extraAtomMatch?
  checkSepPermKernelIfEnabled label g pf (← instantiateMVars tgt0)
  g.assign pf

/-! ### Framing & `sep_mono` generalization (`sep_frame`) -/

private structure AnalyzedImp where
  mvars  : Array Expr
  srcP   : Expr
  tgtP   : Expr
  impFn  : Expr

/-- Analyze a spatial implication term `f : ∀ …, (m : Mem) → P m → Q m` (allowing `m` at any
binder position before `h : P m`) into fresh metavariables, `(srcP, tgtP)`, and normalized
`impFn : ∀ m, srcP m → tgtP m`. -/
private def analyzeImpLemma (fExpr memTy : Expr) : MetaM (Option AnalyzedImp) := do
  let fTy ← instantiateMVars (← inferType fExpr)
  forallTelescopeReducing fTy fun xs body => do
    if xs.size < 2 then return none
    let hVar := xs.back!
    let hTy := (← instantiateMVars (← inferType hVar)).cleanupAnnotations
    let bodyClean := (← instantiateMVars body).cleanupAnnotations
    unless hTy.isApp && bodyClean.isApp do return none
    let mVar := bodyClean.appArg!
    unless mVar.isFVar && hTy.appArg! == mVar do return none
    let some mIdx := xs.findIdx? (· == mVar) | return none
    if mIdx == xs.size - 1 then return none
    unless ← sameMemSafe? (← inferType mVar) memTy do return none
    let srcP0 := hTy.appFn!
    let tgtP0 := bodyClean.appFn!
    if srcP0.containsFVar mVar.fvarId! || tgtP0.containsFVar mVar.fvarId! then return none
    -- Instantiate all binders except `mIdx` and `xs.size - 1` with fresh metavariables
    let mut substXs : Array Expr := #[]
    let mut mvars : Array Expr := #[]
    for k in [:xs.size] do
      if k == mIdx || k == xs.size - 1 then
        substXs := substXs.push xs[k]!
      else
        let xDecl ← xs[k]!.fvarId!.getDecl
        let xTy := xDecl.type.replaceFVars (xs.extract 0 k) substXs
        let mv ← mkFreshExprMVar xTy (userName := xDecl.userName)
        mvars := mvars.push mv
        substXs := substXs.push mv
    let srcP := srcP0.replaceFVars xs substXs
    let tgtP := tgtP0.replaceFVars xs substXs
    let impFn ← withLocalDeclD `m' memTy fun m' => do
      withLocalDeclD `h' (mkApp srcP m') fun h' => do
        let args := substXs.set! mIdx m' |>.set! (xs.size - 1) h'
        mkLambdaFVars #[m', h'] (mkAppN fExpr args)
    return some { mvars, srcP, tgtP, impFn }

/-- Match a pattern atom list `pat` against unused atoms of `pool` (indexed by `availIdxs`),
committing reducible+zeta unifications on unique match. Returns matched indices into `pool` and
pointwise equalities `pat[k] = pool[idx]`. -/
private def matchPatternSubset? (pool : Array Expr) (availIdxs : Array Nat) (pat : Array Expr) :
    MetaM (Option (Array Nat × Array Pf)) := do
  let saved ← saveState
  let mut used := Array.replicate availIdxs.size false
  let mut chosen : Array Nat := #[]
  let mut eqs : Array Pf := #[]
  for p0 in pat do
    let p ← instantiateMVars p0
    let mut found? : Option (Nat × Pf) := none
    -- Prefer exact syntactic match first
    for ai in [:availIdxs.size] do
      if used[ai]! then continue
      let poolIdx := availIdxs[ai]!
      if pool[poolIdx]! == p then
        found? := some (ai, none)
        break
    if found?.isNone then
      for ai in [:availIdxs.size] do
        if used[ai]! then continue
        let poolIdx := availIdxs[ai]!
        let cand := pool[poolIdx]!
        let sProbe ← saveState
        let ok ← withReducibleZeta (isDefEq p cand)
        if ok then
          let p' ← instantiateMVars p
          let eqPf ← if p' == cand then pure none
            else pure (some (← mkExpectedTypeHint (← mkEqRefl cand) (← mkEq p' cand)))
          found? := some (ai, eqPf)
          break
        else
          restoreState sProbe
    match found? with
    | some (ai, eqPf) =>
      used := used.set! ai true
      chosen := chosen.push availIdxs[ai]!
      eqs := eqs.push eqPf
    | none =>
      restoreState saved
      return none
  return some (chosen, eqs)

/-- Build right-associated conjunction of `steps` followed by optional `sharedPred`, and apply
`sep_imp_l` / `Std.ExtHashMap.sep_mono` along the chain. -/
private partial def applySepMonoChain (sc : SepCtx)
    (steps : Array (Expr × Expr × Expr))
    (shared? : Option (Expr × Expr × Option Expr))
    (idx : Nat) (mem curH : Expr) : MetaM Expr := do
  if hlt : idx < steps.size then
    let (_, _, impFn) := steps[idx]
    let isLast := idx + 1 == steps.size && shared?.isNone
    if isLast then
      return mkApp2 impFn mem curH
    let tailIsId := idx + 1 == steps.size && (shared?.bind (·.2.2)).isNone
    if tailIsId then
      return ← mkAppM ``LeanQbe.T.FC.sep_imp_l #[impFn, curH]
    let mut tailL : Expr := match shared? with
      | some (shL, _, _) => shL
      | none => steps.back!.1
    let endIdx := if shared?.isSome then steps.size else steps.size - 1
    for t in [idx + 1 : endIdx] do
      let k := endIdx - 1 - (t - (idx + 1))
      tailL := sc.mkSep steps[k]!.1 tailL
    let tailImp ← withLocalDeclD `m' sc.memTy fun m' => do
      withLocalDeclD `h' (mkApp tailL m') fun h' => do
        let body ← applySepMonoChain sc steps shared? (idx + 1) m' h'
        mkLambdaFVars #[m', h'] body
    mkAppM ``Std.ExtHashMap.sep_mono #[impFn, tailImp, curH]
  else
    match shared? with
    | some (_, _, some shImp) => return mkApp2 shImp mem curH
    | _ => return curH

private def foldGroupedPreds (sc : SepCtx) (preds : Array Expr)
    (tail? : Option Expr) : Expr := Id.run do
  match tail? with
  | some t => preds.foldr (fun p acc => sc.mkSep p acc) t
  | none =>
    if preds.isEmpty then sc.empE
    else preds.pop.foldr (fun p acc => sc.mkSep p acc) preds.back!

/-- Select the best spatial hypothesis in context for `sep_frame` on heap `mem`:
prefers the hypothesis with the most matched target atoms (ties broken newest-first). -/
private def selectBestFrameHyp (sc : SepCtx) (mem qUnf : Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId) :
    MetaM (Option (LocalDecl × Expr × Expr)) := do
  let R ← sc.flattenAtomsReducible qUnf
  let mut best? : Option (Nat × LocalDecl × Expr × Expr) := none
  for d? in (← getLCtx).decls.toList.reverse do
    let some d := d? | continue
    if d.isImplementationDetail then continue
    let dTy := (← instantiateMVars d.type).cleanupAnnotations
    let some (pPred, dMem) ← spatialView? dTy | continue
    unless ← sameMemSafe? dMem mem do continue
    let pUnf ← unfoldExplicitTargets pPred unfoldConsts unfoldLets
    let L ← sc.flattenAtomsReducible pUnf
    let saved ← saveState
    let res ← matchAtomsCore L R none false
    restoreState saved
    let score := res.matched.foldl (init := 0) fun acc m => if m.isSome then acc + 1 else acc
    match best? with
    | none => best? := some (score, d, pPred, dMem)
    | some (bScore, _, _, _) =>
      if score > bScore then
        best? := some (score, d, pPred, dMem)
  return best?.map fun (_, d, p, m) => (d, p, m)

/-- Core implementation of `sep_frame`: cancels matching atoms in `O(N)` via kernel-safe
lambda-abstracted reflective permutations, solves any unique frame `?F`, applies any explicit
`using [f1, ...]` spatial implications via `sep_imp_l` / `sep_mono`, and returns residual subgoals
(at most one implication subgoal `∀ m', remL m' → remR m'` plus unassigned `Prop` side-goals). -/
def runSepFrameGoal (g : MVarId) (hStx? : Option Term) (unfoldIds : Array Ident := #[])
    (usingTerms : Array Term := #[]) : TermElabM (List MVarId) := g.withContext do
  let (unfoldConsts, unfoldLets) ← elabUnfoldTargets unfoldIds
  let tgt0 ← instantiateMVars (← g.getType)
  let tgt := tgt0.cleanupAnnotations
  -- If no `using` lemmas and `fperm` closes outright (including `=`, `↔`, `=*>`, `∃ F`), fast-path!
  if usingTerms.isEmpty then
    let saved ← saveState
    if (← observing? (runFpermGoal g hStx? unfoldIds)).isSome then
      return []
    restoreState saved
  -- Unwrap `m =*> P` or `∃ F : Mem → Prop, Q m` if present
  let mut wrapProof : Expr → MetaM Expr := pure
  let mut workTgt0 := tgt0
  if tgt.isAppOf ``LeanQbe.T.FC.contains && tgt.getAppNumArgs ≥ 2 then
    let args := tgt.getAppArgs
    let mem := args[args.size - 2]!
    let pPred := args[args.size - 1]!
    let sc ← mkSepCtx (← inferType mem)
    let fMV ← mkFreshExprMVar sc.predTy (userName := `F)
    workTgt0 := mkApp (sc.mkSep pPred fMV) mem
    wrapProof := fun pf => do
      mkExpectedTypeHint (← mkAppM ``LeanQbe.T.FC.contains_of_sep #[pf]) (← instantiateMVars tgt0)
  else if tgt.isAppOfArity ``Exists 2 then
    let α := tgt.getArg! 0
    let p := tgt.getArg! 1
    if ← isHeapPredTy α then
      let fMV ← mkFreshExprMVar α (userName := `F)
      let body := (mkApp p fMV).headBeta
      if (← spatialView? body.cleanupAnnotations).isSome then
        workTgt0 := body
        wrapProof := fun pf => do
          let u ← getLevel α
          mkExpectedTypeHint
            (mkApp4 (mkConst ``Exists.intro [u]) α p (← instantiateMVars fMV) pf)
            (← instantiateMVars tgt0)
  let some (qPred, mem) ← spatialView? workTgt0.cleanupAnnotations
    | throwError "sep_frame: expected spatial goal `Q m`, got{indentExpr tgt0}"
  let memTy ← inferType mem
  let sc ← mkSepCtx memTy
  let qUnf ← unfoldExplicitTargets qPred unfoldConsts unfoldLets
  let (hPfRaw, pPred, hMem) ←
    if let some hStx := hStx? then
      let hPf ← elabUsing hStx
      let hTy := (← instantiateMVars (← inferType hPf)).cleanupAnnotations
      let some (pPred, hMem) ← spatialView? hTy
        | throwError "sep_frame: `{hStx}` is not a spatial fact:{indentExpr hTy}"
      unless ← sameMemSafe? hMem mem (allowAssignTarget := true) do
        throwError "sep_frame: memory `{hMem}` of `{hStx}` does not match goal memory `{mem}`"
      pure (hPf, pPred, hMem)
    else
      let some (d, pPred, dMem) ← selectBestFrameHyp sc mem qUnf unfoldConsts unfoldLets
        | throwError "sep_frame: no spatial hypothesis about `{mem}` found in context"
      pure (d.toExpr, pPred, dMem)
  let mem ← instantiateMVars mem
  let hPfMem ← castHeapMem hPfRaw pPred hMem mem
  let pUnf ← unfoldExplicitTargets pPred unfoldConsts unfoldLets
  let hPfUnf ← if pUnf == pPred then pure hPfMem
    else mkExpectedTypeHint hPfMem (mkApp pUnf mem)
  let L ← sc.flattenAtomsReducible pUnf
  let R ← sc.flattenAtomsReducible qUnf
  let frameIdx? ← match ← findUniqueFrameMVar? L R with
    | some fi? => pure fi?
    | none => pure none
  let res ← matchAtomsCore L R frameIdx? (allowTargetMVars := true)
  let R ← R.mapM instantiateMVars
  let qUnf ← instantiateMVars qUnf
  let mut matchedPairs : Array (Nat × Nat × Pf) := #[]
  let mut remRIdxs : Array Nat := #[]
  for j in [:R.size] do
    if frameIdx? == some j then continue
    match res.matched[j]! with
    | some (i, eqPf) => matchedPairs := matchedPairs.push (i, j, eqPf)
    | none => remRIdxs := remRIdxs.push j
  let mut remLIdxs : Array Nat := #[]
  for i in [:L.size] do
    if !res.usedL[i]! then remLIdxs := remLIdxs.push i
  -- Match explicit `using [f1, ...]` implication lemmas against remaining atoms
  let mut monoSteps : Array (Expr × Expr × Expr) := #[]
  let mut extraGoals : Array MVarId := #[]
  for fTerm in usingTerms do
    let fExpr ← Term.elabTerm fTerm none
    let some ai ← analyzeImpLemma fExpr memTy
      | throwError "sep_frame: `using` lemma `{fTerm}` must have type `∀ m, P m → Q m`"
    let aiSrcU ← unfoldExplicitTargets ai.srcP unfoldConsts unfoldLets
    let aiTgtU ← unfoldExplicitTargets ai.tgtP unfoldConsts unfoldLets
    let patL ← sc.flattenAtomsReducible aiSrcU
    let patR ← sc.flattenAtomsReducible aiTgtU
    let some (chosenL, _) ← matchPatternSubset? L remLIdxs patL
      | throwError "sep_frame: `using` lemma `{fTerm}` premise `{ai.srcP}` does not match source"
    let some (chosenR, _) ← matchPatternSubset? R remRIdxs patR
      | throwError "sep_frame: `using` lemma `{fTerm}` conclusion `{ai.tgtP}` does not match goal"
    let srcPredInst ← instantiateMVars ai.srcP
    let tgtPredInst ← instantiateMVars ai.tgtP
    let impFnInst ← instantiateMVars ai.impFn
    -- Wrap `impFnInst` to match canonical `chosenL`/`chosenR` if tree shapes differ
    let stepSrc := sc.canon (chosenL.map (L[·]!))
    let stepTgt := sc.canon (chosenR.map (R[·]!))
    let eqSrc ← sc.provePermEq? stepSrc srcPredInst (allowReducible := true)
    let eqTgt ← sc.provePermEq? tgtPredInst stepTgt (allowReducible := true)
    let some eqSrc := eqSrc
      | throwError "sep_frame: internal error aligning `using` premise `{fTerm}`"
    let some eqTgt := eqTgt
      | throwError "sep_frame: internal error aligning `using` conclusion `{fTerm}`"
    let normImp ← if eqSrc.isNone && eqTgt.isNone then pure impFnInst else
      withLocalDeclD `m' memTy fun m' =>
        withLocalDeclD `h' (mkApp stepSrc m') fun h' => do
          let h1 ← castHeap h' eqSrc m'
          let h2 := mkApp2 impFnInst m' h1
          let h3 ← castHeap h2 eqTgt m'
          mkLambdaFVars #[m', h'] h3
    for mv in ai.mvars do
      let mid := mv.mvarId!
      unless ← mid.isAssigned do
        let mty ← instantiateMVars (← mid.getType)
        unless ← isProp mty do
          throwError
            "sep_frame: `using` `{fTerm}` has undetermined non-Prop arg `{mv}`:{indentExpr mty}"
        extraGoals := extraGoals.push mid
    monoSteps := monoSteps.push (stepSrc, stepTgt, normImp)
    remLIdxs := remLIdxs.filter (!chosenL.contains ·)
    remRIdxs := remRIdxs.filter (!chosenR.contains ·)
  -- Handle frame metavariable `?F` after `using` lemmas
  let mut frameAssigned := false
  if let some fIdx := frameIdx? then
    unless remRIdxs.isEmpty do
      let remRExprs := remRIdxs.map (R[·]!)
      let msg := MessageData.joinSep (remRExprs.toList.map fun e => m!"{e}") "\n"
      throwError "sep_frame: cannot solve frame `{R[fIdx]!}` while unmatched goal atoms remain:\
        {indentD msg}"
    let fVal := sc.canon (remLIdxs.map (L[·]!))
    let fMV ← instantiateMVars R[fIdx]!
    unless ← isDefEq fMV fVal do
      throwError "sep_frame: failed to assign frame `{fMV}` to `{fVal}`"
    -- Add the frame atoms to `matchedPairs` so they cancel cleanly
    let qUnfInst ← instantiateMVars qUnf
    let workTgtInst ← instantiateMVars workTgt0
    if monoSteps.isEmpty then
      let some eq? ← sc.provePermEq? pUnf qUnfInst (allowReducible := true)
        | throwError "sep_frame: internal error closing frame permutation"
      let pf0 ← ensureExpectedType (← castHeap hPfUnf eq? mem) workTgtInst
      let pf ← wrapProof pf0
      checkSepPermKernelIfEnabled "sep_frame" g pf (← instantiateMVars tgt0)
      g.assign pf
      return extraGoals.toList
    -- When both `using` lemmas AND `?F` were used: frame atoms move into `shared`!
    for i in remLIdxs do
      matchedPairs := matchedPairs.push (i, fIdx, none)
    remLIdxs := #[]
    frameAssigned := true
  -- Build optional residual implication subgoal for any still-unmatched atoms
  let mut residualGoals : Array MVarId := #[]
  let mut allSteps : Array (Expr × Expr × Expr) := #[]
  if !remLIdxs.isEmpty || !remRIdxs.isEmpty then
    let remLPred := sc.canon (remLIdxs.map (L[·]!))
    let remRPred := sc.canon (remRIdxs.map (R[·]!))
    let subTy ← withLocalDeclD `m' memTy fun m' => do
      mkForallFVars #[m'] (← mkArrow (mkApp remLPred m') (mkApp remRPred m'))
    let subMV ← mkFreshExprSyntheticOpaqueMVar subTy (tag := `sep_frame)
    residualGoals := residualGoals.push subMV.mvarId!
    allSteps := allSteps.push (remLPred, remRPred, subMV)
  allSteps := allSteps ++ monoSteps
  -- Shared unchanged atoms
  let sharedL := matchedPairs.map (L[·.1]!)
  let sharedR := matchedPairs.map fun (i, j, _) =>
    if frameAssigned && frameIdx? == some j then L[i]! else R[j]!
  let sharedEqs := matchedPairs.map (·.2.2)
  let shared? : Option (Expr × Expr × Option Expr) ←
    if sharedL.isEmpty then pure none
    else
      let shL := sc.canon sharedL
      let shR := sc.canon sharedR
      if sharedEqs.all Option.isNone then
        pure (some (shL, shL, none))
      else
        let hCongr ← sc.atomsCongr sharedL sharedR sharedEqs
        let shImp ← withLocalDeclD `m' memTy fun m' =>
          withLocalDeclD `h' (mkApp shL m') fun h' => do
            mkLambdaFVars #[m', h'] (← castHeap h' hCongr m')
        pure (some (shL, shR, some shImp))
  let qUnfFinal ← instantiateMVars qUnf
  let workTgtFinal ← instantiateMVars workTgt0
  if allSteps.isEmpty then
    let some eq? ← sc.provePermEq? pUnf qUnfFinal (allowReducible := true)
      | throwError "sep_frame: internal error proving final permutation"
    let pf0 ← ensureExpectedType (← castHeap hPfUnf eq? mem) workTgtFinal
    let pf ← wrapProof pf0
    checkSepPermKernelIfEnabled "sep_frame" g pf (← instantiateMVars tgt0)
    g.assign pf
    return extraGoals.toList
  let groupedL := foldGroupedPreds sc (allSteps.map (·.1)) (shared?.map (·.1))
  let groupedR := foldGroupedPreds sc (allSteps.map (·.2.1)) (shared?.map (·.2.1))
  let some eq1 ← sc.provePermEq? pUnf groupedL (allowReducible := true)
    | throwError "sep_frame: internal error aligning source atoms `{pUnf}` with `{groupedL}`"
  let h1 ← castHeap hPfUnf eq1 mem
  let h2 ← applySepMonoChain sc allSteps shared? 0 mem h1
  let some eq2 ← sc.provePermEq? groupedR qUnfFinal (allowReducible := true)
    | throwError "sep_frame: internal error aligning framed result `{groupedR}` with `{qUnfFinal}`"
  let h3 ← ensureExpectedType (← castHeap h2 eq2 mem) workTgtFinal
  let pf ← wrapProof h3
  checkSepPermKernelIfEnabled "sep_frame" g pf (← instantiateMVars tgt0)
  g.assign pf
  return (residualGoals ++ extraGoals).toList

/-! ### Tactic & `sym =>` syntax declarations -/

/-- Close a `P = Q` (or `P m = Q m` / `P m ↔ Q m`) `⋆`-tree permutation goal in `O(N)`,
optionally unfolding explicit opaque wrappers `[d1, d2, ...]`. -/
syntax (name := tacSepPerm) "sep_perm" (ppSpace colGt "[" ident,* "]")? : tactic

/-- Close a `P = Q` `⋆`-tree permutation goal inside `sym =>` mode in `O(N)`. -/
syntax (name := grindSepPerm) "sep_perm" (ppSpace colGt "[" ident,* "]")? : grind

/-- Close `Q m` (or `m =*> Q` / `∃ F, (Q ⋆ F) m` / `(Q ⋆ ?F) m` / `P = Q`) from `h : P m` (or a
matching spatial hypothesis in context) by `O(N)` kernel-safe `⋆`-permutation, optionally unfolding
explicit opaque wrappers `[d1, d2, ...]`. -/
syntax (name := tacFperm) "fperm" (ppSpace colGt "[" ident,* "]")? (ppSpace colGt term)? : tactic

/-- Close `Q m` from `h : P m` (or a matching spatial hypothesis in context) inside `sym =>` mode
by `O(N)` kernel-safe `⋆`-permutation. -/
syntax (name := grindFperm) "fperm" (ppSpace colGt "[" ident,* "]")? (ppSpace colGt term)? : grind

/-- Cancel matching `⋆`-atoms between `h : P m` (or best context hyp) and `Q m` in `O(N)`,
solving any unique frame `?F`, applying optional `using [f1, ...]` spatial implications via
`sep_imp_l`/`sep_mono`, and leaving at most one residual implication subgoal. -/
syntax (name := tacSepFrame) "sep_frame" (ppSpace colGt "[" ident,* "]")?
  (ppSpace colGt term)? (" using " "[" term,* "]")? : tactic

/-- Cancel matching `⋆`-atoms and frame `sep_mono` subgoals inside `sym =>` mode in `O(N)`. -/
syntax (name := grindSepFrame) "sep_frame" (ppSpace colGt "[" ident,* "]")?
  (ppSpace colGt term)? (" using " "[" term,* "]")? : grind

@[tactic tacSepPerm] def evalTacSepPerm : Tactic := fun stx => do
  let `(tactic| sep_perm $[[$ids,*]]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  runSepPermGoalStx g unfoldIds
  replaceMainGoal []

@[grind_tactic grindSepPerm] def evalGrindSepPerm : GrindTactic := fun stx => do
  let `(grind| sep_perm $[[$ids,*]]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  runSepPermGoalStx g.mvarId unfoldIds
  Elab.Tactic.Grind.replaceMainGoal []

@[tactic tacFperm] def evalTacFperm : Tactic := fun stx => do
  let `(tactic| fperm $[[$ids,*]]? $[$h?]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  runFpermGoal g h? unfoldIds
  replaceMainGoal []

@[grind_tactic grindFperm] def evalGrindFperm : GrindTactic := fun stx => do
  let `(grind| fperm $[[$ids,*]]? $[$h?]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  runFpermGoal g.mvarId h? unfoldIds
  Elab.Tactic.Grind.replaceMainGoal []

@[tactic tacSepFrame] def evalTacSepFrame : Tactic := fun stx => do
  let `(tactic| sep_frame $[[$ids,*]]? $[$h?]? $[using [$us,*]]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  let usingTerms := match us with | some xs => xs.getElems | none => #[]
  let subgoals ← runSepFrameGoal g h? unfoldIds usingTerms
  replaceMainGoal subgoals

@[grind_tactic grindSepFrame] def evalGrindSepFrame : GrindTactic := fun stx => do
  let `(grind| sep_frame $[[$ids,*]]? $[$h?]? $[using [$us,*]]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let unfoldIds := match ids with | some xs => xs.getElems | none => #[]
  let usingTerms := match us with | some xs => xs.getElems | none => #[]
  let subgoals ← runSepFrameGoal g.mvarId h? unfoldIds usingTerms
  Elab.Tactic.Grind.replaceMainGoal (subgoals.map fun m => { g with mvarId := m })

end FC
