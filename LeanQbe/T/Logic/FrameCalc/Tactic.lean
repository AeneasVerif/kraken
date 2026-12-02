module

public import LeanQbe.T.Logic.FrameCalc.Frame
public meta import LeanQbe.T.Logic.FrameCalc.Frame
public import LeanQbe.T.Logic.FrameCalc.Repack
public meta import LeanQbe.T.Logic.FrameCalc.Repack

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

end FC
