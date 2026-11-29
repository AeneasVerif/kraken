module

public import LeanQbe.T.Logic.FrameCalc.Frame
public meta import LeanQbe.T.Logic.FrameCalc.Frame
public import LeanQbe.T.Logic.FrameCalc.Repack
public meta import LeanQbe.T.Logic.FrameCalc.Repack

/-!
# `framecalc` session runners, public API and tactic syntax

Runs sessions on an ambient or isolated Grind E-graph and elaborates `framecalc` in both `by`
and `sym =>` modes. Provides `runOn`, `internaliseDecls`, `runIsolated`, `runFrame`,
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
def runOn (g : Meta.Grind.Goal) (cfg : Config) (body : GrindContextM (Array (MVarId × Expr))) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let opts ← getOptions
  let cfg := { cfg with
    check := cfg.check || framecalc.check.get opts
    fastProp := cfg.fastProp && framecalc.fastProp.get opts }
  let decl ← g.mvarId.getDecl
  let st : FrameState := { lctx := decl.lctx, insts := decl.localInstances, egoal := g, cfg }
  let (residual, st') ← (do
    let roots ← body
    exit roots).run st
  return residual.toList.map fun m => { st'.egoal with mvarId := m }

/-! ## Isolated `GrindTacticM` for `by` mode and `MetaM` callers -/

/-- Internalise the pure declarations of `lctx` that are not in `known`: hypotheses as facts,
local definitions as `x = v`. -/
def internaliseDecls (lctx known : LocalContext) : Meta.Grind.GoalM Unit := do
  for d in lctx do
    if d.isImplementationDetail then continue
    if known.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if ← isProp ty then
      if ← isSpatialHyp ty then continue
      if let some (α, lhs, rhs) := ty.eq? then
        if ← skipDataEq α lhs rhs then continue
      -- a proof-valued `let` is a fact like any hypothesis
      let r ← Meta.Grind.preprocess ty
      let pf ← r.getProof
      Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) ty r.expr pf d.toExpr)
    else if let some v := d.value? then
      if ← isDataTy ty then continue
      -- local definitions: the E-graph learns `x = v`
      let v ← instantiateMVars v
      unless v.hasExprMVar do
        try
          let eq ← mkEq d.toExpr v
          let r ← Meta.Grind.preprocess eq
          let pf ← r.getProof
          let prf := mkApp4 (mkConst ``Eq.mp [Level.zero]) eq r.expr pf (← mkEqRefl d.toExpr)
          Meta.Grind.add r.expr prf
        catch _ => pure ()

/-- A fresh Grind goal for `root` with its pure context internalised (`by` mode). In `sym =>`
mode the ambient goal's E-graph is used instead (`runSessionOn`). -/
def runIsolated {α} (root : MVarId) (k : Meta.Grind.Goal → GrindTacticM α) : TermElabM α := do
  let params ← Meta.Grind.mkDefaultParams {}
  let decl ← root.getDecl
  let (ctx, state, egoal) ← Meta.Grind.GrindM.run (params := params) do
    let methods ← Meta.Grind.getMethods
    let grindCtx ← readThe Meta.Grind.Context
    let symCtx ← readThe Sym.Context
    let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
    let g ← withTraceNode `framecalc.ctx (fun _ => return m!"internalise context") do
      Meta.Grind.GoalM.run' (← Meta.Grind.mkGoal pm.mvarId!) <|
        withLCtx decl.lctx decl.localInstances (internaliseDecls decl.lctx {})
    let ctx : Elab.Tactic.Grind.Context := {
      elaborator := `framecalc, ctx := grindCtx, sctx := symCtx, methods, params, sym := true }
    return (ctx, ({ grindState := ← get, symState := ← getThe Sym.State, goals := [] } :
      Elab.Tactic.Grind.State), g)
  let (a, _) ← Elab.Tactic.Grind.GrindTacticM.run (k egoal) ctx state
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
  runIsolated r0 fun eg => return (← runFrame roots eg cfg).map (·.mvarId)

/-- Run a client session (§12) on a Grind goal, in `sym =>` mode: the session starts from the
goal's E-graph and the ambient `Sym` state (hash-consing table, caches), and its continuation goals
carry the E-graph it ended with, which covers every local definition and binder it added. A stepper
therefore never rebuilds an E-graph: each step adds only its own declarations (§13). -/
def runSessionOn (g : Meta.Grind.Goal) (cfg : Config) (k : GrindContextM Expr) :
    GrindTacticM (List Meta.Grind.Goal) :=
  runOn g cfg (sessionM g.mvarId k)

/-- `runSessionOn` from `by` mode, on a fresh E-graph for `root`. -/
def runSession (root : MVarId) (cfg : Config) (k : GrindContextM Expr) : TermElabM (List MVarId) :=
  runIsolated root fun eg => return (← runSessionOn { eg with mvarId := root } cfg k).map (·.mvarId)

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

def elabConfig (u : Option Term) (rs : Option (Syntax.TSepArray `fcRule ",")) :
    TermElabM Config := do
  let mut extra := #[]
  let mut disabled := #[]
  if let some rs := rs then
    for r in rs.getElems do
      match r with
      | `(fcRule| → $id:ident) =>
        extra := extra.push (← analyzeRule (← realizeGlobalConstNoOverload id) .fwd none)
      | `(fcRule| ← $id:ident) =>
        extra := extra.push (← analyzeRule (← realizeGlobalConstNoOverload id) .bwd none)
      | `(fcRule| - $id:ident) => disabled := disabled.push (← realizeGlobalConstNoOverload id)
      | `(fcRule| $id:ident) =>
        extra := extra.push (← analyzeRule (← realizeGlobalConstNoOverload id) .eqn none)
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
syntax (name := tacFramecalc) "framecalc" (" using " term)? (" [" fcRule,* "]")? : tactic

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
syntax (name := grindFramecalc) "framecalc" (" using " term)? (" [" fcRule,* "]")? : grind

/-- Alias for `framecalc` in `sym =>` mode (reuses the ambient E-graph directly). -/
syntax (name := grindFframe) "fframe" (" using " term)? (" [" fcRule,* "]")? : grind

@[grind_tactic grindFramecalc] def evalGrindFramecalc : GrindTactic := fun stx => do
  let `(grind| framecalc $[using $u]? $[[$rs,*]]?) := stx | throwUnsupportedSyntax
  runGrindFramecalc u rs

@[grind_tactic grindFframe] def evalGrindFframe : GrindTactic := fun stx => do
  let `(grind| fframe $[using $u]? $[[$rs,*]]?) := stx | throwUnsupportedSyntax
  runGrindFramecalc u rs

end FC
