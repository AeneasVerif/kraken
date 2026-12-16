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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

public section

declare_syntax_cat fcRule
syntax (name := fcRuleIdent) ident : fcRule
syntax (name := fcRuleFwd) "→ " ident : fcRule
syntax (name := fcRuleBwd) "← " ident : fcRule
syntax (name := fcRuleMinus) "-" ident : fcRule

/-- Frame the main goal and every other goal that shares a metavariable with it, on a fresh
E-graph built from the pure hypotheses. -/
syntax (name := tacFramecalc) "framecalc" (" using " term:max)? (" [" fcRule,* "]")? : tactic

/-- Frame the main goal only, on that goal's existing E-graph, without re-internalising the
local context. -/
syntax (name := grindFramecalc) "framecalc" (" using " term:max)? (" [" fcRule,* "]")? : grind

/-- Alias for `framecalc` in `sym =>` mode (reuses the ambient E-graph directly). -/
syntax (name := grindFframe) "fframe" (" using " term:max)? (" [" fcRule,* "]")? : grind

/-- Fold post-store `pk = L` chains newest-first into the goal (generalizing `rw_pk_sets`). -/
syntax (name := tacFoldPk) "fold_pk" (ppSpace Lean.Parser.Tactic.location)? : tactic

/-- Fold post-store `pk = L` chains newest-first inside `sym =>` mode. -/
syntax (name := grindFoldPk) "fold_pk" (ppSpace Lean.Parser.Tactic.location)? : grind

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

end

meta section

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let mctx ← getMCtx
  let (e', mctx') := Lean.instantiateMVarsCore mctx e
  setMCtx mctx'
  return e'

@[noinline] private def assignMVar (g : MVarId) (val : Expr) : MetaM Unit :=
  modifyMCtx fun m => Lean.assignExp m g val

@[noinline] private def isMVarAssigned (g : MVarId) : MetaM Bool :=
  return ((← getMCtx).getExprAssignmentCore? g).isSome

@[noinline] private def mvarTypeInst (g : MVarId) : MetaM Expr := do
  instMeta (← g.getType)

@[noinline] private def withCtxMeta {α : Type} (g : MVarId) (k : MetaM α) : MetaM α :=
  g.withContext k

@[noinline] private def withCtxTerm {α : Type} (g : MVarId) (k : TermElabM α) : TermElabM α :=
  g.withContext k

@[noinline] private def withCtxGrind {α : Type} (g : MVarId) (k : Meta.Grind.GrindM α) :
    Meta.Grind.GrindM α :=
  g.withContext k

@[noinline] private def failMeta {α : Type} (msg : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def failMetaMd {α : Type} (md : MessageData) : MetaM α := do
  throw (.error (← getRef) md)

@[noinline] private def failMetaExpr {α : Type} (pre : String) (e : Expr)
    (post : MessageData := .nil) : MetaM α :=
  failMetaMd (MessageData.ofFormat pre ++ indentExpr e ++ post)

@[noinline] private def failGrind {α : Type} (msg : String) : GrindTacticM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def failTerm {α : Type} (msg : String) : TermElabM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def mdStr (s : String) : MessageData := MessageData.ofFormat s
@[noinline] private def mdExpr (e : Expr) : MessageData := MessageData.ofExpr e
@[noinline] private def mdStx (s : Syntax) : MessageData := MessageData.ofSyntax s

private def findLocalByName (name : Name) (wantLet : Bool) :
    List (Option LocalDecl) → Option LocalDecl
  | [] => none
  | none :: rest => findLocalByName name wantLet rest
  | some d :: rest =>
    if !d.isImplementationDetail && d.userName == name && (!wantLet || d.isLet) then some d
    else findLocalByName name wantLet rest

private def gatherExprs (arr : Array Expr) (idxs : Array Nat) : Array Expr :=
  let rec go (rem i : Nat) (acc : Array Expr) : Array Expr :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < idxs.size then
        go r (i + 1) (acc.push (arr.getD idxs[i] default))
      else acc
  go idxs.size 0 (Array.emptyWithCapacity idxs.size)

private def hasMVarArr (xs : Array MVarId) (m : MVarId) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => false
    | r + 1 =>
      if h : i < xs.size then
        if xs[i] == m then true else go r (i + 1)
      else false
  go xs.size 0

private def anyMVarIn (xs ys : Array MVarId) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => false
    | r + 1 =>
      if h : i < xs.size then
        if hasMVarArr ys xs[i] then true else go r (i + 1)
      else false
  go xs.size 0

private def hasMVarList (xs : List MVarId) (m : MVarId) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if x == m then true else hasMVarList rest m

private def filterNotIn (roots : List MVarId) : List MVarId → List MVarId → List MVarId
  | [], accRev => accRev.reverse
  | g :: rest, accRev =>
    filterNotIn roots rest (if hasMVarList roots g then accRev else g :: accRev)

private def hasFVarArr (xs : Array FVarId) (f : FVarId) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => false
    | r + 1 =>
      if h : i < xs.size then
        if xs[i] == f then true else go r (i + 1)
      else false
  go xs.size 0

private def hasNatArr (xs : Array Nat) (n : Nat) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => false
    | r + 1 =>
      if h : i < xs.size then
        if xs[i] == n then true else go r (i + 1)
      else false
  go xs.size 0

/-- Run a framecalc body on a Grind goal: `body` returns the roots with their proof skeletons,
`exit` assigns them once, and the residual goals are returned as Grind goals carrying the
session's final E-graph. -/
public def runOn (g : Meta.Grind.Goal) (cfg : Config)
    (body : GrindContextM (Array (MVarId × Expr)))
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
    let msg :=
      s!"stats: cands={as.candidates} pruned={as.candidatesPruned} " ++
      s!"procs={as.procs} solver(arr={as.solverArray},bytes={as.solverBytes}," ++
      s!"match={as.solverMatch},rule={as.solverRule},disch={as.solverDischarge}," ++
      s!"other={as.solverOther},total={as.totalSolverCalls}) memo={as.memoHits} " ++
      s!"failed={as.failedHits} resets={as.addFactResets} addrOk={as.addrGrindSolved} " ++
      s!"rescue={as.addrGrindRescued} addrFail={as.addrGrindFailed} " ++
      s!"distinct={as.distinctRejects} falsePrune={as.pruneFalsePrunes}"
    addTrace `framecalc.addr (MessageData.ofFormat msg)
  return residual.toList.map fun m => { st'.egoal with mvarId := m }

/-! ## Isolated and ambient-fresh `GrindTacticM` runners -/

/-- Run `body` on a fresh `Meta.Grind.Goal` inside the ambient `GrindTacticM` (reusing the
ambient `Sym.State`, `Grind.Params`, and `Grind.Methods`), with lazy context internalisation.
If residual goals are returned to `sym =>`, ensures pending pure hypotheses are internalised. -/
public def runFreshInAmbient (root : MVarId) (cfg : Config)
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
public def runIsolated {α} (root : MVarId) (k : Meta.Grind.Goal → GrindTacticM α) :
    TermElabM α := do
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
public def runFrame (roots : List MVarId) (egoal : Meta.Grind.Goal) (cfg : Config := {}) :
    GrindTacticM (List Meta.Grind.Goal) := do
  if roots.isEmpty then failGrind "framecalc: no goals"
  runOn egoal cfg (frameRoots roots)

/-- Frame a root goal list on a fresh E-graph (`by` mode and `MetaM` callers; rule 7 of §9:
siblings share one context). -/
public def frameMeta (roots : List MVarId) (cfg : Config := {}) : TermElabM (List MVarId) := do
  let some r0 := roots.head? | failTerm "framecalc: no goals"
  let decl ← r0.getDecl
  runIsolated r0 fun eg =>
    return (← runOn eg cfg (frameRoots roots)
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))).map (·.mvarId)

/-- Run a client session (§12) on a Grind goal, in `sym =>` mode: the session starts from the
goal's E-graph and the ambient `Sym` state (hash-consing table, caches), and its continuation goals
carry the E-graph it ended with, which covers every local definition and binder it added. A stepper
therefore never rebuilds an E-graph: each step adds only its own declarations (§13). -/
public def runSessionOn (g : Meta.Grind.Goal) (cfg : Config) (k : GrindContextM Expr) :
    GrindTacticM (List Meta.Grind.Goal) :=
  runOn g cfg (sessionM g.mvarId k)

/-- `runSessionOn` from `by` mode, on a fresh E-graph for `root`. -/
public def runSession (root : MVarId) (cfg : Config) (k : GrindContextM Expr) :
    TermElabM (List MVarId) := do
  let decl ← root.getDecl
  runIsolated root fun eg =>
    return (← runOn { eg with mvarId := root } cfg (sessionM root k)
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))).map (·.mvarId)

/-! ## Tactic helpers -/

/-- Elaborate a `using` term completely, running pending tactic blocks such as `‹…›`. -/
public def elabUsing (t : Term) : TermElabM Expr := do
  let e ← Term.withSynthesize (Term.elabTerm t none)
  instMeta e

/-- Resolve an `fcRule` identifier in the local context first (latest non-implementation-detail
local declaration matching `id.getId`), falling back to a global declaration. -/
private def elabRuleEntry (id : Ident) (kind : RuleKind) : TermElabM RuleEntry :=
  withRef id do
    let lctx ← getLCtx
    if let some d := findLocalByName id.getId false lctx.decls.toList.reverse then
      analyzeRuleExpr d.userName d.toExpr kind none
    else
      analyzeRule (← realizeGlobalConstNoOverload id) kind none

private def elabRulesList : List Syntax → Array RuleEntry → Array Name →
    TermElabM (Array RuleEntry × Array Name)
  | [], extra, disabled => return (extra, disabled)
  | r :: rest, extra, disabled => do
    let k := r.getKind
    if k == ``fcRuleFwd then
      let ent ← elabRuleEntry ⟨r.getArg 1⟩ .fwd
      elabRulesList rest (extra.push ent) disabled
    else if k == ``fcRuleBwd then
      let ent ← elabRuleEntry ⟨r.getArg 1⟩ .bwd
      elabRulesList rest (extra.push ent) disabled
    else if k == ``fcRuleMinus then
      let nm ← realizeGlobalConstNoOverload (r.getArg 1)
      elabRulesList rest extra (disabled.push nm)
    else if k == ``fcRuleIdent then
      let ent ← elabRuleEntry ⟨r.getArg 0⟩ .eqn
      elabRulesList rest (extra.push ent) disabled
    else
      elabRulesList rest extra disabled

private def elabConfigCore (u : Option Term) (rules : Array Syntax) : TermElabM Config := do
  let (extra, disabled) ← elabRulesList rules.toList #[] #[]
  let using? ← match u with | some t => some <$> elabUsing t | none => pure none
  let opts ← getOptions
  return {
    extra, disabled, using?,
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }

public def elabConfig (u : Option Term) (rs : Option (Syntax.TSepArray `fcRule ",")) :
    TermElabM Config :=
  elabConfigCore u (match rs with | some arr => arr.getElems.map (·.raw) | none => #[])

private def rootsForLoop (mvs : Array MVarId) :
    List MVarId → List MVarId → MetaM (List MVarId)
  | [], accRev => return accRev.reverse
  | h :: rest, accRev => do
    let hm ← getMVarsNoDelayed (← mvarTypeInst h)
    let accRev' := if anyMVarIn hm mvs then h :: accRev else accRev
    rootsForLoop mvs rest accRev'

/-- Roots: the main goal plus every other goal sharing a metavariable with it. -/
public def rootsFor (gs : List MVarId) : MetaM (List MVarId) := do
  let some g := gs.head? | return []
  let mvs ← getMVarsNoDelayed (← mvarTypeInst g)
  rootsForLoop mvs gs.tail [g]

private def parseFramecalcArgs (stx : Syntax) : Option Term × Array Syntax :=
  let uOpt := stx.getArg 1
  let u? : Option Term := if uOpt.getNumArgs == 2 then some ⟨uOpt.getArg 1⟩ else none
  let rsOpt := stx.getArg 2
  let rs := if rsOpt.getNumArgs == 3 then (rsOpt.getArg 1).getSepArgs else #[]
  (u?, rs)

@[noinline] private def evalTacFramecalcCore (stx : Syntax) : TacticM Unit := do
  let (u?, rs) := parseFramecalcArgs stx
  let gs ← getUnsolvedGoals
  if gs.isEmpty then throwNoGoalsToBeSolved
  let roots ← rootsFor gs
  let cfg ← withCtxTerm gs.head! (elabConfigCore u? rs)
  let residual ← frameMeta roots cfg
  setGoals (residual ++ filterNotIn roots gs [])

@[tactic tacFramecalc] public def evalTacFramecalc : Tactic := fun stx => do
  unless stx.isOfKind ``tacFramecalc do throw (.internal unsupportedSyntaxExceptionId)
  evalTacFramecalcCore stx

/-! ### `sym =>` mode: the ambient goal's E-graph -/

@[noinline] private def runGrindFramecalc (stx : Syntax) : GrindTacticM Unit := do
  let (u?, rs) := parseFramecalcArgs stx
  let g ← Elab.Tactic.Grind.getMainGoal
  let cfg ← withCtxTerm g.mvarId (elabConfigCore u? rs)
  let res ← runFrame [g.mvarId] g cfg
  Elab.Tactic.Grind.replaceMainGoal res

@[grind_tactic grindFramecalc] public def evalGrindFramecalc : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindFramecalc do throw (.internal unsupportedSyntaxExceptionId)
  runGrindFramecalc stx

@[grind_tactic grindFframe] public def evalGrindFframe : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindFframe do throw (.internal unsupportedSyntaxExceptionId)
  runGrindFramecalc stx

/-! ## Post-store `pk` folding (`fold_pk`, `foldPkOnGoal`) -/

/-- True if `e` has an atomized list-update shape (`List.set` or `... ++ List.drop ...`). -/
public def isReplacedShape (e : Expr) : Bool :=
  let e0 := e.consumeMData
  !e0.hasLooseBVars &&
    (e0.isAppOfArity ``List.set 4 ||
      ((e0.isAppOfArity ``HAppend.hAppend 6 || e0.isAppOfArity ``List.append 3) &&
        e0.appArg!.consumeMData.isAppOfArity ``List.drop 3))

/-- Hook for canonicalizing `List.set` index expressions (registered by `Std/List.lean`). -/
public abbrev FoldPkIdxCanon := MVarId → Expr → Meta.Grind.GrindM (Expr × Option Expr)

public initialize foldPkIdxCanonHookRef :
    IO.Ref (Option Meta.Grind.Goal → Meta.Grind.GrindM FoldPkIdxCanon) ←
  IO.mkRef fun _ => pure fun _ e => pure (e, none)

private def isPkLenHyp (ty : Expr) : Bool :=
  match ty.consumeMData.eq? with
  | some (_, l, _) =>
    let l0 := l.consumeMData
    l0.isAppOfArity ``List.length 2 && l0.appArg!.consumeMData.isFVar
  | none => false

private def hasEGraphSelfLoop (egoal : Meta.Grind.Goal) (pkId : FVarId) :
    Meta.Grind.GrindM Bool := do
  let pk := Expr.fvar pkId
  let (res, _) ← Meta.Grind.GoalM.run egoal do
    let key ← Meta.Grind.shareCommon pk
    unless ← Meta.Grind.alreadyInternalized key do return false
    Meta.Grind.foldEqc key false fun node acc => do
      if acc then return true
      return node.self.consumeMData != pk && node.self.containsFVar pkId
  return res

private def canonListSetIndicesGo (canonIdx : FoldPkIdxCanon) (mvarId : MVarId) :
    Nat → Expr → Meta.Grind.GrindM (Expr × Option Expr)
  | 0, e => return (e, none)
  | fuel + 1, e => do
    let e0 := e.consumeMData
    let wrapMData (rhs : Expr) (pf : Expr) : MetaM Expr := do
      mkExpectedTypeHint pf (← mkEq e rhs)
    if e0.isAppOfArity ``List.set 4 then
      let fn := e0.getAppFn
      let α := e0.getArg! 0
      let xs := e0.getArg! 1
      let idx := e0.getArg! 2
      let val := e0.getArg! 3
      let (xs', hxs?) ← canonListSetIndicesGo canonIdx mvarId fuel xs
      let (idx', hidx?) ← canonIdx mvarId idx
      if hxs?.isNone && hidx?.isNone then
        return (e, none)
      let (rhs, pf) ← withCtxMeta mvarId do
        let fnα := mkApp fn α
        let pf ← match hxs?, hidx? with
          | some hxs, none =>
            mkCongrFun (← mkCongrFun (← mkCongrArg fnα hxs) idx) val
          | none, some hidx =>
            mkCongrFun (← mkCongrArg (mkApp fnα xs) hidx) val
          | some hxs, some hidx =>
            mkCongrFun (← mkCongr (← mkCongrArg fnα hxs) hidx) val
          | none, none => mkEqRefl e
        let rhs := mkApp3 fnα xs' idx' val
        pure (rhs, ← wrapMData rhs pf)
      return (rhs, some pf)
    if e0.isAppOfArity ``List.take 3 || e0.isAppOfArity ``List.drop 3 ||
        e0.isAppOfArity ``List.cons 3 then
      let xs := e0.getArg! 2
      let (xs', hxs?) ← canonListSetIndicesGo canonIdx mvarId fuel xs
      let some hxs := hxs? | return (e, none)
      let (rhs, pf) ← withCtxMeta mvarId do
        let rhs := mkApp e0.appFn! xs'
        let pf ← mkCongrArg e0.appFn! hxs
        pure (rhs, ← wrapMData rhs pf)
      return (rhs, some pf)
    if (listAppendView? e0).isSome then
      let lhs := e0.appFn!.appArg!
      let rhs0 := e0.appArg!
      let (lhs', hl?) ← canonListSetIndicesGo canonIdx mvarId fuel lhs
      let (rhs', hr?) ← canonListSetIndicesGo canonIdx mvarId fuel rhs0
      if hl?.isNone && hr?.isNone then return (e, none)
      let (res, pf) ← withCtxMeta mvarId do
        let pre := e0.appFn!.appFn!
        let pf ← match hl?, hr? with
          | some hl, none => mkCongrFun (← mkCongrArg pre hl) rhs0
          | none, some hr => mkCongrArg (mkApp pre lhs) hr
          | some hl, some hr => mkCongr (← mkCongrArg pre hl) hr
          | none, none => mkEqRefl e
        let res := mkApp2 pre lhs' rhs'
        pure (res, ← wrapMData res pf)
      return (res, some pf)
    return (e, none)

private def isPkRefByOther (arr : Array (FVarId × FVarId × Expr)) (i : Nat) (pkId : FVarId) :
    Nat → Nat → Bool
  | 0, _ => false
  | r + 1, j =>
    if h : j < arr.size then
      if i != j && arr[j].2.2.containsFVar pkId then true
      else isPkRefByOther arr i pkId r (j + 1)
    else false

private def findUnrefPkIdx (arr : Array (FVarId × FVarId × Expr)) : Nat → Nat → Option Nat
  | 0, _ => none
  | r + 1, i =>
    if h : i < arr.size then
      if !isPkRefByOther arr i arr[i].1 arr.size 0 then some i
      else findUnrefPkIdx arr r (i + 1)
    else none

private def topoSortPkEqsGo :
    Nat → Array (FVarId × FVarId × Expr) → Array (FVarId × FVarId × Expr) →
    Array (FVarId × FVarId × Expr)
  | 0, _, out => out
  | fuel + 1, remaining, out =>
    if remaining.isEmpty then out
    else match findUnrefPkIdx remaining remaining.size 0 with
      | none => out
      | some idx =>
        if h : idx < remaining.size then
          topoSortPkEqsGo fuel (remaining.eraseIdx idx h) (out.push remaining[idx])
        else out

private def topoSortPkEqs (eqs : Array (FVarId × FVarId × Expr)) :
    Array (FVarId × FVarId × Expr) :=
  topoSortPkEqsGo eqs.size eqs #[]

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

@[noinline] private def rewriteExprWithHpk (mvarId : MVarId) (e hpk : Expr) (originName : Name) :
    MetaM (Option (Expr × Expr)) := withCtxMeta mvarId do
  let saved ← saveState
  let rwRes? ← try
      let rr ← mvarId.rewrite e hpk
      if rr.mvarIds.isEmpty && rr.eNew != e then pure (some (rr.eNew, rr.eqProof))
      else restoreState saved; pure none
    catch _ => restoreState saved; pure none
  if rwRes?.isSome then return rwRes?
  let ctx ← mkFoldPkSimpCtx hpk originName
  let (r, _) ← Meta.simp e ctx
  if r.expr != e then
    return some (r.expr, ← r.getProof)
  return none

private def checkPkEqDecl (mvarId : MVarId) (lctx : LocalContext)
    (egoal? : Option Meta.Grind.Goal) (entryFVars? : Option (Std.HashSet FVarId))
    (d : LocalDecl) : Meta.Grind.GrindM (Option (FVarId × FVarId × Expr)) := do
  if d.isImplementationDetail || d.isLet then return none
  if entryFVars?.any (·.contains d.fvarId) then return none
  let ty ← withCtxMeta mvarId (instMeta d.type)
  let some (α, lhs, rhs) := ty.eq? | return none
  let .fvar pkId := lhs.consumeMData | return none
  let some pkDecl := lctx.find? pkId | return none
  if pkDecl.isLet then return none
  if let some entry := entryFVars? then
    if entry.contains pkId || pkDecl.userName.eraseMacroScopes != `pk then return none
  let isL ← withCtxMeta mvarId do return (← whnfR α).isAppOfArity ``List 1
  if !isL then return none
  let rhs ← withCtxMeta mvarId (instMeta rhs)
  if !isReplacedShape rhs || rhs.containsFVar pkId then return none
  if let some eg := egoal? then
    if ← withCtxGrind mvarId (hasEGraphSelfLoop eg pkId) then return none
  return some (pkId, d.fvarId, rhs)

private def collectPkEqsLoop (mvarId : MVarId) (lctx : LocalContext)
    (egoal? : Option Meta.Grind.Goal) (entryFVars? : Option (Std.HashSet FVarId)) :
    List (Option LocalDecl) → Array (FVarId × FVarId × Expr) →
    Meta.Grind.GrindM (Array (FVarId × FVarId × Expr))
  | [], raw => return raw
  | none :: rest, raw => collectPkEqsLoop mvarId lctx egoal? entryFVars? rest raw
  | some d :: rest, raw => do
    let keep ← checkPkEqDecl mvarId lctx egoal? entryFVars? d
    let raw' := match keep with | some item => raw.push item | none => raw
    collectPkEqsLoop mvarId lctx egoal? entryFVars? rest raw'

private def collectPkEqs (mvarId : MVarId) (egoal? : Option Meta.Grind.Goal)
    (entryFVars? : Option (Std.HashSet FVarId)) :
    Meta.Grind.GrindM (Array (FVarId × FVarId × Expr)) := do
  let lctx ← withCtxMeta mvarId getLCtx
  let raw ← collectPkEqsLoop mvarId lctx egoal? entryFVars? lctx.decls.toList.reverse #[]
  return topoSortPkEqs raw

private def resolveTargetHyps (lctx : LocalContext) :
    List Syntax → Array FVarId → MetaM (Array FVarId)
  | [], acc => return acc
  | hStx :: rest, acc => do
    let some d := lctx.findFromUserName? hStx.getId
      | failMeta s!"fold_pk: unknown hypothesis `{hStx.getId}`"
    resolveTargetHyps lctx rest (acc.push d.fvarId)

private def collectWildcardHyps (entryFVars? : Option (Std.HashSet FVarId))
    (pkEqIds : Array FVarId) : List (Option LocalDecl) → Array FVarId → MetaM (Array FVarId)
  | [], acc => return acc
  | none :: rest, acc => collectWildcardHyps entryFVars? pkEqIds rest acc
  | some d :: rest, acc => do
    if d.isImplementationDetail || d.isLet || d.isAuxDecl ||
        entryFVars?.any (·.contains d.fvarId) || hasFVarArr pkEqIds d.fvarId then
      collectWildcardHyps entryFVars? pkEqIds rest acc
    else
      let ty ← instMeta d.type
      if !(← isProp ty) || isPkLenHyp ty || (← isSpatialHyp ty) then
        collectWildcardHyps entryFVars? pkEqIds rest acc
      else
        collectWildcardHyps entryFVars? pkEqIds rest (acc.push d.fvarId)

private def anyHypUsesFVar (lc : LocalContext) (hypIds : Array FVarId) (pkId : FVarId) :
    Nat → Nat → MetaM Bool
  | 0, _ => return false
  | r + 1, i => do
    if h : i < hypIds.size then
      match lc.find? hypIds[i] with
      | some d =>
        if (← instMeta d.type).containsFVar pkId then return true
        anyHypUsesFVar lc hypIds pkId r (i + 1)
      | none => anyHypUsesFVar lc hypIds pkId r (i + 1)
    else return false

private def applySubstHypIds (subst : FVarSubst) :
    Nat → Nat → Array FVarId → Array FVarId
  | 0, _, hypIds => hypIds
  | r + 1, k, hypIds =>
    if h : k < hypIds.size then
      let hypIds' := match subst.get hypIds[k] with
        | .fvar newId => hypIds.set k newId h
        | _ => hypIds
      applySubstHypIds subst r (k + 1) hypIds'
    else hypIds

private def applySubstEqs (subst : FVarSubst) :
    Nat → Nat → Array (FVarId × FVarId × Expr) → Array (FVarId × FVarId × Expr)
  | 0, _, eqs => eqs
  | r + 1, k, eqs =>
    if h : k < eqs.size then
      let (p, hId, rhs) := eqs[k]
      let p' := match subst.get p with | .fvar n => n | _ => p
      let h' := match subst.get hId with | .fvar n => n | _ => hId
      applySubstEqs subst r (k + 1) (eqs.set k (p', h', rhs) h)
    else eqs

private def rewriteHypsLoop (pkId : FVarId) (hpkCanon : Expr) (hpkName : Name) (eqIdx : Nat) :
    Nat → Nat → MVarId → Bool → Array FVarId → Array (FVarId × FVarId × Expr) →
    MetaM (MVarId × Bool × Array FVarId × Array (FVarId × FVarId × Expr))
  | 0, _, cur, lctxChanged, hypIds, eqs => return (cur, lctxChanged, hypIds, eqs)
  | r + 1, j, cur, lctxChanged, hypIds, eqs => do
    if h : j < hypIds.size then
      let fid := hypIds[j]
      let ty? ← withCtxMeta cur do
        let some d := (← getLCtx).find? fid | return none
        let ty ← instMeta d.type
        return if ty.containsFVar pkId then some ty else none
      match ty? with
      | none => rewriteHypsLoop pkId hpkCanon hpkName eqIdx r (j + 1) cur lctxChanged hypIds eqs
      | some ty =>
        match ← rewriteExprWithHpk cur ty hpkCanon hpkName with
        | none => rewriteHypsLoop pkId hpkCanon hpkName eqIdx r (j + 1) cur lctxChanged hypIds eqs
        | some (tyNew, eqPf) =>
          let res ← cur.replaceLocalDecl fid tyNew eqPf
          let subst := res.subst
          let hypIds' := applySubstHypIds subst (hypIds.size - (j + 1)) (j + 1) hypIds
          let eqs' := applySubstEqs subst (eqs.size - (eqIdx + 1)) (eqIdx + 1) eqs
          rewriteHypsLoop pkId hpkCanon hpkName eqIdx r (j + 1) res.mvarId true hypIds' eqs'
    else return (cur, lctxChanged, hypIds, eqs)

private def foldPkLoop (simplifyTarget : Bool) (egoal? : Option Meta.Grind.Goal) :
    Nat → Nat → MVarId → Bool → Option FoldPkIdxCanon → Array FVarId →
    Array (FVarId × FVarId × Expr) → Meta.Grind.GrindM (Option MVarId × Bool)
  | 0, _, cur, lctxChanged, _, _, _ => return (some cur, lctxChanged)
  | r + 1, i, cur, lctxChanged, canonIdx?, hypIds, eqs => do
    if h : i < eqs.size then
      let (pkId, hpkId, _) := eqs[i]
      let usedInTgt ← if simplifyTarget then
          withCtxMeta cur do return (← mvarTypeInst cur).containsFVar pkId
        else pure false
      let usedInHyps ← if usedInTgt then pure true else
        withCtxMeta cur do anyHypUsesFVar (← getLCtx) hypIds pkId hypIds.size 0
      if !usedInTgt && !usedInHyps then
        foldPkLoop simplifyTarget egoal? r (i + 1) cur lctxChanged canonIdx? hypIds eqs
      else
        let hpkInfo? ← withCtxMeta cur do
          let some d := (← getLCtx).find? hpkId | return none
          let some (_, _, rhs) := (← instMeta d.type).eq? | return none
          return some (d.toExpr, d.userName, ← instMeta rhs)
        match hpkInfo? with
        | none => foldPkLoop simplifyTarget egoal? r (i + 1) cur lctxChanged canonIdx? hypIds eqs
        | some (hpkPf, hpkName, rhs) =>
          let (canonIdx, canonIdx?') ← match canonIdx? with
            | some f => pure (f, some f)
            | none =>
              let f ← withCtxGrind cur ((← foldPkIdxCanonHookRef.get) egoal?)
              pure (f, some f)
          let canonMVar := if !lctxChanged then (egoal?.map (·.mvarId)).getD cur else cur
          let (_, hL?) ← canonListSetIndicesGo canonIdx canonMVar 4096 rhs
          let hpkCanon ← withCtxMeta cur do
            match hL? with
            | some hL => mkEqTrans hpkPf hL
            | none => pure hpkPf
          let curAfterTgt? ← if simplifyTarget then
              let tgt ← withCtxMeta cur (mvarTypeInst cur)
              if tgt.containsFVar pkId then
                match ← rewriteExprWithHpk cur tgt hpkCanon hpkName with
                | some (eNew, eqPf) =>
                  if eNew.isTrue then
                    let u ← withCtxMeta cur (getLevel tgt)
                    assignMVar cur
                      (mkApp4 (mkConst ``Eq.mpr [u]) tgt eNew eqPf (mkConst ``True.intro))
                    pure none
                  else
                    pure (some (← cur.replaceTargetEq eNew eqPf))
                | none => pure (some cur)
              else pure (some cur)
            else pure (some cur)
          match curAfterTgt? with
          | none => return (none, lctxChanged)
          | some cur1 =>
            let (cur2, lctxChanged', hypIds', eqs') ←
              rewriteHypsLoop pkId hpkCanon hpkName i hypIds.size 0 cur1 lctxChanged hypIds eqs
            foldPkLoop simplifyTarget egoal? r (i + 1) cur2 lctxChanged' canonIdx?' hypIds' eqs'
    else return (some cur, lctxChanged)

/-- Fold `pk = L` equations (newest-first in topological order) into the target and/or pure
hypotheses of `mvarId`, canonicalizing `List.set` indices via `foldPkIdxCanonHookRef`.
Returns `(newMVarId?, lctxChanged)`. -/
public def foldPkOnGoal (mvarId : MVarId) (loc : Location := .targets #[] true)
    (egoal? : Option Meta.Grind.Goal := none)
    (entryFVars? : Option (Std.HashSet FVarId) := none) :
    Meta.Grind.GrindM (Option MVarId × Bool) := do
  let eqs ← collectPkEqs mvarId egoal? entryFVars?
  if eqs.isEmpty then
    return (some mvarId, false)
  let pkEqIds0 : Array FVarId := eqs.map (·.2.1)
  let (simplifyTarget, hypIds0) ← withCtxMeta mvarId do
    match loc with
    | .targets hyps st =>
      let ids ← resolveTargetHyps (← getLCtx) hyps.toList #[]
      pure (st, ids)
    | .wildcard =>
      let ids ← collectWildcardHyps entryFVars? pkEqIds0 (← getLCtx).decls.toList #[]
      pure (true, ids)
  foldPkLoop simplifyTarget egoal? eqs.size 0 mvarId false none hypIds0 eqs

@[noinline] private def evalTacFoldPkCore (stx : Syntax) : TacticM Unit := do
  let loc := expandOptLocation (stx.getArg 1)
  let mvarId ← getMainGoal
  let params ← Meta.Grind.mkDefaultParams {
    ematch := 0, branches := 0, splits := 0, splitIte := false,
    splitMatch := false, splitIndPred := false, splitImp := false,
    ext := false, funext := false, mbtc := false
  }
  let (mNew?, _) ← Meta.Grind.GrindM.run (params := params) (foldPkOnGoal mvarId loc)
  replaceMainGoal mNew?.toList

@[tactic tacFoldPk] public def evalTacFoldPk : Tactic := fun stx => do
  unless stx.isOfKind ``tacFoldPk do throw (.internal unsupportedSyntaxExceptionId)
  evalTacFoldPkCore stx

@[noinline] private def evalGrindFoldPkCore (stx : Syntax) : GrindTacticM Unit := do
  let loc := expandOptLocation (stx.getArg 1)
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

@[grind_tactic grindFoldPk] public def evalGrindFoldPk : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindFoldPk do throw (.internal unsupportedSyntaxExceptionId)
  evalGrindFoldPkCore stx

/-! ## Reflective `O(N)` `⋆`-permutation & framing tactics (`sep_perm`, `fperm`, `sep_frame`) -/

/-- Transparency-guarded memory comparison: never triggers default-transparency `isDefEq`.
When `allowAssignTarget := true` and `mem` is an assignable metavariable (e.g. `{m}` in
`probe_step_facts ... (by fperm hm)`), assigns `mem := hMem` safely. -/
public def sameMemSafe? (m1 m2 : Expr) (allowAssignTarget : Bool := false) : MetaM Bool := do
  let m1 ← instMeta m1
  let m2 ← instMeta m2
  if m1 == m2 then return true
  if allowAssignTarget then
    if let .mvar id := m2.cleanupAnnotations then
      if ← id.isAssignable then
        return ← withReducibleZeta (isDefEq m2 m1)
  if ← withNewMCtxDepth (withReducibleZeta (isDefEq m1 m2)) then return true
  withNewMCtxDepth (withReducibleInstancesZeta (isDefEq m1 m2))

/-- Wrap `pf` in `mkExpectedTypeHint` only when its inferred type is not already syntactically
equal to `tgt`, avoiding duplicate copies of large goal expressions in `.olean.private`. -/
public def ensureExpectedType (pf tgt : Expr) : MetaM Expr := do
  let tgt ← instMeta tgt
  if (← instMeta (← inferType pf)) == tgt then return pf
  mkExpectedTypeHint pf tgt

/-- Transport `hPf : pPred hMem` to `pPred mem` when `hMem` and `mem` are safely defeq. -/
private def castHeapMem (hPf pPred hMem mem : Expr) : MetaM Expr := do
  if hMem == mem then return hPf
  let hEq ← mkExpectedTypeHint (← mkEqRefl mem) (← mkEq hMem mem)
  mkEqMP (← mkCongrArg pPred hEq) hPf

private def elabUnfoldLoop (revDecls : List (Option LocalDecl)) :
    List Ident → Array Name → Array FVarId → TermElabM (Array Name × Array FVarId)
  | [], consts, lets => return (consts, lets)
  | id :: rest, consts, lets => do
    let isLet? ← withRef id do
      if let some d := findLocalByName id.getId true revDecls then
        return Sum.inl d.fvarId
      else
        return Sum.inr (← realizeGlobalConstNoOverload id)
    match isLet? with
    | .inl fv => elabUnfoldLoop revDecls rest consts (lets.push fv)
    | .inr nm => elabUnfoldLoop revDecls rest (consts.push nm) lets

/-- Resolve `[d1, d2, ...]` explicit unfold targets: local `let` bindings become `FVarId`s,
global constants become `Name`s. -/
public def elabUnfoldTargets (ids : Array Ident) : TermElabM (Array Name × Array FVarId) := do
  if ids.isEmpty then return (#[], #[])
  elabUnfoldLoop (← getLCtx).decls.toList.reverse ids.toList #[] #[]

@[noinline] private def proveSepPermEqOnly? (tgt0 : Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId) (allowFrameMVar : Bool)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf))) :
    MetaM (Except (Option PermDiag) Expr) := do
  let tgt := (← instMeta tgt0).cleanupAnnotations
  if let some (eqTy, lhs, rhs) := tgt.eq? then
    let eqTyW ← whnfR eqTy
    if let .forallE _ memTy body _ := eqTyW then
      if !body.hasLooseBVars && body.isProp && (← isMemTy memTy) then
        let sc ← mkSepCtx memTy
        match ← sc.provePermEqWithDiag? lhs rhs (allowReducible := true)
            unfoldConsts unfoldLets allowFrameMVar (extraAtomMatch? := extraAtomMatch?) with
        | .ok pf? =>
          let pf ← pGet pf? (← instMeta lhs)
          return .ok (← ensureExpectedType pf tgt0)
        | .error diag => return .error (some diag)
    if let (some (pL, mL), some (pR, mR)) := (← spatialView? lhs, ← spatialView? rhs) then
      if ← sameMemSafe? mL mR then
        let sc ← mkSepCtx (← inferType mL)
        match ← sc.provePermEqWithDiag? pL pR (allowReducible := true)
            unfoldConsts unfoldLets allowFrameMVar (extraAtomMatch? := extraAtomMatch?) with
        | .ok pf? =>
          let hPQ ← pGet pf? (← instMeta pL)
          let hApp ←
            if mL == mR then mkCongrFun hPQ mL
            else mkCongr hPQ (← mkExpectedTypeHint (← mkEqRefl mR) (← mkEq mL mR))
          return .ok (← ensureExpectedType hApp tgt0)
        | .error diag => return .error (some diag)
  return .error none

/-- Prove `P = Q`, `P m = Q m`, or `P m ↔ Q m` by `O(N)` kernel-safe reflective `⋆`-permutation,
returning structured mismatch diagnostics on failure. -/
public def proveSepPermExprWithDiag? (tgt0 : Expr)
    (unfoldConsts : Array Name := #[]) (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := true)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) :
    MetaM (Except (Option PermDiag) Expr) := do
  let tgt := (← instMeta tgt0).cleanupAnnotations
  if tgt.isAppOfArity ``Iff 2 then
    let propEq ← mkEq (tgt.getArg! 0) (tgt.getArg! 1)
    match ← proveSepPermEqOnly? propEq unfoldConsts unfoldLets allowFrameMVar extraAtomMatch? with
    | .ok hEq =>
      return .ok (← ensureExpectedType (← mkAppM ``iff_of_eq #[hEq]) tgt0)
    | .error d => return .error d
  proveSepPermEqOnly? tgt0 unfoldConsts unfoldLets allowFrameMVar extraAtomMatch?

/-- Prove `P = Q`, `P m = Q m`, or `P m ↔ Q m` by `O(N)` kernel-safe reflective `⋆`-permutation. -/
public def proveSepPermExpr? (tgt0 : Expr)
    (unfoldConsts : Array Name := #[]) (unfoldLets : Array FVarId := #[])
    (allowFrameMVar : Bool := true) : MetaM (Option Expr) := do
  match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets allowFrameMVar with
  | .ok pf => return some pf
  | .error _ => return none

private def instDeclPure (mctx : MetavarContext) (d : LocalDecl) : LocalDecl :=
  let instE (e : Expr) : Expr := if !e.hasMVar then e else (Lean.instantiateMVarsCore mctx e).1
  match d with
  | .cdecl idx fv nm ty bi k => .cdecl idx fv nm (instE ty) bi k
  | .ldecl idx fv nm ty val nd k => .ldecl idx fv nm (instE ty) (instE val) nd k

private def declHasMVar : LocalDecl → Bool
  | .cdecl _ _ _ ty _ _ => ty.hasMVar
  | .ldecl _ _ _ ty val _ _ => ty.hasMVar || val.hasMVar

private def instLCtxList (mctx : MetavarContext) :
    List (Option LocalDecl) → LocalContext → LocalContext
  | [], lctx => lctx
  | none :: rest, lctx => instLCtxList mctx rest lctx
  | some d :: rest, lctx =>
    let lctx' := if declHasMVar d then lctx.modifyLocalDecl d.fvarId (instDeclPure mctx) else lctx
    instLCtxList mctx rest lctx'

public def checkKernelPfIfEnabled (label : String) (pf tgt : Expr) : MetaM Unit := do
  unless framecalc.check.get (← getOptions) do return
  let pf ← instMeta pf
  let tgt ← instMeta tgt
  if !pf.hasMVar && !tgt.hasMVar then
    let env ← getEnv
    let mctx ← getMCtx
    let lctx0 ← getLCtx
    let lctx := instLCtxList mctx lctx0.decls.toList lctx0
    match Lean.Kernel.check env lctx pf with
    | .error e =>
      failMetaMd (mdStr s!"{label} G1: kernel rejected proof\n" ++
        e.toMessageData (← getOptions))
    | .ok ty =>
      unless Lean.Kernel.isDefEqGuarded env lctx ty tgt do
        failMetaMd (mdStr s!"{label} G1: proof of" ++ indentExpr ty ++
          mdStr "\nclaimed as" ++ indentExpr tgt)

public def checkSepPermKernelIfEnabled (label : String) (g : MVarId) (pf tgt : Expr) :
    MetaM Unit :=
  withCtxMeta g (checkKernelPfIfEnabled label pf tgt)

public def runSepPermGoalCore (g : MVarId) (unfoldConsts : Array Name := #[])
    (unfoldLets : Array FVarId := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "sep_perm") : MetaM Unit := withCtxMeta g do
  let tgt0 ← mvarTypeInst g
  match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets (allowFrameMVar := true)
      extraAtomMatch? with
  | .ok pf =>
    let tgtInst ← instMeta tgt0
    checkSepPermKernelIfEnabled label g pf tgtInst
    assignMVar g pf
  | .error (some diag) =>
    failMetaExpr s!"{label}: goal is not a `⋆`-permutation equality (reducible transparency):"
      tgt0 (formatPermDiag diag label)
  | .error none =>
    failMetaExpr s!"{label}: goal is not a `⋆`-permutation equality:" tgt0

public def runSepPermGoal (g : MVarId) : MetaM Unit :=
  runSepPermGoalCore g

public def runSepPermGoalStx (g : MVarId) (unfoldIds : Array Ident := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "sep_perm") : TermElabM Unit :=
  withCtxTerm g do
    let (consts, lets) ← elabUnfoldTargets unfoldIds
    runSepPermGoalCore g consts lets extraAtomMatch? label

private def searchFpermHyps (sc : SepCtx) (tgt0 qPred mem : Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf))) :
    List (Option LocalDecl) → Option (LocalDecl × Expr) →
    MetaM (Except (Option (LocalDecl × Expr)) Expr)
  | [], firstSameMem? => return .error firstSameMem?
  | none :: rest, firstSameMem? =>
    searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch? rest firstSameMem?
  | some d :: rest, firstSameMem? => do
    if d.isImplementationDetail then
      searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch? rest firstSameMem?
    else
      let dTy := (← instMeta d.type).cleanupAnnotations
      match ← spatialView? dTy with
      | none =>
        searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch? rest firstSameMem?
      | some (pPred, dMem) =>
        if !(← sameMemSafe? dMem mem) then
          searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch?
            rest firstSameMem?
        else
          let first' := firstSameMem?.orElse fun _ => some (d, pPred)
          let saved ← saveState
          match ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
              unfoldConsts unfoldLets (allowFrameMVar := true) (computeDiag := false)
              (extraAtomMatch? := extraAtomMatch?) with
          | .ok eq? =>
            let hPfM ← castHeapMem d.toExpr pPred dMem mem
            return .ok (← ensureExpectedType (← castHeap hPfM eq? mem) tgt0)
          | .error _ =>
            restoreState saved
            searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch? rest first'

/-- Solve spatial target `qPred mem` from either an explicit proof term or context search
using `O(N)` kernel-safe reflective permutation (with optional partial frame `?F`). -/
public def solveFpermSpatialExpr (label : String) (tgt0 qPred mem : Expr)
    (hPf? : Option (Expr × String)) (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) : MetaM Expr := do
  let sc ← mkSepCtx (← inferType mem)
  if let some (hPf, hDesc) := hPf? then
    let hTy := (← instMeta (← inferType hPf)).cleanupAnnotations
    let some (pPred, hMem) ← spatialView? hTy
      | failMetaExpr s!"{label}: `{hDesc}` is not a spatial fact:" hTy
    unless ← sameMemSafe? hMem mem (allowAssignTarget := true) do
      failMetaMd (mdStr s!"{label}: memory `" ++ mdExpr hMem ++
        mdStr s!"` of `{hDesc}` does not match goal memory `" ++ mdExpr mem ++ mdStr "`")
    let mem ← instMeta mem
    match ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
        unfoldConsts unfoldLets (allowFrameMVar := true) (extraAtomMatch? := extraAtomMatch?) with
    | .ok eq? =>
      let hPfM ← castHeapMem hPf pPred hMem mem
      ensureExpectedType (← castHeap hPfM eq? mem) tgt0
    | .error diag =>
      failMetaMd (MessageData.ofFormat s!"{label}: `{hDesc}` is not a `⋆`-permutation of goal:" ++
        formatPermDiag diag label hDesc)
  else
    match ← searchFpermHyps sc tgt0 qPred mem unfoldConsts unfoldLets extraAtomMatch?
        (← getLCtx).decls.toList.reverse none with
    | .ok pf => return pf
    | .error (some (d, pPred)) =>
      if let .error diag ← sc.provePermEqWithDiag? pPred qPred (allowReducible := true)
          unfoldConsts unfoldLets (allowFrameMVar := true) (computeDiag := true)
          (extraAtomMatch? := extraAtomMatch?) then
        failMetaExpr s!"{label}: no spatial hypothesis in context matches" tgt0
          (MessageData.ofFormat s!"\nclosest hypothesis `{d.userName}` mismatch:" ++
            formatPermDiag diag label d.userName.toString)
      failMetaExpr s!"{label}: no spatial hypothesis in context is a `⋆`-permutation of" tgt0
    | .error none =>
      failMetaExpr s!"{label}: no spatial hypothesis in context is a `⋆`-permutation of" tgt0

/-- Solve `Q m`, `m =*> Q`, `∃ F, (Q ⋆ F) m`, or `P = Q` via `O(N)` `SepTree` permutation. -/
public def solveFpermTargetExpr (label : String) (tgt0 : Expr) (hPf? : Option (Expr × String))
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none) : MetaM Expr := do
  let tgt0 ← instMeta tgt0
  let tgt := tgt0.cleanupAnnotations
  if hPf?.isNone then
    match ← proveSepPermExprWithDiag? tgt0 unfoldConsts unfoldLets (allowFrameMVar := true)
        extraAtomMatch? with
    | .ok pf => return pf
    | .error (some diag) =>
      failMetaExpr s!"{label}: equality goal is not a `⋆`-permutation:" tgt0
        (formatPermDiag diag label)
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
          (mkApp4 (mkConst ``Exists.intro [u]) α p (← instMeta fMV) pfBody) tgt0
  let some (qPred, mem) ← spatialView? tgt
    | failMetaExpr s!"{label}: expected spatial goal `Q m`, got" tgt0
  solveFpermSpatialExpr label tgt0 qPred mem hPf? unfoldConsts unfoldLets extraAtomMatch?

public def runFpermGoal (g : MVarId) (hStx? : Option Term) (unfoldIds : Array Ident := #[])
    (extraAtomMatch? : Option (Expr → Expr → MetaM (Option Pf)) := none)
    (label : String := "fperm") : TermElabM Unit := withCtxTerm g do
  let (unfoldConsts, unfoldLets) ← elabUnfoldTargets unfoldIds
  let hPf? ← match hStx? with
    | some hStx =>
      let pf ← elabUsing hStx
      pure (some (← instMeta pf, (toString hStx.raw.prettyPrint).trimAscii.toString))
    | none => pure none
  let tgt0 ← mvarTypeInst g
  let pf ← solveFpermTargetExpr label tgt0 hPf? unfoldConsts unfoldLets extraAtomMatch?
  checkSepPermKernelIfEnabled label g pf (← instMeta tgt0)
  assignMVar g pf

/-! ### Framing & `sep_mono` generalization (`sep_frame`) -/

private structure AnalyzedImp where
  mvars  : Array Expr
  srcP   : Expr
  tgtP   : Expr
  impFn  : Expr

private def mkImpMVarsLoop (xs : Array Expr) (mIdx lastIdx : Nat) :
    Nat → Nat → Array Expr → Array Expr → MetaM (Array Expr × Array Expr)
  | 0, _, substXs, mvars => return (substXs, mvars)
  | r + 1, k, substXs, mvars => do
    if h : k < xs.size then
      if k == mIdx || k == lastIdx then
        mkImpMVarsLoop xs mIdx lastIdx r (k + 1) (substXs.push xs[k]) mvars
      else
        let xDecl ← xs[k].fvarId!.getDecl
        let xTy := xDecl.type.replaceFVars (xs.extract 0 k) substXs
        let mv ← mkFreshExprMVar xTy (userName := xDecl.userName)
        mkImpMVarsLoop xs mIdx lastIdx r (k + 1) (substXs.push mv) (mvars.push mv)
    else return (substXs, mvars)

/-- Analyze a spatial implication term `f : ∀ …, (m : Mem) → P m → Q m` (allowing `m` at any
binder position before `h : P m`) into fresh metavariables, `(srcP, tgtP)`, and normalized
`impFn : ∀ m, srcP m → tgtP m`. -/
private def analyzeImpLemma (fExpr memTy : Expr) : MetaM (Option AnalyzedImp) := do
  let fTy ← instMeta (← inferType fExpr)
  forallTelescopeReducing fTy fun xs body => do
    if xs.size < 2 then return none
    let lastIdx := xs.size - 1
    let hVar := xs.back!
    let hTy := (← instMeta (← inferType hVar)).cleanupAnnotations
    let bodyClean := (← instMeta body).cleanupAnnotations
    unless hTy.isApp && bodyClean.isApp do return none
    let mVar := bodyClean.appArg!
    unless mVar.isFVar && hTy.appArg! == mVar do return none
    let some mIdx := xs.findIdx? (· == mVar) | return none
    if mIdx == lastIdx then return none
    unless ← sameMemSafe? (← inferType mVar) memTy do return none
    let srcP0 := hTy.appFn!
    let tgtP0 := bodyClean.appFn!
    if srcP0.containsFVar mVar.fvarId! || tgtP0.containsFVar mVar.fvarId! then return none
    let (substXs, mvars) ← mkImpMVarsLoop xs mIdx lastIdx xs.size 0 #[] #[]
    let srcP := srcP0.replaceFVars xs substXs
    let tgtP := tgtP0.replaceFVars xs substXs
    let impFn ← withLocalDeclD `m' memTy fun m' => do
      withLocalDeclD `h' (mkApp srcP m') fun h' => do
        let args := (substXs.set! mIdx m').set! lastIdx h'
        mkLambdaFVars #[m', h'] (mkAppN fExpr args)
    return some { mvars, srcP, tgtP, impFn }

private def findExactPatAtom (pool : Array Expr) (availIdxs : Array Nat) (used : Array Bool)
    (p : Expr) : Nat → Nat → Option Nat
  | 0, _ => none
  | r + 1, ai =>
    if h : ai < availIdxs.size then
      if used.getD ai true then findExactPatAtom pool availIdxs used p r (ai + 1)
      else
        let poolIdx := availIdxs[ai]
        if pool.getD poolIdx default == p then some ai
        else findExactPatAtom pool availIdxs used p r (ai + 1)
    else none

private def findDefEqPatAtom (pool : Array Expr) (availIdxs : Array Nat) (used : Array Bool)
    (p : Expr) : Nat → Nat → MetaM (Option (Nat × Pf))
  | 0, _ => return none
  | r + 1, ai => do
    if h : ai < availIdxs.size then
      if used.getD ai true then findDefEqPatAtom pool availIdxs used p r (ai + 1)
      else
        let poolIdx := availIdxs[ai]
        let cand := pool.getD poolIdx default
        let sProbe ← saveState
        let ok ← withReducibleZeta (isDefEq p cand)
        if ok then
          let p' ← instMeta p
          let eqPf ← if p' == cand then pure none
            else pure (some (← mkExpectedTypeHint (← mkEqRefl cand) (← mkEq p' cand)))
          return some (ai, eqPf)
        else
          restoreState sProbe
          findDefEqPatAtom pool availIdxs used p r (ai + 1)
    else return none

private def matchPatLoop (pool : Array Expr) (availIdxs : Array Nat) (pat : Array Expr) :
    Nat → Nat → Array Bool → Array Nat → Array Pf → MetaM (Option (Array Nat × Array Pf))
  | 0, _, _, chosen, eqs => return some (chosen, eqs)
  | r + 1, pi, used, chosen, eqs => do
    if h : pi < pat.size then
      let p ← instMeta pat[pi]
      let found? ← match findExactPatAtom pool availIdxs used p availIdxs.size 0 with
        | some ai => pure (some (ai, none))
        | none => findDefEqPatAtom pool availIdxs used p availIdxs.size 0
      match found? with
      | some (ai, eqPf) =>
        matchPatLoop pool availIdxs pat r (pi + 1)
          (used.set! ai true) (chosen.push availIdxs[ai]!) (eqs.push eqPf)
      | none => return none
    else return some (chosen, eqs)

/-- Match a pattern atom list `pat` against unused atoms of `pool` (indexed by `availIdxs`),
committing reducible+zeta unifications on unique match. Returns matched indices into `pool` and
pointwise equalities `pat[k] = pool[idx]`. -/
private def matchPatternSubset? (pool : Array Expr) (availIdxs : Array Nat) (pat : Array Expr) :
    MetaM (Option (Array Nat × Array Pf)) := do
  let saved ← saveState
  match ← matchPatLoop pool availIdxs pat pat.size 0 (Array.replicate availIdxs.size false) #[] #[]
    with
  | some res => return some res
  | none =>
    restoreState saved
    return none

private def buildTailL (sc : SepCtx) (steps : Array (Expr × Expr × Expr)) :
    Nat → Nat → Expr → Expr
  | 0, _, tailL => tailL
  | r + 1, k, tailL =>
    if h : k < steps.size then
      buildTailL sc steps r (k - 1) (sc.mkSep steps[k].1 tailL)
    else tailL

/-- Build right-associated conjunction of `steps` followed by optional `sharedPred`, and apply
`sep_imp_l` / `Std.ExtHashMap.sep_mono` along the chain. -/
private def applySepMonoChain (sc : SepCtx) (steps : Array (Expr × Expr × Expr))
    (shared? : Option (Expr × Expr × Option Expr)) :
    Nat → Nat → Expr → Expr → MetaM Expr
  | 0, _, mem, curH =>
    match shared? with
    | some (_, _, some shImp) => return mkApp2 shImp mem curH
    | _ => return curH
  | rem + 1, idx, mem, curH => do
    if hlt : idx < steps.size then
      let (_, _, impFn) := steps[idx]
      let isLast := idx + 1 == steps.size && shared?.isNone
      if isLast then
        return mkApp2 impFn mem curH
      let tailIsId := idx + 1 == steps.size && (shared?.bind (·.2.2)).isNone
      if tailIsId then
        return ← mkAppM ``LeanQbe.T.FC.sep_imp_l #[impFn, curH]
      let tailL0 : Expr := match shared? with
        | some (shL, _, _) => shL
        | none => steps.back!.1
      let endIdx := if shared?.isSome then steps.size else steps.size - 1
      let count := endIdx - (idx + 1)
      let tailL := buildTailL sc steps count (endIdx - 1) tailL0
      let tailImp ← withLocalDeclD `m' sc.memTy fun m' => do
        withLocalDeclD `h' (mkApp tailL m') fun h' => do
          let body ← applySepMonoChain sc steps shared? rem (idx + 1) m' h'
          mkLambdaFVars #[m', h'] body
      mkAppM ``Std.ExtHashMap.sep_mono #[impFn, tailImp, curH]
    else
      match shared? with
      | some (_, _, some shImp) => return mkApp2 shImp mem curH
      | _ => return curH

private def foldGroupedPreds (sc : SepCtx) (preds : Array Expr) (tail? : Option Expr) : Expr :=
  let rec go : Nat → Nat → Expr → Expr
    | 0, _, acc => acc
    | r + 1, k, acc =>
      if h : k < preds.size then go r (k - 1) (sc.mkSep preds[k] acc) else acc
  match tail? with
  | some t => go preds.size (preds.size - 1) t
  | none =>
    if preds.isEmpty then sc.empE
    else go (preds.size - 1) (preds.size - 2) preds.back!

private def countMatchedSome (xs : Array (Option (Nat × Pf))) : Nat :=
  let rec go (rem i acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < xs.size then
        go r (i + 1) (if xs[i].isSome then acc + 1 else acc)
      else acc
  go xs.size 0 0

private def selectBestFrameHypLoop (sc : SepCtx) (mem : Expr) (R : Array Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId) :
    List (Option LocalDecl) → Option (Nat × LocalDecl × Expr × Expr) →
    MetaM (Option (Nat × LocalDecl × Expr × Expr))
  | [], best? => return best?
  | none :: rest, best? => selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets rest best?
  | some d :: rest, best? => do
    if d.isImplementationDetail then
      selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets rest best?
    else
      let dTy := (← instMeta d.type).cleanupAnnotations
      match ← spatialView? dTy with
      | none => selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets rest best?
      | some (pPred, dMem) =>
        if !(← sameMemSafe? dMem mem) then
          selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets rest best?
        else
          let pUnf ← unfoldExplicitTargets pPred unfoldConsts unfoldLets
          let L ← sc.flattenAtomsReducible pUnf
          let saved ← saveState
          let res ← matchAtomsCore L R none false
          restoreState saved
          let score := countMatchedSome res.matched
          let best' := match best? with
            | none => some (score, d, pPred, dMem)
            | some (bScore, _, _, _) =>
              if score > bScore then some (score, d, pPred, dMem) else best?
          selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets rest best'

/-- Select the best spatial hypothesis in context for `sep_frame` on heap `mem`:
prefers the hypothesis with the most matched target atoms (ties broken newest-first). -/
private def selectBestFrameHyp (sc : SepCtx) (mem qUnf : Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId) :
    MetaM (Option (LocalDecl × Expr × Expr)) := do
  let R ← sc.flattenAtomsReducible qUnf
  let best? ← selectBestFrameHypLoop sc mem R unfoldConsts unfoldLets
    (← getLCtx).decls.toList.reverse none
  return best?.map fun (_, d, p, m) => (d, p, m)

private def instExprArr (xs : Array Expr) : MetaM (Array Expr) :=
  let rec go (rem i : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
    match rem with
    | 0 => return acc
    | r + 1 =>
      if h : i < xs.size then
        go r (i + 1) (acc.push (← instMeta xs[i]))
      else return acc
  go xs.size 0 (Array.emptyWithCapacity xs.size)

private def partitionMatchedR (frameIdx? : Option Nat) (matched : Array (Option (Nat × Pf))) :
    Nat → Nat → Array (Nat × Nat × Pf) → Array Nat → Array (Nat × Nat × Pf) × Array Nat
  | 0, _, pairs, remR => (pairs, remR)
  | r + 1, j, pairs, remR =>
    if h : j < matched.size then
      if frameIdx? == some j then partitionMatchedR frameIdx? matched r (j + 1) pairs remR
      else match matched[j] with
        | some (i, eqPf) =>
          partitionMatchedR frameIdx? matched r (j + 1) (pairs.push (i, j, eqPf)) remR
        | none => partitionMatchedR frameIdx? matched r (j + 1) pairs (remR.push j)
    else (pairs, remR)

private def collectUnusedL (usedL : Array Bool) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | r + 1, i, acc =>
    if h : i < usedL.size then
      collectUnusedL usedL r (i + 1) (if !usedL[i] then acc.push i else acc)
    else acc

private def filterOutNatArr (xs chosen : Array Nat) : Array Nat :=
  let rec go (rem i : Nat) (acc : Array Nat) : Array Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < xs.size then
        go r (i + 1) (if hasNatArr chosen xs[i] then acc else acc.push xs[i])
      else acc
  go xs.size 0 #[]

private def collectImpExtraGoals (fTerm : Syntax) (mvars : Array Expr) :
    Nat → Nat → Array MVarId → MetaM (Array MVarId)
  | 0, _, extra => return extra
  | r + 1, i, extra => do
    if h : i < mvars.size then
      let mv := mvars[i]
      let mid := mv.mvarId!
      if ← isMVarAssigned mid then
        collectImpExtraGoals fTerm mvars r (i + 1) extra
      else
        let mty ← mvarTypeInst mid
        unless ← isProp mty do
          failMetaMd (mdStr "sep_frame: `using` `" ++ mdStx fTerm ++
            mdStr "` has undetermined non-Prop arg `" ++ mdExpr mv ++
            mdStr "`:" ++ indentExpr mty)
        collectImpExtraGoals fTerm mvars r (i + 1) (extra.push mid)
    else return extra

private def elabUsingTermsLoop : List Term → Array (Syntax × Expr) →
    TermElabM (Array (Syntax × Expr))
  | [], acc => return acc
  | fTerm :: rest, acc => do
    let fExpr ← Term.elabTerm fTerm none
    elabUsingTermsLoop rest (acc.push (fTerm.raw, fExpr))

private def processUsingExprs (sc : SepCtx) (memTy : Expr) (L R : Array Expr)
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId) :
    List (Syntax × Expr) → Array Nat → Array Nat → Array (Expr × Expr × Expr) → Array MVarId →
    MetaM (Array Nat × Array Nat × Array (Expr × Expr × Expr) × Array MVarId)
  | [], remL, remR, monoSteps, extraGoals => return (remL, remR, monoSteps, extraGoals)
  | (fTerm, fExpr) :: rest, remL, remR, monoSteps, extraGoals => do
    let some ai ← analyzeImpLemma fExpr memTy
      | failMetaMd (mdStr "sep_frame: `using` lemma `" ++ mdStx fTerm ++
          mdStr "` must have type `∀ m, P m → Q m`")
    let aiSrcU ← unfoldExplicitTargets ai.srcP unfoldConsts unfoldLets
    let aiTgtU ← unfoldExplicitTargets ai.tgtP unfoldConsts unfoldLets
    let patL ← sc.flattenAtomsReducible aiSrcU
    let patR ← sc.flattenAtomsReducible aiTgtU
    let some (chosenL, _) ← matchPatternSubset? L remL patL
      | failMetaMd (mdStr "sep_frame: `using` lemma `" ++ mdStx fTerm ++
          mdStr "` premise `" ++ mdExpr ai.srcP ++ mdStr "` does not match source")
    let some (chosenR, _) ← matchPatternSubset? R remR patR
      | failMetaMd (mdStr "sep_frame: `using` lemma `" ++ mdStx fTerm ++
          mdStr "` conclusion `" ++ mdExpr ai.tgtP ++ mdStr "` does not match goal")
    let srcPredInst ← instMeta ai.srcP
    let tgtPredInst ← instMeta ai.tgtP
    let impFnInst ← instMeta ai.impFn
    let stepSrc := sc.canon (gatherExprs L chosenL)
    let stepTgt := sc.canon (gatherExprs R chosenR)
    let some eqSrc ← sc.provePermEq? stepSrc srcPredInst (allowReducible := true)
      | failMetaMd (mdStr "sep_frame: internal error aligning `using` premise `" ++
          mdStx fTerm ++ mdStr "`")
    let some eqTgt ← sc.provePermEq? tgtPredInst stepTgt (allowReducible := true)
      | failMetaMd (mdStr "sep_frame: internal error aligning `using` conclusion `" ++
          mdStx fTerm ++ mdStr "`")
    let normImp ← if eqSrc.isNone && eqTgt.isNone then pure impFnInst else
      withLocalDeclD `m' memTy fun m' =>
        withLocalDeclD `h' (mkApp stepSrc m') fun h' => do
          let h1 ← castHeap h' eqSrc m'
          let h2 := mkApp2 impFnInst m' h1
          let h3 ← castHeap h2 eqTgt m'
          mkLambdaFVars #[m', h'] h3
    let extraGoals' ← collectImpExtraGoals fTerm ai.mvars ai.mvars.size 0 extraGoals
    let monoSteps' := monoSteps.push (stepSrc, stepTgt, normImp)
    let remL' := filterOutNatArr remL chosenL
    let remR' := filterOutNatArr remR chosenR
    processUsingExprs sc memTy L R unfoldConsts unfoldLets rest remL' remR' monoSteps' extraGoals'

private def pushFrameMatched (fIdx : Nat) (remLIdxs : Array Nat) :
    Nat → Nat → Array (Nat × Nat × Pf) → Array (Nat × Nat × Pf)
  | 0, _, acc => acc
  | r + 1, k, acc =>
    if h : k < remLIdxs.size then
      pushFrameMatched fIdx remLIdxs r (k + 1) (acc.push (remLIdxs[k], fIdx, none))
    else acc

private def allPfNone (xs : Array Pf) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      if h : i < xs.size then
        if xs[i].isSome then false else go r (i + 1)
      else true
  go xs.size 0

private def buildSharedArrays (L R : Array Expr) (frameAssigned : Bool) (frameIdx? : Option Nat)
    (pairs : Array (Nat × Nat × Pf)) : Array Expr × Array Expr × Array Pf :=
  let rec go (rem k : Nat) (sL sR : Array Expr) (sEq : Array Pf) :
      Array Expr × Array Expr × Array Pf :=
    match rem with
    | 0 => (sL, sR, sEq)
    | r + 1 =>
      if h : k < pairs.size then
        let (i, j, eqPf) := pairs[k]
        let eL := L.getD i default
        let eR := if frameAssigned && frameIdx? == some j then eL else R.getD j default
        go r (k + 1) (sL.push eL) (sR.push eR) (sEq.push eqPf)
      else (sL, sR, sEq)
  go pairs.size 0 (Array.emptyWithCapacity pairs.size)
    (Array.emptyWithCapacity pairs.size) (Array.emptyWithCapacity pairs.size)

private def splitStepPreds (steps : Array (Expr × Expr × Expr)) : Array Expr × Array Expr :=
  let rec go (rem k : Nat) (ls rs : Array Expr) : Array Expr × Array Expr :=
    match rem with
    | 0 => (ls, rs)
    | r + 1 =>
      if h : k < steps.size then
        let (l, rPred, _) := steps[k]
        go r (k + 1) (ls.push l) (rs.push rPred)
      else (ls, rs)
  go steps.size 0 (Array.emptyWithCapacity steps.size) (Array.emptyWithCapacity steps.size)

private def joinExprLines (xs : Array Expr) : MessageData :=
  let rec go (rem i : Nat) (acc : List MessageData) : List MessageData :=
    match rem with
    | 0 => acc.reverse
    | r + 1 =>
      if h : i < xs.size then go r (i + 1) (mdExpr xs[i] :: acc)
      else acc.reverse
  MessageData.joinSep (go xs.size 0 []) "\n"

@[noinline] private def runSepFrameMeta (g : MVarId) (hInfo? : Option (Syntax × Expr × String))
    (unfoldConsts : Array Name) (unfoldLets : Array FVarId)
    (usingExprs : Array (Syntax × Expr)) : MetaM (List MVarId) := do
  let tgt0 ← mvarTypeInst g
  let tgt := tgt0.cleanupAnnotations
  if usingExprs.isEmpty then
    let saved ← saveState
    let hPf? := hInfo?.map fun (_, pf, desc) => (pf, desc)
    let ok ← try
        let pf ← solveFpermTargetExpr "fperm" tgt0 hPf? unfoldConsts unfoldLets none
        checkSepPermKernelIfEnabled "fperm" g pf (← instMeta tgt0)
        assignMVar g pf
        pure true
      catch _ => restoreState saved; pure false
    if ok then return []
  let (workTgt0, wrapProof) ← do
    if tgt.isAppOf ``LeanQbe.T.FC.contains && tgt.getAppNumArgs ≥ 2 then
      let args := tgt.getAppArgs
      let mem := args[args.size - 2]!
      let pPred := args[args.size - 1]!
      let sc ← mkSepCtx (← inferType mem)
      let fMV ← mkFreshExprMVar sc.predTy (userName := `F)
      let wrap : Expr → MetaM Expr := fun pf => do
        mkExpectedTypeHint (← mkAppM ``LeanQbe.T.FC.contains_of_sep #[pf]) (← instMeta tgt0)
      pure (mkApp (sc.mkSep pPred fMV) mem, wrap)
    else if tgt.isAppOfArity ``Exists 2 then
      let α := tgt.getArg! 0
      let p := tgt.getArg! 1
      if ← isHeapPredTy α then
        let fMV ← mkFreshExprMVar α (userName := `F)
        let body := (mkApp p fMV).headBeta
        if (← spatialView? body.cleanupAnnotations).isSome then
          let wrap : Expr → MetaM Expr := fun pf => do
            let u ← getLevel α
            mkExpectedTypeHint
              (mkApp4 (mkConst ``Exists.intro [u]) α p (← instMeta fMV) pf) (← instMeta tgt0)
          pure (body, wrap)
        else pure (tgt0, (pure : Expr → MetaM Expr))
      else pure (tgt0, (pure : Expr → MetaM Expr))
    else pure (tgt0, (pure : Expr → MetaM Expr))
  let some (qPred, mem) ← spatialView? workTgt0.cleanupAnnotations
    | failMetaExpr "sep_frame: expected spatial goal `Q m`, got" tgt0
  let memTy ← inferType mem
  let sc ← mkSepCtx memTy
  let qUnf ← unfoldExplicitTargets qPred unfoldConsts unfoldLets
  let (hPfRaw, pPred, hMem) ←
    if let some (hStx, hPf, _) := hInfo? then
      let hTy := (← instMeta (← inferType hPf)).cleanupAnnotations
      let some (pPred, hMem) ← spatialView? hTy
        | failMetaMd (mdStr "sep_frame: `" ++ mdStx hStx ++
            mdStr "` is not a spatial fact:" ++ indentExpr hTy)
      unless ← sameMemSafe? hMem mem (allowAssignTarget := true) do
        failMetaMd (mdStr "sep_frame: memory `" ++ mdExpr hMem ++ mdStr "` of `" ++
          mdStx hStx ++ mdStr "` does not match goal memory `" ++ mdExpr mem ++ mdStr "`")
      pure (hPf, pPred, hMem)
    else
      let some (d, pPred, dMem) ← selectBestFrameHyp sc mem qUnf unfoldConsts unfoldLets
        | failMetaMd (mdStr "sep_frame: no spatial hypothesis about `" ++ mdExpr mem ++
            mdStr "` found in context")
      pure (d.toExpr, pPred, dMem)
  let mem ← instMeta mem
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
  let R ← instExprArr R
  let qUnf ← instMeta qUnf
  let (matchedPairs0, remRIdxs0) := partitionMatchedR frameIdx? res.matched R.size 0 #[] #[]
  let remLIdxs0 := collectUnusedL res.usedL L.size 0 #[]
  let (remLIdxs1, remRIdxs, monoSteps, extraGoals) ←
    processUsingExprs sc memTy L R unfoldConsts unfoldLets usingExprs.toList
      remLIdxs0 remRIdxs0 #[] #[]
  let (matchedPairs, remLIdxs, frameAssigned, earlyDone?) ← do
    if let some fIdx := frameIdx? then
      unless remRIdxs.isEmpty do
        let msg := joinExprLines (gatherExprs R remRIdxs)
        failMetaMd (mdStr "sep_frame: cannot solve frame `" ++ mdExpr R[fIdx]! ++
          mdStr "` while unmatched goal atoms remain:" ++ indentD msg)
      let fVal := sc.canon (gatherExprs L remLIdxs1)
      let fMV ← instMeta R[fIdx]!
      unless ← isDefEq fMV fVal do
        failMetaMd (mdStr "sep_frame: failed to assign frame `" ++ mdExpr fMV ++
          mdStr "` to `" ++ mdExpr fVal ++ mdStr "`")
      let qUnfInst ← instMeta qUnf
      let workTgtInst ← instMeta workTgt0
      if monoSteps.isEmpty then
        let some eq? ← sc.provePermEq? pUnf qUnfInst (allowReducible := true)
          | failMeta "sep_frame: internal error closing frame permutation"
        let pf0 ← ensureExpectedType (← castHeap hPfUnf eq? mem) workTgtInst
        let pf ← wrapProof pf0
        checkSepPermKernelIfEnabled "sep_frame" g pf (← instMeta tgt0)
        assignMVar g pf
        pure (matchedPairs0, #[], true, some extraGoals.toList)
      else
        let mp' := pushFrameMatched fIdx remLIdxs1 remLIdxs1.size 0 matchedPairs0
        pure (mp', #[], true, none)
    else pure (matchedPairs0, remLIdxs1, false, none)
  if let some doneRes := earlyDone? then
    return doneRes
  let (residualGoals, allSteps0) ← do
    if !remLIdxs.isEmpty || !remRIdxs.isEmpty then
      let remLPred := sc.canon (gatherExprs L remLIdxs)
      let remRPred := sc.canon (gatherExprs R remRIdxs)
      let subTy ← withLocalDeclD `m' memTy fun m' => do
        mkForallFVars #[m'] (← mkArrow (mkApp remLPred m') (mkApp remRPred m'))
      let subMV ← mkFreshExprSyntheticOpaqueMVar subTy (tag := `sep_frame)
      pure (#[subMV.mvarId!], #[(remLPred, remRPred, subMV)])
    else pure (#[], #[])
  let allSteps := allSteps0 ++ monoSteps
  let (sharedL, sharedR, sharedEqs) := buildSharedArrays L R frameAssigned frameIdx? matchedPairs
  let shared? : Option (Expr × Expr × Option Expr) ←
    if sharedL.isEmpty then pure none
    else
      let shL := sc.canon sharedL
      let shR := sc.canon sharedR
      if allPfNone sharedEqs then
        pure (some (shL, shL, none))
      else
        let hCongr ← sc.atomsCongr sharedL sharedR sharedEqs
        let shImp ← withLocalDeclD `m' memTy fun m' =>
          withLocalDeclD `h' (mkApp shL m') fun h' => do
            mkLambdaFVars #[m', h'] (← castHeap h' hCongr m')
        pure (some (shL, shR, some shImp))
  let qUnfFinal ← instMeta qUnf
  let workTgtFinal ← instMeta workTgt0
  if allSteps.isEmpty then
    let some eq? ← sc.provePermEq? pUnf qUnfFinal (allowReducible := true)
      | failMeta "sep_frame: internal error proving final permutation"
    let pf0 ← ensureExpectedType (← castHeap hPfUnf eq? mem) workTgtFinal
    let pf ← wrapProof pf0
    checkSepPermKernelIfEnabled "sep_frame" g pf (← instMeta tgt0)
    assignMVar g pf
    return extraGoals.toList
  let (stepLs, stepRs) := splitStepPreds allSteps
  let groupedL := foldGroupedPreds sc stepLs (shared?.map (·.1))
  let groupedR := foldGroupedPreds sc stepRs (shared?.map (·.2.1))
  let some eq1 ← sc.provePermEq? pUnf groupedL (allowReducible := true)
    | failMetaMd (mdStr "sep_frame: internal error aligning source atoms `" ++ mdExpr pUnf ++
        mdStr "` with `" ++ mdExpr groupedL ++ mdStr "`")
  let h1 ← castHeap hPfUnf eq1 mem
  let h2 ← applySepMonoChain sc allSteps shared? allSteps.size 0 mem h1
  let some eq2 ← sc.provePermEq? groupedR qUnfFinal (allowReducible := true)
    | failMetaMd (mdStr "sep_frame: internal error aligning framed result `" ++ mdExpr groupedR ++
        mdStr "` with `" ++ mdExpr qUnfFinal ++ mdStr "`")
  let h3 ← ensureExpectedType (← castHeap h2 eq2 mem) workTgtFinal
  let pf ← wrapProof h3
  checkSepPermKernelIfEnabled "sep_frame" g pf (← instMeta tgt0)
  assignMVar g pf
  return (residualGoals ++ extraGoals).toList

/-- Core implementation of `sep_frame`: cancels matching atoms in `O(N)` via kernel-safe
lambda-abstracted reflective permutations, solves any unique frame `?F`, applies any explicit
`using [f1, ...]` spatial implications via `sep_imp_l` / `sep_mono`, and returns residual subgoals
(at most one implication subgoal `∀ m', remL m' → remR m'` plus unassigned `Prop` side-goals). -/
public def runSepFrameGoal (g : MVarId) (hStx? : Option Term) (unfoldIds : Array Ident := #[])
    (usingTerms : Array Term := #[]) : TermElabM (List MVarId) := withCtxTerm g do
  let (unfoldConsts, unfoldLets) ← elabUnfoldTargets unfoldIds
  let hInfo? ← match hStx? with
    | some hStx =>
      let hPf ← elabUsing hStx
      pure (some (hStx.raw, ← instMeta hPf, (toString hStx.raw.prettyPrint).trimAscii.toString))
    | none => pure none
  let usingExprs ← elabUsingTermsLoop usingTerms.toList #[]
  runSepFrameMeta g hInfo? unfoldConsts unfoldLets usingExprs

/-! ### Tactic & `sym =>` elaborator entry points -/

private def parseUnfoldOpt (opt : Syntax) : Array Ident :=
  if opt.getNumArgs == 3 then
    let arr := (opt.getArg 1).getSepArgs
    let rec go (rem i : Nat) (acc : Array Ident) : Array Ident :=
      match rem with
      | 0 => acc
      | r + 1 => if h : i < arr.size then go r (i + 1) (acc.push ⟨arr[i]⟩) else acc
    go arr.size 0 (Array.emptyWithCapacity arr.size)
  else #[]

private def parseOptTermArg (opt : Syntax) : Option Term :=
  if opt.getNumArgs == 1 then some ⟨opt.getArg 0⟩ else none

private def parseUsingOpt (opt : Syntax) : Array Term :=
  if opt.getNumArgs == 4 then
    let arr := (opt.getArg 2).getSepArgs
    let rec go (rem i : Nat) (acc : Array Term) : Array Term :=
      match rem with
      | 0 => acc
      | r + 1 => if h : i < arr.size then go r (i + 1) (acc.push ⟨arr[i]⟩) else acc
    go arr.size 0 (Array.emptyWithCapacity arr.size)
  else #[]

@[tactic tacSepPerm] public def evalTacSepPerm : Tactic := fun stx => do
  unless stx.isOfKind ``tacSepPerm do throw (.internal unsupportedSyntaxExceptionId)
  let g ← getMainGoal
  runSepPermGoalStx g (parseUnfoldOpt (stx.getArg 1))
  replaceMainGoal []

@[grind_tactic grindSepPerm] public def evalGrindSepPerm : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindSepPerm do throw (.internal unsupportedSyntaxExceptionId)
  let g ← Elab.Tactic.Grind.getMainGoal
  runSepPermGoalStx g.mvarId (parseUnfoldOpt (stx.getArg 1))
  Elab.Tactic.Grind.replaceMainGoal []

@[tactic tacFperm] public def evalTacFperm : Tactic := fun stx => do
  unless stx.isOfKind ``tacFperm do throw (.internal unsupportedSyntaxExceptionId)
  let g ← getMainGoal
  runFpermGoal g (parseOptTermArg (stx.getArg 2)) (parseUnfoldOpt (stx.getArg 1))
  replaceMainGoal []

@[grind_tactic grindFperm] public def evalGrindFperm : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindFperm do throw (.internal unsupportedSyntaxExceptionId)
  let g ← Elab.Tactic.Grind.getMainGoal
  runFpermGoal g.mvarId (parseOptTermArg (stx.getArg 2)) (parseUnfoldOpt (stx.getArg 1))
  Elab.Tactic.Grind.replaceMainGoal []

@[tactic tacSepFrame] public def evalTacSepFrame : Tactic := fun stx => do
  unless stx.isOfKind ``tacSepFrame do throw (.internal unsupportedSyntaxExceptionId)
  let g ← getMainGoal
  let subgoals ← runSepFrameGoal g (parseOptTermArg (stx.getArg 2))
    (parseUnfoldOpt (stx.getArg 1)) (parseUsingOpt (stx.getArg 3))
  replaceMainGoal subgoals

@[grind_tactic grindSepFrame] public def evalGrindSepFrame : GrindTactic := fun stx => do
  unless stx.isOfKind ``grindSepFrame do throw (.internal unsupportedSyntaxExceptionId)
  let g ← Elab.Tactic.Grind.getMainGoal
  let subgoals ← runSepFrameGoal g.mvarId (parseOptTermArg (stx.getArg 2))
    (parseUnfoldOpt (stx.getArg 1)) (parseUsingOpt (stx.getArg 3))
  Elab.Tactic.Grind.replaceMainGoal (subgoals.map fun m => { g with mvarId := m })

end

end FC
