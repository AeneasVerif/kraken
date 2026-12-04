/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# In-Session Loop & Join Tactics (`FrameCalcExt.LoopTactic`)

In-session `sym =>` tactics applying `Std.Loop` / `Std.Join` combinators on the ambient E-graph
with automatic `Blocks.get` peeling (`fwhile`, `fwhile_break`, `fjoin`, `fjoin_ite`, `fjoin2`,
`fjoin_state`, `fjump`, `peel_blocks`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

syntax (name := grindFwhile) "fwhile"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := grindFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := grindFjoin) "fjoin" ppSpace term:max : grind
syntax (name := grindFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := grindFjoinIte) "fjoin_ite" ppSpace term:max : grind
syntax (name := grindFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := grindFjoin2) "fjoin2" ppSpace term:max ppSpace term:max : grind
syntax (name := grindFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := grindFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : grind
syntax (name := grindPeelBlocks) "peel_blocks" : grind

end

meta section

open Lean Elab Meta Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)
open LeanQbe.T

private def dsimpGoalWpExpr (m : MVarId) : Sym.SymM MVarId := m.withContext do
  let ty0 ← instantiateMVars (← m.getType)
  let ty := ty0.cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return m
  let e0 := ty.getArg! 4
  let e1 := FC.HeadCore.peelBlocksGet e0
  let methods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  let e2 ← Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs e1)) (methods := methods)
  if e2 != e0 || ty != ty0 then
    m.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 e2))
  else return m

private def exposeGroupGoal (m : MVarId) : MetaM (MVarId × Array Lean.Expr × Lean.Expr) :=
  m.withContext do
    let some (wpArgs, e) ← FC.C0Stepper.wpHead? m | throwError "expected a `wp` goal"
    let e' ← if e.isAppOfArity ``LeanQbe.T.loop1 6 then
        match ← withDefault (unfoldDefinition? e) with | some u => pure u | none => pure e
      else pure e
    unless e'.isAppOfArity ``LeanQbe.T.Expr.group 6 do
      throwError "expected `Expr.group` at `wp` head, got{indentExpr e'}"
    return (← m.replaceTargetDefEq (mkAppN (mkConst ``LeanQbe.T.wp) (wpArgs.set! 4 e')), wpArgs, e')

private partial def splitSepAtomsList (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepAtomsList e.appArg! (splitSepAtomsList e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
  else acc.push e

private def mkSepTree (atoms : Array Lean.Expr) : Lean.Expr :=
  if atoms.isEmpty then mkConst ``Std.ExtHashMap.emp
  else
    let rec go (i : Nat) : Lean.Expr :=
      if h : i + 1 < atoms.size then
        mkApp2 (mkConst ``Std.ExtHashMap.sep) atoms[i]! (go (i + 1))
      else atoms[i]!
    termination_by atoms.size - i
    go 0

private def inferLoopFrame (g : Meta.Grind.Goal) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) : GrindTacticM Lean.Expr := do
  let saved ← saveState
  let memPred ← g.mvarId.withContext do
    let proj ← instantiateMVars (← Term.elabTerm projStx none)
    let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
    let memTy := Lean.Expr.forallE `m (mkApp (mkConst ``Mem) (mkNatLit 64)) (.sort .zero) .default
    let m ← Term.elabTerm memStx (some (Lean.Expr.forallE `st αTy memTy .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars m
  try
    let .forallE _ αTy _ _ ← g.mvarId.withContext (whnf (← inferType memPred))
      | throwError "invalid mem predicate"
    let rTy := mkApp (mkConst ``Mem) (mkNatLit 64)
    let rPredTy := Lean.Expr.forallE `m rTy (.sort .zero) .default
    let rMv ← g.mvarId.withContext (mkFreshExprMVar (some rPredTy))
    let stMv ← g.mvarId.withContext (mkFreshExprMVar (some αTy))
    let goalTy := mkApp (mkApp2 (mkConst ``Std.ExtHashMap.sep)
      (mkApp memPred stMv).headBeta rMv) mExpr
    let probeMv ← g.mvarId.withContext (mkFreshExprSyntheticOpaqueMVar goalTy)
    let res ← FC.runFrame [probeMv.mvarId!] g {}
    if res.isEmpty then
      let rVal ← g.mvarId.withContext (instantiateMVars rMv)
      if !rVal.hasExprMVar then restoreState saved; return rVal
    restoreState saved
  catch _ => restoreState saved
  g.mvarId.withContext do
    let memBody ← lambdaTelescope memPred fun _ b => pure b
    let memHeads := (splitSepAtomsList memBody).filterMap (·.getAppFn.constName?)
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let some (pred, hm) ← FC.spatialView? (← instantiateMVars d.type) | continue
      if hm != mExpr then continue
      let atoms := splitSepAtomsList pred
      let rem := atoms.filter fun a => match a.getAppFn.constName? with
        | some hn => !memHeads.contains hn | none => true
      if rem.size < atoms.size then return mkSepTree rem
    throwError "fwhile: could not infer frame `R` from context; pass `(R := ...)`"

private def introAndPeel (m : MVarId) (n : Nat) : Sym.SymM MVarId := do
  let (_, m') ← m.introN n
  dsimpGoalWpExpr m'

private def resolveRStx (g : Meta.Grind.Goal) (mGrp : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) (rStx? : Option (TSyntax `term)) :
    GrindTacticM (TSyntax `term) := do
  match rStx? with
  | some rs => return rs
  | none =>
    let rExpr ← inferLoopFrame g mExpr projStx memStx
    mGrp.withContext (Term.exprToSyntax rExpr)

@[grind_tactic grindFwhile] public def evalFwhile : GrindTactic := fun stx => do
  let `(grind| fwhile (proj := $projStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $memStx)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, wpArgs, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let gs ← match memStx with
    | some ms =>
      let rs ← resolveRStx g mGrp wpArgs[5]! projStx ms rStx
      mGrp.withContext do
        let [gE, gB] ← Tactic.run mGrp (evalTactic (← `(tactic|
            refine _root_.LeanQbe.T.wp_while_record $projStx $muStx $invStx $ms $rs ?_ ?_)))
          | throwError "fwhile: unexpected subgoals from `wp_while_record`"
        Elab.Tactic.Grind.liftGrindM do pure [(← gE.introN 2).2, ← introAndPeel gB 6]
    | none =>
      mGrp.withContext do
        let proj ← instantiateMVars (← Term.elabTerm projStx none)
        let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
        let invTy := Lean.Expr.forallE `st αTy (← mkFreshTypeMVar) .default
        let inv ← Term.elabTerm invStx (some invTy)
        let invRet ← forallTelescopeReducing (← inferType inv) fun _ b => pure b
        let isMem := !invRet.isProp
        let tac ← if isMem then
            `(tactic| refine _root_.LeanQbe.T.wp_while_record_mem $projStx $muStx $invStx ?_ ?_)
          else
            `(tactic| refine _root_.LeanQbe.T.wp_while_record_pure $projStx $muStx $invStx ?_ ?_)
        let [gE, gB] ← Tactic.run mGrp (evalTactic tac)
          | throwError "fwhile: unexpected subgoals"
        Elab.Tactic.Grind.liftGrindM do
          pure [(← gE.introN 2).2, ← introAndPeel gB (if isMem then 5 else 4)]
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

@[grind_tactic grindFwhileBreak] public def evalFwhileBreak : GrindTactic := fun stx => do
  let `(grind| fwhile_break (projBrk := $pbStx) (brkInv := $biStx) (brkMem := $bmStx)
      (projLp := $plStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $lpMemStx?)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, wpArgs, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let rs ← resolveRStx g mGrp wpArgs[5]! pbStx bmStx rStx
  let lpMs := lpMemStx?.getD bmStx
  let gs ← mGrp.withContext do
    let [gA, gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_while_record_break
          $pbStx $biStx $bmStx $plStx $muStx $invStx $lpMs $rs ?_ ?_ ?_)))
      | throwError "fwhile_break: unexpected subgoals"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gA 5, ← introAndPeel gB 8, (← gE.introN 4).2]
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

private def runFjoinCore (g : Meta.Grind.Goal) (pStx : TSyntax `term) (isIte : Bool) :
    GrindTacticM Unit := do
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, _, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let gs ← mGrp.withContext do
    let tac ← if isIte then
        `(tactic| refine _root_.LeanQbe.T.wp_join_ite $pStx ?_ ?_ ?_)
      else
        `(tactic| refine _root_.LeanQbe.T.wp_join_group $pStx ?_ ?_)
    let gs ← Tactic.run mGrp (evalTactic tac)
    Elab.Tactic.Grind.liftGrindM do
      match gs, isIte with
      | [gB, gE], false => pure [← introAndPeel gB 4, (← gE.introN 2).2]
      | [gB, gT, gF], true => pure [← introAndPeel gB 4, (← gT.introN 3).2, (← gF.introN 3).2]
      | _, _ => throwError "fjoin: unexpected subgoal count ({gs.length})"
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

@[grind_tactic grindFjoin] public def evalFjoin : GrindTactic := fun stx => do
  let `(grind| fjoin $p:term) := stx | throwUnsupportedSyntax
  runFjoinCore (← Elab.Tactic.Grind.getMainGoal) p false

@[grind_tactic grindFjoinNamed] public def evalFjoinNamed : GrindTactic := fun stx => do
  let `(grind| fjoin (P := $p:term)) := stx | throwUnsupportedSyntax
  runFjoinCore (← Elab.Tactic.Grind.getMainGoal) p false

@[grind_tactic grindFjoinIte] public def evalFjoinIte : GrindTactic := fun stx => do
  let `(grind| fjoin_ite $p:term) := stx | throwUnsupportedSyntax
  runFjoinCore (← Elab.Tactic.Grind.getMainGoal) p true

@[grind_tactic grindFjoinIteNamed] public def evalFjoinIteNamed : GrindTactic := fun stx => do
  let `(grind| fjoin_ite (P := $p:term)) := stx | throwUnsupportedSyntax
  runFjoinCore (← Elab.Tactic.Grind.getMainGoal) p true

@[grind_tactic grindFjoin2] public def evalFjoin2 : GrindTactic := fun stx => do
  let `(grind| fjoin2 $p1:term $p2:term) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, _, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let gs ← mGrp.withContext do
    let [gB1, gB2, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join2 $p1 $p2 ?_ ?_ ?_)))
      | throwError "fjoin2: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gB1 5, ← introAndPeel gB2 5, (← gE.introN 4).2]
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

@[grind_tactic grindFjoinState] public def evalFjoinState : GrindTactic := fun stx => do
  let `(grind| fjoin_state (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (mGrp, _, _) ← g.mvarId.withContext (exposeGroupGoal g.mvarId)
  let gs ← mGrp.withContext do
    let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join_state $projStx $invStx ?_ ?_)))
      | throwError "fjoin_state: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do pure [← introAndPeel gB 4, (← gE.introN 2).2]
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

@[grind_tactic grindFjump] public def evalFjump : GrindTactic := fun stx => do
  let `(grind| fjump $[(st := $stStx)]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← g.mvarId.withContext do
    let mut cur := g.mvarId
    if let some (wpArgs, e) ← FC.C0Stepper.wpHead? cur then
      if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
        let vsE := mkApp2 (mkConst ``LeanQbe.T.vals) (e.getArg! 3) (e.getArg! 5)
        cur ← cur.replaceTargetDefEq (mkApp2 (e.getArg! 4) (FC.Head.reduceSmall vsE) wpArgs[5]!)
    let ty ← instantiateMVars (← cur.getType)
    let .fvar jId := ty.getAppFn | throwError "fjump: goal is not a continuation jump"
    let mut cands : Array LocalDecl := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← forallTelescopeReducing d.type fun _ c => pure c).getAppFn == .fvar jId then
        cands := cands.push d
    let #[d] := cands | throwError "fjump: expected unique hypothesis for `{ty.getAppFn}`"
    let pfHead ← match stStx with
      | some stTerm =>
        let .forallE _ αTy _ _ ← whnf d.type | throwError "fjump: expected state binder"
        let stVal ← Term.elabTerm stTerm (some αTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (mkApp d.toExpr stVal)
      | none => pure d.toExpr
    let gs ← (← cur.apply pfHead).filterM (fun m => return !(← m.isAssigned))
    unless ← gs.allM (fun m => m.withContext do isProp (← instantiateMVars (← m.getType))) do
      throwError "fjump: unresolved state parameter; pass `(st := ...)`"
    pure gs
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

@[grind_tactic grindPeelBlocks] public def evalPeelBlocks : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal
    [{ g with mvarId := ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr g.mvarId) }]

end

end LeanQbe.T.FC.Ext
