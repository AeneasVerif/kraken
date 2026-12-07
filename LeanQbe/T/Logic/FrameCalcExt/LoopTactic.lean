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

/-- Join-point rule for a 0-argument join block `sig := [[]]` with heap predicate
`P : Mem 64 → Prop`. -/
theorem wp_join0 {Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}
    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {m : Mem 64}
    {bodies : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Blocks LeanQbe.T.Val LeanQbe.T.Cont rs [[]]}
    {entry : LeanQbe.T.Tup LeanQbe.T.Cont [[]] →
      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}
    (P : Mem 64 → Prop)
    (hbody : ∀ (J : LeanQbe.T.Cont []) (m' : Mem 64),
      P m' → LeanQbe.T.wp Γ Q X ((bodies (J, ())).get LeanQbe.T.Member.here ()) m')
    (hentry : ∀ (J : LeanQbe.T.Cont []),
      (∀ (m' : Mem 64), P m' → J () m') → LeanQbe.T.wp Γ Q X (entry (J, ())) m) :
    LeanQbe.T.wp Γ Q X (LeanQbe.T.Expr.group bodies entry) m :=
  LeanQbe.T.wp_join_group (fun _ => P)
    (fun J _ m' hm' => hbody J m' hm')
    (fun J hJ => hentry J (fun m' hm' => hJ () m' hm'))

syntax (name := grindFwhile) "fwhile"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhile) "fwhile"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhileBreak) "fwhile_break"
  ppSpace "(" &"projBrk" " := " term ")" ppSpace "(" &"brkInv" " := " term ")"
  ppSpace "(" &"brkMem" " := " term ")" ppSpace "(" &"projLp" " := " term ")"
  ppSpace "(" &"μ" " := " term ")" ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := grindFjoin) "fjoin" ppSpace colGt term : grind
syntax (name := grindFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoin) "fjoin" ppSpace colGt term : tactic
syntax (name := tacFjoinNamed) "fjoin" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoinIte) "fjoin_ite" ppSpace colGt term : grind
syntax (name := grindFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : grind
syntax (name := tacFjoinIte) "fjoin_ite" ppSpace colGt term : tactic
syntax (name := tacFjoinIteNamed) "fjoin_ite" ppSpace "(" &"P" " := " term ")" : tactic

syntax (name := grindFjoin0) "fjoin0" ppSpace colGt term : grind
syntax (name := tacFjoin0) "fjoin0" ppSpace colGt term : tactic

syntax (name := grindFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoin2) "fjoin2" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : grind
syntax (name := tacFjoinSeq) "fjoin_seq" ppSpace colGt term:max ppSpace colGt term : tactic

syntax (name := grindFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : grind
syntax (name := tacFjoinState) "fjoin_state"
  ppSpace "(" &"proj" " := " term ")" ppSpace "(" &"inv" " := " term ")" : tactic

syntax (name := grindFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : grind
syntax (name := tacFjump) "fjump" (ppSpace "(" &"st" " := " term ")")? : tactic

syntax (name := grindPeelBlocks) "peel_blocks" : grind
syntax (name := tacPeelBlocks) "peel_blocks" : tactic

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

private def unfoldMemPredOnce (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta
  let some fn := e.getAppFn.constName? | return e
  let env ← getEnv
  if fn == ``Std.ExtHashMap.sep || fn == ``Std.ExtHashMap.emp || fn == ``Eq ||
      fn == `LeanQbe.T.bytes || fn == `LeanQbe.T.region ||
      fn == `LeanQbe.T.cell || fn == `LeanQbe.T.cell64 ||
      fn == `LeanQbe.T.array || fn == `LeanQbe.T.array64 ||
      !(FC.frameProcExt.getEntries env fn).isEmpty ||
      !(FC.targetProcExt.getEntries env fn).isEmpty then
    return e
  let some unf ← withDefault (unfoldDefinition? e) | return e
  let unf := unf.cleanupAnnotations.headBeta
  match unf with
  | .lam _ _ (.app f (.bvar 0)) _ => return if !f.hasLooseBVar 0 then f else unf
  | _ => return unf

private def sepAtomMatches (stFVar : Lean.Expr) (ma a : Lean.Expr) : MetaM Bool := do
  let ma := ma.consumeMData
  let a := a.consumeMData
  if ← withNewMCtxDepth (withReducible (isDefEq a ma)) then
    return true
  let some mHead := ma.getAppFn.constName? | return false
  let some aHead := a.getAppFn.constName? | return false
  if mHead != aHead then return false
  let mArgs := ma.getAppArgs
  let aArgs := a.getAppArgs
  if mArgs.size != aArgs.size then return false
  if mHead == `LeanQbe.T.bytes || mHead == `LeanQbe.T.region ||
      mHead == `LeanQbe.T.array64 || mHead == `LeanQbe.T.cell64 then
    if mArgs.size ≥ 1 && !mArgs[0]!.containsFVar stFVar.fvarId! then
      return ← withNewMCtxDepth (isDefEq aArgs[0]! mArgs[0]!)
  else if mHead == `LeanQbe.T.array || mHead == `LeanQbe.T.cell then
    if mArgs.size ≥ 3 && !mArgs[2]!.containsFVar stFVar.fvarId! then
      return ← withNewMCtxDepth (isDefEq aArgs[2]! mArgs[2]!)
  else if !(FC.frameProcExt.getEntries (← getEnv) mHead).isEmpty then
    return true
  return !ma.containsFVar stFVar.fvarId!

private def inferLoopFrame (g : Meta.Grind.Goal) (root : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) : GrindTacticM Lean.Expr := do
  let saved ← saveState
  let (memPred, memPredWithSt) ← root.withContext do
    let proj ← instantiateMVars (← Term.elabTerm projStx none)
    let .forallE _ αTy _ _ ← whnf (← inferType proj) | throwError "fwhile: bad `proj`"
    let memTy := Lean.Expr.forallE `m (mkApp (mkConst ``Mem) (mkNatLit 64)) (.sort .zero) .default
    let m ← Term.elabTerm memStx (some (Lean.Expr.forallE `st αTy memTy .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let m ← instantiateMVars m
    pure (m, αTy)
  try
    let rTy := mkApp (mkConst ``Mem) (mkNatLit 64)
    let rPredTy := Lean.Expr.forallE `m rTy (.sort .zero) .default
    let rMv ← root.withContext (mkFreshExprMVar (some rPredTy))
    let stMv ← root.withContext (mkFreshExprMVar (some memPredWithSt))
    let goalTy := mkApp (mkApp2 (mkConst ``Std.ExtHashMap.sep)
      (mkApp memPred stMv).headBeta rMv) mExpr
    let probeMv ← root.withContext (mkFreshExprSyntheticOpaqueMVar goalTy)
    let res ← FC.runFrame [probeMv.mvarId!] g {}
    if res.isEmpty then
      let rVal ← root.withContext (instantiateMVars rMv)
      if !rVal.hasExprMVar then restoreState saved; return rVal
    restoreState saved
  catch _ => restoreState saved
  root.withContext do
    let memAtoms ← lambdaTelescope memPred fun xs b => do
      let bUnf ← unfoldMemPredOnce b
      let stFv := xs.back?.getD (mkConst ``Unit.unit)
      pure (splitSepAtomsList bUnf, stFv)
    let (mAtoms, stFv) := memAtoms
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let some (pred, hm) ← FC.spatialView? (← instantiateMVars d.type) | continue
      unless hm == mExpr || (← withNewMCtxDepth (isDefEq hm mExpr)) do continue
      let predUnf ← unfoldMemPredOnce pred
      let atoms := splitSepAtomsList predUnf
      let mut used : Array Bool := Array.replicate atoms.size false
      let mut matched := 0
      for ma in mAtoms do
        for i in [:atoms.size] do
          if used[i]! then continue
          if ← sepAtomMatches stFv ma atoms[i]! then
            used := used.set! i true
            matched := matched + 1
            break
      if matched > 0 then
        let mut rem : Array Lean.Expr := #[]
        for i in [:atoms.size] do
          unless used[i]! do rem := rem.push atoms[i]!
        return mkSepTree rem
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
    let rExpr ← inferLoopFrame g mGrp mExpr projStx memStx
    mGrp.withContext (Term.exprToSyntax rExpr)

private def fwhileCore (g : Meta.Grind.Goal) (root : MVarId) (projStx muStx invStx : TSyntax `term)
    (memStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, wpArgs, _) ← root.withContext (exposeGroupGoal root)
  match memStx? with
  | some ms =>
    let rs ← resolveRStx g mGrp wpArgs[5]! projStx ms rStx?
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

private def fwhileBreakCore (g : Meta.Grind.Goal) (root : MVarId)
    (pbStx biStx bmStx plStx muStx invStx : TSyntax `term)
    (lpMemStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List MVarId) := do
  let (mGrp, wpArgs, _) ← root.withContext (exposeGroupGoal root)
  let rs ← resolveRStx g mGrp wpArgs[5]! pbStx bmStx rStx?
  let lpMs := lpMemStx?.getD bmStx
  mGrp.withContext do
    let [gA, gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_while_record_break
          $pbStx $biStx $bmStx $plStx $muStx $invStx $lpMs $rs ?_ ?_ ?_)))
      | throwError "fwhile_break: unexpected subgoals"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gA 5, ← introAndPeel gB 8, (← gE.introN 4).2]

private def fjoinCore (root : MVarId) (pStx : TSyntax `term) (isIte : Bool) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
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

private def fjoin0Core (root : MVarId) (pStx : TSyntax `term) : GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let memTy := mkApp (mkConst ``Mem) (mkNatLit 64)
    let pExpr ← instantiateMVars (← Term.elabTerm pStx none)
    let pTy ← whnf (← inferType pExpr)
    let isState := match pTy with
      | .forallE _ d _ _ => !d.isAppOfArity ``Mem 1 && d != memTy
      | _ => false
    if isState then
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.wp_join_state0 $pStx ?_ ?_)))
        | throwError "fjoin0: unexpected subgoal count"
      Elab.Tactic.Grind.liftGrindM do pure [← introAndPeel gB 4, (← gE.introN 2).2]
    else
      let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
          refine _root_.LeanQbe.T.FC.Ext.wp_join0 $pStx ?_ ?_)))
        | throwError "fjoin0: unexpected subgoal count"
      Elab.Tactic.Grind.liftGrindM do pure [← introAndPeel gB 3, (← gE.introN 2).2]

private def fjoin2Core (root : MVarId) (p1 p2 : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let [gB1, gB2, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join2 $p1 $p2 ?_ ?_ ?_)))
      | throwError "fjoin2: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gB1 5, ← introAndPeel gB2 5, (← gE.introN 4).2]

private def fjoinSeqCore (root : MVarId) (p1 p2 : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let [gTail, gMid, gEntry] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join_seq $p1 $p2 ?_ ?_ ?_)))
      | throwError "fjoin_seq: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do
      pure [← introAndPeel gTail 6, ← introAndPeel gMid 6, (← gEntry.introN 2).2]

private def fjoinStateCore (root : MVarId) (projStx invStx : TSyntax `term) :
    GrindTacticM (List MVarId) := do
  let (mGrp, _, _) ← root.withContext (exposeGroupGoal root)
  mGrp.withContext do
    let [gB, gE] ← Tactic.run mGrp (evalTactic (← `(tactic|
        refine _root_.LeanQbe.T.wp_join_state $projStx $invStx ?_ ?_)))
      | throwError "fjoin_state: unexpected subgoal count"
    Elab.Tactic.Grind.liftGrindM do pure [← introAndPeel gB 4, (← gE.introN 2).2]

private def fjumpCore (root : MVarId) (stStx? : Option (TSyntax `term)) :
    GrindTacticM (List MVarId) := do
  root.withContext do
    let mut cur := root
    if let some (wpArgs, e) ← FC.C0Stepper.wpHead? cur then
      if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
        let lblE := FC.Head.reduceSmall (e.getArg! 4)
        let vsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) (e.getArg! 3) (e.getArg! 5)
        let vsE := FC.Head.reduceSmall vsRaw
        cur ← cur.replaceTargetDefEq (mkApp2 lblE vsE wpArgs[5]!)
    let pf? ← match stStx? with
      | none => pure none
      | some stTerm =>
        let ty ← instantiateMVars (← cur.getType)
        let .fvar jId := ty.getAppFn | throwError "fjump: goal is not a continuation jump"
        let mut cands : Array LocalDecl := #[]
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          if (← forallTelescopeReducing d.type fun _ c => pure c).getAppFn == .fvar jId then
            cands := cands.push d
        let #[d] := cands | throwError "fjump: expected unique hypothesis for `{ty.getAppFn}`"
        let .forallE _ αTy _ _ ← whnf d.type | throwError "fjump: expected state binder"
        let stVal ← Term.elabTerm stTerm (some αTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (mkApp d.toExpr stVal))
    let some gs ← Elab.Tactic.Grind.liftGrindM (FC.C0Stepper.applyJoinHypWith? cur pf? true)
      | throwError
        "fjump: unresolved state parameter or missing join hypothesis; pass `(st := ...)`"
    return gs

private def runGrindLoop (k : Meta.Grind.Goal → MVarId → GrindTacticM (List MVarId)) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← k g g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

private def runTacLoop (k : Meta.Grind.Goal → MVarId → GrindTacticM (List MVarId)) :
    TacticM Unit := do
  let root ← getMainGoal
  let gs ← FC.runIsolated root fun g => k g root
  replaceMainGoal gs

@[grind_tactic grindFwhile] public def evalFwhile : GrindTactic := fun stx => do
  let `(grind| fwhile (proj := $projStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $memStx)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun g root => fwhileCore g root projStx muStx invStx memStx rStx

@[tactic tacFwhile] public def evalTacFwhile : Tactic := fun stx => do
  let `(tactic| fwhile (proj := $projStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $memStx)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun g root => fwhileCore g root projStx muStx invStx memStx rStx

@[grind_tactic grindFwhileBreak] public def evalFwhileBreak : GrindTactic := fun stx => do
  let `(grind| fwhile_break (projBrk := $pbStx) (brkInv := $biStx) (brkMem := $bmStx)
      (projLp := $plStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $lpMemStx?)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun g root =>
    fwhileBreakCore g root pbStx biStx bmStx plStx muStx invStx lpMemStx? rStx

@[tactic tacFwhileBreak] public def evalTacFwhileBreak : Tactic := fun stx => do
  let `(tactic| fwhile_break (projBrk := $pbStx) (brkInv := $biStx) (brkMem := $bmStx)
      (projLp := $plStx) (μ := $muStx) (inv := $invStx)
      $[(mem := $lpMemStx?)]? $[(R := $rStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun g root =>
    fwhileBreakCore g root pbStx biStx bmStx plStx muStx invStx lpMemStx? rStx

@[grind_tactic grindFjoin] public def evalFjoin : GrindTactic := fun stx => do
  let `(grind| fjoin $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinCore root p false

@[grind_tactic grindFjoinNamed] public def evalFjoinNamed : GrindTactic := fun stx => do
  let `(grind| fjoin (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinCore root p false

@[tactic tacFjoin] public def evalTacFjoin : Tactic := fun stx => do
  let `(tactic| fjoin $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinCore root p false

@[tactic tacFjoinNamed] public def evalTacFjoinNamed : Tactic := fun stx => do
  let `(tactic| fjoin (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinCore root p false

@[grind_tactic grindFjoinIte] public def evalFjoinIte : GrindTactic := fun stx => do
  let `(grind| fjoin_ite $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinCore root p true

@[grind_tactic grindFjoinIteNamed] public def evalFjoinIteNamed : GrindTactic := fun stx => do
  let `(grind| fjoin_ite (P := $p:term)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinCore root p true

@[tactic tacFjoinIte] public def evalTacFjoinIte : Tactic := fun stx => do
  let `(tactic| fjoin_ite $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinCore root p true

@[tactic tacFjoinIteNamed] public def evalTacFjoinIteNamed : Tactic := fun stx => do
  let `(tactic| fjoin_ite (P := $p:term)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinCore root p true

@[grind_tactic grindFjoin0] public def evalFjoin0 : GrindTactic := fun stx => do
  let `(grind| fjoin0 $p:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoin0Core root p

@[tactic tacFjoin0] public def evalTacFjoin0 : Tactic := fun stx => do
  let `(tactic| fjoin0 $p:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoin0Core root p

@[grind_tactic grindFjoin2] public def evalFjoin2 : GrindTactic := fun stx => do
  let `(grind| fjoin2 $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoin2Core root p1 p2

@[tactic tacFjoin2] public def evalTacFjoin2 : Tactic := fun stx => do
  let `(tactic| fjoin2 $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoin2Core root p1 p2

@[grind_tactic grindFjoinSeq] public def evalFjoinSeq : GrindTactic := fun stx => do
  let `(grind| fjoin_seq $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinSeqCore root p1 p2

@[tactic tacFjoinSeq] public def evalTacFjoinSeq : Tactic := fun stx => do
  let `(tactic| fjoin_seq $p1:term $p2:term) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinSeqCore root p1 p2

@[grind_tactic grindFjoinState] public def evalFjoinState : GrindTactic := fun stx => do
  let `(grind| fjoin_state (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjoinStateCore root projStx invStx

@[tactic tacFjoinState] public def evalTacFjoinState : Tactic := fun stx => do
  let `(tactic| fjoin_state (proj := $projStx) (inv := $invStx)) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjoinStateCore root projStx invStx

@[grind_tactic grindFjump] public def evalFjump : GrindTactic := fun stx => do
  let `(grind| fjump $[(st := $stStx)]?) := stx | throwUnsupportedSyntax
  runGrindLoop fun _ root => fjumpCore root stStx

@[tactic tacFjump] public def evalTacFjump : Tactic := fun stx => do
  let `(tactic| fjump $[(st := $stStx)]?) := stx | throwUnsupportedSyntax
  runTacLoop fun _ root => fjumpCore root stStx

@[grind_tactic grindPeelBlocks] public def evalPeelBlocks : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal
    [{ g with mvarId := ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr g.mvarId) }]

@[tactic tacPeelBlocks] public def evalTacPeelBlocks : Tactic := fun _ => do
  let root ← getMainGoal
  let m' ← FC.runIsolated root fun _ =>
    Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr root)
  replaceMainGoal [m']

end

end LeanQbe.T.FC.Ext
