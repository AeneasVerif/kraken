/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.RCases
public meta import Lean.Meta.Match.MatcherApp.Basic

/-!
# Pure Monadic & Conditional Peeling Tactics (`PeelTactics`)

Dependency-free (`Lean.Elab.Tactic` / `Lean.Meta` only — zero `FlatInterp`, `Kraken`, `Mem`, or
`PrettyPrinter` imports, and zero `evalTactic` syntax quotations) peeling tactics extracted and
generalized from `Det/DetTactics`:

* `peel_det h` / `peel_det [h1, h2, ...]`: repeatedly splits stuck `Option`, `Except`, `Sum`,
  `Bool`, `Decidable`, `InterpResult`, `match`, `ite`, `dite`, and `cond` scrutinees across the
  given hypotheses, reduces monadic binds (`Option.bind`, `Except.bind`, `Pure.pure`,
  `MonadExcept.throw`, `Option.guard`), propagates equations across all listed hypotheses and the
  goal, and closes dead failure branches (`none`, `Except.error`, `false`, `.ub`, `.outOfFuel`,
  `.exit`, absurd constructor equalities).
* `peel1 h => pat hx` / `peel1 h`: performs a single peeling step on `h`, closing dead branches
  automatically and binding the surviving payload to `pat` and equation/condition to `hx`.
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

syntax (name := peelDetSyntax) "peel_det" ppSpace ident : tactic
syntax (name := peelDetListSyntax) "peel_det" "[" sepBy1(ident, ",") "]" : tactic
syntax (name := peel1Syntax) "peel1" ident " => " rcasesPat ident : tactic
syntax (name := peel1ShortSyntax) "peel1" ppSpace ident : tactic

end

public meta section

namespace PeelTacticImpl

open Lean Meta Elab Tactic

def isPeelableType (ty : Lean.Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isAppOfArity ``Option 1 ||
    ty.isConstOf ``Bool ||
    ty.isAppOfArity ``Decidable 1 ||
    ty.isAppOfArity `LeanQbe.T.InterpResult 1 ||
    ty.isAppOfArity ``Except 2 ||
    ty.isAppOfArity ``Sum 2

def staticBoolEq? (c : Lean.Expr) : MetaM (Option Bool) := do
  let c ← whnfCore c
  if c.isConstOf ``True then return some true
  if c.isConstOf ``False then return some false
  if let some (_, lhs, rhs) := c.eq? then
    let l ← whnfCore lhs
    let r ← whnfCore rhs
    if (l.isConstOf ``Bool.true || l.isConstOf ``Bool.false) &&
        (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false) then
      return some (l == r)
  return none

def isHeadCtor (e : Lean.Expr) : MetaM Bool := do
  let e ← whnfCore e
  let env ← getEnv
  match e.getAppFn with
  | .const c _ =>
    return c == ``Decidable.isTrue || c == ``Decidable.isFalse || env.isConstructor c
  | _ => return false

partial def findDeepDiscr? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let x := e.consumeMData
  if x.isAppOfArity ``ite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars then
      if let some b ← staticBoolEq? c then
        return (← findDeepDiscr? (x.getArg! (if b then 3 else 4)))
  let e ← whnfCore x
  if e.hasLooseBVars then return none
  if !(← isHeadCtor e) then
    if ← isPeelableType (← inferType e) then
      return some e
    return none
  for a in e.getAppArgs do
    if !a.hasLooseBVars then
      if let some r ← findDeepDiscr? a then
        return some r
  return none

private def scrutArgSpecs : Array (Name × Nat × Nat × Bool) := #[
  (``Option.bind, 4, 2, false), (``Except.bind, 5, 3, false),
  (``Bind.bind, 6, 4, true), (``bind, 6, 4, true),
  (``Option.map, 4, 3, false), (``Except.map, 5, 4, false), (``Functor.map, 6, 5, true),
  (``Option.casesOn, 5, 4, false), (``Option.rec, 5, 4, false),
  (`LeanQbe.T.InterpResult.casesOn, 5, 4, false),
  (``Except.casesOn, 6, 3, false), (``Sum.casesOn, 6, 3, false), (``Except.rec, 6, 5, false),
  (``Bool.casesOn, 3, 2, false), (``Decidable.casesOn, 4, 3, false), (``Bool.rec, 4, 3, false),
  (``Prod.casesOn, 5, 3, false), (``Prod.rec, 5, 4, false)
]

partial def findStuckScrut? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let x := e.consumeMData.headBeta
  if x.hasLooseBVars then return none
  if let some ma ← matchMatcherApp? x then
    for d in ma.discrs do
      if !d.hasLooseBVars then
        if let some r ← findStuckScrut? d then return r
        if let some s ← findDeepDiscr? d then return some (s, false)
        let d' ← whnfCore d
        if !(← isHeadCtor d') then
          let dTy ← whnf (← inferType d')
          if dTy.isAppOfArity ``Prod 2 || dTy.isAppOfArity ``PProd 2 then
            return some (d, false)
    let x' ← whnfCore x
    if x' != x then return (← findStuckScrut? x')
  if x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars then
      if let some b ← staticBoolEq? c then
        if x.isAppOfArity ``ite 5 then
          let br := x.getArg! (if b then 3 else 4)
          if let some r ← findStuckScrut? br then return r
          if let some s ← findDeepDiscr? br then return some (s, false)
        return none
      if !(← isHeadCtor c) then return some (c, true)
  if x.isAppOfArity ``cond 4 then
    let c := x.getArg! 1
    if !c.hasLooseBVars && !(← isHeadCtor c) then return some (c, false)
  if x.isAppOfArity ``Option.guard 3 then
    let pa := mkApp (x.getArg! 1) (x.getArg! 2)
    if !pa.hasLooseBVars && !(← isHeadCtor pa) then return some (pa, false)
  for (fn, arity, argIdx, needPeel) in scrutArgSpecs do
    if x.isAppOfArity fn arity then
      let s := x.getArg! argIdx
      if !s.hasLooseBVars then
        if let some r ← findStuckScrut? s then return r
        if !(← isHeadCtor s) && (!needPeel || (← isPeelableType (← inferType s))) then
          return some (s, false)
  match x with
  | .app f a =>
    if let some r ← findStuckScrut? f then return r
    findStuckScrut? a
  | .letE _ _ v b _ =>
    if let some r ← findStuckScrut? v then return r
    findStuckScrut? (b.instantiate1 v)
  | .proj _ _ s => findStuckScrut? s
  | _ => return none

private def closeBranchThmNames : Array Name := #[
  `Option.some.injEq, `Except.ok.injEq, `Bool.and_false, `Bool.false_and,
  `Bool.and_true, `Bool.true_and, `Bool.or_false, `Bool.false_or,
  `Bool.or_true, `Bool.true_or, `Bool.not_true, `Bool.not_false,
  `Bool.true_eq_false, `Bool.false_eq_true
]

private def monadUnfoldNames : Array Name := #[
  ``bind, ``Bind.bind, ``Monad.toBind, ``pure, ``Pure.pure, ``Functor.map,
  ``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe,
  ``Option.bind, ``Option.map, ``Option.guard, ``Except.bind, ``Except.map, ``Except.pure
]

private def mkSimpThms (names : Array Name) : MetaM SimpTheorems := do
  let env ← getEnv
  let mut thms ← simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
  for n in names do
    if env.contains n then
      thms ← thms.addConst n
  return thms

private def mkUnfoldThms (names : Array Name) : SimpTheorems :=
  names.foldl (fun thms n => thms.addSimpEntry (.toUnfold n)) ({} : SimpTheorems)

private def mkSimprocs (entries : Array (Name × Bool)) : MetaM Simp.SimprocsArray := do
  let mut sp : Simp.Simprocs := {}
  for (n, post) in entries do
    sp ← sp.add n (post := post)
  return #[sp]

private def runDsimpAt (g : MVarId) (thms : SimpTheorems)
    (fvarIds : Array FVarId) (simplifyTarget : Bool) : MetaM (Option MVarId) := do
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← dsimpGoal g ctx #[] (simplifyTarget := simplifyTarget) (fvarIdsToSimp := fvarIds)).1

private def runSimpAt (g : MVarId) (thms : SimpTheorems) (simprocs : Simp.SimprocsArray)
    (fvarIds : Array FVarId) (simplifyTarget : Bool) (failIfUnchanged := false) :
    MetaM (Option (Array FVarId × MVarId)) := do
  let ctx ← Simp.mkContext (config := { failIfUnchanged })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simpGoal g ctx simprocs (simplifyTarget := simplifyTarget) (fvarIdsToSimp := fvarIds)).1

private def findFVar? (g : MVarId) (nm : Name) : MetaM (Option FVarId) :=
  g.withContext do return ((← getLCtx).findFromUserName? nm).map LocalDecl.fvarId

private def tryCloseWith (act : TacticM Bool) : TacticM Bool := do
  let s ← saveState
  let ok ← try act catch _ => pure false
  if ok then return true
  restoreState s
  return false

private def tryAssignExact (g : MVarId) (pf : Expr) : MetaM Bool := do
  if ← isDefEq (← inferType pf) (← g.getType) then
    g.assign pf; return true
  return false

private def tryCloseHypElim (g : MVarId) (fv : FVarId) : MetaM Bool := g.withContext do
  let ty ← whnf (← fv.getType)
  if let .forallE _ dom _ _ := ty then
    if let some (_, lhs, rhs) := (← whnf dom).eq? then
      if ← isDefEq lhs rhs then
        let pf ← mkAppOptM ``False.elim #[some (← g.getType),
          some (mkApp (.fvar fv) (← mkEqRefl lhs))]
        return ← tryAssignExact g pf
  let elimNm? :=
    if ty.isConstOf ``False then some ``False.elim
    else if ty.isConstOf ``Empty then some ``Empty.elim
    else if ty.isConstOf ``PEmpty then some ``PEmpty.elim else none
  let some nm := elimNm? | return false
  tryAssignExact g (← mkAppOptM nm #[some (← g.getType), some (.fvar fv)])

def tryCloseBranchAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let hasWp := (← getEnv).contains `LeanQbe.T.wp
  for hIdent in hyps do
    if ← tryCloseWith do
      let g ← getMainGoal
      if ← tryCloseWith (do g.contradiction; replaceMainGoal []; return true) then return true
      if let some fv ← findFVar? g hIdent.getId then
        if ← tryCloseWith (do
            let g1? ← if hasWp then runDsimpAt g (mkUnfoldThms #[`LeanQbe.T.wp]) #[fv] false
              else pure (some g)
            match g1? with
            | none => replaceMainGoal []; return true
            | some g1 =>
              if (← g1.cases fv).isEmpty then replaceMainGoal []; return true
              return false) then return true
        if ← tryCloseWith (do
            let thms ← mkSimpThms closeBranchThmNames
            let sp ← mkSimprocs #[(`reduceCtorEq, true)]
            match ← runSimpAt g thms sp #[fv] false (failIfUnchanged := true) with
            | none => replaceMainGoal []; return true
            | some (_, g') => g'.contradiction; replaceMainGoal []; return true) then return true
        if ← tryCloseWith (do
            if ← tryCloseHypElim g fv then replaceMainGoal []; return true
            return false) then return true
      tryCloseWith (do g.refl; replaceMainGoal []; return true)
    then return true
  return false

private def normMonadCore (fvarName? : Option Name) (simplifyTarget : Bool) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let s ← saveState
  try
    let mut g ← getMainGoal
    let fvs : Array FVarId ← match fvarName? with
      | none => pure #[]
      | some nm =>
        let some fv ← findFVar? g nm | return
        pure #[fv]
    match ← runDsimpAt g (mkUnfoldThms monadUnfoldNames) fvs simplifyTarget with
    | none => replaceMainGoal []; return
    | some g1 => g := g1
    match ← runDsimpAt g {} fvs simplifyTarget with
    | none => replaceMainGoal []; return
    | some g2 => replaceMainGoal [g2]
  catch _ => restoreState s

private def normMonadAtHyp (hIdent : TSyntax `ident) : TacticM Unit :=
  normMonadCore (some hIdent.getId) false

private def normMonadAtGoal : TacticM Unit :=
  normMonadCore none true

private def tryRwAtHyp (eqExpr : Expr) (hypName : Name) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  tryCloseWith do
    let g ← getMainGoal
    let some g' ← g.withContext do
      let some decl := (← getLCtx).findFromUserName? hypName | return none
      let r ← g.rewrite (← instantiateMVars decl.type) eqExpr
      if !r.mvarIds.isEmpty then return none
      return some (← g.replaceLocalDecl decl.fvarId r.eNew r.eqProof).mvarId
      | return false
    replaceMainGoal [g']
    return true

private def tryRwAtGoal (eqExpr : Expr) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let _ ← tryCloseWith do
    let g ← getMainGoal
    let r ← g.withContext do g.rewrite (← g.getType) eqExpr
    if !r.mvarIds.isEmpty then return false
    let g' ← g.replaceTargetEq r.eNew r.eqProof
    if ← tryCloseWith (do g'.refl; replaceMainGoal []; return true) then return true
    replaceMainGoal [g']
    return true

def simplifyAtHyps (eqIdent : TSyntax `ident) (hyps : Array (TSyntax `ident)) :
    TacticM Unit := do
  for hIdent in hyps do
    if (← getGoals).isEmpty then return
    normMonadAtHyp hIdent
    if (← getGoals).isEmpty then return
    if let some fv ← findFVar? (← getMainGoal) eqIdent.getId then
      let _ ← tryRwAtHyp (.fvar fv) hIdent.getId
    normMonadAtHyp hIdent
  if (← getGoals).isEmpty then return
  normMonadAtGoal
  if (← getGoals).isEmpty then return
  if let some fv ← findFVar? (← getMainGoal) eqIdent.getId then
    tryRwAtGoal (.fvar fv)
  normMonadAtGoal

private def mkIteRewriteProof (thm : Name) (condExpr : Expr) : MetaM Expr := do
  let isRight := thm == ``ite_eq_right || thm == ``dite_eq_right
  let condTy ← instantiateMVars (← inferType condExpr)
  let c ← if !isRight then pure condTy else
    match condTy.not? with
    | some inner => pure inner
    | none => match ← whnf condTy with
      | .forallE _ dom body _ =>
        if body.isConstOf ``False then pure dom else throwError "not a negation"
      | _ => throwError "not a negation"
  let u ← mkFreshLevelMVar
  withLocalDecl `h .implicit (← mkAppM ``Decidable #[c]) fun hDec => do
    mkLambdaFVars #[hDec] (mkApp3 (.const thm [u]) c hDec condExpr)

private def applyIteSplitAtHyps (condIdent : TSyntax `ident)
    (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let mut madeProgress := false
  for hId in hyps do
    if (← getGoals).isEmpty then return madeProgress
    normMonadAtHyp hId
    if (← getGoals).isEmpty then return true
    let tyBefore ← withMainContext do
      let some d := (← getLCtx).findFromUserName? hId.getId | return none
      return some (← instantiateMVars d.type)
    let mut rwOk := false
    if let some condFv ← findFVar? (← getMainGoal) condIdent.getId then
      for thm in #[``ite_eq_left, ``ite_eq_right, ``dite_eq_left, ``dite_eq_right] do
        if !rwOk then
          rwOk ← tryCloseWith do
            let pf ← (← getMainGoal).withContext do mkIteRewriteProof thm (.fvar condFv)
            tryRwAtHyp pf hId.getId
      if !rwOk then
        rwOk ← tryCloseWith do
          let mut g ← getMainGoal
          let some fv ← findFVar? g hId.getId | return false
          match ← runDsimpAt g {} #[fv] false with
          | none => replaceMainGoal []; return true
          | some g1 => g := g1
          let thms ← g.withContext do (← mkSimpThms #[]).add (.fvar condFv) #[] (.fvar condFv)
          let sp ← mkSimprocs #[(`reduceIte, false), (`reduceDIte, false)]
          match ← runSimpAt g thms sp #[fv] false (failIfUnchanged := true) with
          | none => replaceMainGoal []; return true
          | some (_, g2) =>
            replaceMainGoal [g2]
            let tyAfter ← withMainContext do
              let some d' := (← getLCtx).findFromUserName? hId.getId | return none
              return some (← instantiateMVars d'.type)
            return tyAfter != tyBefore
    if rwOk then madeProgress := true
    normMonadAtHyp hId
  return madeProgress

private def byCasesDirect (g : MVarId) (p : Expr) (hName : Name) :
    MetaM (List MVarId) := g.withContext do
  let (posSub, negSub) ←
    match ← synthInstance? (← mkAppM ``Decidable #[p]) with
    | some dec => g.byCasesDec p dec hName
    | none => g.byCases p hName
  return [posSub.mvarId, negSub.mvarId]

private def casesWithEqDirect (g : MVarId) (scrut : Expr) (eqName : Name) :
    MetaM (List MVarId) := do
  let (fvars, g1) ← g.generalize #[{ expr := scrut, hName? := some eqName }]
  if fvars.isEmpty then return [g1]
  let xFv := fvars[0]!
  let xTy ← g1.withContext do whnf (← xFv.getType)
  if xTy.isAppOfArity ``Decidable 1 then
    let p := xTy.getArg! 0
    let (reverted, g2) ← g1.revert #[xFv] true
    let (xFv', g3) ← g2.intro1
    let (fMVar, tMVar) ← g3.withContext do
      let tgt ← g3.getType
      let motive ← mkLambdaFVars #[mkFVar xFv'] tgt
      let u ← getLevel tgt
      let tag ← g3.getTag
      let hName ← mkFreshUserName `h
      let mkBranch (isT : Bool) : MetaM (Expr × MVarId) := do
        let ctor := if isT then ``Decidable.isTrue else ``Decidable.isFalse
        withLocalDeclD hName (if isT then p else mkNot p) fun h => do
          let val := mkApp2 (.const ctor []) p h
          let bGoal ← mkFreshExprSyntheticOpaqueMVar (motive.beta #[val])
            (tag ++ if isT then `isTrue else `isFalse)
          return (← mkLambdaFVars #[h] bGoal, bGoal.mvarId!)
      let (fFn, fMVar) ← mkBranch false
      let (tFn, tMVar) ← mkBranch true
      g3.assign (mkApp5 (.const ``Decidable.falseTrueCases [u]) p motive fFn tFn (mkFVar xFv'))
      return (fMVar, tMVar)
    let (_, fMVar'') ← (← fMVar.tryClear xFv').introNP (reverted.size - 1)
    let (_, tMVar'') ← (← tMVar.tryClear xFv').introNP (reverted.size - 1)
    return [fMVar'', tMVar'']
  return (← g1.cases xFv).toList.map (·.mvarId)

private def filterLiveBranches (newGoals : List MVarId) (hyps : Array (TSyntax `ident))
    (onBranch : TacticM Unit) : TacticM (List MVarId) := do
  let mut survivors : List MVarId := []
  for gSub in newGoals do
    setGoals [gSub]
    onBranch
    if !(← tryCloseBranchAtHyps hyps) then survivors := survivors ++ (← getGoals)
  return survivors

private partial def parseRCasesPat (stx : Syntax) : MetaM RCases.RCasesPatt := do
  let k := stx.getKind
  if k == ``Lean.Parser.Tactic.rcasesPatMed then
    let ps ← stx[0].getSepArgs.toList.mapM parseRCasesPat
    return match ps with | [p] => p | _ => .alts stx ps
  if k == ``Lean.Parser.Tactic.rcasesPatLo then
    let p ← parseRCasesPat stx[0]
    return if stx[1].isNone then p else .typed stx p ⟨stx[1][1]⟩
  if k == ``Lean.Parser.Tactic.rcasesPat.one then return .one stx[0] stx[0].getId
  if k == ``Lean.Parser.Tactic.rcasesPat.ignore then return .one stx `_
  if k == ``Lean.Parser.Tactic.rcasesPat.clear then return .clear stx
  if k == ``Lean.Parser.Tactic.rcasesPat.explicit then
    return .explicit stx (← parseRCasesPat stx[2])
  if k == ``Lean.Parser.Tactic.rcasesPat.tuple then
    return .tuple stx (← stx[1].getSepArgs.toList.mapM parseRCasesPat)
  if k == ``Lean.Parser.Tactic.rcasesPat.paren then
    return .paren stx (← parseRCasesPat stx[1])
  throwError "peel1: unsupported rcases pattern `{stx}`"

def peelStepAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let goal ← getMainGoal
  let mut found? : Option (TSyntax `ident × Lean.Expr × Bool) := none
  for hIdent in hyps do
    let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
      | continue
    let ty ← goal.withContext do instantiateMVars decl.type
    if let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty then
      found? := some (hIdent, scrut, isIte); break
  let some (_, scrut, isIte) := found? | return false
  let tailGoals := (← getGoals).tail!
  if isIte then
    let condName ← withMainContext do mkFreshUserName `hcond
    let condIdent := mkIdent condName
    let sSave ← saveState
    let newGoals ← byCasesDirect goal scrut condName
    if newGoals.length != 2 then restoreState sSave; return false
    let mut survivors : List MVarId := []
    let mut madeProgress := false
    for gSub in newGoals do
      setGoals [gSub]
      if ← applyIteSplitAtHyps condIdent hyps then madeProgress := true
      if !(← tryCloseBranchAtHyps hyps) then survivors := survivors ++ (← getGoals)
    if !madeProgress then restoreState sSave; return false
    setGoals (survivors ++ tailGoals); return true
  let isProdFVar ← goal.withContext do
    if !scrut.isFVar then return false
    let sTy ← whnf (← inferType scrut)
    return sTy.isAppOfArity ``Prod 2 || sTy.isAppOfArity ``PProd 2
  if isProdFVar then
    let survivors ← filterLiveBranches ((← goal.cases scrut.fvarId!).toList.map (·.mvarId)) hyps do
      for hId in hyps do normMonadAtHyp hId
      normMonadAtGoal
    setGoals (survivors ++ tailGoals); return true
  let eqName ← withMainContext do mkFreshUserName `hpeel
  let eqIdent := mkIdent eqName
  let survivors ← filterLiveBranches (← casesWithEqDirect goal scrut eqName) hyps do
    simplifyAtHyps eqIdent hyps
  setGoals (survivors ++ tailGoals); return true

def peelLoop (hyps : Array (TSyntax `ident)) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    let gs ← getGoals
    if gs.isEmpty then return ()
    let mut allSurvivors : List MVarId := []
    let mut anyProgress := false
    for g in gs do
      setGoals [g]
      if ← peelStepAtHyps hyps then anyProgress := true
      allSurvivors := allSurvivors ++ (← getGoals)
    setGoals allSurvivors
    if anyProgress then peelLoop hyps fuel

def peelOneNamed (hIdent : TSyntax `ident) (pat? : Option (TSyntax `rcasesPat))
    (hxIdent : TSyntax `ident) : TacticM Unit := do
  let goal ← getMainGoal
  let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
    | throwError "peel1: unknown hypothesis {hIdent}"
  let ty ← goal.withContext do instantiateMVars decl.type
  let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty
    | throwError "peel1: no stuck match/if found in {hIdent}"
  let tailGoals := (← getGoals).tail!
  if isIte then
    let isWildcard : Bool := match pat? with
      | none => true
      | some p => p.raw.getAtomVal == "_" || (p.raw.find? (·.getAtomVal == "_")).isSome
    if !isWildcard then
      throwError "peel1: use `peel1 {hIdent} => _ {hxIdent}` or `peel_det` for `if` splits"
    let survivors ← filterLiveBranches (← byCasesDirect goal scrut hxIdent.getId) #[hIdent] do
      let _ ← applyIteSplitAtHyps hxIdent #[hIdent]
    setGoals (survivors ++ tailGoals); return ()
  let (preIds, preNames) ← goal.withContext do
    return (← getLCtx).foldl (init := (#[], #[])) fun (ids, names) d =>
      (ids.push d.fvarId, names.push d.userName)
  let mut survivors : List MVarId := []
  for gSub in ← casesWithEqDirect goal scrut hxIdent.getId do
    setGoals [gSub]
    simplifyAtHyps hxIdent #[hIdent]
    if !(← tryCloseBranchAtHyps #[hIdent]) then
      if let some pat := pat? then
        let subg ← getMainGoal
        let postDecls ← subg.withContext do
          return (← getLCtx).foldl (init := #[]) fun acc d =>
            if !preIds.contains d.fvarId && !d.isImplementationDetail &&
                d.userName != hxIdent.getId && !preNames.contains d.userName then
              acc.push d
            else acc
        if postDecls.size == 1 then
          let newFVar := postDecls[0]!.fvarId
          if pat.raw.getKind == ``Lean.Parser.Tactic.rcasesPat.one then
            let id := pat.raw[0].getId
            if id != `_ then replaceMainGoal [← subg.rename newFVar id]
          else if pat.raw.getKind != ``Lean.Parser.Tactic.rcasesPat.ignore then
            let tmpName ← withMainContext do mkFreshUserName `peel_val
            let subg' ← subg.rename newFVar tmpName
            let parsedPat ← parseRCasesPat pat.raw
            let subgs ← subg'.withContext do
              RCases.rcases #[(none, mkIdent tmpName)] parsedPat subg'
            replaceMainGoal subgs
            normMonadAtHyp hIdent
      survivors := survivors ++ (← getGoals)
  setGoals (survivors ++ tailGoals)

@[tactic peelDetSyntax] def evalPeelDet : Tactic := fun stx =>
  peelLoop #[⟨stx[1]⟩] 48

@[tactic peelDetListSyntax] def evalPeelDetList : Tactic := fun stx =>
  peelLoop (stx[2].getSepArgs.map (⟨·⟩)) 48

@[tactic peel1Syntax] def evalPeel1 : Tactic := fun stx =>
  peelOneNamed ⟨stx[1]⟩ (some ⟨stx[3]⟩) ⟨stx[4]⟩

@[tactic peel1ShortSyntax] def evalPeel1Short : Tactic := fun stx => do
  let hx ← withMainContext do mkFreshUserName `hpeel
  peelOneNamed ⟨stx[1]⟩ none (mkIdent hx)

end PeelTacticImpl

end

end LeanQbe.T
