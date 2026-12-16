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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T

public section

syntax (name := peelDetSyntax) "peel_det" ppSpace ident : tactic
syntax (name := peelDetListSyntax) "peel_det" "[" sepBy1(ident, ",") "]" : tactic
syntax (name := peel1Syntax) "peel1" ident " => " rcasesPat ident : tactic
syntax (name := peel1ShortSyntax) "peel1" ppSpace ident : tactic

end

meta section

namespace PeelTacticImpl

open Lean Meta Elab Tactic

private structure PEnv where
  tacCtx : Tactic.Context
  tacSt  : IO.Ref Tactic.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev PeelM := ReaderT PEnv BaseIO

private structure PSaved where
  core  : Core.State
  metaS : Meta.State
  termS : Elab.Term.State
  tacS  : Tactic.State

@[noinline, nospecialize] private def withMVarCtx {α : Type} (g : MVarId) (k : MetaM α) :
    MetaM α := g.withContext k

@[noinline] private def withPEnv {α : Type} (k : PeelM α) : TacticM α :=
  fun tacCtx tacSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { tacCtx, tacSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] private def catchMetaP {α : Type} (d : α) (k : MetaM α) :
    PeelM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] private def catchTacP {α : Type} (d : α) (k : TacticM α) :
    PeelM α := fun e => do
  if (← e.errRef.get).isSome then return d
  match ← (k e.tacCtx e.tacSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
  | Except.ok v => return v
  | Except.error ex => e.errRef.set (some ex); return d

@[noinline] private def saveP : PeelM PSaved := fun e => do
  return {
    core := ← e.cSt.get
    metaS := ← e.mSt.get
    termS := ← e.tSt.get
    tacS := ← e.tacSt.get
  }

@[noinline] private def restoreP (s : PSaved) : PeelM Unit := fun e => do
  e.cSt.set s.core
  e.mSt.set s.metaS
  e.tSt.set s.termS
  e.tacSt.set s.tacS

@[noinline] private def getGoalsP : PeelM (List MVarId) := fun e =>
  return (← e.tacSt.get).goals

@[noinline] private def setGoalsP (gs : List MVarId) : PeelM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.tacSt.modify fun s => { s with goals := gs }

@[noinline] private def replaceMainGoalP (gs : List MVarId) : PeelM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.tacSt.modify fun s => match s.goals with
      | _ :: rest => { s with goals := gs ++ rest }
      | [] => { s with goals := gs }

@[noinline] private def getMainGoalP? : PeelM (Option MVarId) := fun e =>
  return (← e.tacSt.get).goals.head?

@[noinline] private def failP (md : MessageData) : PeelM Unit := fun e => do
  if (← e.errRef.get).isNone then
    e.errRef.set (some (.error e.cCtx.ref md))

@[noinline] private def failMeta {α : Type} (md : MessageData) : MetaM α := do
  throw (.error (← getRef) md)

@[noinline] private def instMeta (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (g : MVarId) (v : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline, nospecialize] private def tryCloseWithP (act : PeelM Bool) : PeelM Bool := fun ev => do
  if (← ev.errRef.get).isSome then return false
  let s ← saveP ev
  let ok ← act ev
  let err ← ev.errRef.get
  if err.isNone && ok then return true
  ev.errRef.set none
  restoreP s ev
  return false

private def isPeelableTypeGo (ty : Lean.Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isAppOfArity ``Option 1 ||
    ty.isConstOf ``Bool ||
    ty.isAppOfArity ``Decidable 1 ||
    ty.isAppOfArity `LeanQbe.T.InterpResult 1 ||
    ty.isAppOfArity ``Except 2 ||
    ty.isAppOfArity ``Sum 2

private def staticBoolEqGo (c : Lean.Expr) : MetaM (Option Bool) := do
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

private def isHeadCtorGo (e : Lean.Expr) : MetaM Bool := do
  let e ← whnfCore e
  let env ← getEnv
  match e.getAppFn with
  | .const c _ =>
    return c == ``Decidable.isTrue || c == ``Decidable.isFalse || env.isConstructor c
  | _ => return false

private def findFirstExprArr {α : Type} (f : Lean.Expr → MetaM (Option α)) (xs : Array Lean.Expr) :
    Nat → Nat → MetaM (Option α)
  | 0, _ => pure none
  | rem + 1, i => do
    let a := xs[i]!
    if !a.hasLooseBVars then
      if let some r ← f a then return some r
    findFirstExprArr f xs rem (i + 1)

private def findDeepDiscrGo : Nat → Lean.Expr → MetaM (Option Lean.Expr)
  | 0, _ => pure none
  | fuel + 1, e => do
    let x := e.consumeMData
    if x.isAppOfArity ``ite 5 then
      let c := x.getArg! 1
      if !c.hasLooseBVars then
        if let some b ← staticBoolEqGo c then
          return ← findDeepDiscrGo fuel (x.getArg! (if b then 3 else 4))
    let e ← whnfCore x
    if e.hasLooseBVars then return none
    if !(← isHeadCtorGo e) then
      if ← isPeelableTypeGo (← inferType e) then return some e
      return none
    let args := e.getAppArgs
    findFirstExprArr (findDeepDiscrGo fuel) args args.size 0

private def scrutArgSpec? (fn : Name) (n : Nat) : Option (Nat × Bool) :=
  match n with
  | 3 => if fn == ``Bool.casesOn then some (2, false) else none
  | 4 =>
    if fn == ``Option.bind then some (2, false)
    else if fn == ``Option.map || fn == ``Decidable.casesOn || fn == ``Bool.rec then
      some (3, false)
    else none
  | 5 =>
    if fn == ``Except.bind || fn == ``Prod.casesOn then some (3, false)
    else if fn == ``Except.map || fn == ``Option.casesOn || fn == ``Option.rec ||
        fn == `LeanQbe.T.InterpResult.casesOn || fn == ``Prod.rec then
      some (4, false)
    else none
  | 6 =>
    if fn == ``Bind.bind || fn == ``bind then some (4, true)
    else if fn == ``Functor.map then some (5, true)
    else if fn == ``Except.casesOn || fn == ``Sum.casesOn then some (3, false)
    else if fn == ``Except.rec then some (5, false)
    else none
  | _ => none

private def checkMatcherDiscr (stepRec : Lean.Expr → MetaM (Option (Lean.Expr × Bool)))
    (d : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  if let some r ← stepRec d then return some r
  if let some s ← findDeepDiscrGo 65536 d then return some (s, false)
  let d' ← whnfCore d
  if !(← isHeadCtorGo d') then
    let dTy ← whnf (← inferType d')
    if dTy.isAppOfArity ``Prod 2 || dTy.isAppOfArity ``PProd 2 then
      return some (d, false)
  return none

private def matcherDiscrs? (env : Environment) (e : Lean.Expr) : Option (Array Lean.Expr) :=
  if !e.isApp then none
  else match e.getAppFn with
  | .const declName _ =>
    match getMatcherInfoCore? env declName with
    | some info =>
      let args := e.getAppArgs
      if args.size < info.arity then none
      else some (args.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs))
    | none => none
  | _ => none

private def findStuckScrutGo : Nat → Lean.Expr → MetaM (Option (Lean.Expr × Bool))
  | 0, _ => pure none
  | fuel + 1, e => do
    let x := e.consumeMData.headBeta
    if x.hasLooseBVars then return none
    if let some discrs := matcherDiscrs? (← getEnv) x then
      if let some r ← findFirstExprArr (checkMatcherDiscr (findStuckScrutGo fuel))
          discrs discrs.size 0 then
        return some r
      let x' ← whnfCore x
      if x' != x then return ← findStuckScrutGo fuel x'
    if x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 then
      let c := x.getArg! 1
      if !c.hasLooseBVars then
        if let some b ← staticBoolEqGo c then
          if x.isAppOfArity ``ite 5 then
            let br := x.getArg! (if b then 3 else 4)
            if let some r ← findStuckScrutGo fuel br then return some r
            if let some s ← findDeepDiscrGo 65536 br then return some (s, false)
          return none
        if !(← isHeadCtorGo c) then return some (c, true)
    if x.isAppOfArity ``cond 4 then
      let c := x.getArg! 1
      if !c.hasLooseBVars && !(← isHeadCtorGo c) then return some (c, false)
    if x.isAppOfArity ``Option.guard 3 then
      let pa := mkApp (x.getArg! 1) (x.getArg! 2)
      if !pa.hasLooseBVars && !(← isHeadCtorGo pa) then return some (pa, false)
    if let some fn := x.getAppFn.constName? then
      if let some (argIdx, needPeel) := scrutArgSpec? fn x.getAppNumArgs then
        let s := x.getArg! argIdx
        if !s.hasLooseBVars then
          if let some r ← findStuckScrutGo fuel s then return some r
          if !(← isHeadCtorGo s) && (!needPeel || (← isPeelableTypeGo (← inferType s))) then
            return some (s, false)
    match x with
    | .app f a =>
      if let some r ← findStuckScrutGo fuel f then return some r
      findStuckScrutGo fuel a
    | .letE _ _ v b _ =>
      if let some r ← findStuckScrutGo fuel v then return some r
      findStuckScrutGo fuel (b.instantiate1 v)
    | .proj _ _ s => findStuckScrutGo fuel s
    | _ => return none

private def closeBranchThmNames : List Name := [
  `Option.some.injEq, `Except.ok.injEq, `Bool.and_false, `Bool.false_and,
  `Bool.and_true, `Bool.true_and, `Bool.or_false, `Bool.false_or,
  `Bool.or_true, `Bool.true_or, `Bool.not_true, `Bool.not_false,
  `Bool.true_eq_false, `Bool.false_eq_true
]

private def monadUnfoldNames : List Name := [
  ``bind, ``Bind.bind, ``Monad.toBind, ``pure, ``Pure.pure, ``Functor.map,
  ``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe,
  ``Option.bind, ``Option.map, ``Option.guard, ``Except.bind, ``Except.map, ``Except.pure
]

private def addSimpConstsList (env : Environment) (checkEnv : Bool) :
    List Name → SimpTheorems → MetaM SimpTheorems
  | [], thms => pure thms
  | n :: ns, thms => do
    let thms' ← if !checkEnv || env.contains n then thms.addConst n else pure thms
    addSimpConstsList env checkEnv ns thms'

private def mkSimpThms (names : List Name) : MetaM SimpTheorems := do
  let env ← getEnv
  let thms ← addSimpConstsList env false simpOnlyBuiltins ({} : SimpTheorems)
  addSimpConstsList env true names thms

private def mkUnfoldThmsList : List Name → SimpTheorems → SimpTheorems
  | [], thms => thms
  | n :: ns, thms => mkUnfoldThmsList ns (thms.addSimpEntry (.toUnfold n))

private def mkUnfoldThms (names : List Name) : SimpTheorems :=
  mkUnfoldThmsList names ({} : SimpTheorems)

private def addSimprocsList : List (Name × Bool) → Simp.Simprocs → MetaM Simp.Simprocs
  | [], sp => pure sp
  | (n, post) :: rest, sp => do
    let sp' ← sp.add n (post := post)
    addSimprocsList rest sp'

private def mkSimprocs (entries : List (Name × Bool)) : MetaM Simp.SimprocsArray := do
  return #[← addSimprocsList entries {}]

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
  withMVarCtx g do return ((← getLCtx).findFromUserName? nm).map LocalDecl.fvarId

private def tryAssignExact (g : MVarId) (pf : Expr) : MetaM Bool := do
  if ← isDefEq (← inferType pf) (← g.getType) then
    assignMV g pf; return true
  return false

private def tryCloseHypElim (g : MVarId) (fv : FVarId) : MetaM Bool := withMVarCtx g do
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

private def tryCloseBranchOne (hasWp : Bool) (hIdent : TSyntax `ident) : PeelM Bool :=
  tryCloseWithP do
    let some g ← getMainGoalP? | return false
    if ← tryCloseWithP (do catchMetaP () g.contradiction; replaceMainGoalP []; return true) then
      return true
    if let some fv ← catchMetaP none (findFVar? g hIdent.getId) then
      if ← tryCloseWithP (do
          let g1? ← if hasWp then
              catchMetaP (some g) (runDsimpAt g (mkUnfoldThms [`LeanQbe.T.wp]) #[fv] false)
            else pure (some g)
          match g1? with
          | none => replaceMainGoalP []; return true
          | some g1 =>
            if (← catchMetaP #[] (g1.cases fv)).isEmpty then replaceMainGoalP []; return true
            return false) then return true
      if ← tryCloseWithP (do
          let thms ← catchMetaP {} (mkSimpThms closeBranchThmNames)
          let sp ← catchMetaP #[] (mkSimprocs [(`reduceCtorEq, true)])
          match ← catchMetaP none (runSimpAt g thms sp #[fv] false (failIfUnchanged := true)) with
          | none => replaceMainGoalP []; return true
          | some (_, g') => catchMetaP () g'.contradiction; replaceMainGoalP []; return true) then
        return true
      if ← tryCloseWithP (do
          if ← catchMetaP false (tryCloseHypElim g fv) then replaceMainGoalP []; return true
          return false) then return true
    tryCloseWithP (do catchMetaP () g.refl; replaceMainGoalP []; return true)

private def tryCloseBranchLoop (hasWp : Bool) (hyps : Array (TSyntax `ident)) :
    Nat → Nat → PeelM Bool
  | 0, _ => pure false
  | rem + 1, i => do
    if ← tryCloseBranchOne hasWp hyps[i]! then return true
    tryCloseBranchLoop hasWp hyps rem (i + 1)

private def tryCloseBranchAtHypsP (hyps : Array (TSyntax `ident)) : PeelM Bool := fun ev => do
  if (← getGoalsP ev).isEmpty then return true
  let hasWp := (← ev.cSt.get).env.contains `LeanQbe.T.wp
  tryCloseBranchLoop hasWp hyps hyps.size 0 ev

private def normMonadCoreP (fvarName? : Option Name) (simplifyTarget : Bool) : PeelM Unit := do
  let some g0 ← getMainGoalP? | return ()
  let _ ← tryCloseWithP do
    let fvs : Array FVarId ← match fvarName? with
      | none => pure #[]
      | some nm =>
        let some fv ← catchMetaP none (findFVar? g0 nm) | return true
        pure #[fv]
    let g1 ← match ← catchMetaP none
        (runDsimpAt g0 (mkUnfoldThms monadUnfoldNames) fvs simplifyTarget) with
      | none => replaceMainGoalP []; return true
      | some g1 => pure g1
    match ← catchMetaP none (runDsimpAt g1 {} fvs simplifyTarget) with
    | none => replaceMainGoalP []; return true
    | some g2 => replaceMainGoalP [g2]; return true

private def tryRwAtHypP (eqExpr : Expr) (hypName : Name) : PeelM Bool := do
  if (← getGoalsP).isEmpty then return false
  tryCloseWithP do
    let some g ← getMainGoalP? | return false
    let some g' ← catchMetaP none (withMVarCtx g do
      let some decl := (← getLCtx).findFromUserName? hypName | return none
      let r ← g.rewrite (← instMeta decl.type) eqExpr
      if !r.mvarIds.isEmpty then return none
      return some (← g.replaceLocalDecl decl.fvarId r.eNew r.eqProof).mvarId)
      | return false
    replaceMainGoalP [g']
    return true

private def tryRwAtGoalP (eqExpr : Expr) : PeelM Unit := do
  if (← getGoalsP).isEmpty then return ()
  let _ ← tryCloseWithP do
    let some g ← getMainGoalP? | return false
    let some r ← catchMetaP none (withMVarCtx g do return some (← g.rewrite (← g.getType) eqExpr))
      | return false
    if !r.mvarIds.isEmpty then return false
    let g' ← catchMetaP g (g.replaceTargetEq r.eNew r.eqProof)
    if ← tryCloseWithP (do catchMetaP () g'.refl; replaceMainGoalP []; return true) then
      return true
    replaceMainGoalP [g']
    return true

private def simplifyHypsLoop (eqNm : Name) (hyps : Array (TSyntax `ident)) :
    Nat → Nat → PeelM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    if (← getGoalsP).isEmpty then return ()
    let hNm := hyps[i]!.getId
    normMonadCoreP (some hNm) false
    let some g ← getMainGoalP? | return ()
    if let some fv ← catchMetaP none (findFVar? g eqNm) then
      let _ ← tryRwAtHypP (.fvar fv) hNm
    normMonadCoreP (some hNm) false
    simplifyHypsLoop eqNm hyps rem (i + 1)

private def simplifyAtHypsP (eqIdent : TSyntax `ident) (hyps : Array (TSyntax `ident)) :
    PeelM Unit := do
  simplifyHypsLoop eqIdent.getId hyps hyps.size 0
  if (← getGoalsP).isEmpty then return ()
  normMonadCoreP none true
  let some g ← getMainGoalP? | return ()
  if let some fv ← catchMetaP none (findFVar? g eqIdent.getId) then
    tryRwAtGoalP (.fvar fv)
  normMonadCoreP none true

private def mkIteRewriteProof (thm : Name) (condExpr : Expr) : MetaM Expr := do
  let isRight := thm == ``ite_eq_right || thm == ``dite_eq_right
  let condTy ← instMeta (← inferType condExpr)
  let c ← if !isRight then pure condTy else
    match condTy.not? with
    | some inner => pure inner
    | none => match ← whnf condTy with
      | .forallE _ dom body _ =>
        if body.isConstOf ``False then pure dom
        else failMeta (MessageData.ofFormat "not a negation")
      | _ => failMeta (MessageData.ofFormat "not a negation")
  let u ← mkFreshLevelMVar
  withLocalDecl `h .implicit (← mkAppM ``Decidable #[c]) fun hDec => do
    mkLambdaFVars #[hDec] (mkApp3 (.const thm [u]) c hDec condExpr)

private def tryIteThmsLoop (condFv : FVarId) (hNm : Name) : List Name → PeelM Bool
  | [] => pure false
  | thm :: rest => do
    let ok ← tryCloseWithP do
      let some g ← getMainGoalP? | return false
      let pf ← catchMetaP default (withMVarCtx g (mkIteRewriteProof thm (.fvar condFv)))
      tryRwAtHypP pf hNm
    if ok then return true
    tryIteThmsLoop condFv hNm rest

private def getHypTypeOpt (g : MVarId) (hNm : Name) : MetaM (Option Expr) := withMVarCtx g do
  let some d := (← getLCtx).findFromUserName? hNm | return none
  return some (← instMeta d.type)

private def applyIteSplitOne (condNm : Name) (hNm : Name) : PeelM Bool := do
  normMonadCoreP (some hNm) false
  let some g ← getMainGoalP? | return true
  let tyBefore ← catchMetaP none (getHypTypeOpt g hNm)
  let rwOk ← match ← catchMetaP none (findFVar? g condNm) with
    | none => pure false
    | some condFv =>
      let ok1 ← tryIteThmsLoop condFv hNm
        [``ite_eq_left, ``ite_eq_right, ``dite_eq_left, ``dite_eq_right]
      if ok1 then pure true
      else tryCloseWithP do
        let some g0 ← getMainGoalP? | return false
        let some fv ← catchMetaP none (findFVar? g0 hNm) | return false
        let g1 ← match ← catchMetaP none (runDsimpAt g0 {} #[fv] false) with
          | none => replaceMainGoalP []; return true
          | some g1 => pure g1
        let thms ← catchMetaP {} (withMVarCtx g1 do
          (← mkSimpThms []).add (.fvar condFv) #[] (.fvar condFv))
        let sp ← catchMetaP #[] (mkSimprocs [(`reduceIte, false), (`reduceDIte, false)])
        match ← catchMetaP none (runSimpAt g1 thms sp #[fv] false (failIfUnchanged := true)) with
        | none => replaceMainGoalP []; return true
        | some (_, g2) =>
          replaceMainGoalP [g2]
          let tyAfter ← catchMetaP none (getHypTypeOpt g2 hNm)
          return tyAfter != tyBefore
  normMonadCoreP (some hNm) false
  return rwOk

private def applyIteSplitLoop (condNm : Name) (hyps : Array (TSyntax `ident)) :
    Nat → Nat → Bool → PeelM Bool
  | 0, _, prog => pure prog
  | rem + 1, i, prog => do
    if (← getGoalsP).isEmpty then return prog
    let ok ← applyIteSplitOne condNm hyps[i]!.getId
    applyIteSplitLoop condNm hyps rem (i + 1) (prog || ok)

private def byCasesDirect (g : MVarId) (p : Expr) (hName : Name) :
    MetaM (List MVarId) := withMVarCtx g do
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
  let xTy ← withMVarCtx g1 do whnf (← xFv.getType)
  if xTy.isAppOfArity ``Decidable 1 then
    let p := xTy.getArg! 0
    let (reverted, g2) ← g1.revert #[xFv] true
    let (xFv', g3) ← g2.intro1
    let (fMVar, tMVar) ← withMVarCtx g3 do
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
      assignMV g3 (mkApp5 (.const ``Decidable.falseTrueCases [u]) p motive fFn tFn (mkFVar xFv'))
      return (fMVar, tMVar)
    let (_, fMVar'') ← (← fMVar.tryClear xFv').introNP (reverted.size - 1)
    let (_, tMVar'') ← (← tMVar.tryClear xFv').introNP (reverted.size - 1)
    return [fMVar'', tMVar'']
  return (← g1.cases xFv).toList.map (·.mvarId)

private def filterLiveBranchesLoop (hyps : Array (TSyntax `ident)) (onBranch : PeelM Unit) :
    List MVarId → Array MVarId → PeelM (List MVarId)
  | [], acc => pure acc.toList
  | gSub :: rest, acc => do
    setGoalsP [gSub]
    onBranch
    let acc' ← if !(← tryCloseBranchAtHypsP hyps) then
      pure (acc ++ (← getGoalsP).toArray)
    else pure acc
    filterLiveBranchesLoop hyps onBranch rest acc'

private def mapSyntaxToRCases (f : Syntax → MetaM RCases.RCasesPatt) (xs : Array Syntax) :
    Nat → Nat → Array RCases.RCasesPatt → MetaM (List RCases.RCasesPatt)
  | 0, _, acc => pure acc.toList
  | rem + 1, i, acc => do
    let p ← f xs[i]!
    mapSyntaxToRCases f xs rem (i + 1) (acc.push p)

private def rcasesPatNs : Name := `Lean.Parser.Tactic.rcasesPat

private def parseRCasesPatGo : Nat → Syntax → MetaM RCases.RCasesPatt
  | 0, stx =>
    failMeta (MessageData.ofFormat "peel1: unsupported rcases pattern `" ++
      MessageData.ofSyntax stx ++ MessageData.ofFormat "`")
  | fuel + 1, stx => do
    let k := stx.getKind
    if k == ``Lean.Parser.Tactic.rcasesPatMed then
      let xs := stx[0].getSepArgs
      let ps ← mapSyntaxToRCases (parseRCasesPatGo fuel) xs xs.size 0 #[]
      return match ps with | [p] => p | _ => .alts stx ps
    else if k == ``Lean.Parser.Tactic.rcasesPatLo then
      let p ← parseRCasesPatGo fuel stx[0]
      return if stx[1].isNone then p else .typed stx p ⟨stx[1][1]⟩
    else match k with
      | .str p s =>
        if p == rcasesPatNs then
          match s with
          | "one" => return .one stx[0] stx[0].getId
          | "ignore" => return .one stx `_
          | "clear" => return .clear stx
          | "explicit" => return .explicit stx (← parseRCasesPatGo fuel stx[2])
          | "tuple" =>
            let xs := stx[1].getSepArgs
            return .tuple stx (← mapSyntaxToRCases (parseRCasesPatGo fuel) xs xs.size 0 #[])
          | "paren" => return .paren stx (← parseRCasesPatGo fuel stx[1])
          | _ => failMeta (MessageData.ofFormat "peel1: unsupported rcases pattern `" ++
              MessageData.ofSyntax stx ++ MessageData.ofFormat "`")
        else failMeta (MessageData.ofFormat "peel1: unsupported rcases pattern `" ++
          MessageData.ofSyntax stx ++ MessageData.ofFormat "`")
      | _ =>
        failMeta (MessageData.ofFormat "peel1: unsupported rcases pattern `" ++
          MessageData.ofSyntax stx ++ MessageData.ofFormat "`")

private def findScrutInHyps (goal : MVarId) (hyps : Array (TSyntax `ident)) :
    Nat → Nat → MetaM (Option (Lean.Expr × Bool))
  | 0, _ => pure none
  | rem + 1, i => do
    let res? ← withMVarCtx goal do
      let some decl := (← getLCtx).findFromUserName? hyps[i]!.getId | return none
      let ty ← instMeta decl.type
      findStuckScrutGo 65536 ty
    match res? with
    | some r => pure (some r)
    | none => findScrutInHyps goal hyps rem (i + 1)

private def runIteBranchesLoop (condNm : Name) (hyps : Array (TSyntax `ident)) :
    List MVarId → Array MVarId → Bool → PeelM (List MVarId × Bool)
  | [], acc, prog => pure (acc.toList, prog)
  | gSub :: rest, acc, prog => do
    setGoalsP [gSub]
    let ok ← applyIteSplitLoop condNm hyps hyps.size 0 false
    let acc' ← if !(← tryCloseBranchAtHypsP hyps) then
      pure (acc ++ (← getGoalsP).toArray)
    else pure acc
    runIteBranchesLoop condNm hyps rest acc' (prog || ok)

private def normHypsLoop (hyps : Array (TSyntax `ident)) : Nat → Nat → PeelM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    normMonadCoreP (some hyps[i]!.getId) false
    normHypsLoop hyps rem (i + 1)

private def peelStepAtHypsP (hyps : Array (TSyntax `ident)) : PeelM Bool := do
  let gs ← getGoalsP
  let goal :: tailGoals := gs | return false
  let some (scrut, isIte) ← catchMetaP none (findScrutInHyps goal hyps hyps.size 0)
    | return false
  if isIte then
    let condName ← catchMetaP `hcond (withMVarCtx goal (mkFreshUserName `hcond))
    let sSave ← saveP
    let newGoals ← catchMetaP [] (byCasesDirect goal scrut condName)
    if newGoals.length != 2 then restoreP sSave; return false
    let (survivors, madeProgress) ← runIteBranchesLoop condName hyps newGoals #[] false
    if !madeProgress then restoreP sSave; return false
    setGoalsP (survivors ++ tailGoals); return true
  let isProdFVar ← catchMetaP false (withMVarCtx goal do
    if !scrut.isFVar then return false
    let sTy ← whnf (← inferType scrut)
    return sTy.isAppOfArity ``Prod 2 || sTy.isAppOfArity ``PProd 2)
  if isProdFVar then
    let caseGs ← catchMetaP [] (do return (← goal.cases scrut.fvarId!).toList.map (·.mvarId))
    let survivors ← filterLiveBranchesLoop hyps (do
      normHypsLoop hyps hyps.size 0
      normMonadCoreP none true) caseGs #[]
    setGoalsP (survivors ++ tailGoals); return true
  let eqName ← catchMetaP `hpeel (withMVarCtx goal (mkFreshUserName `hpeel))
  let eqIdent := mkIdent eqName
  let eqGs ← catchMetaP [] (casesWithEqDirect goal scrut eqName)
  let survivors ← filterLiveBranchesLoop hyps (simplifyAtHypsP eqIdent hyps) eqGs #[]
  setGoalsP (survivors ++ tailGoals); return true

private def peelGoalsPass (hyps : Array (TSyntax `ident)) :
    List MVarId → Array MVarId → Bool → PeelM (List MVarId × Bool)
  | [], acc, prog => pure (acc.toList, prog)
  | g :: rest, acc, prog => do
    setGoalsP [g]
    let ok ← peelStepAtHypsP hyps
    let cur ← getGoalsP
    peelGoalsPass hyps rest (acc ++ cur.toArray) (prog || ok)

private def peelLoopP (hyps : Array (TSyntax `ident)) : Nat → PeelM Unit
  | 0 => pure ()
  | fuel + 1 => do
    let gs ← getGoalsP
    if gs.isEmpty then return ()
    let (allSurvivors, anyProgress) ← peelGoalsPass hyps gs #[] false
    setGoalsP allSurvivors
    if anyProgress then peelLoopP hyps fuel

private def bindPeelOnePat (hIdent hxIdent : TSyntax `ident) (pat : TSyntax `rcasesPat)
    (preIds : Array FVarId) (preNames : Array Name) : PeelM Unit := do
  let some subg ← getMainGoalP? | return ()
  let postDecls ← catchMetaP #[] (withMVarCtx subg do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if !preIds.contains d.fvarId && !d.isImplementationDetail &&
          d.userName != hxIdent.getId && !preNames.contains d.userName then
        acc.push d
      else acc)
  if postDecls.size == 1 then
    let newFVar := postDecls[0]!.fvarId
    if pat.raw.getKind == ``Lean.Parser.Tactic.rcasesPat.one then
      let id := pat.raw[0].getId
      if id != `_ then
        let renamed ← catchMetaP subg (subg.rename newFVar id)
        replaceMainGoalP [renamed]
    else if pat.raw.getKind != ``Lean.Parser.Tactic.rcasesPat.ignore then
      let tmpName ← catchMetaP `peel_val (withMVarCtx subg (mkFreshUserName `peel_val))
      let subg' ← catchMetaP subg (subg.rename newFVar tmpName)
      let parsedPat ← catchMetaP (.one pat.raw `_) (parseRCasesPatGo 65536 pat.raw)
      let subgs ← catchTacP [subg'] (subg'.withContext do
        RCases.rcases #[(none, mkIdent tmpName)] parsedPat subg')
      replaceMainGoalP subgs
      normMonadCoreP (some hIdent.getId) false

private def peelOneBranchesLoop (hIdent hxIdent : TSyntax `ident)
    (pat? : Option (TSyntax `rcasesPat)) (preIds : Array FVarId) (preNames : Array Name) :
    List MVarId → Array MVarId → PeelM (List MVarId)
  | [], acc => pure acc.toList
  | gSub :: rest, acc => do
    setGoalsP [gSub]
    simplifyAtHypsP hxIdent #[hIdent]
    let acc' ← if !(← tryCloseBranchAtHypsP #[hIdent]) then
      if let some pat := pat? then
        bindPeelOnePat hIdent hxIdent pat preIds preNames
      pure (acc ++ (← getGoalsP).toArray)
    else pure acc
    peelOneBranchesLoop hIdent hxIdent pat? preIds preNames rest acc'

private def peelOneNamedP (hIdent : TSyntax `ident) (pat? : Option (TSyntax `rcasesPat))
    (hxIdent : TSyntax `ident) : PeelM Unit := do
  let gs ← getGoalsP
  let goal :: tailGoals := gs | return ()
  let decl? ← catchMetaP none (withMVarCtx goal do
    return (← getLCtx).findFromUserName? hIdent.getId)
  let some decl := decl? | do
    failP (MessageData.ofFormat "peel1: unknown hypothesis " ++ MessageData.ofSyntax hIdent)
    return ()
  let scrut? ← catchMetaP none (withMVarCtx goal do
    findStuckScrutGo 65536 (← instMeta decl.type))
  let some (scrut, isIte) := scrut? | do
    failP (MessageData.ofFormat "peel1: no stuck match/if found in " ++ MessageData.ofSyntax hIdent)
    return ()
  if isIte then
    let isWildcard : Bool := match pat? with
      | none => true
      | some p => p.raw.getAtomVal == "_" || (p.raw.find? (·.getAtomVal == "_")).isSome
    if !isWildcard then
      failP (MessageData.ofFormat "peel1: use `peel1 " ++ MessageData.ofSyntax hIdent ++
        MessageData.ofFormat " => _ " ++ MessageData.ofSyntax hxIdent ++
        MessageData.ofFormat "` or `peel_det` for `if` splits")
      return ()
    let bcGs ← catchMetaP [] (byCasesDirect goal scrut hxIdent.getId)
    let survivors ← filterLiveBranchesLoop #[hIdent]
      (do let _ ← applyIteSplitLoop hxIdent.getId #[hIdent] 1 0 false) bcGs #[]
    setGoalsP (survivors ++ tailGoals); return ()
  let (preIds, preNames) ← catchMetaP (#[], #[]) (withMVarCtx goal do
    return (← getLCtx).foldl (init := (#[], #[])) fun (ids, names) d =>
      (ids.push d.fvarId, names.push d.userName))
  let eqGs ← catchMetaP [] (casesWithEqDirect goal scrut hxIdent.getId)
  let survivors ← peelOneBranchesLoop hIdent hxIdent pat? preIds preNames eqGs #[]
  setGoalsP (survivors ++ tailGoals)

end PeelTacticImpl

end

public meta section

namespace PeelTacticImpl

open Lean Meta Elab Tactic

def isPeelableType (ty : Lean.Expr) : MetaM Bool := isPeelableTypeGo ty

def staticBoolEq? (c : Lean.Expr) : MetaM (Option Bool) := staticBoolEqGo c

def isHeadCtor (e : Lean.Expr) : MetaM Bool := isHeadCtorGo e

def findDeepDiscr? (e : Lean.Expr) : MetaM (Option Lean.Expr) := findDeepDiscrGo 65536 e

def findStuckScrut? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := findStuckScrutGo 65536 e

def tryCloseBranchAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool :=
  withPEnv (tryCloseBranchAtHypsP hyps)

def simplifyAtHyps (eqIdent : TSyntax `ident) (hyps : Array (TSyntax `ident)) : TacticM Unit :=
  withPEnv (simplifyAtHypsP eqIdent hyps)

def peelStepAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool :=
  withPEnv (peelStepAtHypsP hyps)

def peelLoop (hyps : Array (TSyntax `ident)) (fuel : Nat) : TacticM Unit :=
  withPEnv (peelLoopP hyps fuel)

def peelOneNamed (hIdent : TSyntax `ident) (pat? : Option (TSyntax `rcasesPat))
    (hxIdent : TSyntax `ident) : TacticM Unit :=
  withPEnv (peelOneNamedP hIdent pat? hxIdent)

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
