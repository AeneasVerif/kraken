/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.PrettyPrinter

/-!
# Pure Monadic & Conditional Peeling Tactics (`PeelTactics`)

Dependency-free (`Lean.Elab.Tactic` / `Lean.Meta` / `Lean.PrettyPrinter` only — zero `FlatInterp`,
`Kraken`, or `Mem` imports) peeling tactics extracted and generalized from `Det/DetTactics`:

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

partial def findStuckScrut? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let x := e.consumeMData.headBeta
  if x.hasLooseBVars then return none
  if let some ma ← matchMatcherApp? x then
    for d in ma.discrs do
      if !d.hasLooseBVars then
        if let some r ← findStuckScrut? d then
          return r
        if let some s ← findDeepDiscr? d then
          return some (s, false)
        let d' ← whnfCore d
        if !(← isHeadCtor d') then
          let dTy ← whnf (← inferType d')
          if dTy.isAppOfArity ``Prod 2 || dTy.isAppOfArity ``PProd 2 then
            return some (d, false)
    let x' ← whnfCore x
    if x' != x then
      return (← findStuckScrut? x')
  if x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars then
      if let some b ← staticBoolEq? c then
        if x.isAppOfArity ``ite 5 then
          let br := x.getArg! (if b then 3 else 4)
          if let some r ← findStuckScrut? br then return r
          if let some s ← findDeepDiscr? br then return some (s, false)
        return none
      if !(← isHeadCtor c) then
        return some (c, true)
  if x.isAppOfArity ``cond 4 then
    let c := x.getArg! 1
    if !c.hasLooseBVars && !(← isHeadCtor c) then
      return some (c, false)
  if x.isAppOfArity ``Option.bind 4 then
    let s := x.getArg! 2
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Except.bind 5 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Bind.bind 6 || x.isAppOfArity ``bind 6 then
    let s := x.getArg! 4
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) && (← isPeelableType (← inferType s)) then
        return some (s, false)
  if x.isAppOfArity ``Option.map 4 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Except.map 5 then
    let s := x.getArg! 4
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Functor.map 6 then
    let s := x.getArg! 5
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) && (← isPeelableType (← inferType s)) then
        return some (s, false)
  if x.isAppOfArity ``Option.guard 3 then
    let p := x.getArg! 1
    let a := x.getArg! 2
    let pa := mkApp p a
    if !pa.hasLooseBVars && !(← isHeadCtor pa) then
      return some (pa, false)
  if x.isAppOfArity ``Option.casesOn 5 || x.isAppOfArity ``Option.rec 5 ||
      x.isAppOfArity `LeanQbe.T.InterpResult.casesOn 5 then
    let s := x.getArg! 4
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Except.casesOn 6 || x.isAppOfArity ``Sum.casesOn 6 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Except.rec 6 then
    let s := x.getArg! 5
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Bool.casesOn 3 then
    let s := x.getArg! 2
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Decidable.casesOn 4 || x.isAppOfArity ``Bool.rec 4 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Prod.casesOn 5 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Prod.rec 5 then
    let s := x.getArg! 4
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  match x with
  | .app f a =>
    if let some r ← findStuckScrut? f then return r
    findStuckScrut? a
  | .letE _ _ v b _ =>
    if let some r ← findStuckScrut? v then return r
    findStuckScrut? (b.instantiate1 v)
  | .proj _ _ s => findStuckScrut? s
  | _ => return none

def tryCloseBranchAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let hasWp := (← getEnv).contains `LeanQbe.T.wp
  let wpIdent := mkIdent `LeanQbe.T.wp
  for hIdent in hyps do
    let s ← saveState
    let closed ← try
      if hasWp then
        evalTactic (← `(tactic|
          first
          | contradiction
          | ((try dsimp only [$wpIdent:ident] at $hIdent:ident); cases $hIdent:ident; done)
          | (simp only [Option.some.injEq, Except.ok.injEq, Bool.and_false, Bool.false_and,
              Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, Bool.or_true,
              Bool.true_or, Bool.not_true, Bool.not_false, Bool.true_eq_false,
              Bool.false_eq_true, reduceCtorEq] at $hIdent:ident
             contradiction)
          | exact False.elim ($hIdent:ident rfl)
          | exact ($hIdent:ident).elim
          | rfl))
      else
        evalTactic (← `(tactic|
          first
          | contradiction
          | (cases $hIdent:ident; done)
          | (simp only [Option.some.injEq, Except.ok.injEq, Bool.and_false, Bool.false_and,
              Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, Bool.or_true,
              Bool.true_or, Bool.not_true, Bool.not_false, Bool.true_eq_false,
              Bool.false_eq_true, reduceCtorEq] at $hIdent:ident
             contradiction)
          | exact False.elim ($hIdent:ident rfl)
          | exact ($hIdent:ident).elim
          | rfl))
      pure (← getGoals).isEmpty
    catch _ => pure false
    if closed then return true
    restoreState s
  return false

private def normMonadAtHyp (hIdent : TSyntax `ident) : TacticM Unit := do
  try
    evalTactic (← `(tactic|
      (try dsimp only [bind, Bind.bind, Monad.toBind, pure, Pure.pure, Functor.map,
        MonadExcept.throw, MonadExceptOf.throw, throwThe, Option.bind, Option.map, Option.guard,
        Except.bind, Except.map, Except.pure] at $hIdent:ident) <;>
      (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
        Option.map_some, Option.map_none, Bool.true_eq_true, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
        ↓reduceIte, ↓reduceDIte, ite_true, ite_false, dite_true, dite_false] at $hIdent:ident) <;>
      (try dsimp only at $hIdent:ident)))
  catch _ => pure ()

private def normMonadAtGoal : TacticM Unit := do
  try
    evalTactic (← `(tactic|
      (try dsimp only [bind, Bind.bind, Monad.toBind, pure, Pure.pure, Functor.map,
        MonadExcept.throw, MonadExceptOf.throw, throwThe, Option.bind, Option.map, Option.guard,
        Except.bind, Except.map, Except.pure]) <;>
      (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
        Option.map_some, Option.map_none, Bool.true_eq_true, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
        ↓reduceIte, ↓reduceDIte, ite_true, ite_false, dite_true, dite_false]) <;>
      (try dsimp only)))
  catch _ => pure ()

def simplifyAtHyps (eqIdent : TSyntax `ident) (hyps : Array (TSyntax `ident)) :
    TacticM Unit := do
  for hIdent in hyps do
    normMonadAtHyp hIdent
    try evalTactic (← `(tactic| try rw [$eqIdent:ident] at $hIdent:ident)) catch _ => pure ()
    normMonadAtHyp hIdent
  normMonadAtGoal
  try evalTactic (← `(tactic| try rw [$eqIdent:ident])) catch _ => pure ()
  normMonadAtGoal

private def applyIteSplitAtHyps (condIdent : TSyntax `ident)
    (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let mut madeProgress := false
  for hId in hyps do
    normMonadAtHyp hId
    let tyBefore ← withMainContext do
      let some d := (← getLCtx).findFromUserName? hId.getId | return none
      return some (← instantiateMVars d.type)
    let rwOk ← try
      evalTactic (← `(tactic|
        first
        | rw [ite_eq_left $condIdent:ident] at $hId:ident
        | rw [ite_eq_right $condIdent:ident] at $hId:ident
        | rw [dite_eq_left $condIdent:ident] at $hId:ident
        | rw [dite_eq_right $condIdent:ident] at $hId:ident))
      pure true
    catch _ =>
      try
        evalTactic (← `(tactic|
          (try dsimp only at $hId:ident) <;>
          simp only [$condIdent:ident, ↓reduceIte, ↓reduceDIte] at $hId:ident))
        let tyAfter ← withMainContext do
          let some d := (← getLCtx).findFromUserName? hId.getId | return none
          return some (← instantiateMVars d.type)
        pure (tyAfter != tyBefore)
      catch _ => pure false
    if rwOk then madeProgress := true
    normMonadAtHyp hId
  return madeProgress

private def delabFull (e : Lean.Expr) : MetaM Term :=
  withOptions (fun o =>
    ((o.setBool `pp.proofs true).setBool `pp.deepTerms true).setBool
      `pp.structureInstances false) do
    PrettyPrinter.delab e

def peelStepAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let goal ← getMainGoal
  let mut found? : Option (TSyntax `ident × Lean.Expr × Bool) := none
  for hIdent in hyps do
    let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
      | continue
    let ty ← goal.withContext do instantiateMVars decl.type
    if let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty then
      found? := some (hIdent, scrut, isIte)
      break
  let some (_hIdent, scrut, isIte) := found?
    | return false
  if isIte then
    let cStx ← goal.withContext do delabFull scrut
    let condName ← withMainContext do mkFreshUserName `hcond
    let condIdent := mkIdent condName
    let gs0 ← getGoals
    let sSave ← saveState
    evalTactic (← `(tactic| by_cases $condIdent:ident : $cStx:term))
    let gs1 ← getGoals
    let newCount := gs1.length - (gs0.length - 1)
    if newCount != 2 then
      restoreState sSave
      return false
    let mut survivors : List MVarId := []
    let mut madeProgress := false
    for i in [:newCount] do
      setGoals [gs1[i]!]
      if ← applyIteSplitAtHyps condIdent hyps then
        madeProgress := true
      let dead ← tryCloseBranchAtHyps hyps
      if !dead then
        survivors := survivors ++ (← getGoals)
    if !madeProgress then
      restoreState sSave
      return false
    setGoals (survivors ++ gs1.drop newCount)
    return true
  else
    let isProdFVar ← goal.withContext do
      if !scrut.isFVar then return false
      let sTy ← whnf (← inferType scrut)
      return sTy.isAppOfArity ``Prod 2 || sTy.isAppOfArity ``PProd 2
    let scrutStx ← goal.withContext do delabFull scrut
    let gs0 ← getGoals
    if isProdFVar then
      evalTactic (← `(tactic| cases $scrutStx:term))
      let gs1 ← getGoals
      let newCount := gs1.length - (gs0.length - 1)
      let mut survivors : List MVarId := []
      for i in [:newCount] do
        setGoals [gs1[i]!]
        for hId in hyps do
          normMonadAtHyp hId
        normMonadAtGoal
        let dead ← tryCloseBranchAtHyps hyps
        if !dead then
          survivors := survivors ++ (← getGoals)
      setGoals (survivors ++ gs1.drop newCount)
      return true
    let eqName ← withMainContext do mkFreshUserName `hpeel
    let eqIdent := mkIdent eqName
    evalTactic (← `(tactic| cases $eqIdent:ident : $scrutStx:term))
    let gs1 ← getGoals
    let newCount := gs1.length - (gs0.length - 1)
    let mut survivors : List MVarId := []
    for i in [:newCount] do
      setGoals [gs1[i]!]
      simplifyAtHyps eqIdent hyps
      let dead ← tryCloseBranchAtHyps hyps
      if !dead then
        survivors := survivors ++ (← getGoals)
    setGoals (survivors ++ gs1.drop newCount)
    return true

def peelLoop (hyps : Array (TSyntax `ident)) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    let gs ← getGoals
    if gs.isEmpty then return ()
    let mut allSurvivors : List MVarId := []
    let mut anyProgress := false
    for g in gs do
      setGoals [g]
      let ok ← peelStepAtHyps hyps
      if ok then anyProgress := true
      allSurvivors := allSurvivors ++ (← getGoals)
    setGoals allSurvivors
    if anyProgress then
      peelLoop hyps fuel

def peelOneNamed (hIdent : TSyntax `ident) (pat? : Option (TSyntax `rcasesPat))
    (hxIdent : TSyntax `ident) : TacticM Unit := do
  let goal ← getMainGoal
  let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
    | throwError "peel1: unknown hypothesis {hIdent}"
  let ty ← goal.withContext do instantiateMVars decl.type
  let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty
    | throwError "peel1: no stuck match/if found in {hIdent}"
  if isIte then
    let isWildcard : Bool := match pat? with
      | none => true
      | some p => p.raw.getAtomVal == "_" || (p.raw.find? (·.getAtomVal == "_")).isSome
    if isWildcard then
      let cStx ← goal.withContext do delabFull scrut
      let gs0 ← getGoals
      evalTactic (← `(tactic| by_cases $hxIdent:ident : $cStx:term))
      let gs1 ← getGoals
      let newCount := gs1.length - (gs0.length - 1)
      let mut survivors : List MVarId := []
      for i in [:newCount] do
        setGoals [gs1[i]!]
        let _ ← applyIteSplitAtHyps hxIdent #[hIdent]
        let dead ← tryCloseBranchAtHyps #[hIdent]
        if !dead then
          survivors := survivors ++ (← getGoals)
      setGoals (survivors ++ gs1.drop newCount)
      return ()
    else
      throwError "peel1: use `peel1 {hIdent} => _ {hxIdent}` or `peel_det` for `if` splits"
  let (preIds, preNames) ← goal.withContext do
    return (← getLCtx).foldl (init := (#[], #[])) fun (ids, names) d =>
      (ids.push d.fvarId, names.push d.userName)
  let scrutStx ← goal.withContext do delabFull scrut
  let gs0 ← getGoals
  evalTactic (← `(tactic| cases $hxIdent:ident : $scrutStx:term))
  let gs1 ← getGoals
  let newCount := gs1.length - (gs0.length - 1)
  let mut survivors : List MVarId := []
  for i in [:newCount] do
    setGoals [gs1[i]!]
    simplifyAtHyps hxIdent #[hIdent]
    let dead ← tryCloseBranchAtHyps #[hIdent]
    if !dead then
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
          if pat.raw.getAtomVal != "_" then
            match pat with
            | `(rcasesPat| $id:ident) =>
              if id.getId != `_ then
                let subg' ← subg.rename newFVar id.getId
                setGoals [subg']
            | _ =>
              let tmpName ← withMainContext do mkFreshUserName `peel_val
              let subg' ← subg.rename newFVar tmpName
              setGoals [subg']
              let tmpIdent := mkIdent tmpName
              evalTactic (← `(tactic| rcases $tmpIdent:ident with $pat:rcasesPat))
              normMonadAtHyp hIdent
      survivors := survivors ++ (← getGoals)
  setGoals (survivors ++ gs1.drop newCount)

elab_rules : tactic
  | `(tactic| peel_det $h:ident) => do
    peelLoop #[h] 48
  | `(tactic| peel_det [$hs:ident,*]) => do
    peelLoop hs.getElems 48
  | `(tactic| peel1 $h:ident => $pat:rcasesPat $hx:ident) => do
    peelOneNamed h (some pat) hx
  | `(tactic| peel1 $h:ident) => do
    let hx ← withMainContext do mkFreshUserName `hpeel
    peelOneNamed h none (mkIdent hx)

end PeelTacticImpl

end

end LeanQbe.T
