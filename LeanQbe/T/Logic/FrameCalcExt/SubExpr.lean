/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Structural Sub-AST Extractor & `maxRecDepth`-Free Projection Helpers (`FrameCalcExt.SubExpr`)

Provides `c0_subexpr`, `fsplit_wp`, and `O(1)` `maxRecDepth`-free projection lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

open LeanQbe.T

@[expose, reducible] def exprJnzT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .jnz _ t _ => t | e => e
@[expose, reducible] def exprJnzF {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .jnz _ _ e => e | e => e
@[expose, reducible] def exprStoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs | .store _ _ k => k | e => e
theorem exprJnzT_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzT (.jnz c t e) = t := rfl
theorem exprJnzF_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzF (.jnz c t e) = e := rfl
theorem exprStoreK_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (v : Arg V t) (a : Arg V i64) (k : Expr V L rs) : exprStoreK (.store v a k) = k := rfl
theorem blocks_get_here {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (b : Tup V ts → Expr V L rs) (bs : Blocks V L rs sig)
    (xs : Tup V ts) : Blocks.get (.cons b bs) .here xs = b xs := rfl
theorem blocks_get_there {V : Ty → Type} {L : List Ty → Type} {rs ts ts' : List Ty}
    {sig : List (List Ty)} (b : Tup V ts' → Expr V L rs) (bs : Blocks V L rs sig)
    (i : Member ts sig) (xs : Tup V ts) :
    Blocks.get (.cons b bs) (.there i) xs = Blocks.get bs i xs := rfl
theorem wp_blocks_get_here {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (xs : Tup Val ts)
    (h : wp Γ Q X (b xs) m) : wp Γ Q X (Blocks.get (.cons b bs) .here xs) m := h
theorem wp_blocks_get_there {Γ : Env} {rs ts ts' : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts' → Expr Val Cont rs) (bs : Blocks Val Cont rs sig)
    (i : Member ts sig) (xs : Tup Val ts) (h : wp Γ Q X (Blocks.get bs i xs) m) :
    wp Γ Q X (Blocks.get (.cons b bs) (.there i) xs) m := h
theorem wp_congr_expr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e₁ e₂ : Expr Val Cont rs} (heq : e₁ = e₂) (h : wp Γ Q X e₂ m) :
    wp Γ Q X e₁ m := heq ▸ h
theorem func_wp_eq {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (heq : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X := by
  unfold Func.wp; rw [heq]; exact h

declare_syntax_cat c0SubexprStep
syntax ident (ppSpace num)? : c0SubexprStep
syntax (name := c0SubexprCmd)
  "c0_subexpr " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := fsplitWpTac) "fsplit_wp " term : tactic
macro "fsplit_wp " h:term : grind => `(grind| tactic => fsplit_wp $h)

end

meta section

open Lean Elab Meta Command Tactic
open LeanQbe.T

private inductive SubStep where
  | group | entry | jnzT | jnzF
  | body (idx : Nat) | letSkip (n : Nat) | loadSkip (n : Nat)
  | storeSkip (n : Nat) | callSkip (n : Nat)

private def parseSubStep (stx : TSyntax `c0SubexprStep) : CommandElabM SubStep := do
  let `(c0SubexprStep| $op:ident $[$n?:num]?) := stx
    | throwErrorAt stx "c0_subexpr: invalid step `{stx}`"
  match op.getId.toString, n? with
  | "group", none => return .group | "entry", none => return .entry
  | "jnzT", none => return .jnzT   | "jnzF", none => return .jnzF
  | "body", some n => return .body n.getNat | "letSkip", some n => return .letSkip n.getNat
  | "loadSkip", some n => return .loadSkip n.getNat
  | "storeSkip", some n => return .storeSkip n.getNat
  | "callSkip", some n => return .callSkip n.getNat
  | _, _ => throwErrorAt stx "c0_subexpr: invalid step `{stx}`"

private partial def peelHeadExpr (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let mut e := FC.Head.peelBlocksGet e0
  if FC.Head.isExprHead e then return e
  if e.isAppOfArity ``LeanQbe.T.loop1 6 then
    if let some u ← withDefault (unfoldDefinition? e) then return ← peelHeadExpr u
  e := FC.Head.peelBlocksGet (← whnfCore e)
  if FC.Head.isExprHead e then return e
  if let some u ← withDefault (unfoldDefinition? e) then return ← peelHeadExpr u
  return e

private def peelBlocksCons (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta.consumeMData
  let isBlk (x : Lean.Expr) :=
    x.isAppOfArity ``LeanQbe.T.Blocks.cons 7 || x.isAppOfArity ``LeanQbe.T.Blocks.nil 3
  if isBlk e then return e
  let eW := (← withDefault (whnf e)).consumeMData.headBeta.consumeMData
  if isBlk eW then return eW
  if let some u ← withDefault (unfoldDefinition? eW) then return u.consumeMData.headBeta
  return eW

private def openLam {α : Type} (lamE : Lean.Expr) (fallback : Name)
    (k : Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  match lamE.consumeMData.headBeta with
  | .lam n d b bi => withLocalDecl n bi d fun x => k x (b.instantiate1 x)
  | lamE =>
    let .forallE n d _ bi ← withDefault (whnf (← inferType lamE))
      | throwError "c0_subexpr: expected continuation, got{indentExpr lamE}"
    withLocalDecl (if n.isAnonymous then fallback else n) bi d fun x => k x (mkApp lamE x)

private def isTupValTy? (ty0 : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let ty := ty0.consumeMData
  unless ty.isAppOfArity ``LeanQbe.T.Tup 3 do return none
  unless (ty.getArg! 1).consumeMData.isConstOf ``LeanQbe.T.Val do return none
  let mut cur ← withDefault (whnf (ty.getArg! 2)); let mut tys := #[]
  while cur.isAppOfArity ``List.cons 3 do
    tys := tys.push (cur.getArg! 1); cur ← withDefault (whnf (cur.getArg! 2))
  return if cur.isAppOfArity ``List.nil 1 then some tys.toList else none

private def mkValTupExpr (tys : List Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  let tyC := mkConst ``LeanQbe.T.Ty; let valC := mkConst ``LeanQbe.T.Val
  let rec go : List Lean.Expr → Nat → Lean.Expr
    | [], _ => mkConst ``Unit.unit
    | t :: ts, i =>
      let tsE := ts.foldr (mkApp3 (mkConst ``List.cons [.zero]) tyC)
        (mkApp (mkConst ``List.nil [.zero]) tyC)
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkApp valC t)
        (mkApp3 (mkConst ``LeanQbe.T.Tup) tyC valC tsE) elems[i]! (go ts (i + 1))
  go tys 0

private partial def isProjChainOf (pId : FVarId) : Lean.Expr → Bool
  | .fvar id => id == pId
  | .proj ``Prod _ r | .app (.app (.app (.const ``Prod.fst _) _) _) r
  | .app (.app (.app (.const ``Prod.snd _) _) _) r => isProjChainOf pId r
  | _ => false

private partial def allProjOccs (pId : FVarId) (e : Lean.Expr) : Bool :=
  if !e.containsFVar pId || isProjChainOf pId e then true else match e with
    | .app f a => allProjOccs pId f && allProjOccs pId a
    | .lam _ t b _ | .forallE _ t b _ => allProjOccs pId t && allProjOccs pId b
    | .letE _ t v b _ => allProjOccs pId t && allProjOccs pId v && allProjOccs pId b
    | .mdata _ b | .proj _ _ b => allProjOccs pId b | _ => true

private partial def flattenBinders (bs : List Lean.Expr) (sub : Lean.Expr)
    (acc : Array Lean.Expr) (pMap : Array (FVarId × Lean.Expr × Array Lean.Expr))
    (k : Array Lean.Expr → Lean.Expr → Array (FVarId × Lean.Expr × Array Lean.Expr) → MetaM Unit) :
    MetaM Unit := do
  match bs with
  | [] => k acc sub pMap
  | fv :: rest =>
    let id := fv.fvarId!
    if !sub.containsFVar id then flattenBinders rest sub acc pMap k
    else if allProjOccs id sub then
      if let some tys ← isTupValTy? (← inferType fv) then
        if !tys.isEmpty then
          let rec mkXs (i : Nat) (xs : Array Lean.Expr) : List Lean.Expr → MetaM Unit
            | [] => do
              let tupE := mkValTupExpr tys xs
              let sub' := FC.Head.reduceSmall (sub.replaceFVar fv tupE)
              let used := xs.filter fun x => sub'.containsFVar x.fvarId!
              flattenBinders rest sub' (acc ++ used) (pMap.push (id, tupE, xs)) k
            | t :: ts => withLocalDeclD (Name.mkSimple s!"arg_{i}")
                (mkApp (mkConst ``LeanQbe.T.Val) t) fun x => mkXs (i + 1) (xs.push x) ts
          mkXs 0 #[] tys; return
    flattenBinders rest sub (acc.push fv) pMap k

private partial def walkSubSteps (steps : List SubStep) (cur0 : Lean.Expr)
    (bs : Array Lean.Expr) (k : Lean.Expr → Array Lean.Expr → MetaM Unit) : MetaM Unit := do
  let expectHead (c : Name) (ar : Nat) : MetaM Lean.Expr := do
    let cur ← peelHeadExpr cur0
    unless cur.isAppOfArity c ar do throwError "c0_subexpr: expected `{c}`, got{indentExpr cur}"
    return cur
  match steps with
  | [] => k cur0 bs
  | .letSkip 0 :: r | .loadSkip 0 :: r | .storeSkip 0 :: r | .callSkip 0 :: r =>
    walkSubSteps r cur0 bs k
  | .letSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.let_ 6
    openLam (cur.getArg! 5) `p fun x b => walkSubSteps (.letSkip n :: r) b (bs.push x) k
  | .loadSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.load 6
    openLam (cur.getArg! 5) `ld fun x b => walkSubSteps (.loadSkip n :: r) b (bs.push x) k
  | .storeSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.store 7
    walkSubSteps (.storeSkip n :: r) (cur.getArg! 6) bs k
  | .callSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.call 8
    openLam (cur.getArg! 7) `r fun x b => walkSubSteps (.callSkip n :: r) b (bs.push x) k
  | (s@(.jnzT)) :: r | (s@(.jnzF)) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    walkSubSteps r (if s matches .jnzT then cur.getArg! 4 else cur.getArg! 5) bs k
  | .group :: r => walkSubSteps r (← expectHead ``LeanQbe.T.Expr.group 6) bs k
  | .entry :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    openLam (cur.getArg! 5) `Js fun js b => walkSubSteps r b (bs.push js) k
  | .body idx :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    openLam (cur.getArg! 4) `Js fun js blocks0 => do
      let mut blks ← peelBlocksCons blocks0
      for _ in [:idx] do
        unless blks.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          throwError "c0_subexpr: block {idx} out of range"
        blks ← peelBlocksCons (blks.getArg! 6)
      unless blks.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
        throwError "c0_subexpr: block {idx} out of range"
      openLam (blks.getArg! 5) `xs fun xs b => walkSubSteps r b ((bs.push js).push xs) k

private def isPureProjPath : List SubStep → Bool
  | [] => true | .jnzT :: r | .jnzF :: r | .storeSkip _ :: r => isPureProjPath r | _ => false

private def wrapProjPath (steps : List SubStep) (e : Lean.Expr) : Lean.Expr :=
  let stepProj (c : Name) (acc : Lean.Expr) :=
    let a := acc.getAppArgs; if a.size ≥ 3 then mkApp4 (mkConst c) a[0]! a[1]! a[2]! acc else acc
  steps.foldl (fun acc s => match s with
    | .jnzT => stepProj ``exprJnzT acc | .jnzF => stepProj ``exprJnzF acc
    | .storeSkip n => Nat.repeat (stepProj ``exprStoreK) n acc | _ => acc) e

@[command_elab c0SubexprCmd] public def elabC0Subexpr : CommandElab := fun stx => do
  let `(c0SubexprCmd| c0_subexpr $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  let steps ← stepStxs.getElems.toList.mapM parseSubStep
  let ns ← getCurrNamespace; let declName := ns ++ id.getId
  let eqName := ns ++ Name.mkSimple (id.getId.toString ++ "_eq")
  liftTermElabM do
    let e0 ← instantiateMVars (← Term.elabTerm fnTerm none)
    Term.synthesizeSyntheticMVarsNoPostponing
    let isFn := (← whnf (← inferType e0)).isConstOf ``LeanQbe.T.Fn
    let mut eCur := if isFn then mkApp (mkConst ``LeanQbe.T.Fn.body) e0 else e0
    let eCurTy ← whnf (← inferType eCur)
    let cond := isFn || eCurTy.isAppOf ``LeanQbe.T.Func || eCurTy.bindingName! == `V
    if eCurTy.isForall && cond then
      eCur := mkApp2 eCur (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont)
    let rootLhsBase := eCur
    let eUnf ← withDefault (whnf eCur)
    let finish (p? : Option Lean.Expr) (b0 : Lean.Expr) : MetaM Unit := do
      walkSubSteps steps b0 (match p? with | some p => #[p] | none => #[]) fun sub rawBs =>
        flattenBinders rawBs.toList sub #[] #[] fun flatBs subFlat pMap => do
          let env ← getEnv
          if env.contains declName then throwError "c0_subexpr: '{declName}' already exists"
          let defTy ← mkForallFVars flatBs (← inferType subFlat)
          let defVal ← mkLambdaFVars flatBs subFlat
          let pubEnv := env.setExporting true
          let allPub := defTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
            defVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
          let addDeclPub (d : Declaration) (exp := false) :=
            if allPub then withExporting (addDecl d (forceExpose := exp))
            else withoutExporting (addDecl d)
          let dd : Declaration := .defnDecl {
            name := declName, levelParams := [], type := defTy,
            value := defVal, hints := .abbrev, safety := .safe }
          addDeclPub dd (exp := allPub)
          if allPub then withExporting (setReducibleAttribute declName)
          else withoutExporting (setReducibleAttribute declName)
          if isPureProjPath steps && !env.contains eqName then
            let (lhsBase, eqBs) ← match p? with
              | none => pure (rootLhsBase, flatBs)
              | some p => match pMap.find? (·.1 == p.fvarId!) with
                | some (_, tupE, allXs) => pure (mkApp rootLhsBase tupE, allXs)
                | none => pure (mkApp rootLhsBase p,
                    if flatBs.any (· == p) then flatBs else #[p] ++ flatBs)
            let rhs := mkAppN (mkConst declName) flatBs
            let eqTy ← mkForallFVars eqBs (← mkEq (wrapProjPath steps lhsBase) rhs)
            let eqVal ← mkLambdaFVars eqBs (← mkEqRefl rhs)
            let td : Declaration := .thmDecl {
              name := eqName, levelParams := [], type := eqTy, value := eqVal }
            addDeclPub td
    if (← whnf (← inferType eUnf)).isForall then openLam eUnf `p fun p b => finish (some p) b
    else finish none eUnf

@[tactic fsplitWpTac] public def evalFsplitWpTac : Tactic := fun stx => do
  let `(tactic| fsplit_wp $h:term) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let gs ← g.withContext do
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let mut cur := g
    if ty.isAppOfArity ``LeanQbe.T.wp 6 then
      let e := ty.getArg! 4; let ePeeled := FC.HeadCore.peelBlocksGet e
      if ePeeled != e then
        cur ← cur.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 ePeeled))
    let hTerm ← Term.elabTerm h none
    (← cur.apply hTerm).filterM fun m => return !(← m.isAssigned)
  replaceMainGoal gs

end

end LeanQbe.T.FC.Ext
