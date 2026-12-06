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
@[expose, reducible] def exprLetK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ts : List Ty) (x : Tup V ts) : Expr V L rs → Expr V L rs
  | @Expr.let_ _ _ _ ts' _ k =>
    if h : ts' = ts then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprLoadK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (x : V t) : Expr V L rs → Expr V L rs
  | Expr.load t' _ k =>
    if h : t' = t then k (cast (congrArg V h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprCallK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bs : List Ty) (x : Tup V bs) : Expr V L rs → Expr V L rs
  | @Expr.call _ _ _ _ _ bs' _ k =>
    if h : bs' = bs then k (cast (congrArg (Tup V) h.symm) x) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprGroupEntry {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) (js : Tup L sig) : Expr V L rs → Expr V L rs
  | @Expr.group _ _ _ sig' _ k =>
    if h : sig' = sig then k (cast (congrArg (Tup L) h.symm) js) else Expr.hlt
  | _ => Expr.hlt
@[expose, reducible] def exprGroupBody {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) (js : Tup L sig) (ts : List Ty)
    (i : Member ts sig) (xs : Tup V ts) : Expr V L rs → Expr V L rs
  | @Expr.group _ _ _ sig' bodies _ =>
    if h : sig' = sig then
      (cast (congrArg (Blocks V L rs) h)
        (bodies (cast (congrArg (Tup L) h.symm) js))).get i xs
    else Expr.hlt
  | _ => Expr.hlt
theorem exprJnzT_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzT (.jnz c t e) = t := rfl
theorem exprJnzF_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t e : Expr V L rs) : exprJnzF (.jnz c t e) = e := rfl
theorem exprStoreK_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (v : Arg V t) (a : Arg V i64) (k : Expr V L rs) : exprStoreK (.store v a k) = k := rfl
theorem exprLetK_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (op : Op V ts) (k : Tup V ts → Expr V L rs) (x : Tup V ts) :
    exprLetK ts x (.let_ op k) = k x := by
  simp [exprLetK]
theorem exprLoadK_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (a : Arg V i64) (k : V t → Expr V L rs) (x : V t) :
    exprLoadK t x (.load t a k) = k x := by
  simp [exprLoadK]
theorem exprCallK_call {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (f : Sym) {as bs : List Ty} (args : Tup (Arg V) as) (k : Tup V bs → Expr V L rs)
    (x : Tup V bs) :
    exprCallK bs x (.call f args k) = k x := by
  simp [exprCallK]
theorem exprGroupEntry_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bodies : Tup L sig → Blocks V L rs sig)
    (k : Tup L sig → Expr V L rs) (js : Tup L sig) :
    exprGroupEntry sig js (.group bodies k) = k js := by
  simp [exprGroupEntry]
theorem exprGroupBody_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bodies : Tup L sig → Blocks V L rs sig)
    (k : Tup L sig → Expr V L rs) (js : Tup L sig)
    {ts : List Ty} (i : Member ts sig) (xs : Tup V ts) :
    exprGroupBody sig js ts i xs (.group bodies k) = (bodies js).get i xs := by
  simp [exprGroupBody]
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
syntax (name := c0SubexprBangCmd)
  "c0_subexpr! " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := fsplitWpTac) "fsplit_wp " term : tactic
syntax (name := grindFsplitWp) "fsplit_wp " term : grind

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
  | "body", some n => return .body n.getNat
  | "letSkip", some n => return .letSkip n.getNat | "letSkip", none => return .letSkip 1
  | "loadSkip", some n => return .loadSkip n.getNat | "loadSkip", none => return .loadSkip 1
  | "storeSkip", some n => return .storeSkip n.getNat | "storeSkip", none => return .storeSkip 1
  | "callSkip", some n => return .callSkip n.getNat | "callSkip", none => return .callSkip 1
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
    if !sub.containsFVar id then return ← flattenBinders rest sub acc pMap k
    if allProjOccs id sub then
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

private def mkStepPeelProof (cur0 cur pfSoFar : Lean.Expr) : MetaM Lean.Expr := do
  if cur0 == cur then return pfSoFar
  let hPeel ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur0 cur)
  mkEqTrans pfSoFar hPeel

private def liftStepWrap (wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let pfAtCtor ← mkStepPeelProof cur0 cur pfSoFar
  let pfWrap ← mkCongrArg wrapFn pfAtCtor
  let pfAtNextRaw ← mkEqTrans pfWrap hStep
  let pfFinal ← if nextRaw == nextCur then pure pfAtNextRaw else do
    let hBeta ← mkExpectedTypeHint (← mkEqRefl nextCur) (← mkEq nextRaw nextCur)
    mkEqTrans pfAtNextRaw hBeta
  return (mkApp wrapFn lhsWrapped, pfFinal)

private def openLamRaw {α : Type} (lamE : Lean.Expr) (fallback : Name)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  let lamC := lamE.consumeMData.headBeta
  match lamC with
  | .lam n d b bi => withLocalDecl n bi d fun x => k x (mkApp lamE x) (b.instantiate1 x)
  | _ =>
    let .forallE n d _ bi ← withDefault (whnf (← inferType lamC))
      | throwError "c0_subexpr: expected continuation, got{indentExpr lamC}"
    withLocalDecl (if n.isAnonymous then fallback else n) bi d fun x =>
      k x (mkApp lamE x) (mkApp lamC x)

private partial def walkSubSteps (steps : List SubStep) (cur0 lhsWrapped pfSoFar : Lean.Expr)
    (bs : Array Lean.Expr)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → Array Lean.Expr → MetaM Unit) : MetaM Unit := do
  let valC := mkConst ``LeanQbe.T.Val
  let contC := mkConst ``LeanQbe.T.Cont
  let expectHead (c : Name) (ar : Nat) : MetaM Lean.Expr := do
    let cur ← peelHeadExpr cur0
    unless cur.isAppOfArity c ar do throwError "c0_subexpr: expected `{c}`, got{indentExpr cur}"
    return cur
  match steps with
  | [] => k cur0 lhsWrapped pfSoFar bs
  | .letSkip 0 :: r | .loadSkip 0 :: r | .storeSkip 0 :: r | .callSkip 0 :: r =>
    walkSubSteps r cur0 lhsWrapped pfSoFar bs k
  | .letSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.let_ 6
    let rsE := cur.getArg! 2; let tsE := cur.getArg! 3
    let op := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw kLam `p fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprLetK) valC contC rsE tsE x
      let hStep := mkAppN (mkConst ``exprLetK_let) #[valC, contC, rsE, tsE, op, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps (.letSkip n :: r) nextCur lhsNext pfNext (bs.push x) k
  | .loadSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.load 6
    let rsE := cur.getArg! 2; let tE := cur.getArg! 3
    let aE := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw kLam `ld fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprLoadK) valC contC rsE tE x
      let hStep := mkAppN (mkConst ``exprLoadK_load) #[valC, contC, rsE, tE, aE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps (.loadSkip n :: r) nextCur lhsNext pfNext (bs.push x) k
  | .storeSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.store 7
    let rsE := cur.getArg! 2; let tE := cur.getArg! 3
    let vE := cur.getArg! 4; let aE := cur.getArg! 5; let nextCur := cur.getArg! 6
    let wrapFn := mkApp3 (mkConst ``exprStoreK) valC contC rsE
    let hStep := mkAppN (mkConst ``exprStoreK_store) #[valC, contC, rsE, tE, vE, aE, nextCur]
    let (lhsNext, pfNext) ←
      liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextCur nextCur
    walkSubSteps (.storeSkip n :: r) nextCur lhsNext pfNext bs k
  | .callSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.call 8
    let rsE := cur.getArg! 2; let fE := cur.getArg! 3
    let asE := cur.getArg! 4; let bsE := cur.getArg! 5
    let argsE := cur.getArg! 6; let kLam := cur.getArg! 7
    openLamRaw kLam `r fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprCallK) valC contC rsE bsE x
      let hStep :=
        mkAppN (mkConst ``exprCallK_call) #[valC, contC, rsE, fE, asE, bsE, argsE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps (.callSkip n :: r) nextCur lhsNext pfNext (bs.push x) k
  | (s@(.jnzT)) :: r | (s@(.jnzF)) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    let rsE := cur.getArg! 2; let cE := cur.getArg! 3
    let tE := cur.getArg! 4; let eE := cur.getArg! 5
    let isT := s matches .jnzT
    let wrapC := if isT then ``exprJnzT else ``exprJnzF
    let lemC := if isT then ``exprJnzT_jnz else ``exprJnzF_jnz
    let nextCur := if isT then tE else eE
    let wrapFn := mkApp3 (mkConst wrapC) valC contC rsE
    let hStep := mkAppN (mkConst lemC) #[valC, contC, rsE, cE, tE, eE]
    let (lhsNext, pfNext) ←
      liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextCur nextCur
    walkSubSteps r nextCur lhsNext pfNext bs k
  | .group :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    let pfNext ← mkStepPeelProof cur0 cur pfSoFar
    walkSubSteps r cur lhsWrapped pfNext bs k
  | .entry :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    let rsE := cur.getArg! 2; let sigE := cur.getArg! 3
    let bodies := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw kLam `Js fun js nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprGroupEntry) valC contC rsE sigE js
      let hStep :=
        mkAppN (mkConst ``exprGroupEntry_group) #[valC, contC, rsE, sigE, bodies, kLam, js]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps r nextCur lhsNext pfNext (bs.push js) k
  | .body idx :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    let rsE := cur.getArg! 2; let sigE := cur.getArg! 3
    let bodies := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw bodies `Js fun js blksRaw blksHead => do
      let mut blkTrace :
          Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := #[]
      let mut curBlks := blksHead
      for _ in [:idx] do
        let blksP ← peelBlocksCons curBlks
        unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          throwError "c0_subexpr: block {idx} out of range"
        blkTrace := blkTrace.push
          (curBlks, blksP, blksP.getArg! 3, blksP.getArg! 4, blksP.getArg! 5, blksP.getArg! 6)
        curBlks := blksP.getArg! 6
      let blksIdxP ← peelBlocksCons curBlks
      unless blksIdxP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
        throwError "c0_subexpr: block {idx} out of range"
      let tsIdx := blksIdxP.getArg! 3
      let sigIdx := blksIdxP.getArg! 4
      let bIdx := blksIdxP.getArg! 5
      let bsIdx := blksIdxP.getArg! 6
      openLamRaw bIdx `xs fun xs nextRaw nextCur => do
        let listTyC := mkApp (mkConst ``List [.zero]) (mkConst ``LeanQbe.T.Ty)
        let mut memIdx := mkApp3 (mkConst ``LeanQbe.T.Member.here) listTyC tsIdx sigIdx
        let mut pfGet := mkAppN (mkConst ``blocks_get_here)
          #[valC, contC, rsE, tsIdx, sigIdx, bIdx, bsIdx, xs]
        let mkGetEqPeel (rawBlk peeledBlk curMem curPf : Lean.Expr) : MetaM Lean.Expr := do
          if rawBlk == peeledBlk then return curPf
          let blkTy ← inferType peeledBlk
          let sigCur := blkTy.getArg! 3
          let getPart ← withLocalDeclD `bs blkTy fun b =>
            mkLambdaFVars #[b] (mkAppN (mkConst ``LeanQbe.T.Blocks.get)
              #[valC, contC, rsE, sigCur, tsIdx, b, curMem, xs])
          let hBlk ← mkExpectedTypeHint (← mkEqRefl peeledBlk) (← mkEq rawBlk peeledBlk)
          mkEqTrans (← mkCongrArg getPart hBlk) curPf
        pfGet ← mkGetEqPeel curBlks blksIdxP memIdx pfGet
        for revI in [:blkTrace.size] do
          let i := blkTrace.size - 1 - revI
          let (rawB, peeledB, tsJ, sigJ, bJ, bsJ) := blkTrace[i]!
          let pfThere := mkAppN (mkConst ``blocks_get_there)
            #[valC, contC, rsE, tsIdx, tsJ, sigJ, bJ, bsJ, memIdx, xs]
          pfGet ← mkEqTrans pfThere pfGet
          memIdx := mkApp5 (mkConst ``LeanQbe.T.Member.there) listTyC tsIdx tsJ sigJ memIdx
          pfGet ← mkGetEqPeel rawB peeledB memIdx pfGet
        if blksRaw != blksHead then
          let hBlksBeta ← mkExpectedTypeHint (← mkEqRefl blksHead) (← mkEq blksRaw blksHead)
          let blksHeadTy ← inferType blksHead
          let sigHead := blksHeadTy.getArg! 3
          let getPart ← withLocalDeclD `bs blksHeadTy fun b =>
            mkLambdaFVars #[b] (mkAppN (mkConst ``LeanQbe.T.Blocks.get)
              #[valC, contC, rsE, sigHead, tsIdx, b, memIdx, xs])
          pfGet ← mkEqTrans (← mkCongrArg getPart hBlksBeta) pfGet
        let wrapFn := mkAppN (mkConst ``exprGroupBody)
          #[valC, contC, rsE, sigE, js, tsIdx, memIdx, xs]
        let hBodyGrp := mkAppN (mkConst ``exprGroupBody_group)
          #[valC, contC, rsE, sigE, bodies, kLam, js, tsIdx, memIdx, xs]
        let hStep ← mkEqTrans hBodyGrp pfGet
        let (lhsNext, pfNext) ←
          liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
        walkSubSteps r nextCur lhsNext pfNext ((bs.push js).push xs) k

private def buildRawEqBinders (rawBs : Array Lean.Expr)
    (pMap : Array (FVarId × Lean.Expr × Array Lean.Expr)) : Array Lean.Expr :=
  Id.run do
    let mut out : Array Lean.Expr := #[]
    for fv in rawBs do
      match pMap.find? (·.1 == fv.fvarId!) with
      | some (_, _, xs) => out := out ++ xs
      | none => out := out.push fv
    return out

private def elabC0SubexprCore (id : Ident) (fnTerm : Term)
    (stepStxs : Array (TSyntax `c0SubexprStep)) : CommandElabM Unit := do
  let steps ← stepStxs.toList.mapM parseSubStep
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
      let initLhs := match p? with | some p => mkApp rootLhsBase p | none => rootLhsBase
      let initRawBs := match p? with | some p => #[p] | none => #[]
      let pf0 ← mkExpectedTypeHint (← mkEqRefl b0) (← mkEq initLhs b0)
      walkSubSteps steps b0 initLhs pf0 initRawBs fun sub lhsWrapped pfEnd rawBs =>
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
          unless (← getEnv).contains eqName do
            let eqBs := buildRawEqBinders rawBs pMap
            let froms := pMap.map (fun e => mkFVar e.1)
            let tos := pMap.map (·.2.1)
            let lhsSubst := lhsWrapped.replaceFVars froms tos
            let subSubst := sub.replaceFVars froms tos
            let pfSubst := pfEnd.replaceFVars froms tos
            let rhs := mkAppN (mkConst declName) flatBs
            let pfLeaf ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq subSubst rhs)
            let eqValBody ← mkEqTrans pfSubst pfLeaf
            let eqTy ← mkForallFVars eqBs (← mkEq lhsSubst rhs)
            let eqVal ← mkLambdaFVars eqBs eqValBody
            let eqAllPub := allPub &&
              eqTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
              eqVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
            let td : Declaration := .thmDecl {
              name := eqName, levelParams := [], type := eqTy, value := eqVal }
            if eqAllPub then withExporting (addDecl td) else withoutExporting (addDecl td)
    if (← whnf (← inferType eUnf)).isForall then openLam eUnf `p fun p b => finish (some p) b
    else finish none eUnf

@[command_elab c0SubexprCmd] public def elabC0Subexpr : CommandElab := fun stx => do
  let `(c0SubexprCmd| c0_subexpr $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprCore id fnTerm stepStxs.getElems

@[command_elab c0SubexprBangCmd] public def elabC0SubexprBang : CommandElab := fun stx => do
  let `(c0SubexprBangCmd| c0_subexpr! $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprCore id fnTerm stepStxs.getElems

private def fsplitWpCore (mvarId : MVarId) (hStx : TSyntax `term) : TermElabM (List MVarId) := do
  mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let mut cur := mvarId
    if ty.isAppOfArity ``LeanQbe.T.wp 6 then
      let e := ty.getArg! 4; let ePeeled := FC.HeadCore.peelBlocksGet e
      if ePeeled != e then
        cur ← cur.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 ePeeled))
    let hTerm ← Term.elabTerm hStx none
    (← cur.apply hTerm).filterM fun m => return !(← m.isAssigned)

@[tactic fsplitWpTac] public def evalFsplitWpTac : Tactic := fun stx => do
  let `(tactic| fsplit_wp $h:term) := stx | throwUnsupportedSyntax
  replaceMainGoal (← fsplitWpCore (← getMainGoal) h)

@[grind_tactic grindFsplitWp] public def evalGrindFsplitWp :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fsplit_wp $h:term) := stx | throwUnsupportedSyntax
  let goal ← Lean.Elab.Tactic.Grind.getMainGoal
  let parent := (← goal.mvarId.getDecl).lctx
  let gs ← fsplitWpCore goal.mvarId h
  Lean.Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals goal parent gs)

end

end LeanQbe.T.FC.Ext
