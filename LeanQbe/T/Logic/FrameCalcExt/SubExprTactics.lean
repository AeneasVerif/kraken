/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
public meta import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Structural Sub-AST Extractor & AST Equality Engine (`FrameCalcExt.SubExprTactics`)

Internal `meta` implementation of `c0_subexpr*`, `fsplit_wp`, `c0_ast_rfl`, and `c0_ast_eq`,
imported via private `meta import` by `LeanQbe.T.Logic.FrameCalcExt.SubExpr` so compiled IR
stays out of `SubExpr.olean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

meta section

open Lean Elab Meta Command Tactic
open LeanQbe.T

private inductive SubStep where
  | group | entry | jnzT | jnzF | skip | stackBody
  | body (idx : Nat)
  | bodyName (name : String)
  | toBlock (name? : Option String) (idx : Nat)
  | letSkip (n : Nat) | roAddrSkip (n : Nat) | loadSkip (n : Nat)
  | storeSkip (n : Nat) | callSkip (n : Nat) | callTableSkip (n : Nat)
  | stackSkip (n : Nat)
  | toGroup (n : Nat) | toLoop (n : Nat) | toJnz (n : Nat)
  | toBind (name : String) (n : Nat)
  | toRoAddr (sym? : Option String) (n : Nat)
  | toCall (sym? : Option String) (n : Nat)
  | afterCall (sym? : Option String) (n : Nat)
  | toCallTable (sym? : Option String) (n : Nat)
  | toJnzOn (varName : String) (n : Nat)
  | toStackalloc (n : Nat)
  | toLoad (n : Nat) | toStore (n : Nat)

private def parseSubStep (stx : TSyntax `c0SubexprStep) : CommandElabM SubStep := do
  let `(c0SubexprStep| $op:ident $[$s?:str]? $[$n?:num]?) := stx
    | throwErrorAt stx "c0_subexpr: invalid step `{stx}`"
  let numVal (dflt : Nat) : Nat := match n? with | some n => n.getNat | none => dflt
  match op.getId.toString, s?, n? with
  | "group", none, none => return .group
  | "entry", none, none => return .entry
  | "jnzT", none, none => return .jnzT
  | "jnzF", none, none => return .jnzF
  | "skip", none, none => return .skip
  | "stackBody", none, none | "stackallocBody", none, none => return .stackBody
  | "body", none, _ => return .body (numVal 0)
  | "body", some s, none => return .bodyName s.getString
  | "to_block", some s, none => return .toBlock (some s.getString) 0
  | "to_block", none, _ => return .toBlock none (numVal 0)
  | "letSkip", none, _ => return .letSkip (numVal 1)
  | "roAddrSkip", none, _ => return .roAddrSkip (numVal 1)
  | "loadSkip", none, _ => return .loadSkip (numVal 1)
  | "storeSkip", none, _ => return .storeSkip (numVal 1)
  | "callSkip", none, _ => return .callSkip (numVal 1)
  | "callTableSkip", none, _ => return .callTableSkip (numVal 1)
  | "stackSkip", none, _ | "stackK", none, _
  | "stackallocSkip", none, _ | "stackallocK", none, _ => return .stackSkip (numVal 1)
  | "to_group", none, _ => return .toGroup (numVal 1)
  | "to_loop", none, _ => return .toLoop (numVal 1)
  | "to_jnz", none, _ => return .toJnz (numVal 1)
  | "to_bind", some s, _ => return .toBind s.getString (numVal 1)
  | "to_roaddr", s?, _ | "to_roAddr", s?, _ =>
    return .toRoAddr (s?.map (·.getString)) (numVal 1)
  | "to_call", s?, _ => return .toCall (s?.map (·.getString)) (numVal 1)
  | "after_call", s?, _ | "afterCall", s?, _ =>
    return .afterCall (s?.map (·.getString)) (numVal 1)
  | "to_call_table", s?, _ | "to_callTable", s?, _ =>
    return .toCallTable (s?.map (·.getString)) (numVal 1)
  | "to_jnz_on", some s, _ | "toJnzOn", some s, _ =>
    return .toJnzOn s.getString (numVal 1)
  | "to_stackalloc", none, _ => return .toStackalloc (numVal 1)
  | "to_load", none, _ => return .toLoad (numVal 1)
  | "to_store", none, _ => return .toStore (numVal 1)
  | _, _, _ => throwErrorAt stx "c0_subexpr: invalid step `{stx}`"

private def parseSubCut (stx : TSyntax `c0SubexprCut) :
    CommandElabM (Name × List SubStep × Bool) := do
  match stx with
  | `(c0SubexprCut| raw $id:ident at [$stepStxs,*]) =>
    let steps ← stepStxs.getElems.toList.mapM parseSubStep
    return (id.getId, steps, true)
  | `(c0SubexprCut| $id:ident at [$stepStxs,*]) =>
    let steps ← stepStxs.getElems.toList.mapM parseSubStep
    return (id.getId, steps, false)
  | _ => throwErrorAt stx "c0_subexpr_slice!: invalid cut `{stx}`"

private def isSubExprHead (e : Lean.Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some ``LeanQbe.T.Expr.let_ | some ``LeanQbe.T.Expr.roAddr | some ``LeanQbe.T.Expr.load
  | some ``LeanQbe.T.Expr.store | some ``LeanQbe.T.Expr.call | some ``LeanQbe.T.Expr.callTable
  | some ``LeanQbe.T.Expr.stackalloc | some ``LeanQbe.T.Expr.jnz | some ``LeanQbe.T.Expr.jump
  | some ``LeanQbe.T.Expr.ret | some ``LeanQbe.T.Expr.exit | some ``LeanQbe.T.Expr.hlt
  | some ``LeanQbe.T.Expr.group => true
  | _ => false

private def peelHeadExpr (e0 : Lean.Expr) (fuel : Nat := 64) : MetaM Lean.Expr := do
  Core.checkSystem "c0_subexpr"
  let mut e := FC.Head.peelBlocksGet e0
  if isSubExprHead e then return e
  match fuel with
  | 0 => return e
  | fuel + 1 =>
    if e.isAppOfArity ``LeanQbe.T.loop1 6 then
      if let some u ← withDefault (unfoldDefinition? e) then return ← peelHeadExpr u fuel
    e := FC.Head.peelBlocksGet (← whnfCore e)
    if isSubExprHead e then return e
    if let some u ← withDefault (unfoldDefinition? e) then return ← peelHeadExpr u fuel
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

private def extractStrLit? (e : Lean.Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .lit (.strVal s) => return some s
  | _ =>
    match (← withDefault (whnf e)).consumeMData with
    | .lit (.strVal s) => return some s
    | _ => return none

private def extractCallTableName? (tblE : Lean.Expr) : MetaM (Option String) :=
  extractStrLit? (mkApp (mkConst ``LeanQbe.T.CallTable.name) tblE)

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

private def mkTyListExpr (tys : List Lean.Expr) : Lean.Expr :=
  let tyC := mkConst ``LeanQbe.T.Ty
  tys.foldr (mkApp3 (mkConst ``List.cons [.zero]) tyC) (mkApp (mkConst ``List.nil [.zero]) tyC)

private def mkValTupExpr (tys : List Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  let tyC := mkConst ``LeanQbe.T.Ty; let valC := mkConst ``LeanQbe.T.Val
  let rec go : List Lean.Expr → Nat → Lean.Expr
    | [], _ => mkConst ``Unit.unit
    | t :: ts, i =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkApp valC t)
        (mkApp3 (mkConst ``LeanQbe.T.Tup) tyC valC (mkTyListExpr ts)) elems[i]! (go ts (i + 1))
  go tys 0

private def mkTupValProj (fv : Lean.Expr) (tys : List Lean.Expr) (elemIdx : Nat) : Lean.Expr :=
  let tyC := mkConst ``LeanQbe.T.Ty; let valC := mkConst ``LeanQbe.T.Val
  let rec go (cur : Lean.Expr) : List Lean.Expr → Nat → Lean.Expr
    | t :: ts, 0 =>
      let tailTy := mkApp3 (mkConst ``LeanQbe.T.Tup) tyC valC (mkTyListExpr ts)
      mkApp3 (mkConst ``Prod.fst [.zero, .zero]) (mkApp valC t) tailTy cur
    | t :: ts, idx + 1 =>
      let tailTy := mkApp3 (mkConst ``LeanQbe.T.Tup) tyC valC (mkTyListExpr ts)
      let snd := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) (mkApp valC t) tailTy cur
      go snd ts idx
    | [], _ => cur
  go fv tys elemIdx

/-- Recursively reduce `Prod.fst` / `Prod.snd` / `.proj ``Prod` applied to explicit `Prod.mk`
everywhere in `e` (including inside continuation lambdas), DAG-memoized to avoid exponential
blowup on shared subexpressions. Strictly definitional (`rfl`). -/
private partial def reduceProdProjs (e : Lean.Expr) : Lean.Expr :=
  (go e).run' {}
where
  go (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr Lean.Expr) Lean.Expr := do
    if let some r := (← get)[e]? then
      return r
    let res ← match e with
      | .proj ``Prod 0 r => do
        let r' ← go r
        pure <| if r'.isAppOfArity ``Prod.mk 4 then r'.getArg! 2 else e.updateProj! r'
      | .proj ``Prod 1 r => do
        let r' ← go r
        pure <| if r'.isAppOfArity ``Prod.mk 4 then r'.getArg! 3 else e.updateProj! r'
      | .proj _ _ r => pure (e.updateProj! (← go r))
      | .mdata _ b => pure (e.updateMData! (← go b))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => pure (e.updateLetE! (← go t) (← go v) (← go b))
      | .app f a => do
        let fstOrSnd? : Option Bool :=
          match f with
          | .app (.app fn _) _ =>
            match fn.consumeMData.constName? with
            | some ``Prod.fst => some true
            | some ``Prod.snd => some false
            | _ => none
          | _ => none
        match fstOrSnd? with
        | some isFst =>
          let a' ← go a
          if a'.isAppOfArity ``Prod.mk 4 then
            pure (a'.getArg! (if isFst then 2 else 3))
          else
            pure (e.updateApp! (← go f) a')
        | none =>
          pure (e.updateApp! (← go f) (← go a))
      | _ => pure e
    modify fun m => m.insert e res
    return res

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
              let sub' := reduceProdProjs (sub.replaceFVar fv tupE)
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

private def isGenericLamBinderStr (s : String) : Bool :=
  s.isEmpty || s == "_" || s == "x" || s == "p" || s == "Js" || s == "_js" ||
    s == "snd" || s == "unit"

private partial def collectNestedLamNames (e0 : Lean.Expr) (depth : Nat)
    (acc : Array String) : MetaM (Array String) := do
  if depth == 0 then return acc
  let e := e0.consumeMData.headBeta
  match e with
  | .lam n _ b _ =>
    let s := n.eraseMacroScopes.toString
    let acc' :=
      if !n.isAnonymous && s != "_" && !acc.contains s then acc.push s else acc
    collectNestedLamNames b (depth - 1) acc'
  | _ =>
    if let some ma ← Lean.Meta.matchMatcherApp? e (alsoCasesOn := true) then
      if let some alt := ma.alts[0]? then
        return ← collectNestedLamNames alt (depth - 1) acc
    return acc

private def extractLamBinderNames (lamE : Lean.Expr) : MetaM (Array String) :=
  collectNestedLamNames lamE 12 #[]

private def openLamRaw {α : Type} (lamE : Lean.Expr) (fallback : Name)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  let lamC := lamE.consumeMData.headBeta
  let pickName (n : Name) : MetaM Name := do
    let s := n.eraseMacroScopes.toString
    if !n.isAnonymous && !isGenericLamBinderStr s then return n
    let ns ← extractLamBinderNames lamC
    if let some first := ns.find? (!isGenericLamBinderStr ·) then
      return Name.mkSimple first
    return if n.isAnonymous then fallback else n
  match lamC with
  | .lam n d b bi =>
    let nm ← pickName n
    withLocalDecl nm bi d fun x => k x (mkApp lamE x) (b.instantiate1 x)
  | _ =>
    let .forallE n d _ bi ← withDefault (whnf (← inferType lamC))
      | throwError "c0_subexpr: expected continuation, got{indentExpr lamC}"
    let nm ← pickName n
    withLocalDecl nm bi d fun x =>
      k x (mkApp lamE x) (mkApp lamC x)

/-- Lookahead: does following straight-line `let_`/`roAddr`/`load`/`store`/`call`/`callTable`
from `e0` reach a target `Expr` head (`targetConst` with `targetArity`)? -/
private partial def hasStraightLineTarget (targetConst : Name) (targetArity : Nat)
    (e0 : Lean.Expr) : MetaM Bool := do
  let cur ← peelHeadExpr e0
  if cur.isAppOfArity targetConst targetArity then return true
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    openLam (cur.getArg! 5) `x fun _ b => hasStraightLineTarget targetConst targetArity b
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    openLam (cur.getArg! 4) `p fun _ b => hasStraightLineTarget targetConst targetArity b
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    hasStraightLineTarget targetConst targetArity (cur.getArg! 6)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    openLam (cur.getArg! 7) `x fun _ b => hasStraightLineTarget targetConst targetArity b
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    openLam (cur.getArg! 8) `x fun _ b => hasStraightLineTarget targetConst targetArity b
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    openLam (cur.getArg! 7) `res fun _ b => hasStraightLineTarget targetConst targetArity b
  else
    return false

private def hasStraightLineGroup (e0 : Lean.Expr) : MetaM Bool :=
  hasStraightLineTarget ``LeanQbe.T.Expr.group 6 e0

private def hasStraightLineStackalloc (e0 : Lean.Expr) : MetaM Bool :=
  hasStraightLineTarget ``LeanQbe.T.Expr.stackalloc 8 e0

/-! ### Semantic V2 Anchor Resolution (`to_bind`, `to_block`/`body "name"`, `to_loop`,
`after_call`, `to_jnz_on`) -/

private def matchBinderNameStr (cand target : String) : Bool :=
  cand == target || (cand.endsWith "__pin" && (cand.dropEnd 5).toString == target)

private def nodeBindMatch? (cur : Lean.Expr) (target : String) : MetaM (Option SubStep) := do
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
    if (← extractLamBinderNames (cur.getArg! 5)).any (matchBinderNameStr · target) then
      return some (.letSkip 1)
    return none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    if (← extractLamBinderNames (cur.getArg! 5)).any (matchBinderNameStr · target) then
      return some (.loadSkip 1)
    return none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    if (← extractLamBinderNames (cur.getArg! 4)).any (matchBinderNameStr · target) then
      return some (.roAddrSkip 1)
    return none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    if (← extractLamBinderNames (cur.getArg! 7)).any (matchBinderNameStr · target) then
      return some (.callSkip 1)
    return none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    if (← extractLamBinderNames (cur.getArg! 8)).any (matchBinderNameStr · target) then
      return some (.callTableSkip 1)
    return none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    if (← extractLamBinderNames (cur.getArg! 7)).any (matchBinderNameStr · target) then
      return some (.stackSkip 1)
    else if (← extractLamBinderNames (cur.getArg! 6)).any (matchBinderNameStr · target) then
      return some .stackBody
    return none
  else return none

private def straightStepOf? (cur : Lean.Expr) : Option SubStep :=
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then some (.letSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then some (.roAddrSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then some (.loadSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then some (.storeSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then some (.callSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then some (.callTableSkip 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then some (.stackSkip 1)
  else none

private def isTerminalLeaf (e0 : Lean.Expr) : MetaM Bool := do
  let cur ← peelHeadExpr e0
  return cur.isAppOf ``LeanQbe.T.Expr.ret || cur.isAppOf ``LeanQbe.T.Expr.exit ||
    cur.isAppOf ``LeanQbe.T.Expr.hlt || cur.isAppOf ``LeanQbe.T.Expr.jump

private def isLoopGroup (cur : Lean.Expr) : MetaM Bool := do
  unless cur.isAppOfArity ``LeanQbe.T.Expr.group 6 do return false
  openLam (cur.getArg! 4) `Js fun js blks => return blks.containsFVar js.fvarId!

private partial def countReachableLoops (cap : Nat) (e0 : Lean.Expr) (fuel : Nat := 256) :
    MetaM Nat := do
  if cap == 0 || fuel == 0 then return 0
  let cur ← peelHeadExpr e0
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    openLam (cur.getArg! 5) `x fun _ b => countReachableLoops cap b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    openLam (cur.getArg! 4) `ro fun _ b => countReachableLoops cap b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    countReachableLoops cap (cur.getArg! 6) (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    openLam (cur.getArg! 7) `r fun _ b => countReachableLoops cap b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    openLam (cur.getArg! 8) `r fun _ b => countReachableLoops cap b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    openLam (cur.getArg! 7) `res fun _ b => countReachableLoops cap b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
    let kT ← countReachableLoops cap (cur.getArg! 4) (fuel - 1)
    if kT ≥ cap then return cap
    let kE ← countReachableLoops (cap - kT) (cur.getArg! 5) (fuel - 1)
    return min cap (kT + kE)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
    let isLp ← isLoopGroup cur
    let self := if isLp then 1 else 0
    if self ≥ cap then return cap
    let rem1 := cap - self
    let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops rem1 b (fuel - 1)
    if kEntry ≥ rem1 then return cap
    let rem2 := rem1 - kEntry
    let kBody ← openLam (cur.getArg! 4) `Js fun _ blks0 => do
      let blksP ← peelBlocksCons blks0
      if blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
        openLam (blksP.getArg! 5) `xs fun _ b => countReachableLoops rem2 b (fuel - 1)
      else return 0
    return min cap (self + kEntry + kBody)
  else
    return 0

private partial def hasGuardedCall (sym? : Option String) (e0 : Lean.Expr) (fuel : Nat := 256) :
    MetaM Bool := do
  if fuel == 0 then return false
  let cur ← peelHeadExpr e0
  if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    let matched ← match sym? with
      | none => pure true
      | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
    if matched then return true
    openLam (cur.getArg! 7) `r fun _ b => hasGuardedCall sym? b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    openLam (cur.getArg! 5) `x fun _ b => hasGuardedCall sym? b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    openLam (cur.getArg! 4) `ro fun _ b => hasGuardedCall sym? b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    hasGuardedCall sym? (cur.getArg! 6) (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    openLam (cur.getArg! 8) `r fun _ b => hasGuardedCall sym? b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    openLam (cur.getArg! 7) `res fun _ b => hasGuardedCall sym? b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
    return (← hasGuardedCall sym? (cur.getArg! 4) (fuel - 1)) ||
      (← hasGuardedCall sym? (cur.getArg! 5) (fuel - 1))
  else
    return false

private partial def hasGuardedBind (target : String) (e0 : Lean.Expr) (fuel : Nat := 256) :
    MetaM Bool := do
  if fuel == 0 then return false
  let cur ← peelHeadExpr e0
  if (← nodeBindMatch? cur target).isSome then return true
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    openLam (cur.getArg! 5) `x fun _ b => hasGuardedBind target b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    openLam (cur.getArg! 4) `ro fun _ b => hasGuardedBind target b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    hasGuardedBind target (cur.getArg! 6) (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    openLam (cur.getArg! 7) `r fun _ b => hasGuardedBind target b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    openLam (cur.getArg! 8) `r fun _ b => hasGuardedBind target b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    let inBody ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
      openLam bodyP `done fun _ b => hasGuardedBind target b (fuel - 1)
    if inBody then return true
    openLam (cur.getArg! 7) `res fun _ b => hasGuardedBind target b (fuel - 1)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
    return (← hasGuardedBind target (cur.getArg! 4) (fuel - 1)) ||
      (← hasGuardedBind target (cur.getArg! 5) (fuel - 1))
  else
    return false

private def resolveBlockIndex (grpCur : Lean.Expr) (name : String) : MetaM Nat := do
  unless grpCur.isAppOfArity ``LeanQbe.T.Expr.group 6 do
    throwError "c0_subexpr: expected `Expr.group` for block `{name}`, got{indentExpr grpCur}"
  if let some idx := name.toNat? then return idx
  let bodies := grpCur.getArg! 4
  let kLam := grpCur.getArg! 5
  let filterGeneric (ns : Array String) : Array String :=
    ns.filter (!isGenericLamBinderStr ·)
  let bLbls := filterGeneric (← extractLamBinderNames bodies)
  let kLbls := filterGeneric (← extractLamBinderNames kLam)
  let lbls := if !bLbls.isEmpty then bLbls else kLbls
  openLam bodies `Js fun _ blks0 => do
    let mut curBlks := blks0
    let mut idx := 0
    while true do
      let blksP ← peelBlocksCons curBlks
      unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do break
      if lbls[idx]? == some name then return idx
      let bLam := blksP.getArg! 5
      if (← extractLamBinderNames bLam).any (matchBinderNameStr · name) then return idx
      curBlks := blksP.getArg! 6
      idx := idx + 1
    throwError "c0_subexpr: no block matching `{name}` in `Expr.group` ({idx} block(s))"

private partial def exprMentionsVarName (letOps : Std.HashMap FVarId Lean.Expr)
    (target : String) (e : Lean.Expr) (depth : Nat := 5) : MetaM Bool := do
  let lctx ← getLCtx
  let fids := (collectFVars {} e).fvarIds
  for fid in fids do
    if let some d := lctx.find? fid then
      let nm := d.userName.eraseMacroScopes.toString
      if matchBinderNameStr nm target then return true
    if depth > 0 then
      if let some opE := letOps[fid]? then
        if ← exprMentionsVarName letOps target opE (depth - 1) then return true
  return false

/-- Expand a semantic V2 `SubStep` (`to_bind`, `body "name"`, `to_block`, `to_loop`, `after_call`,
`to_jnz_on`) at `cur0` into primitive `SubStep`s prepended onto `rest`, or `none` if `step` is
already a primitive step. -/
private def expandSemanticSubStep? (letOps : Std.HashMap FVarId Lean.Expr)
    (cur0 : Lean.Expr) (step : SubStep) (rest : List SubStep) :
    MetaM (Option (List SubStep)) := do
  match step with
  | .bodyName name =>
    let cur ← peelHeadExpr cur0
    let idx ← resolveBlockIndex cur name
    return some (.body idx :: rest)
  | .toBlock name? idx =>
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      let bIdx ← match name? with
        | some nm => resolveBlockIndex cur nm
        | none => pure idx
      return some (.body bIdx :: rest)
    else
      return some (.toGroup 1 :: .toBlock name? idx :: rest)
  | .toBind name n =>
    let cur ← peelHeadExpr cur0
    if let some sNow ← nodeBindMatch? cur name then
      if n ≤ 1 then return some (sNow :: rest)
      else return some (sNow :: .toBind name (n - 1) :: rest)
    if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      let inBody ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
        openLam bodyP `done fun _ b => hasGuardedBind name b
      if inBody then return some (.stackBody :: .toBind name n :: rest)
      else return some (.stackSkip 1 :: .toBind name n :: rest)
    if let some sNow := straightStepOf? cur then
      return some (sNow :: .toBind name n :: rest)
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let tHas ← hasGuardedBind name (cur.getArg! 4)
      let eHas ← hasGuardedBind name (cur.getArg! 5)
      if tHas && !eHas then return some (.jnzT :: .toBind name n :: rest)
      if !tHas && eHas then return some (.jnzF :: .toBind name n :: rest)
    throwError "c0_subexpr: `to_bind \"{name}\"` hit non-matching branch/leaf{indentExpr cur}"
  | .toLoop n =>
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      if ← isLoopGroup cur then
        if n ≤ 1 then return some rest
        let rem := n - 1
        let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops rem b
        if rem ≤ kEntry then return some (.entry :: .toLoop rem :: rest)
        else return some (.body 0 :: .toLoop (rem - kEntry) :: rest)
      else
        let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops n b
        if n ≤ kEntry then return some (.entry :: .toLoop n :: rest)
        else return some (.body 0 :: .toLoop (n - kEntry) :: rest)
    if let some sNow := straightStepOf? cur then
      return some (sNow :: .toLoop n :: rest)
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let kT ← countReachableLoops n (cur.getArg! 4)
      if n ≤ kT then return some (.jnzT :: .toLoop n :: rest)
      let kE ← countReachableLoops (n - kT) (cur.getArg! 5)
      if n - kT ≤ kE then return some (.jnzF :: .toLoop (n - kT) :: rest)
    throwError "c0_subexpr: `to_loop {n}` could not locate target loop from{indentExpr cur}"
  | .afterCall sym? n =>
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then return some (.callSkip 1 :: rest)
        else return some (.callSkip 1 :: .afterCall sym? (n - 1) :: rest)
      else
        return some (.callSkip 1 :: .afterCall sym? n :: rest)
    if let some sNow := straightStepOf? cur then
      return some (sNow :: .afterCall sym? n :: rest)
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let tHas ← hasGuardedCall sym? (cur.getArg! 4)
      let eHas ← hasGuardedCall sym? (cur.getArg! 5)
      if tHas && !eHas then return some (.jnzT :: .afterCall sym? n :: rest)
      if !tHas && eHas then return some (.jnzF :: .afterCall sym? n :: rest)
    let lbl := match sym? with | some s => s!"after_call \"{s}\"" | none => "after_call"
    throwError "c0_subexpr: `{lbl}` hit non-straight-line node{indentExpr cur}"
  | .toJnzOn varName n =>
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let pickContArm : MetaM SubStep := do
        let tLeaf ← isTerminalLeaf (cur.getArg! 4)
        let eLeaf ← isTerminalLeaf (cur.getArg! 5)
        return if !tLeaf && eLeaf then .jnzT else .jnzF
      if ← exprMentionsVarName letOps varName (cur.getArg! 3) then
        if n ≤ 1 then return some rest
        return some ((← pickContArm) :: .toJnzOn varName (n - 1) :: rest)
      else
        return some ((← pickContArm) :: .toJnzOn varName n :: rest)
    if let some sNow := straightStepOf? cur then
      return some (sNow :: .toJnzOn varName n :: rest)
    throwError "c0_subexpr: `to_jnz_on \"{varName}\"` hit non-straight-line node{indentExpr cur}"
  | _ => return none

/-- Tracked projection step along the walk from root to target, allowing compact chunked `Eq.refl`
proofs for concrete C0 IR while preserving step-by-step `congrArg` fallback for polymorphic `Expr`.
-/
private structure WalkTrace where
  wrapFns : Array Lean.Expr := #[]
  /-- Periodic `(lhsAtCkpt, curAtCkpt, idxInWrapFns)` checkpoints for chunked `Eq.refl` proofs. -/
  ckpts : Array (Lean.Expr × Lean.Expr × Nat) := #[]
  /-- Bound `Expr.let_` operation payloads keyed by continuation binder `FVarId` for `to_jnz_on`. -/
  letOps : Std.HashMap FVarId Lean.Expr := {}

private def recordWrap (tr : WalkTrace) (wrapFn lhsNext nextCur : Lean.Expr) : WalkTrace :=
  let wfs := tr.wrapFns.push wrapFn
  let ckpts :=
    if wfs.size % 16 == 0 then tr.ckpts.push (lhsNext, nextCur, wfs.size) else tr.ckpts
  { tr with wrapFns := wfs, ckpts }

private partial def walkSubSteps (steps : List SubStep) (cur0 lhsWrapped pfSoFar : Lean.Expr)
    (bs : Array Lean.Expr) (tr : WalkTrace)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → Array Lean.Expr → WalkTrace → MetaM Unit) :
    MetaM Unit := do
  let valC := mkConst ``LeanQbe.T.Val
  let contC := mkConst ``LeanQbe.T.Cont
  let expectHead (c : Name) (ar : Nat) : MetaM Lean.Expr := do
    let cur ← peelHeadExpr cur0
    unless cur.isAppOfArity c ar do throwError "c0_subexpr: expected `{c}`, got{indentExpr cur}"
    return cur
  let stepLet (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let tsE := cur.getArg! 3
    let op := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw kLam `p fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprLetK) valC contC rsE tsE x
      let hStep := mkAppN (mkConst ``exprLetK_let) #[valC, contC, rsE, tsE, op, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      let tr' := { recordWrap tr wrapFn lhsNext nextCur with
        letOps := tr.letOps.insert x.fvarId! op }
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x) tr' k
  let stepRoAddr (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let symE := cur.getArg! 3; let kLam := cur.getArg! 4
    openLamRaw kLam `ro fun x nextRaw nextCur => do
      let wrapFn := mkApp4 (mkConst ``exprRoAddrK) valC contC rsE x
      let hStep := mkAppN (mkConst ``exprRoAddrK_roAddr) #[valC, contC, rsE, symE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x)
        (recordWrap tr wrapFn lhsNext nextCur) k
  let stepLoad (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let tE := cur.getArg! 3
    let aE := cur.getArg! 4; let kLam := cur.getArg! 5
    openLamRaw kLam `ld fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprLoadK) valC contC rsE tE x
      let hStep := mkAppN (mkConst ``exprLoadK_load) #[valC, contC, rsE, tE, aE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x)
        (recordWrap tr wrapFn lhsNext nextCur) k
  let stepStore (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let tE := cur.getArg! 3
    let vE := cur.getArg! 4; let aE := cur.getArg! 5; let nextCur := cur.getArg! 6
    let wrapFn := mkApp3 (mkConst ``exprStoreK) valC contC rsE
    let hStep := mkAppN (mkConst ``exprStoreK_store) #[valC, contC, rsE, tE, vE, aE, nextCur]
    let (lhsNext, pfNext) ←
      liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextCur nextCur
    walkSubSteps nextSteps nextCur lhsNext pfNext bs
      (recordWrap tr wrapFn lhsNext nextCur) k
  let stepCall (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let fE := cur.getArg! 3
    let asE := cur.getArg! 4; let bsE := cur.getArg! 5
    let argsE := cur.getArg! 6; let kLam := cur.getArg! 7; let hintE := cur.getArg! 8
    openLamRaw kLam `r fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprCallK) valC contC rsE bsE x
      let hStep :=
        mkAppN (mkConst ``exprCallK_call)
          #[valC, contC, rsE, fE, asE, bsE, hintE, argsE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x)
        (recordWrap tr wrapFn lhsNext nextCur) k
  let stepCallTable (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let tblE := cur.getArg! 3
    let asE := cur.getArg! 4; let bsE := cur.getArg! 5
    let idxE := cur.getArg! 6; let argsE := cur.getArg! 7; let kLam := cur.getArg! 8
    openLamRaw kLam `r fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprCallTableK) valC contC rsE bsE x
      let hStep :=
        mkAppN (mkConst ``exprCallTableK_callTable)
          #[valC, contC, rsE, tblE, asE, bsE, idxE, argsE, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x)
        (recordWrap tr wrapFn lhsNext nextCur) k
  let stepStackK (cur : Lean.Expr) (nextSteps : List SubStep) : MetaM Unit := do
    let rsE := cur.getArg! 2; let szE := cur.getArg! 3; let alE := cur.getArg! 4
    let tsE := cur.getArg! 5; let bodyLam := cur.getArg! 6; let kLam := cur.getArg! 7
    openLamRaw kLam `res fun x nextRaw nextCur => do
      let wrapFn := mkApp5 (mkConst ``exprStackallocK) valC contC rsE tsE x
      let hStep :=
        mkAppN (mkConst ``exprStackallocK_stackalloc)
          #[valC, contC, rsE, tsE, szE, alE, bodyLam, kLam, x]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x)
        (recordWrap tr wrapFn lhsNext nextCur) k
  let stepStraight (cur : Lean.Expr) (nextSteps : List SubStep) (label : String) : MetaM Unit := do
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then stepLet cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then stepRoAddr cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then stepLoad cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then stepStore cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then stepCall cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then stepCallTable cur nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then stepStackK cur nextSteps
    else throwError "c0_subexpr: `{label}` hit non-straight-line node{indentExpr cur}"
  match steps with
  | [] => k cur0 lhsWrapped pfSoFar bs tr
  | .letSkip 0 :: r | .roAddrSkip 0 :: r | .loadSkip 0 :: r | .storeSkip 0 :: r
  | .callSkip 0 :: r | .callTableSkip 0 :: r | .stackSkip 0 :: r =>
    walkSubSteps r cur0 lhsWrapped pfSoFar bs tr k
  | .letSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.let_ 6
    stepLet cur (.letSkip n :: r)
  | .roAddrSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.roAddr 5
    stepRoAddr cur (.roAddrSkip n :: r)
  | .loadSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.load 6
    stepLoad cur (.loadSkip n :: r)
  | .storeSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.store 7
    stepStore cur (.storeSkip n :: r)
  | .callSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.call 9
    stepCall cur (.callSkip n :: r)
  | .callTableSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.callTable 9
    stepCallTable cur (.callTableSkip n :: r)
  | .stackSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    stepStackK cur (.stackSkip n :: r)
  | .stackBody :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    let rsE := cur.getArg! 2; let szE := cur.getArg! 3; let alE := cur.getArg! 4
    let tsE := cur.getArg! 5; let bodyLam := cur.getArg! 6; let kLam := cur.getArg! 7
    openLamRaw bodyLam `sp fun p _ bodyP =>
      openLamRaw bodyP `done fun done _ nextCur => do
        let nextRaw := mkApp2 bodyLam p done
        let wrapFn := mkAppN (mkConst ``exprStackallocBody) #[valC, contC, rsE, tsE, p, done]
        let hStep := mkAppN (mkConst ``exprStackallocBody_stackalloc)
          #[valC, contC, rsE, tsE, szE, alE, bodyLam, kLam, p, done]
        let (lhsNext, pfNext) ←
          liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
        walkSubSteps r nextCur lhsNext pfNext ((bs.push p).push done)
          (recordWrap tr wrapFn lhsNext nextCur) k
  | .skip :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then stepLet cur (.skip :: r)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then stepRoAddr cur (.skip :: r)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then stepLoad cur (.skip :: r)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then stepStore cur (.skip :: r)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then stepCall cur (.skip :: r)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then stepCallTable cur (.skip :: r)
    else
      let pfNext ← mkStepPeelProof cur0 cur pfSoFar
      walkSubSteps r cur lhsWrapped pfNext bs tr k
  | .toGroup n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      if n ≤ 1 then
        let pfNext ← mkStepPeelProof cur0 cur pfSoFar
        walkSubSteps r cur lhsWrapped pfNext bs tr k
      else
        let entryHasGrp ← openLam (cur.getArg! 5) `Js fun _ b => hasStraightLineGroup b
        let nextStep := if entryHasGrp then SubStep.entry else SubStep.body 0
        walkSubSteps (nextStep :: .toGroup (n - 1) :: r) cur0 lhsWrapped pfSoFar bs tr k
    else
      stepStraight cur (.toGroup n :: r) "to_group"
  | .toJnz n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      if n ≤ 1 then
        let pfNext ← mkStepPeelProof cur0 cur pfSoFar
        walkSubSteps r cur lhsWrapped pfNext bs tr k
      else
        walkSubSteps (.jnzF :: .toJnz (n - 1) :: r) cur0 lhsWrapped pfSoFar bs tr k
    else
      stepStraight cur (.toJnz n :: r) "to_jnz"
  | .toRoAddr sym? n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then
          let pfNext ← mkStepPeelProof cur0 cur pfSoFar
          walkSubSteps r cur lhsWrapped pfNext bs tr k
        else
          stepRoAddr cur (.toRoAddr sym? (n - 1) :: r)
      else
        stepRoAddr cur (.toRoAddr sym? n :: r)
    else
      let lbl := match sym? with | some s => s!"to_roaddr \"{s}\"" | none => "to_roaddr"
      stepStraight cur (.toRoAddr sym? n :: r) lbl
  | .toCall sym? n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then
          let pfNext ← mkStepPeelProof cur0 cur pfSoFar
          walkSubSteps r cur lhsWrapped pfNext bs tr k
        else
          stepCall cur (.toCall sym? (n - 1) :: r)
      else
        stepCall cur (.toCall sym? n :: r)
    else
      let lbl := match sym? with | some s => s!"to_call \"{s}\"" | none => "to_call"
      stepStraight cur (.toCall sym? n :: r) lbl
  | .toCallTable sym? n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractCallTableName? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then
          let pfNext ← mkStepPeelProof cur0 cur pfSoFar
          walkSubSteps r cur lhsWrapped pfNext bs tr k
        else
          stepCallTable cur (.toCallTable sym? (n - 1) :: r)
      else
        stepCallTable cur (.toCallTable sym? n :: r)
    else
      let lbl := match sym? with | some s => s!"to_call_table \"{s}\"" | none => "to_call_table"
      stepStraight cur (.toCallTable sym? n :: r) lbl
  | .toStackalloc n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      if n ≤ 1 then
        let pfNext ← mkStepPeelProof cur0 cur pfSoFar
        walkSubSteps r cur lhsWrapped pfNext bs tr k
      else
        let bodyHasSA ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
          openLam bodyP `done fun _ b => hasStraightLineStackalloc b
        let nextStep := if bodyHasSA then SubStep.stackBody else SubStep.stackSkip 1
        walkSubSteps (nextStep :: .toStackalloc (n - 1) :: r) cur0 lhsWrapped pfSoFar bs tr k
    else
      stepStraight cur (.toStackalloc n :: r) "to_stackalloc"
  | .toLoad n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      if n ≤ 1 then
        let pfNext ← mkStepPeelProof cur0 cur pfSoFar
        walkSubSteps r cur lhsWrapped pfNext bs tr k
      else
        stepLoad cur (.toLoad (n - 1) :: r)
    else
      stepStraight cur (.toLoad n :: r) "to_load"
  | .toStore n :: r => do
    let cur ← peelHeadExpr cur0
    if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      if n ≤ 1 then
        let pfNext ← mkStepPeelProof cur0 cur pfSoFar
        walkSubSteps r cur lhsWrapped pfNext bs tr k
      else
        stepStore cur (.toStore (n - 1) :: r)
    else
      stepStraight cur (.toStore n :: r) "to_store"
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
    walkSubSteps r nextCur lhsNext pfNext bs (recordWrap tr wrapFn lhsNext nextCur) k
  | .group :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    let pfNext ← mkStepPeelProof cur0 cur pfSoFar
    walkSubSteps r cur lhsWrapped pfNext bs tr k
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
      walkSubSteps r nextCur lhsNext pfNext (bs.push js)
        (recordWrap tr wrapFn lhsNext nextCur) k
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
        walkSubSteps r nextCur lhsNext pfNext ((bs.push js).push xs)
          (recordWrap tr wrapFn lhsNext nextCur) k
  | s :: r => do
    let some expanded ← expandSemanticSubStep? tr.letOps cur0 s r
      | throwError "c0_subexpr: unhandled step"
    let cur ← peelHeadExpr cur0
    let pfNext ← mkStepPeelProof cur0 cur pfSoFar
    walkSubSteps expanded cur lhsWrapped pfNext bs tr k

/-- How an inner binder (bound inside the sliced sub-expression above a `cut` site) is passed
as an argument to the continuation-hole parameter `k_i`. -/
private inductive CutArgSpec where
  | whole (innerIdx : Nat)
  | proj (innerIdx : Nat) (elemIdx : Nat) (tys : List Lean.Expr)

private def materializeCutArg (innerBs : Array Lean.Expr) : CutArgSpec → Lean.Expr
  | .whole idx => innerBs[idx]!
  | .proj idx elemIdx tys => mkTupValProj innerBs[idx]! tys elemIdx

/-- Flatten used `innerBs` appearing in `target`, returning `(holeTy, actualVal, argSpecs)`.
All `innerBs` are abstracted out of `holeTy` and `actualVal` so both live in the outer context. -/
private partial def flattenInnerBinders (isRaw : Bool) (innerBs : Array Lean.Expr) (idx : Nat)
    (target : Lean.Expr) (accVars : Array Lean.Expr) (accSpecs : Array CutArgSpec) :
    MetaM (Lean.Expr × Lean.Expr × Array CutArgSpec) := do
  if idx ≥ innerBs.size then
    let targetTy ← inferType target
    let holeTy ← mkForallFVars accVars targetTy
    let actualVal ← mkLambdaFVars accVars target
    return (holeTy, actualVal, accSpecs)
  let fv := innerBs[idx]!
  let id := fv.fvarId!
  if !target.containsFVar id then
    return ← flattenInnerBinders isRaw innerBs (idx + 1) target accVars accSpecs
  if !isRaw && allProjOccs id target then
    if let some tys ← isTupValTy? (← inferType fv) then
      if !tys.isEmpty then
        let rec mkXs (j : Nat) (xs : Array Lean.Expr) :
            List Lean.Expr → MetaM (Lean.Expr × Lean.Expr × Array CutArgSpec)
          | [] => do
            let tupE := mkValTupExpr tys xs
            let target' := reduceProdProjs (target.replaceFVar fv tupE)
            let mut vars' := accVars
            let mut specs' := accSpecs
            for k in [:xs.size] do
              let x := xs[k]!
              if target'.containsFVar x.fvarId! then
                vars' := vars'.push x
                specs' := specs'.push (.proj idx k tys)
            flattenInnerBinders isRaw innerBs (idx + 1) target' vars' specs'
          | t :: ts =>
            withLocalDeclD (Name.mkSimple s!"k_{idx}_{j}") (mkApp (mkConst ``LeanQbe.T.Val) t)
              fun x => mkXs (j + 1) (xs.push x) ts
        return ← mkXs 0 #[] tys
  flattenInnerBinders isRaw innerBs (idx + 1) target (accVars.push fv) (accSpecs.push (.whole idx))

/-- Pass 1 of `c0_subexpr_slice!`: descend `cutSteps` inside `e0` to locate the cut subterm and
compute `(holeTy, actualVal, argSpecs)` in the outer context. -/
private partial def inspectCutPath (holeName : Name) (isRaw : Bool) (steps : List SubStep)
    (e0 : Lean.Expr) (innerBs : Array Lean.Expr)
    (letOps : Std.HashMap FVarId Lean.Expr := {}) :
    MetaM (Lean.Expr × Lean.Expr × Array CutArgSpec) := do
  let expectHead (c : Name) (ar : Nat) : MetaM Lean.Expr := do
    let cur ← peelHeadExpr e0
    unless cur.isAppOfArity c ar do
      throwError "c0_subexpr_slice! (cut `{holeName}`): expected `{c}`, got{indentExpr cur}"
    return cur
  let goStraight (cur : Lean.Expr) (nextSteps : List SubStep) (label : String) := do
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      openLam (cur.getArg! 5) `p fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x)
          (letOps.insert x.fvarId! (cur.getArg! 4))
    else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
      openLam (cur.getArg! 4) `ro fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x) letOps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      openLam (cur.getArg! 5) `ld fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x) letOps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      inspectCutPath holeName isRaw nextSteps (cur.getArg! 6) innerBs letOps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      openLam (cur.getArg! 7) `r fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x) letOps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      openLam (cur.getArg! 8) `r fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x) letOps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      openLam (cur.getArg! 7) `res fun x b =>
        inspectCutPath holeName isRaw nextSteps b (innerBs.push x) letOps
    else
      throwError
        "c0_subexpr_slice! (cut `{holeName}`): `{label}` hit non-straight-line node{indentExpr cur}"
  match steps with
  | [] => flattenInnerBinders isRaw innerBs 0 e0 #[] #[]
  | .letSkip 0 :: r | .roAddrSkip 0 :: r | .loadSkip 0 :: r | .storeSkip 0 :: r
  | .callSkip 0 :: r | .callTableSkip 0 :: r | .stackSkip 0 :: r =>
    inspectCutPath holeName isRaw r e0 innerBs letOps
  | .letSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.let_ 6
    openLam (cur.getArg! 5) `p fun x b =>
      inspectCutPath holeName isRaw (.letSkip n :: r) b (innerBs.push x)
        (letOps.insert x.fvarId! (cur.getArg! 4))
  | .roAddrSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.roAddr 5
    openLam (cur.getArg! 4) `ro fun x b =>
      inspectCutPath holeName isRaw (.roAddrSkip n :: r) b (innerBs.push x) letOps
  | .loadSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.load 6
    openLam (cur.getArg! 5) `ld fun x b =>
      inspectCutPath holeName isRaw (.loadSkip n :: r) b (innerBs.push x) letOps
  | .storeSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.store 7
    inspectCutPath holeName isRaw (.storeSkip n :: r) (cur.getArg! 6) innerBs letOps
  | .callSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.call 9
    openLam (cur.getArg! 7) `r fun x b =>
      inspectCutPath holeName isRaw (.callSkip n :: r) b (innerBs.push x) letOps
  | .callTableSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.callTable 9
    openLam (cur.getArg! 8) `r fun x b =>
      inspectCutPath holeName isRaw (.callTableSkip n :: r) b (innerBs.push x) letOps
  | .stackSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    openLam (cur.getArg! 7) `res fun x b =>
      inspectCutPath holeName isRaw (.stackSkip n :: r) b (innerBs.push x) letOps
  | .stackBody :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    openLam (cur.getArg! 6) `sp fun p bodyP =>
      openLam bodyP `done fun done b =>
        inspectCutPath holeName isRaw r b ((innerBs.push p).push done) letOps
  | .skip :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.load 6 || cur.isAppOfArity ``LeanQbe.T.Expr.store 7 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.call 9 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      goStraight cur (.skip :: r) "skip"
    else
      inspectCutPath holeName isRaw r cur innerBs letOps
  | .toGroup n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
      else
        let entryHasGrp ← openLam (cur.getArg! 5) `Js fun _ b => hasStraightLineGroup b
        let nextStep := if entryHasGrp then SubStep.entry else SubStep.body 0
        inspectCutPath holeName isRaw (nextStep :: .toGroup (n - 1) :: r) cur innerBs letOps
    else
      goStraight cur (.toGroup n :: r) "to_group"
  | .toJnz n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
      else inspectCutPath holeName isRaw (.jnzF :: .toJnz (n - 1) :: r) cur innerBs letOps
    else
      goStraight cur (.toJnz n :: r) "to_jnz"
  | .toRoAddr sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
        else openLam (cur.getArg! 4) `ro fun x b =>
          inspectCutPath holeName isRaw (.toRoAddr sym? (n - 1) :: r) b (innerBs.push x) letOps
      else
        openLam (cur.getArg! 4) `ro fun x b =>
          inspectCutPath holeName isRaw (.toRoAddr sym? n :: r) b (innerBs.push x) letOps
    else
      goStraight cur (.toRoAddr sym? n :: r) "to_roaddr"
  | .toCall sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
        else openLam (cur.getArg! 7) `r fun x b =>
          inspectCutPath holeName isRaw (.toCall sym? (n - 1) :: r) b (innerBs.push x) letOps
      else
        openLam (cur.getArg! 7) `r fun x b =>
          inspectCutPath holeName isRaw (.toCall sym? n :: r) b (innerBs.push x) letOps
    else
      goStraight cur (.toCall sym? n :: r) "to_call"
  | .toCallTable sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractCallTableName? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
        else openLam (cur.getArg! 8) `r fun x b =>
          inspectCutPath holeName isRaw (.toCallTable sym? (n - 1) :: r) b (innerBs.push x) letOps
      else
        openLam (cur.getArg! 8) `r fun x b =>
          inspectCutPath holeName isRaw (.toCallTable sym? n :: r) b (innerBs.push x) letOps
    else
      goStraight cur (.toCallTable sym? n :: r) "to_call_table"
  | .toStackalloc n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
      else
        let bodyHasSA ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
          openLam bodyP `done fun _ b => hasStraightLineStackalloc b
        let nextStep := if bodyHasSA then SubStep.stackBody else SubStep.stackSkip 1
        inspectCutPath holeName isRaw (nextStep :: .toStackalloc (n - 1) :: r) cur innerBs letOps
    else
      goStraight cur (.toStackalloc n :: r) "to_stackalloc"
  | .toLoad n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
      else openLam (cur.getArg! 5) `ld fun x b =>
        inspectCutPath holeName isRaw (.toLoad (n - 1) :: r) b (innerBs.push x) letOps
    else
      goStraight cur (.toLoad n :: r) "to_load"
  | .toStore n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      if n ≤ 1 then inspectCutPath holeName isRaw r cur innerBs letOps
      else inspectCutPath holeName isRaw (.toStore (n - 1) :: r) (cur.getArg! 6) innerBs letOps
    else
      goStraight cur (.toStore n :: r) "to_store"
  | .jnzT :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    inspectCutPath holeName isRaw r (cur.getArg! 4) innerBs letOps
  | .jnzF :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    inspectCutPath holeName isRaw r (cur.getArg! 5) innerBs letOps
  | .group :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    inspectCutPath holeName isRaw r cur innerBs letOps
  | .entry :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    openLam (cur.getArg! 5) `Js fun js b =>
      inspectCutPath holeName isRaw r b (innerBs.push js) letOps
  | .body idx :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    openLam (cur.getArg! 4) `Js fun js blks0 => do
      let mut curBlks := blks0
      for _ in [:idx] do
        let blksP ← peelBlocksCons curBlks
        unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          throwError "c0_subexpr_slice! (cut `{holeName}`): block {idx} out of range"
        curBlks := blksP.getArg! 6
      let blksIdxP ← peelBlocksCons curBlks
      unless blksIdxP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
        throwError "c0_subexpr_slice! (cut `{holeName}`): block {idx} out of range"
      openLam (blksIdxP.getArg! 5) `xs fun xs b =>
        inspectCutPath holeName isRaw r b ((innerBs.push js).push xs) letOps
  | s :: r => do
    let some expanded ← expandSemanticSubStep? letOps e0 s r
      | throwError "c0_subexpr_slice! (cut `{holeName}`): unhandled step"
    let cur ← peelHeadExpr e0
    inspectCutPath holeName isRaw expanded cur innerBs letOps

/-- Pass 2 of `c0_subexpr_slice!`: descend `cutSteps` inside `e0` and rebuild every enclosing
constructor with the cut site replaced by `kFVar arg_1 ... arg_d`. -/
private partial def rewriteCutPath (holeName : Name) (kFVar : Lean.Expr)
    (argSpecs : Array CutArgSpec) (steps : List SubStep) (e0 : Lean.Expr)
    (innerBs : Array Lean.Expr) (letOps : Std.HashMap FVarId Lean.Expr := {}) :
    MetaM Lean.Expr := do
  let rebuildAppArg (cur : Lean.Expr) (argIdx : Nat) (newArg : Lean.Expr) : Lean.Expr :=
    mkAppN cur.getAppFn (cur.getAppArgs.set! argIdx newArg)
  let rewriteLamArg (cur : Lean.Expr) (argIdx : Nat) (fallback : Name)
      (nextSteps : List SubStep) (op? : Option Lean.Expr := none) : MetaM Lean.Expr := do
    let lamE := cur.getArg! argIdx
    let newLam ← openLam lamE fallback fun x b => do
      let letOps' := match op? with | some op => letOps.insert x.fvarId! op | none => letOps
      let b' ← rewriteCutPath holeName kFVar argSpecs nextSteps b (innerBs.push x) letOps'
      mkLambdaFVars #[x] b'
    return rebuildAppArg cur argIdx newLam
  let goStraight (cur : Lean.Expr) (nextSteps : List SubStep) (label : String) := do
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      rewriteLamArg cur 5 `p nextSteps (some (cur.getArg! 4))
    else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then rewriteLamArg cur 4 `ro nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then rewriteLamArg cur 5 `ld nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let b' ← rewriteCutPath holeName kFVar argSpecs nextSteps (cur.getArg! 6) innerBs letOps
      return rebuildAppArg cur 6 b'
    else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then rewriteLamArg cur 7 `r nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then rewriteLamArg cur 8 `r nextSteps
    else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then rewriteLamArg cur 7 `res nextSteps
    else
      throwError
        "c0_subexpr_slice! (cut `{holeName}`): `{label}` hit non-straight-line node{indentExpr cur}"
  let expectHead (c : Name) (ar : Nat) : MetaM Lean.Expr := do
    let cur ← peelHeadExpr e0
    unless cur.isAppOfArity c ar do
      throwError "c0_subexpr_slice! (cut `{holeName}`): expected `{c}`, got{indentExpr cur}"
    return cur
  match steps with
  | [] => return mkAppN kFVar (argSpecs.map (materializeCutArg innerBs))
  | .letSkip 0 :: r | .roAddrSkip 0 :: r | .loadSkip 0 :: r | .storeSkip 0 :: r
  | .callSkip 0 :: r | .callTableSkip 0 :: r | .stackSkip 0 :: r =>
    rewriteCutPath holeName kFVar argSpecs r e0 innerBs letOps
  | .letSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.let_ 6
    rewriteLamArg cur 5 `p (.letSkip n :: r) (some (cur.getArg! 4))
  | .roAddrSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.roAddr 5
    rewriteLamArg cur 4 `ro (.roAddrSkip n :: r)
  | .loadSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.load 6
    rewriteLamArg cur 5 `ld (.loadSkip n :: r)
  | .storeSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.store 7
    let b' ← rewriteCutPath holeName kFVar argSpecs (.storeSkip n :: r) (cur.getArg! 6)
      innerBs letOps
    return rebuildAppArg cur 6 b'
  | .callSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.call 9
    rewriteLamArg cur 7 `r (.callSkip n :: r)
  | .callTableSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.callTable 9
    rewriteLamArg cur 8 `r (.callTableSkip n :: r)
  | .stackSkip (n + 1) :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    rewriteLamArg cur 7 `res (.stackSkip n :: r)
  | .stackBody :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.stackalloc 8
    let newBody ← openLam (cur.getArg! 6) `sp fun p bodyP => do
      let inner ← openLam bodyP `done fun done b => do
        let b' ← rewriteCutPath holeName kFVar argSpecs r b ((innerBs.push p).push done) letOps
        mkLambdaFVars #[done] b'
      mkLambdaFVars #[p] inner
    return rebuildAppArg cur 6 newBody
  | .skip :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.load 6 || cur.isAppOfArity ``LeanQbe.T.Expr.store 7 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.call 9 ||
       cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      goStraight cur (.skip :: r) "skip"
    else
      rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
  | .toGroup n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
      else
        let entryHasGrp ← openLam (cur.getArg! 5) `Js fun _ b => hasStraightLineGroup b
        let nextStep := if entryHasGrp then SubStep.entry else SubStep.body 0
        rewriteCutPath holeName kFVar argSpecs (nextStep :: .toGroup (n - 1) :: r) cur
          innerBs letOps
    else
      goStraight cur (.toGroup n :: r) "to_group"
  | .toJnz n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
      else
        rewriteCutPath holeName kFVar argSpecs (.jnzF :: .toJnz (n - 1) :: r) cur innerBs letOps
    else
      goStraight cur (.toJnz n :: r) "to_jnz"
  | .toRoAddr sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
        else rewriteLamArg cur 4 `ro (.toRoAddr sym? (n - 1) :: r)
      else
        rewriteLamArg cur 4 `ro (.toRoAddr sym? n :: r)
    else
      goStraight cur (.toRoAddr sym? n :: r) "to_roaddr"
  | .toCall sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
        else rewriteLamArg cur 7 `r (.toCall sym? (n - 1) :: r)
      else
        rewriteLamArg cur 7 `r (.toCall sym? n :: r)
    else
      goStraight cur (.toCall sym? n :: r) "to_call"
  | .toCallTable sym? n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractCallTableName? (cur.getArg! 3)) == some s)
      if matched then
        if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
        else rewriteLamArg cur 8 `r (.toCallTable sym? (n - 1) :: r)
      else
        rewriteLamArg cur 8 `r (.toCallTable sym? n :: r)
    else
      goStraight cur (.toCallTable sym? n :: r) "to_call_table"
  | .toStackalloc n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
      else
        let bodyHasSA ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
          openLam bodyP `done fun _ b => hasStraightLineStackalloc b
        let nextStep := if bodyHasSA then SubStep.stackBody else SubStep.stackSkip 1
        rewriteCutPath holeName kFVar argSpecs (nextStep :: .toStackalloc (n - 1) :: r) cur
          innerBs letOps
    else
      goStraight cur (.toStackalloc n :: r) "to_stackalloc"
  | .toLoad n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
      else rewriteLamArg cur 5 `ld (.toLoad (n - 1) :: r)
    else
      goStraight cur (.toLoad n :: r) "to_load"
  | .toStore n :: r => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      if n ≤ 1 then rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
      else
        let b' ← rewriteCutPath holeName kFVar argSpecs (.toStore (n - 1) :: r)
          (cur.getArg! 6) innerBs letOps
        return rebuildAppArg cur 6 b'
    else
      goStraight cur (.toStore n :: r) "to_store"
  | .jnzT :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    let t' ← rewriteCutPath holeName kFVar argSpecs r (cur.getArg! 4) innerBs letOps
    return rebuildAppArg cur 4 t'
  | .jnzF :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.jnz 6
    let e' ← rewriteCutPath holeName kFVar argSpecs r (cur.getArg! 5) innerBs letOps
    return rebuildAppArg cur 5 e'
  | .group :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps
  | .entry :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    rewriteLamArg cur 5 `Js r
  | .body idx :: r => do
    let cur ← expectHead ``LeanQbe.T.Expr.group 6
    let newBodies ← openLam (cur.getArg! 4) `Js fun js blks0 => do
      let rec goBlks (rem : Nat) (curBlks : Lean.Expr) : MetaM Lean.Expr := do
        let blksP ← peelBlocksCons curBlks
        unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          throwError "c0_subexpr_slice! (cut `{holeName}`): block {idx} out of range"
        match rem with
        | 0 =>
          let newB ← openLam (blksP.getArg! 5) `xs fun xs b => do
            let b' ← rewriteCutPath holeName kFVar argSpecs r b ((innerBs.push js).push xs) letOps
            mkLambdaFVars #[xs] b'
          return rebuildAppArg blksP 5 newB
        | m + 1 =>
          let tail' ← goBlks m (blksP.getArg! 6)
          return rebuildAppArg blksP 6 tail'
      let blks' ← goBlks idx blks0
      mkLambdaFVars #[js] blks'
    return rebuildAppArg cur 4 newBodies
  | s :: r => do
    let some expanded ← expandSemanticSubStep? letOps e0 s r
      | throwError "c0_subexpr_slice! (cut `{holeName}`): unhandled step"
    let cur ← peelHeadExpr e0
    rewriteCutPath holeName kFVar argSpecs expanded cur innerBs letOps

private partial def applyCuts (cuts : List (Name × List SubStep × Bool)) (curSub : Lean.Expr)
    (kFVars actualVals : Array Lean.Expr)
    (k : Lean.Expr → Array Lean.Expr → Array Lean.Expr → MetaM Unit) : MetaM Unit := do
  match cuts with
  | [] => k curSub kFVars actualVals
  | (holeName, cutSteps, isRaw) :: rest => do
    let (holeTy, actualVal, argSpecs) ← inspectCutPath holeName isRaw cutSteps curSub #[]
    withLocalDeclD holeName holeTy fun kFVar => do
      let curSub' ← rewriteCutPath holeName kFVar argSpecs cutSteps curSub #[]
      applyCuts rest curSub' (kFVars.push kFVar) (actualVals.push actualVal) k

private def buildRawEqBinders (rawBs : Array Lean.Expr)
    (pMap : Array (FVarId × Lean.Expr × Array Lean.Expr)) : Array Lean.Expr :=
  Id.run do
    let mut out : Array Lean.Expr := #[]
    for fv in rawBs do
      match pMap.find? (·.1 == fv.fvarId!) with
      | some (_, _, xs) => out := out ++ xs
      | none => out := out.push fv
    return out

private def tryDefEqRefl (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if a == b then
    return some (← mkEqRefl a)
  let ok ← withoutModifyingState do
    try isDefEq a b catch _ => return false
  if ok then
    return some (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b))
  return none

private def applyWrapRange (wfs : Array Lean.Expr) (lo hi : Nat) (e : Lean.Expr) : Lean.Expr :=
  Id.run do
    let mut acc := e
    for i in [lo:hi] do
      acc := mkApp wfs[i]! acc
    return acc

/-- Try to build an `O(1)` (`Eq.refl`) or `O(depth / 16)` chunked `Eq.refl` proof of `lhs = rhs`
instead of an `O(depth × AST)` step-by-step `congrArg` chain. Falls back to `pfFallback` if
any step is polymorphic (cannot reduce via `isDefEq`). -/
private def buildCompactEqProof (tr : WalkTrace) (froms tos : Array Lean.Expr)
    (lhsSubst rhs pfFallback : Lean.Expr) : MetaM Lean.Expr := do
  if tr.wrapFns.size ≤ 20 then
    if let some pf ← tryDefEqRefl lhsSubst rhs then
      return pf
    return pfFallback
  -- Chunk every 16 wrappers: avoids `maxRecDepth` while shrinking proof term size ~16x.
  let mut curPf? : Option Lean.Expr := none
  let mut prevCur : Lean.Expr := lhsSubst
  let mut prevIdx : Nat := 0
  let wfsSubst := tr.wrapFns.map (·.replaceFVars froms tos)
  for (lhsCkpt, curCkpt, ckIdx) in tr.ckpts do
    let lhsC := lhsCkpt.replaceFVars froms tos
    let curC := curCkpt.replaceFVars froms tos
    match curPf? with
    | none =>
      let some pf0 ← tryDefEqRefl lhsC curC | return pfFallback
      curPf? := some pf0
    | some pfPrev =>
      let chunkLhs := applyWrapRange wfsSubst prevIdx ckIdx prevCur
      let some pfChunk ← tryDefEqRefl chunkLhs curC | return pfFallback
      let exprTy ← inferType prevCur
      let wrapLam ← withLocalDeclD `_e exprTy fun ev =>
        mkLambdaFVars #[ev] (applyWrapRange wfsSubst prevIdx ckIdx ev)
      let pfLift ← mkCongrArg wrapLam pfPrev
      curPf? := some (← mkEqTrans pfLift pfChunk)
    prevCur := curC
    prevIdx := ckIdx
  match curPf? with
  | none =>
    if let some pf ← tryDefEqRefl lhsSubst rhs then return pf
    return pfFallback
  | some pfPrev =>
    let tailLhs := applyWrapRange wfsSubst prevIdx wfsSubst.size prevCur
    let some pfTail ← tryDefEqRefl tailLhs rhs | return pfFallback
    if prevIdx == wfsSubst.size then
      mkEqTrans pfPrev pfTail
    else
      let exprTy ← inferType prevCur
      let wrapLam ← withLocalDeclD `_e exprTy fun ev =>
        mkLambdaFVars #[ev] (applyWrapRange wfsSubst prevIdx wfsSubst.size ev)
      let pfLift ← mkCongrArg wrapLam pfPrev
      mkEqTrans pfLift pfTail

/-- Open all leading `forall` binders of `lhsCur` (supporting `Fn`, `Func`, `Expr`, and chained
`c0_subexpr!` / `c0_subexpr_slice!` definitions) before invoking `k`. -/
private partial def openLeadingParams (lhsCur : Lean.Expr) (rawBs : Array Lean.Expr)
    (k : Lean.Expr → Lean.Expr → Array Lean.Expr → MetaM Unit) : MetaM Unit := do
  let ty ← whnf (← inferType lhsCur)
  if ty.isForall then
    let .forallE n d _ bi := ty | unreachable!
    let nm := if n.isAnonymous then Name.mkSimple s!"p_{rawBs.size}" else n
    withLocalDecl nm bi d fun x =>
      openLeadingParams (mkApp lhsCur x) (rawBs.push x) k
  else
    let b0 ← peelHeadExpr lhsCur
    k lhsCur b0 rawBs

private def elabC0SubexprCore (id : Ident) (fnTerm : Term)
    (stepStxs : Array (TSyntax `c0SubexprStep))
    (cutStxs : Array (TSyntax `c0SubexprCut) := #[])
    (isPriv : Bool := false) (isComp : Bool := false) : CommandElabM Unit := do
  let steps ← stepStxs.toList.mapM parseSubStep
  let cuts ← cutStxs.toList.mapM parseSubCut
  let ns ← getCurrNamespace
  let rawDeclName := ns ++ id.getId
  let rawEqName := ns ++ Name.mkSimple (id.getId.toString ++ "_eq")
  liftTermElabM do
    let e0 ← instantiateMVars (← Term.elabTerm fnTerm none)
    Term.synthesizeSyntheticMVarsNoPostponing
    let isFn := (← whnf (← inferType e0)).isConstOf ``LeanQbe.T.Fn
    let mut eCur := if isFn then mkApp (mkConst ``LeanQbe.T.Fn.body) e0 else e0
    let eCurTy ← whnf (← inferType eCur)
    let cond := isFn || eCurTy.isAppOf ``LeanQbe.T.Func ||
      (eCurTy.isForall && eCurTy.bindingName! == `V)
    if eCurTy.isForall && cond then
      eCur := mkApp2 eCur (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont)
    openLeadingParams eCur #[] fun initLhs b0 initRawBs => do
      let pf0 ← mkExpectedTypeHint (← mkEqRefl b0) (← mkEq initLhs b0)
      walkSubSteps steps b0 initLhs pf0 initRawBs {} fun sub lhsWrapped pfEnd rawBs tr =>
        applyCuts cuts sub #[] #[] fun subCut kFVars actualVals =>
          flattenBinders rawBs.toList subCut #[] #[] fun flatBs subFlat pMap => do
            let env ← getEnv
            let declName := if isPriv then mkPrivateName env rawDeclName else rawDeclName
            let eqName := if isPriv then mkPrivateName env rawEqName else rawEqName
            if env.contains declName then
              throwError "c0_subexpr: '{rawDeclName}' already exists"
            let allBs := flatBs ++ kFVars
            let defTy ← mkForallFVars allBs (← inferType subFlat)
            let defVal ← mkLambdaFVars allBs subFlat
            let pubEnv := env.setExporting true
            let allPub := !isPriv &&
              defTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
              defVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
            let addDeclPub (d : Declaration) (exp := false) :=
              if allPub then withExporting (addDecl d (forceExpose := exp))
              else withoutExporting (addDecl d)
            let dd : Declaration := .defnDecl {
              name := declName, levelParams := [], type := defTy,
              value := defVal, hints := .abbrev, safety := .safe }
            addDeclPub dd (exp := allPub)
            let regPost : CoreM Unit := do
              setReducibleAttribute declName
              if isComp then compileDecl dd
            if allPub then withExporting regPost
            else withoutExporting regPost
            unless (← getEnv).contains eqName do
              let eqBs := buildRawEqBinders rawBs pMap
              let froms := pMap.map (fun e => mkFVar e.1)
              let tos := pMap.map (·.2.1)
              let lhsSubst := lhsWrapped.replaceFVars froms tos
              let subSubst := sub.replaceFVars froms tos
              let pfSubst := pfEnd.replaceFVars froms tos
              let actualValsSubst := actualVals.map (·.replaceFVars froms tos)
              let rhs := mkAppN (mkConst declName) (flatBs ++ actualValsSubst)
              let pfLeaf ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq subSubst rhs)
              let pfFallback ← mkEqTrans pfSubst pfLeaf
              let eqValBody ← buildCompactEqProof tr froms tos lhsSubst rhs pfFallback
              let eqTy ← mkForallFVars eqBs (← mkEq lhsSubst rhs)
              let eqVal ← mkLambdaFVars eqBs eqValBody
              let eqAllPub := allPub &&
                eqTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
                eqVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
              let td : Declaration := .thmDecl {
                name := eqName, levelParams := [], type := eqTy, value := eqVal }
              if eqAllPub then withExporting (addDecl td) else withoutExporting (addDecl td)

public def elabC0SubexprImpl (id : Ident) (fnTerm : Term)
    (stepStxs : Array (TSyntax `c0SubexprStep))
    (cutStxs : Array (TSyntax `c0SubexprCut) := #[])
    (isPriv : Bool := false) (isComp : Bool := false) : CommandElabM Unit :=
  elabC0SubexprCore id fnTerm stepStxs cutStxs (isPriv := isPriv) (isComp := isComp)

private def findSubexprEqThm? (declName : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let mkEqNm (n : Name) : Name :=
    match n with
    | .str p s => .str p (s ++ "_eq")
    | _ => n
  let cand1 := mkEqNm declName
  if env.contains cand1 then return some cand1
  let cand2 := mkPrivateName env cand1
  if env.contains cand2 then return some cand2
  return none

private def stripForalls (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ b => stripForalls b
  | _ => e

private def wpExprView? (ty : Lean.Expr) : Option (Bool × Nat × Lean.Expr) :=
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    some (false, 4, ty.getArg! 4)
  else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then
    some (true, 5, ty.getArg! 5)
  else
    none

private def goalWpExprView? (ty : Lean.Expr) : Option (Bool × Bool × Lean.Expr) :=
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    some (false, false, ty.getArg! 4)
  else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then
    some (true, false, ty.getArg! 5)
  else if ty.isAppOfArity ``LeanQbe.T.Func.wp 8 then
    let fn := ty.getArg! 3; let args := ty.getArg! 4
    some (false, true, mkApp3 fn (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont) args)
  else if ty.isAppOfArity ``LeanQbe.T.Func.wpRo 9 then
    let fn := ty.getArg! 4; let args := ty.getArg! 5
    some (true, true, mkApp3 fn (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont) args)
  else
    none

private def mkWpCongrExpr (goalTy e1 e2 eqProof : Lean.Expr) : Option Lean.Expr :=
  if goalTy.isAppOfArity ``LeanQbe.T.wp 6 then
    let envG := goalTy.getArg! 0
    let rs := goalTy.getArg! 1
    let qPost := goalTy.getArg! 2
    let xPost := goalTy.getArg! 3
    let mem := goalTy.getArg! 5
    some (mkAppN (mkConst ``wp_congr_expr) #[envG, rs, qPost, xPost, mem, e1, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.wpRo 7 then
    let ro := goalTy.getArg! 0
    let envG := goalTy.getArg! 1
    let rs := goalTy.getArg! 2
    let qPost := goalTy.getArg! 3
    let xPost := goalTy.getArg! 4
    let mem := goalTy.getArg! 6
    some (mkAppN (mkConst ``wpRo_congr_expr) #[ro, envG, rs, qPost, xPost, mem, e1, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.Func.wp 8 then
    let as := goalTy.getArg! 0
    let rs := goalTy.getArg! 1
    let envG := goalTy.getArg! 2
    let fn := goalTy.getArg! 3
    let args := goalTy.getArg! 4
    let mem := goalTy.getArg! 5
    let qPost := goalTy.getArg! 6
    let xPost := goalTy.getArg! 7
    some (mkAppN (mkConst ``func_wp_eq) #[as, rs, envG, fn, args, mem, qPost, xPost, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.Func.wpRo 9 then
    let as := goalTy.getArg! 0
    let rs := goalTy.getArg! 1
    let ro := goalTy.getArg! 2
    let envG := goalTy.getArg! 3
    let fn := goalTy.getArg! 4
    let args := goalTy.getArg! 5
    let mem := goalTy.getArg! 6
    let qPost := goalTy.getArg! 7
    let xPost := goalTy.getArg! 8
    some (mkAppN (mkConst ``func_wpRo_eq)
      #[as, rs, ro, envG, fn, args, mem, qPost, xPost, e2, eqProof])
  else
    none

private def tryApplyWithSubexprEqCore (mvarId : MVarId) (hTerm : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let some (goalIsRo, _, goalE) := goalWpExprView? goalTy | return none
  let hTy ← instantiateMVars (← inferType hTerm)
  let concl := (stripForalls hTy).cleanupAnnotations
  if concl.isAppOfArity ``Eq 3 then
    let (hMvars, _, eqConcl) ← forallMetaTelescopeReducing hTy
    unless eqConcl.isAppOfArity ``Eq 3 do return none
    let e1 := eqConcl.getArg! 1
    let e2 := eqConcl.getArg! 2
    if !(← isDefEq e1 goalE) then return none
    let eqProof ← instantiateMVars (mkAppN hTerm hMvars)
    let some congrFn := mkWpCongrExpr goalTy (← instantiateMVars e1) (← instantiateMVars e2) eqProof
      | return none
    let gs ← mvarId.apply congrFn
    let mut out ← gs.filterM fun m => return !(← m.isAssigned)
    for mv in hMvars do
      let m := mv.mvarId!
      if !(← m.isAssigned) && !out.contains m then
        out := out ++ [m]
    return some out
  let some (hIsRo, _, hExpr) := wpExprView? concl | return none
  unless hIsRo == goalIsRo do return none
  let some headC := hExpr.getAppFn.consumeMData.constName? | return none
  if goalE.consumeMData.getAppFn.consumeMData.constName? == some headC then return none
  let some eqNm ← findSubexprEqThm? headC | return none
  let eqInfo ← getConstInfo eqNm
  let eqConst ← mkConstWithFreshMVarLevels eqNm
  let eqTy := eqInfo.instantiateTypeLevelParams eqConst.constLevels!
  let (eqMvars, _, eqConcl) ← forallMetaTelescopeReducing eqTy
  unless eqConcl.isAppOfArity ``Eq 3 do return none
  let lhs := eqConcl.getArg! 1
  let rhs := eqConcl.getArg! 2
  if isSubExprHead goalE.consumeMData && !isSubExprHead lhs.consumeMData then
    return none
  if !(← isDefEq lhs goalE) then return none
  let eqProof ← instantiateMVars (mkAppN eqConst eqMvars)
  let some congrFn := mkWpCongrExpr goalTy (← instantiateMVars lhs) (← instantiateMVars rhs) eqProof
    | return none
  let gs1 ← mvarId.apply congrFn
  let gs1 ← gs1.filterM fun m => return !(← m.isAssigned)
  let eqMvarIds := eqMvars.toList.map (·.mvarId!)
  match gs1.filter fun m => !eqMvarIds.contains m with
  | [gWp] =>
    let gs2 ← gWp.apply hTerm
    let mut out ← gs2.filterM fun m => return !(← m.isAssigned)
    for m in eqMvarIds do
      if !(← m.isAssigned) then
        unless ← isProp (← m.getType) do return none
        if !out.contains m then
          out := out ++ [m]
    return some out
  | _ => return none

private def tryApplyWithSubexprEq (mvarId : MVarId) (hTerm : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let res? ← tryApplyWithSubexprEqCore mvarId hTerm
    if res?.isNone then
      restoreState saved
    return res?
  catch _ =>
    restoreState saved
    return none

private def fsplitWpCore (mvarId : MVarId) (hStx : TSyntax `term) : TermElabM (List MVarId) := do
  mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let mut cur := mvarId
    if let some (_, eIdx, e) := wpExprView? ty then
      let ePeeled := FC.HeadCore.peelBlocksGet e
      if ePeeled != e then
        cur ← cur.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! eIdx ePeeled))
    let hTerm ← Term.elabTerm hStx none
    if let some gs ← observing? (tryApplyWithSubexprEq cur hTerm) then
      if let some gs' := gs then return gs'
    (← cur.apply hTerm).filterM fun m => return !(← m.isAssigned)

public def evalFsplitWpTacImpl (h : TSyntax `term) : TacticM Unit := do
  replaceMainGoal (← fsplitWpCore (← getMainGoal) h)

public def evalGrindFsplitWpImpl (h : TSyntax `term) :
    Lean.Elab.Tactic.Grind.GrindTacticM Unit := do
  let goal ← Lean.Elab.Tactic.Grind.getMainGoal
  let parent := (← goal.mvarId.getDecl).lctx
  let gs ← fsplitWpCore goal.mvarId h
  Lean.Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals goal parent gs)

/-! ## 16-Step Chunked C0 AST Equality Prover (`c0_ast_rfl` / `c0_ast_eq`) -/

private structure AstRwRule where
  proof   : Lean.Expr
  type    : Lean.Expr
  lhsHead : Option Name
  rhsHead : Option Name

private def buildAstRwRules (terms : Array Lean.Expr) : MetaM (Array AstRwRule) := do
  let mut out : Array AstRwRule := #[]
  for pf in terms do
    let ty ← instantiateMVars (← inferType pf)
    let concl := (stripForalls ty).consumeMData
    if let some (_, l, r) := concl.eq? then
      out := out.push {
        proof := pf, type := ty,
        lhsHead := l.consumeMData.getAppFn.constName?,
        rhsHead := r.consumeMData.getAppFn.constName?
      }
  return out

private def tryHeadRw? (rules : Array AstRwRule) (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if rules.isEmpty then return none
  let some hd := e.consumeMData.getAppFn.constName? | return none
  for rule in rules do
    if rule.lhsHead == some hd then
      let res? ← withoutModifyingState do
        let saved ← saveState
        let (mvs, _, concl) ← forallMetaTelescopeReducing rule.type
        if let some (_, pat, rhs) := concl.consumeMData.eq? then
          let ok ← try isDefEq pat e catch _ => pure false
          if ok && !(← mvs.anyM fun mv => return !(← mv.mvarId!.isAssigned)) then
            let rhsI ← instantiateMVars rhs
            let pfI ← instantiateMVars (mkAppN rule.proof mvs)
            let pfTyped ← mkExpectedTypeHint pfI (← mkEq e rhsI)
            return some (rhsI, pfTyped)
        restoreState saved
        return none
      if res?.isSome then return res?
    if rule.rhsHead == some hd then
      let res? ← withoutModifyingState do
        let saved ← saveState
        let (mvs, _, concl) ← forallMetaTelescopeReducing rule.type
        if let some (_, lhs, pat) := concl.consumeMData.eq? then
          let ok ← try isDefEq pat e catch _ => pure false
          if ok && !(← mvs.anyM fun mv => return !(← mv.mvarId!.isAssigned)) then
            let lhsI ← instantiateMVars lhs
            let pfI ← mkEqSymm (← instantiateMVars (mkAppN rule.proof mvs))
            let pfTyped ← mkExpectedTypeHint pfI (← mkEq e lhsI)
            return some (lhsI, pfTyped)
        restoreState saved
        return none
      if res?.isSome then return res?
  return none

private def mkFunextChain (xs : Array Lean.Expr) (bodyL bodyR hBody : Lean.Expr) :
    MetaM Lean.Expr := do
  let mut curL := bodyL
  let mut curR := bodyR
  let mut curPf := hBody
  for revI in [:xs.size] do
    let x := xs[xs.size - 1 - revI]!
    let fL ← mkLambdaFVars #[x] curL
    let fR ← mkLambdaFVars #[x] curR
    let hLam ← mkLambdaFVars #[x] curPf
    curPf ← mkAppM ``funext #[hLam]
    curL := fL
    curR := fR
  return curPf

private def sameStraightLinePayloads (pL pR : Lean.Expr) :
    MetaM (Option (Nat × Option (Name × Lean.Expr))) := do
  if pL.isAppOfArity ``LeanQbe.T.Expr.store 7 && pR.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    if (← tryDefEqRefl (pL.getArg! 3) (pR.getArg! 3)).isSome &&
       (← tryDefEqRefl (pL.getArg! 4) (pR.getArg! 4)).isSome &&
       (← tryDefEqRefl (pL.getArg! 5) (pR.getArg! 5)).isSome then
      return some (6, none)
    return none
  let contSpec? :=
    if pL.isAppOfArity ``LeanQbe.T.Expr.let_ 6 && pR.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      some (5, `p, #[3, 4])
    else if pL.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 &&
        pR.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
      some (4, `ro, #[3])
    else if pL.isAppOfArity ``LeanQbe.T.Expr.load 6 && pR.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      some (5, `ld, #[3, 4])
    else if pL.isAppOfArity ``LeanQbe.T.Expr.call 9 && pR.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      some (7, `r, #[3, 4, 5, 6, 8])
    else if pL.isAppOfArity ``LeanQbe.T.Expr.callTable 9 &&
        pR.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
      some (8, `r, #[3, 4, 5, 6, 7])
    else none
  let some (kIdx, fallbackNm, checkIdxs) := contSpec? | return none
  for idx in checkIdxs do
    if (← tryDefEqRefl (pL.getArg! idx) (pR.getArg! idx)).isNone then
      return none
  let kL := pL.getArg! kIdx
  let kR := pR.getArg! kIdx
  let .forallE nL dL _ _ ← withDefault (whnf (← inferType kL)) | return none
  let .forallE _ dR _ _ ← withDefault (whnf (← inferType kR)) | return none
  let okDom ← withoutModifyingState do try isDefEq dL dR catch _ => return false
  unless okDom do return none
  let nm := if nL.isAnonymous then fallbackNm else nL
  return some (kIdx, some (nm, dR))

private def betaContAt (kE x : Lean.Expr) : Lean.Expr :=
  match kE.consumeMData.headBeta with
  | .lam _ _ b _ => b.instantiate1 x
  | kC => mkApp kC x

mutual

private partial def proveAstChunkSteps (rules : Array AstRwRule) (rem : Nat)
    (curL curR : Lean.Expr) (xs : Array Lean.Expr)
    (rebuild : Lean.Expr → MetaM Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  -- Returns `(ctxLam_applied_lamL, ctxLam_applied_lamR, hMid)` when `rem < 16` steps taken.
  let finishChunk : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let some hSub ← proveAstEqCore rules curL curR | return none
    let hLam ← mkFunextChain xs curL curR hSub
    let lamL ← mkLambdaFVars xs curL
    let lamR ← mkLambdaFVars xs curR
    let holeTy ← inferType lamR
    let ctxLam ← withLocalDeclD `_hole holeTy fun hole => do
      let inner ← rebuild (mkAppN hole xs)
      mkLambdaFVars #[hole] inner
    let hMid ← mkCongrArg ctxLam hLam
    return some (mkApp ctxLam lamL, mkApp ctxLam lamR, hMid)
  if curL == curR || rem == 0 then
    return ← finishChunk
  if rem < 16 then
    if (← tryHeadRw? rules curL).isSome || (← tryHeadRw? rules curR).isSome then
      return ← finishChunk
  let pL ← peelHeadExpr curL
  let pR ← peelHeadExpr curR
  let some (kIdx, binder?) ← sameStraightLinePayloads pL pR | do
    if rem == 16 then return none
    return ← finishChunk
  match binder? with
  | none =>
    let rebuild' := fun inner => do
      let node := mkAppN pR.getAppFn (pR.getAppArgs.set! kIdx inner)
      rebuild node
    proveAstChunkSteps rules (rem - 1) (pL.getArg! kIdx) (pR.getArg! kIdx) xs rebuild'
  | some (nm, domTy) =>
    withLocalDeclD nm domTy fun x => do
      let nextL := betaContAt (pL.getArg! kIdx) x
      let nextR := betaContAt (pR.getArg! kIdx) x
      let rebuild' := fun inner => do
        let lam ← mkLambdaFVars #[x] inner
        let node := mkAppN pR.getAppFn (pR.getAppArgs.set! kIdx lam)
        rebuild node
      proveAstChunkSteps rules (rem - 1) nextL nextR (xs.push x) rebuild'

private partial def proveBlocksEqCore (rules : Array AstRwRule) (lhs0 rhs0 : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if lhs0 == rhs0 then return some (← mkEqRefl lhs0)
  let pL ← peelBlocksCons lhs0
  let pR ← peelBlocksCons rhs0
  if pL.isAppOfArity ``LeanQbe.T.Blocks.nil 3 && pR.isAppOfArity ``LeanQbe.T.Blocks.nil 3 then
    return ← tryDefEqRefl lhs0 rhs0
  if pL.isAppOfArity ``LeanQbe.T.Blocks.cons 7 && pR.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
    if (← tryDefEqRefl (pL.getArg! 3) (pR.getArg! 3)).isSome &&
       (← tryDefEqRefl (pL.getArg! 4) (pR.getArg! 4)).isSome then
      let some hB ← proveAstEqCore rules (pL.getArg! 5) (pR.getArg! 5) | return none
      let some hRest ← proveBlocksEqCore rules (pL.getArg! 6) (pR.getArg! 6) | return none
      let pre := mkAppN pR.getAppFn (pR.getAppArgs.extract 0 5)
      let pLAligned := mkApp2 pre (pL.getArg! 5) (pL.getArg! 6)
      let some hPeelL ← tryDefEqRefl lhs0 pLAligned | return none
      let some hPeelR ← tryDefEqRefl pR rhs0 | return none
      let hCons ← mkCongr (← mkCongrArg pre hB) hRest
      return some (← mkEqTrans hPeelL (← mkEqTrans hCons hPeelR))
  tryDefEqRefl lhs0 rhs0

private partial def proveAstEqCore (rules : Array AstRwRule) (lhs0 rhs0 : Lean.Expr)
    (rwBudget : Nat := 32) : MetaM (Option Lean.Expr) := do
  if lhs0 == rhs0 then return some (← mkEqRefl lhs0)
  if rwBudget > 0 then
    if let some (lhs1, hRwL) ← tryHeadRw? rules lhs0 then
      let some hRest ← proveAstEqCore rules lhs1 rhs0 (rwBudget - 1) | return none
      return some (← mkEqTrans hRwL hRest)
    if let some (rhs1, hRwR) ← tryHeadRw? rules rhs0 then
      let some hRest ← proveAstEqCore rules lhs0 rhs1 (rwBudget - 1) | return none
      return some (← mkEqTrans hRest (← mkEqSymm hRwR))
  let ty ← withDefault (whnf (← inferType rhs0))
  if let .forallE n d _ bi := ty then
    let nm := if n.isAnonymous then `_x else n
    return ← withLocalDecl nm bi d fun x => do
      let appL := betaContAt lhs0 x
      let appR := betaContAt rhs0 x
      let some hBody ← proveAstEqCore rules appL appR rwBudget | return none
      let fL ← mkLambdaFVars #[x] appL
      let fR ← mkLambdaFVars #[x] appR
      let hFun ← mkAppM ``funext #[← mkLambdaFVars #[x] hBody]
      let some hEtaL ← tryDefEqRefl lhs0 fL | return none
      let some hEtaR ← tryDefEqRefl fR rhs0 | return none
      return some (← mkEqTrans hEtaL (← mkEqTrans hFun hEtaR))
  if ty.isAppOfArity ``LeanQbe.T.Blocks 4 then
    return ← proveBlocksEqCore rules lhs0 rhs0
  if ty.isAppOfArity ``LeanQbe.T.Expr 3 then
    if let some (midL, midR, hMid) ← proveAstChunkSteps rules 16 lhs0 rhs0 #[] pure then
      let some hLeft ← tryDefEqRefl lhs0 midL | return none
      let some hRight ← tryDefEqRefl midR rhs0 | return none
      return some (← mkEqTrans hLeft (← mkEqTrans hMid hRight))
    let pL ← peelHeadExpr lhs0
    let pR ← peelHeadExpr rhs0
    if pL.isAppOfArity ``LeanQbe.T.Expr.jnz 6 && pR.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      if (← tryDefEqRefl (pL.getArg! 3) (pR.getArg! 3)).isSome then
        let some hT ← proveAstEqCore rules (pL.getArg! 4) (pR.getArg! 4) rwBudget | return none
        let some hE ← proveAstEqCore rules (pL.getArg! 5) (pR.getArg! 5) rwBudget | return none
        let pre := mkAppN pR.getAppFn (pR.getAppArgs.extract 0 4)
        let pLAligned := mkApp2 pre (pL.getArg! 4) (pL.getArg! 5)
        let some hPeelL ← tryDefEqRefl lhs0 pLAligned | return none
        let some hPeelR ← tryDefEqRefl pR rhs0 | return none
        let hJnz ← mkCongr (← mkCongrArg pre hT) hE
        return some (← mkEqTrans hPeelL (← mkEqTrans hJnz hPeelR))
    if pL.isAppOfArity ``LeanQbe.T.Expr.group 6 && pR.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      if (← tryDefEqRefl (pL.getArg! 3) (pR.getArg! 3)).isSome then
        let some hB ← proveAstEqCore rules (pL.getArg! 4) (pR.getArg! 4) rwBudget | return none
        let some hK ← proveAstEqCore rules (pL.getArg! 5) (pR.getArg! 5) rwBudget | return none
        let pre := mkAppN pR.getAppFn (pR.getAppArgs.extract 0 4)
        let pLAligned := mkApp2 pre (pL.getArg! 4) (pL.getArg! 5)
        let some hPeelL ← tryDefEqRefl lhs0 pLAligned | return none
        let some hPeelR ← tryDefEqRefl pR rhs0 | return none
        let hGrp ← mkCongr (← mkCongrArg pre hB) hK
        return some (← mkEqTrans hPeelL (← mkEqTrans hGrp hPeelR))
    if pL.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 &&
        pR.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      if (← tryDefEqRefl (pL.getArg! 3) (pR.getArg! 3)).isSome &&
         (← tryDefEqRefl (pL.getArg! 4) (pR.getArg! 4)).isSome &&
         (← tryDefEqRefl (pL.getArg! 5) (pR.getArg! 5)).isSome then
        let some hB ← proveAstEqCore rules (pL.getArg! 6) (pR.getArg! 6) rwBudget | return none
        let some hK ← proveAstEqCore rules (pL.getArg! 7) (pR.getArg! 7) rwBudget | return none
        let pre := mkAppN pR.getAppFn (pR.getAppArgs.extract 0 6)
        let pLAligned := mkApp2 pre (pL.getArg! 6) (pL.getArg! 7)
        let some hPeelL ← tryDefEqRefl lhs0 pLAligned | return none
        let some hPeelR ← tryDefEqRefl pR rhs0 | return none
        let hSA ← mkCongr (← mkCongrArg pre hB) hK
        return some (← mkEqTrans hPeelL (← mkEqTrans hSA hPeelR))
  tryDefEqRefl lhs0 rhs0

end

private def runC0AstEqTac (mvarId : MVarId) (rwStxs : Array (TSyntax `term)) :
    TacticM Unit := do
  let (_, g) ← mvarId.intros
  g.withContext do
    let rwTerms ← rwStxs.mapM fun stx => do
      let e ← Tactic.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let rules ← buildAstRwRules rwTerms
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := tgt.eq?
      | throwError "c0_ast_eq: expected equality goal, got{indentExpr tgt}"
    let some pf ← proveAstEqCore rules lhs rhs
      | throwError "c0_ast_eq: failed to prove AST equality"
    let pfTyped ← mkExpectedTypeHint pf tgt
    g.assign pfTyped
    replaceMainGoal []

public def runC0AstEqTacImpl (rwStxs : Array (TSyntax `term)) : TacticM Unit := do
  runC0AstEqTac (← getMainGoal) rwStxs

end

end LeanQbe.T.FC.Ext
