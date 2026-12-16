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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.FC.Ext

meta section

open Lean Elab Meta Command Tactic
open LeanQbe.T

/-! ## 0. Compact Monomorphic Helpers & Structural Loops -/

@[noinline] private def errCmdAt {α : Type} (ref : Syntax) (msg : String) : CommandElabM α :=
  throw (.error ref (MessageData.ofFormat msg))

@[noinline] private def errMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def errStrMeta {α : Type} (msg : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def instExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline, nospecialize] private def withMVarCtx {α : Type} (m : MVarId) (x : MetaM α) :
    MetaM α := m.withContext x

@[noinline, nospecialize] private def withMVarCtxTerm {α : Type} (m : MVarId) (x : TermElabM α) :
    TermElabM α := m.withContext x

@[noinline] private def isAssignedMV (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome

@[noinline] private def assignMV (m : MVarId) (e : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m e }

@[noinline] private def whnfDef (e : Lean.Expr) : MetaM Lean.Expr := withDefault (whnf e)

@[noinline] private def unfoldDef? (e : Lean.Expr) : MetaM (Option Lean.Expr) :=
  withDefault (unfoldDefinition? e)

@[noinline, nospecialize] private def withLD {α : Type} (n : Name) (bi : BinderInfo)
    (ty : Lean.Expr) (k : Lean.Expr → MetaM α) : MetaM α := withLocalDecl n bi ty k

@[noinline, nospecialize] private def withLDD {α : Type} (n : Name) (ty : Lean.Expr)
    (k : Lean.Expr → MetaM α) : MetaM α := withLocalDeclD n ty k

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) : Nat → β
  | 0 => acc
  | r + 1 => if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) r else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β := arrFoldGo xs f 0 init xs.size

private def arrFindGo {α β : Type} (xs : Array α) (f : α → Option β) (i : Nat) : Nat → Option β
  | 0 => none
  | r + 1 =>
    if h : i < xs.size then
      match f xs[i] with | some v => some v | none => arrFindGo xs f (i + 1) r
    else none

@[noinline, nospecialize] private def arrFind? {α β : Type} (xs : Array α)
    (f : α → Option β) : Option β := arrFindGo xs f 0 xs.size

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  (arrFind? xs fun x => if p x then some () else none).isSome

@[noinline, nospecialize] private def arrMap {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  arrFold xs #[] fun acc x => acc.push (f x)

@[noinline, nospecialize] private def arrFilter {α : Type} (xs : Array α) (p : α → Bool) :
    Array α := arrFold xs #[] fun acc x => if p x then acc.push x else acc

private def arrFoldMetaGo {α β : Type} (xs : Array α) (f : β → α → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => pure acc
  | r + 1 => do
    if h : i < xs.size then arrFoldMetaGo xs f (i + 1) (← f acc xs[i]) r else pure acc

@[noinline, nospecialize] private def arrFoldMeta {α β : Type} (xs : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β := arrFoldMetaGo xs f 0 init xs.size

private def arrFindMetaGo {α β : Type} (xs : Array α) (f : α → MetaM (Option β)) (i : Nat) :
    Nat → MetaM (Option β)
  | 0 => pure none
  | r + 1 => do
    if h : i < xs.size then
      match ← f xs[i] with
      | some v => pure (some v)
      | none => arrFindMetaGo xs f (i + 1) r
    else pure none

@[noinline, nospecialize] private def arrFindMeta? {α β : Type} (xs : Array α)
    (f : α → MetaM (Option β)) : MetaM (Option β) := arrFindMetaGo xs f 0 xs.size

private def arrMapCmdGo {α β : Type} (xs : Array α) (f : α → CommandElabM β) (i : Nat)
    (acc : Array β) : Nat → CommandElabM (Array β)
  | 0 => pure acc
  | r + 1 => do
    if h : i < xs.size then arrMapCmdGo xs f (i + 1) (acc.push (← f xs[i])) r else pure acc

@[noinline, nospecialize] private def arrMapCmd {α β : Type} (xs : Array α)
    (f : α → CommandElabM β) : CommandElabM (List β) := do
  return (← arrMapCmdGo xs f 0 #[] xs.size).toList

private def filterUnassignedList : List MVarId → MetaM (List MVarId)
  | [] => pure []
  | m :: ms => do
    let rest ← filterUnassignedList ms
    return if ← isAssignedMV m then rest else m :: rest

private def listContainsMV (xs : List MVarId) (x : MVarId) : Bool :=
  match xs with
  | [] => false
  | m :: ms => if m == x then true else listContainsMV ms x

private def collectExprFVars (e : Lean.Expr) (acc : Array FVarId) : Array FVarId :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => if arrAny acc (· == fid) then acc else acc.push fid
  | .app f a => collectExprFVars a (collectExprFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectExprFVars b (collectExprFVars t acc)
  | .letE _ t v b _ => collectExprFVars b (collectExprFVars v (collectExprFVars t acc))
  | .mdata _ b | .proj _ _ b => collectExprFVars b acc
  | _ => acc

private def lookupLetOp (letOps : Array (FVarId × Lean.Expr)) (fid : FVarId) : Option Lean.Expr :=
  arrFold letOps none fun cur p => if p.1 == fid then some p.2 else cur

private def firstMatcherOrCasesAlt? (env : Environment) (e : Lean.Expr) : Option Lean.Expr :=
  match e.getAppFn with
  | .const declName _ =>
    let args := e.getAppArgs
    match Lean.Meta.getMatcherInfoCore? env declName with
    | some info =>
      if args.size ≥ info.arity && info.numAlts ≥ 1 then
        args[info.numParams + 1 + info.numDiscrs]?
      else none
    | none =>
      if isCasesOnRecursor env declName then
        match env.find? declName.getPrefix with
        | some (.inductInfo info) =>
          let altIdx := info.numParams + 1 + info.numIndices + 1
          if args.size ≥ altIdx + info.numCtors && info.numCtors ≥ 1 then args[altIdx]? else none
        | _ => none
      else none
  | _ => none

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

private def parseSubStepPure (op : String) (s? : Option String) (n? : Option Nat) :
    Option SubStep :=
  let nv (dflt : Nat) : Nat := n?.getD dflt
  match op with
  | "to_roaddr" | "to_roAddr" => some (.toRoAddr s? (nv 1))
  | "to_call" => some (.toCall s? (nv 1))
  | "after_call" | "afterCall" => some (.afterCall s? (nv 1))
  | "to_call_table" | "to_callTable" => some (.toCallTable s? (nv 1))
  | _ =>
    match s? with
    | none =>
      match op with
      | "group" => if n?.isNone then some .group else none
      | "entry" => if n?.isNone then some .entry else none
      | "jnzT" => if n?.isNone then some .jnzT else none
      | "jnzF" => if n?.isNone then some .jnzF else none
      | "skip" => if n?.isNone then some .skip else none
      | "stackBody" | "stackallocBody" => if n?.isNone then some .stackBody else none
      | "body" => some (.body (nv 0))
      | "to_block" => some (.toBlock none (nv 0))
      | "letSkip" => some (.letSkip (nv 1))
      | "roAddrSkip" => some (.roAddrSkip (nv 1))
      | "loadSkip" => some (.loadSkip (nv 1))
      | "storeSkip" => some (.storeSkip (nv 1))
      | "callSkip" => some (.callSkip (nv 1))
      | "callTableSkip" => some (.callTableSkip (nv 1))
      | "stackSkip" | "stackK" | "stackallocSkip" | "stackallocK" => some (.stackSkip (nv 1))
      | "to_group" => some (.toGroup (nv 1))
      | "to_loop" => some (.toLoop (nv 1))
      | "to_jnz" => some (.toJnz (nv 1))
      | "to_stackalloc" => some (.toStackalloc (nv 1))
      | "to_load" => some (.toLoad (nv 1))
      | "to_store" => some (.toStore (nv 1))
      | _ => none
    | some s =>
      match op with
      | "body" => if n?.isNone then some (.bodyName s) else none
      | "to_block" => if n?.isNone then some (.toBlock (some s) 0) else none
      | "to_bind" => some (.toBind s (nv 1))
      | "to_jnz_on" | "toJnzOn" => some (.toJnzOn s (nv 1))
      | _ => none

private def parseSubStep (stx : TSyntax `c0SubexprStep) : CommandElabM SubStep := do
  let `(c0SubexprStep| $op:ident $[$s?:str]? $[$n?:num]?) := stx
    | errCmdAt stx s!"c0_subexpr: invalid step `{stx}`"
  let some step := parseSubStepPure op.getId.toString (s?.map (·.getString)) (n?.map (·.getNat))
    | errCmdAt stx s!"c0_subexpr: invalid step `{stx}`"
  return step

private def parseSubCut (stx : TSyntax `c0SubexprCut) :
    CommandElabM (Name × List SubStep × Bool) := do
  match stx with
  | `(c0SubexprCut| raw $id:ident at [$stepStxs,*]) =>
    return (id.getId, ← arrMapCmd stepStxs.getElems parseSubStep, true)
  | `(c0SubexprCut| $id:ident at [$stepStxs,*]) =>
    return (id.getId, ← arrMapCmd stepStxs.getElems parseSubStep, false)
  | _ => errCmdAt stx s!"c0_subexpr_slice!: invalid cut `{stx}`"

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
  let e := FC.Head.peelBlocksGet e0
  if isSubExprHead e then return e
  match fuel with
  | 0 => return e
  | fuel + 1 =>
    if e.isAppOfArity ``LeanQbe.T.loop1 6 then
      if let some u ← unfoldDef? e then return ← peelHeadExpr u fuel
    let e := FC.Head.peelBlocksGet (← whnfCore e)
    if isSubExprHead e then return e
    if let some u ← unfoldDef? e then return ← peelHeadExpr u fuel
    return e

private def peelBlocksCons (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta.consumeMData
  let isBlk (x : Lean.Expr) :=
    x.isAppOfArity ``LeanQbe.T.Blocks.cons 7 || x.isAppOfArity ``LeanQbe.T.Blocks.nil 3
  if isBlk e then return e
  let eW := (← whnfDef e).consumeMData.headBeta.consumeMData
  if isBlk eW then return eW
  if let some u ← unfoldDef? eW then return u.consumeMData.headBeta
  return eW

private def extractStrLit? (e : Lean.Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .lit (.strVal s) => return some s
  | _ =>
    match (← whnfDef e).consumeMData with
    | .lit (.strVal s) => return some s
    | _ => return none

private def extractCallTableName? (tblE : Lean.Expr) : MetaM (Option String) :=
  extractStrLit? (mkApp (mkConst ``LeanQbe.T.CallTable.name) tblE)

private def openLam {α : Type} (lamE : Lean.Expr) (fallback : Name)
    (k : Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  match lamE.consumeMData.headBeta with
  | .lam n d b bi => withLD n bi d fun x => k x (b.instantiate1 x)
  | lamE =>
    let .forallE n d _ bi ← whnfDef (← inferType lamE)
      | errMeta m!"c0_subexpr: expected continuation, got{indentExpr lamE}"
    withLD (if n.isAnonymous then fallback else n) bi d fun x => k x (mkApp lamE x)

private def isTupValTyGo (cur0 : Lean.Expr) (tys : Array Lean.Expr) :
    Nat → MetaM (Option (List Lean.Expr))
  | 0 => pure none
  | fuel + 1 => do
    let cur ← whnfDef cur0
    if cur.isAppOfArity ``List.cons 3 then
      isTupValTyGo (cur.getArg! 2) (tys.push (cur.getArg! 1)) fuel
    else if cur.isAppOfArity ``List.nil 1 then pure (some tys.toList)
    else pure none

private def isTupValTy? (ty0 : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let ty := ty0.consumeMData
  unless ty.isAppOfArity ``LeanQbe.T.Tup 3 do return none
  unless (ty.getArg! 1).consumeMData.isConstOf ``LeanQbe.T.Val do return none
  isTupValTyGo (ty.getArg! 2) #[] 256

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
private def reduceProdProjsGo (e : Lean.Expr) :
    StateM (Std.HashMap Lean.Expr Lean.Expr) Lean.Expr := do
  if let some r := (← get)[e]? then return r
  let res ← match e with
    | .proj ``Prod 0 r => do
      let r' ← reduceProdProjsGo r
      pure <| if r'.isAppOfArity ``Prod.mk 4 then r'.getArg! 2 else e.updateProj! r'
    | .proj ``Prod 1 r => do
      let r' ← reduceProdProjsGo r
      pure <| if r'.isAppOfArity ``Prod.mk 4 then r'.getArg! 3 else e.updateProj! r'
    | .proj _ _ r => pure (e.updateProj! (← reduceProdProjsGo r))
    | .mdata _ b => pure (e.updateMData! (← reduceProdProjsGo b))
    | .lam _ t b _ => pure (e.updateLambdaE! (← reduceProdProjsGo t) (← reduceProdProjsGo b))
    | .forallE _ t b _ => pure (e.updateForallE! (← reduceProdProjsGo t) (← reduceProdProjsGo b))
    | .letE _ t v b _ =>
      pure (e.updateLetE! (← reduceProdProjsGo t) (← reduceProdProjsGo v) (← reduceProdProjsGo b))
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
        let a' ← reduceProdProjsGo a
        if a'.isAppOfArity ``Prod.mk 4 then
          pure (a'.getArg! (if isFst then 2 else 3))
        else pure (e.updateApp! (← reduceProdProjsGo f) a')
      | none => pure (e.updateApp! (← reduceProdProjsGo f) (← reduceProdProjsGo a))
    | _ => pure e
  modify fun m => m.insert e res
  return res

private def reduceProdProjs (e : Lean.Expr) : Lean.Expr := (reduceProdProjsGo e).run' {}

private def isProjChainOf (pId : FVarId) : Lean.Expr → Bool
  | .fvar id => id == pId
  | .proj ``Prod _ r | .app (.app (.app (.const ``Prod.fst _) _) _) r
  | .app (.app (.app (.const ``Prod.snd _) _) _) r => isProjChainOf pId r
  | _ => false

private def allProjOccs (pId : FVarId) (e : Lean.Expr) : Bool :=
  if !e.containsFVar pId || isProjChainOf pId e then true else match e with
    | .app f a => allProjOccs pId f && allProjOccs pId a
    | .lam _ t b _ | .forallE _ t b _ => allProjOccs pId t && allProjOccs pId b
    | .letE _ t v b _ => allProjOccs pId t && allProjOccs pId v && allProjOccs pId b
    | .mdata _ b | .proj _ _ b => allProjOccs pId b | _ => true

private def mkTupleLocalXs {α : Type} (pfx : String) (i : Nat) (xs : Array Lean.Expr)
    (k : Array Lean.Expr → MetaM α) : List Lean.Expr → MetaM α
  | [] => k xs
  | t :: ts =>
    withLDD (Name.mkSimple s!"{pfx}{i}") (mkApp (mkConst ``LeanQbe.T.Val) t) fun x =>
      mkTupleLocalXs pfx (i + 1) (xs.push x) k ts

private def flattenBinders (bs : List Lean.Expr) (sub : Lean.Expr)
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
          return ← mkTupleLocalXs "arg_" 0 #[] (fun xs => do
            let tupE := mkValTupExpr tys xs
            let sub' := reduceProdProjs (sub.replaceFVar fv tupE)
            let used := arrFilter xs fun x => sub'.containsFVar x.fvarId!
            flattenBinders rest sub' (acc ++ used) (pMap.push (id, tupE, xs)) k) tys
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

private def collectNestedLamNames (env : Environment) (e0 : Lean.Expr) (acc : Array String) :
    Nat → Array String
  | 0 => acc
  | depth + 1 =>
    let e := e0.consumeMData.headBeta
    match e with
    | .lam n _ b _ =>
      let s := n.eraseMacroScopes.toString
      let acc' :=
        if !n.isAnonymous && s != "_" && !arrAny acc (· == s) then acc.push s else acc
      collectNestedLamNames env b acc' depth
    | _ =>
      match firstMatcherOrCasesAlt? env e with
      | some alt => collectNestedLamNames env alt acc depth
      | none => acc

private def extractLamBinderNames (env : Environment) (lamE : Lean.Expr) : Array String :=
  collectNestedLamNames env lamE #[] 12

private def openLamRaw {α : Type} (lamE : Lean.Expr) (fallback : Name)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  let lamC := lamE.consumeMData.headBeta
  let env ← getEnv
  let pickName (n : Name) : Name :=
    let s := n.eraseMacroScopes.toString
    if !n.isAnonymous && !isGenericLamBinderStr s then n
    else
      match arrFind? (extractLamBinderNames env lamC)
          (fun c => if !isGenericLamBinderStr c then some c else none) with
      | some first => Name.mkSimple first
      | none => if n.isAnonymous then fallback else n
  match lamC with
  | .lam n d b bi => withLD (pickName n) bi d fun x => k x (mkApp lamE x) (b.instantiate1 x)
  | _ =>
    let .forallE n d _ bi ← whnfDef (← inferType lamC)
      | errMeta m!"c0_subexpr: expected continuation, got{indentExpr lamC}"
    withLD (pickName n) bi d fun x => k x (mkApp lamE x) (mkApp lamC x)

/-- Continuation argument index & fallback binder name for straight-line `Expr` nodes with a
lambda continuation (all except `store`, whose continuation is arg 6 directly). -/
private def straightContLam? (cur : Lean.Expr) : Option (Nat × Name) :=
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    some (5, `x)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then some (4, `ro)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then some (7, `r)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then some (8, `r)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then some (7, `res)
  else none

@[noinline, nospecialize] private def stepStraightCont? {α : Type} (cur : Lean.Expr)
    (k : Lean.Expr → MetaM α) : MetaM (Option α) := do
  if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then return some (← k (cur.getArg! 6))
  if let some (idx, fb) := straightContLam? cur then
    return some (← openLam (cur.getArg! idx) fb fun _ b => k b)
  return none

/-- Lookahead: does following straight-line `let_`/`roAddr`/`load`/`store`/`call`/`callTable`
from `e0` reach a target `Expr` head (`targetConst` with `targetArity`)? -/
private def hasStraightLineTarget (targetConst : Name) (targetArity : Nat)
    (e0 : Lean.Expr) : Nat → MetaM Bool
  | 0 => pure false
  | fuel + 1 => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity targetConst targetArity then return true
    match ← stepStraightCont? cur (hasStraightLineTarget targetConst targetArity · fuel) with
    | some b => return b
    | none => return false

private def hasStraightLineGroup (e0 : Lean.Expr) : MetaM Bool :=
  hasStraightLineTarget ``LeanQbe.T.Expr.group 6 e0 2048

private def hasStraightLineStackalloc (e0 : Lean.Expr) : MetaM Bool :=
  hasStraightLineTarget ``LeanQbe.T.Expr.stackalloc 8 e0 2048

/-! ### Semantic V2 Anchor Resolution & Unified Step Expander -/

private def matchBinderNameStr (cand target : String) : Bool :=
  cand == target || (cand.endsWith "__pin" && (cand.dropEnd 5).toString == target)

private def hasMatchingLamBinder (env : Environment) (lamE : Lean.Expr) (target : String) : Bool :=
  arrAny (extractLamBinderNames env lamE) (matchBinderNameStr · target)

private def nodeBindMatch? (env : Environment) (cur : Lean.Expr) (target : String) :
    Option SubStep :=
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
    if hasMatchingLamBinder env (cur.getArg! 5) target then some (.letSkip 1) else none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
    if hasMatchingLamBinder env (cur.getArg! 5) target then some (.loadSkip 1) else none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
    if hasMatchingLamBinder env (cur.getArg! 4) target then some (.roAddrSkip 1) else none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
    if hasMatchingLamBinder env (cur.getArg! 7) target then some (.callSkip 1) else none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
    if hasMatchingLamBinder env (cur.getArg! 8) target then some (.callTableSkip 1) else none
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
    if hasMatchingLamBinder env (cur.getArg! 7) target then some (.stackSkip 1)
    else if hasMatchingLamBinder env (cur.getArg! 6) target then some .stackBody
    else none
  else none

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

private def countReachableLoops (cap : Nat) (e0 : Lean.Expr) : Nat → MetaM Nat
  | 0 => pure 0
  | fuel + 1 => do
    if cap == 0 then return 0
    let cur ← peelHeadExpr e0
    if let some n ← stepStraightCont? cur (countReachableLoops cap · fuel) then return n
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let kT ← countReachableLoops cap (cur.getArg! 4) fuel
      if kT ≥ cap then return cap
      let kE ← countReachableLoops (cap - kT) (cur.getArg! 5) fuel
      return min cap (kT + kE)
    else if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      let self := if ← isLoopGroup cur then 1 else 0
      if self ≥ cap then return cap
      let rem1 := cap - self
      let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops rem1 b fuel
      if kEntry ≥ rem1 then return cap
      let rem2 := rem1 - kEntry
      let kBody ← openLam (cur.getArg! 4) `Js fun _ blks0 => do
        let blksP ← peelBlocksCons blks0
        if blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
          openLam (blksP.getArg! 5) `xs fun _ b => countReachableLoops rem2 b fuel
        else return 0
      return min cap (self + kEntry + kBody)
    else return 0

private def hasGuardedCall (sym? : Option String) (e0 : Lean.Expr) : Nat → MetaM Bool
  | 0 => pure false
  | fuel + 1 => do
    let cur ← peelHeadExpr e0
    if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
      let matched ← match sym? with
        | none => pure true
        | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
      if matched then return true
    if let some b ← stepStraightCont? cur (hasGuardedCall sym? · fuel) then return b
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      return (← hasGuardedCall sym? (cur.getArg! 4) fuel) ||
        (← hasGuardedCall sym? (cur.getArg! 5) fuel)
    return false

private def hasGuardedBind (target : String) (e0 : Lean.Expr) : Nat → MetaM Bool
  | 0 => pure false
  | fuel + 1 => do
    let cur ← peelHeadExpr e0
    if (nodeBindMatch? (← getEnv) cur target).isSome then return true
    if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
      let inBody ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
        openLam bodyP `done fun _ b => hasGuardedBind target b fuel
      if inBody then return true
    if let some b ← stepStraightCont? cur (hasGuardedBind target · fuel) then return b
    if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      return (← hasGuardedBind target (cur.getArg! 4) fuel) ||
        (← hasGuardedBind target (cur.getArg! 5) fuel)
    return false

private def resolveBlockIndexGo (env : Environment) (lbls : Array String) (name : String)
    (curBlks : Lean.Expr) (idx : Nat) : Nat → MetaM Nat
  | 0 => errStrMeta s!"c0_subexpr: no block matching `{name}` in `Expr.group` ({idx} block(s))"
  | fuel + 1 => do
    let blksP ← peelBlocksCons curBlks
    unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
      errStrMeta s!"c0_subexpr: no block matching `{name}` in `Expr.group` ({idx} block(s))"
    if lbls[idx]? == some name then return idx
    if hasMatchingLamBinder env (blksP.getArg! 5) name then return idx
    resolveBlockIndexGo env lbls name (blksP.getArg! 6) (idx + 1) fuel

private def resolveBlockIndex (grpCur : Lean.Expr) (name : String) : MetaM Nat := do
  unless grpCur.isAppOfArity ``LeanQbe.T.Expr.group 6 do
    errMeta m!"c0_subexpr: expected `Expr.group` for block `{name}`, got{indentExpr grpCur}"
  if let some idx := name.toNat? then return idx
  let env ← getEnv
  let bodies := grpCur.getArg! 4
  let kLam := grpCur.getArg! 5
  let bLbls := arrFilter (extractLamBinderNames env bodies) (!isGenericLamBinderStr ·)
  let lbls := if !bLbls.isEmpty then bLbls
    else arrFilter (extractLamBinderNames env kLam) (!isGenericLamBinderStr ·)
  openLam bodies `Js fun _ blks0 => resolveBlockIndexGo env lbls name blks0 0 256

private def exprMentionsVarName (letOps : Array (FVarId × Lean.Expr))
    (target : String) (e : Lean.Expr) : Nat → MetaM Bool
  | 0 => do
    let lctx ← getLCtx
    return arrAny (collectExprFVars e #[]) fun fid =>
      match lctx.find? fid with
      | some d => matchBinderNameStr d.userName.eraseMacroScopes.toString target
      | none => false
  | depth + 1 => do
    let lctx ← getLCtx
    let fids := collectExprFVars e #[]
    let hit? ← arrFindMeta? fids fun fid => do
      if let some d := lctx.find? fid then
        if matchBinderNameStr d.userName.eraseMacroScopes.toString target then return some ()
      if let some opE := lookupLetOp letOps fid then
        if ← exprMentionsVarName letOps target opE depth then return some ()
      return none
    return hit?.isSome

private inductive PrimStep where
  | done
  | peel (cur : Lean.Expr)
  | let_ (cur : Lean.Expr)
  | roAddr (cur : Lean.Expr)
  | load (cur : Lean.Expr)
  | store (cur : Lean.Expr)
  | call (cur : Lean.Expr)
  | callTable (cur : Lean.Expr)
  | stackK (cur : Lean.Expr)
  | stackBody (cur : Lean.Expr)
  | jnz (cur : Lean.Expr) (isTrue : Bool)
  | entry (cur : Lean.Expr)
  | body (cur : Lean.Expr) (idx : Nat)

private def straightPrimOf? (cur : Lean.Expr) : Option PrimStep :=
  if cur.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then some (.let_ cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then some (.roAddr cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then some (.load cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then some (.store cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then some (.call cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then some (.callTable cur)
  else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then some (.stackK cur)
  else none

private def expectHeadErr (errPfx : String) (cur0 : Lean.Expr) (c : Name) (ar : Nat) :
    MetaM Lean.Expr := do
  let cur ← peelHeadExpr cur0
  unless cur.isAppOfArity c ar do
    errMeta m!"{errPfx}: expected `{c}`, got{indentExpr cur}"
  return cur

private def needStraightPrim (errPfx label : String) (cur : Lean.Expr) (nextSteps : List SubStep) :
    MetaM (PrimStep × List SubStep) := do
  match straightPrimOf? cur with
  | some p => return (p, nextSteps)
  | none => errMeta m!"{errPfx}: `{label}` hit non-straight-line node{indentExpr cur}"

/-- Resolve the head `SubStep` at `cur0` into a single primitive `PrimStep` + remaining steps,
shared identically across `walkSubSteps`, `inspectCutPath`, and `rewriteCutPath`. -/
private def resolvePrimStep (errPfx : String) (letOps : Array (FVarId × Lean.Expr))
    (cur0 : Lean.Expr) : List SubStep → Nat → MetaM (PrimStep × List SubStep)
  | _, 0 => errStrMeta s!"{errPfx}: step expansion fuel exhausted"
  | [], _ => pure (.done, [])
  | step :: r, fuel + 1 => do
    let rec1 (nextSteps : List SubStep) (eNext : Lean.Expr := cur0) :=
      resolvePrimStep errPfx letOps eNext nextSteps fuel
    match step with
    | .letSkip 0 | .roAddrSkip 0 | .loadSkip 0 | .storeSkip 0
    | .callSkip 0 | .callTableSkip 0 | .stackSkip 0 => rec1 r
    | .letSkip (n + 1) =>
      return (.let_ (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.let_ 6), .letSkip n :: r)
    | .roAddrSkip (n + 1) =>
      return (.roAddr (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.roAddr 5), .roAddrSkip n :: r)
    | .loadSkip (n + 1) =>
      return (.load (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.load 6), .loadSkip n :: r)
    | .storeSkip (n + 1) =>
      return (.store (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.store 7), .storeSkip n :: r)
    | .callSkip (n + 1) =>
      return (.call (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.call 9), .callSkip n :: r)
    | .callTableSkip (n + 1) =>
      return (.callTable (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.callTable 9),
        .callTableSkip n :: r)
    | .stackSkip (n + 1) =>
      return (.stackK (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.stackalloc 8),
        .stackSkip n :: r)
    | .stackBody =>
      return (.stackBody (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.stackalloc 8), r)
    | .jnzT => return (.jnz (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.jnz 6) true, r)
    | .jnzF => return (.jnz (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.jnz 6) false, r)
    | .group => return (.peel (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.group 6), r)
    | .entry => return (.entry (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.group 6), r)
    | .body idx => return (.body (← expectHeadErr errPfx cur0 ``LeanQbe.T.Expr.group 6) idx, r)
    | .skip =>
      let cur ← peelHeadExpr cur0
      match straightPrimOf? cur with
      | some (.stackK _) | none => return (.peel cur, r)
      | some p => return (p, .skip :: r)
    | .toGroup n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
        if n ≤ 1 then return (.peel cur, r)
        let entryHasGrp ← openLam (cur.getArg! 5) `Js fun _ b => hasStraightLineGroup b
        let nextStep := if entryHasGrp then SubStep.entry else SubStep.body 0
        rec1 (nextStep :: .toGroup (n - 1) :: r) cur
      else needStraightPrim errPfx "to_group" cur (.toGroup n :: r)
    | .toJnz n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        if n ≤ 1 then return (.peel cur, r)
        rec1 (.jnzF :: .toJnz (n - 1) :: r) cur
      else needStraightPrim errPfx "to_jnz" cur (.toJnz n :: r)
    | .toRoAddr sym? n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 then
        let matched ← match sym? with
          | none => pure true
          | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
        if matched && n ≤ 1 then return (.peel cur, r)
        return (.roAddr cur, .toRoAddr sym? (if matched then n - 1 else n) :: r)
      else
        let lbl := match sym? with | some s => s!"to_roaddr \"{s}\"" | none => "to_roaddr"
        needStraightPrim errPfx lbl cur (.toRoAddr sym? n :: r)
    | .toCall sym? n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
        let matched ← match sym? with
          | none => pure true
          | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
        if matched && n ≤ 1 then return (.peel cur, r)
        return (.call cur, .toCall sym? (if matched then n - 1 else n) :: r)
      else
        let lbl := match sym? with | some s => s!"to_call \"{s}\"" | none => "to_call"
        needStraightPrim errPfx lbl cur (.toCall sym? n :: r)
    | .toCallTable sym? n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.callTable 9 then
        let matched ← match sym? with
          | none => pure true
          | some s => pure ((← extractCallTableName? (cur.getArg! 3)) == some s)
        if matched && n ≤ 1 then return (.peel cur, r)
        return (.callTable cur, .toCallTable sym? (if matched then n - 1 else n) :: r)
      else
        let lbl := match sym? with | some s => s!"to_call_table \"{s}\"" | none => "to_call_table"
        needStraightPrim errPfx lbl cur (.toCallTable sym? n :: r)
    | .toStackalloc n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
        if n ≤ 1 then return (.peel cur, r)
        let bodyHasSA ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
          openLam bodyP `done fun _ b => hasStraightLineStackalloc b
        let nextStep := if bodyHasSA then SubStep.stackBody else SubStep.stackSkip 1
        rec1 (nextStep :: .toStackalloc (n - 1) :: r) cur
      else needStraightPrim errPfx "to_stackalloc" cur (.toStackalloc n :: r)
    | .toLoad n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.load 6 then
        if n ≤ 1 then return (.peel cur, r)
        return (.load cur, .toLoad (n - 1) :: r)
      else needStraightPrim errPfx "to_load" cur (.toLoad n :: r)
    | .toStore n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.store 7 then
        if n ≤ 1 then return (.peel cur, r)
        return (.store cur, .toStore (n - 1) :: r)
      else needStraightPrim errPfx "to_store" cur (.toStore n :: r)
    | .bodyName name =>
      let cur ← peelHeadExpr cur0
      return (.body cur (← resolveBlockIndex cur name), r)
    | .toBlock name? idx =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
        let bIdx ← match name? with | some nm => resolveBlockIndex cur nm | none => pure idx
        return (.body cur bIdx, r)
      else rec1 (.toGroup 1 :: .toBlock name? idx :: r) cur
    | .toBind name n =>
      let cur ← peelHeadExpr cur0
      if let some sNow := nodeBindMatch? (← getEnv) cur name then
        rec1 (if n ≤ 1 then sNow :: r else sNow :: .toBind name (n - 1) :: r) cur
      else if cur.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then
        let inBody ← openLam (cur.getArg! 6) `sp fun _ bodyP =>
          openLam bodyP `done fun _ b => hasGuardedBind name b 256
        rec1 ((if inBody then .stackBody else .stackSkip 1) :: .toBind name n :: r) cur
      else if let some sNow := straightStepOf? cur then
        rec1 (sNow :: .toBind name n :: r) cur
      else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let tHas ← hasGuardedBind name (cur.getArg! 4) 256
        let eHas ← hasGuardedBind name (cur.getArg! 5) 256
        if tHas && !eHas then rec1 (.jnzT :: .toBind name n :: r) cur
        else if !tHas && eHas then rec1 (.jnzF :: .toBind name n :: r) cur
        else
          errMeta m!"c0_subexpr: `to_bind \"{name}\"` hit non-matching branch/leaf{indentExpr cur}"
      else errMeta m!"c0_subexpr: `to_bind \"{name}\"` hit non-matching branch/leaf{indentExpr cur}"
    | .toLoop n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.group 6 then
        if ← isLoopGroup cur then
          if n ≤ 1 then return (.peel cur, r)
          let rem := n - 1
          let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops rem b 256
          rec1 (if rem ≤ kEntry then .entry :: .toLoop rem :: r
            else .body 0 :: .toLoop (rem - kEntry) :: r) cur
        else
          let kEntry ← openLam (cur.getArg! 5) `Js fun _ b => countReachableLoops n b 256
          rec1 (if n ≤ kEntry then .entry :: .toLoop n :: r
            else .body 0 :: .toLoop (n - kEntry) :: r) cur
      else if let some sNow := straightStepOf? cur then
        rec1 (sNow :: .toLoop n :: r) cur
      else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let kT ← countReachableLoops n (cur.getArg! 4) 256
        if n ≤ kT then rec1 (.jnzT :: .toLoop n :: r) cur
        else
          let kE ← countReachableLoops (n - kT) (cur.getArg! 5) 256
          if n - kT ≤ kE then rec1 (.jnzF :: .toLoop (n - kT) :: r) cur
          else
            errMeta m!"c0_subexpr: `to_loop {n}` could not locate target loop from{indentExpr cur}"
      else errMeta m!"c0_subexpr: `to_loop {n}` could not locate target loop from{indentExpr cur}"
    | .afterCall sym? n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.call 9 then
        let matched ← match sym? with
          | none => pure true
          | some s => pure ((← extractStrLit? (cur.getArg! 3)) == some s)
        let rem := if matched then (if n ≤ 1 then r else .afterCall sym? (n - 1) :: r)
          else .afterCall sym? n :: r
        return (.call cur, rem)
      else if let some sNow := straightStepOf? cur then
        rec1 (sNow :: .afterCall sym? n :: r) cur
      else if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let tHas ← hasGuardedCall sym? (cur.getArg! 4) 256
        let eHas ← hasGuardedCall sym? (cur.getArg! 5) 256
        if tHas && !eHas then rec1 (.jnzT :: .afterCall sym? n :: r) cur
        else if !tHas && eHas then rec1 (.jnzF :: .afterCall sym? n :: r) cur
        else
          let lbl := match sym? with | some s => s!"after_call \"{s}\"" | none => "after_call"
          errMeta m!"c0_subexpr: `{lbl}` hit non-straight-line node{indentExpr cur}"
      else
        let lbl := match sym? with | some s => s!"after_call \"{s}\"" | none => "after_call"
        errMeta m!"c0_subexpr: `{lbl}` hit non-straight-line node{indentExpr cur}"
    | .toJnzOn varName n =>
      let cur ← peelHeadExpr cur0
      if cur.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let pickContArm : MetaM SubStep := do
          let tLeaf ← isTerminalLeaf (cur.getArg! 4)
          let eLeaf ← isTerminalLeaf (cur.getArg! 5)
          return if !tLeaf && eLeaf then .jnzT else .jnzF
        if ← exprMentionsVarName letOps varName (cur.getArg! 3) 5 then
          if n ≤ 1 then return (.peel cur, r)
          rec1 ((← pickContArm) :: .toJnzOn varName (n - 1) :: r) cur
        else rec1 ((← pickContArm) :: .toJnzOn varName n :: r) cur
      else if let some sNow := straightStepOf? cur then
        rec1 (sNow :: .toJnzOn varName n :: r) cur
      else
        errMeta m!"c0_subexpr: `to_jnz_on \"{varName}\"` hit non-straight-line node{indentExpr cur}"

/-- Tracked projection step along the walk from root to target, allowing compact chunked `Eq.refl`
proofs for concrete C0 IR while preserving step-by-step `congrArg` fallback for polymorphic `Expr`.
-/
private structure WalkTrace where
  wrapFns : Array Lean.Expr := #[]
  /-- Periodic `(lhsAtCkpt, curAtCkpt, idxInWrapFns)` checkpoints for chunked `Eq.refl` proofs. -/
  ckpts : Array (Lean.Expr × Lean.Expr × Nat) := #[]
  /-- Bound `Expr.let_` operation payloads keyed by continuation binder `FVarId` for `to_jnz_on`. -/
  letOps : Array (FVarId × Lean.Expr) := #[]

private def recordWrap (tr : WalkTrace) (wrapFn lhsNext nextCur : Lean.Expr) : WalkTrace :=
  let wfs := tr.wrapFns.push wrapFn
  let ckpts :=
    if wfs.size % 16 == 0 then tr.ckpts.push (lhsNext, nextCur, wfs.size) else tr.ckpts
  { tr with wrapFns := wfs, ckpts }

private def peelBlockTrace (errPfx : String) (idx : Nat) (curBlks : Lean.Expr)
    (trace : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) :
    Nat → MetaM (Lean.Expr ×
      Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr))
  | 0 => pure (curBlks, trace)
  | rem + 1 => do
    let blksP ← peelBlocksCons curBlks
    unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
      errStrMeta s!"{errPfx}: block {idx} out of range"
    let trace' := trace.push
      (curBlks, blksP, blksP.getArg! 3, blksP.getArg! 4, blksP.getArg! 5, blksP.getArg! 6)
    peelBlockTrace errPfx idx (blksP.getArg! 6) trace' rem

private def mkGetEqPeel (valC contC rsE tsIdx xs rawBlk peeledBlk curMem curPf : Lean.Expr) :
    MetaM Lean.Expr := do
  if rawBlk == peeledBlk then return curPf
  let blkTy ← inferType peeledBlk
  let sigCur := blkTy.getArg! 3
  let getPart ← withLDD `bs blkTy fun b =>
    mkLambdaFVars #[b] (mkAppN (mkConst ``LeanQbe.T.Blocks.get)
      #[valC, contC, rsE, sigCur, tsIdx, b, curMem, xs])
  let hBlk ← mkExpectedTypeHint (← mkEqRefl peeledBlk) (← mkEq rawBlk peeledBlk)
  mkEqTrans (← mkCongrArg getPart hBlk) curPf

private def unwindBlockTrace (valC contC rsE listTyC tsIdx xs : Lean.Expr)
    (blkTrace : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr))
    (memIdx pfGet : Lean.Expr) : Nat → MetaM (Lean.Expr × Lean.Expr)
  | 0 => pure (memIdx, pfGet)
  | k + 1 => do
    let (rawB, peeledB, tsJ, sigJ, bJ, bsJ) := blkTrace[k]!
    let pfThere := mkAppN (mkConst ``blocks_get_there)
      #[valC, contC, rsE, tsIdx, tsJ, sigJ, bJ, bsJ, memIdx, xs]
    let pf1 ← mkEqTrans pfThere pfGet
    let mem1 := mkApp5 (mkConst ``LeanQbe.T.Member.there) listTyC tsIdx tsJ sigJ memIdx
    let pf2 ← mkGetEqPeel valC contC rsE tsIdx xs rawB peeledB mem1 pf1
    unwindBlockTrace valC contC rsE listTyC tsIdx xs blkTrace mem1 pf2 k

private def walkLamSpec? (valC contC : Lean.Expr) :
    PrimStep → Option (Lean.Expr × Lean.Expr × Name × (Lean.Expr → Lean.Expr × Lean.Expr) ×
      Option Lean.Expr)
  | .let_ cur =>
    let rsE := cur.getArg! 2; let tsE := cur.getArg! 3
    let op := cur.getArg! 4; let kLam := cur.getArg! 5
    some (cur, kLam, `p, fun x =>
      (mkApp5 (mkConst ``exprLetK) valC contC rsE tsE x,
       mkAppN (mkConst ``exprLetK_let) #[valC, contC, rsE, tsE, op, kLam, x]), some op)
  | .roAddr cur =>
    let rsE := cur.getArg! 2; let symE := cur.getArg! 3; let kLam := cur.getArg! 4
    some (cur, kLam, `ro, fun x =>
      (mkApp4 (mkConst ``exprRoAddrK) valC contC rsE x,
       mkAppN (mkConst ``exprRoAddrK_roAddr) #[valC, contC, rsE, symE, kLam, x]), none)
  | .load cur =>
    let rsE := cur.getArg! 2; let tE := cur.getArg! 3
    let aE := cur.getArg! 4; let kLam := cur.getArg! 5
    some (cur, kLam, `ld, fun x =>
      (mkApp5 (mkConst ``exprLoadK) valC contC rsE tE x,
       mkAppN (mkConst ``exprLoadK_load) #[valC, contC, rsE, tE, aE, kLam, x]), none)
  | .call cur =>
    let rsE := cur.getArg! 2; let fE := cur.getArg! 3; let asE := cur.getArg! 4
    let bsE := cur.getArg! 5; let argsE := cur.getArg! 6
    let kLam := cur.getArg! 7; let hintE := cur.getArg! 8
    some (cur, kLam, `r, fun x =>
      (mkApp5 (mkConst ``exprCallK) valC contC rsE bsE x,
       mkAppN (mkConst ``exprCallK_call)
         #[valC, contC, rsE, fE, asE, bsE, hintE, argsE, kLam, x]), none)
  | .callTable cur =>
    let rsE := cur.getArg! 2; let tblE := cur.getArg! 3; let asE := cur.getArg! 4
    let bsE := cur.getArg! 5; let idxE := cur.getArg! 6
    let argsE := cur.getArg! 7; let kLam := cur.getArg! 8
    some (cur, kLam, `r, fun x =>
      (mkApp5 (mkConst ``exprCallTableK) valC contC rsE bsE x,
       mkAppN (mkConst ``exprCallTableK_callTable)
         #[valC, contC, rsE, tblE, asE, bsE, idxE, argsE, kLam, x]), none)
  | .stackK cur =>
    let rsE := cur.getArg! 2; let szE := cur.getArg! 3; let alE := cur.getArg! 4
    let tsE := cur.getArg! 5; let bodyLam := cur.getArg! 6; let kLam := cur.getArg! 7
    some (cur, kLam, `res, fun x =>
      (mkApp5 (mkConst ``exprStackallocK) valC contC rsE tsE x,
       mkAppN (mkConst ``exprStackallocK_stackalloc)
         #[valC, contC, rsE, tsE, szE, alE, bodyLam, kLam, x]), none)
  | .entry cur =>
    let rsE := cur.getArg! 2; let sigE := cur.getArg! 3
    let bodies := cur.getArg! 4; let kLam := cur.getArg! 5
    some (cur, kLam, `Js, fun js =>
      (mkApp5 (mkConst ``exprGroupEntry) valC contC rsE sigE js,
       mkAppN (mkConst ``exprGroupEntry_group) #[valC, contC, rsE, sigE, bodies, kLam, js]), none)
  | _ => none

private def walkSubSteps (steps : List SubStep) (cur0 lhsWrapped pfSoFar : Lean.Expr)
    (bs : Array Lean.Expr) (tr : WalkTrace)
    (k : Lean.Expr → Lean.Expr → Lean.Expr → Array Lean.Expr → WalkTrace → MetaM Unit) :
    Nat → MetaM Unit
  | 0 => errStrMeta "c0_subexpr: walk fuel exhausted"
  | fuel + 1 => do
    let valC := mkConst ``LeanQbe.T.Val
    let contC := mkConst ``LeanQbe.T.Cont
    let (prim, nextSteps) ← resolvePrimStep "c0_subexpr" tr.letOps cur0 steps 512
    if let some (cur, kLam, fb, mkWrap, op?) := walkLamSpec? valC contC prim then
      return ← openLamRaw kLam fb fun x nextRaw nextCur => do
        let (wrapFn, hStep) := mkWrap x
        let (lhsNext, pfNext) ←
          liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
        let tr0 := recordWrap tr wrapFn lhsNext nextCur
        let tr' := match op? with
          | some op => { tr0 with letOps := tr0.letOps.push (x.fvarId!, op) }
          | none => tr0
        walkSubSteps nextSteps nextCur lhsNext pfNext (bs.push x) tr' k fuel
    match prim with
    | .done => k cur0 lhsWrapped pfSoFar bs tr
    | .peel cur =>
      let pfNext ← mkStepPeelProof cur0 cur pfSoFar
      walkSubSteps nextSteps cur lhsWrapped pfNext bs tr k fuel
    | .store cur =>
      let rsE := cur.getArg! 2; let nextCur := cur.getArg! 6
      let wrapFn := mkApp3 (mkConst ``exprStoreK) valC contC rsE
      let hStep := mkAppN (mkConst ``exprStoreK_store)
        #[valC, contC, rsE, cur.getArg! 3, cur.getArg! 4, cur.getArg! 5, nextCur]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextCur nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext bs
        (recordWrap tr wrapFn lhsNext nextCur) k fuel
    | .stackBody cur =>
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
          walkSubSteps nextSteps nextCur lhsNext pfNext ((bs.push p).push done)
            (recordWrap tr wrapFn lhsNext nextCur) k fuel
    | .jnz cur isT =>
      let rsE := cur.getArg! 2; let cE := cur.getArg! 3
      let tE := cur.getArg! 4; let eE := cur.getArg! 5
      let wrapC := if isT then ``exprJnzT else ``exprJnzF
      let lemC := if isT then ``exprJnzT_jnz else ``exprJnzF_jnz
      let nextCur := if isT then tE else eE
      let wrapFn := mkApp3 (mkConst wrapC) valC contC rsE
      let hStep := mkAppN (mkConst lemC) #[valC, contC, rsE, cE, tE, eE]
      let (lhsNext, pfNext) ←
        liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextCur nextCur
      walkSubSteps nextSteps nextCur lhsNext pfNext bs
        (recordWrap tr wrapFn lhsNext nextCur) k fuel
    | .body cur idx =>
      let rsE := cur.getArg! 2; let sigE := cur.getArg! 3
      let bodies := cur.getArg! 4; let kLam := cur.getArg! 5
      openLamRaw bodies `Js fun js blksRaw blksHead => do
        let (curBlks, blkTrace) ← peelBlockTrace "c0_subexpr" idx blksHead #[] idx
        let blksIdxP ← peelBlocksCons curBlks
        unless blksIdxP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          errStrMeta s!"c0_subexpr: block {idx} out of range"
        let tsIdx := blksIdxP.getArg! 3; let sigIdx := blksIdxP.getArg! 4
        let bIdx := blksIdxP.getArg! 5; let bsIdx := blksIdxP.getArg! 6
        openLamRaw bIdx `xs fun xs nextRaw nextCur => do
          let listTyC := mkApp (mkConst ``List [.zero]) (mkConst ``LeanQbe.T.Ty)
          let mem0 := mkApp3 (mkConst ``LeanQbe.T.Member.here) listTyC tsIdx sigIdx
          let pf0 := mkAppN (mkConst ``blocks_get_here)
            #[valC, contC, rsE, tsIdx, sigIdx, bIdx, bsIdx, xs]
          let pf1 ← mkGetEqPeel valC contC rsE tsIdx xs curBlks blksIdxP mem0 pf0
          let (memIdx, pf2) ←
            unwindBlockTrace valC contC rsE listTyC tsIdx xs blkTrace mem0 pf1 blkTrace.size
          let pfGet ← mkGetEqPeel valC contC rsE tsIdx xs blksRaw blksHead memIdx pf2
          let wrapFn := mkAppN (mkConst ``exprGroupBody)
            #[valC, contC, rsE, sigE, js, tsIdx, memIdx, xs]
          let hBodyGrp := mkAppN (mkConst ``exprGroupBody_group)
            #[valC, contC, rsE, sigE, bodies, kLam, js, tsIdx, memIdx, xs]
          let hStep ← mkEqTrans hBodyGrp pfGet
          let (lhsNext, pfNext) ←
            liftStepWrap wrapFn cur0 cur pfSoFar hStep lhsWrapped nextRaw nextCur
          walkSubSteps nextSteps nextCur lhsNext pfNext ((bs.push js).push xs)
            (recordWrap tr wrapFn lhsNext nextCur) k fuel
    | _ => errStrMeta "c0_subexpr: unhandled primitive step"

/-- How an inner binder (bound inside the sliced sub-expression above a `cut` site) is passed
as an argument to the continuation-hole parameter `k_i`. -/
private inductive CutArgSpec where
  | whole (innerIdx : Nat)
  | proj (innerIdx : Nat) (elemIdx : Nat) (tys : List Lean.Expr)

private def materializeCutArg (innerBs : Array Lean.Expr) : CutArgSpec → Lean.Expr
  | .whole idx => innerBs[idx]!
  | .proj idx elemIdx tys => mkTupValProj innerBs[idx]! tys elemIdx

private def collectUsedCutVars (idx : Nat) (tys : List Lean.Expr) (target' : Lean.Expr)
    (xs : Array Lean.Expr) (accVars : Array Lean.Expr) (accSpecs : Array CutArgSpec) :
    Array Lean.Expr × Array CutArgSpec :=
  let rec go (k : Nat) (vars : Array Lean.Expr) (specs : Array CutArgSpec) :
      Nat → Array Lean.Expr × Array CutArgSpec
    | 0 => (vars, specs)
    | r + 1 =>
      if h : k < xs.size then
        let x := xs[k]
        if target'.containsFVar x.fvarId! then
          go (k + 1) (vars.push x) (specs.push (.proj idx k tys)) r
        else go (k + 1) vars specs r
      else (vars, specs)
  go 0 accVars accSpecs xs.size

/-- Flatten used `innerBs` appearing in `target`, returning `(holeTy, actualVal, argSpecs)`.
All `innerBs` are abstracted out of `holeTy` and `actualVal` so both live in the outer context. -/
private def flattenInnerBinders (isRaw : Bool) (innerBs : Array Lean.Expr) (idx : Nat)
    (target : Lean.Expr) (accVars : Array Lean.Expr) (accSpecs : Array CutArgSpec) :
    Nat → MetaM (Lean.Expr × Lean.Expr × Array CutArgSpec)
  | 0 => do
    let holeTy ← mkForallFVars accVars (← inferType target)
    let actualVal ← mkLambdaFVars accVars target
    return (holeTy, actualVal, accSpecs)
  | rem + 1 => do
    if h : idx < innerBs.size then
      let fv := innerBs[idx]
      let id := fv.fvarId!
      if !target.containsFVar id then
        return ← flattenInnerBinders isRaw innerBs (idx + 1) target accVars accSpecs rem
      if !isRaw && allProjOccs id target then
        if let some tys ← isTupValTy? (← inferType fv) then
          if !tys.isEmpty then
            return ← mkTupleLocalXs s!"k_{idx}_" 0 #[] (fun xs => do
              let tupE := mkValTupExpr tys xs
              let target' := reduceProdProjs (target.replaceFVar fv tupE)
              let (vars', specs') := collectUsedCutVars idx tys target' xs accVars accSpecs
              flattenInnerBinders isRaw innerBs (idx + 1) target' vars' specs' rem) tys
      flattenInnerBinders isRaw innerBs (idx + 1) target
        (accVars.push fv) (accSpecs.push (.whole idx)) rem
    else
      let holeTy ← mkForallFVars accVars (← inferType target)
      let actualVal ← mkLambdaFVars accVars target
      return (holeTy, actualVal, accSpecs)

private def skipBlocksTo (errPfx : String) (idx : Nat) (curBlks : Lean.Expr) :
    Nat → MetaM Lean.Expr
  | 0 => pure curBlks
  | rem + 1 => do
    let blksP ← peelBlocksCons curBlks
    unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
      errStrMeta s!"{errPfx}: block {idx} out of range"
    skipBlocksTo errPfx idx (blksP.getArg! 6) rem

private def primLamSpec? : PrimStep → Option (Lean.Expr × Nat × Name × Option Lean.Expr)
  | .let_ c => some (c, 5, `p, some (c.getArg! 4))
  | .roAddr c => some (c, 4, `ro, none)
  | .load c => some (c, 5, `ld, none)
  | .call c => some (c, 7, `r, none)
  | .callTable c => some (c, 8, `r, none)
  | .stackK c => some (c, 7, `res, none)
  | .entry c => some (c, 5, `Js, none)
  | _ => none

/-- Pass 1 of `c0_subexpr_slice!`: descend `cutSteps` inside `e0` to locate the cut subterm and
compute `(holeTy, actualVal, argSpecs)` in the outer context. -/
private def inspectCutPath (holeName : Name) (isRaw : Bool) (steps : List SubStep)
    (e0 : Lean.Expr) (innerBs : Array Lean.Expr)
    (letOps : Array (FVarId × Lean.Expr) := #[]) :
    Nat → MetaM (Lean.Expr × Lean.Expr × Array CutArgSpec)
  | 0 => errStrMeta s!"c0_subexpr_slice! (cut `{holeName}`): inspect fuel exhausted"
  | fuel + 1 => do
    let pfx := s!"c0_subexpr_slice! (cut `{holeName}`)"
    let (prim, r) ← resolvePrimStep pfx letOps e0 steps 512
    if let some (cur, kIdx, fb, op?) := primLamSpec? prim then
      return ← openLam (cur.getArg! kIdx) fb fun x b =>
        let lo' := match op? with | some op => letOps.push (x.fvarId!, op) | none => letOps
        inspectCutPath holeName isRaw r b (innerBs.push x) lo' fuel
    match prim with
    | .done => flattenInnerBinders isRaw innerBs 0 e0 #[] #[] innerBs.size
    | .peel cur => inspectCutPath holeName isRaw r cur innerBs letOps fuel
    | .store cur => inspectCutPath holeName isRaw r (cur.getArg! 6) innerBs letOps fuel
    | .jnz cur isT =>
      inspectCutPath holeName isRaw r (cur.getArg! (if isT then 4 else 5)) innerBs letOps fuel
    | .stackBody cur =>
      openLam (cur.getArg! 6) `sp fun p bodyP =>
        openLam bodyP `done fun done b =>
          inspectCutPath holeName isRaw r b ((innerBs.push p).push done) letOps fuel
    | .body cur idx =>
      openLam (cur.getArg! 4) `Js fun js blks0 => do
        let curBlks ← skipBlocksTo pfx idx blks0 idx
        let blksIdxP ← peelBlocksCons curBlks
        unless blksIdxP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
          errStrMeta s!"{pfx}: block {idx} out of range"
        openLam (blksIdxP.getArg! 5) `xs fun xs b =>
          inspectCutPath holeName isRaw r b ((innerBs.push js).push xs) letOps fuel
    | _ => errStrMeta s!"{pfx}: unhandled primitive step"

private def rebuildAppArg (cur : Lean.Expr) (argIdx : Nat) (newArg : Lean.Expr) : Lean.Expr :=
  mkAppN cur.getAppFn (cur.getAppArgs.set! argIdx newArg)

private def rewriteBlocksAt (errPfx : String) (idx : Nat) (curBlks : Lean.Expr)
    (onTarget : Lean.Expr → MetaM Lean.Expr) : Nat → MetaM Lean.Expr
  | 0 => do
    let blksP ← peelBlocksCons curBlks
    unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
      errStrMeta s!"{errPfx}: block {idx} out of range"
    return rebuildAppArg blksP 5 (← onTarget (blksP.getArg! 5))
  | m + 1 => do
    let blksP ← peelBlocksCons curBlks
    unless blksP.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
      errStrMeta s!"{errPfx}: block {idx} out of range"
    return rebuildAppArg blksP 6 (← rewriteBlocksAt errPfx idx (blksP.getArg! 6) onTarget m)

/-- Pass 2 of `c0_subexpr_slice!`: descend `cutSteps` inside `e0` and rebuild every enclosing
constructor with the cut site replaced by `kFVar arg_1 ... arg_d`. -/
private def rewriteCutPath (holeName : Name) (kFVar : Lean.Expr)
    (argSpecs : Array CutArgSpec) (steps : List SubStep) (e0 : Lean.Expr)
    (innerBs : Array Lean.Expr) (letOps : Array (FVarId × Lean.Expr) := #[]) :
    Nat → MetaM Lean.Expr
  | 0 => errStrMeta s!"c0_subexpr_slice! (cut `{holeName}`): rewrite fuel exhausted"
  | fuel + 1 => do
    let pfx := s!"c0_subexpr_slice! (cut `{holeName}`)"
    let (prim, r) ← resolvePrimStep pfx letOps e0 steps 512
    if let some (cur, kIdx, fb, op?) := primLamSpec? prim then
      let newLam ← openLam (cur.getArg! kIdx) fb fun x b => do
        let lo' := match op? with | some op => letOps.push (x.fvarId!, op) | none => letOps
        mkLambdaFVars #[x]
          (← rewriteCutPath holeName kFVar argSpecs r b (innerBs.push x) lo' fuel)
      return rebuildAppArg cur kIdx newLam
    match prim with
    | .done => return mkAppN kFVar (arrMap argSpecs (materializeCutArg innerBs))
    | .peel cur => rewriteCutPath holeName kFVar argSpecs r cur innerBs letOps fuel
    | .store cur =>
      let b' ← rewriteCutPath holeName kFVar argSpecs r (cur.getArg! 6) innerBs letOps fuel
      return rebuildAppArg cur 6 b'
    | .jnz cur isT =>
      let aIdx := if isT then 4 else 5
      let b' ← rewriteCutPath holeName kFVar argSpecs r (cur.getArg! aIdx) innerBs letOps fuel
      return rebuildAppArg cur aIdx b'
    | .stackBody cur =>
      let newBody ← openLam (cur.getArg! 6) `sp fun p bodyP => do
        let inner ← openLam bodyP `done fun done b => do
          let b' ← rewriteCutPath holeName kFVar argSpecs r b ((innerBs.push p).push done)
            letOps fuel
          mkLambdaFVars #[done] b'
        mkLambdaFVars #[p] inner
      return rebuildAppArg cur 6 newBody
    | .body cur idx =>
      let newBodies ← openLam (cur.getArg! 4) `Js fun js blks0 => do
        let blks' ← rewriteBlocksAt pfx idx blks0 (fun bLam =>
          openLam bLam `xs fun xs b => do
            let b' ← rewriteCutPath holeName kFVar argSpecs r b ((innerBs.push js).push xs)
              letOps fuel
            mkLambdaFVars #[xs] b') idx
        mkLambdaFVars #[js] blks'
      return rebuildAppArg cur 4 newBodies
    | _ => errStrMeta s!"{pfx}: unhandled primitive step"

private def applyCuts (cuts : List (Name × List SubStep × Bool)) (curSub : Lean.Expr)
    (kFVars actualVals : Array Lean.Expr)
    (k : Lean.Expr → Array Lean.Expr → Array Lean.Expr → MetaM Unit) : MetaM Unit := do
  match cuts with
  | [] => k curSub kFVars actualVals
  | (holeName, cutSteps, isRaw) :: rest => do
    let (holeTy, actualVal, argSpecs) ← inspectCutPath holeName isRaw cutSteps curSub #[] #[] 4096
    withLDD holeName holeTy fun kFVar => do
      let curSub' ← rewriteCutPath holeName kFVar argSpecs cutSteps curSub #[] #[] 4096
      applyCuts rest curSub' (kFVars.push kFVar) (actualVals.push actualVal) k

private def buildRawEqBinders (rawBs : Array Lean.Expr)
    (pMap : Array (FVarId × Lean.Expr × Array Lean.Expr)) : Array Lean.Expr :=
  arrFold rawBs #[] fun out fv =>
    match arrFind? pMap (fun p => if p.1 == fv.fvarId! then some p.2.2 else none) with
    | some xs => out ++ xs
    | none => out.push fv

private def tryDefEqRefl (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if a == b then return some (← mkEqRefl a)
  let saved ← Meta.saveState
  let ok ← try isDefEq a b catch _ => pure false
  saved.restore
  if ok then return some (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b))
  return none

private def applyWrapRange (wfs : Array Lean.Expr) (lo hi : Nat) (e : Lean.Expr) : Lean.Expr :=
  let rec go (i : Nat) (acc : Lean.Expr) : Nat → Lean.Expr
    | 0 => acc
    | r + 1 => if h : i < wfs.size then go (i + 1) (mkApp wfs[i] acc) r else acc
  go lo e (hi - lo)

/-- Try to build an `O(1)` (`Eq.refl`) or `O(depth / 16)` chunked `Eq.refl` proof of `lhs = rhs`
instead of an `O(depth × AST)` step-by-step `congrArg` chain. Falls back to `pfFallback` if
any step is polymorphic (cannot reduce via `isDefEq`). -/
private def buildCompactEqProof (tr : WalkTrace) (froms tos : Array Lean.Expr)
    (lhsSubst rhs pfFallback : Lean.Expr) : MetaM Lean.Expr := do
  if tr.wrapFns.size ≤ 20 then
    if let some pf ← tryDefEqRefl lhsSubst rhs then return pf
    return pfFallback
  let wfsSubst := arrMap tr.wrapFns (·.replaceFVars froms tos)
  let rec goCkpts (i prevIdx : Nat) (prevCur : Lean.Expr) (curPf? : Option Lean.Expr) :
      Nat → MetaM (Option (Option Lean.Expr × Lean.Expr × Nat))
    | 0 => pure (some (curPf?, prevCur, prevIdx))
    | r + 1 => do
      if h : i < tr.ckpts.size then
        let (lhsCkpt, curCkpt, ckIdx) := tr.ckpts[i]
        let lhsC := lhsCkpt.replaceFVars froms tos
        let curC := curCkpt.replaceFVars froms tos
        let pfNext? ← match curPf? with
          | none => tryDefEqRefl lhsC curC
          | some pfPrev =>
            let chunkLhs := applyWrapRange wfsSubst prevIdx ckIdx prevCur
            match ← tryDefEqRefl chunkLhs curC with
            | none => pure none
            | some pfChunk =>
              let exprTy ← inferType prevCur
              let wrapLam ← withLDD `_e exprTy fun ev =>
                mkLambdaFVars #[ev] (applyWrapRange wfsSubst prevIdx ckIdx ev)
              let pfLift ← mkCongrArg wrapLam pfPrev
              pure (some (← mkEqTrans pfLift pfChunk))
        let some pfNext := pfNext? | return none
        goCkpts (i + 1) ckIdx curC (some pfNext) r
      else pure (some (curPf?, prevCur, prevIdx))
  let some (curPf?, prevCur, prevIdx) ← goCkpts 0 0 lhsSubst none tr.ckpts.size | return pfFallback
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
      let wrapLam ← withLDD `_e exprTy fun ev =>
        mkLambdaFVars #[ev] (applyWrapRange wfsSubst prevIdx wfsSubst.size ev)
      let pfLift ← mkCongrArg wrapLam pfPrev
      mkEqTrans pfLift pfTail

/-- Open all leading `forall` binders of `lhsCur` (supporting `Fn`, `Func`, `Expr`, and chained
`c0_subexpr!` / `c0_subexpr_slice!` definitions) before invoking `k`. -/
private def openLeadingParams (lhsCur : Lean.Expr) (rawBs : Array Lean.Expr)
    (k : Lean.Expr → Lean.Expr → Array Lean.Expr → MetaM Unit) : Nat → MetaM Unit
  | 0 => do k lhsCur (← peelHeadExpr lhsCur) rawBs
  | fuel + 1 => do
    let ty ← whnfDef (← inferType lhsCur)
    match ty with
    | .forallE n d _ bi =>
      let nm := if n.isAnonymous then Name.mkSimple s!"p_{rawBs.size}" else n
      withLD nm bi d fun x => openLeadingParams (mkApp lhsCur x) (rawBs.push x) k fuel
    | _ => k lhsCur (← peelHeadExpr lhsCur) rawBs

@[noinline] private def addDeclMaybePub (isPub : Bool) (d : Declaration) (exp : Bool := false) :
    CoreM Unit :=
  if isPub then withExporting (addDecl d (forceExpose := exp))
  else withoutExporting (addDecl d)

@[noinline] private def finishSubexprDef (isPub isComp : Bool) (declName : Name)
    (dd : Declaration) : CoreM Unit := do
  addDeclMaybePub isPub dd (exp := isPub)
  let regPost : CoreM Unit := do
    setReducibleAttribute declName
    if isComp then compileDecl dd
  if isPub then withExporting regPost else withoutExporting regPost

private def allConstsInEnv (env : Environment) (e : Lean.Expr) : Bool :=
  !arrAny e.getUsedConstants fun c => (env.find? c).isNone

private def elabC0SubexprCore (id : Ident) (fnTerm : Term)
    (stepStxs : Array (TSyntax `c0SubexprStep))
    (cutStxs : Array (TSyntax `c0SubexprCut) := #[])
    (isPriv : Bool := false) (isComp : Bool := false) : CommandElabM Unit := do
  let steps ← arrMapCmd stepStxs parseSubStep
  let cuts ← arrMapCmd cutStxs parseSubCut
  let ns ← getCurrNamespace
  let rawDeclName := ns ++ id.getId
  let rawEqName := ns ++ Name.mkSimple (id.getId.toString ++ "_eq")
  liftTermElabM do
    let e0 ← instExpr (← Term.elabTerm fnTerm none)
    Term.synthesizeSyntheticMVarsNoPostponing
    let isFn := (← whnfDef (← inferType e0)).isConstOf ``LeanQbe.T.Fn
    let mut eCur := if isFn then mkApp (mkConst ``LeanQbe.T.Fn.body) e0 else e0
    let eCurTy ← whnfDef (← inferType eCur)
    let cond := isFn || eCurTy.isAppOf ``LeanQbe.T.Func ||
      (eCurTy.isForall && eCurTy.bindingName! == `V)
    if eCurTy.isForall && cond then
      eCur := mkApp2 eCur (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont)
    openLeadingParams eCur #[] (fun initLhs b0 initRawBs => do
      let pf0 ← mkExpectedTypeHint (← mkEqRefl b0) (← mkEq initLhs b0)
      walkSubSteps steps b0 initLhs pf0 initRawBs {} (fun sub lhsWrapped pfEnd rawBs tr =>
        applyCuts cuts sub #[] #[] fun subCut kFVars actualVals =>
          flattenBinders rawBs.toList subCut #[] #[] fun flatBs subFlat pMap => do
            let env ← getEnv
            let declName := if isPriv then mkPrivateName env rawDeclName else rawDeclName
            let eqName := if isPriv then mkPrivateName env rawEqName else rawEqName
            if env.contains declName then
              errStrMeta s!"c0_subexpr: '{rawDeclName}' already exists"
            let allBs := flatBs ++ kFVars
            let defTy ← mkForallFVars allBs (← inferType subFlat)
            let defVal ← mkLambdaFVars allBs subFlat
            let pubEnv := env.setExporting true
            let allPub := !isPriv && allConstsInEnv pubEnv defTy && allConstsInEnv pubEnv defVal
            let dd : Declaration := .defnDecl {
              name := declName, levelParams := [], type := defTy,
              value := defVal, hints := .abbrev, safety := .safe }
            finishSubexprDef allPub isComp declName dd
            unless (← getEnv).contains eqName do
              let eqBs := buildRawEqBinders rawBs pMap
              let froms := arrMap pMap (fun e => mkFVar e.1)
              let tos := arrMap pMap (·.2.1)
              let lhsSubst := lhsWrapped.replaceFVars froms tos
              let subSubst := sub.replaceFVars froms tos
              let pfSubst := pfEnd.replaceFVars froms tos
              let actualValsSubst := arrMap actualVals (·.replaceFVars froms tos)
              let rhs := mkAppN (mkConst declName) (flatBs ++ actualValsSubst)
              let pfLeaf ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq subSubst rhs)
              let pfFallback ← mkEqTrans pfSubst pfLeaf
              let eqValBody ← buildCompactEqProof tr froms tos lhsSubst rhs pfFallback
              let eqTy ← mkForallFVars eqBs (← mkEq lhsSubst rhs)
              let eqVal ← mkLambdaFVars eqBs eqValBody
              let eqAllPub := allPub && allConstsInEnv pubEnv eqTy && allConstsInEnv pubEnv eqVal
              let td : Declaration := .thmDecl {
                name := eqName, levelParams := [], type := eqTy, value := eqVal }
              addDeclMaybePub eqAllPub td) 4096) 256

public def elabC0SubexprImpl (id : Ident) (fnTerm : Term)
    (stepStxs : Array (TSyntax `c0SubexprStep))
    (cutStxs : Array (TSyntax `c0SubexprCut) := #[])
    (isPriv : Bool := false) (isComp : Bool := false) : CommandElabM Unit :=
  elabC0SubexprCore id fnTerm stepStxs cutStxs (isPriv := isPriv) (isComp := isComp)

private def findSubexprEqThm? (declName : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let cand1 := match declName with | .str p s => .str p (s ++ "_eq") | _ => declName
  if env.contains cand1 then return some cand1
  let cand2 := mkPrivateName env cand1
  if env.contains cand2 then return some cand2
  return none

private def stripForalls : Lean.Expr → Lean.Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ b => stripForalls b
  | e => e

private def wpExprView? (ty : Lean.Expr) : Option (Bool × Nat × Lean.Expr) :=
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then some (false, 4, ty.getArg! 4)
  else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then some (true, 5, ty.getArg! 5)
  else none

private def goalWpExprView? (ty : Lean.Expr) : Option (Bool × Bool × Lean.Expr) :=
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then some (false, false, ty.getArg! 4)
  else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then some (true, false, ty.getArg! 5)
  else if ty.isAppOfArity ``LeanQbe.T.Func.wp 8 then
    some (false, true, mkApp3 (ty.getArg! 3) (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont)
      (ty.getArg! 4))
  else if ty.isAppOfArity ``LeanQbe.T.Func.wpRo 9 then
    some (true, true, mkApp3 (ty.getArg! 4) (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont)
      (ty.getArg! 5))
  else none

private def mkWpCongrExpr (goalTy e1 e2 eqProof : Lean.Expr) : Option Lean.Expr :=
  if goalTy.isAppOfArity ``LeanQbe.T.wp 6 then
    some (mkAppN (mkConst ``wp_congr_expr)
      #[goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3,
        goalTy.getArg! 5, e1, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.wpRo 7 then
    some (mkAppN (mkConst ``wpRo_congr_expr)
      #[goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3,
        goalTy.getArg! 4, goalTy.getArg! 6, e1, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.Func.wp 8 then
    some (mkAppN (mkConst ``func_wp_eq)
      #[goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3,
        goalTy.getArg! 4, goalTy.getArg! 5, goalTy.getArg! 6, goalTy.getArg! 7, e2, eqProof])
  else if goalTy.isAppOfArity ``LeanQbe.T.Func.wpRo 9 then
    some (mkAppN (mkConst ``func_wpRo_eq)
      #[goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3,
        goalTy.getArg! 4, goalTy.getArg! 5, goalTy.getArg! 6, goalTy.getArg! 7,
        goalTy.getArg! 8, e2, eqProof])
  else none

private def tryApplyWithSubexprEqCore (mvarId : MVarId) (hTerm : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let goalTy := (← instExpr (← mvarId.getType)).cleanupAnnotations
  let some (goalIsRo, _, goalE) := goalWpExprView? goalTy | return none
  let hTy ← instExpr (← inferType hTerm)
  let concl := (stripForalls hTy).cleanupAnnotations
  if concl.isAppOfArity ``Eq 3 then
    let (hMvars, _, eqConcl) ← forallMetaTelescopeReducing hTy
    unless eqConcl.isAppOfArity ``Eq 3 do return none
    let e1 := eqConcl.getArg! 1; let e2 := eqConcl.getArg! 2
    if !(← isDefEq e1 goalE) then return none
    let eqProof ← instExpr (mkAppN hTerm hMvars)
    let some congrFn := mkWpCongrExpr goalTy (← instExpr e1) (← instExpr e2) eqProof | return none
    let out0 ← filterUnassignedList (← mvarId.apply congrFn)
    let out ← arrFoldMeta hMvars out0 fun acc mv => do
      let m := mv.mvarId!
      if !(← isAssignedMV m) && !listContainsMV acc m then return acc ++ [m]
      return acc
    return some out
  let some (hIsRo, _, hExpr) := wpExprView? concl | return none
  unless hIsRo == goalIsRo do return none
  let some headC := hExpr.getAppFn.consumeMData.constName? | return none
  if goalE.consumeMData.getAppFn.consumeMData.constName? == some headC then return none
  let some eqNm ← findSubexprEqThm? headC | return none
  let some eqInfo := (← getEnv).find? eqNm | return none
  let eqConst ← mkConstWithFreshMVarLevels eqNm
  let eqTy := eqInfo.instantiateTypeLevelParams eqConst.constLevels!
  let (eqMvars, _, eqConcl) ← forallMetaTelescopeReducing eqTy
  unless eqConcl.isAppOfArity ``Eq 3 do return none
  let lhs := eqConcl.getArg! 1; let rhs := eqConcl.getArg! 2
  if isSubExprHead goalE.consumeMData && !isSubExprHead lhs.consumeMData then return none
  if !(← isDefEq lhs goalE) then return none
  let eqProof ← instExpr (mkAppN eqConst eqMvars)
  let some congrFn := mkWpCongrExpr goalTy (← instExpr lhs) (← instExpr rhs) eqProof | return none
  let gs1 ← filterUnassignedList (← mvarId.apply congrFn)
  let eqMvarIds := arrMap eqMvars (·.mvarId!)
  let nonEq := gs1.filter fun m => !arrAny eqMvarIds (· == m)
  match nonEq with
  | [gWp] =>
    let out0 ← filterUnassignedList (← gWp.apply hTerm)
    let (out, ok) ← arrFoldMeta eqMvarIds (out0, true) fun (acc, ok) m => do
      if !ok || (← isAssignedMV m) then return (acc, ok)
      unless ← isProp (← m.getType) do return (acc, false)
      return (if listContainsMV acc m then acc else acc ++ [m], true)
    return if ok then some out else none
  | _ => return none

private def tryApplyWithSubexprEq (mvarId : MVarId) (hTerm : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let saved ← Meta.saveState
  try
    let res? ← tryApplyWithSubexprEqCore mvarId hTerm
    if res?.isNone then saved.restore
    return res?
  catch _ =>
    saved.restore
    return none

private def fsplitWpCore (mvarId : MVarId) (hStx : TSyntax `term) : TermElabM (List MVarId) :=
  withMVarCtxTerm mvarId do
    let ty := (← instExpr (← mvarId.getType)).cleanupAnnotations
    let cur ← match wpExprView? ty with
      | some (_, eIdx, e) =>
        let ePeeled := FC.HeadCore.peelBlocksGet e
        if ePeeled != e then
          mvarId.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! eIdx ePeeled))
        else pure mvarId
      | none => pure mvarId
    let hTerm ← Term.elabTerm hStx none
    if let some gs ← tryApplyWithSubexprEq cur hTerm then return gs
    filterUnassignedList (← cur.apply hTerm)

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

private def buildAstRwRules (terms : Array Lean.Expr) : MetaM (Array AstRwRule) :=
  arrFoldMeta terms #[] fun out pf => do
    let ty ← instExpr (← inferType pf)
    let concl := (stripForalls ty).consumeMData
    if let some (_, l, r) := concl.eq? then
      return out.push {
        proof := pf, type := ty,
        lhsHead := l.consumeMData.getAppFn.constName?,
        rhsHead := r.consumeMData.getAppFn.constName?
      }
    return out

private def tryMatchRuleDir? (rule : AstRwRule) (e : Lean.Expr) (symm : Bool) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let saved ← Meta.saveState
  let res? ← try
    let (mvs, _, concl) ← forallMetaTelescopeReducing rule.type
    match concl.consumeMData.eq? with
    | some (_, lhs, rhs) =>
      let (pat, repl) := if symm then (rhs, lhs) else (lhs, rhs)
      let ok ← try isDefEq pat e catch _ => pure false
      let allAssigned ← arrFoldMeta mvs true fun acc mv => do
        if !acc then return false else isAssignedMV mv.mvarId!
      if ok && allAssigned then
        let replI ← instExpr repl
        let pf0 ← instExpr (mkAppN rule.proof mvs)
        let pf1 ← if symm then mkEqSymm pf0 else pure pf0
        let pfTyped ← mkExpectedTypeHint pf1 (← mkEq e replI)
        pure (some (replI, pfTyped))
      else pure none
    | none => pure none
  catch _ => pure none
  saved.restore
  return res?

private def tryHeadRw? (rules : Array AstRwRule) (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if rules.isEmpty then return none
  let some hd := e.consumeMData.getAppFn.constName? | return none
  arrFindMeta? rules fun rule => do
    if rule.lhsHead == some hd then
      if let some r ← tryMatchRuleDir? rule e false then return some r
    if rule.rhsHead == some hd then
      if let some r ← tryMatchRuleDir? rule e true then return some r
    return none

private def mkFunextChainGo (xs : Array Lean.Expr) (curPf : Lean.Expr) : Nat → MetaM Lean.Expr
  | 0 => pure curPf
  | k + 1 => do
    let hLam ← mkLambdaFVars #[xs[k]!] curPf
    mkFunextChainGo xs (← mkAppM ``funext #[hLam]) k

private def mkFunextChain (xs : Array Lean.Expr) (hBody : Lean.Expr) : MetaM Lean.Expr :=
  mkFunextChainGo xs hBody xs.size

private def allArgsDefEq (pL pR : Lean.Expr) (idxs : Array Nat) : MetaM Bool := do
  let bad? ← arrFindMeta? idxs fun idx => do
    return if (← tryDefEqRefl (pL.getArg! idx) (pR.getArg! idx)).isSome then none else some ()
  return bad?.isNone

private def sameStraightLinePayloads (pL pR : Lean.Expr) :
    MetaM (Option (Nat × Option (Name × Lean.Expr))) := do
  if pL.isAppOfArity ``LeanQbe.T.Expr.store 7 && pR.isAppOfArity ``LeanQbe.T.Expr.store 7 then
    if ← allArgsDefEq pL pR #[3, 4, 5] then return some (6, none)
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
  unless ← allArgsDefEq pL pR checkIdxs do return none
  let kL := pL.getArg! kIdx; let kR := pR.getArg! kIdx
  let .forallE nL dL _ _ ← whnfDef (← inferType kL) | return none
  let .forallE _ dR _ _ ← whnfDef (← inferType kR) | return none
  let saved ← Meta.saveState
  let okDom ← try isDefEq dL dR catch _ => pure false
  saved.restore
  unless okDom do return none
  return some (kIdx, some (if nL.isAnonymous then fallbackNm else nL, dR))

private def betaContAt (kE x : Lean.Expr) : Lean.Expr :=
  match kE.consumeMData.headBeta with
  | .lam _ _ b _ => b.instantiate1 x
  | kC => mkApp kC x

private def proveBinaryCongr (lhs0 rhs0 pL pR : Lean.Expr) (preCount : Nat)
    (hA hB : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let pre := mkAppN pR.getAppFn (pR.getAppArgs.extract 0 preCount)
  let pLAligned := mkApp2 pre (pL.getArg! preCount) (pL.getArg! (preCount + 1))
  let some hPeelL ← tryDefEqRefl lhs0 pLAligned | return none
  let some hPeelR ← tryDefEqRefl pR rhs0 | return none
  let hCongr ← mkCongr (← mkCongrArg pre hA) hB
  return some (← mkEqTrans hPeelL (← mkEqTrans hCongr hPeelR))

private def finishAstChunk (proveSub : Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr))
    (curL curR : Lean.Expr) (xs : Array Lean.Expr) (rebuild : Lean.Expr → MetaM Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some hSub ← proveSub curL curR | return none
  let hLam ← mkFunextChain xs hSub
  let lamL ← mkLambdaFVars xs curL
  let lamR ← mkLambdaFVars xs curR
  let holeTy ← inferType lamR
  let ctxLam ← withLDD `_hole holeTy fun hole => do
    mkLambdaFVars #[hole] (← rebuild (mkAppN hole xs))
  let hMid ← mkCongrArg ctxLam hLam
  return some (mkApp ctxLam lamL, mkApp ctxLam lamR, hMid)

private def proveAstChunkSteps (rules : Array AstRwRule)
    (proveSub : Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr))
    (curL curR : Lean.Expr) (xs : Array Lean.Expr) (rebuild : Lean.Expr → MetaM Lean.Expr) :
    Nat → MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr))
  | 0 => finishAstChunk proveSub curL curR xs rebuild
  | rem' + 1 => do
    let rem := rem' + 1
    if curL == curR then return ← finishAstChunk proveSub curL curR xs rebuild
    if rem < 16 then
      if (← tryHeadRw? rules curL).isSome || (← tryHeadRw? rules curR).isSome then
        return ← finishAstChunk proveSub curL curR xs rebuild
    let pL ← peelHeadExpr curL
    let pR ← peelHeadExpr curR
    let some (kIdx, binder?) ← sameStraightLinePayloads pL pR | do
      if rem == 16 then return none else return ← finishAstChunk proveSub curL curR xs rebuild
    match binder? with
    | none =>
      let rebuild' := fun inner => rebuild (rebuildAppArg pR kIdx inner)
      proveAstChunkSteps rules proveSub (pL.getArg! kIdx) (pR.getArg! kIdx) xs rebuild' rem'
    | some (nm, domTy) =>
      withLDD nm domTy fun x => do
        let nextL := betaContAt (pL.getArg! kIdx) x
        let nextR := betaContAt (pR.getArg! kIdx) x
        let rebuild' := fun inner => do
          rebuild (rebuildAppArg pR kIdx (← mkLambdaFVars #[x] inner))
        proveAstChunkSteps rules proveSub nextL nextR (xs.push x) rebuild' rem'

private def proveBlocksEqCore (proveBody : Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr))
    (lhs0 rhs0 : Lean.Expr) : Nat → MetaM (Option Lean.Expr)
  | 0 => tryDefEqRefl lhs0 rhs0
  | fuel + 1 => do
    if lhs0 == rhs0 then return some (← mkEqRefl lhs0)
    let pL ← peelBlocksCons lhs0
    let pR ← peelBlocksCons rhs0
    if pL.isAppOfArity ``LeanQbe.T.Blocks.nil 3 && pR.isAppOfArity ``LeanQbe.T.Blocks.nil 3 then
      return ← tryDefEqRefl lhs0 rhs0
    if pL.isAppOfArity ``LeanQbe.T.Blocks.cons 7 && pR.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
      if ← allArgsDefEq pL pR #[3, 4] then
        let some hB ← proveBody (pL.getArg! 5) (pR.getArg! 5) | return none
        let some hRest ← proveBlocksEqCore proveBody (pL.getArg! 6) (pR.getArg! 6) fuel
          | return none
        return ← proveBinaryCongr lhs0 rhs0 pL pR 5 hB hRest
    tryDefEqRefl lhs0 rhs0

private def proveAstEqCore (rules : Array AstRwRule) (lhs0 rhs0 : Lean.Expr)
    (rwBudget : Nat := 32) : Nat → MetaM (Option Lean.Expr)
  | 0 => tryDefEqRefl lhs0 rhs0
  | fuel + 1 => do
    if lhs0 == rhs0 then return some (← mkEqRefl lhs0)
    if rwBudget > 0 then
      if let some (lhs1, hRwL) ← tryHeadRw? rules lhs0 then
        let some hRest ← proveAstEqCore rules lhs1 rhs0 (rwBudget - 1) fuel | return none
        return some (← mkEqTrans hRwL hRest)
      if let some (rhs1, hRwR) ← tryHeadRw? rules rhs0 then
        let some hRest ← proveAstEqCore rules lhs0 rhs1 (rwBudget - 1) fuel | return none
        return some (← mkEqTrans hRest (← mkEqSymm hRwR))
    let ty ← whnfDef (← inferType rhs0)
    if let .forallE n d _ bi := ty then
      let nm := if n.isAnonymous then `_x else n
      return ← withLD nm bi d fun x => do
        let appL := betaContAt lhs0 x; let appR := betaContAt rhs0 x
        let some hBody ← proveAstEqCore rules appL appR rwBudget fuel | return none
        let fL ← mkLambdaFVars #[x] appL; let fR ← mkLambdaFVars #[x] appR
        let hFun ← mkAppM ``funext #[← mkLambdaFVars #[x] hBody]
        let some hEtaL ← tryDefEqRefl lhs0 fL | return none
        let some hEtaR ← tryDefEqRefl fR rhs0 | return none
        return some (← mkEqTrans hEtaL (← mkEqTrans hFun hEtaR))
    let recFn := fun l r => proveAstEqCore rules l r rwBudget fuel
    if ty.isAppOfArity ``LeanQbe.T.Blocks 4 then
      return ← proveBlocksEqCore recFn lhs0 rhs0 fuel
    if ty.isAppOfArity ``LeanQbe.T.Expr 3 then
      if let some (midL, midR, hMid) ← proveAstChunkSteps rules recFn lhs0 rhs0 #[] pure 16 then
        let some hLeft ← tryDefEqRefl lhs0 midL | return none
        let some hRight ← tryDefEqRefl midR rhs0 | return none
        return some (← mkEqTrans hLeft (← mkEqTrans hMid hRight))
      let pL ← peelHeadExpr lhs0; let pR ← peelHeadExpr rhs0
      let binSpec? : Option (Array Nat × Nat) :=
        if (pL.isAppOfArity ``LeanQbe.T.Expr.jnz 6 && pR.isAppOfArity ``LeanQbe.T.Expr.jnz 6) ||
           (pL.isAppOfArity ``LeanQbe.T.Expr.group 6 &&
            pR.isAppOfArity ``LeanQbe.T.Expr.group 6) then some (#[3], 4)
        else if pL.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 &&
            pR.isAppOfArity ``LeanQbe.T.Expr.stackalloc 8 then some (#[3, 4, 5], 6)
        else none
      if let some (checkIdxs, preCount) := binSpec? then
        if ← allArgsDefEq pL pR checkIdxs then
          let some hA ← recFn (pL.getArg! preCount) (pR.getArg! preCount) | return none
          let some hB ← recFn (pL.getArg! (preCount + 1)) (pR.getArg! (preCount + 1)) | return none
          return ← proveBinaryCongr lhs0 rhs0 pL pR preCount hA hB
    tryDefEqRefl lhs0 rhs0

private def elabRwTermsGo (stxs : Array (TSyntax `term)) (i : Nat) (acc : Array Lean.Expr) :
    Nat → TacticM (Array Lean.Expr)
  | 0 => pure acc
  | r + 1 => do
    if h : i < stxs.size then
      let e ← Tactic.elabTerm stxs[i] none
      Term.synthesizeSyntheticMVarsNoPostponing
      elabRwTermsGo stxs (i + 1) (acc.push (← instExpr e)) r
    else pure acc

private def runC0AstEqTac (mvarId : MVarId) (rwStxs : Array (TSyntax `term)) :
    TacticM Unit := do
  let (_, g) ← mvarId.intros
  g.withContext do
    let rwTerms ← elabRwTermsGo rwStxs 0 #[] rwStxs.size
    let rules ← buildAstRwRules rwTerms
    let tgt := (← instExpr (← g.getType)).consumeMData
    let some (_, lhs, rhs) := tgt.eq?
      | errMeta m!"c0_ast_eq: expected equality goal, got{indentExpr tgt}"
    let some pf ← proveAstEqCore rules lhs rhs 32 8192
      | errStrMeta "c0_ast_eq: failed to prove AST equality"
    let pfTyped ← mkExpectedTypeHint pf tgt
    assignMV g pfTyped
    replaceMainGoal []

public def runC0AstEqTacImpl (rwStxs : Array (TSyntax `term)) : TacticM Unit := do
  runC0AstEqTac (← getMainGoal) rwStxs

end

end LeanQbe.T.FC.Ext
