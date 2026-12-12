/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import Std.Data.HashSet

/-!
# Generic C++0 Surface AST Structural Traversals (`LeanQbe.T.Frontend.C0.Cpp.AstMap`)

Reusable single-level child mappers, folders, predicates, and `bound`-scope-aware statement
walkers over `CppExpr`, `CppLVal`, `CppInitVal`, `CppCallTarget`, and `CppStmt`.

Eliminates duplicated 30-constructor boilerplate across `ConstRef`, `FnPtrLower`,
`LambdaDesugar`, and `MonoTemplates` while letting each pass override only its pass-specific
constructors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp.AstMap

open LeanQbe.T.Frontend.C0.Cpp

/-! ## 1. Monadic Single-Level Child Mappers -/

@[expose] public def mapTArgExprsM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) : TemplateArg → m TemplateArg
  | .exprArg e => do pure (.exprArg (← fExpr e))
  | .packExpandExpr e => do pure (.packExpandExpr (← fExpr e))
  | other => pure other

@[expose] public def mapTArgAllM {m : Type → Type} [Monad m]
    (fTy : QualType → m QualType) (fExpr : CppExpr → m CppExpr) :
    TemplateArg → m TemplateArg
  | .typeArg ty => do pure (.typeArg (← fTy ty))
  | .packExpandType ty => do pure (.packExpandType (← fTy ty))
  | .exprArg e => do pure (.exprArg (← fExpr e))
  | .packExpandExpr e => do pure (.packExpandExpr (← fExpr e))

@[expose] public def mapCaptureExprsM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) : LambdaCapture → m LambdaCapture
  | .initVal nm ie => do pure (.initVal nm (← fExpr ie))
  | .initRef nm ie => do pure (.initRef nm (← fExpr ie))
  | other => pure other

@[expose] public def foldTArgExpr {α : Type} (fExpr : α → CppExpr → α)
    (acc : α) : TemplateArg → α
  | .exprArg e | .packExpandExpr e => fExpr acc e
  | _ => acc

@[expose] public def foldTArgType {α : Type} (fTy : α → QualType → α)
    (acc : α) : TemplateArg → α
  | .typeArg ty | .packExpandType ty => fTy acc ty
  | _ => acc

@[expose] public def foldCaptureExpr {α : Type} (fExpr : α → CppExpr → α)
    (acc : α) : LambdaCapture → α
  | .initVal _ ie | .initRef _ ie => fExpr acc ie
  | _ => acc

/-- Map `fExpr` over every immediate `CppExpr` sub-expression of `e`. -/
@[expose] public def mapExprChildrenM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) (e : CppExpr) : m CppExpr := do
  match e with
  | .cast ty s => pure (.cast ty (← fExpr s))
  | .staticCast ty s => pure (.staticCast ty (← fExpr s))
  | .reinterpretCast ty s => pure (.reinterpretCast ty (← fExpr s))
  | .sizeofExpr s => pure (.sizeofExpr (← fExpr s))
  | .unary op s => pure (.unary op (← fExpr s))
  | .binary op l r => pure (.binary op (← fExpr l) (← fExpr r))
  | .ternary c t f => pure (.ternary (← fExpr c) (← fExpr t) (← fExpr f))
  | .field b fld => pure (.field (← fExpr b) fld)
  | .arrow p fld => pure (.arrow (← fExpr p) fld)
  | .index a i => pure (.index (← fExpr a) (← fExpr i))
  | .call fn isG args => pure (.call fn isG (← args.mapM fExpr))
  | .callExpr c args => pure (.callExpr (← fExpr c) (← args.mapM fExpr))
  | .methodCall o meth args => pure (.methodCall (← fExpr o) meth (← args.mapM fExpr))
  | .arrowMethodCall p meth args => pure (.arrowMethodCall (← fExpr p) meth (← args.mapM fExpr))
  | .ctorCall ty args => pure (.ctorCall ty (← args.mapM fExpr))
  | .stdMove s => pure (.stdMove (← fExpr s))
  | .stdCall fn ts args => pure (.stdCall fn ts (← args.mapM fExpr))
  | .optSome t v => pure (.optSome t (← fExpr v))
  | .expOk t1 t2 v? => pure (.expOk t1 t2 (← v?.mapM fExpr))
  | .expErr t1 t2 v => pure (.expErr t1 t2 (← fExpr v))
  | .spanMake t p n => pure (.spanMake t (← fExpr p) (← fExpr n))
  | .tupleLit es => pure (.tupleLit (← es.mapM fExpr))
  | .lambda defCap caps ps rt? isMut body =>
    let caps' ← caps.mapM (mapCaptureExprsM fExpr)
    let ps' ← ps.mapM fun p => do pure { p with defaultVal := ← p.defaultVal.mapM fExpr }
    pure (.lambda defCap caps' ps' rt? isMut body)
  | .templateCall path isG targs tail args =>
    let targs' ← targs.mapM (mapTArgExprsM fExpr)
    pure (.templateCall path isG targs' tail (← args.mapM fExpr))
  | .templateQualVar path isG targs tail =>
    pure (.templateQualVar path isG (← targs.mapM (mapTArgExprsM fExpr)) tail)
  | .methodTemplateCall obj isArr meth targs args =>
    let obj' ← fExpr obj
    let targs' ← targs.mapM (mapTArgExprsM fExpr)
    pure (.methodTemplateCall obj' isArr meth targs' (← args.mapM fExpr))
  | .packExpand s => pure (.packExpand (← fExpr s))
  | .foldExpr k op l r? => pure (.foldExpr k op (← fExpr l) (← r?.mapM fExpr))
  | other => pure other

/-- Map `fTy` over immediate `QualType`s and `fExpr` over immediate `CppExpr`s of `e`. -/
@[expose] public def mapExprTypesAndChildrenM {m : Type → Type} [Monad m]
    (fTy : QualType → m QualType) (fExpr : CppExpr → m CppExpr) (e : CppExpr) : m CppExpr := do
  match e with
  | .cast ty s => pure (.cast (← fTy ty) (← fExpr s))
  | .staticCast ty s => pure (.staticCast (← fTy ty) (← fExpr s))
  | .reinterpretCast ty s => pure (.reinterpretCast (← fTy ty) (← fExpr s))
  | .sizeofTy ty => pure (.sizeofTy (← fTy ty))
  | .alignofTy ty => pure (.alignofTy (← fTy ty))
  | .offsetof ty fld => pure (.offsetof (← fTy ty) fld)
  | .ctorCall ty args => pure (.ctorCall (← fTy ty) (← args.mapM fExpr))
  | .stdCall fn ts args => pure (.stdCall fn (← ts.mapM fTy) (← args.mapM fExpr))
  | .optSome ty? v => pure (.optSome (← ty?.mapM fTy) (← fExpr v))
  | .optNone ty? => pure (.optNone (← ty?.mapM fTy))
  | .expOk o? er? v? => pure (.expOk (← o?.mapM fTy) (← er?.mapM fTy) (← v?.mapM fExpr))
  | .expErr o? er? v => pure (.expErr (← o?.mapM fTy) (← er?.mapM fTy) (← fExpr v))
  | .spanMake ty? p l => pure (.spanMake (← ty?.mapM fTy) (← fExpr p) (← fExpr l))
  | .lambda defCap caps ps rt? isMut body =>
    let caps' ← caps.mapM (mapCaptureExprsM fExpr)
    let ps' ← ps.mapM fun p => do
      pure { p with ty := ← fTy p.ty, defaultVal := ← p.defaultVal.mapM fExpr }
    let rt'? ← rt?.mapM fTy
    pure (.lambda defCap caps' ps' rt'? isMut body)
  | .templateCall path isG targs tail args =>
    let targs' ← targs.mapM (mapTArgAllM fTy fExpr)
    pure (.templateCall path isG targs' tail (← args.mapM fExpr))
  | .templateQualVar path isG targs tail =>
    pure (.templateQualVar path isG (← targs.mapM (mapTArgAllM fTy fExpr)) tail)
  | .methodTemplateCall obj isArr meth targs args =>
    let obj' ← fExpr obj
    let targs' ← targs.mapM (mapTArgAllM fTy fExpr)
    pure (.methodTemplateCall obj' isArr meth targs' (← args.mapM fExpr))
  | other => mapExprChildrenM fExpr other

/-- Recursively map `fExpr` over every `CppExpr` inside a `CppLVal`. -/
@[expose] public partial def mapLValExprsM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) (lv : CppLVal) : m CppLVal := do
  match lv with
  | .var nm => pure (.var nm)
  | .deref p => pure (.deref (← fExpr p))
  | .arrow p fld => pure (.arrow (← fExpr p) fld)
  | .index a i => pure (.index (← fExpr a) (← fExpr i))
  | .dot b fld => pure (.dot (← mapLValExprsM fExpr b) fld)
  | .exprDot b fld => pure (.exprDot (← fExpr b) fld)

/-- Map `fExpr` over any expressions inside a `CppInitVal`. -/
@[expose] public def mapInitValExprsM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) (init : CppInitVal) : m CppInitVal := do
  match init with
  | .zeroInit => pure .zeroInit
  | .expr e => pure (.expr (← fExpr e))
  | .ctorArgs es => pure (.ctorArgs (← es.mapM fExpr))

/-- Map `fLVal` over `.lval` entries in a `CppCallTarget` list. -/
@[expose] public def mapCallTargetLValsM {m : Type → Type} [Monad m]
    (fLVal : CppLVal → m CppLVal) (tgts : List CppCallTarget) : m (List CppCallTarget) :=
  tgts.mapM fun
    | .lval lv => do pure (.lval (← fLVal lv))
    | other => pure other

/-- Map `fExpr`, `fLVal`, and `fStmt` over all immediate children of a `CppStmt`. -/
@[expose] public def mapStmtChildrenM {m : Type → Type} [Monad m]
    (fExpr : CppExpr → m CppExpr) (fLVal : CppLVal → m CppLVal)
    (fStmt : CppStmt → m CppStmt) (s : CppStmt) : m CppStmt := do
  match s with
  | .block ss => pure (.block (← ss.mapM fStmt))
  | .decl ty nm init => pure (.decl ty nm (← mapInitValExprsM fExpr init))
  | .autoDecl ty nm e => pure (.autoDecl ty nm (← fExpr e))
  | .structBindDecl isC isR vars e => pure (.structBindDecl isC isR vars (← fExpr e))
  | .ctorDecl ty nm args => pure (.ctorDecl ty nm (← args.mapM fExpr))
  | .assign lv op? rhs => pure (.assign (← fLVal lv) op? (← fExpr rhs))
  | .incDec lv isInc => pure (.incDec (← fLVal lv) isInc)
  | .exprStmt e => pure (.exprStmt (← fExpr e))
  | .callStmt tgts fn isG args =>
    pure (.callStmt (← mapCallTargetLValsM fLVal tgts) fn isG (← args.mapM fExpr))
  | .ifStmt c t e? => pure (.ifStmt (← fExpr c) (← fStmt t) (← e?.mapM fStmt))
  | .ifConstexprStmt c t e? =>
    pure (.ifConstexprStmt (← fExpr c) (← fStmt t) (← e?.mapM fStmt))
  | .whileStmt c b => pure (.whileStmt (← fExpr c) (← fStmt b))
  | .doWhileStmt b c => pure (.doWhileStmt (← fStmt b) (← fExpr c))
  | .forStmt i? c? st? b =>
    pure (.forStmt (← i?.mapM fStmt) (← c?.mapM fExpr) (← st?.mapM fStmt) (← fStmt b))
  | .rangeFor ty nm r b => pure (.rangeFor ty nm (← fExpr r) (← fStmt b))
  | .switchStmt scrut arms =>
    let scrut' ← fExpr scrut
    let arms' ← arms.mapM fun arm => do
      pure { arm with vals := ← arm.vals.mapM fExpr, body := ← arm.body.mapM fStmt }
    pure (.switchStmt scrut' arms')
  | .retStmt es => pure (.retStmt (← es.mapM fExpr))
  | .labelStmt l inner => pure (.labelStmt l (← fStmt inner))
  | .assumeStmt c => pure (.assumeStmt (← fExpr c))
  | .checkStmt c ln => pure (.checkStmt (← fExpr c) ln)
  | .assertStmt c ln => pure (.assertStmt (← fExpr c) ln)
  | .staticAssertStmt c msg => pure (.staticAssertStmt (← fExpr c) msg)
  | .tryStmt ty nm e => pure (.tryStmt ty nm (← fExpr e))
  | .tryVoidStmt e => pure (.tryVoidStmt (← fExpr e))
  | other => pure other

/-! ## 2. Pure Single-Level Folders and Boolean Predicates -/

/-- Fold `fExpr` over every immediate `CppExpr` sub-expression of `e`. -/
@[expose] public def foldExprChildren {α : Type} (fExpr : α → CppExpr → α)
    (acc : α) (e : CppExpr) : α :=
  match e with
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
  | .unary _ s | .stdMove s | .field s _ | .arrow s _ | .optSome _ s
  | .expErr _ _ s | .packExpand s => fExpr acc s
  | .expOk _ _ (some s) => fExpr acc s
  | .binary _ l r | .index l r | .spanMake _ l r => fExpr (fExpr acc l) r
  | .foldExpr _ _ l r? =>
    let a1 := fExpr acc l
    match r? with | some r => fExpr a1 r | none => a1
  | .ternary c t f => fExpr (fExpr (fExpr acc c) t) f
  | .call _ _ args | .ctorCall _ args | .stdCall _ _ args | .tupleLit args =>
    args.foldl fExpr acc
  | .callExpr c args | .methodCall c _ args | .arrowMethodCall c _ args =>
    args.foldl fExpr (fExpr acc c)
  | .templateQualVar _ _ targs _ =>
    targs.foldl (foldTArgExpr fExpr) acc
  | .templateCall _ _ targs _ args =>
    args.foldl fExpr (targs.foldl (foldTArgExpr fExpr) acc)
  | .methodTemplateCall obj _ _ targs args =>
    args.foldl fExpr (targs.foldl (foldTArgExpr fExpr) (fExpr acc obj))
  | .lambda _ caps ps _ _ _ =>
    let a1 := caps.foldl (foldCaptureExpr fExpr) acc
    ps.foldl (fun a p => match p.defaultVal with | some d => fExpr a d | none => a) a1
  | _ => acc

/-- Fold `fExpr` over every `CppExpr` inside a `CppLVal`. -/
@[expose] public partial def foldLValExprs {α : Type} (fExpr : α → CppExpr → α)
    (acc : α) (lv : CppLVal) : α :=
  match lv with
  | .var _ => acc
  | .deref p | .arrow p _ | .exprDot p _ => fExpr acc p
  | .index a i => fExpr (fExpr acc a) i
  | .dot b _ => foldLValExprs fExpr acc b

/-- Fold `fExpr` over any expressions inside a `CppInitVal`. -/
@[expose] public def foldInitValExprs {α : Type} (fExpr : α → CppExpr → α)
    (acc : α) (init : CppInitVal) : α :=
  match init with
  | .zeroInit => acc
  | .expr e => fExpr acc e
  | .ctorArgs es => es.foldl fExpr acc

/-- Fold `fExpr`, `fLVal`, and `fStmt` over all immediate children of `s`. -/
@[expose] public def foldStmtChildren {α : Type}
    (fExpr : α → CppExpr → α) (fLVal : α → CppLVal → α) (fStmt : α → CppStmt → α)
    (acc : α) (s : CppStmt) : α :=
  match s with
  | .block ss => ss.foldl fStmt acc
  | .decl _ _ init => foldInitValExprs fExpr acc init
  | .autoDecl _ _ e | .structBindDecl _ _ _ e | .exprStmt e | .assumeStmt e
  | .checkStmt e _ | .assertStmt e _ | .staticAssertStmt e _ | .tryStmt _ _ e
  | .tryVoidStmt e => fExpr acc e
  | .ctorDecl _ _ es | .retStmt es => es.foldl fExpr acc
  | .assign lv _ r => fExpr (fLVal acc lv) r
  | .incDec lv _ => fLVal acc lv
  | .callStmt tgts _ _ args =>
    let a1 := tgts.foldl (fun a t => match t with | .lval lv => fLVal a lv | _ => a) acc
    args.foldl fExpr a1
  | .ifStmt c t e? | .ifConstexprStmt c t e? =>
    let a1 := fStmt (fExpr acc c) t
    match e? with | some el => fStmt a1 el | none => a1
  | .whileStmt c b | .doWhileStmt b c => fStmt (fExpr acc c) b
  | .forStmt i? c? st? b =>
    let a1 := match i? with | some i => fStmt acc i | none => acc
    let a2 := match c? with | some c => fExpr a1 c | none => a1
    let a3 := match st? with | some st => fStmt a2 st | none => a2
    fStmt a3 b
  | .rangeFor _ _ r b => fStmt (fExpr acc r) b
  | .switchStmt scrut arms =>
    arms.foldl (fun a arm => arm.body.foldl fStmt (arm.vals.foldl fExpr a)) (fExpr acc scrut)
  | .labelStmt _ inner => fStmt acc inner
  | _ => acc

/-- Fold `fTy` over immediate `QualType`s and `fExpr` over immediate `CppExpr`s of `e`. -/
@[expose] public def foldExprTypes {α : Type}
    (fTy : α → QualType → α) (fExpr : α → CppExpr → α) (acc : α) (e : CppExpr) : α :=
  let a1 := match e with
    | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _
    | .sizeofTy ty | .alignofTy ty | .offsetof ty _ | .ctorCall ty _ => fTy acc ty
    | .stdCall _ ts _ => ts.foldl fTy acc
    | .optSome t? _ | .optNone t? | .spanMake t? _ _ =>
      match t? with | some t => fTy acc t | none => acc
    | .expOk o? e? _ | .expErr o? e? _ =>
      let a0 := match o? with | some t => fTy acc t | none => acc
      match e? with | some t => fTy a0 t | none => a0
    | .templateQualVar _ _ targs _ | .templateCall _ _ targs _ _
    | .methodTemplateCall _ _ _ targs _ =>
      targs.foldl (foldTArgType fTy) acc
    | .lambda _ _ ps rt? _ _ =>
      let a0 := ps.foldl (fun a p => fTy a p.ty) acc
      match rt? with | some rt => fTy a0 rt | none => a0
    | _ => acc
  foldExprChildren fExpr a1 e

/-- Fold `fTy` over immediate `QualType`s, `fExpr` over `CppExpr`s, and `fStmt` over `CppStmt`s. -/
@[expose] public def foldStmtTypes {α : Type}
    (fTy : α → QualType → α) (fExpr : α → CppExpr → α) (fStmt : α → CppStmt → α)
    (acc : α) (s : CppStmt) : α :=
  let a1 := match s with
    | .decl ty _ _ | .autoDecl ty _ _ | .ctorDecl ty _ _
    | .tryStmt ty _ _ | .rangeFor ty _ _ _ => fTy acc ty
    | .usingStmt (.typeAlias _ tgt) => fTy acc tgt
    | .callStmt tgts _ _ _ =>
      tgts.foldl (fun a t => match t with | .decl dty _ => fTy a dty | _ => a) acc
    | _ => acc
  foldStmtChildren fExpr (foldLValExprs fExpr) fStmt a1 s

/-- Short-circuiting check whether any immediate `CppExpr` child of `e` satisfies `pExpr`. -/
@[expose] public def anyExprChildren (pExpr : CppExpr → Bool) (e : CppExpr) : Bool :=
  foldExprChildren (fun acc sub => acc || pExpr sub) false e

/-- Short-circuiting check whether any `CppExpr` inside `lv` satisfies `pExpr`. -/
@[expose] public def anyLValExprs (pExpr : CppExpr → Bool) (lv : CppLVal) : Bool :=
  foldLValExprs (fun acc sub => acc || pExpr sub) false lv

/-- Short-circuiting check whether any immediate child of `s` satisfies the predicates. -/
@[expose] public def anyStmtChildren (pExpr : CppExpr → Bool) (pLVal : CppLVal → Bool)
    (pStmt : CppStmt → Bool) (s : CppStmt) : Bool :=
  foldStmtChildren (fun acc e => acc || pExpr e) (fun acc lv => acc || pLVal lv)
    (fun acc st => acc || pStmt st) false s

/-! ## 3. Scope-Tracking (`bound : Std.HashSet String`) Statement Walkers -/

/-- Fold over a `CppStmt` while tracking lexically bound local names across blocks and loops. -/
@[expose] public def foldStmtScoped {α : Type}
    (fExpr : Std.HashSet String → α → CppExpr → α)
    (fLVal : Std.HashSet String → α → CppLVal → α)
    (fStmt : Std.HashSet String → α → CppStmt → α × Std.HashSet String)
    (fStmtList : Std.HashSet String → α → List CppStmt → α × Std.HashSet String)
    (bound : Std.HashSet String) (acc : α) (s : CppStmt) : α × Std.HashSet String :=
  match s with
  | .block ss => ((fStmtList bound acc ss).1, bound)
  | .decl _ nm init => (foldInitValExprs (fExpr bound) acc init, bound.insert nm)
  | .autoDecl _ nm e => (fExpr bound acc e, bound.insert nm)
  | .structBindDecl _ _ vars e =>
    let a1 := fExpr bound acc e
    let bnd' := vars.foldl (fun b v => if v.isDiscard then b else b.insert v.name) bound
    (a1, bnd')
  | .ctorDecl _ nm args => (args.foldl (fExpr bound) acc, bound.insert nm)
  | .assign lv _ rhs => (fExpr bound (fLVal bound acc lv) rhs, bound)
  | .incDec lv _ => (fLVal bound acc lv, bound)
  | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
  | .staticAssertStmt e _ | .tryVoidStmt e => (fExpr bound acc e, bound)
  | .tryStmt _ nm e => (fExpr bound acc e, bound.insert nm)
  | .callStmt tgts _ _ args =>
    let a1 := args.foldl (fExpr bound) acc
    tgts.foldl (fun (a, b) t => match t with
      | .decl _ nm => (a, b.insert nm)
      | .lval lv => (fLVal b a lv, b)
      | .discard => (a, b)) (a1, bound)
  | .ifStmt c t e? | .ifConstexprStmt c t e? =>
    let a1 := (fStmt bound (fExpr bound acc c) t).1
    let a2 := match e? with | some el => (fStmt bound a1 el).1 | none => a1
    (a2, bound)
  | .whileStmt c b | .doWhileStmt b c => ((fStmt bound (fExpr bound acc c) b).1, bound)
  | .forStmt i? c? st? b =>
    let (a1, fBnd) := match i? with
      | some (.block ss) => fStmtList bound acc ss
      | some i => fStmt bound acc i
      | none => (acc, bound)
    let a2 := match c? with | some c => fExpr fBnd a1 c | none => a1
    let a3 := match st? with | some st => (fStmt fBnd a2 st).1 | none => a2
    ((fStmt fBnd a3 b).1, bound)
  | .rangeFor _ nm r b => ((fStmt (bound.insert nm) (fExpr bound acc r) b).1, bound)
  | .switchStmt scrut arms =>
    let a1 := fExpr bound acc scrut
    let a2 := arms.foldl (fun a arm =>
      (fStmtList bound (arm.vals.foldl (fExpr bound) a) arm.body).1) a1
    (a2, bound)
  | .retStmt es => (es.foldl (fExpr bound) acc, bound)
  | .labelStmt _ inner => fStmt bound acc inner
  | _ => (acc, bound)

/-- Purely map a `CppStmt` while tracking lexically bound local names across blocks and loops. -/
@[expose] public def mapStmtScoped
    (fExpr : Std.HashSet String → CppExpr → CppExpr)
    (fLVal : Std.HashSet String → CppLVal → CppLVal)
    (fStmt : Std.HashSet String → CppStmt → CppStmt × Std.HashSet String)
    (fStmtList : Std.HashSet String → List CppStmt → List CppStmt × Std.HashSet String)
    (bound : Std.HashSet String) (s : CppStmt) : CppStmt × Std.HashSet String :=
  match s with
  | .block ss => (.block (fStmtList bound ss).1, bound)
  | .decl ty nm init =>
    (.decl ty nm (mapInitValExprsM (m := Id) (fExpr bound) init), bound.insert nm)
  | .autoDecl ty nm e => (.autoDecl ty nm (fExpr bound e), bound.insert nm)
  | .structBindDecl isC isR vars e =>
    let bnd' := vars.foldl (fun b v => if v.isDiscard then b else b.insert v.name) bound
    (.structBindDecl isC isR vars (fExpr bound e), bnd')
  | .ctorDecl ty nm args => (.ctorDecl ty nm (args.map (fExpr bound)), bound.insert nm)
  | .assign lv op? rhs => (.assign (fLVal bound lv) op? (fExpr bound rhs), bound)
  | .incDec lv isInc => (.incDec (fLVal bound lv) isInc, bound)
  | .exprStmt e => (.exprStmt (fExpr bound e), bound)
  | .callStmt tgts fn isG args =>
    let args' := args.map (fExpr bound)
    let (tgts', bnd') := tgts.foldl (fun (ts, b) t => match t with
      | .decl dty nm => (ts ++ [.decl dty nm], b.insert nm)
      | .lval lv => (ts ++ [.lval (fLVal b lv)], b)
      | .discard => (ts ++ [.discard], b)) ([], bound)
    (.callStmt tgts' fn isG args', bnd')
  | .ifStmt c t e? =>
    (.ifStmt (fExpr bound c) (fStmt bound t).1 (e?.map fun el => (fStmt bound el).1), bound)
  | .ifConstexprStmt c t e? =>
    (.ifConstexprStmt (fExpr bound c) (fStmt bound t).1
      (e?.map fun el => (fStmt bound el).1), bound)
  | .whileStmt c b => (.whileStmt (fExpr bound c) (fStmt bound b).1, bound)
  | .doWhileStmt b c => (.doWhileStmt (fStmt bound b).1 (fExpr bound c), bound)
  | .forStmt i? c? st? b =>
    let (i'?, fBnd) := match i? with
      | some (.block ss) => let (ss', b') := fStmtList bound ss; (some (.block ss'), b')
      | some i => let (i', b') := fStmt bound i; (some i', b')
      | none => (none, bound)
    (.forStmt i'? (c?.map (fExpr fBnd)) (st?.map fun st => (fStmt fBnd st).1)
      (fStmt fBnd b).1, bound)
  | .rangeFor ty nm r b =>
    (.rangeFor ty nm (fExpr bound r) (fStmt (bound.insert nm) b).1, bound)
  | .switchStmt scrut arms =>
    let arms' := arms.map fun arm =>
      { arm with vals := arm.vals.map (fExpr bound), body := (fStmtList bound arm.body).1 }
    (.switchStmt (fExpr bound scrut) arms', bound)
  | .retStmt es => (.retStmt (es.map (fExpr bound)), bound)
  | .labelStmt l inner =>
    let (inner', bnd') := fStmt bound inner
    (.labelStmt l inner', bnd')
  | .assumeStmt c => (.assumeStmt (fExpr bound c), bound)
  | .checkStmt c ln => (.checkStmt (fExpr bound c) ln, bound)
  | .assertStmt c ln => (.assertStmt (fExpr bound c) ln, bound)
  | .staticAssertStmt c m => (.staticAssertStmt (fExpr bound c) m, bound)
  | .tryStmt ty nm e => (.tryStmt ty nm (fExpr bound e), bound.insert nm)
  | .tryVoidStmt e => (.tryVoidStmt (fExpr bound e), bound)
  | other => (other, bound)

end LeanQbe.T.Frontend.C0.Cpp.AstMap
