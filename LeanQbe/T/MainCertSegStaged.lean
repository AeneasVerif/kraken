/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.MainCertLayoutStaged
public meta import LeanQbe.T.MainCertInlineMeta

/-!
# Staged Per-Pass Kernel Certificate Elaborator (`MainCertSegStaged`)

ISA-generic meta evaluator and kernel equality emitter splitting single-function and
multi-function `compileModuleFlat` verification across fine-grained per-pass `TFlat` and
`CrossPlan` literal equalities (`earlyOptFlat_eq`, `midStageFlat_eq*`, sub-staged
`pathCondOptFlat` / `pathCondOptFlatWith` / `condThreadPassFlat`, `compileModuleFlat_single`,
`compileModuleFlat_cons`) so heavy Arisca/Kissat functions verify within default kernel
heartbeats and `≤ 8 GiB` RSS with zero `.olean` bloat (intermediate literals use
`mkPrivateName` + `forceExpose := false`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

/-! ## 1. Shared Compact IR/Expr & Loop Helpers -/

@[noinline] private def mkNamePath (base : Name) (s : String) : Name :=
  (s.splitOn ".").foldl Name.str base

@[noinline] private def tc (s : String) : Lean.Expr :=
  Lean.mkConst (mkNamePath (`LeanQbe ++ `T) s)

@[noinline] private def cto (s : String) : Lean.Expr :=
  Lean.mkConst (mkNamePath (`LeanQbe ++ `T ++ `CondThreadOpt) s)

@[noinline] private def ofv (s : String) : Lean.Expr :=
  Lean.mkConst (mkNamePath (`LeanQbe ++ `T ++ `OptFlatValue) s)

@[noinline] private def natTyE : Lean.Expr := Lean.mkConst ``Nat
@[noinline] private def boolTyE : Lean.Expr := Lean.mkConst ``Bool
@[noinline] private def flatTyE : Lean.Expr := tc "TFlatFn"
@[noinline] private def crossPlanTyE : Lean.Expr := cto "CrossPlan"
@[noinline] private def bfTyE : Lean.Expr := cto "BoolFact"
@[noinline] private def boolE (b : Bool) : Lean.Expr :=
  Lean.mkConst (if b then ``Bool.true else ``Bool.false)
@[noinline] private def listTyE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.zero]) a
@[noinline] private def optTyE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``Option [.zero]) a
@[noinline] private def optNoneE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``Option.none [.zero]) a
@[noinline] private def optSomeE (a v : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Option.some [.zero]) a v
@[noinline] private def prodTyE (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) a b
@[noinline] private def prodMkE (a b x y : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) a b x y
@[noinline] private def eqTyE (ty l r : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Eq [.one]) ty l r
@[noinline] private def eqTy1E (ty l r : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Eq [.succ .zero]) ty l r
@[noinline] private def eqReflE (ty x : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [.one]) ty x
@[noinline] private def eqTransE (ty a b c h1 h2 : Lean.Expr) : Lean.Expr :=
  mkApp6 (Lean.mkConst ``Eq.trans [.one]) ty a b c h1 h2
@[noinline] private def congrArgE (aTy bTy x y fn h : Lean.Expr) : Lean.Expr :=
  mkApp6 (Lean.mkConst ``congrArg [.one, .one]) aTy bTy x y fn h
@[noinline] private def listNilE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.zero]) a
@[noinline] private def listConsE (a h t : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.cons [.zero]) a h t
@[noinline] private def listAppE (a x y : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.append [.zero]) a x y
@[noinline] private def iteBoolE (ty condE tE fE : Lean.Expr) : Lean.Expr :=
  mkApp5 (Lean.mkConst ``ite [.one]) ty
    (eqTyE boolTyE condE (boolE true))
    (mkApp2 (Lean.mkConst ``instDecidableEqBool) condE (boolE true)) tE fE
@[noinline] private def mkAppsT (s : String) (args : List Lean.Expr) : Lean.Expr :=
  args.foldl mkApp (tc s)
@[noinline] private def appF (s : String) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (tc s) asArg rsArg x
@[noinline] private def appV (s : String) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (ofv s) asArg rsArg x

@[noinline] private def addPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

@[noinline] private def addDefC (ns : Name) (s : String) (ty val : Lean.Expr) : CoreM Lean.Expr :=
  Lean.mkConst <$> addPrivDef (ns ++ Name.mkSimple s) ty val

@[noinline] private def addPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

@[noinline] private def addEqC (ns : Name) (s : String) (ty lhs rhs : Lean.Expr) :
    CoreM Lean.Expr :=
  Lean.mkConst <$> addPrivEq (ns ++ Name.mkSimple s) ty lhs rhs

@[noinline] private def addPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

@[noinline] private def addOrReusePrivDef (declNm : Name) (ty lit prevLit : Lean.Expr)
    (prevNm : Name) : CoreM Name :=
  if lit == prevLit then pure prevNm else addPrivDef declNm ty lit

@[noinline] private def foldIdxM {α : Type} (n : Nat) (init : α)
    (f : Nat → α → CoreM α) : CoreM α :=
  let rec go : Nat → Nat → α → CoreM α
    | 0, _, acc => pure acc
    | k + 1, i, acc => do
      let acc' ← f i acc
      go k (i + 1) acc'
  go n 0 init

/-! ## 2. CrossPlan / PVal Literal Encoders & Private Staging Trees -/

private def extKindToExpr : CondThreadOpt.ExtKind → Lean.Expr
  | .zext => cto "ExtKind.zext"
  | .sext => cto "ExtKind.sext"

private def mkNatLeTrue (m w : Nat) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit w)
    (eqReflE boolTyE (boolE true))

private def symBitsToExpr (w : Nat) : CondThreadOpt.SymBits w → Lean.Expr
  | .fkey k => mkApp2 (cto "SymBits.fkey") (mkNatLit w) (argKToExpr (.bits w) k)
  | .ext kind m w' _ src =>
    mkApp5 (cto "SymBits.ext") (extKindToExpr kind)
      (mkNatLit m) (mkNatLit w') (mkNatLeTrue m w') (argKToExpr (.bits m) src)

private def boolFactToExpr : CondThreadOpt.BoolFact → Lean.Expr
  | .varEq id b => mkApp2 (cto "BoolFact.varEq") (mkNatLit id) (Lean.toExpr b)
  | .cmpBits o w l r =>
    mkApp4 (cto "BoolFact.cmpBits") (cmpOpToExpr o) (mkNatLit w)
      (symBitsToExpr w l) (symBitsToExpr w r)
  | .cmpBool o l r =>
    mkApp3 (cto "BoolFact.cmpBool") (cmpOpToExpr o) (argKToExpr .bool l) (argKToExpr .bool r)

private def boolFactListToExpr (fs : List CondThreadOpt.BoolFact) : Lean.Expr :=
  mkExprList .zero bfTyE (fs.map boolFactToExpr)

private def extProvToExpr : CondThreadOpt.ExtProv → Lean.Expr
  | ⟨kind, m, w, _, src⟩ =>
    mkApp5 (cto "ExtProv.mk") (extKindToExpr kind)
      (mkNatLit m) (mkNatLit w) (mkNatLeTrue m w) (argKToExpr (.bits m) src)

private def pinfoToExpr (info : CondThreadOpt.PInfo) : Lean.Expr :=
  let idE := match info.id with
    | none => optNoneE natTyE
    | some n => optSomeE natTyE (mkNatLit n)
  let epTy := cto "ExtProv"
  let extE := match info.ext? with
    | none => optNoneE epTy
    | some ep => optSomeE epTy (extProvToExpr ep)
  mkApp4 (cto "PInfo.mk") idE (boolFactListToExpr info.tf) (boolFactListToExpr info.ff) extE

private def pvalFamE : Lean.Expr :=
  Lean.mkLambda `t .default (tc "Ty") (mkApp2 (cto "PVal") (tc "K") (Lean.mkBVar 0))

private def pvalSigmaTyE : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Sigma [.zero, .zero]) (tc "Ty") pvalFamE

private def pvalTrieTyE : Lean.Expr :=
  mkApp (tc "Trie") pvalSigmaTyE

private def pvalSigmaToExpr : (t : Ty) × CondThreadOpt.PVal K t → Lean.Expr
  | ⟨t, ⟨out, info⟩⟩ =>
    let tE := tyToExpr t
    let pvE := mkApp4 (cto "PVal.mk") (tc "K") tE (argKToExpr t out) (pinfoToExpr info)
    mkApp4 (Lean.mkConst ``Sigma.mk [.zero, .zero]) (tc "Ty") pvalFamE tE pvE

private def pvalTrieToExpr : Trie ((t : Ty) × CondThreadOpt.PVal K t) → Lean.Expr
  | .empty => mkApp (tc "Trie.empty") pvalSigmaTyE
  | .node val even odd =>
    let valE := match val with
      | none => optNoneE pvalSigmaTyE
      | some v => optSomeE pvalSigmaTyE (pvalSigmaToExpr v)
    mkApp4 (tc "Trie.node") pvalSigmaTyE valE (pvalTrieToExpr even) (pvalTrieToExpr odd)

private def wrapNode1Expr : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | n + 1, e => mkApp (cto "CrossPlan.node1") (wrapNode1Expr n e)

private def crossPlanBToExpr (goPlan : CondThreadOpt.CrossPlan → Lean.Expr) :
    CondThreadOpt.CrossPlanB → Lean.Expr
  | .nil => cto "CrossPlanB.nil"
  | .cons b bs => mkApp2 (cto "CrossPlanB.cons") (goPlan b) (crossPlanBToExpr goPlan bs)

private partial def crossPlanToExpr : CondThreadOpt.CrossPlan → Lean.Expr
  | .leaf => cto "CrossPlan.leaf"
  | .node1 k => mkApp (cto "CrossPlan.node1") (crossPlanToExpr k)
  | .node2 t e => mkApp2 (cto "CrossPlan.node2") (crossPlanToExpr t) (crossPlanToExpr e)
  | .jump tryInl => mkApp (cto "CrossPlan.jump") (Lean.toExpr tryInl)
  | .group bfs inls bs k =>
    let listBfTy := listTyE bfTyE
    let bfsE := mkExprList .zero listBfTy (bfs.map boolFactListToExpr)
    let inlsE := mkExprList .zero boolTyE (inls.map Lean.toExpr)
    mkApp4 (cto "CrossPlan.group") bfsE inlsE
      (crossPlanBToExpr crossPlanToExpr bs) (crossPlanToExpr k)

private def crossSplitThreshold : Nat := 300

private structure EvalCrossBlkItem (T : Type) where
  tsLit : Lean.Expr
  tsLen : Nat
  tailSigLit : Lean.Expr
  fsLit : Lean.Expr
  inELit : Lean.Expr
  bTree : T

private inductive EvalBuildCrossTree where
  | leaf (tfLit : Lean.Expr) (pLit : Lean.Expr)
  | jnz (nSpine : Nat) (wrapSpine : Lean.Expr → Lean.Expr)
      (inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' : Nat)
      (cLit ftLit feLit : Lean.Expr) (tTree eTree : EvalBuildCrossTree)
  | group (nSpine : Nat) (wrapSpine : Lean.Expr → Lean.Expr)
      (inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' sigLen : Nat)
      (sigLit bfsLit inlsLit : Lean.Expr)
      (blks : Array (EvalCrossBlkItem EvalBuildCrossTree)) (kTree : EvalBuildCrossTree)

private instance : Inhabited EvalBuildCrossTree := ⟨.leaf default default⟩
private instance {T : Type} [Inhabited T] : Inhabited (EvalCrossBlkItem T) :=
  ⟨⟨default, 0, default, default, default, default⟩⟩

private structure EvalCrossOnceExprImpl where
  asLen : Nat
  inE0Lit : Lean.Expr
  buildTree : EvalBuildCrossTree
  p0Lit : Lean.Expr
  pruneLits : Array Lean.Expr
  finalValid : Bool
  outLit? : Option Lean.Expr

/-- Opaque pre-evaluated `crossOptOnceFlat` sweep handle for staged kernel verification. -/
public structure EvalCrossOnceExpr where
  outLit? : Option Lean.Expr
  emit : Name → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → CoreM (Lean.Expr × Name)

public instance : Inhabited EvalCrossOnceExpr :=
  ⟨⟨none, fun _ _ _ _ _ => pure (default, .anonymous)⟩⟩

/-- Pre-evaluated literal expressions for one `pathCondOptFlat` or `pathCondOptFlatWith` pass. -/
public inductive EvalPathCondExpr where
  | leaf (outLit : Lean.Expr)
  | groupAuto (s1 s2 : EvalCrossOnceExpr)
  | groupPlans (v1 : Bool) (midLit? : Option Lean.Expr) (v2 : Bool) (outLit? : Option Lean.Expr)
  deriving Inhabited

/-- Pre-evaluated per-pass literal expressions for staged single-function kernel verification. -/
public structure EvalStagedPassData where
  e0aLit : Lean.Expr
  e0Lit : Lean.Expr
  e1a0Lit : Lean.Expr
  e1a1Lit : Lean.Expr
  e1aLit : Lean.Expr
  e1cLit : Lean.Expr
  e1bLit : Lean.Expr
  e1Lit : Lean.Expr
  tflatTyE : Lean.Expr
  tflatTyMidE : Lean.Expr
  m0Lit : Lean.Expr
  m1Lit : Lean.Expr
  m2aLit : Lean.Expr
  m2bLit : Lean.Expr
  m2Lit : Lean.Expr
  m3a0Lit : Lean.Expr
  m3aLit : Lean.Expr
  m3cLit : Lean.Expr
  m3bLit : Lean.Expr
  m3Lit : Lean.Expr
  m4a0Lit : Lean.Expr
  m4aLit : Lean.Expr
  m4Lit : Lean.Expr
  pc5a : EvalPathCondExpr
  ct5bMidLit? : Option Lean.Expr
  m5bLit : Lean.Expr
  m5c0Lit : Lean.Expr
  m5cLit : Lean.Expr
  cleanTail? : Option (Lean.Expr × Lean.Expr × EvalPathCondExpr)
  m5fLit : Lean.Expr
  m5Lit : Lean.Expr
  extCtorLit : Lean.Expr
  hintLit : Lean.Expr
  rawCodeLit : Lean.Expr
  codeLit : Lean.Expr
  crossPlans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan ×
    Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
  bndNat : Nat
  sig : SigEntry
  layout? : Option EvalLayoutStageData := none
  deriving Inhabited

/-- Pre-evaluated per-pass literal expressions for staged single-function `SegChunks` emission. -/
public structure EvalStagedFnData where
  md : EvalModuleData
  pass : EvalStagedPassData
  deriving Inhabited

/-! ## 3. CrossPlan Sub-Staged Proof Emitters -/

private inductive EmittedCrossTfTree where
  | leaf (tfC pLit : Lean.Expr)
  | jnz (tfC tfCoreE : Lean.Expr) (nSpine inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' : Nat)
      (cLit ftLit feLit : Lean.Expr) (tSub eSub : EmittedCrossTfTree)
  | group (tfC tfCoreE bsC : Lean.Expr) (nSpine inD' : Nat) (inE'Lit? : Option Lean.Expr)
      (outD' sigLen : Nat) (sigLit bfsLit inlsLit : Lean.Expr)
      (blks : Array (EvalCrossBlkItem EvalBuildCrossTree × EmittedCrossTfTree))
      (kSub : EmittedCrossTfTree)
  deriving Inhabited

private def emittedTfC : EmittedCrossTfTree → Lean.Expr
  | .leaf c _ | .jnz c .. | .group c .. => c

private partial def emitBuildCrossTf (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (rootTfC? : Option Lean.Expr) : EvalBuildCrossTree → CoreM EmittedCrossTfTree
  | .leaf tfLit pLit => do
    let tfC ← match rootTfC? with
      | some c => pure c
      | none => addDefC subNs "s_tf" tflatTyMidE tfLit
    return .leaf tfC pLit
  | .jnz n wrap inD' inE'Lit? outD' cLit ftLit feLit tTree eTree => do
    let tSub ← emitBuildCrossTf (subNs ++ `t) lRsE tflatTyMidE none tTree
    let eSub ← emitBuildCrossTf (subNs ++ `e) lRsE tflatTyMidE none eTree
    let tfCoreE := mkApp4 (tc "TFlat.jnz") lRsE cLit (emittedTfC tSub) (emittedTfC eSub)
    let tfC ← addDefC subNs "s_tf" tflatTyMidE (wrap tfCoreE)
    return .jnz tfC tfCoreE n inD' inE'Lit? outD' cLit ftLit feLit tSub eSub
  | .group n wrap inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit blks kTree => do
    let initBlkSubs : Array (EvalCrossBlkItem EvalBuildCrossTree × EmittedCrossTfTree) := #[]
    let blkSubs ← foldIdxM blks.size initBlkSubs fun i acc => do
      let item := blks[i]!
      let bSub ← emitBuildCrossTf (subNs ++ Name.mkSimple s!"b{i}") lRsE tflatTyMidE none item.bTree
      return acc.push (item, bSub)
    let kSub ← emitBuildCrossTf (subNs ++ `k) lRsE tflatTyMidE none kTree
    let bsValE ← foldIdxM blkSubs.size (mkApp (tc "TBlocks.nil") lRsE) fun revIdx bsValE => do
      let (item, bSub) := blkSubs[blkSubs.size - 1 - revIdx]!
      return mkApp5 (tc "TBlocks.cons") lRsE item.tsLit item.tailSigLit (emittedTfC bSub) bsValE
    let bsC ← addDefC subNs "s_bs" (mkApp2 (tc "TBlocks") lRsE sigLit) bsValE
    let tfCoreE := mkApp4 (tc "TFlat.group") lRsE sigLit bsC (emittedTfC kSub)
    let tfC ← addDefC subNs "s_tf" tflatTyMidE (wrap tfCoreE)
    return .group tfC tfCoreE bsC n inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit blkSubs kSub

private def emitCrossSpineWrap (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (nl : Nat) (factsE tfC tfCoreE : Lean.Expr) (nSpine inD inD' : Nat)
    (inEC inE'C : Lean.Expr) (outD outD' : Nat) (envC pCoreC : Lean.Expr)
    (corePf : Lean.Expr) : CoreM (Lean.Expr × Name) := do
  let bpTy (tfE : Lean.Expr) (d : Nat) (ieE : Lean.Expr) (od : Nat) (rhs : Lean.Expr) :=
    eqTyE crossPlanTyE
      (mkAppsT "CondThreadOpt.buildCrossPlan"
        [lRsE, mkNatLit nl, factsE, tfE, mkNatLit d, ieE, mkNatLit od, envC]) rhs
  if nSpine == 0 then
    return (pCoreC, ← addPrivThm (subNs ++ `h_bp) (bpTy tfC inD inEC outD pCoreC) corePf)
  let hCore := Lean.mkConst
    (← addPrivThm (subNs ++ `h_core) (bpTy tfCoreE inD' inE'C outD' pCoreC) corePf)
  let cdTy := prodTyE pvalTrieTyE natTyE
  let bcdTy := prodTyE natTyE cdTy
  let abcdTy := prodTyE tflatTyMidE bcdTy
  let abcdVal := prodMkE tflatTyMidE bcdTy tfCoreE
    (prodMkE natTyE cdTy (mkNatLit inD') (prodMkE pvalTrieTyE natTyE inE'C (mkNatLit outD')))
  let stepLhs := mkAppsT "stepCrossSpine"
    [lRsE, factsE, mkNatLit nSpine, tfC, mkNatLit inD, inEC, mkNatLit outD]
  let hStep ← addEqC subNs "h_sp" (optTyE abcdTy) stepLhs (optSomeE abcdTy abcdVal)
  let pNodeC ← addDefC subNs "s_p" crossPlanTyE (wrapNode1Expr nSpine pCoreC)
  let spinePf := mkAppsT "buildCrossPlan_of_stepCrossSpine"
    [lRsE, mkNatLit nl, factsE, envC, mkNatLit nSpine, tfC, tfCoreE,
      mkNatLit inD, mkNatLit inD', inEC, inE'C, mkNatLit outD, mkNatLit outD',
      pCoreC, hStep, hCore]
  return (pNodeC, ← addPrivThm (subNs ++ `h_bp) (bpTy tfC inD inEC outD pNodeC) spinePf)

private partial def emitBuildCrossPf (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (nl : Nat) (factsE : Lean.Expr) (inD : Nat) (inEC : Lean.Expr)
    (outD : Nat) (envC : Lean.Expr) : EmittedCrossTfTree → CoreM (Lean.Expr × Name)
  | .leaf tfC pLit => do
    let pC ← addDefC subNs "s_p" crossPlanTyE pLit
    let lhs := mkAppsT "CondThreadOpt.buildCrossPlan"
      [lRsE, mkNatLit nl, factsE, tfC, mkNatLit inD, inEC, mkNatLit outD, envC]
    return (pC, ← addPrivEq (subNs ++ `h_bp) crossPlanTyE lhs pC)
  | .jnz tfC tfCoreE nSpine inD' inE'Lit? outD' cLit ftLit feLit tSub eSub => do
    let inE'C ← match inE'Lit? with
      | none => pure inEC
      | some lit => addDefC subNs "s_ine" pvalTrieTyE lit
    let bfListTy := listTyE bfTyE
    let hJf ← addEqC subNs "h_jf" (prodTyE bfListTy bfListTy)
      (mkApp4 (tc "stagedCrossJnzFacts") factsE (mkNatLit inD') inE'C cLit)
      (prodMkE bfListTy bfListTy ftLit feLit)
    let (ptC, hTNm) ← emitBuildCrossPf (subNs ++ `t) lRsE tflatTyMidE nl ftLit
      inD' inE'C outD' envC tSub
    let (peC, hENm) ← emitBuildCrossPf (subNs ++ `e) lRsE tflatTyMidE nl feLit
      inD' inE'C outD' envC eSub
    let pCoreC ← addDefC subNs "s_pc" crossPlanTyE (mkApp2 (cto "CrossPlan.node2") ptC peC)
    let corePf := mkAppsT "buildCrossPlan_jnz_eq"
      [lRsE, mkNatLit nl, factsE, ftLit, feLit, cLit, emittedTfC tSub, emittedTfC eSub,
        mkNatLit inD', inE'C, mkNatLit outD', envC, ptC, peC,
        hJf, Lean.mkConst hTNm, Lean.mkConst hENm]
    emitCrossSpineWrap subNs lRsE tflatTyMidE nl factsE tfC tfCoreE nSpine inD inD'
      inEC inE'C outD outD' envC pCoreC corePf
  | .group tfC tfCoreE bsC nSpine inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit
      blkSubs kSub => do
    let inE'C ← match inE'Lit? with
      | none => pure inEC
      | some lit => addDefC subNs "s_ine" pvalTrieTyE lit
    let kTfC := emittedTfC kSub
    let bfListTy := listTyE bfTyE
    let bfsTy := listTyE bfListTy
    let inlsTy := listTyE boolTyE
    let hdrLhs := mkAppsT "stagedCrossGroupHdr"
      [lRsE, mkNatLit nl, factsE, mkNatLit inD', inE'C, mkNatLit outD', sigLit, bsC, kTfC]
    let hHdr ← addEqC subNs "h_hdr" (prodTyE bfsTy inlsTy) hdrLhs
      (prodMkE bfsTy inlsTy bfsLit inlsLit)
    let optOracleTy := optTyE (mkApp (cto "OracleBlk") lRsE)
    let envListTy := listTyE optOracleTy
    let ctxsE := mkAppsT "buildOracleCtxsFromInl"
      [lRsE, mkNatLit inD', inE'C, inlsLit, sigLit, bsC]
    let env'Val := listAppE optOracleTy
      (mkApp2 (Lean.mkConst ``List.reverse [.zero]) optOracleTy ctxsE) envC
    let env'C ← addDefC subNs "s_env" envListTy env'Val
    let nl' := nl + sigLen
    let initRes : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    let bResults ← foldIdxM blkSubs.size initRes fun i acc => do
      let (item, bSub) := blkSubs[i]!
      let bNs := subNs ++ Name.mkSimple s!"b{i}"
      let inEB_C ← addDefC bNs "s_bine" pvalTrieTyE item.inELit
      let hInEB ← addEqC bNs "h_bine" pvalTrieTyE
        (mkApp4 (tc "stagedStepPValBlkEnv") (mkNatLit inD') inE'C item.tsLit (mkNatLit outD'))
        inEB_C
      let (pbC, hbNm) ← emitBuildCrossPf bNs lRsE tflatTyMidE nl' item.fsLit
        (inD' + item.tsLen) inEB_C (outD' + item.tsLen) env'C bSub
      return acc.push (emittedTfC bSub, inEB_C, pbC, hInEB, Lean.mkConst hbNm)
    let crossPlanBTy := cto "CrossPlanB"
    let nilPf := mkAppsT "buildCrossPlanB_nil_eq"
      [lRsE, mkNatLit nl', mkNatLit inD', inE'C, mkNatLit outD', env'C]
    let initAcc := (listNilE bfListTy, mkApp (tc "TBlocks.nil") lRsE, cto "CrossPlanB.nil", nilPf)
    let (_, _, pbsAccE, hbsPf) ← foldIdxM blkSubs.size initAcc
      fun revIdx (bfsAccE, bsAccE, pbsAccE, hbsPf) => do
        let idx := blkSubs.size - 1 - revIdx
        let (item, _) := blkSubs[idx]!
        let (bTfC, inEB_C, pbC, hInEB, hB) := bResults[idx]!
        let pf' := mkAppsT "buildCrossPlanB_cons_eq"
          [lRsE, mkNatLit nl', item.fsLit, bfsAccE, item.tsLit, item.tailSigLit,
            bTfC, bsAccE, mkNatLit inD', inE'C, inEB_C, mkNatLit outD', env'C, pbC, pbsAccE,
            hInEB, hB, hbsPf]
        return (listConsE bfListTy item.fsLit bfsAccE,
          mkApp5 (tc "TBlocks.cons") lRsE item.tsLit item.tailSigLit bTfC bsAccE,
          mkApp2 (cto "CrossPlanB.cons") pbC pbsAccE, pf')
    let pbsC ← addDefC subNs "s_pbs" crossPlanBTy pbsAccE
    let hbsTy := eqTyE crossPlanBTy
      (mkAppsT "CondThreadOpt.buildCrossPlanB"
        [lRsE, mkNatLit nl', bfsLit, sigLit, bsC, mkNatLit inD', inE'C, mkNatLit outD', env'C]) pbsC
    let hBs := Lean.mkConst (← addPrivThm (subNs ++ `h_bs) hbsTy hbsPf)
    let (pkC, hKNm) ← emitBuildCrossPf (subNs ++ `k) lRsE tflatTyMidE nl' factsE
      inD' inE'C outD' env'C kSub
    let pCoreC ← addDefC subNs "s_pc" crossPlanTyE
      (mkApp4 (cto "CrossPlan.group") bfsLit inlsLit pbsC pkC)
    let corePf := mkAppsT "buildCrossPlan_group_eq"
      [lRsE, mkNatLit nl, factsE, mkNatLit inD', inE'C, mkNatLit outD', envC, env'C,
        sigLit, bsC, kTfC, bfsLit, inlsLit, pbsC, pkC,
        hHdr, eqReflE envListTy env'C, hBs, Lean.mkConst hKNm]
    emitCrossSpineWrap subNs lRsE tflatTyMidE nl factsE tfC tfCoreE nSpine inD inD'
      inEC inE'C outD outD' envC pCoreC corePf

private def emitBuildCrossPlanThm (subNs : Name) (lAsE lRsE tflatTyMidE tfC p0C : Lean.Expr)
    (st : EvalCrossOnceExprImpl) : CoreM Lean.Expr := do
  let lhs := appF "stagedBuildCrossPlan" lAsE lRsE tfC
  match st.buildTree with
  | .leaf .. => addEqC subNs "h_p0" crossPlanTyE lhs p0C
  | tree =>
    let bcNs := subNs ++ `bc
    let inE0C ← addDefC bcNs "s_ine0" pvalTrieTyE st.inE0Lit
    let hInE0 ← addEqC bcNs "h_ine0" pvalTrieTyE (mkApp (tc "stagedInitPValEnv") lAsE) inE0C
    let tfTree ← emitBuildCrossTf bcNs lRsE tflatTyMidE none tree
    let tfSharedC := emittedTfC tfTree
    let hTf ← addEqC bcNs "h_tf" tflatTyMidE tfC tfSharedC
    let envNilE := listNilE (optTyE (mkApp (cto "OracleBlk") lRsE))
    let (pRootC, hRootBpNm) ← emitBuildCrossPf bcNs lRsE tflatTyMidE 0 (listNilE bfTyE)
      st.asLen inE0C st.asLen envNilE tfTree
    let hPOut ← addEqC bcNs "h_pout" crossPlanTyE pRootC p0C
    let fullPf := mkAppsT "stagedBuildCrossPlan_eq"
      [lAsE, lRsE, tfC, tfSharedC, inE0C, pRootC, p0C,
        hTf, hInE0, Lean.mkConst hRootBpNm, hPOut]
    Lean.mkConst <$> addPrivThm (subNs ++ `h_p0) (eqTyE crossPlanTyE lhs p0C) fullPf

private def emitCrossRewritePf (subNs : Name) (lAsE lRsE tflatTyMidE planC tfC hVal : Lean.Expr)
    (valid : Bool) (outLit? : Option Lean.Expr) : CoreM (Lean.Expr × Lean.Expr) := do
  match valid, outLit? with
  | true, some outLit =>
    let outC ← addDefC subNs "s_out" tflatTyMidE outLit
    let hRw ← addEqC subNs "h_rw" tflatTyMidE
      (mkApp4 (tc "stagedRewriteCrossPlan") lAsE lRsE planC tfC) outC
    return (outC, mkAppsT "crossWithPlanFlat_eq_true" [lAsE, lRsE, planC, tfC, outC, hVal, hRw])
  | false, _ =>
    return (tfC, mkAppsT "crossWithPlanFlat_eq_false" [lAsE, lRsE, planC, tfC, hVal])
  | true, none => throwError "emitCrossRewritePf: missing outLit for valid plan"

private def emitCrossOnceThmImpl (subNs : Name) (lAsE lRsE tflatTyMidE tfC : Lean.Expr)
    (st : EvalCrossOnceExprImpl) : CoreM (Lean.Expr × Name) := do
  let p0C ← addDefC subNs "s_p0" crossPlanTyE st.p0Lit
  let k := st.pruneLits.size
  let pConsts ← foldIdxM k #[p0C] fun i acc => do
    return acc.push (← addDefC subNs s!"s_pr{i}" crossPlanTyE st.pruneLits[i]!)
  let pFinalC := pConsts[k]!
  let hP0 ← emitBuildCrossPlanThm subNs lAsE lRsE tflatTyMidE tfC p0C st
  let (vFalseCs, prEqCs) ← foldIdxM k ((#[] : Array Lean.Expr), (#[] : Array Lean.Expr))
    fun i (vfAcc, prAcc) => do
      let hVf ← addEqC subNs s!"h_vf{i}" boolTyE
        (mkApp4 (tc "stagedValidateCrossPlan") lAsE lRsE pConsts[i]! tfC) (boolE false)
      let hPr ← addEqC subNs s!"h_pr{i}" crossPlanTyE
        (mkApp4 (tc "stagedPruneCrossPlan") lAsE lRsE pConsts[i]! tfC) pConsts[i + 1]!
      return (vfAcc.push hVf, prAcc.push hPr)
  let hValFinal ← addEqC subNs "h_val" boolTyE
    (mkApp4 (tc "stagedValidateCrossPlan") lAsE lRsE pFinalC tfC) (boolE st.finalValid)
  let refInit : Lean.Expr :=
    if k < 12 then
      mkAppsT "refineCrossPlan_of_valid"
        [lAsE, lRsE, tfC, mkNatLit (11 - k), pFinalC, hValFinal]
    else eqReflE crossPlanTyE pFinalC
  let refPf ← foldIdxM k refInit fun revIdx refPf => do
    let i := k - 1 - revIdx
    return mkAppsT "refineCrossPlan_step"
      [lAsE, lRsE, tfC, mkNatLit (11 - i), pConsts[i]!, pConsts[i + 1]!, pFinalC,
        vFalseCs[i]!, prEqCs[i]!, refPf]
  let planEqPf := mkAppsT "planCrossOpt_eq" [lAsE, lRsE, tfC, p0C, pFinalC, hP0, refPf]
  let planEqTy := eqTyE crossPlanTyE (appF "CondThreadOpt.planCrossOpt" lAsE lRsE tfC) pFinalC
  let hPlan := Lean.mkConst (← addPrivThm (subNs ++ `h_plan) planEqTy planEqPf)
  let (outC, cwpPf) ← emitCrossRewritePf subNs lAsE lRsE tflatTyMidE pFinalC tfC hValFinal
    st.finalValid st.outLit?
  let oncePf := mkAppsT "crossOptOnceFlat_eq" [lAsE, lRsE, tfC, outC, pFinalC, hPlan, cwpPf]
  let onceTy := eqTyE tflatTyMidE (appF "OptFlatPathCond.crossOptOnceFlat" lAsE lRsE tfC) outC
  return (outC, ← addPrivThm (subNs ++ `h_once) onceTy oncePf)

/-! ## 4. Pre-Evaluation of Staged Passes -/

private def evalInitPValEnv (as : List Ty) : Trie ((t : Ty) × CondThreadOpt.PVal K t) :=
  OptFlatPlanKit.initEnv (fun {t} x next => CondThreadOpt.PVal.fresh t x next) as

private def evalWrapCrossNode1 : Nat → CondThreadOpt.CrossPlan → CondThreadOpt.CrossPlan
  | 0, p => p
  | n + 1, p => .node1 (evalWrapCrossNode1 n p)

private def evalBuildOracleCtxsFromInl {rs : List Ty} (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) :
    List Bool → {s : List (List Ty)} → TBlocks rs s →
    List (Option (CondThreadOpt.OracleBlk rs))
  | _, _, .nil => []
  | canInl :: inls, ts :: _, .cons b bs' =>
    some ⟨ts, b, inD, inE, canInl⟩ :: evalBuildOracleCtxsFromInl inD inE inls bs'
  | [], _, _ => []

private def evalCrossGroupHdr {rs : List Ty} (nl : Nat)
    (facts : List CondThreadOpt.BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (outD : Nat)
    {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs) :
    List (List CondThreadOpt.BoolFact) × List Bool :=
  let n := sig.length
  let nl' := nl + n
  let outerScoped := facts.filter (CondThreadOpt.boolFactScoped outD)
  let blkFactsArr := CondThreadOpt.buildCrossPlan.fixBlkFacts nl inD inE outD sig bs k n nl'
    outerScoped (min (n + 4) 12) (List.replicate n none)
  let blkFacts := CondThreadOpt.buildCrossPlan.finalizeBlkFacts outD outerScoped sig blkFactsArr
  (blkFacts, (CondThreadOpt.buildCrossPlan.mkCtxs inD inE outD blkFacts bs).2)

private def evalCrossJnzFacts (facts : List CondThreadOpt.BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (c : Arg K .bool) :
    List CondThreadOpt.BoolFact × List CondThreadOpt.BoolFact :=
  let cw := OptFlatPlanKit.resolveEnvArg inD inE c (fun _ => .imm default)
  let info := CondThreadOpt.pInfo cw
  match CondThreadOpt.resolveBool? facts cw with
  | some true | some false => (facts, facts)
  | none => (CondThreadOpt.pushFacts info.tf facts, CondThreadOpt.pushFacts info.ff facts)

private def peelCrossSpine (rs : List Ty) (facts : List CondThreadOpt.BoolFact) :
    TFlat rs → Nat → Trie ((t : Ty) × CondThreadOpt.PVal K t) → Nat →
    Nat × (Lean.Expr → Lean.Expr) × TFlat rs × Nat ×
      Trie ((t : Ty) × CondThreadOpt.PVal K t) × Nat
  | .let_ (ts := ts) op k, inD, inE, outD =>
    let opW : Op (CondThreadOpt.PVal K) ts :=
      ⟨op.code, OptFlatPlanKit.resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    let (inE', outD') := match CondThreadOpt.pcStep opW facts outD with
      | .elim res => (OptFlatPlanKit.insertTupEnv inD inE res, outD)
      | .emit _ wrap =>
        (OptFlatPlanKit.insertTupEnv inD inE (wrap (Tup.levels ts outD)), outD + ts.length)
    let (n, mkK, tf', inD2, inE2, outD2) := peelCrossSpine rs facts k (inD + ts.length) inE' outD'
    let wrapOne (ke : Lean.Expr) :=
      mkApp4 (tc "TFlat.let_") (listTyToExpr rs) (listTyToExpr ts) (opKToExpr op) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .load t a k, inD, inE, outD =>
    let inE' := inE.insert inD ⟨t, CondThreadOpt.PVal.fresh t outD outD⟩
    let (n, mkK, tf', inD2, inE2, outD2) := peelCrossSpine rs facts k (inD + 1) inE' (outD + 1)
    let wrapOne (ke : Lean.Expr) :=
      mkApp4 (tc "TFlat.load") (listTyToExpr rs) (tyToExpr t) (argKToExpr i64 a) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .store (t := t) v a k, inD, inE, outD =>
    let (n, mkK, tf', inD2, inE2, outD2) := peelCrossSpine rs facts k inD inE outD
    let wrapOne (ke : Lean.Expr) :=
      mkApp5 (tc "TFlat.store") (listTyToExpr rs) (tyToExpr t)
        (argKToExpr t v) (argKToExpr i64 a) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .call f (as := as) bs (hint := hint) args k, inD, inE, outD =>
    let inE' := OptFlatPlanKit.insertTupEnv inD inE
      (CondThreadOpt.freshPVals bs (Tup.levels bs outD) outD)
    let (n, mkK, tf', inD2, inE2, outD2) :=
      peelCrossSpine rs facts k (inD + bs.length) inE' (outD + bs.length)
    let wrapOne (ke : Lean.Expr) :=
      mkAppsT "TFlat.call"
        [listTyToExpr rs, Lean.toExpr f, listTyToExpr as, listTyToExpr bs,
          tupArgKToExpr as args, ke, inlineHintToExpr hint]
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | tf, inD, inE, outD => (0, id, tf, inD, inE, outD)

private partial def evalBuildCrossTree (rs : List Ty) (nl : Nat)
    (facts : List CondThreadOpt.BoolFact) (tf : TFlat rs) (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (outD : Nat)
    (env : List (Option (CondThreadOpt.OracleBlk rs))) :
    CondThreadOpt.CrossPlan × EvalBuildCrossTree :=
  if tflatSize tf < crossSplitThreshold || !CondThreadOpt.tflatHasGroup tf then
    let p := CondThreadOpt.buildCrossPlan nl facts tf inD inE outD env
    (p, .leaf (tflatToExpr rs tf) (crossPlanToExpr p))
  else
    let (n, wrapSpine, tf', inD', inE', outD') := peelCrossSpine rs facts tf inD inE outD
    if tflatSize tf' < crossSplitThreshold then
      let p := CondThreadOpt.buildCrossPlan nl facts tf inD inE outD env
      (p, .leaf (tflatToExpr rs tf) (crossPlanToExpr p))
    else
      let inE'Lit? := if n > 0 then some (pvalTrieToExpr inE') else none
      match tf' with
      | .jnz c t e =>
        let (ft, fe) := evalCrossJnzFacts facts inD' inE' c
        let (pt, tTree) := evalBuildCrossTree rs nl ft t inD' inE' outD' env
        let (pe, eTree) := evalBuildCrossTree rs nl fe e inD' inE' outD' env
        let p := evalWrapCrossNode1 n (.node2 pt pe)
        (p, .jnz n wrapSpine inD' inE'Lit? outD' (argKToExpr .bool c)
          (boolFactListToExpr ft) (boolFactListToExpr fe) tTree eTree)
      | .group (sig := sig) bs k =>
        let (blkFacts, blkInl) := evalCrossGroupHdr nl facts inD' inE' outD' bs k
        let newCtxs := evalBuildOracleCtxsFromInl inD' inE' blkInl bs
        let env' := newCtxs.reverse ++ env
        let nl' := nl + sig.length
        let rec goBs : {s : List (List Ty)} → List (List CondThreadOpt.BoolFact) →
            TBlocks rs s →
            CondThreadOpt.CrossPlanB × List (EvalCrossBlkItem EvalBuildCrossTree)
          | _, _, .nil => (.nil, [])
          | ts :: sig', bfs, .cons b bs' =>
            let fs := bfs.headD []
            let inEB := OptFlatPlanKit.insertTupEnv inD' inE'
              (CondThreadOpt.freshPVals ts (Tup.levels ts outD') outD')
            let (pb, bTree) := evalBuildCrossTree rs nl' fs b
              (inD' + ts.length) inEB (outD' + ts.length) env'
            let (pbs, items) := goBs bfs.tail bs'
            let item : EvalCrossBlkItem EvalBuildCrossTree := {
              tsLit := listTyToExpr ts, tsLen := ts.length,
              tailSigLit := listListTyToExpr sig', fsLit := boolFactListToExpr fs,
              inELit := pvalTrieToExpr inEB, bTree
            }
            (.cons pb pbs, item :: items)
        let (pbs, items) := goBs blkFacts bs
        let (pk, kTree) := evalBuildCrossTree rs nl' facts k inD' inE' outD' env'
        let p := evalWrapCrossNode1 n (.group blkFacts blkInl pbs pk)
        let bfsLit := mkExprList .zero (listTyE bfTyE) (items.map (·.fsLit))
        let inlsLit := mkExprList .zero boolTyE (blkInl.map Lean.toExpr)
        (p, .group n wrapSpine inD' inE'Lit? outD' sig.length (listListTyToExpr sig)
          bfsLit inlsLit items.toArray kTree)
      | _ =>
        let p := CondThreadOpt.buildCrossPlan nl facts tf inD inE outD env
        (p, .leaf (tflatToExpr rs tf) (crossPlanToExpr p))

private def evalValidateCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : Bool :=
  CondThreadOpt.validateCrossPlanFlat as.length
    (OptFlatPlanKit.initEnv (fun {t} _ next => CondThreadOpt.PVal.fresh t (some ()) next) as)
    0 .empty .empty as.length [] plan tf

private def evalPruneCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : CondThreadOpt.CrossPlan :=
  let inE :=
    OptFlatPlanKit.initEnv (fun {t} _ next => CondThreadOpt.PVal.fresh t (some ()) next) as
  let bad :=
    CondThreadOpt.collectBadJumps as.length inE 0 .empty .empty .empty as.length [] plan tf .empty
  CondThreadOpt.applyPrunes 0 bad plan

private def evalRewriteCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : TFlat rs :=
  OptFlatPathCond.rewriteCrossPlanFlat as.length
    (OptFlatPlanKit.initEnv (fun {t} x next => CondThreadOpt.PVal.fresh t (some x) next) as)
    0 .empty .empty as.length 0 [] plan tf

private def evalCrossOnce (as rs : List Ty) (tf : TFlat rs) : TFlat rs × EvalCrossOnceExpr :=
  let inE0 := evalInitPValEnv as
  let (p0, buildTree) := evalBuildCrossTree rs 0 [] tf as.length inE0 as.length []
  let rec goPrune : Nat → CondThreadOpt.CrossPlan → Array Lean.Expr →
      CondThreadOpt.CrossPlan × Array Lean.Expr × Bool
    | 0, cur, lits => (cur, lits, evalValidateCrossPlan as cur tf)
    | k + 1, cur, lits =>
      if evalValidateCrossPlan as cur tf then (cur, lits, true)
      else
        let cur' := evalPruneCrossPlan as cur tf
        goPrune k cur' (lits.push (crossPlanToExpr cur'))
  let (cur, pruneLits, valid) := goPrune 12 p0 #[]
  let inE0Lit := match buildTree with
    | .leaf .. => boolE false
    | _ => pvalTrieToExpr inE0
  let (out, outLit?) :=
    if valid then
      let out := evalRewriteCrossPlan as cur tf
      (out, some (tflatToExpr rs out))
    else (tf, none)
  let info : EvalCrossOnceExprImpl := {
    asLen := as.length, inE0Lit, buildTree, p0Lit := crossPlanToExpr p0,
    pruneLits, finalValid := valid, outLit?
  }
  (out, ⟨outLit?, fun subNs lAsE lRsE tflatTyMidE tfC =>
    emitCrossOnceThmImpl subNs lAsE lRsE tflatTyMidE tfC info⟩)

private def evalPathCondStage (plans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as rs : List Ty) (tf : TFlat rs) : TFlat rs × EvalPathCondExpr :=
  if !CondThreadOpt.tflatHasGroup tf then
    let out := OptFlatPathCond.pathCondCoreFlat as tf
    (out, .leaf (tflatToExpr rs out))
  else
    match plans? with
    | none =>
      let (mid, s1) := evalCrossOnce as rs tf
      let (out, s2) := evalCrossOnce as rs mid
      (out, .groupAuto s1 s2)
    | some (p1, p2) =>
      let v1 := evalValidateCrossPlan as p1 tf
      let mid := if v1 then evalRewriteCrossPlan as p1 tf else tf
      let midLit? := if v1 then some (tflatToExpr rs mid) else none
      let v2 := evalValidateCrossPlan as p2 mid
      let out := if v2 then evalRewriteCrossPlan as p2 mid else mid
      let outLit? := if v2 then some (tflatToExpr rs out) else none
      (out, .groupPlans v1 midLit? v2 outLit?)

private def evalStagedFnPassCore (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (h : I.Hints) (f : TFlatFn)
    (toExprHints : List I.Hints → Lean.Expr) (toExprDir : List I.Directive → Lean.Expr)
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData)) :
    Except String EvalStagedPassData := do
  if !f.wfCheck then throw s!"{f.name}: flat wfCheck failed"
  let e0a := OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
    (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body)))
  let e0 := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as e0a)
  let e1a0 := if hasAnyGroup e0 then OptFlatCfg.ifOptFlat false f.as e0 else e0
  let e1a1 := simplifyGroupFastFlat f.as e1a0
  let e1a := peelFastWithFlat 24 40 f.as e1a1
  let e1c := if hasAnyGroup e1a then TFlat.zeroPeelWith { peelBudget := 24 } e1a else e1a
  let e1b := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as e1c)
  let e1 := dcePFlatCfg OptConfig.o2 f.as e1b
  let ef : TFlatFn := ⟨f.name, f.as, f.rs, e1⟩
  if !ef.supportsSource lt then throw s!"{f.name}: unsupported source op for target"
  let as' := lt.legalSig ef.as
  let rs' := lt.legalSig ef.rs
  let m0 := legalFlat lt (as := ef.as) ef.body
  let m1 := OptFlatValue.copyFlat as' (OptFlatMem.divConstFlat as'
    (OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' m0)))
  let m2a := OptFlatLoadGather.loadGatherFlat as' (OptFlatMem.memLoadFlat as' m1)
  let m2b := OptFlatValue.gvnFlat as' m2a
  let m2 := OptFlatValue.foldFlat as' (OptFlatMem.assumeBitsFlat as' m2b)
  let m3a0 := simplifyGroupFastFlat as' (OptFlatCfg.ifOptFlat true as' m2)
  let m3a := OptFlatValue.foldFlat as' (OptFlatCfg.deadLoadElimFlat as' (assumeElimFlat m3a0))
  let m3c :=
    if hasAnyGroup m3a then TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } m3a else m3a
  let m3b := addrRangeOptFlatWith lt.foldAddrDisp as' m3c
  let m3 := OptFlatValue.gvnFlat as' m3b
  let m4a0 := if hasAnyGroup m3 then licmFlat as' m3 else m3
  let m4a := dcePFlatCfg OptConfig.o2 as' m4a0
  let m4 := if 0 < tflatLoops m4a then loopRotateFlat as' m4a else m4a
  let cp? := if h.crossData.isEmpty then none else CondThreadOpt.decodeCrossPlans h.crossData
  let p12? := cp?.map fun x => (x.1, x.2.1)
  let p34? := cp?.bind fun x => x.2.2
  let (m5a, pc5a) := evalPathCondStage p12? as' rs' m4
  let (ct1, ch1) := OptFlatBranch.condThreadPassOnceFlat as' false m5a
  let (ct5bMidLit?, m5b) :=
    if ch1 then (some (tflatToExpr rs' ct1), (OptFlatBranch.condThreadPassOnceFlat as' true ct1).1)
    else (none, ct1)
  let m5c0 := dcePFlatCfg OptConfig.o2 as' (OptFlatValue.foldFlat as' m5b)
  let m5c := if hasAnyGroup m5c0 then tailDupFlat as' m5c0 {} else m5c0
  let doCleanPath := tflatLoops m5c > 0 && tflatSize m5c ≥ 400
  let (cleanTail?, m5f) :=
    if doCleanPath then
      let m5d0 := OptFlatMem.memLoadFlat as' (OptFlatValue.gvnFlat as' m5c)
      let m5d := OptFlatValue.foldFlat as' (OptFlatLoop.licmPureFlat as' m5d0)
      let (m5e, pc5e) := evalPathCondStage p34? as' rs' m5d
      let m5f := OptFlatCfg.dcePWithFlat true false OptConfig.o2.dcePRounds as'
        (OptFlatValue.foldFlat as' m5e)
      (some (tflatToExpr rs' m5d0, tflatToExpr rs' m5d, pc5e), m5f)
    else
      (none, lateTailCleanFlatWith p34? as' m5c)
  let m5 := mergeRetsFlat m5f
  let mf : TFlatFn := ⟨ef.name, as', rs', m5⟩
  let ext := TFlat.ext mf.body
  let rawCode ← match Rega.lowerFlatFn I h ext mf with
    | .ok c => .ok c
    | .error e => .error s!"{f.name}: {e}"
  let code := I.postPair rawCode
  let bnd ← evalOneFnBoundCheck I raBytes exits nX maxBound ext0 f.name h ext
  let tflatTyE := mkApp (tc "TFlat") (listTyToExpr f.rs)
  let tflatTyMidE := mkApp (tc "TFlat") (listTyToExpr rs')
  let extCtorLit := mkApp4 (tc "Rega.Ext.mk")
    (listSigToExpr ext.callees) (listSymToExpr ext.exits)
    (Lean.toExpr ext.hasStackAlloc) (Lean.toExpr ext.hasCallInd)
  let hintsListE := toExprHints [h]
  if !hintsListE.isAppOfArity ``List.cons 3 then
    throw "evalStagedFnPass: expected singleton hints list literal"
  return {
    e0aLit := tflatToExpr f.rs e0a, e0Lit := tflatToExpr f.rs e0,
    e1a0Lit := tflatToExpr f.rs e1a0, e1a1Lit := tflatToExpr f.rs e1a1,
    e1aLit := tflatToExpr f.rs e1a, e1cLit := tflatToExpr f.rs e1c,
    e1bLit := tflatToExpr f.rs e1b, e1Lit := tflatToExpr f.rs e1,
    tflatTyE, tflatTyMidE,
    m0Lit := tflatToExpr rs' m0, m1Lit := tflatToExpr rs' m1,
    m2aLit := tflatToExpr rs' m2a, m2bLit := tflatToExpr rs' m2b,
    m2Lit := tflatToExpr rs' m2, m3a0Lit := tflatToExpr rs' m3a0,
    m3aLit := tflatToExpr rs' m3a, m3cLit := tflatToExpr rs' m3c,
    m3bLit := tflatToExpr rs' m3b, m3Lit := tflatToExpr rs' m3,
    m4a0Lit := tflatToExpr rs' m4a0, m4aLit := tflatToExpr rs' m4a,
    m4Lit := tflatToExpr rs' m4, pc5a, ct5bMidLit?,
    m5bLit := tflatToExpr rs' m5b, m5c0Lit := tflatToExpr rs' m5c0,
    m5cLit := tflatToExpr rs' m5c, cleanTail?,
    m5fLit := tflatToExpr rs' m5f, m5Lit := tflatToExpr rs' m5,
    extCtorLit, hintLit := hintsListE.getArg! 1,
    rawCodeLit := toExprDir rawCode, codeLit := toExprDir code,
    crossPlans? := cp?, bndNat := bnd, sig := mf.sig,
    layout? := layoutRunner?.bind fun run => run rawCode
  }

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedPassData` for staged kernel verification. -/
@[nospecialize] public def evalStagedFnPass (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (h : I.Hints) (f : TFlatFn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    Except String EvalStagedPassData :=
  evalStagedFnPassCore I lt raBytes ext0 exits nX maxBound h f
    (Lean.toExpr (α := List I.Hints)) (Lean.toExpr (α := List I.Directive)) layoutRunner?

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedFnData` for staged singleton `SegChunks` verification. -/
@[nospecialize] public def makeStagedFnEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    List TFlatFn → Except String EvalStagedFnData :=
  fun fs => do
    let [f] := fs
      | throw s!"staged fn cert: expected singleton TFlatFn list, got {fs.length}"
    let [h] := hs
      | throw s!"staged fn cert: expected singleton hints list, got {hs.length}"
    let pass ← evalStagedFnPassCore I lt raBytes ext0 exits nX maxBound h f
      (Lean.toExpr (α := List I.Hints)) (Lean.toExpr (α := List I.Directive)) layoutRunner?
    let mfSig : SigEntry := pass.sig
    let mf := midStageFlatWith lt h.crossData (earlyOptFlat f)
    let ext := TFlat.ext mf.body
    let code ← match Rega.lowerFlatFn I h ext mf with
      | .ok c => .ok (I.postPair c)
      | .error e => .error s!"{f.name}: {e}"
    let md ← evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt
      [(f.name, h, code, ext, mfSig)]
    return { md, pass }

/-- Build an ISA-erased per-function staged pass evaluator indexed by hint position `idx` and
accumulated callee table `extCallees`, suitable for a single `evalExpr` per `seg_cert!`. -/
@[nospecialize] public def makeStagedPassRunner (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX maxBound : Nat) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData :=
  fun idx extCallees f => do
    let some h := hs[idx]?
      | throw s!"staged cert: hint index {idx} out of range ({hs.length})"
    evalStagedFnPassCore I lt raBytes extCallees exits nX maxBound h f
      (Lean.toExpr (α := List I.Hints)) (Lean.toExpr (α := List I.Directive)) layoutRunner?

/-! ## 5. Early & Mid Staged Proof Emitters -/

private def addChainPrivDefs (auxNs : Name) (ty : Lean.Expr) (firstLit : Lean.Expr)
    (firstNm : Name) (rest : List (String × Lean.Expr)) : CoreM (Array Name) := do
  let (_, out) ← rest.foldlM (init := ((firstLit, firstNm), #[firstNm]))
    fun ((prevLit, prevNm), acc) (s, lit) => do
      let nm ← addOrReusePrivDef (auxNs ++ Name.mkSimple s) ty lit prevLit prevNm
      return ((lit, nm), acc.push nm)
  return out

private def emitEarlyThms (auxNs : Name) (f0C : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM (Lean.Expr × Name × Name) := do
  let e0aNm ← addPrivDef (auxNs ++ `s_e0a) sd.tflatTyE sd.e0aLit
  let nms ← addChainPrivDefs auxNs sd.tflatTyE sd.e0aLit e0aNm
    [("s_e0", sd.e0Lit), ("s_e1a0", sd.e1a0Lit), ("s_e1a1", sd.e1a1Lit),
     ("s_e1a", sd.e1aLit), ("s_e1c", sd.e1cLit), ("s_e1b", sd.e1bLit), ("s_e1", sd.e1Lit)]
  let e0aC := Lean.mkConst nms[0]!
  let e0C := Lean.mkConst nms[1]!
  let e1a0C := Lean.mkConst nms[2]!
  let e1a1C := Lean.mkConst nms[3]!
  let e1aC := Lean.mkConst nms[4]!
  let e1cC := Lean.mkConst nms[5]!
  let e1bC := Lean.mkConst nms[6]!
  let e1Nm := nms[7]!
  let e1C := Lean.mkConst e1Nm
  let fAsE := mkApp (tc "TFlatFn.as") f0C
  let fRsE := mkApp (tc "TFlatFn.rs") f0C
  let fBodyE := mkApp (tc "TFlatFn.body") f0C
  let efC ← addDefC auxNs "s_ef" flatTyE
    (mkApp4 (tc "TFlatFn.mk") (mkApp (tc "TFlatFn.name") f0C) fAsE fRsE e1C)
  let hE0a ← addEqC auxNs "h_e0a" sd.tflatTyE
    (appV "gvnFlat" fAsE fRsE (appV "copyFlat" fAsE fRsE
      (appV "canonFlat" fAsE fRsE (appV "foldFlat" fAsE fRsE fBodyE)))) e0aC
  let hE0Step ← addEqC auxNs "h_e0s" sd.tflatTyE
    (appV "foldFlat" fAsE fRsE (appV "copyFlat" fAsE fRsE e0aC)) e0C
  let hE0Pf := mkAppsT "earlyCore_eq_staged" [fAsE, fRsE, fBodyE, e0aC, e0C, hE0a, hE0Step]
  let if0E := iteBoolE sd.tflatTyE (mkApp2 (tc "hasAnyGroup") fRsE e0C)
    (mkApp4 (tc "OptFlatCfg.ifOptFlat") (boolE false) fAsE fRsE e0C) e0C
  let hE1a0 ← addEqC auxNs "h_e1a0" sd.tflatTyE if0E e1a0C
  let hE1a1 ← addEqC auxNs "h_e1a1" sd.tflatTyE (appF "simplifyGroupFastFlat" fAsE fRsE e1a0C) e1a1C
  let hE1a2 ← addEqC auxNs "h_e1a2" sd.tflatTyE
    (mkApp5 (tc "peelFastWithFlat") (mkNatLit 24) (mkNatLit 40) fAsE fRsE e1a1C) e1aC
  let sgFn := mkApp2 (tc "simplifyGroupFastFlat") fAsE fRsE
  let pfSg := eqTransE sd.tflatTyE (mkApp sgFn if0E) (mkApp sgFn e1a0C) e1a1C
    (congrArgE sd.tflatTyE sd.tflatTyE if0E e1a0C sgFn hE1a0) hE1a1
  let peelFn := mkApp4 (tc "peelFastWithFlat") (mkNatLit 24) (mkNatLit 40) fAsE fRsE
  let pfE1a := eqTransE sd.tflatTyE (mkApp peelFn (mkApp sgFn if0E)) (mkApp peelFn e1a1C) e1aC
    (congrArgE sd.tflatTyE sd.tflatTyE (mkApp sgFn if0E) e1a1C peelFn pfSg) hE1a2
  let hE1a := Lean.mkConst (← addPrivThm (auxNs ++ `h_e1a)
    (eqTyE sd.tflatTyE (appF "stagedEarlyMid" fAsE fRsE e0C) e1aC) pfE1a)
  let zpIfE := iteBoolE sd.tflatTyE (mkApp2 (tc "hasAnyGroup") fRsE e1aC)
    (mkApp3 (tc "TFlat.zeroPeelWith") (tc "stagedZpCfg24") fRsE e1aC) e1aC
  let hE1c ← addEqC auxNs "h_e1c" sd.tflatTyE zpIfE e1cC
  let fcOf (x : Lean.Expr) := appV "foldFlat" fAsE fRsE (appV "copyFlat" fAsE fRsE x)
  let hE1bs ← addEqC auxNs "h_e1bs" sd.tflatTyE (fcOf e1cC) e1bC
  let fcFn := Lean.mkLambda `x .default sd.tflatTyE (fcOf (Lean.mkBVar 0))
  let pfE1b := eqTransE sd.tflatTyE (fcOf zpIfE) (fcOf e1cC) e1bC
    (congrArgE sd.tflatTyE sd.tflatTyE zpIfE e1cC fcFn hE1c) hE1bs
  let hE1b := Lean.mkConst (← addPrivThm (auxNs ++ `h_e1b)
    (eqTyE sd.tflatTyE (appF "stagedEarlyZp" fAsE fRsE e1aC) e1bC) pfE1b)
  let hE1s ← addEqC auxNs "h_e1s" sd.tflatTyE
    (mkApp4 (tc "dcePFlatCfg") (tc "OptConfig.o2") fAsE fRsE e1bC) e1C
  let hE1Pf := mkAppsT "stagedEarlyTail_eq" [fAsE, fRsE, e0C, e1aC, e1bC, e1C, hE1a, hE1b, hE1s]
  let pf := mkAppsT "earlyOptFlat_eq" [f0C, e0C, e1C, hE0Pf, hE1Pf]
  let ty := eqTy1E flatTyE (mkApp (tc "earlyOptFlat") f0C) efC
  return (efC, ← addPrivThm (auxNs ++ `h_ef) ty pf, e1Nm)

private def emitCrossWithPlanStep (subNs : Name) (lAsE lRsE tflatTyMidE planC tfC : Lean.Expr)
    (valid : Bool) (outLit? : Option Lean.Expr) : CoreM (Lean.Expr × Name) := do
  let hVal ← addEqC subNs "h_val" boolTyE
    (mkApp4 (tc "stagedValidateCrossPlan") lAsE lRsE planC tfC) (boolE valid)
  let (outC, pf) ← emitCrossRewritePf subNs lAsE lRsE tflatTyMidE planC tfC hVal valid outLit?
  let stepTy := eqTyE tflatTyMidE
    (mkApp4 (tc "OptFlatPathCond.crossWithPlanFlat") lAsE lRsE planC tfC) outC
  return (outC, ← addPrivThm (subNs ++ `h_cwp) stepTy pf)

private def mkSomePlanPair (cp1C cp2C : Lean.Expr) : Lean.Expr :=
  let pairPlanTy := prodTyE crossPlanTyE crossPlanTyE
  optSomeE pairPlanTy (prodMkE crossPlanTyE crossPlanTyE cp1C cp2C)

private def emitPathCondThm (subNs : Name) (lAsE lRsE tflatTyMidE tfC : Lean.Expr)
    (plansC? : Option (Lean.Expr × Lean.Expr)) (pc : EvalPathCondExpr)
    (inLit? : Option Lean.Expr := none) : CoreM (Lean.Expr × Lean.Expr × Option Lean.Expr) := do
  let hgLhs := mkApp2 (cto "tflatHasGroup") lRsE tfC
  let mkPcTy (outC : Lean.Expr) : Lean.Expr := match plansC? with
    | none => eqTyE tflatTyMidE (appF "pathCondOptFlat" lAsE lRsE tfC) outC
    | some (cp1C, cp2C) =>
      eqTyE tflatTyMidE
        (mkApp4 (tc "OptFlatPathCond.pathCondOptFlatWith")
          (mkSomePlanPair cp1C cp2C) lAsE lRsE tfC) outC
  match plansC?, pc with
  | _, .leaf outLit =>
    let outC ← if inLit? == some outLit then pure tfC else addDefC subNs "s_out" tflatTyMidE outLit
    let hHg ← addEqC subNs "h_hg" boolTyE hgLhs (boolE false)
    let hCore ← addEqC subNs "h_core" tflatTyMidE
      (appF "OptFlatPathCond.pathCondCoreFlat" lAsE lRsE tfC) outC
    let pf := match plansC? with
      | none => mkAppsT "pathCondOptFlat_eq_leaf" [lAsE, lRsE, tfC, outC, hHg, hCore]
      | some (cp1C, cp2C) =>
        mkAppsT "pathCondOptFlatWith_eq_leaf" [lAsE, lRsE, cp1C, cp2C, tfC, outC, hHg, hCore]
    return (outC, Lean.mkConst (← addPrivThm (subNs ++ `h_pc) (mkPcTy outC) pf), some outLit)
  | none, .groupAuto s1 s2 =>
    let hHg ← addEqC subNs "h_hg" boolTyE hgLhs (boolE true)
    let (midC, h1Nm) ← s1.emit (subNs ++ `sw1) lAsE lRsE tflatTyMidE tfC
    let (outC, h2Nm) ← s2.emit (subNs ++ `sw2) lAsE lRsE tflatTyMidE midC
    let pf := mkAppsT "pathCondOptFlat_eq_group"
      [lAsE, lRsE, tfC, midC, outC, hHg, Lean.mkConst h1Nm, Lean.mkConst h2Nm]
    return (outC, Lean.mkConst (← addPrivThm (subNs ++ `h_pc) (mkPcTy outC) pf),
      s2.outLit?.orElse fun _ => s1.outLit?)
  | some (cp1C, cp2C), .groupPlans v1 midLit? v2 outLit? =>
    let hHg ← addEqC subNs "h_hg" boolTyE hgLhs (boolE true)
    let (midC, h1Nm) ←
      emitCrossWithPlanStep (subNs ++ `sw1) lAsE lRsE tflatTyMidE cp1C tfC v1 midLit?
    let (outC, h2Nm) ←
      emitCrossWithPlanStep (subNs ++ `sw2) lAsE lRsE tflatTyMidE cp2C midC v2 outLit?
    let pf := mkAppsT "pathCondOptFlatWith_eq_group"
      [lAsE, lRsE, cp1C, cp2C, tfC, midC, outC, hHg, Lean.mkConst h1Nm, Lean.mkConst h2Nm]
    return (outC, Lean.mkConst (← addPrivThm (subNs ++ `h_pc) (mkPcTy outC) pf),
      outLit?.orElse fun _ => midLit?)
  | _, _ => throwError "emitPathCondThm: mismatched CrossPlan option and trace"

private def emitCondThreadThm (subNs : Name) (lAsE lRsE tflatTyMidE m5aC : Lean.Expr)
    (midLit? : Option Lean.Expr) (m5bLit : Lean.Expr) (m5aLit? : Option Lean.Expr := none) :
    CoreM (Lean.Expr × Lean.Expr) := do
  let pTy := prodTyE tflatTyMidE boolTyE
  let m5bC ← if m5aLit? == some m5bLit then pure m5aC else addDefC subNs "s_m5b" tflatTyMidE m5bLit
  let pf ← match midLit? with
    | none =>
      let h1 ← addEqC subNs "h_ct1" pTy (appF "stagedCondThreadOnce1" lAsE lRsE m5aC)
        (prodMkE tflatTyMidE boolTyE m5bC (boolE false))
      pure <| mkAppsT "condThreadPassFlat_eq_false" [lAsE, lRsE, m5aC, m5bC, h1]
    | some midLit =>
      let midC ← addDefC subNs "s_ct1" tflatTyMidE midLit
      let h1 ← addEqC subNs "h_ct1" pTy (appF "stagedCondThreadOnce1" lAsE lRsE m5aC)
        (prodMkE tflatTyMidE boolTyE midC (boolE true))
      let h2 ← addEqC subNs "h_ct2" tflatTyMidE (appF "stagedCondThreadOnce2" lAsE lRsE midC) m5bC
      pure <| mkAppsT "condThreadPassFlat_eq_true" [lAsE, lRsE, m5aC, midC, m5bC, h1, h2]
  let ty := eqTyE tflatTyMidE (appF "condThreadPassFlat" lAsE lRsE m5aC) m5bC
  return (m5bC, Lean.mkConst (← addPrivThm (subNs ++ `h_m5b) ty pf))

private structure MidPreOut where
  lAsE : Lean.Expr
  lRsE : Lean.Expr
  mfC : Lean.Expr
  m4C : Lean.Expr
  m5c0C : Lean.Expr
  m5cNm : Name
  m5cC : Lean.Expr
  m5fC : Lean.Expr
  m5C : Lean.Expr
  midVals : List Lean.Expr
  midPfs : List Lean.Expr

private def emitMidPreCross (auxNs : Name) (ltE efC : Lean.Expr) (e1Nm : Name)
    (sd : EvalStagedPassData) : CoreM MidPreOut := do
  let m0Nm ← if sd.tflatTyE == sd.tflatTyMidE && sd.m0Lit == sd.e1Lit then pure e1Nm
    else addPrivDef (auxNs ++ `s_m0) sd.tflatTyMidE sd.m0Lit
  let nms ← addChainPrivDefs auxNs sd.tflatTyMidE sd.m0Lit m0Nm
    [("s_m1", sd.m1Lit), ("s_m2a", sd.m2aLit), ("s_m2b", sd.m2bLit), ("s_m2", sd.m2Lit),
     ("s_m3a0", sd.m3a0Lit), ("s_m3a", sd.m3aLit), ("s_m3c", sd.m3cLit), ("s_m3b", sd.m3bLit),
     ("s_m3", sd.m3Lit), ("s_m4a0", sd.m4a0Lit), ("s_m4a", sd.m4aLit), ("s_m4", sd.m4Lit),
     ("s_m5c0", sd.m5c0Lit), ("s_m5c", sd.m5cLit), ("s_m5f", sd.m5fLit), ("s_m5", sd.m5Lit)]
  let mc (i : Nat) := Lean.mkConst nms[i]!
  let (m0C, m1C, m2aC, m2bC, m2C) := (mc 0, mc 1, mc 2, mc 3, mc 4)
  let (m3a0C, m3aC, m3cC, m3bC, m3C) := (mc 5, mc 6, mc 7, mc 8, mc 9)
  let (m4a0C, m4aC, m4C) := (mc 10, mc 11, mc 12)
  let (m5c0C, m5cNm, m5cC, m5fC, m5C) := (mc 13, nms[14]!, mc 14, mc 15, mc 16)
  let efAsE := mkApp (tc "TFlatFn.as") efC
  let efRsE := mkApp (tc "TFlatFn.rs") efC
  let lAsE := mkApp2 (tc "LegalTarget.legalSig") ltE efAsE
  let lRsE := mkApp2 (tc "LegalTarget.legalSig") ltE efRsE
  let mfC ← addDefC auxNs "s_mf" flatTyE
    (mkApp4 (tc "TFlatFn.mk") (mkApp (tc "TFlatFn.name") efC) lAsE lRsE m5C)
  let mkEq (s : String) (lhs rhs : Lean.Expr) := addEqC auxNs s sd.tflatTyMidE lhs rhs
  let hM0 ← mkEq "h_m0"
    (mkApp4 (tc "legalFlat") ltE efAsE efRsE (mkApp (tc "TFlatFn.body") efC)) m0C
  let hM1 ← mkEq "h_m1" (appV "copyFlat" lAsE lRsE (appF "OptFlatMem.divConstFlat" lAsE lRsE
    (appV "canonFlat" lAsE lRsE (appV "foldFlat" lAsE lRsE m0C)))) m1C
  let hM2a ← mkEq "h_m2a" (appF "stagedMemLoadGather" lAsE lRsE m1C) m2aC
  let hM2b ← mkEq "h_m2b" (appV "gvnFlat" lAsE lRsE m2aC) m2bC
  let hM2 ← mkEq "h_m2" (appV "foldFlat" lAsE lRsE
    (appF "OptFlatMem.assumeBitsFlat" lAsE lRsE m2bC)) m2C
  let hM3a0 ← mkEq "h_m3a0" (appF "simplifyGroupFastFlat" lAsE lRsE
    (mkApp4 (tc "OptFlatCfg.ifOptFlat") (boolE true) lAsE lRsE m2C)) m3a0C
  let hM3a1 ← mkEq "h_m3a1" (appV "foldFlat" lAsE lRsE
    (appF "OptFlatCfg.deadLoadElimFlat" lAsE lRsE (mkApp2 (tc "assumeElimFlat") lRsE m3a0C))) m3aC
  let hM3aPf := mkAppsT "midStage_m3a_eq" [lAsE, lRsE, m2C, m3a0C, m3aC, hM3a0, hM3a1]
  let hM3c ← mkEq "h_m3c" (mkApp3 (tc "stagedCopyWiden") ltE lRsE m3aC) m3cC
  let hM3bStep ← mkEq "h_m3bs"
    (mkApp4 (tc "addrRangeOptFlatWith") (mkApp (tc "LegalTarget.foldAddrDisp") ltE) lAsE lRsE m3cC)
    m3bC
  let hM3bPf := mkAppsT "stagedCopyWidenAddrRange_eq"
    [ltE, lAsE, lRsE, m3aC, m3cC, m3bC, hM3c, hM3bStep]
  let hM3 ← mkEq "h_m3" (appV "gvnFlat" lAsE lRsE m3bC) m3C
  let hM4a0 ← mkEq "h_m4a0" (appF "stagedLicm" lAsE lRsE m3C) m4a0C
  let hM4aStep ← mkEq "h_m4as"
    (mkApp4 (tc "dcePFlatCfg") (tc "OptConfig.o2") lAsE lRsE m4a0C) m4aC
  let hM4aPf := mkAppsT "stagedLicmDce_eq" [lAsE, lRsE, m3C, m4a0C, m4aC, hM4a0, hM4aStep]
  let hM4 ← mkEq "h_m4" (appF "stagedLoopRot" lAsE lRsE m4aC) m4C
  return {
    lAsE := lAsE, lRsE := lRsE, mfC := mfC, m4C := m4C, m5c0C := m5c0C, m5cNm := m5cNm,
    m5cC := m5cC, m5fC := m5fC, m5C := m5C,
    midVals := [m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C],
    midPfs := [hM0, hM1, hM2a, hM2b, hM2, hM3aPf, hM3bPf, hM3, hM4aPf, hM4]
  }

private def emitCleanGuards (auxNs : Name) (lRsE m5cC : Lean.Expr) :
    CoreM (Lean.Expr × Lean.Expr) := do
  let loopsE := mkApp2 (tc "tflatLoops") lRsE m5cC
  let sizeE := mkApp2 (tc "tflatSize") lRsE m5cC
  let gt0E := mkApp2 (Lean.mkConst ``decide)
    (mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTyE (Lean.mkConst ``instLTNat) loopsE (mkNatLit 0))
    (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) loopsE)
  let mkGe (n : Nat) := mkApp2 (Lean.mkConst ``decide)
    (mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTyE (Lean.mkConst ``instLENat) sizeE (mkNatLit n))
    (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit n) sizeE)
  let hG ← addEqC auxNs "h_m5g" boolTyE (mkApp2 (Lean.mkConst ``or) gt0E (mkGe 32)) (boolE true)
  let hP ← addEqC auxNs "h_m5p" boolTyE (mkApp2 (Lean.mkConst ``and) gt0E (mkGe 400)) (boolE true)
  return (hG, hP)

private def emitMidThms (auxNs : Name) (isaE ltE efC h0C : Lean.Expr) (e1Nm : Name)
    (sd : EvalStagedPassData) : CoreM (Lean.Expr × Name) := do
  let pre ← emitMidPreCross auxNs ltE efC e1Nm sd
  let crossDataE := mkApp4 (tc "Hints.crossData")
    (mkApp (tc "Isa.Reg") isaE) (mkApp (tc "Isa.VReg") isaE) (mkApp (tc "Isa.Cond") isaE) h0C
  let decLhsE := mkApp (cto "decodeCrossPlans") crossDataE
  let pairPlanTy := prodTyE crossPlanTyE crossPlanTyE
  let optPairPlanTy := optTyE pairPlanTy
  let decInnerTy := prodTyE crossPlanTyE optPairPlanTy
  let decProdTy := prodTyE crossPlanTyE decInnerTy
  let decOptTy := optTyE decProdTy
  let (hCd, p12C?, p34C?, p34OptE) ← match sd.crossPlans? with
    | none =>
      let hCd ← addEqC auxNs "h_cd" decOptTy decLhsE (optNoneE decProdTy)
      pure (hCd, none, none, optNoneE pairPlanTy)
    | some (p1, p2, p34?) =>
      let cp1C ← addDefC auxNs "s_cp1" crossPlanTyE (crossPlanToExpr p1)
      let cp2C ← addDefC auxNs "s_cp2" crossPlanTyE (crossPlanToExpr p2)
      let (p34Pair?, p34OptE) ← match p34? with
        | none => pure (none, optNoneE pairPlanTy)
        | some (p3, p4) =>
          let cp3C ← addDefC auxNs "s_cp3" crossPlanTyE (crossPlanToExpr p3)
          let cp4C ← addDefC auxNs "s_cp4" crossPlanTyE (crossPlanToExpr p4)
          pure (some (cp3C, cp4C), mkSomePlanPair cp3C cp4C)
      let decRhsE := optSomeE decProdTy
        (prodMkE crossPlanTyE decInnerTy cp1C (prodMkE crossPlanTyE optPairPlanTy cp2C p34OptE))
      let hCd ← addEqC auxNs "h_cd" decOptTy decLhsE decRhsE
      pure (hCd, some (cp1C, cp2C), p34Pair?, p34OptE)
  let (m5aC, hM5a, m5aLit?) ← emitPathCondThm (auxNs ++ `pc5a) pre.lAsE pre.lRsE sd.tflatTyMidE
    pre.m4C p12C? sd.pc5a (some sd.m4Lit)
  let (m5bC, hM5b) ← emitCondThreadThm (auxNs ++ `ct5b) pre.lAsE pre.lRsE sd.tflatTyMidE
    m5aC sd.ct5bMidLit? sd.m5bLit m5aLit?
  let mkEq (s : String) (lhs rhs : Lean.Expr) := addEqC auxNs s sd.tflatTyMidE lhs rhs
  let hM5c0 ← mkEq "h_m5c0"
    (mkApp4 (tc "dcePFlatCfg") (tc "OptConfig.o2") pre.lAsE pre.lRsE
      (appV "foldFlat" pre.lAsE pre.lRsE m5bC)) pre.m5c0C
  let hM5c1 ← mkEq "h_m5c1" (appF "stagedTailDupOnly" pre.lAsE pre.lRsE pre.m5c0C) pre.m5cC
  let hM5cPf := mkAppsT "stagedTailDup_eq"
    [pre.lAsE, pre.lRsE, m5bC, pre.m5c0C, pre.m5cC, hM5c0, hM5c1]
  let valsBase := pre.midVals ++ [m5aC, m5bC]
  let pfsBase := pre.midPfs ++ [hM5a, hM5b]
  let pf ← match sd.cleanTail? with
    | some (m5d0Lit, m5dLit, pc5e) =>
      if p12C?.isSome && p34C?.isNone then
        throwError "emitMidThms: clean path requires decoded (p3, p4) plans"
      let (hG, hP) ← emitCleanGuards auxNs pre.lRsE pre.m5cC
      let m5d0Nm ← addOrReusePrivDef (auxNs ++ `s_m5d0) sd.tflatTyMidE m5d0Lit sd.m5cLit pre.m5cNm
      let m5dNm ← addOrReusePrivDef (auxNs ++ `s_m5d) sd.tflatTyMidE m5dLit m5d0Lit m5d0Nm
      let m5d0C := Lean.mkConst m5d0Nm
      let m5dC := Lean.mkConst m5dNm
      let hM5d0 ← mkEq "h_m5d0"
        (appF "OptFlatMem.memLoadFlat" pre.lAsE pre.lRsE
          (appV "gvnFlat" pre.lAsE pre.lRsE pre.m5cC)) m5d0C
      let hM5d1 ← mkEq "h_m5d1"
        (appV "foldFlat" pre.lAsE pre.lRsE
          (appF "OptFlatLoop.licmPureFlat" pre.lAsE pre.lRsE m5d0C)) m5dC
      let hM5dPf := mkAppsT "midStage_m5d_eq"
        [pre.lAsE, pre.lRsE, pre.m5cC, m5d0C, m5dC, hM5d0, hM5d1]
      let (m5eC, hM5e, _) ← emitPathCondThm (auxNs ++ `pc5e) pre.lAsE pre.lRsE sd.tflatTyMidE
        m5dC p34C? pc5e (some m5dLit)
      let hM5f ← mkEq "h_m5f"
        (appF "stagedDceO2" pre.lAsE pre.lRsE (appV "foldFlat" pre.lAsE pre.lRsE m5eC)) pre.m5fC
      let hM5m ← mkEq "h_m5m" (mkApp2 (tc "mergeRetsFlat") pre.lRsE pre.m5fC) pre.m5C
      let hM5Pf := mkAppsT "midStage_m5_clean_eq"
        [pre.lAsE, pre.lRsE, m5eC, pre.m5fC, pre.m5C, hM5f, hM5m]
      let cleanVals := valsBase ++ [pre.m5cC, m5dC, m5eC, pre.m5C]
      let cleanPfs := pfsBase ++ [hM5cPf, hG, hP, hM5dPf, hM5e, hM5Pf]
      match p12C?, p34C? with
      | none, _ =>
        let pfMid := mkAppsT "midStageFlat_eq_clean_path" ([ltE, efC] ++ cleanVals ++ cleanPfs)
        pure <| mkAppsT "midStageFlatWith_eq_none" [ltE, crossDataE, efC, pre.mfC, hCd, pfMid]
      | some (cp1C, cp2C), some (cp3C, cp4C) =>
        pure <| mkAppsT "midStageFlatWith_eq_plans_clean"
          ([ltE, crossDataE, efC, cp1C, cp2C, cp3C, cp4C] ++ cleanVals ++ [hCd] ++ cleanPfs)
      | some _, none => throwError "emitMidThms: unreachable"
    | none =>
      let hM5f ← match p12C? with
        | none => mkEq "h_m5f" (appF "lateTailCleanFlat" pre.lAsE pre.lRsE pre.m5cC) pre.m5fC
        | some _ =>
          mkEq "h_m5f" (mkApp4 (tc "lateTailCleanFlatWith") p34OptE pre.lAsE pre.lRsE pre.m5cC)
            pre.m5fC
      let hM5m ← mkEq "h_m5m" (mkApp2 (tc "mergeRetsFlat") pre.lRsE pre.m5fC) pre.m5C
      let shortVals := valsBase ++ [pre.m5C]
      match p12C? with
      | none =>
        let hM5Pf := mkAppsT "midStage_m5_short_eq"
          [pre.lAsE, pre.lRsE, m5bC, pre.m5cC, pre.m5fC, pre.m5C, hM5cPf, hM5f, hM5m]
        let pfMid := mkAppsT "midStageFlat_eq" ([ltE, efC] ++ shortVals ++ pfsBase ++ [hM5Pf])
        pure <| mkAppsT "midStageFlatWith_eq_none" [ltE, crossDataE, efC, pre.mfC, hCd, pfMid]
      | some (cp1C, cp2C) =>
        let hM5Pf := mkAppsT "midStage_m5_short_plans_eq"
          [p34OptE, pre.lAsE, pre.lRsE, m5bC, pre.m5cC, pre.m5fC, pre.m5C, hM5cPf, hM5f, hM5m]
        pure <| mkAppsT "midStageFlatWith_eq_plans"
          ([ltE, crossDataE, efC, cp1C, cp2C, p34OptE] ++ shortVals ++ [hCd] ++ pfsBase ++ [hM5Pf])
  let ty := eqTy1E flatTyE (mkApp3 (tc "midStageFlatWith") ltE crossDataE efC) pre.mfC
  return (pre.mfC, ← addPrivThm (auxNs ++ `h_mf) ty pf)

/-! ## 6. Chunk & Segment Certificate Emitters -/

private structure StagedFnStepOut where
  f0C : Lean.Expr
  efC : Lean.Expr
  mfC : Lean.Expr
  h0C : Lean.Expr
  extC : Lean.Expr
  codeE : Lean.Expr
  bndNat : Nat
  hWf : Lean.Expr
  hEf : Lean.Expr
  hSupp : Lean.Expr
  hMf : Lean.Expr
  hExt : Lean.Expr
  hLow : Lean.Expr
  hBnd : Lean.Expr
  deriving Inhabited

private def emitStagedFnStep (fnNs : Name) (b : CertBaseEnv)
    (extE flatFnE codeE : Lean.Expr) (sd : EvalStagedPassData) : CoreM StagedFnStepOut := do
  let f0C ← addDefC fnNs "s_f0" flatTyE flatFnE
  let hWf ← addEqC fnNs "h_wf" boolTyE (mkApp (tc "TFlatFn.wfCheck") f0C) (boolE true)
  let (efC, hEfNm, e1Nm) ← Lean.Core.withCurrHeartbeats <| emitEarlyThms fnNs f0C sd
  let hSupp ← addEqC fnNs "h_supp" boolTyE
    (mkApp2 (tc "TFlatFn.supportsSource") b.ltE efC) (boolE true)
  let h0C ← addDefC fnNs "s_h0" (mkApp (tc "Isa.Hints") b.isaE) sd.hintLit
  let (mfC, hMfNm) ← Lean.Core.withCurrHeartbeats <|
    emitMidThms fnNs b.isaE b.ltE efC h0C e1Nm sd
  let extTy := tc "Rega.Ext"
  let extC ← addDefC fnNs "s_ext" extTy sd.extCtorLit
  let hExt ← addEqC fnNs "h_ext" extTy
    (mkApp2 (tc "TFlat.ext") (mkApp (tc "TFlatFn.rs") mfC) (mkApp (tc "TFlatFn.body") mfC)) extC
  let rawCodeC ← addDefC fnNs "s_raw" b.listDirTy sd.rawCodeLit
  let strTy := Lean.mkConst ``String
  let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) strTy b.listDirTy
  let okOf (v : Lean.Expr) := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) strTy b.listDirTy v
  let hLow0 ← Lean.Core.withCurrHeartbeats <| addEqC fnNs "h_low0" excCodeTy
    (mkApp4 (tc "Rega.lowerFlatFn") b.isaE h0C extC mfC) (okOf rawCodeC)
  let hLowP ← Lean.Core.withCurrHeartbeats <|
    emitStagedPostPair fnNs b rawCodeC codeE sd.rawCodeLit sd.layout?
  let lowPf := mkAppsT "lowerFlatFnPost_eq"
    [b.isaE, h0C, extC, mfC, rawCodeC, codeE, hLow0, Lean.mkConst hLowP]
  let lowTy := eqTyE excCodeTy (mkApp4 (tc "lowerFlatFnPost") b.isaE h0C extC mfC) (okOf codeE)
  let hLow := Lean.mkConst (← addPrivThm (fnNs ++ `h_low) lowTy lowPf)
  let hBnd ← Lean.Core.withCurrHeartbeats <| addEqC fnNs "h_bnd" (optTyE natTyE)
    (mkAppsT "checkAndBoundExt" [b.isaE, b.raE, b.exitsE, b.nXE, extE, h0C, extC])
    (optSomeE natTyE (mkNatLit sd.bndNat))
  return {
    f0C := f0C, efC := efC, mfC := mfC, h0C := h0C, extC := extC, codeE := codeE,
    bndNat := sd.bndNat, hWf := hWf, hEf := Lean.mkConst hEfNm, hSupp := hSupp,
    hMf := Lean.mkConst hMfNm, hExt := hExt, hLow := hLow, hBnd := hBnd }

private def mkNextExtExpr (mfC extE : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  let listTyTy := listTyE (tc "Ty")
  let sigPairTy := prodTyE listTyTy listTyTy
  let sigPair := prodMkE listTyTy listTyTy
    (mkApp (tc "TFlatFn.as") mfC) (mkApp (tc "TFlatFn.rs") mfC)
  let sigE := prodMkE tys.symTy sigPairTy (mkApp (tc "TFlatFn.name") mfC) sigPair
  let entryE := prodMkE tys.sigTy tys.natTy sigE (mkNatLit bndNat)
  listConsE tys.sigEntryNatTy entryE extE

private def mkSingleFlatPf (b : CertBaseEnv) (extE : Lean.Expr) (st : StagedFnStepOut) :
    Lean.Expr :=
  mkAppsT "compileModuleFlat_single"
    [b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
      st.f0C, st.efC, st.mfC, st.h0C, st.extC, st.codeE, mkNatLit st.bndNat,
      st.hWf, st.hEf, st.hSupp, st.hMf, st.hExt, st.hLow, st.hBnd]

private def mkBoundEntryExpr (f0C : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  prodMkE tys.symTy tys.natTy (mkApp (tc "TFlatFn.name") f0C) (mkNatLit bndNat)

/-- Emit staged per-pass `compileModuleFlat` theorems (for a 1-fn or multi-fn chunk),
deriving `ac.cmNm` and `ac.metaNm` with zero `private def` leaks in any public theorem type. -/
public def emitStagedChunkThms (chunkNs : Name) (b : CertBaseEnv) (ac : AcycChunkNames)
    (fnsBaseE flatFnsConstE : Lean.Expr) (fnsFlatEqNm : Name)
    (chunkFlatEs : Array Lean.Expr) (chunkFlats : Array TFlatFn)
    (fnIdx0 : Nat) (chunkExt : List (SigEntry × Nat))
    (evalFn : Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData) :
    CoreM Unit := withOptions (fun o => Elab.async.set o false) do
  let k := chunkFlatEs.size
  if k == 0 || k != chunkFlats.size then
    throwError "emitStagedChunkThms: invalid chunk size ({k} vs {chunkFlats.size})"
  let some flatNm := ac.flatNm? | throwError "emitStagedChunkThms: missing flatNm"
  let some cmFlatNm := ac.cmFlatNm? | throwError "emitStagedChunkThms: missing cmFlatNm"
  let tys := mkCertTypes
  let hintTy := mkApp (tc "Isa.Hints") b.isaE
  let okPairTy := prodTyE b.listDirTy tys.listBoundsTy
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let mkCmFlatTy (extE fE hE cE bE : Lean.Expr) : Lean.Expr :=
    let lhs := mkAppsT "compileModuleFlat" [b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE, fE, hE]
    let rhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
      (prodMkE b.listDirTy tys.listBoundsTy cE bE)
    eqTy1E excTy lhs rhs
  let cmFlatPubTy := mkCmFlatTy (Lean.mkConst ac.extNm) (Lean.mkConst flatNm)
    (Lean.mkConst ac.hintsNm) (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm)
  if k == 1 then
    Lean.Core.withCurrHeartbeats do
      let sd ← match evalFn fnIdx0 chunkExt chunkFlats[0]! with
        | .ok v => pure v | .error e => throwError "{e}"
      let st ← emitStagedFnStep chunkNs b (Lean.mkConst ac.extNm) chunkFlatEs[0]!
        (Lean.mkConst ac.codeNm) sd
      addCertThm cmFlatNm cmFlatPubTy (mkSingleFlatPf b (Lean.mkConst ac.extNm) st)
  else
    let initLoop := (chunkExt, Lean.mkConst ac.extNm, (#[] : Array StagedFnStepOut),
      (#[] : Array Lean.Expr))
    let (_, _, steps, stepExtEs) ← foldIdxM k initLoop
      fun j (curExtList, curExtE, steps, stepExtEs) => do
        let (sd, st) ← Lean.Core.withCurrHeartbeats do
          let sd ← match evalFn (fnIdx0 + j) curExtList chunkFlats[j]! with
            | .ok v => pure v | .error e => throwError "{e}"
          let fnNs := chunkNs ++ Name.mkSimple s!"f{j}"
          let sCodeC ← addDefC fnNs "s_code" b.listDirTy sd.codeLit
          let st ← emitStagedFnStep fnNs b curExtE chunkFlatEs[j]! sCodeC sd
          pure (sd, st)
        return ((sd.sig, sd.bndNat) :: curExtList, mkNextExtExpr st.mfC curExtE st.bndNat,
          steps.push st, stepExtEs.push curExtE)
    let lastIdx := k - 1
    let stLast := steps[lastIdx]!
    let extLast := stepExtEs[lastIdx]!
    let tFlat0 := mkExprList .zero flatTyE [stLast.f0C]
    let tHints0 := mkExprList .zero hintTy [stLast.h0C]
    let tBounds0 := mkExprList .zero tys.symNatTy [mkBoundEntryExpr stLast.f0C stLast.bndNat]
    let tailThm0 ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{lastIdx}")
      (mkCmFlatTy extLast tFlat0 tHints0 stLast.codeE tBounds0) (mkSingleFlatPf b extLast stLast)
    let _ ← foldIdxM (k - 1) (tFlat0, tHints0, stLast.codeE, tBounds0, tailThm0)
      fun idx (tailFlatE, tailHintsE, tailCodeE, tailBoundsE, tailThmNm) => do
        let j := k - 2 - idx
        let st := steps[j]!
        let extE := stepExtEs[j]!
        let pf := mkAppsT "compileModuleFlat_cons"
          [b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
            st.f0C, st.efC, st.mfC, tailFlatE, st.h0C, tailHintsE,
            st.extC, st.codeE, mkNatLit st.bndNat, tailCodeE, tailBoundsE,
            st.hWf, st.hEf, st.hSupp, st.hMf, st.hExt, st.hLow, st.hBnd, Lean.mkConst tailThmNm]
        let tF' := listConsE flatTyE st.f0C tailFlatE
        let tH' := listConsE hintTy st.h0C tailHintsE
        let tC' := listAppE b.dirTy st.codeE tailCodeE
        let tB' := listConsE tys.symNatTy (mkBoundEntryExpr st.f0C st.bndNat) tailBoundsE
        if j == 0 then
          addCertThm cmFlatNm cmFlatPubTy pf
          return (tF', tH', tC', tB', tailThmNm)
        else
          let nm ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{j}")
            (mkCmFlatTy extE tF' tH' tC' tB') pf
          return (tF', tH', tC', tB', nm)
  let sliceEqPf := if ac.isLast then
    mkAppN (Lean.mkConst `LeanQbe.T.map_drop_eq [.zero, .one])
      #[flatTyE, tys.fnTy, tc "TFlatFn.toFn", fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx]
  else
    mkAppN (Lean.mkConst `LeanQbe.T.map_slice_eq [.zero, .one])
      #[flatTyE, tys.fnTy, tc "TFlatFn.toFn", fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx, mkNatLit ac.fnCount]
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
    (prodMkE b.listDirTy tys.listBoundsTy (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm))
  let cmLhs := mkAppsT "compileModule"
    [b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm]
  let cmVal := mkAppsT "compileModule_of_flat_eq"
    [b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst flatNm, Lean.mkConst ac.hintsNm,
      Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, sliceEqPf, Lean.mkConst cmFlatNm]
  addCertThm ac.cmNm (eqTy1E excTy cmLhs cmRhs) cmVal
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
    tys.fnTy tys.symTy (tc "Fn.name") (Lean.mkConst ac.fnsNm)
  let metaLhs := mkAppsT "checkCompileLit"
    [b.dirTy, b.labelE, b.progSmallE, Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm,
      fnNamesE, b.exitsE, b.maxBE]
  addKernelEqThm ac.metaNm boolTyE metaLhs (boolE true) .zero

/-- Emit a staged single-function `SegChunks` certificate using per-pass `TFlat` kernel
equalities (`emitStagedChunkThms`). -/
public def emitStagedSegChunks (segNm auxNs : Name) (b : CertBaseEnv)
    (runFnsE flatBaseE : Lean.Expr) (fnsFlatEqNm : Name)
    (flatFnE : Lean.Expr) (sd : EvalStagedFnData) : CommandElabM Unit :=
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
  let some ch := sd.md.chunks.head?
    | throwError "emitStagedSegChunks: empty chunk list"
  let tys := mkCertTypes
  let ac ← emitAcycChunkDefs auxNs "c0" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
    (some flatBaseE)
  liftCoreM <| emitStagedChunkThms auxNs b ac runFnsE flatBaseE fnsFlatEqNm
    #[flatFnE] #[default] 0 [] (fun _ _ _ => pure sd.pass)
  let chunkEntry ← liftCoreM <| emitAcycCompiledChunk b ac
  let cBase := [b.targE, b.ltE, b.exitsE, b.nXE]
  let chunkTy := mkAppsT "CompiledChunk" cBase
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy [chunkEntry]) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppsT "chunksFns" (cBase ++ [Lean.mkConst chunksNm])
  let fnsEqProof := mkApp3 (Lean.mkConst `LeanQbe.T.slice_last_eq [1])
    tys.fnTy runFnsE (mkNatLit 0)
  let maxBProof := mkAppsT "chunksMaxBound_cons"
    (cBase ++ [b.maxBE, chunkEntry, mkApp (Lean.mkConst ``List.nil [1]) chunkTy,
      mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE,
      mkAppsT "chunksMaxBound_nil" (cBase ++ [b.maxBE])])
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppsT "chunksMaxBound" (cBase ++ [Lean.mkConst chunksNm])
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM do
    addCertThm maxBLeNm maxBLeProp maxBProof
    let segTy := mkAppsT "SegChunks" (cBase ++ [b.maxBE])
    let segVal := mkAppsT "SegChunks.mk"
      (cBase ++ [b.maxBE, runFnsE, Lean.mkConst chunksNm,
        Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm])
    addCertDef segNm segTy segVal b.compileCert

end

end LeanQbe.T
