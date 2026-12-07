/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.BlockLayoutStaged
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

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

private def symBitsToExpr (w : Nat) : CondThreadOpt.SymBits w → Lean.Expr
  | .fkey k =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.SymBits.fkey) (mkNatLit w)
      (argKToExpr (.bits w) k)
  | .ext kind m w' _ src =>
    let kindE := match kind with
      | .zext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.zext
      | .sext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.sext
    let hleE := mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit w')
      (mkApp2 (Lean.mkConst ``Eq.refl [.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    mkApp5 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.SymBits.ext) kindE
      (mkNatLit m) (mkNatLit w') hleE (argKToExpr (.bits m) src)

private def boolFactToExpr : CondThreadOpt.BoolFact → Lean.Expr
  | .varEq id b =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.varEq) (mkNatLit id) (Lean.toExpr b)
  | .cmpBits o w l r =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBits)
      (cmpOpToExpr o) (mkNatLit w) (symBitsToExpr w l) (symBitsToExpr w r)
  | .cmpBool o l r =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact.cmpBool)
      (cmpOpToExpr o) (argKToExpr .bool l) (argKToExpr .bool r)

private def boolFactListToExpr (fs : List CondThreadOpt.BoolFact) : Lean.Expr :=
  mkExprList .zero (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact) (fs.map boolFactToExpr)

private def extProvToExpr : CondThreadOpt.ExtProv → Lean.Expr
  | ⟨kind, m, w, _, src⟩ =>
    let kindE := match kind with
      | .zext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.zext
      | .sext => Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtKind.sext
    let hleE := mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit w)
      (mkApp2 (Lean.mkConst ``Eq.refl [.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    mkApp5 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtProv.mk) kindE
      (mkNatLit m) (mkNatLit w) hleE (argKToExpr (.bits m) src)

private def pinfoToExpr (info : CondThreadOpt.PInfo) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  let idE := match info.id with
    | none => mkApp (Lean.mkConst ``Option.none [.zero]) natTy
    | some n => mkApp2 (Lean.mkConst ``Option.some [.zero]) natTy (mkNatLit n)
  let epTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.ExtProv
  let extE := match info.ext? with
    | none => mkApp (Lean.mkConst ``Option.none [.zero]) epTy
    | some ep => mkApp2 (Lean.mkConst ``Option.some [.zero]) epTy (extProvToExpr ep)
  mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.PInfo.mk)
    idE (boolFactListToExpr info.tf) (boolFactListToExpr info.ff) extE

private def pvalFamE : Lean.Expr :=
  Lean.mkLambda `t .default (Lean.mkConst ``LeanQbe.T.Ty)
    (mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.PVal)
      (Lean.mkConst ``LeanQbe.T.K) (Lean.mkBVar 0))

private def pvalSigmaTyE : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Sigma [.zero, .zero]) (Lean.mkConst ``LeanQbe.T.Ty) pvalFamE

private def pvalTrieTyE : Lean.Expr :=
  mkApp (Lean.mkConst ``LeanQbe.T.Trie) pvalSigmaTyE

private def pvalSigmaToExpr : (t : Ty) × CondThreadOpt.PVal K t → Lean.Expr
  | ⟨t, ⟨out, info⟩⟩ =>
    let tE := tyToExpr t
    let pvE := mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.PVal.mk)
      (Lean.mkConst ``LeanQbe.T.K) tE (argKToExpr t out) (pinfoToExpr info)
    mkApp4 (Lean.mkConst ``Sigma.mk [.zero, .zero])
      (Lean.mkConst ``LeanQbe.T.Ty) pvalFamE tE pvE

private def pvalTrieToExpr : Trie ((t : Ty) × CondThreadOpt.PVal K t) → Lean.Expr
  | .empty => mkApp (Lean.mkConst ``LeanQbe.T.Trie.empty) pvalSigmaTyE
  | .node val even odd =>
    let valE := match val with
      | none => mkApp (Lean.mkConst ``Option.none [.zero]) pvalSigmaTyE
      | some v => mkApp2 (Lean.mkConst ``Option.some [.zero]) pvalSigmaTyE (pvalSigmaToExpr v)
    mkApp4 (Lean.mkConst ``LeanQbe.T.Trie.node) pvalSigmaTyE
      valE (pvalTrieToExpr even) (pvalTrieToExpr odd)

private def wrapNode1Expr : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | n + 1, e => mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node1) (wrapNode1Expr n e)

mutual
private def crossPlanToExpr : CondThreadOpt.CrossPlan → Lean.Expr
  | .leaf => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.leaf
  | .node1 k => mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node1) (crossPlanToExpr k)
  | .node2 t e =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node2)
      (crossPlanToExpr t) (crossPlanToExpr e)
  | .jump tryInl =>
    mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.jump) (Lean.toExpr tryInl)
  | .group bfs inls bs k =>
    let listBfTy :=
      mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact)
    let bfsE := mkExprList .zero listBfTy (bfs.map boolFactListToExpr)
    let inlsE := mkExprList .zero (Lean.mkConst ``Bool) (inls.map Lean.toExpr)
    mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.group)
      bfsE inlsE (crossPlanBToExpr bs) (crossPlanToExpr k)

private def crossPlanBToExpr : CondThreadOpt.CrossPlanB → Lean.Expr
  | .nil => Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.nil
  | .cons b bs =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.cons)
      (crossPlanToExpr b) (crossPlanBToExpr bs)
end

/-- Threshold above which `CondThreadOpt.buildCrossPlan` splits at `.group`/`.jnz` boundaries
so nested `fixBlkFacts` passes execute in isolated kernel WHNF arenas. -/
private def crossSplitThreshold : Nat := 300

mutual
/-- Recursive sub-staged evaluation trace for `CondThreadOpt.buildCrossPlan`. -/
inductive EvalBuildCrossTree where
  | leaf (tfLit : Lean.Expr) (pLit : Lean.Expr)
  | jnz (nSpine : Nat) (wrapSpine : Lean.Expr → Lean.Expr)
      (inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' : Nat)
      (cLit ftLit feLit : Lean.Expr) (tTree eTree : EvalBuildCrossTree)
  | group (nSpine : Nat) (wrapSpine : Lean.Expr → Lean.Expr)
      (inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' sigLen : Nat)
      (sigLit bfsLit inlsLit : Lean.Expr)
      (blks : Array EvalCrossBlkItem) (kTree : EvalBuildCrossTree)

/-- Per-block entry inside an `EvalBuildCrossTree.group` node. -/
structure EvalCrossBlkItem where
  tsLit : Lean.Expr
  tsLen : Nat
  tailSigLit : Lean.Expr
  fsLit : Lean.Expr
  inELit : Lean.Expr
  bTree : EvalBuildCrossTree
end

instance : Inhabited EvalBuildCrossTree := ⟨.leaf default default⟩
instance : Inhabited EvalCrossBlkItem := ⟨⟨default, 0, default, default, default, default⟩⟩

/-- Pre-evaluated literal expressions for one `crossOptOnceFlat` sweep (`planCrossOpt` +
`crossWithPlanFlat`) so each step runs in an isolated kernel WHNF arena. -/
structure EvalCrossOnceExpr where
  asLen : Nat
  inE0Lit : Lean.Expr
  buildTree : EvalBuildCrossTree
  p0Lit : Lean.Expr
  pruneLits : Array Lean.Expr
  finalValid : Bool
  outLit? : Option Lean.Expr
  deriving Inhabited

/-- Pre-evaluated literal expressions for one `pathCondOptFlat` or `pathCondOptFlatWith` pass. -/
inductive EvalPathCondExpr where
  | leaf (outLit : Lean.Expr)
  | groupAuto (s1 s2 : EvalCrossOnceExpr)
  | groupPlans (v1 : Bool) (midLit? : Option Lean.Expr) (v2 : Bool) (outLit? : Option Lean.Expr)
  deriving Inhabited

/-- Pre-evaluated intermediate expressions for one nontrivial `BlockLayout.layoutDirs` pass. -/
structure EvalLayoutStageData where
  fnSym : Sym
  definedLit : Lean.Expr
  rawBlocksLen : Nat
  lmapLit : Lean.Expr
  cfgLit : Lean.Expr
  reachLit : Lean.Expr
  domLit : Lean.Expr
  loopsLit : Lean.Expr
  coldLit : Lean.Expr
  edgesLit : Lean.Expr
  mergeLit : Lean.Expr
  predsLit : Lean.Expr
  orderLit : Lean.Expr
  flipMaskLit : Lean.Expr
  laidOutLit : Lean.Expr
  deriving Inhabited

/-- Pre-evaluated per-pass literal expressions for staged single-function kernel verification. -/
structure EvalStagedPassData where
  e0aLit : Lean.Expr
  e0Lit : Lean.Expr
  e1aLit : Lean.Expr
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
structure EvalStagedFnData where
  md : EvalModuleData
  pass : EvalStagedPassData
  deriving Inhabited

private def evalInitPValEnv (as : List Ty) :
    Trie ((t : Ty) × CondThreadOpt.PVal K t) :=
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
      mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.let_) (listTyToExpr rs) (listTyToExpr ts)
        (opKToExpr op) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .load t a k, inD, inE, outD =>
    let inE' := inE.insert inD ⟨t, CondThreadOpt.PVal.fresh t outD outD⟩
    let (n, mkK, tf', inD2, inE2, outD2) := peelCrossSpine rs facts k (inD + 1) inE' (outD + 1)
    let wrapOne (ke : Lean.Expr) :=
      mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.load) (listTyToExpr rs) (tyToExpr t)
        (argKToExpr i64 a) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .store (t := t) v a k, inD, inE, outD =>
    let (n, mkK, tf', inD2, inE2, outD2) := peelCrossSpine rs facts k inD inE outD
    let wrapOne (ke : Lean.Expr) :=
      mkApp5 (Lean.mkConst ``LeanQbe.T.TFlat.store) (listTyToExpr rs) (tyToExpr t)
        (argKToExpr t v) (argKToExpr i64 a) ke
    (n + 1, fun ke => wrapOne (mkK ke), tf', inD2, inE2, outD2)
  | .call f (as := as) bs args k, inD, inE, outD =>
    let inE' := OptFlatPlanKit.insertTupEnv inD inE
      (CondThreadOpt.freshPVals bs (Tup.levels bs outD) outD)
    let (n, mkK, tf', inD2, inE2, outD2) :=
      peelCrossSpine rs facts k (inD + bs.length) inE' (outD + bs.length)
    let wrapOne (ke : Lean.Expr) :=
      mkApp6 (Lean.mkConst ``LeanQbe.T.TFlat.call) (listTyToExpr rs) (Lean.toExpr f)
        (listTyToExpr as) (listTyToExpr bs) (tupArgKToExpr as args) ke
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
            TBlocks rs s → CondThreadOpt.CrossPlanB × List EvalCrossBlkItem
          | _, _, .nil => (.nil, [])
          | ts :: sig', bfs, .cons b bs' =>
            let fs := bfs.headD []
            let inEB := OptFlatPlanKit.insertTupEnv inD' inE'
              (CondThreadOpt.freshPVals ts (Tup.levels ts outD') outD')
            let (pb, bTree) := evalBuildCrossTree rs nl' fs b
              (inD' + ts.length) inEB (outD' + ts.length) env'
            let (pbs, items) := goBs bfs.tail bs'
            let item : EvalCrossBlkItem := {
              tsLit := listTyToExpr ts, tsLen := ts.length,
              tailSigLit := listListTyToExpr sig', fsLit := boolFactListToExpr fs,
              inELit := pvalTrieToExpr inEB, bTree
            }
            (.cons pb pbs, item :: items)
        let (pbs, items) := goBs blkFacts bs
        let (pk, kTree) := evalBuildCrossTree rs nl' facts k inD' inE' outD' env'
        let p := evalWrapCrossNode1 n (.group blkFacts blkInl pbs pk)
        let listBfTy :=
          mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact)
        let bfsLit := mkExprList .zero listBfTy (items.map (·.fsLit))
        let inlsLit := mkExprList .zero (Lean.mkConst ``Bool) (blkInl.map Lean.toExpr)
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

private def evalCrossOnce (as rs : List Ty) (tf : TFlat rs) :
    TFlat rs × EvalCrossOnceExpr := Id.run do
  let inE0 := evalInitPValEnv as
  let (p0, buildTree) := evalBuildCrossTree rs 0 [] tf as.length inE0 as.length []
  let mut cur := p0
  let mut pruneLits : Array Lean.Expr := #[]
  let mut valid := false
  for _ in [:12] do
    if evalValidateCrossPlan as cur tf then
      valid := true
      break
    cur := evalPruneCrossPlan as cur tf
    pruneLits := pruneLits.push (crossPlanToExpr cur)
  if !valid then
    valid := evalValidateCrossPlan as cur tf
  let inE0Lit := match buildTree with
    | .leaf .. => Lean.mkConst ``Bool.false
    | _ => pvalTrieToExpr inE0
  if valid then
    let out := evalRewriteCrossPlan as cur tf
    let info : EvalCrossOnceExpr := {
      asLen := as.length, inE0Lit, buildTree
      p0Lit := crossPlanToExpr p0
      pruneLits := pruneLits
      finalValid := true
      outLit? := some (tflatToExpr rs out)
    }
    return (out, info)
  else
    let info : EvalCrossOnceExpr := {
      asLen := as.length, inE0Lit, buildTree
      p0Lit := crossPlanToExpr p0
      pruneLits := pruneLits
      finalValid := false
      outLit? := none
    }
    return (tf, info)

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

private def weightedEdgeToExpr (e : BlockLayout.WeightedEdge) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge.mk)
    (Lean.toExpr e.prio) (mkNatLit e.u) (mkNatLit e.v)

/-- Evaluate staged `BlockLayout.layoutDirs` + `planOrder` intermediates when `raw` takes the
nontrivial permutation path (`> 2` blocks). Returns `none` for trivial/fallback inputs. -/
def evalLayoutStage {D C : Type} (ops : BlockLayout.LayoutOps D C)
    [Lean.ToExpr (List D)] (raw : List D) : Option EvalLayoutStageData := do
  if raw.length ≥ 2 ^ 30 then none
  let d0 :: _ := raw | none
  let fnSym ← ops.labelOf? d0
  if !raw.all ops.isRelocatable then none
  let defined := BlockLayout.collectLabels ops raw
  if !BlockLayout.symsNodup defined then none
  let rawBlocks := BlockLayout.parseBlocksAux ops defined [] [] [] raw
  if rawBlocks.length ≤ 2 then none
  let base := BlockLayout.freshLabelBase fnSym defined
  let blocksList := BlockLayout.assignSynLabels fnSym base 0 rawBlocks
  if !BlockLayout.synLabelsFresh defined blocksList then none
  let bs := blocksList.toArray
  if !BlockLayout.blocksTermsValid bs then none
  if bs.size ≤ 2 then none
  let lmap := BlockLayout.buildLabelMap bs
  let cfg := BlockLayout.buildCfg bs lmap
  let reach := BlockLayout.computeReachMask bs.size cfg.1
  let dom := BlockLayout.computeDoms bs.size reach cfg.2
  let loops := BlockLayout.computeLoops bs.size reach cfg.1 cfg.2 dom
  let cold := planOrderCold ops bs cfg.1 loops.2.1
  let edges := planOrderEdges ops bs lmap cfg.1 cfg.2 dom loops.1 loops.2.1 loops.2.2 cold
  let merge := planOrderChainMerge bs cfg.2 dom loops.1 loops.2.1 loops.2.2 cold edges
  let preds := planOrderChainPreds bs cfg.1 dom cold merge.1 merge.2.2.1 merge.2.2.2
  let order := planOrderPick bs cfg.1 loops.1 loops.2.2 merge.1 merge.2.1 merge.2.2.1
    preds.1 preds.2.1 preds.2.2.1 preds.2.2.2.1 preds.2.2.2.2
  let flipMask :=
    BlockLayout.computeFlipMask bs lmap dom loops.1 loops.2.1 loops.2.2 cold order 0
  if !BlockLayout.checkPerm ops bs order then none
  let laidOut := BlockLayout.emitPerm ops bs order flipMask
  return {
    fnSym, definedLit := Lean.toExpr defined, rawBlocksLen := rawBlocks.length,
    lmapLit := Lean.toExpr lmap, cfgLit := Lean.toExpr cfg,
    reachLit := Lean.toExpr reach, domLit := Lean.toExpr dom,
    loopsLit := Lean.toExpr loops, coldLit := Lean.toExpr cold,
    edgesLit := mkExprList .zero (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge)
      (edges.map weightedEdgeToExpr),
    mergeLit := Lean.toExpr merge, predsLit := Lean.toExpr preds,
    orderLit := Lean.toExpr order, flipMaskLit := Lean.toExpr flipMask,
    laidOutLit := Lean.toExpr laidOut
  }

/-- Detected `BlockLayout.layoutDirs` pattern inside `Isa.postPair isaE`. -/
structure DetectedLayoutPostPair where
  cTy : Lean.Expr
  opsE : Lean.Expr
  wrapFn? : Option Lean.Expr
  deriving Inhabited

private partial def unfoldToLayoutDirs (ds : Lean.Expr) :
    Nat → Lean.Expr → MetaM (Option (Lean.Expr × Lean.Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    if e.isAppOfArity ``LeanQbe.T.BlockLayout.layoutDirs 4 && e.appArg! == ds then
      let args := e.getAppArgs
      return some (args[1]!, args[2]!)
    match ← unfoldDefinition? e with
    | some e' => unfoldToLayoutDirs ds fuel e'
    | none => return none

/-- Detect whether `Isa.postPair isaE` reduces cleanly to `BlockLayout.layoutDirs ops` or
`wrapFn ∘ BlockLayout.layoutDirs ops` without reducing concrete directive payloads. -/
def detectLayoutPostPair (isaE dirTy : Lean.Expr) :
    MetaM (Option DetectedLayoutPostPair) := do
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  withLocalDeclD `ds listDirTy fun ds => do
    let postApp := mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) isaE ds
    let w ← withReducible (whnf postApp)
    if let some (cTy, opsE) ← unfoldToLayoutDirs ds 4 w then
      if !cTy.containsFVar ds.fvarId! && !opsE.containsFVar ds.fvarId! then
        let ldApp := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) dirTy cTy opsE ds
        let lhs ← mkLambdaFVars #[ds] postApp
        let rhs ← mkLambdaFVars #[ds] ldApp
        if ← isDefEq lhs rhs then
          return some { cTy, opsE, wrapFn? := none }
    if w.isApp then
      let wrapFn := w.appFn!
      if !wrapFn.containsFVar ds.fvarId! then
        if let some (cTy, opsE) ← unfoldToLayoutDirs ds 4 w.appArg! then
          if !cTy.containsFVar ds.fvarId! && !opsE.containsFVar ds.fvarId! then
            let ldApp :=
              mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) dirTy cTy opsE ds
            let lhs ← mkLambdaFVars #[ds] postApp
            let rhs ← mkLambdaFVars #[ds] (mkApp wrapFn ldApp)
            if ← isDefEq lhs rhs then
              return some { cTy, opsE, wrapFn? := some wrapFn }
    return none

/-- Build the `Option (List I.Directive → Option EvalLayoutStageData)` expression for
staged `BlockLayout` evaluation on targets whose `postPair` routes through `layoutDirs`. -/
def mkLayoutRunnerExpr (b : CertBaseEnv) : MetaM Lean.Expr := do
  let optEvalTy := mkApp (Lean.mkConst ``Option [.zero])
    (Lean.mkConst ``LeanQbe.T.EvalLayoutStageData)
  let runnerTy := Lean.mkForall `_ .default b.listDirTy optEvalTy
  match ← detectLayoutPostPair b.isaE b.dirTy with
  | none => return mkApp (Lean.mkConst ``Option.none [.zero]) runnerTy
  | some d =>
    let fnE := mkApp4 (Lean.mkConst ``LeanQbe.T.evalLayoutStage)
      b.dirTy d.cTy d.opsE b.toExprDirInst
    return mkApp2 (Lean.mkConst ``Option.some [.zero]) runnerTy fnE

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedPassData` for staged kernel verification. -/
def evalStagedFnPass (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (h : I.Hints) (f : TFlatFn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    Except String EvalStagedPassData := do
  if !f.wfCheck then throw s!"{f.name}: flat wfCheck failed"
  let e0a := OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
    (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body)))
  let e0 := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as e0a)
  let e1a0 := if hasAnyGroup e0 then OptFlatCfg.ifOptFlat false f.as e0 else e0
  let e1a := peelFastWithFlat 24 40 f.as (simplifyGroupFastFlat f.as e1a0)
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
  let tflatTyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) (listTyToExpr f.rs)
  let tflatTyMidE := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) (listTyToExpr rs')
  let extCtorLit := mkApp2 (Lean.mkConst ``LeanQbe.T.Rega.Ext.mk)
    (listSigToExpr ext.callees) (listSymToExpr ext.exits)
  let hintsListE := Lean.toExpr [h]
  if !hintsListE.isAppOfArity ``List.cons 3 then
    throw "evalStagedFnPass: expected singleton hints list literal"
  return {
    e0aLit := tflatToExpr f.rs e0a, e0Lit := tflatToExpr f.rs e0,
    e1aLit := tflatToExpr f.rs e1a, e1bLit := tflatToExpr f.rs e1b,
    e1Lit := tflatToExpr f.rs e1,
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
    rawCodeLit := Lean.toExpr rawCode, codeLit := Lean.toExpr code,
    crossPlans? := cp?, bndNat := bnd, sig := mf.sig,
    layout? := layoutRunner?.bind fun run => run rawCode
  }

/-- Evaluate a single `TFlatFn` with oracle hint `h` across all `earlyOptFlat` and `midStageFlat`
pass boundaries, returning `EvalStagedFnData` for staged singleton `SegChunks` verification. -/
def makeStagedFnEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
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
    let pass ← evalStagedFnPass I lt raBytes ext0 exits nX maxBound h f layoutRunner?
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
def makeStagedPassRunner (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX maxBound : Nat) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData :=
  fun idx extCallees f => do
    let some h := hs[idx]?
      | throw s!"staged cert: hint index {idx} out of range ({hs.length})"
    evalStagedFnPass I lt raBytes extCallees exits nX maxBound h f layoutRunner?

private def addPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

private def addPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

private def addPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

private def addOrReusePrivDef (declNm : Name) (ty lit prevLit : Lean.Expr) (prevNm : Name) :
    CoreM Name :=
  if lit == prevLit then pure prevNm else addPrivDef declNm ty lit

private def appF (fn : Name) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst fn) asArg rsArg x

private def emitEarlyThms (auxNs : Name) (f0C : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM (Lean.Expr × Name × Name) := do
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let e0aNm ← addPrivDef (auxNs ++ `s_e0a) sd.tflatTyE sd.e0aLit
  let e0Nm ← addOrReusePrivDef (auxNs ++ `s_e0) sd.tflatTyE sd.e0Lit sd.e0aLit e0aNm
  let e1aNm ← addOrReusePrivDef (auxNs ++ `s_e1a) sd.tflatTyE sd.e1aLit sd.e0Lit e0Nm
  let e1bNm ← addOrReusePrivDef (auxNs ++ `s_e1b) sd.tflatTyE sd.e1bLit sd.e1aLit e1aNm
  let e1Nm ← addOrReusePrivDef (auxNs ++ `s_e1) sd.tflatTyE sd.e1Lit sd.e1bLit e1bNm
  let fAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) f0C
  let fRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) f0C
  let fBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) f0C
  let efVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) fAsE fRsE (Lean.mkConst e1Nm)
  let efNm ← addPrivDef (auxNs ++ `s_ef) flatTy efVal
  let efC := Lean.mkConst efNm
  let e0aLhs := appF ``LeanQbe.T.OptFlatValue.gvnFlat fAsE fRsE
    (appF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE
      (appF ``LeanQbe.T.OptFlatValue.canonFlat fAsE fRsE
        (appF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE fBodyE)))
  let hE0a ← addPrivEq (auxNs ++ `h_e0a) sd.tflatTyE e0aLhs (Lean.mkConst e0aNm)
  let e0StepLhs := appF ``LeanQbe.T.OptFlatValue.foldFlat fAsE fRsE
    (appF ``LeanQbe.T.OptFlatValue.copyFlat fAsE fRsE (Lean.mkConst e0aNm))
  let hE0Step ← addPrivEq (auxNs ++ `h_e0s) sd.tflatTyE e0StepLhs (Lean.mkConst e0Nm)
  let hE0Pf := mkAppN (Lean.mkConst `LeanQbe.T.earlyCore_eq_staged)
    #[fAsE, fRsE, fBodyE, Lean.mkConst e0aNm, Lean.mkConst e0Nm,
      Lean.mkConst hE0a, Lean.mkConst hE0Step]
  let hE1a ← addPrivEq (auxNs ++ `h_e1a) sd.tflatTyE
    (appF `LeanQbe.T.stagedEarlyMid fAsE fRsE (Lean.mkConst e0Nm)) (Lean.mkConst e1aNm)
  let hE1b ← addPrivEq (auxNs ++ `h_e1b) sd.tflatTyE
    (appF `LeanQbe.T.stagedEarlyZp fAsE fRsE (Lean.mkConst e1aNm)) (Lean.mkConst e1bNm)
  let hE1s ← addPrivEq (auxNs ++ `h_e1s) sd.tflatTyE
    (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
      fAsE fRsE (Lean.mkConst e1bNm)) (Lean.mkConst e1Nm)
  let hE1Pf := mkAppN (Lean.mkConst `LeanQbe.T.stagedEarlyTail_eq)
    #[fAsE, fRsE, Lean.mkConst e0Nm, Lean.mkConst e1aNm, Lean.mkConst e1bNm, Lean.mkConst e1Nm,
      Lean.mkConst hE1a, Lean.mkConst hE1b, Lean.mkConst hE1s]
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.earlyOptFlat_eq)
    #[f0C, Lean.mkConst e0Nm, Lean.mkConst e1Nm, hE0Pf, hE1Pf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) flatTy
    (mkApp (Lean.mkConst ``LeanQbe.T.earlyOptFlat) f0C) efC
  let hEfNm ← addPrivThm (auxNs ++ `h_ef) ty pf
  return (efC, hEfNm, e1Nm)

private inductive EmittedCrossTfTree where
  | leaf (tfC pLit : Lean.Expr)
  | jnz (tfC tfCoreE : Lean.Expr) (nSpine inD' : Nat) (inE'Lit? : Option Lean.Expr) (outD' : Nat)
      (cLit ftLit feLit : Lean.Expr) (tSub eSub : EmittedCrossTfTree)
  | group (tfC tfCoreE bsC : Lean.Expr) (nSpine inD' : Nat) (inE'Lit? : Option Lean.Expr)
      (outD' sigLen : Nat) (sigLit bfsLit inlsLit : Lean.Expr)
      (blks : Array (EvalCrossBlkItem × EmittedCrossTfTree)) (kSub : EmittedCrossTfTree)
  deriving Inhabited

private partial def emitBuildCrossTf (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (rootTfC? : Option Lean.Expr) : EvalBuildCrossTree → CoreM EmittedCrossTfTree
  | .leaf tfLit pLit => do
    let tfC ← match rootTfC? with
      | some c => pure c
      | none => Lean.mkConst <$> addPrivDef (subNs ++ `s_tf) tflatTyMidE tfLit
    return .leaf tfC pLit
  | .jnz n wrap inD' inE'Lit? outD' cLit ftLit feLit tTree eTree => do
    let tSub ← emitBuildCrossTf (subNs ++ `t) lRsE tflatTyMidE none tTree
    let eSub ← emitBuildCrossTf (subNs ++ `e) lRsE tflatTyMidE none eTree
    let tTfC := match tSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let eTfC := match eSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let tfCoreE := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jnz) lRsE cLit tTfC eTfC
    let tfC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_tf) tflatTyMidE (wrap tfCoreE)
    return .jnz tfC tfCoreE n inD' inE'Lit? outD' cLit ftLit feLit tSub eSub
  | .group n wrap inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit blks kTree => do
    let mut blkSubs : Array (EvalCrossBlkItem × EmittedCrossTfTree) := #[]
    for i in [:blks.size] do
      let item := blks[i]!
      let bSub ← emitBuildCrossTf (subNs ++ Name.mkSimple s!"b{i}") lRsE tflatTyMidE none item.bTree
      blkSubs := blkSubs.push (item, bSub)
    let kSub ← emitBuildCrossTf (subNs ++ `k) lRsE tflatTyMidE none kTree
    let kTfC := match kSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let mut bsValE := mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) lRsE
    for revIdx in [:blkSubs.size] do
      let (item, bSub) := blkSubs[blkSubs.size - 1 - revIdx]!
      let bTfC := match bSub with | .leaf c _ | .jnz c .. | .group c .. => c
      bsValE := mkApp5 (Lean.mkConst ``LeanQbe.T.TBlocks.cons) lRsE
        item.tsLit item.tailSigLit bTfC bsValE
    let bsTy := mkApp2 (Lean.mkConst ``LeanQbe.T.TBlocks) lRsE sigLit
    let bsC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_bs) bsTy bsValE
    let tfCoreE := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.group) lRsE sigLit bsC kTfC
    let tfC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_tf) tflatTyMidE (wrap tfCoreE)
    return .group tfC tfCoreE bsC n inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit blkSubs kSub

private def emitCrossSpineWrap (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (nl : Nat) (factsE tfC tfCoreE : Lean.Expr) (nSpine inD inD' : Nat)
    (inEC inE'C : Lean.Expr) (outD outD' : Nat) (envC pCoreC : Lean.Expr)
    (corePf : Lean.Expr) : CoreM (Lean.Expr × Name) := do
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let bpTy (tfE : Lean.Expr) (d : Nat) (ieE : Lean.Expr) (od : Nat) (rhs : Lean.Expr) :=
    mkApp3 (Lean.mkConst ``Eq [.one]) crossPlanTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.CondThreadOpt.buildCrossPlan)
        #[lRsE, mkNatLit nl, factsE, tfE, mkNatLit d, ieE, mkNatLit od, envC]) rhs
  if nSpine == 0 then
    let hNm ← addPrivThm (subNs ++ `h_bp) (bpTy tfC inD inEC outD pCoreC) corePf
    return (pCoreC, hNm)
  else
    let hCoreNm ← addPrivThm (subNs ++ `h_core) (bpTy tfCoreE inD' inE'C outD' pCoreC) corePf
    let natTy := Lean.mkConst ``Nat
    let cdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) pvalTrieTyE natTy
    let bcdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy cdTy
    let abcdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tflatTyMidE bcdTy
    let optAbcdTy := mkApp (Lean.mkConst ``Option [.zero]) abcdTy
    let cdVal := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) pvalTrieTyE natTy
      inE'C (mkNatLit outD')
    let bcdVal := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy cdTy (mkNatLit inD') cdVal
    let abcdVal := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tflatTyMidE bcdTy tfCoreE bcdVal
    let stepRhs := mkApp2 (Lean.mkConst ``Option.some [.zero]) abcdTy abcdVal
    let stepLhs := mkAppN (Lean.mkConst `LeanQbe.T.stepCrossSpine)
      #[lRsE, factsE, mkNatLit nSpine, tfC, mkNatLit inD, inEC, mkNatLit outD]
    let hStepNm ← addPrivEq (subNs ++ `h_sp) optAbcdTy stepLhs stepRhs
    let pNodeC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_p) crossPlanTy
      (wrapNode1Expr nSpine pCoreC)
    let spinePf := mkAppN (Lean.mkConst `LeanQbe.T.buildCrossPlan_of_stepCrossSpine)
      #[lRsE, mkNatLit nl, factsE, envC, mkNatLit nSpine, tfC, tfCoreE,
        mkNatLit inD, mkNatLit inD', inEC, inE'C, mkNatLit outD, mkNatLit outD',
        pCoreC, Lean.mkConst hStepNm, Lean.mkConst hCoreNm]
    let hNm ← addPrivThm (subNs ++ `h_bp) (bpTy tfC inD inEC outD pNodeC) spinePf
    return (pNodeC, hNm)

private partial def emitBuildCrossPf (subNs : Name) (lRsE tflatTyMidE : Lean.Expr)
    (nl : Nat) (factsE : Lean.Expr) (inD : Nat) (inEC : Lean.Expr)
    (outD : Nat) (envC : Lean.Expr) : EmittedCrossTfTree → CoreM (Lean.Expr × Name)
  | .leaf tfC pLit => do
    let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
    let pC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_p) crossPlanTy pLit
    let lhs := mkAppN (Lean.mkConst ``LeanQbe.T.CondThreadOpt.buildCrossPlan)
      #[lRsE, mkNatLit nl, factsE, tfC, mkNatLit inD, inEC, mkNatLit outD, envC]
    let hNm ← addPrivEq (subNs ++ `h_bp) crossPlanTy lhs pC
    return (pC, hNm)
  | .jnz tfC tfCoreE nSpine inD' inE'Lit? outD' cLit ftLit feLit tSub eSub => do
    let inE'C ← match inE'Lit? with
      | none => pure inEC
      | some lit => Lean.mkConst <$> addPrivDef (subNs ++ `s_ine) pvalTrieTyE lit
    let tTfC := match tSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let eTfC := match eSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let bfListTy :=
      mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact)
    let jfProdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) bfListTy bfListTy
    let jfRhs := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) bfListTy bfListTy ftLit feLit
    let hJfNm ← addPrivEq (subNs ++ `h_jf) jfProdTy
      (mkApp4 (Lean.mkConst `LeanQbe.T.stagedCrossJnzFacts) factsE (mkNatLit inD') inE'C cLit)
      jfRhs
    let (ptC, hTNm) ← emitBuildCrossPf (subNs ++ `t) lRsE tflatTyMidE nl ftLit
      inD' inE'C outD' envC tSub
    let (peC, hENm) ← emitBuildCrossPf (subNs ++ `e) lRsE tflatTyMidE nl feLit
      inD' inE'C outD' envC eSub
    let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
    let pCoreC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_pc) crossPlanTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.node2) ptC peC)
    let corePf := mkAppN (Lean.mkConst `LeanQbe.T.buildCrossPlan_jnz_eq)
      #[lRsE, mkNatLit nl, factsE, ftLit, feLit, cLit, tTfC, eTfC,
        mkNatLit inD', inE'C, mkNatLit outD', envC, ptC, peC,
        Lean.mkConst hJfNm, Lean.mkConst hTNm, Lean.mkConst hENm]
    emitCrossSpineWrap subNs lRsE tflatTyMidE nl factsE tfC tfCoreE nSpine inD inD'
      inEC inE'C outD outD' envC pCoreC corePf
  | .group tfC tfCoreE bsC nSpine inD' inE'Lit? outD' sigLen sigLit bfsLit inlsLit
      blkSubs kSub => do
    let inE'C ← match inE'Lit? with
      | none => pure inEC
      | some lit => Lean.mkConst <$> addPrivDef (subNs ++ `s_ine) pvalTrieTyE lit
    let kTfC := match kSub with | .leaf c _ | .jnz c .. | .group c .. => c
    let bfListTy :=
      mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact)
    let bfsTy := mkApp (Lean.mkConst ``List [.zero]) bfListTy
    let inlsTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Bool)
    let hdrProdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) bfsTy inlsTy
    let hdrRhs := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) bfsTy inlsTy bfsLit inlsLit
    let hdrLhs := mkAppN (Lean.mkConst `LeanQbe.T.stagedCrossGroupHdr)
      #[lRsE, mkNatLit nl, factsE, mkNatLit inD', inE'C, mkNatLit outD', sigLit, bsC, kTfC]
    let hHdrNm ← addPrivEq (subNs ++ `h_hdr) hdrProdTy hdrLhs hdrRhs
    let optOracleTy := mkApp (Lean.mkConst ``Option [.zero])
      (mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.OracleBlk) lRsE)
    let envListTy := mkApp (Lean.mkConst ``List [.zero]) optOracleTy
    let ctxsE := mkAppN (Lean.mkConst `LeanQbe.T.buildOracleCtxsFromInl)
      #[lRsE, mkNatLit inD', inE'C, inlsLit, sigLit, bsC]
    let env'Val := mkApp3 (Lean.mkConst ``List.append [.zero]) optOracleTy
      (mkApp2 (Lean.mkConst ``List.reverse [.zero]) optOracleTy ctxsE) envC
    let env'C ← Lean.mkConst <$> addPrivDef (subNs ++ `s_env) envListTy env'Val
    let nl' := nl + sigLen
    let mut bResults : Array (Lean.Expr × Lean.Expr × Lean.Expr × Name × Name) := #[]
    for i in [:blkSubs.size] do
      let (item, bSub) := blkSubs[i]!
      let bNs := subNs ++ Name.mkSimple s!"b{i}"
      let inEB_C ← Lean.mkConst <$> addPrivDef (bNs ++ `s_bine) pvalTrieTyE item.inELit
      let hInEB_Nm ← addPrivEq (bNs ++ `h_bine) pvalTrieTyE
        (mkApp4 (Lean.mkConst `LeanQbe.T.stagedStepPValBlkEnv)
          (mkNatLit inD') inE'C item.tsLit (mkNatLit outD')) inEB_C
      let (pbC, hbNm) ← emitBuildCrossPf bNs lRsE tflatTyMidE nl' item.fsLit
        (inD' + item.tsLen) inEB_C (outD' + item.tsLen) env'C bSub
      let bTfC := match bSub with | .leaf c _ | .jnz c .. | .group c .. => c
      bResults := bResults.push (bTfC, inEB_C, pbC, hInEB_Nm, hbNm)
    let crossPlanBTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB
    let mut bfsAccE := mkApp (Lean.mkConst ``List.nil [.zero]) bfListTy
    let mut bsAccE := mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) lRsE
    let mut pbsAccE := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.nil
    let mut hbsPf := mkAppN (Lean.mkConst `LeanQbe.T.buildCrossPlanB_nil_eq)
      #[lRsE, mkNatLit nl', mkNatLit inD', inE'C, mkNatLit outD', env'C]
    for revIdx in [:blkSubs.size] do
      let idx := blkSubs.size - 1 - revIdx
      let (item, _) := blkSubs[idx]!
      let (bTfC, inEB_C, pbC, hInEB_Nm, hbNm) := bResults[idx]!
      hbsPf := mkAppN (Lean.mkConst `LeanQbe.T.buildCrossPlanB_cons_eq)
        #[lRsE, mkNatLit nl', item.fsLit, bfsAccE, item.tsLit, item.tailSigLit,
          bTfC, bsAccE, mkNatLit inD', inE'C, inEB_C,
          mkNatLit outD', env'C, pbC, pbsAccE,
          Lean.mkConst hInEB_Nm, Lean.mkConst hbNm, hbsPf]
      bfsAccE := mkApp3 (Lean.mkConst ``List.cons [.zero]) bfListTy item.fsLit bfsAccE
      bsAccE := mkApp5 (Lean.mkConst ``LeanQbe.T.TBlocks.cons) lRsE
        item.tsLit item.tailSigLit bTfC bsAccE
      pbsAccE := mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlanB.cons) pbC pbsAccE
    let pbsC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_pbs) crossPlanBTy pbsAccE
    let hbsTy := mkApp3 (Lean.mkConst ``Eq [.one]) crossPlanBTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.CondThreadOpt.buildCrossPlanB)
        #[lRsE, mkNatLit nl', bfsLit, sigLit, bsC, mkNatLit inD', inE'C, mkNatLit outD', env'C])
      pbsC
    let hBsNm ← addPrivThm (subNs ++ `h_bs) hbsTy hbsPf
    let (pkC, hKNm) ← emitBuildCrossPf (subNs ++ `k) lRsE tflatTyMidE nl' factsE
      inD' inE'C outD' env'C kSub
    let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
    let pCoreC ← Lean.mkConst <$> addPrivDef (subNs ++ `s_pc) crossPlanTy
      (mkApp4 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan.group) bfsLit inlsLit pbsC pkC)
    let hEnvRefl := mkApp2 (Lean.mkConst ``Eq.refl [.one]) envListTy env'C
    let corePf := mkAppN (Lean.mkConst `LeanQbe.T.buildCrossPlan_group_eq)
      #[lRsE, mkNatLit nl, factsE, mkNatLit inD', inE'C, mkNatLit outD', envC, env'C,
        sigLit, bsC, kTfC, bfsLit, inlsLit, pbsC, pkC,
        Lean.mkConst hHdrNm, hEnvRefl, Lean.mkConst hBsNm, Lean.mkConst hKNm]
    emitCrossSpineWrap subNs lRsE tflatTyMidE nl factsE tfC tfCoreE nSpine inD inD'
      inEC inE'C outD outD' envC pCoreC corePf

private def emitBuildCrossPlanThm (subNs : Name) (lAsE lRsE tflatTyMidE tfC p0C : Lean.Expr)
    (st : EvalCrossOnceExpr) : CoreM Name := do
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  match st.buildTree with
  | .leaf .. =>
    addPrivEq (subNs ++ `h_p0) crossPlanTy
      (appF `LeanQbe.T.stagedBuildCrossPlan lAsE lRsE tfC) p0C
  | tree =>
    let bcNs := subNs ++ `bc
    let inE0C ← Lean.mkConst <$> addPrivDef (bcNs ++ `s_ine0) pvalTrieTyE st.inE0Lit
    let hInE0Nm ← addPrivEq (bcNs ++ `h_ine0) pvalTrieTyE
      (mkApp (Lean.mkConst `LeanQbe.T.stagedInitPValEnv) lAsE) inE0C
    let tfTree ← emitBuildCrossTf bcNs lRsE tflatTyMidE none tree
    let tfSharedC := match tfTree with | .leaf c _ | .jnz c .. | .group c .. => c
    let hTfNm ← addPrivEq (bcNs ++ `h_tf) tflatTyMidE tfC tfSharedC
    let bfNilE := mkApp (Lean.mkConst ``List.nil [.zero])
      (Lean.mkConst ``LeanQbe.T.CondThreadOpt.BoolFact)
    let optOracleTy := mkApp (Lean.mkConst ``Option [.zero])
      (mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.OracleBlk) lRsE)
    let envNilE := mkApp (Lean.mkConst ``List.nil [.zero]) optOracleTy
    let (pRootC, hRootBpNm) ← emitBuildCrossPf bcNs lRsE tflatTyMidE 0 bfNilE
      st.asLen inE0C st.asLen envNilE tfTree
    let hPOutNm ← addPrivEq (bcNs ++ `h_pout) crossPlanTy pRootC p0C
    let fullPf := mkAppN (Lean.mkConst `LeanQbe.T.stagedBuildCrossPlan_eq)
      #[lAsE, lRsE, tfC, tfSharedC, inE0C, pRootC, p0C,
        Lean.mkConst hTfNm, Lean.mkConst hInE0Nm, Lean.mkConst hRootBpNm, Lean.mkConst hPOutNm]
    let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) crossPlanTy
      (appF `LeanQbe.T.stagedBuildCrossPlan lAsE lRsE tfC) p0C
    addPrivThm (subNs ++ `h_p0) fullTy fullPf

/-- Emit sub-staged `crossOptOnceFlat` proof (`planCrossOpt` + `crossWithPlanFlat`) in isolated
kernel WHNF arenas, returning `(outConst, hCrossOnceNm)`. -/
private def emitCrossOnceThm (subNs : Name) (lAsE lRsE tflatTyMidE tfC : Lean.Expr)
    (st : EvalCrossOnceExpr) : CoreM (Lean.Expr × Name) := do
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let boolTy := Lean.mkConst ``Bool
  let p0Nm ← addPrivDef (subNs ++ `s_p0) crossPlanTy st.p0Lit
  let mut pConsts : Array Lean.Expr := #[Lean.mkConst p0Nm]
  for i in [:st.pruneLits.size] do
    let piNm ← addPrivDef (subNs ++ Name.mkSimple s!"s_pr{i}") crossPlanTy st.pruneLits[i]!
    pConsts := pConsts.push (Lean.mkConst piNm)
  let k := st.pruneLits.size
  let pFinalC := pConsts[k]!
  let hP0 ← emitBuildCrossPlanThm subNs lAsE lRsE tflatTyMidE tfC (Lean.mkConst p0Nm) st
  let mut vFalseNms : Array Name := #[]
  let mut prEqNms : Array Name := #[]
  for i in [:k] do
    let hVf ← addPrivEq (subNs ++ Name.mkSimple s!"h_vf{i}") boolTy
      (mkApp4 (Lean.mkConst `LeanQbe.T.stagedValidateCrossPlan) lAsE lRsE pConsts[i]! tfC)
      (Lean.mkConst ``Bool.false)
    let hPr ← addPrivEq (subNs ++ Name.mkSimple s!"h_pr{i}") crossPlanTy
      (mkApp4 (Lean.mkConst `LeanQbe.T.stagedPruneCrossPlan) lAsE lRsE pConsts[i]! tfC)
      pConsts[i + 1]!
    vFalseNms := vFalseNms.push hVf
    prEqNms := prEqNms.push hPr
  let valFinalLhs :=
    mkApp4 (Lean.mkConst `LeanQbe.T.stagedValidateCrossPlan) lAsE lRsE pFinalC tfC
  let hValFinal ← addPrivEq (subNs ++ `h_val) boolTy valFinalLhs
    (Lean.mkConst (if st.finalValid then ``Bool.true else ``Bool.false))
  let mut refPf : Lean.Expr :=
    if k < 12 then
      mkAppN (Lean.mkConst `LeanQbe.T.refineCrossPlan_of_valid)
        #[lAsE, lRsE, tfC, mkNatLit (11 - k), pFinalC, Lean.mkConst hValFinal]
    else
      mkApp2 (Lean.mkConst ``Eq.refl [.one]) crossPlanTy pFinalC
  for revIdx in [:k] do
    let i := k - 1 - revIdx
    refPf := mkAppN (Lean.mkConst `LeanQbe.T.refineCrossPlan_step)
      #[lAsE, lRsE, tfC, mkNatLit (11 - i), pConsts[i]!, pConsts[i + 1]!, pFinalC,
        Lean.mkConst vFalseNms[i]!, Lean.mkConst prEqNms[i]!, refPf]
  let planEqPf := mkAppN (Lean.mkConst `LeanQbe.T.planCrossOpt_eq)
    #[lAsE, lRsE, tfC, Lean.mkConst p0Nm, pFinalC, Lean.mkConst hP0, refPf]
  let planEqTy := mkApp3 (Lean.mkConst ``Eq [.one]) crossPlanTy
    (appF ``LeanQbe.T.CondThreadOpt.planCrossOpt lAsE lRsE tfC) pFinalC
  let hPlanNm ← addPrivThm (subNs ++ `h_plan) planEqTy planEqPf
  let (outC, cwpPf) ← match st.finalValid, st.outLit? with
    | true, some outLit =>
      let outNm ← addPrivDef (subNs ++ `s_out) tflatTyMidE outLit
      let outC := Lean.mkConst outNm
      let hRw ← addPrivEq (subNs ++ `h_rw) tflatTyMidE
        (mkApp4 (Lean.mkConst `LeanQbe.T.stagedRewriteCrossPlan) lAsE lRsE pFinalC tfC) outC
      pure (outC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_true)
        #[lAsE, lRsE, pFinalC, tfC, outC, Lean.mkConst hValFinal, Lean.mkConst hRw])
    | false, _ =>
      pure (tfC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_false)
        #[lAsE, lRsE, pFinalC, tfC, Lean.mkConst hValFinal])
    | true, none => throwError "emitCrossOnceThm: missing outLit for valid plan"
  let oncePf := mkAppN (Lean.mkConst `LeanQbe.T.crossOptOnceFlat_eq)
    #[lAsE, lRsE, tfC, outC, pFinalC, Lean.mkConst hPlanNm, cwpPf]
  let onceTy := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
    (appF ``LeanQbe.T.OptFlatPathCond.crossOptOnceFlat lAsE lRsE tfC) outC
  let hOnceNm ← addPrivThm (subNs ++ `h_once) onceTy oncePf
  return (outC, hOnceNm)

private def emitCrossWithPlanStep (subNs : Name) (lAsE lRsE tflatTyMidE planC tfC : Lean.Expr)
    (valid : Bool) (outLit? : Option Lean.Expr) : CoreM (Lean.Expr × Name) := do
  let boolTy := Lean.mkConst ``Bool
  let hVal ← addPrivEq (subNs ++ `h_val) boolTy
    (mkApp4 (Lean.mkConst `LeanQbe.T.stagedValidateCrossPlan) lAsE lRsE planC tfC)
    (Lean.mkConst (if valid then ``Bool.true else ``Bool.false))
  let (outC, pf) ← match valid, outLit? with
    | true, some outLit =>
      let outNm ← addPrivDef (subNs ++ `s_out) tflatTyMidE outLit
      let outC := Lean.mkConst outNm
      let hRw ← addPrivEq (subNs ++ `h_rw) tflatTyMidE
        (mkApp4 (Lean.mkConst `LeanQbe.T.stagedRewriteCrossPlan) lAsE lRsE planC tfC) outC
      pure (outC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_true)
        #[lAsE, lRsE, planC, tfC, outC, Lean.mkConst hVal, Lean.mkConst hRw])
    | false, _ =>
      pure (tfC, mkAppN (Lean.mkConst `LeanQbe.T.crossWithPlanFlat_eq_false)
        #[lAsE, lRsE, planC, tfC, Lean.mkConst hVal])
    | true, none => throwError "emitCrossWithPlanStep: missing outLit for valid plan"
  let stepTy := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
    (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.crossWithPlanFlat) lAsE lRsE planC tfC) outC
  let hStepNm ← addPrivThm (subNs ++ `h_cwp) stepTy pf
  return (outC, hStepNm)

/-- Emit sub-staged `pathCondOptFlat` or `pathCondOptFlatWith` theorem, returning
`(outConst, hPathCondNm)`. -/
private def emitPathCondThm (subNs : Name) (lAsE lRsE tflatTyMidE tfC : Lean.Expr)
    (plansC? : Option (Lean.Expr × Lean.Expr)) (pc : EvalPathCondExpr)
    (inLit? : Option Lean.Expr := none) :
    CoreM (Lean.Expr × Name × Option Lean.Expr) := do
  let boolTy := Lean.mkConst ``Bool
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let pairPlanTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy crossPlanTy
  let hgLhs := mkApp2 (Lean.mkConst ``LeanQbe.T.CondThreadOpt.tflatHasGroup) lRsE tfC
  match plansC?, pc with
  | none, .leaf outLit =>
    let outC ← if inLit? == some outLit then pure tfC
      else Lean.mkConst <$> addPrivDef (subNs ++ `s_out) tflatTyMidE outLit
    let hHg ← addPrivEq (subNs ++ `h_hg) boolTy hgLhs (Lean.mkConst ``Bool.false)
    let hCore ← addPrivEq (subNs ++ `h_core) tflatTyMidE
      (appF ``LeanQbe.T.OptFlatPathCond.pathCondCoreFlat lAsE lRsE tfC) outC
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.pathCondOptFlat_eq_leaf)
      #[lAsE, lRsE, tfC, outC, Lean.mkConst hHg, Lean.mkConst hCore]
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
      (appF ``LeanQbe.T.pathCondOptFlat lAsE lRsE tfC) outC
    return (outC, ← addPrivThm (subNs ++ `h_pc) ty pf, some outLit)
  | some (cp1C, cp2C), .leaf outLit =>
    let outC ← if inLit? == some outLit then pure tfC
      else Lean.mkConst <$> addPrivDef (subNs ++ `s_out) tflatTyMidE outLit
    let hHg ← addPrivEq (subNs ++ `h_hg) boolTy hgLhs (Lean.mkConst ``Bool.false)
    let hCore ← addPrivEq (subNs ++ `h_core) tflatTyMidE
      (appF ``LeanQbe.T.OptFlatPathCond.pathCondCoreFlat lAsE lRsE tfC) outC
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.pathCondOptFlatWith_eq_leaf)
      #[lAsE, lRsE, cp1C, cp2C, tfC, outC, Lean.mkConst hHg, Lean.mkConst hCore]
    let somePairE := mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy cp1C cp2C)
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.pathCondOptFlatWith)
        somePairE lAsE lRsE tfC) outC
    return (outC, ← addPrivThm (subNs ++ `h_pc) ty pf, some outLit)
  | none, .groupAuto s1 s2 =>
    let hHg ← addPrivEq (subNs ++ `h_hg) boolTy hgLhs (Lean.mkConst ``Bool.true)
    let (midC, h1Nm) ← emitCrossOnceThm (subNs ++ `sw1) lAsE lRsE tflatTyMidE tfC s1
    let (outC, h2Nm) ← emitCrossOnceThm (subNs ++ `sw2) lAsE lRsE tflatTyMidE midC s2
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.pathCondOptFlat_eq_group)
      #[lAsE, lRsE, tfC, midC, outC, Lean.mkConst hHg, Lean.mkConst h1Nm, Lean.mkConst h2Nm]
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
      (appF ``LeanQbe.T.pathCondOptFlat lAsE lRsE tfC) outC
    return (outC, ← addPrivThm (subNs ++ `h_pc) ty pf, s2.outLit?.orElse fun _ => s1.outLit?)
  | some (cp1C, cp2C), .groupPlans v1 midLit? v2 outLit? =>
    let hHg ← addPrivEq (subNs ++ `h_hg) boolTy hgLhs (Lean.mkConst ``Bool.true)
    let (midC, h1Nm) ←
      emitCrossWithPlanStep (subNs ++ `sw1) lAsE lRsE tflatTyMidE cp1C tfC v1 midLit?
    let (outC, h2Nm) ←
      emitCrossWithPlanStep (subNs ++ `sw2) lAsE lRsE tflatTyMidE cp2C midC v2 outLit?
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.pathCondOptFlatWith_eq_group)
      #[lAsE, lRsE, cp1C, cp2C, tfC, midC, outC, Lean.mkConst hHg,
        Lean.mkConst h1Nm, Lean.mkConst h2Nm]
    let somePairE := mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy cp1C cp2C)
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
      (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatPathCond.pathCondOptFlatWith)
        somePairE lAsE lRsE tfC) outC
    return (outC, ← addPrivThm (subNs ++ `h_pc) ty pf, outLit?.orElse fun _ => midLit?)
  | _, _ => throwError "emitPathCondThm: mismatched CrossPlan option and trace"

private def emitCondThreadThm (subNs : Name) (lAsE lRsE tflatTyMidE m5aC : Lean.Expr)
    (midLit? : Option Lean.Expr) (m5bLit : Lean.Expr) (m5aLit? : Option Lean.Expr := none) :
    CoreM (Lean.Expr × Name) := do
  let boolTy := Lean.mkConst ``Bool
  let prodTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tflatTyMidE boolTy
  let m5bC ← if m5aLit? == some m5bLit then pure m5aC
    else Lean.mkConst <$> addPrivDef (subNs ++ `s_m5b) tflatTyMidE m5bLit
  let pf ← match midLit? with
    | none =>
      let rhs := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tflatTyMidE boolTy
        m5bC (Lean.mkConst ``Bool.false)
      let h1 ← addPrivEq (subNs ++ `h_ct1) prodTy
        (appF `LeanQbe.T.stagedCondThreadOnce1 lAsE lRsE m5aC) rhs
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.condThreadPassFlat_eq_false)
        #[lAsE, lRsE, m5aC, m5bC, Lean.mkConst h1]
    | some midLit =>
      let midNm ← addPrivDef (subNs ++ `s_ct1) tflatTyMidE midLit
      let midC := Lean.mkConst midNm
      let rhs1 := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tflatTyMidE boolTy
        midC (Lean.mkConst ``Bool.true)
      let h1 ← addPrivEq (subNs ++ `h_ct1) prodTy
        (appF `LeanQbe.T.stagedCondThreadOnce1 lAsE lRsE m5aC) rhs1
      let h2 ← addPrivEq (subNs ++ `h_ct2) tflatTyMidE
        (appF `LeanQbe.T.stagedCondThreadOnce2 lAsE lRsE midC) m5bC
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.condThreadPassFlat_eq_true)
        #[lAsE, lRsE, m5aC, midC, m5bC, Lean.mkConst h1, Lean.mkConst h2]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) tflatTyMidE
    (appF ``LeanQbe.T.condThreadPassFlat lAsE lRsE m5aC) m5bC
  return (m5bC, ← addPrivThm (subNs ++ `h_m5b) ty pf)

private def emitMidThms (auxNs : Name) (isaE ltE efC h0C : Lean.Expr) (e1Nm : Name)
    (sd : EvalStagedPassData) :
    CoreM (Lean.Expr × Name) := do
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let m0Nm ← if sd.tflatTyE == sd.tflatTyMidE && sd.m0Lit == sd.e1Lit then pure e1Nm
    else addPrivDef (auxNs ++ `s_m0) sd.tflatTyMidE sd.m0Lit
  let m1Nm ← addOrReusePrivDef (auxNs ++ `s_m1) sd.tflatTyMidE sd.m1Lit sd.m0Lit m0Nm
  let m2aNm ← addOrReusePrivDef (auxNs ++ `s_m2a) sd.tflatTyMidE sd.m2aLit sd.m1Lit m1Nm
  let m2bNm ← addOrReusePrivDef (auxNs ++ `s_m2b) sd.tflatTyMidE sd.m2bLit sd.m2aLit m2aNm
  let m2Nm ← addOrReusePrivDef (auxNs ++ `s_m2) sd.tflatTyMidE sd.m2Lit sd.m2bLit m2bNm
  let m3a0Nm ← addOrReusePrivDef (auxNs ++ `s_m3a0) sd.tflatTyMidE sd.m3a0Lit sd.m2Lit m2Nm
  let m3aNm ← addOrReusePrivDef (auxNs ++ `s_m3a) sd.tflatTyMidE sd.m3aLit sd.m3a0Lit m3a0Nm
  let m3cNm ← addOrReusePrivDef (auxNs ++ `s_m3c) sd.tflatTyMidE sd.m3cLit sd.m3aLit m3aNm
  let m3bNm ← addOrReusePrivDef (auxNs ++ `s_m3b) sd.tflatTyMidE sd.m3bLit sd.m3cLit m3cNm
  let m3Nm ← addOrReusePrivDef (auxNs ++ `s_m3) sd.tflatTyMidE sd.m3Lit sd.m3bLit m3bNm
  let m4a0Nm ← addOrReusePrivDef (auxNs ++ `s_m4a0) sd.tflatTyMidE sd.m4a0Lit sd.m3Lit m3Nm
  let m4aNm ← addOrReusePrivDef (auxNs ++ `s_m4a) sd.tflatTyMidE sd.m4aLit sd.m4a0Lit m4a0Nm
  let m4Nm ← addOrReusePrivDef (auxNs ++ `s_m4) sd.tflatTyMidE sd.m4Lit sd.m4aLit m4aNm
  let m5c0Nm ← addOrReusePrivDef (auxNs ++ `s_m5c0) sd.tflatTyMidE sd.m5c0Lit sd.m4Lit m4Nm
  let m5cNm ← addOrReusePrivDef (auxNs ++ `s_m5c) sd.tflatTyMidE sd.m5cLit sd.m5c0Lit m5c0Nm
  let m5fNm ← addOrReusePrivDef (auxNs ++ `s_m5f) sd.tflatTyMidE sd.m5fLit sd.m5cLit m5cNm
  let m5Nm ← addOrReusePrivDef (auxNs ++ `s_m5) sd.tflatTyMidE sd.m5Lit sd.m5fLit m5fNm
  let efAsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) efC
  let efRsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) efC
  let efBodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) efC
  let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efAsE
  let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltE efRsE
  let mfVal := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) efC) lAsE lRsE (Lean.mkConst m5Nm)
  let mfNm ← addPrivDef (auxNs ++ `s_mf) flatTy mfVal
  let mfC := Lean.mkConst mfNm
  let mkEq (s : String) (lhs : Lean.Expr) (rhsNm : Name) :=
    addPrivEq (auxNs ++ Name.mkSimple s) sd.tflatTyMidE lhs (Lean.mkConst rhsNm)
  let crossDataE := mkApp4 (Lean.mkConst ``LeanQbe.T.Hints.crossData)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Reg) isaE)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.VReg) isaE)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Cond) isaE) h0C
  let decLhsE := mkApp (Lean.mkConst ``LeanQbe.T.CondThreadOpt.decodeCrossPlans) crossDataE
  let crossPlanTy := Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan
  let pairPlanTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy crossPlanTy
  let optPairPlanTy := mkApp (Lean.mkConst ``Option [.zero]) pairPlanTy
  let decInnerTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy optPairPlanTy
  let decProdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) crossPlanTy decInnerTy
  let decOptTy := mkApp (Lean.mkConst ``Option [.zero]) decProdTy
  let mkSomePair (a b : Lean.Expr) :=
    mkApp2 (Lean.mkConst ``Option.some [.zero]) pairPlanTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy crossPlanTy a b)
  let mkNonePair := mkApp (Lean.mkConst ``Option.none [.zero]) pairPlanTy
  let hM0 ← mkEq "h_m0"
    (mkApp4 (Lean.mkConst ``LeanQbe.T.legalFlat) ltE efAsE efRsE efBodyE) m0Nm
  let hM1 ← mkEq "h_m1" (appF ``LeanQbe.T.OptFlatValue.copyFlat lAsE lRsE
    (appF ``LeanQbe.T.OptFlatMem.divConstFlat lAsE lRsE
      (appF ``LeanQbe.T.OptFlatValue.canonFlat lAsE lRsE
        (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE (Lean.mkConst m0Nm))))) m1Nm
  let hM2a ← mkEq "h_m2a"
    (appF `LeanQbe.T.stagedMemLoadGather lAsE lRsE (Lean.mkConst m1Nm)) m2aNm
  let hM2b ← mkEq "h_m2b"
    (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m2aNm)) m2bNm
  let hM2 ← mkEq "h_m2" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
    (appF ``LeanQbe.T.OptFlatMem.assumeBitsFlat lAsE lRsE (Lean.mkConst m2bNm))) m2Nm
  let hM3a0 ← mkEq "h_m3a0" (appF ``LeanQbe.T.simplifyGroupFastFlat lAsE lRsE
    (mkApp4 (Lean.mkConst ``LeanQbe.T.OptFlatCfg.ifOptFlat)
      (Lean.mkConst ``Bool.true) lAsE lRsE (Lean.mkConst m2Nm))) m3a0Nm
  let hM3a1 ← mkEq "h_m3a1" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
    (appF ``LeanQbe.T.OptFlatCfg.deadLoadElimFlat lAsE lRsE
      (mkApp2 (Lean.mkConst ``LeanQbe.T.assumeElimFlat) lRsE (Lean.mkConst m3a0Nm)))) m3aNm
  let hM3aPf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m3a_eq)
    #[lAsE, lRsE, Lean.mkConst m2Nm, Lean.mkConst m3a0Nm, Lean.mkConst m3aNm,
      Lean.mkConst hM3a0, Lean.mkConst hM3a1]
  let hM3c ← mkEq "h_m3c"
    (mkApp3 (Lean.mkConst `LeanQbe.T.stagedCopyWiden) ltE lRsE (Lean.mkConst m3aNm)) m3cNm
  let hM3bStep ← mkEq "h_m3bs"
    (mkApp4 (Lean.mkConst ``LeanQbe.T.addrRangeOptFlatWith)
      (mkApp (Lean.mkConst ``LeanQbe.T.LegalTarget.foldAddrDisp) ltE)
      lAsE lRsE (Lean.mkConst m3cNm)) m3bNm
  let hM3bPf := mkAppN (Lean.mkConst `LeanQbe.T.stagedCopyWidenAddrRange_eq)
    #[ltE, lAsE, lRsE, Lean.mkConst m3aNm, Lean.mkConst m3cNm, Lean.mkConst m3bNm,
      Lean.mkConst hM3c, Lean.mkConst hM3bStep]
  let hM3 ← mkEq "h_m3"
    (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m3bNm)) m3Nm
  let hM4a0 ← mkEq "h_m4a0"
    (appF `LeanQbe.T.stagedLicm lAsE lRsE (Lean.mkConst m3Nm)) m4a0Nm
  let hM4aStep ← mkEq "h_m4as"
    (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
      lAsE lRsE (Lean.mkConst m4a0Nm)) m4aNm
  let hM4aPf := mkAppN (Lean.mkConst `LeanQbe.T.stagedLicmDce_eq)
    #[lAsE, lRsE, Lean.mkConst m3Nm, Lean.mkConst m4a0Nm, Lean.mkConst m4aNm,
      Lean.mkConst hM4a0, Lean.mkConst hM4aStep]
  let hM4 ← mkEq "h_m4" (appF `LeanQbe.T.stagedLoopRot lAsE lRsE (Lean.mkConst m4aNm)) m4Nm
  let emitTailDupAndMerge (m5bC : Lean.Expr) : CoreM Lean.Expr := do
    let hM5c0 ← mkEq "h_m5c0"
      (mkApp4 (Lean.mkConst ``LeanQbe.T.dcePFlatCfg) (Lean.mkConst ``LeanQbe.T.OptConfig.o2)
        lAsE lRsE (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5bC)) m5c0Nm
    let hM5c1 ← mkEq "h_m5c1"
      (appF `LeanQbe.T.stagedTailDupOnly lAsE lRsE (Lean.mkConst m5c0Nm)) m5cNm
    return mkAppN (Lean.mkConst `LeanQbe.T.stagedTailDup_eq)
      #[lAsE, lRsE, m5bC, Lean.mkConst m5c0Nm, Lean.mkConst m5cNm,
        Lean.mkConst hM5c0, Lean.mkConst hM5c1]
  let emitCleanGuards : CoreM (Name × Name) := do
    let loopsE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatLoops) lRsE (Lean.mkConst m5cNm)
    let sizeE := mkApp2 (Lean.mkConst ``LeanQbe.T.tflatSize) lRsE (Lean.mkConst m5cNm)
    let gt0E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GT.gt [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLTNat)
        loopsE (mkNatLit 0))
      (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) loopsE)
    let ge32E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
        sizeE (mkNatLit 32))
      (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 32) sizeE)
    let ge400E := mkApp2 (Lean.mkConst ``decide)
      (mkApp4 (Lean.mkConst ``GE.ge [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
        sizeE (mkNatLit 400))
      (mkApp2 (Lean.mkConst ``Nat.decLe) (mkNatLit 400) sizeE)
    let hG ← addPrivEq (auxNs ++ `h_m5g) (Lean.mkConst ``Bool)
      (mkApp2 (Lean.mkConst ``or) gt0E ge32E) (Lean.mkConst ``Bool.true)
    let hP ← addPrivEq (auxNs ++ `h_m5p) (Lean.mkConst ``Bool)
      (mkApp2 (Lean.mkConst ``and) gt0E ge400E) (Lean.mkConst ``Bool.true)
    return (hG, hP)
  let pf ← match sd.crossPlans? with
  | none =>
    let hCd ← addPrivEq (auxNs ++ `h_cd) decOptTy decLhsE
      (mkApp (Lean.mkConst ``Option.none [.zero]) decProdTy)
    let (m5aC, hM5a, m5aLit?) ← emitPathCondThm (auxNs ++ `pc5a) lAsE lRsE sd.tflatTyMidE
      (Lean.mkConst m4Nm) none sd.pc5a (some sd.m4Lit)
    let (m5bC, hM5b) ← emitCondThreadThm (auxNs ++ `ct5b) lAsE lRsE sd.tflatTyMidE
      m5aC sd.ct5bMidLit? sd.m5bLit m5aLit?
    let hM5cPf ← emitTailDupAndMerge m5bC
    let pfMid ← match sd.cleanTail? with
      | some (m5d0Lit, m5dLit, pc5e) =>
        let (hG, hP) ← emitCleanGuards
        let m5d0Nm ← addOrReusePrivDef (auxNs ++ `s_m5d0) sd.tflatTyMidE m5d0Lit sd.m5cLit m5cNm
        let m5dNm ← addOrReusePrivDef (auxNs ++ `s_m5d) sd.tflatTyMidE m5dLit m5d0Lit m5d0Nm
        let hM5d0 ← mkEq "h_m5d0" (appF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m5cNm))) m5d0Nm
        let hM5d1 ← mkEq "h_m5d1" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
          (appF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE (Lean.mkConst m5d0Nm))) m5dNm
        let hM5dPf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5d_eq)
          #[lAsE, lRsE, Lean.mkConst m5cNm, Lean.mkConst m5d0Nm, Lean.mkConst m5dNm,
            Lean.mkConst hM5d0, Lean.mkConst hM5d1]
        let (m5eC, hM5e, _) ← emitPathCondThm (auxNs ++ `pc5e) lAsE lRsE sd.tflatTyMidE
          (Lean.mkConst m5dNm) none pc5e (some m5dLit)
        let hM5f ← mkEq "h_m5f" (appF `LeanQbe.T.stagedDceO2 lAsE lRsE
          (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5eC)) m5fNm
        let hM5m ← mkEq "h_m5m"
          (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE (Lean.mkConst m5fNm)) m5Nm
        let hM5Pf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5_clean_eq)
          #[lAsE, lRsE, m5eC, Lean.mkConst m5fNm, Lean.mkConst m5Nm,
            Lean.mkConst hM5f, Lean.mkConst hM5m]
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlat_eq_clean_path)
          #[ltE, efC, Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
            Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
            Lean.mkConst m4aNm, Lean.mkConst m4Nm, m5aC, m5bC,
            Lean.mkConst m5cNm, Lean.mkConst m5dNm, m5eC,
            Lean.mkConst m5Nm, Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a,
            Lean.mkConst hM2b, Lean.mkConst hM2, hM3aPf, hM3bPf,
            Lean.mkConst hM3, hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a,
            Lean.mkConst hM5b, hM5cPf, Lean.mkConst hG, Lean.mkConst hP,
            hM5dPf, Lean.mkConst hM5e, hM5Pf]
      | none =>
        let hM5f ← mkEq "h_m5f"
          (appF ``LeanQbe.T.lateTailCleanFlat lAsE lRsE (Lean.mkConst m5cNm)) m5fNm
        let hM5m ← mkEq "h_m5m"
          (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE (Lean.mkConst m5fNm)) m5Nm
        let hM5Pf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5_short_eq)
          #[lAsE, lRsE, m5bC, Lean.mkConst m5cNm, Lean.mkConst m5fNm, Lean.mkConst m5Nm,
            hM5cPf, Lean.mkConst hM5f, Lean.mkConst hM5m]
        pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlat_eq)
          #[ltE, efC, Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
            Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
            Lean.mkConst m4aNm, Lean.mkConst m4Nm, m5aC, m5bC,
            Lean.mkConst m5Nm, Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a,
            Lean.mkConst hM2b, Lean.mkConst hM2, hM3aPf, hM3bPf,
            Lean.mkConst hM3, hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a,
            Lean.mkConst hM5b, hM5Pf]
    pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_none)
      #[ltE, crossDataE, efC, mfC, Lean.mkConst hCd, pfMid]
  | some (p1, p2, p34?) =>
    let cp1Nm ← addPrivDef (auxNs ++ `s_cp1) crossPlanTy (crossPlanToExpr p1)
    let cp2Nm ← addPrivDef (auxNs ++ `s_cp2) crossPlanTy (crossPlanToExpr p2)
    let cp1C := Lean.mkConst cp1Nm
    let cp2C := Lean.mkConst cp2Nm
    let (p34Pair?, p34OptE) ← match p34? with
      | none => pure (none, mkNonePair)
      | some (p3, p4) =>
        let cp3Nm ← addPrivDef (auxNs ++ `s_cp3) crossPlanTy (crossPlanToExpr p3)
        let cp4Nm ← addPrivDef (auxNs ++ `s_cp4) crossPlanTy (crossPlanToExpr p4)
        let cp3C := Lean.mkConst cp3Nm
        let cp4C := Lean.mkConst cp4Nm
        pure (some (cp3C, cp4C), mkSomePair cp3C cp4C)
    let decRhsE := mkApp2 (Lean.mkConst ``Option.some [.zero]) decProdTy
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy decInnerTy cp1C
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) crossPlanTy optPairPlanTy cp2C p34OptE))
    let hCd ← addPrivEq (auxNs ++ `h_cd) decOptTy decLhsE decRhsE
    let (m5aC, hM5a, m5aLit?) ← emitPathCondThm (auxNs ++ `pc5a) lAsE lRsE sd.tflatTyMidE
      (Lean.mkConst m4Nm) (some (cp1C, cp2C)) sd.pc5a (some sd.m4Lit)
    let (m5bC, hM5b) ← emitCondThreadThm (auxNs ++ `ct5b) lAsE lRsE sd.tflatTyMidE
      m5aC sd.ct5bMidLit? sd.m5bLit m5aLit?
    let hM5cPf ← emitTailDupAndMerge m5bC
    match sd.cleanTail? with
    | some (m5d0Lit, m5dLit, pc5e) =>
      let some (cp3C, cp4C) := p34Pair?
        | throwError "emitMidThms: clean path requires decoded (p3, p4) plans"
      let (hG, hP) ← emitCleanGuards
      let m5d0Nm ← addOrReusePrivDef (auxNs ++ `s_m5d0) sd.tflatTyMidE m5d0Lit sd.m5cLit m5cNm
      let m5dNm ← addOrReusePrivDef (auxNs ++ `s_m5d) sd.tflatTyMidE m5dLit m5d0Lit m5d0Nm
      let hM5d0 ← mkEq "h_m5d0" (appF ``LeanQbe.T.OptFlatMem.memLoadFlat lAsE lRsE
        (appF ``LeanQbe.T.OptFlatValue.gvnFlat lAsE lRsE (Lean.mkConst m5cNm))) m5d0Nm
      let hM5d1 ← mkEq "h_m5d1" (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE
        (appF ``LeanQbe.T.OptFlatLoop.licmPureFlat lAsE lRsE (Lean.mkConst m5d0Nm))) m5dNm
      let hM5dPf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5d_eq)
        #[lAsE, lRsE, Lean.mkConst m5cNm, Lean.mkConst m5d0Nm, Lean.mkConst m5dNm,
          Lean.mkConst hM5d0, Lean.mkConst hM5d1]
      let (m5eC, hM5e, _) ← emitPathCondThm (auxNs ++ `pc5e) lAsE lRsE sd.tflatTyMidE
        (Lean.mkConst m5dNm) (some (cp3C, cp4C)) pc5e (some m5dLit)
      let hM5f ← mkEq "h_m5f" (appF `LeanQbe.T.stagedDceO2 lAsE lRsE
        (appF ``LeanQbe.T.OptFlatValue.foldFlat lAsE lRsE m5eC)) m5fNm
      let hM5m ← mkEq "h_m5m"
        (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE (Lean.mkConst m5fNm)) m5Nm
      let hM5Pf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5_clean_eq)
        #[lAsE, lRsE, m5eC, Lean.mkConst m5fNm, Lean.mkConst m5Nm,
          Lean.mkConst hM5f, Lean.mkConst hM5m]
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_plans_clean)
        #[ltE, crossDataE, efC, cp1C, cp2C, cp3C, cp4C,
          Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
          Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
          Lean.mkConst m4aNm, Lean.mkConst m4Nm, m5aC, m5bC,
          Lean.mkConst m5cNm, Lean.mkConst m5dNm, m5eC,
          Lean.mkConst m5Nm, Lean.mkConst hCd, Lean.mkConst hM0, Lean.mkConst hM1,
          Lean.mkConst hM2a, Lean.mkConst hM2b, Lean.mkConst hM2, hM3aPf,
          hM3bPf, Lean.mkConst hM3, hM4aPf, Lean.mkConst hM4,
          Lean.mkConst hM5a, Lean.mkConst hM5b, hM5cPf, Lean.mkConst hG,
          Lean.mkConst hP, hM5dPf, Lean.mkConst hM5e, hM5Pf]
    | none =>
      let hM5f ← mkEq "h_m5f"
        (mkApp4 (Lean.mkConst ``LeanQbe.T.lateTailCleanFlatWith)
          p34OptE lAsE lRsE (Lean.mkConst m5cNm)) m5fNm
      let hM5m ← mkEq "h_m5m"
        (mkApp2 (Lean.mkConst ``LeanQbe.T.mergeRetsFlat) lRsE (Lean.mkConst m5fNm)) m5Nm
      let hM5Pf := mkAppN (Lean.mkConst `LeanQbe.T.midStage_m5_short_plans_eq)
        #[p34OptE, lAsE, lRsE, m5bC, Lean.mkConst m5cNm, Lean.mkConst m5fNm, Lean.mkConst m5Nm,
          hM5cPf, Lean.mkConst hM5f, Lean.mkConst hM5m]
      pure <| mkAppN (Lean.mkConst `LeanQbe.T.midStageFlatWith_eq_plans)
        #[ltE, crossDataE, efC, cp1C, cp2C, p34OptE,
          Lean.mkConst m0Nm, Lean.mkConst m1Nm, Lean.mkConst m2aNm, Lean.mkConst m2bNm,
          Lean.mkConst m2Nm, Lean.mkConst m3aNm, Lean.mkConst m3bNm, Lean.mkConst m3Nm,
          Lean.mkConst m4aNm, Lean.mkConst m4Nm, m5aC, m5bC,
          Lean.mkConst m5Nm, Lean.mkConst hCd, Lean.mkConst hM0, Lean.mkConst hM1,
          Lean.mkConst hM2a, Lean.mkConst hM2b, Lean.mkConst hM2, hM3aPf,
          hM3bPf, Lean.mkConst hM3, hM4aPf, Lean.mkConst hM4,
          Lean.mkConst hM5a, Lean.mkConst hM5b, hM5Pf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) flatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.midStageFlatWith) ltE crossDataE efC) mfC
  let hMfNm ← addPrivThm (auxNs ++ `h_mf) ty pf
  return (mfC, hMfNm)

private structure StagedFnStepOut where
  f0C : Lean.Expr
  efC : Lean.Expr
  mfC : Lean.Expr
  h0C : Lean.Expr
  extC : Lean.Expr
  codeE : Lean.Expr
  bndNat : Nat
  hWf : Name
  hEf : Name
  hSupp : Name
  hMf : Name
  hExt : Name
  hLow : Name
  hBnd : Name
  deriving Inhabited

private def emitStagedPlanOrder (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM (Lean.Expr × Lean.Expr × Name) := do
  let boolTy := Lean.mkConst ``Bool
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let natTy := Lean.mkConst ``Nat
  let intTy := Lean.mkConst ``Int
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let arrIntTy := mkApp (Lean.mkConst ``Array [.zero]) intTy
  let arrListNatTy := mkApp (Lean.mkConst ``Array [.zero]) listNatTy
  let lmapTy := mkApp (Lean.mkConst ``List [.zero])
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) symTy natTy)
  let cfgTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrListNatTy arrListNatTy
  let loopsTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy)
  let listWeTy := mkApp (Lean.mkConst ``List [.zero])
    (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge)
  let cmTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy))
  let cpTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)))
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero])
    (mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy) bsC
  let le2E := mkApp4 (Lean.mkConst ``LE.le [.zero]) natTy (Lean.mkConst ``instLENat)
    bsSzE (mkNatLit 2)
  let hN ← addPrivEq (ns ++ `h_n) boolTy
    (mkApp2 (Lean.mkConst ``decide) le2E (mkApp2 (Lean.mkConst ``Nat.decLe) bsSzE (mkNatLit 2)))
    (Lean.mkConst ``Bool.false)
  let lmapC := Lean.mkConst (← addPrivDef (ns ++ `s_lmap) lmapTy st.lmapLit)
  let hLmap ← addPrivEq (ns ++ `h_lmap) lmapTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildLabelMap) b.dirTy cTy bsC) lmapC
  let cfgC := Lean.mkConst (← addPrivDef (ns ++ `s_cfg) cfgTy st.cfgLit)
  let hCfg ← addPrivEq (ns ++ `h_cfg) cfgTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildCfg) b.dirTy cTy bsC lmapC) cfgC
  let succsE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrListNatTy arrListNatTy cfgC
  let predsE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrListNatTy arrListNatTy cfgC
  let reachC := Lean.mkConst (← addPrivDef (ns ++ `s_reach) natTy st.reachLit)
  let hReach ← addPrivEq (ns ++ `h_reach) natTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeReachMask) bsSzE succsE) reachC
  let domC := Lean.mkConst (← addPrivDef (ns ++ `s_dom) arrNatTy st.domLit)
  let hDom ← addPrivEq (ns ++ `h_dom) arrNatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeDoms) bsSzE reachC predsE) domC
  let loopsC := Lean.mkConst (← addPrivDef (ns ++ `s_loops) loopsTy st.loopsLit)
  let hLoops ← addPrivEq (ns ++ `h_loops) loopsTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeLoops)
      bsSzE reachC succsE predsE domC) loopsC
  let hmE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
    arrNatTy (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy) loopsC
  let ldIhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
    arrNatTy (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy) loopsC
  let ldE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy arrIntTy ldIhE
  let ihE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy arrIntTy ldIhE
  let coldC := Lean.mkConst (← addPrivDef (ns ++ `s_cold) natTy st.coldLit)
  let hCold ← addPrivEq (ns ++ `h_cold) natTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderCold)
      #[b.dirTy, cTy, opsE, bsC, succsE, ldE]) coldC
  let edgesC := Lean.mkConst (← addPrivDef (ns ++ `s_edges) listWeTy st.edgesLit)
  let hEdges ← addPrivEq (ns ++ `h_edges) listWeTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderEdges)
      #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC]) edgesC
  let cmC := Lean.mkConst (← addPrivDef (ns ++ `s_cm) cmTy st.mergeLit)
  let hMerge ← addPrivEq (ns ++ `h_merge) cmTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainMerge)
      #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, edgesC]) cmC
  let chE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy)) cmC
  let ctCnMhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy)) cmC
  let ctE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy) ctCnMhE
  let cnMhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy) ctCnMhE
  let cnE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy natTy cnMhE
  let mhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy natTy cnMhE
  let cpC := Lean.mkConst (← addPrivDef (ns ++ `s_cp) cpTy st.predsLit)
  let hPreds ← addPrivEq (ns ++ `h_preds) cpTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainPreds)
      #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, mhE]) cpC
  let chsE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy))) cpC
  let restCp1 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy))) cpC
  let cicE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) restCp1
  let restCp2 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) restCp1
  let cirE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) restCp2
  let cprCwfpE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) restCp2
  let cprE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy arrNatTy cprCwfpE
  let cwfpE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy arrNatTy cprCwfpE
  let ordC := Lean.mkConst (← addPrivDef (ns ++ `s_ord) listNatTy st.orderLit)
  let hPick ← addPrivEq (ns ++ `h_pick) listNatTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderPick)
      #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, cnE, chsE, cicE, cirE, cprE, cwfpE])
    ordC
  let flipC := Lean.mkConst (← addPrivDef (ns ++ `s_flip) natTy st.flipMaskLit)
  let hFlip ← addPrivEq (ns ++ `h_flip) natTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.computeFlipMask)
      #[b.dirTy, cTy, bsC, lmapC, domC, hmE, ldE, ihE, coldC, ordC, mkNatLit 0])
    flipC
  let ordFullPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderAndFlips_staged)
    #[b.dirTy, cTy, opsE, bsC, lmapC, cfgC, reachC, domC, loopsC, coldC, edgesC, cmC, cpC,
      ordC, flipC, Lean.mkConst hN, Lean.mkConst hLmap, Lean.mkConst hCfg, Lean.mkConst hReach,
      Lean.mkConst hDom, Lean.mkConst hLoops, Lean.mkConst hCold, Lean.mkConst hEdges,
      Lean.mkConst hMerge, Lean.mkConst hPreds, Lean.mkConst hPick, Lean.mkConst hFlip]
  let planPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy natTy
  let planPairVal := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy natTy ordC flipC
  let ordTy := mkApp3 (Lean.mkConst ``Eq [.one]) planPairTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.planOrderAndFlips) b.dirTy cTy opsE bsC)
    planPairVal
  return (ordC, flipC, ← addPrivThm (ns ++ `h_plan) ordTy ordFullPf)

private def normExprList (elemTy : Lean.Expr) (e : Lean.Expr)
    (normElem : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := e
  let mut elems : Array Lean.Expr := #[]
  while true do
    let w ← Meta.whnf cur
    if w.isAppOfArity ``List.nil 1 then
      let nilE := mkApp (Lean.mkConst ``List.nil [.zero]) elemTy
      return elems.foldr (fun hd tl =>
        mkApp3 (Lean.mkConst ``List.cons [.zero]) elemTy hd tl) nilE
    else if w.isAppOfArity ``List.cons 3 then
      let args := w.getAppArgs
      elems := elems.push (← normElem args[1]!)
      cur := args[2]!
    else
      throwError "normExprList: stuck at {← Meta.ppExpr w}"
  return mkApp (Lean.mkConst ``List.nil [.zero]) elemTy

private def normOptSym (e : Lean.Expr) : MetaM Lean.Expr := do
  let w ← Meta.whnf e
  if w.isAppOfArity ``Option.none 1 then
    return w
  else if w.isAppOfArity ``Option.some 2 then
    let args := w.getAppArgs
    return mkApp2 (Lean.mkConst ``Option.some [.zero]) (Lean.mkConst ``LeanQbe.T.Sym)
      (← Meta.reduce args[1]!)
  else
    throwError "normOptSym: stuck at {← Meta.ppExpr w}"

private def normOrigTerm (e : Lean.Expr) : MetaM Lean.Expr := do
  let w ← Meta.whnf e
  if w.isAppOfArity ``LeanQbe.T.BlockLayout.OrigTerm.fallthrough 2 then
    let args := w.getAppArgs
    return mkApp2 w.getAppFn args[0]! (← Meta.whnf args[1]!)
  else if w.isAppOfArity ``LeanQbe.T.BlockLayout.OrigTerm.jmp 2 then
    let args := w.getAppArgs
    return mkApp2 w.getAppFn args[0]! (← Meta.reduce args[1]!)
  else if w.isAppOfArity ``LeanQbe.T.BlockLayout.OrigTerm.condFall 3 then
    let args := w.getAppArgs
    return mkApp3 w.getAppFn args[0]! (← Meta.reduce args[1]!) (← Meta.reduce args[2]!)
  else if w.isAppOfArity ``LeanQbe.T.BlockLayout.OrigTerm.condJmp 4 then
    let args := w.getAppArgs
    return mkApp4 w.getAppFn args[0]!
      (← Meta.reduce args[1]!) (← Meta.reduce args[2]!) (← Meta.reduce args[3]!)
  else
    throwError "normOrigTerm: stuck at {← Meta.ppExpr w}"

private def normRawBlock (dirTy : Lean.Expr) (e : Lean.Expr) : MetaM Lean.Expr := do
  let w ← Meta.whnf e
  if !w.isAppOfArity ``LeanQbe.T.BlockLayout.RawBlock.mk 6 then
    throwError "normRawBlock: stuck at {← Meta.ppExpr w}"
  let args := w.getAppArgs
  let lbls ← normExprList (Lean.mkConst ``LeanQbe.T.Sym) args[2]! Meta.reduce
  let syn ← normOptSym args[3]!
  let body ← normExprList dirTy args[4]! Meta.whnf
  let term ← normOrigTerm args[5]!
  return mkApp6 w.getAppFn args[0]! args[1]! lbls syn body term

private def emitStagedParseBlocks (ns : Name) (b : CertBaseEnv)
    (cTy opsE defC rawCodeC : Lean.Expr) : CoreM (Lean.Expr × Name) := do
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listSymTy := mkApp (Lean.mkConst ``List [.zero]) symTy
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy
  let listBlkTy := mkApp (Lean.mkConst ``List [.zero]) rawBlkTy
  let mkProdTy (x y : Lean.Expr) := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) x y
  let mkPair (tx ty x y : Lean.Expr) :=
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tx ty x y
  let tailTy := mkProdTy listBlkTy b.listDirTy
  let midTy := mkProdTy b.listDirTy tailTy
  let stTy := mkProdTy listSymTy midTy
  let nilSym := mkApp (Lean.mkConst ``List.nil [.zero]) symTy
  let nilDir := mkApp (Lean.mkConst ``List.nil [.zero]) b.dirTy
  let nilBlk := mkApp (Lean.mkConst ``List.nil [.zero]) rawBlkTy
  let mkParseCall (ls bd ac ds : Lean.Expr) :=
    mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.parseBlocksAux)
      #[b.dirTy, cTy, opsE, defC, ls, bd, ac, ds]
  let mut curLsE := nilSym
  let mut curBodyE := nilDir
  let mut curAccE := nilBlk
  let mut curDirsE := rawCodeC
  let mut steps : Array (Lean.Expr × Lean.Expr) := #[]
  let mut idx : Nat := 0
  let mut done := false
  while !done do
    let chunkE := mkAppN (Lean.mkConst ``LeanQbe.T.parseBlocksChunk)
      #[b.dirTy, cTy, opsE, defC, mkNatLit 48, curLsE, curBodyE, curAccE, curDirsE]
    let (lsLit, bodyLit, accLit, remLit, isNil) ← Meta.MetaM.run' do
      let w ← Meta.whnf chunkE
      if !w.isAppOfArity ``Prod.mk 4 then
        throwError "emitStagedParseBlocks: outer Prod.mk stuck"
      let lsE := w.getAppArgs[2]!
      let r1 ← Meta.whnf w.getAppArgs[3]!
      if !r1.isAppOfArity ``Prod.mk 4 then
        throwError "emitStagedParseBlocks: inner Prod.mk 1 stuck"
      let bodyE := r1.getAppArgs[2]!
      let r2 ← Meta.whnf r1.getAppArgs[3]!
      if !r2.isAppOfArity ``Prod.mk 4 then
        throwError "emitStagedParseBlocks: inner Prod.mk 2 stuck"
      let accE := r2.getAppArgs[2]!
      let remE := r2.getAppArgs[3]!
      let lsL ← normExprList symTy lsE Meta.reduce
      let bodyL ← normExprList b.dirTy bodyE Meta.whnf
      let accL ← normExprList rawBlkTy accE (normRawBlock b.dirTy)
      let remL ← normExprList b.dirTy remE Meta.whnf
      return (lsL, bodyL, accL, remL, remL.isAppOfArity ``List.nil 1)
    let pfx := ns ++ Name.mkSimple s!"pbc{idx}"
    let lsC := Lean.mkConst (← addPrivDef (pfx ++ `ls) listSymTy lsLit)
    let bodyC := Lean.mkConst (← addPrivDef (pfx ++ `bd) b.listDirTy bodyLit)
    let accC := Lean.mkConst (← addPrivDef (pfx ++ `ac) listBlkTy accLit)
    let remC ←
      if isNil then pure nilDir else Lean.mkConst <$> addPrivDef (pfx ++ `rm) b.listDirTy remLit
    let stVal := mkPair listSymTy midTy lsC
      (mkPair b.listDirTy tailTy bodyC (mkPair listBlkTy b.listDirTy accC remC))
    let hStep ← addPrivEq (pfx ++ `h) stTy chunkE stVal
    let stepPf := mkAppN (Lean.mkConst `LeanQbe.T.parseBlocksAux_of_chunk)
      #[b.dirTy, cTy, opsE, defC, mkNatLit 48, curLsE, curBodyE, curAccE, curDirsE,
        lsC, bodyC, accC, remC, Lean.mkConst hStep]
    steps := steps.push (mkParseCall curLsE curBodyE curAccE curDirsE, stepPf)
    curLsE := lsC; curBodyE := bodyC; curAccE := accC; curDirsE := remC
    idx := idx + 1; done := isNil
  let rbTailE := mkParseCall curLsE curBodyE curAccE nilDir
  let rbLit ← Meta.MetaM.run' <| normExprList rawBlkTy rbTailE (normRawBlock b.dirTy)
  let rbC := Lean.mkConst (← addPrivDef (ns ++ `s_rb) listBlkTy rbLit)
  let hTail ← addPrivEq (ns ++ `h_rbtail) listBlkTy rbTailE rbC
  let mut curTarget := rbTailE
  let mut curPf := Lean.mkConst hTail
  for revIdx in [:steps.size] do
    let (lhsE, stepPf) := steps[steps.size - 1 - revIdx]!
    curPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) listBlkTy lhsE curTarget rbC stepPf curPf
    curTarget := lhsE
  let hRb ← addPrivThm (ns ++ `h_rb)
    (mkApp3 (Lean.mkConst ``Eq [.one]) listBlkTy (mkParseCall nilSym nilDir nilBlk rawCodeC) rbC)
    curPf
  return (rbC, hRb)

private def emitStagedPostPair (fnNs : Name) (b : CertBaseEnv)
    (rawCodeC codeE : Lean.Expr) (sd : EvalStagedPassData) : CoreM Name := do
  let fallback := fun () => addPrivEq (fnNs ++ `h_lowp) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) codeE
  let some st := sd.layout? | return ← fallback ()
  if !sd.rawCodeLit.isAppOfArity ``List.cons 3 then return ← fallback ()
  let some detected ← Meta.MetaM.run' (detectLayoutPostPair b.isaE b.dirTy)
    | return ← fallback ()
  let cTy := detected.cTy
  let opsE := detected.opsE
  let ns := fnNs ++ `post
  let rawArgs := sd.rawCodeLit.getAppArgs
  let d0Lit := rawArgs[1]!
  let restLit := rawArgs[2]!
  let fnLit := Lean.toExpr st.fnSym
  let boolTy := Lean.mkConst ``Bool
  let natTy := Lean.mkConst ``Nat
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listSymTy := mkApp (Lean.mkConst ``List [.zero]) symTy
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy
  let listBlkTy := mkApp (Lean.mkConst ``List [.zero]) rawBlkTy
  let arrBlkTy := mkApp (Lean.mkConst ``Array [.zero]) rawBlkTy
  let rawLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) b.dirTy rawCodeC
  let bigBoundE ← Meta.MetaM.run' <| mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]
  let ge2_30E := mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
    rawLenE bigBoundE
  let hLen ← addPrivEq (ns ++ `h_len) boolTy
    (mkApp2 (Lean.mkConst ``decide) ge2_30E (mkApp2 (Lean.mkConst ``Nat.decLe) bigBoundE rawLenE))
    (Lean.mkConst ``Bool.false)
  let hHead := mkApp2 (Lean.mkConst ``Eq.refl [.one]) b.listDirTy rawCodeC
  let optSymTy := mkApp (Lean.mkConst ``Option [.zero]) symTy
  let lblOfE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.LayoutOps.labelOf?) b.dirTy cTy
  let hLbl ← addPrivEq (ns ++ `h_lbl) optSymTy (mkApp2 lblOfE opsE d0Lit)
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) symTy fnLit)
  let isRelE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.LayoutOps.isRelocatable) b.dirTy cTy
  let hRel ← addPrivEq (ns ++ `h_rel) boolTy
    (mkApp3 (Lean.mkConst ``List.all [.zero]) b.dirTy rawCodeC (mkApp isRelE opsE))
    (Lean.mkConst ``Bool.true)
  let defC := Lean.mkConst (← addPrivDef (ns ++ `s_def) listSymTy st.definedLit)
  let hDef ← addPrivEq (ns ++ `h_def) listSymTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.collectLabels) b.dirTy cTy opsE rawCodeC) defC
  let hNd ← addPrivEq (ns ++ `h_nd) boolTy
    (mkApp (Lean.mkConst ``LeanQbe.T.BlockLayout.symsNodup) defC) (Lean.mkConst ``Bool.true)
  let (rbC, hRb) ← emitStagedParseBlocks ns b cTy opsE defC rawCodeC
  let rbLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) rawBlkTy rbC
  let rbLe2E := mkApp4 (Lean.mkConst ``LE.le [.zero]) natTy (Lean.mkConst ``instLENat)
    rbLenE (mkNatLit 2)
  let hRbLen ← addPrivEq (ns ++ `h_rblen) boolTy
    (mkApp2 (Lean.mkConst ``decide) rbLe2E (mkApp2 (Lean.mkConst ``Nat.decLe) rbLenE (mkNatLit 2)))
    (Lean.mkConst ``Bool.false)
  let baseE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.freshLabelBase) fnLit defC
  let blVal := mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.assignSynLabels)
    #[b.dirTy, cTy, fnLit, baseE, mkNatLit 0, rbC]
  let blLit ← Meta.MetaM.run' <| normExprList rawBlkTy blVal (normRawBlock b.dirTy)
  let blC := Lean.mkConst (← addPrivDef (ns ++ `s_bl) listBlkTy blLit)
  let hBl ← addPrivEq (ns ++ `h_bl) listBlkTy blVal blC
  let hSf ← addPrivEq (ns ++ `h_sf) boolTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.synLabelsFresh) b.dirTy cTy defC blC)
    (Lean.mkConst ``Bool.true)
  let bsVal := mkApp2 (Lean.mkConst ``Array.mk [.zero]) rawBlkTy blC
  let bsC := Lean.mkConst (← addPrivDef (ns ++ `s_bs) arrBlkTy bsVal)
  let hTv ← addPrivEq (ns ++ `h_tv) boolTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.blocksTermsValid) b.dirTy cTy bsC)
    (Lean.mkConst ``Bool.true)
  let (ordC, flipC, hOrd) ← emitStagedPlanOrder ns b cTy opsE bsC st
  let hChk ← addPrivEq (ns ++ `h_chk) boolTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.checkPerm) b.dirTy cTy opsE bsC ordC)
    (Lean.mkConst ``Bool.true)
  let (laidC, wrapPf?) ← match detected.wrapFn? with
    | none => pure (codeE, none)
    | some wrapE =>
      let laidC := Lean.mkConst (← addPrivDef (ns ++ `s_laid) b.listDirTy st.laidOutLit)
      let hWrap ← addPrivEq (ns ++ `h_wrap) b.listDirTy (mkApp wrapE laidC) codeE
      pure (laidC, some (wrapE, hWrap))
  let hEmit ← addPrivEq (ns ++ `h_emit) b.listDirTy
    (mkApp6 (Lean.mkConst ``LeanQbe.T.BlockLayout.emitPerm) b.dirTy cTy opsE bsC ordC flipC)
    laidC
  let hLayoutTy := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) b.dirTy cTy opsE rawCodeC) laidC
  let hLayoutPf := mkAppN (Lean.mkConst `LeanQbe.T.layoutDirs_staged)
    #[b.dirTy, cTy, opsE, rawCodeC, d0Lit, restLit, fnLit, defC, rbC, blC, bsC, ordC, flipC,
      laidC, Lean.mkConst hLen, hHead, Lean.mkConst hLbl, Lean.mkConst hRel, Lean.mkConst hDef,
      Lean.mkConst hNd, Lean.mkConst hRb, Lean.mkConst hRbLen, Lean.mkConst hBl,
      Lean.mkConst hSf, mkApp2 (Lean.mkConst ``Eq.refl [.one]) arrBlkTy bsC,
      Lean.mkConst hTv, Lean.mkConst hOrd, Lean.mkConst hChk, Lean.mkConst hEmit]
  let hLayout ← addPrivThm (ns ++ `h_layout) hLayoutTy hLayoutPf
  let ldE := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) b.dirTy cTy opsE rawCodeC
  let midE := match wrapPf? with
    | none => ldE
    | some (wrapE, _) => mkApp wrapE ldE
  let listFnTy := Lean.mkForall `xs .default b.listDirTy b.listDirTy
  let midFnE := Lean.mkLambda `xs .default b.listDirTy <|
    let core := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs)
      b.dirTy cTy opsE (Lean.mkBVar 0)
    match wrapPf? with
    | none => core
    | some (wrapE, _) => mkApp wrapE core
  let postFnE := mkApp (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE
  let hPostFn ← addPrivThm (ns ++ `h_pw)
    (mkApp3 (Lean.mkConst ``Eq [.one]) listFnTy postFnE midFnE)
    (mkApp2 (Lean.mkConst ``Eq.refl [.one]) listFnTy midFnE)
  let hPostWrap := mkApp6 (Lean.mkConst ``congrFun [.one, .one]) b.listDirTy
    (Lean.mkLambda `xs .default b.listDirTy b.listDirTy) postFnE midFnE
    (Lean.mkConst hPostFn) rawCodeC
  let tailPf := match wrapPf? with
    | none => Lean.mkConst hLayout
    | some (wrapE, hWrap) =>
      let argPf := mkApp6 (Lean.mkConst ``congrArg [.one, .one])
        b.listDirTy b.listDirTy ldE laidC wrapE (Lean.mkConst hLayout)
      mkApp6 (Lean.mkConst ``Eq.trans [.one]) b.listDirTy
        (mkApp wrapE ldE) (mkApp wrapE laidC) codeE argPf (Lean.mkConst hWrap)
  let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) codeE
  let fullPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) midE codeE
    hPostWrap tailPf
  addPrivThm (fnNs ++ `h_lowp) fullTy fullPf

private def emitStagedFnStep (fnNs : Name) (b : CertBaseEnv)
    (extE flatFnE codeE : Lean.Expr) (sd : EvalStagedPassData) :
    CoreM StagedFnStepOut := do
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let f0Nm ← addPrivDef (fnNs ++ `s_f0) flatTy flatFnE
  let f0C := Lean.mkConst f0Nm
  let hWf ← addPrivEq (fnNs ++ `h_wf) boolTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
  let (efC, hEf, e1Nm) ← Lean.Core.withCurrHeartbeats <| emitEarlyThms fnNs f0C sd
  let hSupp ← addPrivEq (fnNs ++ `h_supp) boolTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlatFn.supportsSource) b.ltE efC)
    (Lean.mkConst ``Bool.true)
  let h0Nm ← addPrivDef (fnNs ++ `s_h0)
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) b.isaE) sd.hintLit
  let h0C := Lean.mkConst h0Nm
  let (mfC, hMf) ← Lean.Core.withCurrHeartbeats <| emitMidThms fnNs b.isaE b.ltE efC h0C e1Nm sd
  let extTy := Lean.mkConst ``LeanQbe.T.Rega.Ext
  let extNm ← addPrivDef (fnNs ++ `s_ext) extTy sd.extCtorLit
  let extC := Lean.mkConst extNm
  let hExt ← addPrivEq (fnNs ++ `h_ext) extTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) mfC)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) mfC)) extC
  let rawCodeC ← Lean.mkConst <$> addPrivDef (fnNs ++ `s_raw) b.listDirTy sd.rawCodeLit
  let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero])
    (Lean.mkConst ``String) b.listDirTy
  let okRawE :=
    mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) b.listDirTy rawCodeC
  let okCodeE :=
    mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) b.listDirTy codeE
  let hLow0 ← Lean.Core.withCurrHeartbeats <| addPrivEq (fnNs ++ `h_low0) excCodeTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.lowerFlatFn) b.isaE h0C extC mfC) okRawE
  let hLowP ← Lean.Core.withCurrHeartbeats <| emitStagedPostPair fnNs b rawCodeC codeE sd
  let lowPf := mkAppN (Lean.mkConst `LeanQbe.T.lowerFlatFnPost_eq)
    #[b.isaE, h0C, extC, mfC, rawCodeC, codeE, Lean.mkConst hLow0, Lean.mkConst hLowP]
  let lowTy := mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.lowerFlatFnPost) b.isaE h0C extC mfC) okCodeE
  let hLow ← addPrivThm (fnNs ++ `h_low) lowTy lowPf
  let optNatTy := mkApp (Lean.mkConst ``Option [.zero]) tys.natTy
  let hBnd ← Lean.Core.withCurrHeartbeats <| addPrivEq (fnNs ++ `h_bnd) optNatTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
      #[b.isaE, b.raE, b.exitsE, b.nXE, extE, h0C, extC])
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) tys.natTy (mkNatLit sd.bndNat))
  return {
    f0C, efC, mfC, h0C, extC, codeE, bndNat := sd.bndNat,
    hWf, hEf, hSupp, hMf, hExt, hLow, hBnd
  }

private def mkNextExtExpr (mfC extE : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  let listTyTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)
  let sigPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listTyTy listTyTy
  let sigPair := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listTyTy listTyTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) mfC)
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) mfC)
  let sigE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy sigPairTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) mfC) sigPair
  let entryE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
    sigE (mkNatLit bndNat)
  mkApp3 (Lean.mkConst ``List.cons [.zero]) tys.sigEntryNatTy entryE extE

private def mkSingleFlatPf (b : CertBaseEnv) (extE : Lean.Expr) (st : StagedFnStepOut) :
    Lean.Expr :=
  mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat_single)
    #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
      st.f0C, st.efC, st.mfC, st.h0C, st.extC, st.codeE, mkNatLit st.bndNat,
      Lean.mkConst st.hWf, Lean.mkConst st.hEf, Lean.mkConst st.hSupp, Lean.mkConst st.hMf,
      Lean.mkConst st.hExt, Lean.mkConst st.hLow, Lean.mkConst st.hBnd]

private def mkBoundEntryExpr (f0C : Lean.Expr) (bndNat : Nat) : Lean.Expr :=
  let tys := mkCertTypes
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
    (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) (mkNatLit bndNat)

/-- Emit staged per-pass `compileModuleFlat` theorems (for a 1-fn or multi-fn chunk),
deriving `ac.cmNm` and `ac.metaNm` with zero `private def` leaks in any public theorem type. -/
def emitStagedChunkThms (chunkNs : Name) (b : CertBaseEnv) (ac : AcycChunkNames)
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
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let hintTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) b.isaE
  let boolTy := Lean.mkConst ``Bool
  let okPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) b.listDirTy tys.listBoundsTy
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let cmFlatLhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst flatNm, Lean.mkConst ac.hintsNm]
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy
      (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm))
  let cmFlatPubTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmFlatLhs cmRhs
  if k == 1 then
    Lean.Core.withCurrHeartbeats do
      let sd ← match evalFn fnIdx0 chunkExt chunkFlats[0]! with
        | .ok v => pure v | .error e => throwError "{e}"
      let st ← emitStagedFnStep chunkNs b (Lean.mkConst ac.extNm) chunkFlatEs[0]!
        (Lean.mkConst ac.codeNm) sd
      addCertThm cmFlatNm cmFlatPubTy (mkSingleFlatPf b (Lean.mkConst ac.extNm) st)
  else
    let mut curExtList := chunkExt
    let mut curExtE := Lean.mkConst ac.extNm
    let mut steps : Array StagedFnStepOut := #[]
    let mut stepExtEs : Array Lean.Expr := #[]
    for j in [:k] do
      let (sd, st) ← Lean.Core.withCurrHeartbeats do
        let sd ← match evalFn (fnIdx0 + j) curExtList chunkFlats[j]! with
          | .ok v => pure v | .error e => throwError "{e}"
        let fnNs := chunkNs ++ Name.mkSimple s!"f{j}"
        let sCodeNm ← addPrivDef (fnNs ++ `s_code) b.listDirTy sd.codeLit
        let st ← emitStagedFnStep fnNs b curExtE chunkFlatEs[j]! (Lean.mkConst sCodeNm) sd
        pure (sd, st)
      stepExtEs := stepExtEs.push curExtE
      steps := steps.push st
      curExtList := (sd.sig, sd.bndNat) :: curExtList
      curExtE := mkNextExtExpr st.mfC curExtE st.bndNat
    let lastIdx := k - 1
    let stLast := steps[lastIdx]!
    let extLast := stepExtEs[lastIdx]!
    let mut tailFlatE := mkExprList .zero flatTy [stLast.f0C]
    let mut tailHintsE := mkExprList .zero hintTy [stLast.h0C]
    let mut tailCodeE := stLast.codeE
    let mut tailBoundsE := mkExprList .zero tys.symNatTy
      [mkBoundEntryExpr stLast.f0C stLast.bndNat]
    let tailTyOf (extE fE hE cE bE : Lean.Expr) : Lean.Expr :=
      let lhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat)
        #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE, fE, hE]
      let rhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy cE bE)
      mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy lhs rhs
    let mut tailThmNm ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{lastIdx}")
      (tailTyOf extLast tailFlatE tailHintsE tailCodeE tailBoundsE)
      (mkSingleFlatPf b extLast stLast)
    for revIdx in [1:k] do
      let j := k - 1 - revIdx
      let st := steps[j]!
      let extE := stepExtEs[j]!
      let pf := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat_cons)
        #[b.isaE, b.ltE, b.raE, extE, b.exitsE, b.nXE,
          st.f0C, st.efC, st.mfC, tailFlatE, st.h0C, tailHintsE,
          st.extC, st.codeE, mkNatLit st.bndNat, tailCodeE, tailBoundsE,
          Lean.mkConst st.hWf, Lean.mkConst st.hEf, Lean.mkConst st.hSupp, Lean.mkConst st.hMf,
          Lean.mkConst st.hExt, Lean.mkConst st.hLow, Lean.mkConst st.hBnd,
          Lean.mkConst tailThmNm]
      tailFlatE := mkApp3 (Lean.mkConst ``List.cons [.zero]) flatTy st.f0C tailFlatE
      tailHintsE := mkApp3 (Lean.mkConst ``List.cons [.zero]) hintTy st.h0C tailHintsE
      tailCodeE := mkApp3 (Lean.mkConst ``List.append [.zero]) b.dirTy st.codeE tailCodeE
      tailBoundsE := mkApp3 (Lean.mkConst ``List.cons [.zero]) tys.symNatTy
        (mkBoundEntryExpr st.f0C st.bndNat) tailBoundsE
      if j == 0 then
        addCertThm cmFlatNm cmFlatPubTy pf
      else
        tailThmNm ← addPrivThm (chunkNs ++ Name.mkSimple s!"cm_tail_{j}")
          (tailTyOf extE tailFlatE tailHintsE tailCodeE tailBoundsE) pf
  let sliceEqPf := if ac.isLast then
    mkAppN (Lean.mkConst `LeanQbe.T.map_drop_eq [.zero, .one])
      #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx]
  else
    mkAppN (Lean.mkConst `LeanQbe.T.map_slice_eq [.zero, .one])
      #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
        Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx, mkNatLit ac.fnCount]
  let cmLhs := mkAppN (Lean.mkConst ``LeanQbe.T.compileModule)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm]
  let cmTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmLhs cmRhs
  let cmVal := mkAppN (Lean.mkConst `LeanQbe.T.compileModule_of_flat_eq)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst flatNm, Lean.mkConst ac.hintsNm,
      Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, sliceEqPf, Lean.mkConst cmFlatNm]
  addCertThm ac.cmNm cmTy cmVal
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
    tys.fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) (Lean.mkConst ac.fnsNm)
  let metaLhs := mkAppN (Lean.mkConst `LeanQbe.T.checkCompileLit)
    #[b.dirTy, b.labelE, b.progSmallE, Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm,
      fnNamesE, b.exitsE, b.maxBE]
  addKernelEqThm ac.metaNm boolTy metaLhs (Lean.mkConst ``Bool.true) .zero

/-- Emit a staged single-function `SegChunks` certificate using per-pass `TFlat` kernel
equalities (`emitStagedChunkThms`). -/
def emitStagedSegChunks (segNm auxNs : Name) (b : CertBaseEnv)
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
  let chunkTy := mkAppN (Lean.mkConst `LeanQbe.T.CompiledChunk)
    #[b.targE, b.ltE, b.exitsE, b.nXE]
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy [chunkEntry]) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppN (Lean.mkConst `LeanQbe.T.chunksFns)
    #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let fnsEqProof := mkApp3 (Lean.mkConst `LeanQbe.T.slice_last_eq [1])
    tys.fnTy runFnsE (mkNatLit 0)
  let maxBProof := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_cons)
    #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE, chunkEntry,
      mkApp (Lean.mkConst ``List.nil [1]) chunkTy, mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE,
      mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_nil)
        #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]]
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound)
      #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM do
    addCertThm maxBLeNm maxBLeProp maxBProof
    let segTy := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let segVal := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks.mk)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE,
        runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm]
    addCertDef segNm segTy segVal b.compileCert

end

end LeanQbe.T
