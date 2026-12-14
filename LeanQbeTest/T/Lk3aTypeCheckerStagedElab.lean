/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.MainCertSccElab
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.MainCertInlineMeta
meta import Lean
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertFlat
meta import LeanQbe.T.MainCertSccElab
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# ISA-Free Staged `earlyOptFlat` & `pathCondOptFlat` Helpers (`Lk3aTypeCheckerStagedElab`)

Strictly architecture-free (`0` X64/`Amd64`, `0` Arm64/`AArch64` imports) elaborator helper module
providing shared staged single-function compilation theorems, balanced 12-shard assignment
(`tcShardOf`), fine-grained per-pass `earlyOptFlat` staging, and per-round `pathCondOptFlat`
staging so the heaviest merged `c0++1` `TypeChecker` functions verify within bounded memory and
wall-clock time on both SysV x86-64 and AAPCS64 AArch64.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerStagedElab

open LeanQbe.T

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3aTypeCheckerStagedElab"
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3aTypeCheckerStagedElab"

public section

/-- Balanced 12-shard assignment (`S0..S11`) isolating the 4 heaviest cyclic `TypeChecker`
functions (`fi ∈ {44, 62, 90, 92}`) into solo shards `S8..S11` and balancing `S0..S7`. -/
@[expose] def tcShardOf (fi : Nat) : Nat :=
  if fi == 44 then 8
  else if fi == 62 then 9
  else if fi == 90 then 10
  else if fi == 92 then 11
  else if fi == 68 then 6
  else fi % 8

theorem tcCompileAcycSingle
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f ef mf : TFlatFn} {h : I.Hints} {ext : Rega.Ext}
    {rawCode code : List I.Directive} {b : Nat}
    (hwf : f.wfCheck = true)
    (hef : earlyOptFlat f = ef)
    (hsupp : ef.supportsSourceTables lt = true)
    (hmf : midStageFlatWithTables lt h.crossData ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hftbls : TFlat.tables mf.body = [])
    (hlow : Rega.lowerFlatFnTables I h ext mf [] = .ok rawCode)
    (hbnd : checkAndBoundExtTables I raBytes exits nX extCallees h ext [] = some b)
    (hpost : I.postPair rawCode = code) :
    compileModuleFlatTablesAux I lt raBytes extCallees exits nX [] [f] [h] =
      .ok (code, [(f.name, b)]) := by
  dsimp only [compileModuleFlatTablesAux]
  rw [hwf]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hef, hsupp]; simp only [↓reduceIte]
  rw [hmf, hext, hftbls]; simp only [checkTablesIn, List.all_nil, ↓reduceIte]
  rw [hlow, hbnd]; simp only [hpost, List.append_nil]

@[expose] def tcDummyHltFn (nm : Sym) : Fn :=
  ⟨nm, [], [], fun _ _ _ => .hlt⟩

theorem tcCompileBudgetSingle
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat}
    {bf : FlatBudgetFn} {ef mf : TFlatFn} {h : I.Hints} {ext : Rega.Ext}
    {rawCode code : List I.Directive}
    (hwf : bf.toFlat.wfCheck = true)
    (hef : earlyOptFlat bf.toFlat = ef)
    (hsupp : ef.supportsSourceTables lt = true)
    (hmf : midStageFlatTables lt ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hftbls : TFlat.tables mf.body = [])
    (hlow : Rega.lowerFlatFnTables I h ext mf [] = .ok rawCode)
    (hbnd : checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h ext []
      ⟨tcDummyHltFn bf.toFlat.name, bf.maxFrame, bf.minEntry⟩ = true)
    (hpost : I.postPair rawCode = code) :
    compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs extCallees exits nX [] [bf] [h] =
      .ok code := by
  dsimp only [compileModuleBudgetRecTablesAuxFlat, tcDummyHltFn] at hbnd ⊢
  rw [hwf]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hef, hsupp]; simp only [↓reduceIte]
  rw [hmf, hext, hftbls]; simp only [checkTablesIn, List.all_nil, ↓reduceIte]
  rw [hlow, hbnd]; simp only [hpost, List.append_nil]

theorem tcMidStageTablesEq {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5f t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlatTables lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (h5f : lateTailCleanFlat (lt.legalSig ef.as) t5c = t5f)
    (h5 : mergeRetsFlat t5f = t5) :
    midStageFlatTables lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlatTables, midStageFlatCoreTables, condThreadLateOptFlatWith,
    condThreadLateOptFlat, OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, lateTailCleanFlat, lateTailCleanFlatWith, OptFlatPathCond.pathCondOptFlatWith,
    OptConfig.o2] at h2a h3b h4a h4 h5c h5f
  dsimp only [pathCondOptFlat] at h5a
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
    tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
    else dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
  rw [h5c', h5f]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

theorem tcMidStageTablesEqClean {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5d t5e t5f t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlatTables lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (hgrp : hasAnyGroup t5c = true)
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = true)
    (h5d : OptFlatValue.foldFlat (lt.legalSig ef.as) (OptFlatLoop.licmPureFlat (lt.legalSig ef.as)
      (OptFlatMem.memLoadFlat (lt.legalSig ef.as)
        (OptFlatValue.gvnFlat (lt.legalSig ef.as) t5c))) = t5d)
    (h5e : pathCondOptFlat (lt.legalSig ef.as) t5d = t5e)
    (h5f : stagedDceO2 (lt.legalSig ef.as) (OptFlatValue.foldFlat (lt.legalSig ef.as) t5e) = t5f)
    (h5 : mergeRetsFlat t5f = t5) :
    midStageFlatTables lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlatTables, midStageFlatCoreTables, condThreadLateOptFlatWith,
    condThreadLateOptFlat, OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, stagedDceO2, OptConfig.o2] at h2a h3b h4a h4 h5c h5f
  dsimp only [pathCondOptFlat] at h5a h5e
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
    tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
    else dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
  rw [h5c']
  dsimp only [lateTailCleanFlatWithCfg, OptFlatPathCond.pathCondOptFlatWith]
  simp only [hg, hp, hgrp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.and_false,
    Bool.false_or, ↓reduceIte, h5d, h5e]
  rw [h5f]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

theorem tcMidStageWithTablesNil {lt : LegalTarget} {ef mf : TFlatFn}
    (hmf : midStageFlatTables lt ef = mf) :
    midStageFlatWithTables lt [] ef = mf :=
  hmf

theorem tcLateTailCleanMedEq {as rs : List Ty} {t5c t5d0 t5d t5f : TFlat rs}
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = false)
    (hd0 : OptFlatMem.memLoadFlat as (OptFlatValue.gvnFlat as t5c) = t5d0)
    (hd : OptFlatValue.foldFlat as
      (if hasAnyGroup t5c = true then OptFlatLoop.licmPureFlat as t5d0 else t5d0) = t5d)
    (hf : OptFlatCfg.dcePWithFlat true false 0 as t5d = t5f) :
    lateTailCleanFlat as t5c = t5f := by
  dsimp only [lateTailCleanFlat, lateTailCleanFlatWith, lateTailCleanFlatWithCfg, OptConfig.o2]
  simp only [hg, hp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.false_or, ↓reduceIte,
    hd0, ite_self]
  rw [hd]; exact hf

meta section

open Lean InlineMeta

private def tcAppF (fn : Name) (asArg rsArg x : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst fn) asArg rsArg x

def addTcPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  Core.withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

def addTcPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

def addTcPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

def addOrReuseTcDef (declNm : Name) (ty lit prevLit : Lean.Expr) (prevNm : Name) : CoreM Name :=
  if lit == prevLit then pure prevNm else addTcPrivDef declNm ty lit

private def tcSymBitsToExpr (w : Nat) : CondThreadOpt.SymBits w → Lean.Expr
  | .fkey k =>
    mkApp2 (Lean.mkConst ``CondThreadOpt.SymBits.fkey) (mkNatLit w) (argKToExpr (.bits w) k)
  | .ext kind m w' _ src =>
    let kindE := match kind with
      | .zext => Lean.mkConst ``CondThreadOpt.ExtKind.zext
      | .sext => Lean.mkConst ``CondThreadOpt.ExtKind.sext
    let hleE := mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit w')
      (mkApp2 (Lean.mkConst ``Eq.refl [.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    mkApp5 (Lean.mkConst ``CondThreadOpt.SymBits.ext) kindE
      (mkNatLit m) (mkNatLit w') hleE (argKToExpr (.bits m) src)

private def tcBoolFactToExpr : CondThreadOpt.BoolFact → Lean.Expr
  | .varEq id b => mkApp2 (Lean.mkConst ``CondThreadOpt.BoolFact.varEq) (mkNatLit id) (toExpr b)
  | .cmpBits o w l r =>
    mkApp4 (Lean.mkConst ``CondThreadOpt.BoolFact.cmpBits)
      (cmpOpToExpr o) (mkNatLit w) (tcSymBitsToExpr w l) (tcSymBitsToExpr w r)
  | .cmpBool o l r =>
    mkApp3 (Lean.mkConst ``CondThreadOpt.BoolFact.cmpBool)
      (cmpOpToExpr o) (argKToExpr .bool l) (argKToExpr .bool r)

private def tcBoolFactListToExpr (fs : List CondThreadOpt.BoolFact) : Lean.Expr :=
  mkListLit .zero (Lean.mkConst ``CondThreadOpt.BoolFact) (fs.map tcBoolFactToExpr)

mutual
private def tcCrossPlanToExpr : CondThreadOpt.CrossPlan → Lean.Expr
  | .leaf => Lean.mkConst ``CondThreadOpt.CrossPlan.leaf
  | .node1 k => mkApp (Lean.mkConst ``CondThreadOpt.CrossPlan.node1) (tcCrossPlanToExpr k)
  | .node2 t e =>
    mkApp2 (Lean.mkConst ``CondThreadOpt.CrossPlan.node2)
      (tcCrossPlanToExpr t) (tcCrossPlanToExpr e)
  | .jump tryInl => mkApp (Lean.mkConst ``CondThreadOpt.CrossPlan.jump) (toExpr tryInl)
  | .group bfs inls bs k =>
    let listBfTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``CondThreadOpt.BoolFact)
    let bfsE := mkListLit .zero listBfTy (bfs.map tcBoolFactListToExpr)
    let inlsE := mkListLit .zero (Lean.mkConst ``Bool) (inls.map toExpr)
    mkApp4 (Lean.mkConst ``CondThreadOpt.CrossPlan.group)
      bfsE inlsE (tcCrossPlanBToExpr bs) (tcCrossPlanToExpr k)

private def tcCrossPlanBToExpr : CondThreadOpt.CrossPlanB → Lean.Expr
  | .nil => Lean.mkConst ``CondThreadOpt.CrossPlanB.nil
  | .cons b bs =>
    mkApp2 (Lean.mkConst ``CondThreadOpt.CrossPlanB.cons)
      (tcCrossPlanToExpr b) (tcCrossPlanBToExpr bs)
end

/-- Sub-staged `earlyOptFlat` emitter splitting `stagedEarlyMid` (3) & `stagedEarlyZp` (2). -/
def emitTcEarlyOpt (pfx : Name) (f0C : Lean.Expr) (tf : TFlatFn) :
    CoreM (Lean.Expr × Name × TFlatFn) := do
  let flatTy := Lean.mkConst ``TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let as0E := listTyToExpr tf.as
  let rs0E := listTyToExpr tf.rs
  let tf0Ty := mkApp (Lean.mkConst ``TFlat) rs0E
  let e0a := OptFlatValue.gvnFlat tf.as (OptFlatValue.copyFlat tf.as
    (OptFlatValue.canonFlat tf.as (OptFlatValue.foldFlat tf.as tf.body)))
  let e0 := OptFlatValue.foldFlat tf.as (OptFlatValue.copyFlat tf.as e0a)
  let e1a0 := if hasAnyGroup e0 then OptFlatCfg.ifOptFlat false tf.as e0 else e0
  let e1a1 := simplifyGroupFastFlat tf.as e1a0
  let e1a := peelFastWithFlat 24 40 tf.as e1a1
  let e1c := if hasAnyGroup e1a then TFlat.zeroPeelWith stagedZpCfg24 e1a else e1a
  let e1b := OptFlatValue.foldFlat tf.as (OptFlatValue.copyFlat tf.as e1c)
  let e1 := dcePFlatCfg OptConfig.o2 tf.as e1b
  let e0aL := tflatToExpr tf.rs e0a; let e0L := tflatToExpr tf.rs e0
  let e1a0L := tflatToExpr tf.rs e1a0; let e1a1L := tflatToExpr tf.rs e1a1
  let e1aL := tflatToExpr tf.rs e1a; let e1cL := tflatToExpr tf.rs e1c
  let e1bL := tflatToExpr tf.rs e1b; let e1L := tflatToExpr tf.rs e1
  let e0aNm ← addTcPrivDef (pfx ++ `e0a) tf0Ty e0aL
  let e0Nm ← addOrReuseTcDef (pfx ++ `e0) tf0Ty e0L e0aL e0aNm
  let e1a0Nm ← addOrReuseTcDef (pfx ++ `e1a0) tf0Ty e1a0L e0L e0Nm
  let e1a1Nm ← addOrReuseTcDef (pfx ++ `e1a1) tf0Ty e1a1L e1a0L e1a0Nm
  let e1aNm ← addOrReuseTcDef (pfx ++ `e1a) tf0Ty e1aL e1a1L e1a1Nm
  let e1cNm ← addOrReuseTcDef (pfx ++ `e1c) tf0Ty e1cL e1aL e1aNm
  let e1bNm ← addOrReuseTcDef (pfx ++ `e1b) tf0Ty e1bL e1cL e1cNm
  let e1Nm ← addOrReuseTcDef (pfx ++ `e1) tf0Ty e1L e1bL e1bNm
  let e0aC := Lean.mkConst e0aNm; let e0C := Lean.mkConst e0Nm
  let e1a0C := Lean.mkConst e1a0Nm; let e1a1C := Lean.mkConst e1a1Nm
  let e1aC := Lean.mkConst e1aNm; let e1cC := Lean.mkConst e1cNm
  let e1bC := Lean.mkConst e1bNm; let e1C := Lean.mkConst e1Nm
  let hE0a ← addTcPrivEq (pfx ++ `he0a) tf0Ty
    (tcAppF ``OptFlatValue.gvnFlat as0E rs0E (tcAppF ``OptFlatValue.copyFlat as0E rs0E
      (tcAppF ``OptFlatValue.canonFlat as0E rs0E (tcAppF ``OptFlatValue.foldFlat as0E rs0E
        (mkApp (Lean.mkConst ``TFlatFn.body) f0C))))) e0aC
  let hE0b ← addTcPrivEq (pfx ++ `he0b) tf0Ty
    (tcAppF ``OptFlatValue.foldFlat as0E rs0E (tcAppF ``OptFlatValue.copyFlat as0E rs0E e0aC)) e0C
  let hE0Pf := mkAppN (Lean.mkConst ``earlyCore_eq_staged)
    #[as0E, rs0E, mkApp (Lean.mkConst ``TFlatFn.body) f0C, e0aC, e0C,
      Lean.mkConst hE0a, Lean.mkConst hE0b]
  let hg0E := mkApp2 (Lean.mkConst ``hasAnyGroup) rs0E e0C
  let if0E := mkApp5 (Lean.mkConst ``ite [.one]) tf0Ty
    (mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hg0E (Lean.mkConst ``Bool.true))
    (mkApp2 (Lean.mkConst ``instDecidableEqBool) hg0E (Lean.mkConst ``Bool.true))
    (mkApp4 (Lean.mkConst ``OptFlatCfg.ifOptFlat) (Lean.mkConst ``Bool.false) as0E rs0E e0C) e0C
  let hE1a0 ← addTcPrivEq (pfx ++ `he1a0) tf0Ty if0E e1a0C
  let hE1a1 ← addTcPrivEq (pfx ++ `he1a1) tf0Ty
    (tcAppF ``simplifyGroupFastFlat as0E rs0E e1a0C) e1a1C
  let hE1a2 ← addTcPrivEq (pfx ++ `he1a2) tf0Ty
    (mkApp5 (Lean.mkConst ``peelFastWithFlat) (mkNatLit 24) (mkNatLit 40) as0E rs0E e1a1C) e1aC
  let sgFn := mkApp2 (Lean.mkConst ``simplifyGroupFastFlat) as0E rs0E
  let pfSg := mkApp6 (Lean.mkConst ``Eq.trans [.one]) tf0Ty (mkApp sgFn if0E) (mkApp sgFn e1a0C)
    e1a1C (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) tf0Ty tf0Ty if0E e1a0C sgFn
      (Lean.mkConst hE1a0)) (Lean.mkConst hE1a1)
  let peelFn := mkApp4 (Lean.mkConst ``peelFastWithFlat) (mkNatLit 24) (mkNatLit 40) as0E rs0E
  let pfE1a := mkApp6 (Lean.mkConst ``Eq.trans [.one]) tf0Ty
    (mkApp peelFn (mkApp sgFn if0E)) (mkApp peelFn e1a1C) e1aC
    (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) tf0Ty tf0Ty
      (mkApp sgFn if0E) e1a1C peelFn pfSg) (Lean.mkConst hE1a2)
  let hE1a ← addTcPrivThm (pfx ++ `he1a)
    (mkApp3 (Lean.mkConst ``Eq [.one]) tf0Ty (tcAppF ``stagedEarlyMid as0E rs0E e0C) e1aC) pfE1a
  let hgaE := mkApp2 (Lean.mkConst ``hasAnyGroup) rs0E e1aC
  let zpIfE := mkApp5 (Lean.mkConst ``ite [.one]) tf0Ty
    (mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hgaE (Lean.mkConst ``Bool.true))
    (mkApp2 (Lean.mkConst ``instDecidableEqBool) hgaE (Lean.mkConst ``Bool.true))
    (mkApp3 (Lean.mkConst ``TFlat.zeroPeelWith) (Lean.mkConst ``stagedZpCfg24) rs0E e1aC) e1aC
  let hE1c ← addTcPrivEq (pfx ++ `he1c) tf0Ty zpIfE e1cC
  let hE1bs ← addTcPrivEq (pfx ++ `he1bs) tf0Ty
    (tcAppF ``OptFlatValue.foldFlat as0E rs0E (tcAppF ``OptFlatValue.copyFlat as0E rs0E e1cC)) e1bC
  let fcFn := Lean.mkLambda `x .default tf0Ty
    (tcAppF ``OptFlatValue.foldFlat as0E rs0E
      (tcAppF ``OptFlatValue.copyFlat as0E rs0E (Lean.mkBVar 0)))
  let pfE1b := mkApp6 (Lean.mkConst ``Eq.trans [.one]) tf0Ty
    (tcAppF ``OptFlatValue.foldFlat as0E rs0E (tcAppF ``OptFlatValue.copyFlat as0E rs0E zpIfE))
    (tcAppF ``OptFlatValue.foldFlat as0E rs0E (tcAppF ``OptFlatValue.copyFlat as0E rs0E e1cC)) e1bC
    (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) tf0Ty tf0Ty zpIfE e1cC fcFn (Lean.mkConst hE1c))
    (Lean.mkConst hE1bs)
  let hE1b ← addTcPrivThm (pfx ++ `he1b)
    (mkApp3 (Lean.mkConst ``Eq [.one]) tf0Ty (tcAppF ``stagedEarlyZp as0E rs0E e1aC) e1bC) pfE1b
  let hE1s ← addTcPrivEq (pfx ++ `he1s) tf0Ty
    (mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) as0E rs0E e1bC) e1C
  let hE1Pf := mkAppN (Lean.mkConst ``stagedEarlyTail_eq)
    #[as0E, rs0E, e0C, e1aC, e1bC, e1C, Lean.mkConst hE1a, Lean.mkConst hE1b, Lean.mkConst hE1s]
  let efC := Lean.mkConst (← addTcPrivDef (pfx ++ `ef) flatTy
    (mkApp4 (Lean.mkConst ``TFlatFn.mk) (toExpr tf.name) as0E rs0E e1C))
  let hEfPf := mkApp5 (Lean.mkConst ``earlyOptFlat_eq) f0C e0C e1C hE0Pf hE1Pf
  let hEfNm ← addTcPrivThm (pfx ++ `hef)
    (mkApp3 (Lean.mkConst ``Eq [.one]) flatTy (mkApp (Lean.mkConst ``earlyOptFlat) f0C) efC) hEfPf
  return (efC, hEfNm, ⟨tf.name, tf.as, tf.rs, e1⟩)

private def emitTcCrossOnce {lRs : List Ty} (subNs : Name)
    (lAs : List Ty) (lAsE lRsE tfMidTy tfC : Lean.Expr) (tfVal : TFlat lRs) :
    CoreM (Lean.Expr × Name × TFlat lRs) := do
  let cpTy := Lean.mkConst ``CondThreadOpt.CrossPlan
  let boolTy := Lean.mkConst ``Bool
  let p0 := stagedBuildCrossPlan lAs tfVal
  let p0C := Lean.mkConst (← addTcPrivDef (subNs ++ `p0) cpTy (tcCrossPlanToExpr p0))
  let hP0 ← addTcPrivEq (subNs ++ `hp0) cpTy (tcAppF ``stagedBuildCrossPlan lAsE lRsE tfC) p0C
  let mut curP := p0
  let mut pConsts : Array Lean.Expr := #[p0C]
  let mut vFalseNms : Array Name := #[]
  let mut prEqNms : Array Name := #[]
  let mut round := 0
  let mut finalValid := false
  while round < 12 do
    if stagedValidateCrossPlan lAs curP tfVal then
      finalValid := true
      break
    let nxtP := stagedPruneCrossPlan lAs curP tfVal
    let nxtC := Lean.mkConst (← addTcPrivDef (subNs ++ Name.mkSimple s!"pr{round}")
      cpTy (tcCrossPlanToExpr nxtP))
    let hVf ← addTcPrivEq (subNs ++ Name.mkSimple s!"hvf{round}") boolTy
      (mkApp4 (Lean.mkConst ``stagedValidateCrossPlan) lAsE lRsE pConsts[round]! tfC)
      (Lean.mkConst ``Bool.false)
    let hPr ← addTcPrivEq (subNs ++ Name.mkSimple s!"hpr{round}") cpTy
      (mkApp4 (Lean.mkConst ``stagedPruneCrossPlan) lAsE lRsE pConsts[round]! tfC) nxtC
    pConsts := pConsts.push nxtC
    vFalseNms := vFalseNms.push hVf
    prEqNms := prEqNms.push hPr
    curP := nxtP
    round := round + 1
  if round == 12 then
    finalValid := stagedValidateCrossPlan lAs curP tfVal
  let k := vFalseNms.size
  let pFinalC := pConsts[k]!
  let hValFinal ← addTcPrivEq (subNs ++ `hval) boolTy
    (mkApp4 (Lean.mkConst ``stagedValidateCrossPlan) lAsE lRsE pFinalC tfC)
    (Lean.mkConst (if finalValid then ``Bool.true else ``Bool.false))
  let mut refPf : Lean.Expr :=
    if k < 12 then
      mkAppN (Lean.mkConst ``refineCrossPlan_of_valid)
        #[lAsE, lRsE, tfC, mkNatLit (11 - k), pFinalC, Lean.mkConst hValFinal]
    else
      mkApp2 (Lean.mkConst ``Eq.refl [.one]) cpTy pFinalC
  for revIdx in [:k] do
    let i := k - 1 - revIdx
    refPf := mkAppN (Lean.mkConst ``refineCrossPlan_step)
      #[lAsE, lRsE, tfC, mkNatLit (11 - i), pConsts[i]!, pConsts[i + 1]!, pFinalC,
        Lean.mkConst vFalseNms[i]!, Lean.mkConst prEqNms[i]!, refPf]
  let planPf := mkAppN (Lean.mkConst ``planCrossOpt_eq)
    #[lAsE, lRsE, tfC, p0C, pFinalC, Lean.mkConst hP0, refPf]
  let hPlanNm ← addTcPrivThm (subNs ++ `hplan)
    (mkApp3 (Lean.mkConst ``Eq [.one]) cpTy (tcAppF ``CondThreadOpt.planCrossOpt lAsE lRsE tfC)
      pFinalC) planPf
  let (outC, cwpPf, outVal) ← if finalValid then
    let ov := stagedRewriteCrossPlan lAs curP tfVal
    let oc := Lean.mkConst (← addTcPrivDef (subNs ++ `out) tfMidTy (tflatToExpr lRs ov))
    let hRw ← addTcPrivEq (subNs ++ `hrw) tfMidTy
      (mkApp4 (Lean.mkConst ``stagedRewriteCrossPlan) lAsE lRsE pFinalC tfC) oc
    pure (oc, mkAppN (Lean.mkConst ``crossWithPlanFlat_eq_true)
      #[lAsE, lRsE, pFinalC, tfC, oc, Lean.mkConst hValFinal, Lean.mkConst hRw], ov)
  else
    pure (tfC, mkAppN (Lean.mkConst ``crossWithPlanFlat_eq_false)
      #[lAsE, lRsE, pFinalC, tfC, Lean.mkConst hValFinal], tfVal)
  let oncePf := mkAppN (Lean.mkConst ``crossOptOnceFlat_eq)
    #[lAsE, lRsE, tfC, outC, pFinalC, Lean.mkConst hPlanNm, cwpPf]
  let hOnceNm ← addTcPrivThm (subNs ++ `honce)
    (mkApp3 (Lean.mkConst ``Eq [.one]) tfMidTy (tcAppF ``OptFlatPathCond.crossOptOnceFlat
      lAsE lRsE tfC) outC) oncePf
  return (outC, hOnceNm, outVal)

/-- Per-round staged `pathCondOptFlat` emitter using direct `stagedBuildCrossPlan` proofs. -/
def emitTcPathCondTree {lRs : List Ty} (subNs : Name)
    (lAs : List Ty) (lAsE lRsE tfMidTy tfC : Lean.Expr) (tfVal : TFlat lRs) :
    CoreM (Lean.Expr × Name × TFlat lRs) := do
  let boolTy := Lean.mkConst ``Bool
  let hgLhs := mkApp2 (Lean.mkConst ``CondThreadOpt.tflatHasGroup) lRsE tfC
  if CondThreadOpt.tflatHasGroup tfVal then
    let hHg ← addTcPrivEq (subNs ++ `hhg) boolTy hgLhs (Lean.mkConst ``Bool.true)
    let (midC, h1Nm, midVal) ← emitTcCrossOnce (subNs ++ `sw1) lAs lAsE lRsE tfMidTy tfC tfVal
    let (outC, h2Nm, outVal) ←
      emitTcCrossOnce (subNs ++ `sw2) lAs lAsE lRsE tfMidTy midC midVal
    let pf := mkAppN (Lean.mkConst ``pathCondOptFlat_eq_group)
      #[lAsE, lRsE, tfC, midC, outC, Lean.mkConst hHg, Lean.mkConst h1Nm, Lean.mkConst h2Nm]
    let hPcNm ← addTcPrivThm (subNs ++ `hpc)
      (mkApp3 (Lean.mkConst ``Eq [.one]) tfMidTy (tcAppF ``pathCondOptFlat lAsE lRsE tfC) outC) pf
    return (outC, hPcNm, outVal)
  else
    let outVal := OptFlatPathCond.pathCondCoreFlat lAs tfVal
    let outC := Lean.mkConst (← addTcPrivDef (subNs ++ `out) tfMidTy (tflatToExpr lRs outVal))
    let hHg ← addTcPrivEq (subNs ++ `hhg) boolTy hgLhs (Lean.mkConst ``Bool.false)
    let hCore ← addTcPrivEq (subNs ++ `hcore) tfMidTy
      (tcAppF ``OptFlatPathCond.pathCondCoreFlat lAsE lRsE tfC) outC
    let pf := mkAppN (Lean.mkConst ``pathCondOptFlat_eq_leaf)
      #[lAsE, lRsE, tfC, outC, Lean.mkConst hHg, Lean.mkConst hCore]
    let hPcNm ← addTcPrivThm (subNs ++ `hpc)
      (mkApp3 (Lean.mkConst ``Eq [.one]) tfMidTy (tcAppF ``pathCondOptFlat lAsE lRsE tfC) outC) pf
    return (outC, hPcNm, outVal)

end

end

end LeanQbeTest.T.Lk3aTypeCheckerStagedElab
