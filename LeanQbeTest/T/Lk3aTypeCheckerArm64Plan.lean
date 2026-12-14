/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertSccElab
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public meta import Lean
public meta import LeanQbe.T.FlatLemmas
public meta import LeanQbe.T.Spill
public meta import LeanQbe.T.MainLinkSccAuto
public meta import LeanQbe.T.MainCertScc
public meta import LeanQbe.T.MainCertSccElab
public meta import LeanQbe.T.MainCertInlineMeta
public meta import LeanQbe.T.Arm64.Targ
public meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 Tarjan SCC Plan & Materialized `TFlatFn`s (`Lk3aTypeCheckerArm64Plan`)

Strictly AArch64 isolated plan module (`0` Amd64/`Kraken.X64` imports, `<= std3`, `0` `sorry`):
condenses all `137` C++0/`c0++1` `TypeChecker` functions of `lkTcEngineSccMod` via `Scc.sccOrder` +
`MainLinkSccAuto.{classifyScc, tightExtMinEntry}` (`81` acyclic singletons + `1` `56`-fn cyclic
`whnf ↔ recursor ↔ infer ↔ defeq` SCC), lowers all `137` functions in parallel via `MainFlat`
against `lkTcArm64Isa` (`{ armIsa with postPair? := none }`, keeping `armTarget.{Defined,FnSpec}`
definitionally identical while eliminating `BlockLayout`/`pairDirs` kernel reduction overhead), and
emits the materialized first-order `TFlatFn` + `BudgetModule` + per-function `(lhs, rhs)` goals
proved in parallel by shards `Lk3aTypeCheckerArm64S0..S11` and linked by `Lk3aTypeCheckerArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3aTypeCheckerArm64Plan"

public section

/-- Direct AAPCS64 AArch64 `Isa` identical to `armIsa` except `postPair? := none` (zero-cost
`postPair = id` while keeping `Defined`, `FnSpec`, `mach`, `Directive`, and `Hints` definitionally
equal to `armTarget`). -/
@[expose, reducible] def lkTcArm64Isa : Isa :=
  { armIsa with postPair? := none }

/-- Direct AAPCS64 AArch64 `Target` over `lkTcArm64Isa` (`Defined` and `FnSpec` are definitionally
equal to `armTarget`). -/
@[expose, reducible] def lkTcArm64Target : Target :=
  { armTarget with toIsa := lkTcArm64Isa }

/-- `TargetLayout` for `lkTcArm64Target`, reusing `armLayout` directly. -/
@[expose] def lkTcArm64Layout : TargetLayout lkTcArm64Target where
  progSmall := armLayout.progSmall
  layoutOf := armLayout.layoutOf
  prog_layoutOf := armLayout.prog_layoutOf
  labelsNodup := armLayout.labelsNodup
  labelsUnique_layoutOf := armLayout.labelsUnique_layoutOf

/-- `Rega.LabelClean` for `lkTcArm64Isa`, transported from `armLabelClean`. -/
theorem lkTcArm64LabelClean : Rega.LabelClean lkTcArm64Isa := by
  have h := armLabelClean
  cases h
  constructor <;> first
    | assumption
    | (intro _ _ _ _ hm; exact Or.inl hm)
    | (intro _ hu; exact hu)

@[expose] def lkTcArm64ExtBounds : List (SigEntry × Nat) :=
  lkTcLowerExtBounds armLegalTarget 4096

@[expose] def lkTcArm64ExtSigs : List SigEntry :=
  lkTcEngineSccMod.externs.map Extern.sig

@[expose] def lkTcArm64ExportBounds : List (Sym × Nat) :=
  lkTcEngineSccMod.fns.map fun f => (f.name, 65536)

run_cmd do
  let fns := lkTcEngineSccMod.fns
  let sccs := sccOrder fns
  let raBytes := lkTcArm64Target.frame.raBytes
  let maxB : Nat := 131072
  let sccB : Nat := 65536
  let flatSccs : List (Bool × List (TFlatFn × SigEntry × List SigEntry)) :=
    sccs.map fun scc =>
      let isAcyc := (classifyScc scc).isAcyc
      let entries := scc.map fun f =>
        let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
        let legSig : SigEntry :=
          (f.name, armLegalTarget.legalSig f.as, armLegalTarget.legalSig f.rs)
        let cals : List SigEntry := f.callees.map fun s =>
          (s.1, armLegalTarget.legalSig s.2.1, armLegalTarget.legalSig s.2.2)
        (tf, legSig, cals)
      (isAcyc, entries)
  let allTfs := flatSccs.flatMap fun p => p.2.map (·.1)
  let lowerTasks := allTfs.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    if !ef.supportsSourceTables armLegalTarget then
      Except.error s!"{tf.name}: unsupported op"
    else
      let mf := midStageFlatTables armLegalTarget ef
      let h := Spill.hints lkTcArm64Isa mf.toFn []
      let ext := TFlat.ext mf.body
      let ftbls := TFlat.tables mf.body
      match Rega.lowerFlatFnTables lkTcArm64Isa h ext mf ftbls with
      | .ok _ => .ok (tf.name, h, Rega.effFrame lkTcArm64Isa h ext ftbls)
      | .error e => .error s!"{tf.name}: {e}"
  let mut lowerMap : Std.HashMap String (lkTcArm64Isa.Hints × Nat) := {}
  for t in lowerTasks do
    match t.get with
    | .error e => throwError "{e}"
    | .ok (nm, h, fr) => lowerMap := lowerMap.insert nm (h, fr)
  let mut acc : List (SigEntry × Nat) := lkTcLowerExtBounds armLegalTarget 4096
  let mut chunkPlans :
      Array (Bool × List (SigEntry × Nat) × List SigEntry ×
        Array (TFlatFn × Nat × Nat × lkTcArm64Isa.Hints ×
          List lkTcArm64Isa.Directive × Nat)) := #[]
  let mut allItemsRev : List (TFlatFn × Nat × Nat) := []
  for (isAcyc, entries) in flatSccs do
    let ext0 := acc
    let recSigs := if isAcyc then [] else entries.map (·.2.1)
    let mut cEntriesRev := []
    for (tf, legSig, cals) in entries do
      let some (h, effF) := lowerMap.get? tf.name | throwError "missing {tf.name}"
      let maxF := effF + raBytes
      let minE ← match tightExtMinEntry effF raBytes recSigs acc cals with
        | some v => pure v
        | none => throwError "tightExtMinEntry (arm64) failed for {tf.name}"
      let (codeExact, acycB) ← if isAcyc then
        match compileModuleFlatTablesAux lkTcArm64Isa armLegalTarget raBytes ext0 [] 0 [] [tf] [h]
        with
        | .ok (cEx, [(_, b)]) =>
          if b > maxB then
            throwError "{tf.name}: acyclic bound {b} > {maxB}"
          pure (cEx, b)
        | .ok _ => throwError "{tf.name}: unexpected bounds shape"
        | .error e => throwError "{tf.name}: compileModuleFlatTablesAux failed: {e}"
      else
        let fbf : FlatBudgetFn := ⟨tf, maxF, minE⟩
        match compileModuleBudgetRecTablesAuxFlat lkTcArm64Isa armLegalTarget raBytes recSigs ext0
            [] 0 [] [fbf] [h] with
        | .ok cEx => pure (cEx, minE)
        | .error e => throwError "{tf.name}: compileModuleBudgetRecTablesAuxFlat failed: {e}"
      cEntriesRev := (tf, maxF, minE, h, codeExact, acycB) :: cEntriesRev
      allItemsRev := (tf, maxF, minE) :: allItemsRev
      if isAcyc then
        acc := (legSig, acycB) :: acc
    if !isAcyc then
      for s in recSigs do
        acc := (s, sccB) :: acc
    chunkPlans := chunkPlans.push (isAcyc, ext0, recSigs, cEntriesRev.reverse.toArray)
  let items := allItemsRev.reverse
  if items.length != 137 then
    throwError "expected 137 budget fns, got {items.length}"
  let bmNames := items.map (·.1.name)
  if bmNames.eraseDups.length != 137 then
    throwError "duplicate fn names in Tarjan SCC plan (arm64)"
  if !(fns.all fun f => bmNames.contains f.name) then
    throwError "missing fn in Tarjan SCC plan (arm64)"
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := tys.listFnTy
  let listBfnTy := Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy
  let bmodTy := Lean.mkConst ``LeanQbe.T.BudgetModule
  let isaE := Lean.mkConst ``lkTcArm64Isa
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let hintsElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsElemTy
  let dirElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirElemTy
  Lean.Elab.Command.liftCoreM do
    let (fl, fn) ← InlineMeta.emitMatFnDefs (ns ++ `lkTcArm64Mat) (items.map (·.1)) false
    let flatConsts := fl.toArray
    let fnConsts := fn.toArray
    let flatFnsNm := ns ++ `lkTcArm64FlatFns
    addCertDef flatFnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy fl) false
    let bfnExprs := (fn.zip items).map fun (fnE, (_, mf, me)) =>
      Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk)
        fnE (Lean.mkNatLit mf) (Lean.mkNatLit me)
    let bmodNm := ns ++ `lkTcArm64BudgetMod
    let bmodVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.BudgetModule.mk)
      (InlineMeta.mkListLit .one bfnTy bfnExprs)
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) (Lean.mkConst ``lkTcEngineSccMod))
      exitsE
      (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef bmodNm bmodTy bmodVal false
    let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule) (Lean.mkConst bmodNm))
    let mapFlatE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
    addKernelEqThm (ns ++ `lkTcArm64BudgetMod_fns_flat_eq) listFnTy modFnsE mapFlatE .one
    let mut flatIdx : Nat := 0
    let mut metaList : List (Bool × Nat) := []
    for ci in [:chunkPlans.size] do
      let (isAcyc, ext0, recSigs, cEntries) := chunkPlans[ci]!
      metaList := metaList ++ [(isAcyc, cEntries.size)]
      let extNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_ext"
      let recSigsNm := ns ++ Lean.Name.mkSimple s!"lkTcArm64_c{ci}_recSigs"
      addCertDef extNm tys.listExtTy (Lean.toExpr ext0) false
      if !isAcyc then
        addCertDef recSigsNm tys.listSigTy (Lean.toExpr recSigs) false
      for (tf, mf, me, h, code, acycB) in cEntries do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let flatC := flatConsts[fi]!
        let fnC := fnConsts[fi]!
        let pfxS := s!"lkTcArm64_f{fi}"
        let fnsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_fns")
        let flatNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_flat")
        let hintsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_hints")
        let codeNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_code")
        let bndsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_bnds")
        addCertDef hintsNm listHintsTy (Lean.toExpr [h]) false
        addCertDef codeNm listDirTy (Lean.toExpr code) false
        if isAcyc then
          addCertDef fnsNm listFnTy (InlineMeta.mkListLit .one fnTy [fnC]) false
          addCertDef flatNm listFlatTy (InlineMeta.mkListLit .zero flatTy [flatC]) false
          addCertDef bndsNm tys.listBoundsTy (Lean.toExpr [(tf.name, acycB)]) false
        else
          let mfNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_mf")
          let meNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_me")
          addCertDef mfNm tys.natTy (Lean.mkNatLit mf) false
          addCertDef meNm tys.natTy (Lean.mkNatLit me) false
          let bfnE := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk)
            fnC (Lean.mkConst mfNm) (Lean.mkConst meNm)
          addCertDef fnsNm listBfnTy (InlineMeta.mkListLit .one bfnTy [bfnE]) false
    let metaElemTy :=
      Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (Lean.mkConst ``Bool) (Lean.mkConst ``Nat)
    let metaListTy := Lean.mkApp (Lean.mkConst ``List [.zero]) metaElemTy
    addCertDef (ns ++ `lkTcArm64PlanMeta) metaListTy (Lean.toExpr metaList) true

theorem tcArm64CompileAcycSingle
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

@[expose] def tcArm64DummyHltFn (nm : Sym) : Fn :=
  ⟨nm, [], [], fun _ _ _ => .hlt⟩

theorem tcArm64CompileBudgetSingle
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
      ⟨tcArm64DummyHltFn bf.toFlat.name, bf.maxFrame, bf.minEntry⟩ = true)
    (hpost : I.postPair rawCode = code) :
    compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs extCallees exits nX [] [bf] [h] =
      .ok code := by
  dsimp only [compileModuleBudgetRecTablesAuxFlat, tcArm64DummyHltFn] at hbnd ⊢
  rw [hwf]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hef, hsupp]; simp only [↓reduceIte]
  rw [hmf, hext, hftbls]; simp only [checkTablesIn, List.all_nil, ↓reduceIte]
  rw [hlow, hbnd]; simp only [hpost, List.append_nil]

theorem tcArm64MidStageTablesEq {lt : LegalTarget} {ef : TFlatFn}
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

theorem tcArm64MidStageTablesEqClean {lt : LegalTarget} {ef : TFlatFn}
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

theorem tcArm64MidStageWithTablesNil {lt : LegalTarget} {ef mf : TFlatFn}
    (hmf : midStageFlatTables lt ef = mf) :
    midStageFlatWithTables lt [] ef = mf :=
  hmf

theorem tcArm64LateTailCleanMedEq {as rs : List Ty} {t5c t5d0 t5d t5f : TFlat rs}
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

end

end LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
