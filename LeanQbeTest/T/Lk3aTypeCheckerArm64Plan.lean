/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainCertSccElab
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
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

end

end LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
