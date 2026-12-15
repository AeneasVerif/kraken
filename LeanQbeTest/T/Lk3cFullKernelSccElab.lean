/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertSccElab
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.MainCertInlineMeta
public import LeanQbe.T.Spill
public import LeanQbe.T.Examples.LeanKernel.FullKernel
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk3cFullKernelMeta
public import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
meta import Lean
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainCertSccElab
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.LeanKernel.FullKernel
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3aTypeCheckerStagedElab

/-!
# Arch-Free Tarjan-SCC Plan Elaborator (`Lk3cFullKernelSccElab`)

100% arch-isolated (`0` Amd64 / `0` Arm64 / `0` `Accel/` imports) companion to `Lk3cFullKernelMeta`
imported solely by `Lk3cFullKernel{X64,Arm64}TcPlan` (`M2`/`M3` clean!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelSccElab

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3cFullKernelSccElab leaked forbidden imports: {bad.toList}"

public meta section

/-- Balanced 12-shard assignment (`TcS0..TcS11`) isolating the 4 heaviest cyclic `4.38.0`
`TypeChecker` functions (`fi ∈ {42, 60, 88, 90}`) into solo shards `TcS8..TcS11` and balancing
`TcS0..TcS7`. -/
def fkTcShardOf (fi : Nat) : Nat :=
  if fi == 42 then 8
  else if fi == 60 then 9
  else if fi == 88 then 10
  else if fi == 90 then 11
  else if fi == 79 then 4
  else if fi == 66 then 1
  else fi % 8

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3aTypeCheckerStagedElab

/-- Condense a cyclic SCC module in parallel, emitting materialized `TFlatFn`/`Fn` defs,
`BudgetMod`, computable chunked `f{fi}_code` + `AllCode` (`compile := true`), `PlanMeta`, and
programmatic `PlanFnMeta : List (Bool × Nat)` for shard-independent compilation. -/
def emitSccPlan (pfx : String) (isaName ltName modName extBoundsName : Lean.Name)
    (I : Isa) [Lean.ToExpr I.Hints] [Lean.ToExpr I.Directive]
    (lt : LegalTarget) (raBytes maxB sccB : Nat)
    (extBounds : List (SigEntry × Nat)) (fns : List Fn) : CommandElabM Unit := do
  let sccs := sccOrder fns
  let flatSccs : List (Bool × List (TFlatFn × SigEntry × List SigEntry)) :=
    sccs.map fun scc =>
      let isAcyc := (classifyScc scc).isAcyc
      let entries := scc.map fun f =>
        let tf := reifyFn f
        let legSig : SigEntry := (f.name, lt.legalSig f.as, lt.legalSig f.rs)
        let cals : List SigEntry := f.callees.map fun s =>
          (s.1, lt.legalSig s.2.1, lt.legalSig s.2.2)
        (tf, legSig, cals)
      (isAcyc, entries)
  let allTfs := flatSccs.flatMap fun p => p.2.map (·.1)
  let lowerTasks := allTfs.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    if !ef.supportsSourceTables lt then Except.error s!"{pfx}/{tf.name}: unsupported op"
    else
      let mf := midStageFlatTables lt ef
      let h := Spill.hints I mf.toFn []
      let ext := TFlat.ext mf.body
      let ftbls := TFlat.tables mf.body
      match Rega.lowerFlatFnTables I h ext mf ftbls with
      | .ok _ => .ok (tf.name, h, Rega.effFrame I h ext ftbls)
      | .error e => .error s!"{pfx}/{tf.name}: {e}"
  let mut lowerMap : Std.HashMap String (I.Hints × Nat) := {}
  for t in lowerTasks do
    match t.get with
    | .error e => throwError "{e}"
    | .ok (nm, h, fr) => lowerMap := lowerMap.insert nm (h, fr)
  let mut acc : List (SigEntry × Nat) := extBounds
  let mut chunkPlans :
      Array (Bool × List (SigEntry × Nat) × List SigEntry ×
        Array (TFlatFn × Nat × Nat × I.Hints × List I.Directive × Nat)) := #[]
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
        | none => throwError "tightExtMinEntry failed for {tf.name}"
      let (codeExact, acycB) ← if isAcyc then
        match compileModuleFlatTablesAux I lt raBytes ext0 [] 0 [] [tf] [h] with
        | .ok (cEx, [(_, b)]) =>
          if b > maxB then throwError "{pfx}/{tf.name}: acyclic bound {b} > {maxB}"
          pure (cEx, b)
        | .ok _ => throwError "{pfx}/{tf.name}: unexpected bounds shape"
        | .error e => throwError "{pfx}/{tf.name}: compileModuleFlatTablesAux failed: {e}"
      else
        let fbf : FlatBudgetFn := ⟨tf, maxF, minE⟩
        match compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs ext0 [] 0 [] [fbf] [h] with
        | .ok cEx => pure (cEx, minE)
        | .error e => throwError "{pfx}/{tf.name}: compileModuleBudgetRecTablesAuxFlat failed: {e}"
      cEntriesRev := (tf, maxF, minE, h, codeExact, acycB) :: cEntriesRev
      allItemsRev := (tf, maxF, minE) :: allItemsRev
      if isAcyc then acc := (legSig, acycB) :: acc
    if !isAcyc then
      for s in recSigs do acc := (s, sccB) :: acc
    chunkPlans := chunkPlans.push (isAcyc, ext0, recSigs, cEntriesRev.reverse.toArray)
  let items := allItemsRev.reverse
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := tys.listFnTy
  let listBfnTy := Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy
  let bmodTy := Lean.mkConst ``LeanQbe.T.BudgetModule
  let isaE := Lean.mkConst isaName
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let hintsElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let listHintsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) hintsElemTy
  let dirElemTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirElemTy
  let _ := (ltName, extBoundsName)
  liftCoreM do
    let (fl, fn) ← InlineMeta.emitMatFnDefs (ns ++ Lean.Name.mkSimple s!"{pfx}Mat")
      (items.map (·.1)) false
    let flatConsts := fl.toArray
    let fnConsts := fn.toArray
    let flatFnsNm := ns ++ Lean.Name.mkSimple s!"{pfx}FlatFns"
    addCertDef flatFnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy fl) false
    let bfnExprs := (fn.zip items).map fun (fnE, (_, mf, me)) =>
      Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk) fnE (Lean.mkNatLit mf) (Lean.mkNatLit me)
    let bmodNm := ns ++ Lean.Name.mkSimple s!"{pfx}BudgetMod"
    let bmodVal := Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.BudgetModule.mk)
      (InlineMeta.mkListLit .one bfnTy bfnExprs)
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) (Lean.mkConst modName))
      exitsE (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef bmodNm bmodTy bmodVal false
    let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule) (Lean.mkConst bmodNm))
    let mapFlatE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
    addKernelEqThm (ns ++ Lean.Name.mkSimple s!"{pfx}BudgetMod_fns_flat_eq")
      listFnTy modFnsE mapFlatE .one
    let mut flatIdx : Nat := 0
    let mut metaList : List (Bool × Nat) := []
    let mut fnMetaList : List (Bool × Nat) := []
    let mut chunkCodeExprs : List Lean.Expr := []
    for ci in [:chunkPlans.size] do
      let (isAcyc, ext0, recSigs, cEntries) := chunkPlans[ci]!
      metaList := metaList ++ [(isAcyc, cEntries.size)]
      let extNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext"
      let recSigsNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs"
      addCertDef extNm tys.listExtTy (Lean.toExpr ext0) false
      if !isAcyc then
        addCertDef recSigsNm tys.listSigTy (Lean.toExpr recSigs) false
      let mut subCodeConsts : List Lean.Expr := []
      for (tf, mf, me, h, code, acycB) in cEntries do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        fnMetaList := fnMetaList ++ [(isAcyc, ci)]
        let flatC := flatConsts[fi]!
        let fnC := fnConsts[fi]!
        let pfxS := s!"{pfx}_f{fi}"
        let fnsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_fns")
        let flatNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_flat")
        let hintsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_hints")
        let codeNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_code")
        let bndsNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_bnds")
        addCertDef hintsNm listHintsTy (Lean.toExpr [h]) false
        addChunkedCodeDef codeNm dirElemTy (code.map Lean.toExpr) 256
        subCodeConsts := subCodeConsts ++ [Lean.mkConst codeNm]
        if isAcyc then
          addCertDef fnsNm listFnTy (InlineMeta.mkListLit .one fnTy [fnC]) false
          addCertDef flatNm listFlatTy (InlineMeta.mkListLit .zero flatTy [flatC]) false
          addCertDef bndsNm tys.listBoundsTy (Lean.toExpr [(tf.name, acycB)]) true
        else
          let mfNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_mf")
          let meNm := ns ++ Lean.Name.mkSimple (pfxS ++ "_me")
          addCertDef mfNm tys.natTy (Lean.mkNatLit mf) false
          addCertDef meNm tys.natTy (Lean.mkNatLit me) false
          let bfnE := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.BudgetFn.mk)
            fnC (Lean.mkConst mfNm) (Lean.mkConst meNm)
          addCertDef fnsNm listBfnTy (InlineMeta.mkListLit .one bfnTy [bfnE]) false
      if isAcyc then
        chunkCodeExprs := chunkCodeExprs ++ subCodeConsts
      else
        let cCodeNm := ns ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_code"
        addCertDef cCodeNm listDirTy (foldAppendNilExprs .zero dirElemTy subCodeConsts) true
        chunkCodeExprs := chunkCodeExprs ++ [Lean.mkConst cCodeNm]
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode") listDirTy
      (foldAppendNilExprs .zero dirElemTy chunkCodeExprs) true
    let metaElemTy :=
      Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (Lean.mkConst ``Bool) (Lean.mkConst ``Nat)
    let metaListTy := Lean.mkApp (Lean.mkConst ``List [.zero]) metaElemTy
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}PlanMeta") metaListTy (Lean.toExpr metaList) true
    addCertDef (ns ++ Lean.Name.mkSimple s!"{pfx}PlanFnMeta") metaListTy
      (Lean.toExpr fnMetaList) true

/-- Emit an isolated `pc5a` (`pathCondOptFlat` on `m4`) pre-pass module for a heavy SCC function
(used by `Lk3cFullKernelArm64TcS8a` on `fi = 42` so `Arm64TcS8` finishes well under budget). -/
def emitSccPc5aPrepass (pfx : String) (lt : LegalTarget) (fns : List Fn) (targetFi : Nat) :
    CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let sccs := sccOrder fns
  let mut flatIdx : Nat := 0
  let mut target? : Option TFlatFn := none
  for scc in sccs do
    for f in scc do
      if flatIdx == targetFi then target? := some (reifyFn f)
      flatIdx := flatIdx + 1
  let some tf := target? | throwError "emitSccPc5aPrepass: missing fi={targetFi}"
  withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  liftCoreM <| Lean.withOptions (fun o => Lean.Elab.async.set o false) do
    let ef := earlyOptFlat tf
    let lAs := lt.legalSig ef.as
    let lRs := lt.legalSig ef.rs
    let lAsE := InlineMeta.listTyToExpr lAs
    let lRsE := InlineMeta.listTyToExpr lRs
    let tfMidTy := Lean.mkApp (Lean.mkConst ``TFlat) lRsE
    let m0 := legalFlatTables lt (as := ef.as) ef.body
    let m1 := OptFlatValue.copyFlat lAs (OptFlatMem.divConstFlat lAs
      (OptFlatValue.canonFlat lAs (OptFlatValue.foldFlat lAs m0)))
    let m2 := OptFlatValue.foldFlat lAs (OptFlatMem.assumeBitsFlat lAs
      (OptFlatValue.gvnFlat lAs (stagedMemLoadGather lAs m1)))
    let m3a := OptFlatValue.foldFlat lAs (OptFlatCfg.deadLoadElimFlat lAs (assumeElimFlat
      (simplifyGroupFastFlat lAs (OptFlatCfg.ifOptFlat true lAs m2))))
    let m3 := OptFlatValue.gvnFlat lAs
      (addrRangeOptFlatWith lt.foldAddrDisp lAs (stagedCopyWiden lt m3a))
    let m4 := stagedLoopRot lAs (dcePFlatCfg OptConfig.o2 lAs (stagedLicm lAs m3))
    let m4Nm := ns ++ Lean.Name.mkSimple s!"{pfx}_f{targetFi}_m4"
    addCertDef m4Nm tfMidTy (InlineMeta.tflatToExpr lRs m4) false
    let m4C := Lean.mkConst m4Nm
    let (m5aPrivC, hPcPriv, m5a) ←
      emitTcPathCondTree (ns ++ Lean.Name.mkSimple s!"f{targetFi}pc5a")
        lAs lAsE lRsE tfMidTy m4C m4
    let m5aNm := ns ++ Lean.Name.mkSimple s!"{pfx}_f{targetFi}_m5a"
    addCertDef m5aNm tfMidTy (InlineMeta.tflatToExpr lRs m5a) false
    let m5aC := Lean.mkConst m5aNm
    let hEqOut ← addTcPrivEq (ns ++ Lean.Name.mkSimple s!"f{targetFi}pc5a_out")
      tfMidTy m5aPrivC m5aC
    let hPcPf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [.one]) tfMidTy
      (Lean.mkApp3 (Lean.mkConst ``pathCondOptFlat) lAsE lRsE m4C) m5aPrivC m5aC
      (Lean.mkConst hPcPriv) (Lean.mkConst hEqOut)
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}_f{targetFi}_hpc5a")
      (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) tfMidTy
        (Lean.mkApp3 (Lean.mkConst ``pathCondOptFlat) lAsE lRsE m4C) m5aC) hPcPf

private def emitSccShardSmall (ns planNs pfxNs : Lean.Name) (pfx : String)
    (isaE ltE raE : Lean.Expr) (fi ci : Nat) (isAcyc : Bool) : CoreM Unit := do
  let tys := mkCertTypes
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let nilTblE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``CallTable)
  let dirTy := Lean.mkApp (Lean.mkConst ``Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let excCodeTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let okPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let excAcycTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let f0C := Lean.mkConst
    (planNs ++ Lean.Name.mkSimple s!"{pfx}Mat" ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
  let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_code")
  let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_hints")
  let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext")
  let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_fns")
  let thmNm := ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_cm"
  if isAcyc then
    let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_bnds")
    let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_flat")
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleFlatTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, flatListE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) okPairTy
      (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy codeE bndsE)
    let hFlatNm ← addTcPrivEq (pfxNs ++ `hflat) excAcycTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, flatListE, hintsListE,
        codeE, bndsE, hFnsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
  else
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs")
    let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_mf")
    let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_me")
    let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
    let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
    let flatLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxFlat)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fbfsE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE
    let hFlatNm ← addTcPrivEq (pfxNs ++ `hflat) excCodeTy flatLhs cmRhs
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let bfnTy := Lean.mkConst ``BudgetFn
    let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
      (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, fbfsE, hintsListE,
        codeE, hBfsEq, Lean.mkConst hFlatNm]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf

private def emitSccShardMidTail {lRs : List Ty} (pfxNs : Lean.Name) (ltE : Lean.Expr)
    (lAs : List Ty) (lAsE lRsE tfMidTy efC m0C m1C m2aC m2bC m2C m3aC m3bC m3C m4aC m4C
      m5aC m5bC m5cC m5fC m5C : Lean.Expr)
    (hM0 hM1 hM2a hM2b hM2 hM3 hM4 hM5a hM5 : Lean.Name)
    (hM3aPf hM3bPf hM4aPf hM5bPf hM5cPf : Lean.Expr) (m5c : TFlat lRs) : CoreM Lean.Expr := do
  let boolTy := Lean.mkConst ``Bool
  let appF (c : Lean.Name) (a r x : Lean.Expr) := Lean.mkApp3 (Lean.mkConst c) a r x
  let defM (s : String) (v : TFlat lRs) := do
    Lean.mkConst <$> addTcPrivDef (pfxNs ++ Lean.Name.mkSimple s) tfMidTy
      (InlineMeta.tflatToExpr lRs v)
  let natTy := Lean.mkConst ``Nat
  let loopsE := Lean.mkApp2 (Lean.mkConst ``tflatLoops) lRsE m5cC
  let szE := Lean.mkApp2 (Lean.mkConst ``tflatSize) lRsE m5cC
  let mkGt0 := Lean.mkApp2 (Lean.mkConst ``decide)
    (Lean.mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat)
      loopsE (Lean.mkNatLit 0))
    (Lean.mkApp2 (Lean.mkConst ``Nat.decLt) (Lean.mkNatLit 0) loopsE)
  let mkGe (n : Nat) := Lean.mkApp2 (Lean.mkConst ``decide)
    (Lean.mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
      szE (Lean.mkNatLit n))
    (Lean.mkApp2 (Lean.mkConst ``Nat.decLe) (Lean.mkNatLit n) szE)
  if tflatLoops m5c > 0 && tflatSize m5c ≥ 400 then
    let hGrp ← addTcPrivEq (pfxNs ++ `hgrp) boolTy
      (Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC) (Lean.mkConst ``Bool.true)
    let hG ← addTcPrivEq (pfxNs ++ `hg) boolTy
      (Lean.mkApp2 (Lean.mkConst ``or) mkGt0 (mkGe 32)) (Lean.mkConst ``Bool.true)
    let hP ← addTcPrivEq (pfxNs ++ `hp) boolTy
      (Lean.mkApp2 (Lean.mkConst ``and) mkGt0 (mkGe 400)) (Lean.mkConst ``Bool.true)
    let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
    let m5d := OptFlatValue.foldFlat lAs (OptFlatLoop.licmPureFlat lAs m5d0)
    let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
    let hM5d0 ← addTcPrivEq (pfxNs ++ `hm5d0) tfMidTy
      (appF ``OptFlatMem.memLoadFlat lAsE lRsE
        (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
    let hM5d1 ← addTcPrivEq (pfxNs ++ `hm5d1) tfMidTy
      (appF ``OptFlatValue.foldFlat lAsE lRsE
        (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C)) m5dC
    let hM5dPf := Lean.mkAppN (Lean.mkConst ``midStage_m5d_eq)
      #[lAsE, lRsE, m5cC, m5d0C, m5dC, Lean.mkConst hM5d0, Lean.mkConst hM5d1]
    let (m5eC, hM5e, _) ← emitTcPathCondTree (pfxNs ++ `pc5e) lAs lAsE lRsE tfMidTy m5dC m5d
    let hM5f ← addTcPrivEq (pfxNs ++ `hm5f) tfMidTy
      (appF ``stagedDceO2 lAsE lRsE (appF ``OptFlatValue.foldFlat lAsE lRsE m5eC)) m5fC
    pure <| Lean.mkAppN (Lean.mkConst ``tcMidStageTablesEqClean)
      #[ltE, efC, m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C, m5aC, m5bC, m5cC,
        m5dC, m5eC, m5fC, m5C,
        Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a, Lean.mkConst hM2b,
        Lean.mkConst hM2, hM3aPf, hM3bPf, Lean.mkConst hM3,
        hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a, hM5bPf,
        hM5cPf, Lean.mkConst hGrp, Lean.mkConst hG, Lean.mkConst hP,
        hM5dPf, Lean.mkConst hM5e, Lean.mkConst hM5f, Lean.mkConst hM5]
  else
    let hM5fPf ← if tflatLoops m5c > 0 || tflatSize m5c ≥ 32 then
      let hG ← addTcPrivEq (pfxNs ++ `hg) boolTy
        (Lean.mkApp2 (Lean.mkConst ``or) mkGt0 (mkGe 32)) (Lean.mkConst ``Bool.true)
      let hP ← addTcPrivEq (pfxNs ++ `hp) boolTy
        (Lean.mkApp2 (Lean.mkConst ``and) mkGt0 (mkGe 400)) (Lean.mkConst ``Bool.false)
      let m5d0 := OptFlatMem.memLoadFlat lAs (OptFlatValue.gvnFlat lAs m5c)
      let hasG := hasAnyGroup m5c
      let m5d := OptFlatValue.foldFlat lAs
        (if hasG then OptFlatLoop.licmPureFlat lAs m5d0 else m5d0)
      let m5d0C ← defM "m5d0" m5d0; let m5dC ← defM "m5d" m5d
      let hD0 ← addTcPrivEq (pfxNs ++ `hd0) tfMidTy
        (appF ``OptFlatMem.memLoadFlat lAsE lRsE
          (appF ``OptFlatValue.gvnFlat lAsE lRsE m5cC)) m5d0C
      let hgaE := Lean.mkApp2 (Lean.mkConst ``hasAnyGroup) lRsE m5cC
      let licmIte := Lean.mkApp5 (Lean.mkConst ``ite [.one]) tfMidTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy hgaE (Lean.mkConst ``Bool.true))
        (Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) hgaE (Lean.mkConst ``Bool.true))
        (appF ``OptFlatLoop.licmPureFlat lAsE lRsE m5d0C) m5d0C
      let hD ← addTcPrivEq (pfxNs ++ `hd) tfMidTy
        (appF ``OptFlatValue.foldFlat lAsE lRsE licmIte) m5dC
      let hF ← addTcPrivEq (pfxNs ++ `hf) tfMidTy
        (Lean.mkAppN (Lean.mkConst ``OptFlatCfg.dcePWithFlat)
          #[Lean.mkConst ``Bool.true, Lean.mkConst ``Bool.false, Lean.mkNatLit 0,
            lAsE, lRsE, m5dC]) m5fC
      pure <| Lean.mkAppN (Lean.mkConst ``tcLateTailCleanMedEq)
        #[lAsE, lRsE, m5cC, m5d0C, m5dC, m5fC, Lean.mkConst hG, Lean.mkConst hP,
          Lean.mkConst hD0, Lean.mkConst hD, Lean.mkConst hF]
    else
      Lean.mkConst <$> addTcPrivEq (pfxNs ++ `hm5f) tfMidTy
        (appF ``lateTailCleanFlat lAsE lRsE m5cC) m5fC
    pure <| Lean.mkAppN (Lean.mkConst ``tcMidStageTablesEq)
      #[ltE, efC, m0C, m1C, m2aC, m2bC, m2C, m3aC, m3bC, m3C, m4aC, m4C, m5aC, m5bC, m5cC,
        m5fC, m5C,
        Lean.mkConst hM0, Lean.mkConst hM1, Lean.mkConst hM2a, Lean.mkConst hM2b,
        Lean.mkConst hM2, hM3aPf, hM3bPf, Lean.mkConst hM3,
        hM4aPf, Lean.mkConst hM4, Lean.mkConst hM5a, hM5bPf,
        hM5cPf, hM5fPf, Lean.mkConst hM5]

private def emitSccShardOneStaged (ns planNs : Lean.Name) (pfx : String)
    (isaE ltE raE : Lean.Expr) (I : Isa) [Lean.ToExpr I.Hints] (lt : LegalTarget)
    (fi ci : Nat) (isAcyc : Bool) (tf : TFlatFn)
    (prePc5a? : Option (Nat × Lean.Name)) : CoreM Unit := do
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``TFlatFn
  let boolTy := Lean.mkConst ``Bool
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``CallTable
  let nilTblE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let listTblTy := Lean.mkApp (Lean.mkConst ``List [.zero]) tblTy
  let dirTy := Lean.mkApp (Lean.mkConst ``Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let hintTy := Lean.mkApp (Lean.mkConst ``Isa.Hints) isaE
  let extTy := Lean.mkConst ``Rega.Ext
  let excCodeTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let okPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let excAcycTy :=
    Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let appF (c : Lean.Name) (a r x : Lean.Expr) := Lean.mkApp3 (Lean.mkConst c) a r x
  let pfxNs := ns ++ Lean.Name.mkSimple s!"f{fi}"
  if tflatSize tf.body < 15 then
    emitSccShardSmall ns planNs pfxNs pfx isaE ltE raE fi ci isAcyc
    return
  let f0C := Lean.mkConst
    (planNs ++ Lean.Name.mkSimple s!"{pfx}Mat" ++ `flat ++ Lean.Name.mkSimple s!"f{fi}")
  let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_code")
  let hintsListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_hints")
  let extCE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_ext")
  let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_fns")
  let thmNm := ns ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_cm"
  let hWf ← addTcPrivEq (pfxNs ++ `hwf) boolTy
    (Lean.mkApp (Lean.mkConst ``TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
  let (efC, hEfNm, ef) ← emitTcEarlyOpt pfxNs f0C tf
  let hSupp ← addTcPrivEq (pfxNs ++ `hsupp) boolTy
    (Lean.mkApp2 (Lean.mkConst ``TFlatFn.supportsSourceTables) ltE efC) (Lean.mkConst ``Bool.true)
  let as0E := InlineMeta.listTyToExpr tf.as
  let rs0E := InlineMeta.listTyToExpr tf.rs
  let lAs := lt.legalSig ef.as
  let lRs := lt.legalSig ef.rs
  let lAsE := InlineMeta.listTyToExpr lAs
  let lRsE := InlineMeta.listTyToExpr lRs
  let tfMidTy := Lean.mkApp (Lean.mkConst ``TFlat) lRsE
  let m0 := legalFlatTables lt (as := ef.as) ef.body
  let m1 := OptFlatValue.copyFlat lAs (OptFlatMem.divConstFlat lAs
    (OptFlatValue.canonFlat lAs (OptFlatValue.foldFlat lAs m0)))
  let m2a := stagedMemLoadGather lAs m1
  let m2b := OptFlatValue.gvnFlat lAs m2a
  let m2 := OptFlatValue.foldFlat lAs (OptFlatMem.assumeBitsFlat lAs m2b)
  let m3a0 := simplifyGroupFastFlat lAs (OptFlatCfg.ifOptFlat true lAs m2)
  let m3a := OptFlatValue.foldFlat lAs (OptFlatCfg.deadLoadElimFlat lAs (assumeElimFlat m3a0))
  let m3c := stagedCopyWiden lt m3a
  let m3b := addrRangeOptFlatWith lt.foldAddrDisp lAs m3c
  let m3 := OptFlatValue.gvnFlat lAs m3b
  let m4a0 := stagedLicm lAs m3
  let m4a := dcePFlatCfg OptConfig.o2 lAs m4a0
  let m4 := stagedLoopRot lAs m4a
  let defM (s : String) (v : TFlat lRs) := do
    Lean.mkConst <$> addTcPrivDef (pfxNs ++ Lean.Name.mkSimple s) tfMidTy
      (InlineMeta.tflatToExpr lRs v)
  let m0C ← defM "m0" m0; let m1C ← defM "m1" m1
  let m2aC ← defM "m2a" m2a; let m2bC ← defM "m2b" m2b; let m2C ← defM "m2" m2
  let m3a0C ← defM "m3a0" m3a0; let m3aC ← defM "m3a" m3a
  let m3cC ← defM "m3c" m3c; let m3bC ← defM "m3b" m3b; let m3C ← defM "m3" m3
  let m4a0C ← defM "m4a0" m4a0; let m4aC ← defM "m4a" m4a
  let usePre := match prePc5a? with | some (tfi, _) => tfi == fi | none => false
  let m4C ← match prePc5a? with
    | some (tfi, preNs) =>
      if tfi == fi then pure (Lean.mkConst (preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_m4"))
      else defM "m4" m4
    | none => defM "m4" m4
  let hM0 ← addTcPrivEq (pfxNs ++ `hm0) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``legalFlatTables) ltE as0E rs0E
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) efC)) m0C
  let hM1 ← addTcPrivEq (pfxNs ++ `hm1) tfMidTy
    (appF ``OptFlatValue.copyFlat lAsE lRsE (appF ``OptFlatMem.divConstFlat lAsE lRsE
      (appF ``OptFlatValue.canonFlat lAsE lRsE
        (appF ``OptFlatValue.foldFlat lAsE lRsE m0C)))) m1C
  let hM2a ← addTcPrivEq (pfxNs ++ `hm2a) tfMidTy
    (appF ``stagedMemLoadGather lAsE lRsE m1C) m2aC
  let hM2b ← addTcPrivEq (pfxNs ++ `hm2b) tfMidTy
    (appF ``OptFlatValue.gvnFlat lAsE lRsE m2aC) m2bC
  let hM2 ← addTcPrivEq (pfxNs ++ `hm2) tfMidTy
    (appF ``OptFlatValue.foldFlat lAsE lRsE
      (appF ``OptFlatMem.assumeBitsFlat lAsE lRsE m2bC)) m2C
  let hM3a0 ← addTcPrivEq (pfxNs ++ `hm3a0) tfMidTy
    (appF ``simplifyGroupFastFlat lAsE lRsE
      (Lean.mkApp4 (Lean.mkConst ``OptFlatCfg.ifOptFlat) (Lean.mkConst ``Bool.true)
        lAsE lRsE m2C)) m3a0C
  let hM3a1 ← addTcPrivEq (pfxNs ++ `hm3a1) tfMidTy
    (appF ``OptFlatValue.foldFlat lAsE lRsE (appF ``OptFlatCfg.deadLoadElimFlat lAsE lRsE
      (Lean.mkApp2 (Lean.mkConst ``assumeElimFlat) lRsE m3a0C))) m3aC
  let hM3aPf := Lean.mkAppN (Lean.mkConst ``midStage_m3a_eq)
    #[lAsE, lRsE, m2C, m3a0C, m3aC, Lean.mkConst hM3a0, Lean.mkConst hM3a1]
  let hM3c ← addTcPrivEq (pfxNs ++ `hm3c) tfMidTy
    (Lean.mkApp3 (Lean.mkConst ``stagedCopyWiden) ltE lRsE m3aC) m3cC
  let hM3bS ← addTcPrivEq (pfxNs ++ `hm3bs) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``addrRangeOptFlatWith)
      (Lean.mkApp (Lean.mkConst ``LegalTarget.foldAddrDisp) ltE) lAsE lRsE m3cC) m3bC
  let hM3bPf := Lean.mkAppN (Lean.mkConst ``stagedCopyWidenAddrRange_eq)
    #[ltE, lAsE, lRsE, m3aC, m3cC, m3bC, Lean.mkConst hM3c, Lean.mkConst hM3bS]
  let hM3 ← addTcPrivEq (pfxNs ++ `hm3) tfMidTy (appF ``OptFlatValue.gvnFlat lAsE lRsE m3bC) m3C
  let hM4a0 ← addTcPrivEq (pfxNs ++ `hm4a0) tfMidTy (appF ``stagedLicm lAsE lRsE m3C) m4a0C
  let hM4aS ← addTcPrivEq (pfxNs ++ `hm4as) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE m4a0C) m4aC
  let hM4aPf := Lean.mkAppN (Lean.mkConst ``stagedLicmDce_eq)
    #[lAsE, lRsE, m3C, m4a0C, m4aC, Lean.mkConst hM4a0, Lean.mkConst hM4aS]
  let hM4 ← addTcPrivEq (pfxNs ++ `hm4) tfMidTy (appF ``stagedLoopRot lAsE lRsE m4aC) m4C
  let (m5aC, hM5a, m5a) ← match prePc5a? with
    | some (tfi, preNs) =>
      if tfi == fi && usePre then
        pure (Lean.mkConst (preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_m5a"),
          preNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_hpc5a", pathCondOptFlat lAs m4)
      else emitTcPathCondTree (pfxNs ++ `pc5a) lAs lAsE lRsE tfMidTy m4C m4
    | none => emitTcPathCondTree (pfxNs ++ `pc5a) lAs lAsE lRsE tfMidTy m4C m4
  let (ctMid, ctChg) := stagedCondThreadOnce1 lAs m5a
  let m5b := if ctChg then stagedCondThreadOnce2 lAs ctMid else ctMid
  let m5c0 := dcePFlatCfg OptConfig.o2 lAs (OptFlatValue.foldFlat lAs m5b)
  let m5c := stagedTailDupOnly lAs m5c0
  let m5f := lateTailCleanFlat lAs m5c
  let m5 := mergeRetsFlat m5f
  let ctMidC ← defM "ctm" ctMid
  let m5bC ← if ctChg then defM "m5b" m5b else pure ctMidC
  let m5c0C ← defM "m5c0" m5c0; let m5cC ← defM "m5c" m5c
  let m5fC ← defM "m5f" m5f; let m5C ← defM "m5" m5
  let ctPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tfMidTy boolTy
  let hCt1 ← addTcPrivEq (pfxNs ++ `hct1) ctPairTy (appF ``stagedCondThreadOnce1 lAsE lRsE m5aC)
    (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tfMidTy boolTy ctMidC (Lean.toExpr ctChg))
  let hM5bPf ← if ctChg then
    let hCt2 ← addTcPrivEq (pfxNs ++ `hct2) tfMidTy
      (appF ``stagedCondThreadOnce2 lAsE lRsE ctMidC) m5bC
    pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_true)
      #[lAsE, lRsE, m5aC, ctMidC, m5bC, Lean.mkConst hCt1, Lean.mkConst hCt2]
  else
    pure <| Lean.mkAppN (Lean.mkConst ``condThreadPassFlat_eq_false)
      #[lAsE, lRsE, m5aC, ctMidC, Lean.mkConst hCt1]
  let hM5c0 ← addTcPrivEq (pfxNs ++ `hm5c0) tfMidTy
    (Lean.mkApp4 (Lean.mkConst ``dcePFlatCfg) (Lean.mkConst ``OptConfig.o2) lAsE lRsE
      (appF ``OptFlatValue.foldFlat lAsE lRsE m5bC)) m5c0C
  let hM5c1 ← addTcPrivEq (pfxNs ++ `hm5c1) tfMidTy
    (appF ``stagedTailDupOnly lAsE lRsE m5c0C) m5cC
  let hM5cPf := Lean.mkAppN (Lean.mkConst ``stagedTailDup_eq)
    #[lAsE, lRsE, m5bC, m5c0C, m5cC, Lean.mkConst hM5c0, Lean.mkConst hM5c1]
  let hM5 ← addTcPrivEq (pfxNs ++ `hm5) tfMidTy
    (Lean.mkApp2 (Lean.mkConst ``mergeRetsFlat) lRsE m5fC) m5C
  let mf : TFlatFn := ⟨ef.name, lAs, lRs, m5⟩
  let mfC := Lean.mkConst (← addTcPrivDef (pfxNs ++ `mf) flatTy
    (Lean.mkApp4 (Lean.mkConst ``TFlatFn.mk) (Lean.toExpr tf.name) lAsE lRsE m5C))
  let hMfPf ← emitSccShardMidTail pfxNs ltE lAs lAsE lRsE tfMidTy efC m0C m1C m2aC m2bC m2C
    m3aC m3bC m3C m4aC m4C m5aC m5bC m5cC m5fC m5C hM0 hM1 hM2a hM2b hM2 hM3 hM4 hM5a hM5
    hM3aPf hM3bPf hM4aPf hM5bPf hM5cPf m5c
  let hMfNm ← addTcPrivThm (pfxNs ++ `hmf)
    (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) flatTy
      (Lean.mkApp2 (Lean.mkConst ``midStageFlatTables) ltE efC) mfC) hMfPf
  let h := Spill.hints I mf.toFn []
  let ext := TFlat.ext mf.body
  let h0C := Lean.mkConst (← addTcPrivDef (pfxNs ++ `h0) hintTy (Lean.toExpr h))
  let extLit := Lean.mkApp4 (Lean.mkConst ``Rega.Ext.mk)
    (InlineMeta.listSigToExpr ext.callees) (InlineMeta.listSymToExpr ext.exits)
    (Lean.toExpr ext.hasStackAlloc) (Lean.toExpr ext.hasCallInd)
  let extC := Lean.mkConst (← addTcPrivDef (pfxNs ++ `ext) extTy extLit)
  let hExt ← addTcPrivEq (pfxNs ++ `hext) extTy
    (Lean.mkApp2 (Lean.mkConst ``TFlat.ext) lRsE
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) extC
  let hFtbls ← addTcPrivEq (pfxNs ++ `hftbls) listTblTy
    (Lean.mkApp2 (Lean.mkConst ``TFlat.tables) lRsE
      (Lean.mkApp (Lean.mkConst ``TFlatFn.body) mfC)) nilTblE
  let hLow ← addTcPrivEq (pfxNs ++ `hlow) excCodeTy
    (Lean.mkApp5 (Lean.mkConst ``Rega.lowerFlatFnTables) isaE h0C extC mfC nilTblE)
    (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE)
  let hPostE := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) listDirTy codeE
  if isAcyc then
    let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_bnds")
    let flatListE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_flat")
    let bndNatE := Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
      (Lean.mkApp3 (Lean.mkConst ``List.headD [.zero]) tys.symNatTy bndsE
        (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy tys.natTy
          (Lean.toExpr tf.name) (Lean.mkNatLit 0)))
    let optNatTy := Lean.mkApp (Lean.mkConst ``Option [.zero]) tys.natTy
    let hBnd ← addTcPrivEq (pfxNs ++ `hbnd) optNatTy
      (Lean.mkAppN (Lean.mkConst ``checkAndBoundExtTables)
        #[isaE, raE, exitsE, nXE, extCE, h0C, extC, nilTblE])
      (Lean.mkApp2 (Lean.mkConst ``Option.some [.zero]) tys.natTy bndNatE)
    let hMfW := Lean.mkApp4 (Lean.mkConst ``tcMidStageWithTablesNil)
      ltE efC mfC (Lean.mkConst hMfNm)
    let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileAcycSingle)
      #[isaE, ltE, raE, extCE, exitsE, nXE, f0C, efC, mfC, h0C, extC, codeE, codeE, bndNatE,
        Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, hMfW,
        Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow, Lean.mkConst hBnd, hPostE]
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) okPairTy
      (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy codeE bndsE)
    let hFnsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one]) tys.listFnTy fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleTablesAux_of_flat_eq)
      #[isaE, ltE, raE, extCE, exitsE, nXE, nilTblE, fnsE, flatListE, hintsListE,
        codeE, bndsE, hFnsEq, flatPf]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excAcycTy cmLhs cmRhs) fullPf
  else
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{ci}_recSigs")
    let mfNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_mf")
    let meNE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_f{fi}_me")
    let fbfE := Lean.mkApp3 (Lean.mkConst ``FlatBudgetFn.mk) f0C mfNE meNE
    let fbfsE := InlineMeta.mkListLit .zero (Lean.mkConst ``FlatBudgetFn) [fbfE]
    let fakeFnE := Lean.mkApp (Lean.mkConst ``tcDummyHltFn)
      (Lean.mkApp (Lean.mkConst ``TFlatFn.name) f0C)
    let fakeBfnE := Lean.mkApp3 (Lean.mkConst ``BudgetFn.mk) fakeFnE mfNE meNE
    let hBnd ← addTcPrivEq (pfxNs ++ `hbnd) boolTy
      (Lean.mkAppN (Lean.mkConst ``checkAndBoundBudgetRecExtTables)
        #[isaE, raE, recSigsE, extCE, exitsE, nXE, h0C, extC, nilTblE, fakeBfnE])
      (Lean.mkConst ``Bool.true)
    let flatPf := Lean.mkAppN (Lean.mkConst ``tcCompileBudgetSingle)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, fbfE, efC, mfC, h0C, extC, codeE, codeE,
        Lean.mkConst hWf, Lean.mkConst hEfNm, Lean.mkConst hSupp, Lean.mkConst hMfNm,
        Lean.mkConst hExt, Lean.mkConst hFtbls, Lean.mkConst hLow, Lean.mkConst hBnd, hPostE]
    let cmLhs := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, hintsListE]
    let cmRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) listDirTy codeE
    let bfnTy := Lean.mkConst ``BudgetFn
    let hBfsEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .one])
      (Lean.mkApp (Lean.mkConst ``List [.one]) bfnTy) fnsE
    let fullPf := Lean.mkAppN (Lean.mkConst ``compileModuleBudgetRecTablesAuxSupp_of_flat_eq)
      #[isaE, ltE, raE, recSigsE, extCE, exitsE, nXE, nilTblE, fnsE, fbfsE, hintsListE,
        codeE, hBfsEq, flatPf]
    addCertThm thmNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy cmLhs cmRhs) fullPf

/-- Emit staged SCC shard theorems `{pfx}_f{fi}_cm` for all `fi` with `fkTcShardOf fi == shardIdx`
using `postPair? := none` (`I`) and `Lk3aTypeCheckerStagedElab` pass-by-pass staging. -/
def emitSccShardStaged (planNs : Lean.Name) (pfx : String) (isaName ltName : Lean.Name)
    (I : Isa) [Lean.ToExpr I.Hints] (lt : LegalTarget) (raBytes : Nat)
    (fns : List Fn) (shardIdx : Nat) (prePc5a? : Option (Nat × Lean.Name) := none) :
    CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let isaE := Lean.mkConst isaName
  let ltE := Lean.mkConst ltName
  let raE := Lean.mkNatLit raBytes
  let sccs := sccOrder fns
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut work : Array (Nat × Nat × Bool × TFlatFn) := #[]
  for scc in sccs do
    let isAcyc := (classifyScc scc).isAcyc
    for f in scc do
      let fi := flatIdx
      flatIdx := flatIdx + 1
      if fkTcShardOf fi == shardIdx then
        work := work.push (fi, ci, isAcyc, reifyFn f)
    ci := ci + 1
  withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
  liftCoreM <| Lean.withOptions (fun o => Lean.Elab.async.set o false) do
    for (fi, ci, isAcyc, tf) in work do
      Lean.Core.withCurrHeartbeats do
        emitSccShardOneStaged ns planNs pfx isaE ltE raE I lt fi ci isAcyc tf prePc5a?

end

end LeanQbeTest.T.Lk3cFullKernelSccElab
