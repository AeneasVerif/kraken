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

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta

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

end

end LeanQbeTest.T.Lk3cFullKernelSccElab
