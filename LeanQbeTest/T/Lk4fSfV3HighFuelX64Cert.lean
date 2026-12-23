/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdCert
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-HighFuel Delta `8 MiB` Certified Segments (`Lk4fSfV3HighFuelX64Cert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
reuses ALL `1,485` prior functions with ZERO recompilation — including slicing the `10`
`lkSfV3EntrySrc_fns` directly from `Lk4fSfV3BudgetX64Cert.lkSfV3EntryX64` (`0..9`) — and, together
with `Lk4fSfV3HighFuelX64NestedCert` (`19` `SimpleInductV3Nested` fns), certifies ONLY the `+49`
new V3Nested + V3Opaque + V3HighFuel delta functions:
- `lkSfV3OwnEntry10X64Cert` (`10` fns, `lkSfV3EntrySrc_fns`, ZERO-recompilation slice from
  `lkSfV3EntryX64`, `≤ 8_388_608` B)
- `lkSfV3NestedX64Cert` (`19` fns, imported from `Lk4fSfV3HighFuelX64NestedCert`, `≤ 8_257_536` B)
- `lkSfV3HfCbX64Cert` (`10` fns: `5` `lk_sf_v3o_{alloc_tc,ad_*}` + `5`
  `lk_sf_v3hf_{alloc_tc,ad_*}`, `DirectCertGen`, `lkSfRtX64Ctx`, `≤ 8_257_536` B)
- `lkSfV3HfDriverX64Cert` (`20` fns: `2` `lkSfV3OpaqueDecSrc_fns` + `10` V3Opaque drivers +
  `8` V3HighFuel drivers, `DirectCertGen` with `CompileCtx.roInd` for `.fnAddr`,
  `≤ 8_388_608 = maxNativeStack8M`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64Cert"

public section

/-! ## 1. Segment Modules & Well-Formedness -/

/-- Zero-recompilation `10`-fn module for `lkSfV3EntrySrc_fns` (indices `0..9` of
`lkSfV3EntryAll_fns`). -/
@[expose] def lkSfV3OwnEntry10Mod : LeanQbe.T.Module :=
  { fns := lkSfV3EntrySrc_fns, externs := lkSfV3EntryAllExterns, exits := [] }

/-- Every function in `lkSfV3OwnEntry10Mod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3OwnEntry10Mod_fns_wf : ∀ f ∈ lkSfV3OwnEntry10Mod.fns, f.Wf :=
  lkSfV3EntrySrc_fns_wf

/-- Exact prefix slice identity connecting `lkSfV3OwnEntry10Mod.fns` to `lkSfV3EntryAll_fns`. -/
theorem lkSfV3OwnEntry10Mod_fns_slice :
    lkSfV3OwnEntry10Mod.fns = (lkSfV3EntryAll_fns.drop 0).take 10 := by
  have hlen : lkSfV3EntrySrc_fns.length = 10 := rfl
  dsimp only [lkSfV3OwnEntry10Mod, lkSfV3EntryAll_fns]
  rw [List.drop_zero, ← hlen, List.take_left]

/-- `10` newly authored V3Opaque + V3HighFuel TC-allocator and `AddDecl` callback functions
(`5` `lk_sf_v3o_*` + `5` `lk_sf_v3hf_*`), all placed BEFORE `AdPost68` (`lk_add_decl`). -/
@[expose] def lkSfV3HfCb_fns : List Fn :=
  lkSfV3OpaqueEntrySrc_fns.take 5 ++ lkSfV3HighFuelEntrySrc_fns.take 5

/-- Exact external callees of `lkSfV3HfCb_fns` resolved from `RtLive`, `TcEngine`, `AdPre12`,
and `AdMid23`. -/
@[expose] def lkSfV3HfCbExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3HfCb_fns
        (lkSfRtLive_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++ lkSfV3AdMid23_fns))

/-- Closed `DirectCertGen` segment module for the `10` V3Opaque + V3HighFuel callbacks. -/
@[expose] def lkSfV3HfCbMod : LeanQbe.T.Module :=
  { fns := lkSfV3HfCb_fns, externs := lkSfV3HfCbExterns, exits := [] }

/-- Every function in `lkSfV3HfCbMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3HfCbMod_fns_wf : ∀ f ∈ lkSfV3HfCbMod.fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkSfV3OpaqueEntrySrc_fns_wf f (List.mem_of_mem_take h1)
  · exact lkSfV3HighFuelEntrySrc_fns_wf f (List.mem_of_mem_take h2)

/-- `20` newly authored V3Opaque + V3HighFuel decoder, gate, and driver functions (`2` decoder +
`10` V3Opaque gate/drivers + `8` V3HighFuel drivers). -/
@[expose] def lkSfV3HfDriver_fns : List Fn :=
  lkSfV3OpaqueDecSrc_fns ++ lkSfV3OpaqueEntrySrc_fns.drop 5 ++
  lkSfV3HighFuelEntrySrc_fns.drop 5

/-- Exact external callees of `lkSfV3HfDriver_fns`. -/
@[expose] def lkSfV3HfDriverExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3HfDriver_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3AdPre12_fns ++ lkSfV3IndTcWrapSrc_fns ++
         lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns ++ lkSfSimpleInductV3NestedSrc_fns ++
         lkSfV3GuardCb_fns ++ lkSfV3HfCb_fns ++ lkSfV3AdPost68_fns ++ lkSfV3EntrySrc_fns))

/-- Closed `DirectCertGen` segment module for the `20` V3Opaque + V3HighFuel drivers. -/
@[expose] def lkSfV3HfDriverMod : LeanQbe.T.Module :=
  { fns := lkSfV3HfDriver_fns, externs := lkSfV3HfDriverExterns, exits := [] }

/-- Every function in `lkSfV3HfDriverMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3HfDriverMod_fns_wf : ∀ f ∈ lkSfV3HfDriverMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3HfDriverMod, lkSfV3HfDriver_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3
  · exact lkSfV3OpaqueDecSrc_fns_wf f h1
  · exact lkSfV3OpaqueEntrySrc_fns_wf f (List.mem_of_mem_drop h2)
  · exact lkSfV3HighFuelEntrySrc_fns_wf f (List.mem_of_mem_drop h3)

/-! ## 2. Zero-Recompilation Slice of `10` `lkSfV3EntrySrc_fns` from `lkSfV3EntryX64` -/

private theorem v3hf_entry_fns_eq_flat :
    lkSfV3EntryAll_fns = lkSfV3EntryX64AllFlat.map TFlatFn.toFn :=
  lkSfV3EntryX64MatMod_fns_eq.symm.trans lkSfV3EntryX64MatMod_fns_flat_eq

private theorem v3hf_entry_map_toFn_slice {src : List Fn} {flat : List TFlatFn} (lo len : Nat)
    (hsrc : src = (lkSfV3EntryAll_fns.drop lo).take len)
    (hflat : flat = (lkSfV3EntryX64AllFlat.drop lo).take len) :
    flat.map TFlatFn.toFn = src := by
  rw [hsrc, hflat, v3hf_entry_fns_eq_flat, ← List.map_drop, ← List.map_take]

private meta def emitDirectSliceAssembleEntry (planNs : Lean.Name) (srcPfx dstPfx : String)
    (shardOf : Nat → Lean.Name)
    (targName ctxName isaName ext0Name sourceModName sliceThmName : Lean.Name)
    (raBytes maxBound lo len : Nat) (groups : List (Nat × Nat)) :
    Lean.Elab.Command.CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let targE := Lean.mkConst targName
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let ext0E := Lean.mkConst ext0Name
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxBound
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let matNs := planNs ++ Lean.Name.mkSimple s!"{srcPfx}Mat"
  let srcModE := Lean.mkConst sourceModName
  Lean.Elab.Command.liftCoreM do
    let mut gEqNames : Array Lean.Name := #[]
    let mut gExtNames : Array Lean.Name := #[]
    let mut gExtsLo : Array Lean.Expr := #[]
    let mut gFns : Array Lean.Expr := #[]
    let mut gHints : Array Lean.Expr := #[]
    let mut gCodes : Array Lean.Expr := #[]
    let mut gBnds : Array Lean.Expr := #[]
    let mut allFlatEs : List Lean.Expr := []
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
            curC curB))
      let lenG := hi - lo
      for revI in [:lenG] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_ext{idx}")
        let cmE := Lean.mkConst (shardOf idx ++ Lean.Name.mkSimple s!"{srcPfx}_cm{idx}")
        curPrf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_cons)
          #[ctxE, isaE, raE, exitsNil, nXE, extE, fC, curFs, hE, curHs, cE, curC, bE, curB,
            cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      for i in [lo:hi] do
        allFlatEs := allFlatEs ++ [Lean.mkConst (matNs ++ `flat ++ Lean.Name.mkSimple s!"f{i}")]
      let gfNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_fns"
      let ghNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_hints"
      let gcNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_code"
      let gbNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_bnds"
      addCertDef gfNm tys.listFnTy curFs false
      addCertDef ghNm (Lean.mkApp (Lean.mkConst ``List [.zero]) hintsTy) curHs false
      addCertDef gcNm listDirTy curC true
      addCertDef gbNm tys.listBoundsTy curB false
      let gfC := Lean.mkConst gfNm
      let ghC := Lean.mkConst ghNm
      let gcC := Lean.mkConst gcNm
      let gbC := Lean.mkConst gbNm
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{srcPfx}_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extLo, exitsNil, nXE, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      let gEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_eq"
      addCertThm gEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
        (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped) extLo
      let gExtNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_g{gIdx}_ext_next"
      addKernelEqThm gExtNm tys.listExtTy nextLhs extHi .zero
      gEqNames := gEqNames.push gEqNm
      gExtNames := gExtNames.push gExtNm
      gExtsLo := gExtsLo.push extLo
      gFns := gFns.push gfC
      gHints := gHints.push ghC
      gCodes := gCodes.push gcC
      gBnds := gBnds.push gbC
    let nG := gEqNames.size
    let accFs := gFns[nG - 1]!
    let accHs := gHints[nG - 1]!
    let accC := gCodes[nG - 1]!
    let accB := gBnds[nG - 1]!
    let accPrf := Lean.mkConst gEqNames[nG - 1]!
    let allFnsNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllFns"
    let allHintsNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllHints"
    let allCodeNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllCode"
    let allBndsNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllBnds"
    let allFlatNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}AllFlat"
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := Lean.mkApp (Lean.mkConst ``List [.zero]) flatTy
    addCertDef allFnsNm tys.listFnTy accFs false
    addCertDef allHintsNm (Lean.mkApp (Lean.mkConst ``List [.zero]) hintsTy) accHs false
    addCertDef allCodeNm listDirTy accC true
    addCertDef allBndsNm tys.listBoundsTy accB false
    addCertDef allFlatNm listFlatTy (InlineMeta.mkListLit .zero flatTy allFlatEs) false
    let allFnsE := Lean.mkConst allFnsNm
    let allHintsE := Lean.mkConst allHintsNm
    let allCodeE := Lean.mkConst allCodeNm
    let allBndsE := Lean.mkConst allBndsNm
    let allFlatE := Lean.mkConst allFlatNm
    let matModNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod"
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    addCertDef matModNm modTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) allFnsE
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      false
    let matModE := Lean.mkConst matModNm
    let dirLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
      #[ctxE, isaE, raE, ext0E, exitsNil, nXE,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, allHintsE]
    let dirRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
      prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
        allCodeE allBndsE)
    let dirEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}All_direct_eq"
    addCertThm dirEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy dirLhs dirRhs) accPrf
    let bleLam := Lean.Expr.lam `p bndPairTy
      (Lean.mkApp2 (Lean.mkConst ``Nat.ble)
        (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
          (Lean.Expr.bvar 0))
        maxBE)
      .default
    let allCheckE := Lean.mkApp3 (Lean.mkConst ``List.all [.zero]) bndPairTy allBndsE bleLam
    let allCheckNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}All_bnds_all_true"
    addKernelEqThm allCheckNm (Lean.mkConst ``Bool) allCheckE (Lean.mkConst ``Bool.true) .zero
    let matCertTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE]
    let matCertVal := Lean.mkAppN (Lean.mkConst ``directCertGenOfAllBle)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE,
        allHintsE, allCodeE, allBndsE, Lean.mkConst dirEqNm, Lean.mkConst allCheckNm]
    let matCertNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatCert"
    addCertDef matCertNm matCertTy matCertVal false
    let mapToFn := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one]) flatTy tys.fnTy
      (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) allFlatE
    let matFnsFlatNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_fns_flat_eq"
    addKernelEqThm matFnsFlatNm tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFn .one
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    let dropE := Lean.mkApp3 (Lean.mkConst ``List.drop [.zero]) flatTy (Lean.mkNatLit lo)
      (Lean.mkConst ``lkSfV3EntryX64AllFlat)
    let sliceFlatE := Lean.mkApp3 (Lean.mkConst ``List.take [.zero])
      flatTy (Lean.mkNatLit len) dropE
    let flatEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_flat_slice_eq"
    addKernelEqThm flatEqNm listFlatTy allFlatE sliceFlatE .zero
    let fnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2]) tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFn srcFnsE
      (Lean.mkConst matFnsFlatNm)
      (Lean.mkApp6 (Lean.mkConst ``v3hf_entry_map_toFn_slice)
        srcFnsE allFlatE (Lean.mkNatLit lo) (Lean.mkNatLit len)
        (Lean.mkConst sliceThmName) (Lean.mkConst flatEqNm))
    let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_fns_eq"
    addCertThm fnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE)
      fnsEqPrf
    let mkLam := Lean.Expr.lam `fs tys.listFnTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.Expr.bvar 0)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      .default
    let modEqPrf := Lean.mkApp6 (Lean.mkConst ``congrArg [2, 2]) tys.listFnTy modTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE mkLam
      (Lean.mkConst fnsEqNm)
    let modEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}MatMod_eq"
    addCertThm modEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [2]) modTy matModE srcModE) modEqPrf
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}Cert"
    addCertDef certNm certTy certVal false
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{dstPfx}Cert_code_eq") certCodeTy certCodePrf

run_cmd do
  let entryNs := `LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
  emitDirectSliceAssembleEntry entryNs "lkSfV3EntryX64" "lkSfV3OwnEntry10X64"
    (fun _ => entryNs) ``lkSfV2AdX64Targ ``lkSfV3EntryX64Ctx ``lkSfV2AdX64Isa
    ``lkSfV3EntryX64Ext0 ``lkSfV3OwnEntry10Mod ``lkSfV3OwnEntry10Mod_fns_slice
    8 8388608 0 10 [(0, 10)]

/-! ## 3. Segment: V3Opaque + V3HighFuel Callbacks (`10` fns, `DirectCertGen`) -/

/-- Per-extern stack bound map for `lkSfV3HfCbMod`. -/
@[expose] def lkSfV3HfCbBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV3HfCbMod`. -/
@[expose] def lkSfV3HfCbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3HfCbExterns lkSfV3HfCbBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
  emitDirectPlan "lkSfV3HfCbX64" ``lkSfRtX64Isa ``lkSfRtX64Ctx ``lkSfV3HfCbX64Ext0
    (Lean.mkConst ``lkSfV3HfCbExterns) lkSfRtX64Isa lkSfRtX64Ctx 8
    lkSfV3HfCbX64Ext0 lkSfV3HfCb_fns 8257536 5
  emitDirectShard ns "lkSfV3HfCbX64" ``lkSfRtX64Ctx ``lkSfRtX64Isa 8 (List.range 10)
  emitDirectAssemble ns "lkSfV3HfCbX64" (fun _ => ns)
    ``lkSfRtX64Targ ``lkSfRtX64Ctx ``lkSfRtX64Isa ``lkSfV3HfCbX64Ext0
    ``lkSfV3HfCbMod ``lkSfV3HfCbMod_fns_wf 8 8257536 [(0, 5), (5, 10)]

/-! ## 4. Segment: V3Opaque + V3HighFuel Drivers (`20` fns, `DirectCertGen` + `roInd`) -/

/-- All `11` `.fnAddr` symbols taken by `lkSfV3HfDriverMod`. -/
@[expose] def lkSfV3HfDriverFnAddrSyms : List Sym :=
  [ "lk_sf_v3o_ad_check", "lk_sf_v3o_ad_ensure_sort", "lk_sf_v3o_ad_is_prop"
  , "lk_sf_v3o_ad_is_def_eq"
  , "lk_sf_v3hf_ad_check", "lk_sf_v3hf_ad_ensure_sort", "lk_sf_v3hf_ad_is_prop"
  , "lk_sf_v3hf_ad_is_def_eq"
  , "lk_sf_v3n_add_inductive_budget"
  , "lk_sf_corevm_exec_cb", "lk_sf_v2_accel_cb" ]

/-- `CompileCtx.roInd` context for `lkSfV3HfDriverMod` (`indBudget = 8_257_536`). -/
@[expose] def lkSfV3HfDriverX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] lkSfV3HfDriverFnAddrSyms 8257536

/-- Per-extern stack bound map for `lkSfV3HfDriverMod`. -/
@[expose] def lkSfV3HfDriverBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfV3DecSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV2NbHelper_fns.map Fn.name).contains nm then 8192
  else if (lkSfV3GuardSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfV3AdCbSrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3IndEntrySrc_fns.map Fn.name).contains nm then 8192000
  else if (lkSfSimpleInductV3NestedSrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3HfCb_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3EntrySrc_fns.map Fn.name).contains nm then 8257536
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV3HfDriverMod`. -/
@[expose] def lkSfV3HfDriverX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3HfDriverExterns lkSfV3HfDriverBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
  emitDirectPlan "lkSfV3HfDriverX64" ``lkSfV2AdX64Isa ``lkSfV3HfDriverX64Ctx
    ``lkSfV3HfDriverX64Ext0 (Lean.mkConst ``lkSfV3HfDriverExterns)
    lkSfV2AdX64Isa lkSfV3HfDriverX64Ctx 8 lkSfV3HfDriverX64Ext0
    lkSfV3HfDriver_fns 8388608 10
  emitDirectShard ns "lkSfV3HfDriverX64" ``lkSfV3HfDriverX64Ctx ``lkSfV2AdX64Isa 8
    (List.range 20)
  emitDirectAssemble ns "lkSfV3HfDriverX64" (fun _ => ns)
    ``lkSfV2AdX64Targ ``lkSfV3HfDriverX64Ctx ``lkSfV2AdX64Isa ``lkSfV3HfDriverX64Ext0
    ``lkSfV3HfDriverMod ``lkSfV3HfDriverMod_fns_wf 8 8388608 [(0, 10), (10, 20)]

/-! ## 5. Bounds, `abiClean`, & `noBareRelLabelProg` -/

/-- Exact bound lookup equation for `lkSfV3OwnEntry10X64Cert`. -/
theorem lkSfV3OwnEntry10X64Cert_bound_eq (nm : Sym) :
    lkSfV3OwnEntry10X64Cert.bound nm =
      (lookupFnBound lkSfV3OwnEntry10X64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3OwnEntry10X64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- Exact bound lookup equation for `lkSfV3HfCbX64Cert`. -/
theorem lkSfV3HfCbX64Cert_bound_eq (nm : Sym) :
    lkSfV3HfCbX64Cert.bound nm = (lookupFnBound lkSfV3HfCbX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3HfCbX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- Exact bound lookup equation for `lkSfV3HfDriverX64Cert`. -/
theorem lkSfV3HfDriverX64Cert_bound_eq (nm : Sym) :
    lkSfV3HfDriverX64Cert.bound nm = (lookupFnBound lkSfV3HfDriverX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3HfDriverX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- Every callback in `lkSfV3HfCb_fns` fits inside the `8_257_536 B` indirect-call ceiling. -/
theorem lkSfV3HfCb_bound_le (g : Fn) : lkSfV3HfCbX64Cert.bound g.name ≤ 8257536 :=
  lkSfV3HfCbX64Cert.bound_le_max g.name

/-- All `10` sliced `lkSfV3EntrySrc_fns` directives satisfy `abiClean`. -/
theorem lkSfV3OwnEntry10X64Code_abiClean : abiClean lkSfV3OwnEntry10X64AllCode = true := by
  t_kernel_rfl

/-- All `10` sliced `lkSfV3EntrySrc_fns` directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV3OwnEntry10X64Code_noBareRel :
    noBareRelLabelProg lkSfV3OwnEntry10X64AllCode = true := by
  t_kernel_rfl

/-- All `10` `lkSfV3HfCb_fns` directives satisfy `abiClean`. -/
theorem lkSfV3HfCbX64Code_abiClean : abiClean lkSfV3HfCbX64AllCode = true := by
  have h0 : abiClean lkSfV3HfCbX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV3HfCbX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

/-- All `10` `lkSfV3HfCb_fns` directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV3HfCbX64Code_noBareRel : noBareRelLabelProg lkSfV3HfCbX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV3HfCbX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV3HfCbX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

/-- All `20` `lkSfV3HfDriver_fns` directives satisfy `abiClean`. -/
theorem lkSfV3HfDriverX64Code_abiClean : abiClean lkSfV3HfDriverX64AllCode = true := by
  have h0 : abiClean lkSfV3HfDriverX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV3HfDriverX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

/-- All `20` `lkSfV3HfDriver_fns` directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV3HfDriverX64Code_noBareRel :
    noBareRelLabelProg lkSfV3HfDriverX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV3HfDriverX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV3HfDriverX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

end

/-! ## 6. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV3OwnEntry10Mod
#assert_std3 lkSfV3OwnEntry10Mod_fns_wf
#assert_std3 lkSfV3OwnEntry10Mod_fns_slice
#assert_std3 lkSfV3HfCb_fns
#assert_std3 lkSfV3HfCbExterns
#assert_std3 lkSfV3HfCbMod
#assert_std3 lkSfV3HfCbMod_fns_wf
#assert_std3 lkSfV3HfDriver_fns
#assert_std3 lkSfV3HfDriverExterns
#assert_std3 lkSfV3HfDriverMod
#assert_std3 lkSfV3HfDriverMod_fns_wf
#assert_std3 lkSfV3OwnEntry10X64Cert
#assert_std3 lkSfV3OwnEntry10X64Cert_code_eq
#assert_std3 lkSfV3OwnEntry10X64Cert_bound_eq
#assert_std3 lkSfV3HfCbBoundOf
#assert_std3 lkSfV3HfCbX64Ext0
#assert_std3 lkSfV3HfCbX64Cert
#assert_std3 lkSfV3HfCbX64Cert_code_eq
#assert_std3 lkSfV3HfCbX64Cert_bound_eq
#assert_std3 lkSfV3HfCb_bound_le
#assert_std3 lkSfV3HfDriverFnAddrSyms
#assert_std3 lkSfV3HfDriverX64Ctx
#assert_std3 lkSfV3HfDriverBoundOf
#assert_std3 lkSfV3HfDriverX64Ext0
#assert_std3 lkSfV3HfDriverX64Cert
#assert_std3 lkSfV3HfDriverX64Cert_code_eq
#assert_std3 lkSfV3HfDriverX64Cert_bound_eq
#assert_std3 lkSfV3OwnEntry10X64Code_abiClean
#assert_std3 lkSfV3OwnEntry10X64Code_noBareRel
#assert_std3 lkSfV3HfCbX64Code_abiClean
#assert_std3 lkSfV3HfCbX64Code_noBareRel
#assert_std3 lkSfV3HfDriverX64Code_abiClean
#assert_std3 lkSfV3HfDriverX64Code_noBareRel

end LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
