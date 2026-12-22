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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdS0
public import LeanQbeTest.T.Lk4fSfV2X64AdS1
public import LeanQbeTest.T.Lk4fSfV2X64AdS2
public import LeanQbeTest.T.Lk4fSfV2X64AdS3
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV2X64Emit
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdCert
meta import LeanQbeTest.T.Lk4fSfV2X64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-Budget Delta `8 MiB` Certified Segments (`Lk4fSfV3BudgetX64Cert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
reuses ALL `103` untouched V2 `AdLayer` functions directly from `Lk4fSfV2X64AdS0..S3`
(`lkSfV3AdPre12X64Cert` indices `0..11`, `lkSfV3AdMid23X64Cert` indices `17..39`,
`lkSfV3AdPost68X64Cert` indices `40..107` = `lkSfV2AdPost_fns`) with **ZERO recompilation**,
and certifies ONLY the `38` new Stage-3-budget delta functions:
- `lkSfV3DecX64Cert` (`4` fns, `DecodeV3`, `linked_seg_cert!`, `≤ 2048` B)
- `lkSfV3IndTcWrapX64Cert` (`6` fns, `SimpleInductV3` TC allocator + 5 wrappers,
  `linked_seg_cert!`, `≤ 8_257_536` B, matching or tightening V2's `lk_v2_ind_tc_*` bounds)
- `lkSfV3IndEntryX64Cert` (`1` fn, `lk_sf_v3_add_inductive_budget`, `linked_seg_cert!`,
  `≤ 8_257_536` B)
- `lkSfV3GuardCbX64Cert` (`8` fns, `lkSfV3GuardSrc` + `lkSfV3AdCbSrc`, `linked_seg_cert!`,
  `≤ 8_257_536` B)
- `lkSfV3EntryX64Cert` (`19` fns, `lkSfV3EntrySrc` + `lkSfV3BudgetEntrySrc`, `DirectCertGen`
  with `CompileCtx.roInd` for `.fnAddr`, `≤ 8_388_608 = maxNativeStack8M`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3BudgetX64Cert

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdS0
open LeanQbeTest.T.Lk4fSfV2X64AdS1
open LeanQbeTest.T.Lk4fSfV2X64AdS2
open LeanQbeTest.T.Lk4fSfV2X64AdS3
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3BudgetX64Cert"

public section

/-! ## 1. Segment Modules & Well-Formedness -/

@[expose] def lkSfV3DecExterns : List Extern :=
  by_elab
    return mkSfExternListExpr (collectUsedExterns lkSfV3DecSrc_fns lkSfRtLive_fns)

@[expose] def lkSfV3DecMod : LeanQbe.T.Module :=
  { fns := lkSfV3DecSrc_fns, externs := lkSfV3DecExterns, exits := [] }

theorem lkSfV3DecMod_fns_wf : ∀ f ∈ lkSfV3DecMod.fns, f.Wf := lkSfV3DecSrc_fns_wf

@[expose] def lkSfV3AdPre12_fns : List Fn := lkSfV2AdLayer_fns.take 12

@[expose] def lkSfV3AdPre12Mod : LeanQbe.T.Module :=
  { fns := lkSfV3AdPre12_fns, externs := lkSfV2AdLayerExterns, exits := [] }

theorem lkSfV3AdPre12Mod_fns_wf : ∀ f ∈ lkSfV3AdPre12Mod.fns, f.Wf :=
  fun f hf => lkSfV2AdLayer_fns_wf f (List.mem_of_mem_take hf)

theorem lkSfV3AdPre12Mod_fns_slice :
    lkSfV3AdPre12Mod.fns = (lkSfV2AdLayer_fns.drop 0).take 12 := rfl

@[expose] def lkSfV3IndTcWrapExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3IndTcWrapSrc_fns
        (lkSfRtLive_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns))

@[expose] def lkSfV3IndTcWrapMod : LeanQbe.T.Module :=
  { fns := lkSfV3IndTcWrapSrc_fns, externs := lkSfV3IndTcWrapExterns, exits := [] }

theorem lkSfV3IndTcWrapMod_fns_wf : ∀ f ∈ lkSfV3IndTcWrapMod.fns, f.Wf :=
  fun f hf => lkSfSimpleInductV3Src_fns_wf f (List.mem_append_left _ hf)

@[expose] def lkSfV3AdMid23_fns : List Fn := (lkSfV2AdLayer_fns.drop 17).take 23

@[expose] def lkSfV3AdMid23Mod : LeanQbe.T.Module :=
  { fns := lkSfV3AdMid23_fns, externs := lkSfV2AdLayerExterns, exits := [] }

theorem lkSfV3AdMid23Mod_fns_wf : ∀ f ∈ lkSfV3AdMid23Mod.fns, f.Wf :=
  fun f hf => lkSfV2AdLayer_fns_wf f (List.mem_of_mem_drop (List.mem_of_mem_take hf))

theorem lkSfV3AdMid23Mod_fns_slice :
    lkSfV3AdMid23Mod.fns = (lkSfV2AdLayer_fns.drop 17).take 23 := rfl

@[expose] def lkSfV3AdPost68_fns : List Fn := lkSfV2AdPost_fns

@[expose] def lkSfV3AdPost68Mod : LeanQbe.T.Module :=
  { fns := lkSfV3AdPost68_fns, externs := lkSfV2AdLayerExterns, exits := [] }

theorem lkSfV3AdPost68Mod_fns_slice :
    lkSfV3AdPost68Mod.fns = (lkSfV2AdLayer_fns.drop 40).take 68 := by
  have hsp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  have hlenPre : lkSfV2AdPre_fns.length = 40 := by
    dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]
    rfl
  have hlenPost : lkSfV2AdPost_fns.length = 68 := by
    dsimp only [lkSfV2AdPost_fns]
    rfl
  rw [hsp, ← hlenPre, List.drop_left, ← hlenPost, List.take_length]
  rfl

theorem lkSfV3AdPost68Mod_fns_wf : ∀ f ∈ lkSfV3AdPost68Mod.fns, f.Wf := by
  intro f hf
  apply lkSfV2AdLayer_fns_wf
  have hsp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  rw [hsp]
  exact List.mem_append_right _ hf

@[expose] def lkSfV3IndEntryExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3IndEntrySrc_fns
        (lkSfRtLive_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++
         lkSfV3IndTcWrapSrc_fns ++ lkSfV3AdMid23_fns))

@[expose] def lkSfV3IndEntryMod : LeanQbe.T.Module :=
  { fns := lkSfV3IndEntrySrc_fns, externs := lkSfV3IndEntryExterns, exits := [] }

theorem lkSfV3IndEntryMod_fns_wf : ∀ f ∈ lkSfV3IndEntryMod.fns, f.Wf :=
  fun f hf => lkSfSimpleInductV3Src_fns_wf f (List.mem_append_right _ hf)

@[expose] def lkSfV3GuardCb_fns : List Fn :=
  lkSfV3GuardSrc_fns ++ lkSfV3AdCbSrc_fns

@[expose] def lkSfV3GuardCbExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3GuardCb_fns
        (lkSfRtLive_fns ++ lkSfTcEngine_fns ++ lkSfV3AdPre12_fns ++ lkSfV3AdMid23_fns))

@[expose] def lkSfV3GuardCbMod : LeanQbe.T.Module :=
  { fns := lkSfV3GuardCb_fns, externs := lkSfV3GuardCbExterns, exits := [] }

theorem lkSfV3GuardCbMod_fns_wf : ∀ f ∈ lkSfV3GuardCbMod.fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkSfV3GuardSrc_fns_wf f h1
  · exact lkSfV3AdCbSrc_fns_wf f h2

@[expose] def lkSfV3EntryAll_fns : List Fn :=
  lkSfV3EntrySrc_fns ++ lkSfV3BudgetEntrySrc_fns

@[expose] def lkSfV3EntryAllExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3EntryAll_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3AdPre12_fns ++ lkSfV3IndTcWrapSrc_fns ++
         lkSfV3AdMid23_fns ++ lkSfV3IndEntrySrc_fns ++ lkSfV3GuardCb_fns ++
         lkSfV3AdPost68_fns))

@[expose] def lkSfV3EntryAllMod : LeanQbe.T.Module :=
  { fns := lkSfV3EntryAll_fns, externs := lkSfV3EntryAllExterns, exits := [] }

theorem lkSfV3EntryAllMod_fns_wf : ∀ f ∈ lkSfV3EntryAllMod.fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkSfV3EntrySrc_fns_wf f h1
  · exact lkSfV3BudgetEntrySrc_fns_wf f h2

/-! ## 2. Segment 1: `DecodeV3` (`4` fns, `linked_seg_cert!`) -/

@[expose] def lkSfV3DecX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBounds x64LegalTarget lkSfV3DecExterns 1280)

open scoped LeanQbe.T in
linked_seg_cert! lkSfV3DecX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lkSfV3DecMod
  (hints := live) (ext := lkSfV3DecX64Ext0) (maxBound := 2048) (chunkSize := 1)

/-! ## 3. Zero-Recompilation Reuse of `103` Untouched V2 `AdLayer` Fns -/

private theorem v3_ad_fns_eq_flat :
    lkSfV2AdLayer_fns = lkSfV2AdX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AdX64MatMod_fns_eq.symm.trans lkSfV2AdX64MatMod_fns_flat_eq

private theorem v3_map_toFn_slice {src : List Fn} {flat : List TFlatFn} (lo len : Nat)
    (hsrc : src = (lkSfV2AdLayer_fns.drop lo).take len)
    (hflat : flat = (lkSfV2AdX64AllFlat.drop lo).take len) :
    flat.map TFlatFn.toFn = src := by
  rw [hsrc, hflat, v3_ad_fns_eq_flat, ← List.map_drop, ← List.map_take]

private meta def emitDirectSliceAssemble (planNs : Lean.Name) (srcPfx dstPfx : String)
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
      let len := hi - lo
      for revI in [:len] do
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
    let mut accFs := gFns[nG - 1]!
    let mut accHs := gHints[nG - 1]!
    let mut accC := gCodes[nG - 1]!
    let mut accB := gBnds[nG - 1]!
    let mut accPrf := Lean.mkConst gEqNames[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let eqG := Lean.mkConst gEqNames[gIdx]!
      let extNextG := Lean.mkConst gExtNames[gIdx]!
      let extLo := gExtsLo[gIdx]!
      let extHi := gExtsLo[gIdx + 1]!
      let gf := gFns[gIdx]!
      let gh := gHints[gIdx]!
      let gc := gCodes[gIdx]!
      let gb := gBnds[gIdx]!
      let pred := Lean.Expr.lam `e tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy
          (Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
            #[ctxE, isaE, raE, Lean.Expr.bvar 0, exitsNil, nXE, accFs, accHs])
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
            prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
              accC accB)))
        .default
      let extSym := Lean.mkApp4 (Lean.mkConst ``Eq.symm [.one]) tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
          (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
            (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
              tys.fnTy bndPairTy extPairTy
              (Lean.Expr.lam `f tys.fnTy
                (Lean.Expr.lam `p bndPairTy
                  (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
                    (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
                    (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
                      (Lean.Expr.bvar 0)))
                  .default)
                .default)
              gf gb))
          extLo)
        extHi extNextG
      let accPrfRew := Lean.mkApp6 (Lean.mkConst ``Eq.ndrec [.zero, .one])
        tys.listExtTy extHi pred accPrf
        (Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
          (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
            (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
              tys.fnTy bndPairTy extPairTy
              (Lean.Expr.lam `f tys.fnTy
                (Lean.Expr.lam `p bndPairTy
                  (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
                    (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
                    (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
                      (Lean.Expr.bvar 0)))
                  .default)
                .default)
              gf gb))
          extLo)
        extSym
      accPrf := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux_append)
        #[ctxE, isaE, raE, exitsNil, nXE, extLo, gf, accFs, gh, accHs, gc, accC, gb, accB,
          eqG, accPrfRew]
      accFs := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) tys.fnTy gf accFs
      accHs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) hintsTy gh accHs
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accC
      accB := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) bndPairTy gb accB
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
      (Lean.mkConst ``lkSfV2AdX64AllFlat)
    let sliceFlatE := Lean.mkApp3 (Lean.mkConst ``List.take [.zero])
      flatTy (Lean.mkNatLit len) dropE
    let flatEqNm := ns ++ Lean.Name.mkSimple s!"{dstPfx}_flat_slice_eq"
    addKernelEqThm flatEqNm listFlatTy allFlatE sliceFlatE .zero
    let fnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2]) tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFn srcFnsE
      (Lean.mkConst matFnsFlatNm)
      (Lean.mkApp6 (Lean.mkConst ``v3_map_toFn_slice)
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
  let adShard (i : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSfV2X64AdS{lkSfV2AdX64ShardOfIdx i}"
  emitDirectSliceAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV3AdPre12X64"
    adShard ``lkSfV2AdX64Targ ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa ``lkSfV2AdX64Ext0
    ``lkSfV3AdPre12Mod ``lkSfV3AdPre12Mod_fns_slice 8 8388608 0 12 [(0, 1), (1, 2), (2, 12)]
  emitDirectSliceAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV3AdMid23X64"
    adShard ``lkSfV2AdX64Targ ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa
    `LeanQbeTest.T.Lk4fSfV2X64AdPlan.lkSfV2AdX64_ext17
    ``lkSfV3AdMid23Mod ``lkSfV3AdMid23Mod_fns_slice 8 8388608 17 23 [(17, 40)]
  emitDirectSliceAssemble `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV3AdPost68X64"
    adShard ``lkSfV2AdX64Targ ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa
    `LeanQbeTest.T.Lk4fSfV2X64AdPlan.lkSfV2AdX64_ext40
    ``lkSfV3AdPost68Mod ``lkSfV3AdPost68Mod_fns_slice 8 8388608 40 68
    [(40, 55), (55, 69), (69, 86), (86, 95), (95, 96), (96, 108)]

/-! ## 4. Segment 3: `SimpleInductV3` TC Allocator + 5 Wrappers (`6` fns, `linked_seg_cert!`) -/

@[expose] def lkSfV3IndTcWrapBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8126464

@[expose] def lkSfV3IndTcWrapX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3IndTcWrapExterns lkSfV3IndTcWrapBoundOf)

open scoped LeanQbe.T in
linked_seg_cert! lkSfV3IndTcWrapX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lkSfV3IndTcWrapMod
  (hints := live) (ext := lkSfV3IndTcWrapX64Ext0) (maxBound := 8257536) (chunkSize := 1)

/-! ## 5. Segment 5: `SimpleInductV3` Entry (`1` fn, `linked_seg_cert!`) -/

@[expose] def lkSfV3IndEntryBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

@[expose] def lkSfV3IndEntryX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3IndEntryExterns lkSfV3IndEntryBoundOf)

open scoped LeanQbe.T in
linked_seg_cert! lkSfV3IndEntryX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lkSfV3IndEntryMod
  (hints := live) (ext := lkSfV3IndEntryX64Ext0) (maxBound := 8257536) (chunkSize := 1)

/-! ## 6. Segment 6: `KernelV3` Guards + Ad Callbacks (`8` fns, `linked_seg_cert!`) -/

@[expose] def lkSfV3GuardCbBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

@[expose] def lkSfV3GuardCbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3GuardCbExterns lkSfV3GuardCbBoundOf)

open scoped LeanQbe.T in
linked_seg_cert! lkSfV3GuardCbX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lkSfV3GuardCbMod
  (hints := live) (ext := lkSfV3GuardCbX64Ext0) (maxBound := 8257536) (chunkSize := 1)

/-! ## 7. Segment 7: `KernelV3` + `KernelV3Budget` Entrypoints (`19` fns, `DirectCertGen`) -/

@[expose] def lkSfV3EntryFnAddrSyms : List Sym :=
  [ "lk_sf_v3_ad_check", "lk_sf_v3_ad_ensure_sort", "lk_sf_v3_ad_is_prop"
  , "lk_sf_v3_ad_is_def_eq", "lk_sf_v2_ad_add_inductive"
  , "lk_sf_v3_add_inductive_budget", "lk_sf_corevm_exec_cb", "lk_sf_v2_accel_cb" ]

@[expose] def lkSfV3EntryX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] lkSfV3EntryFnAddrSyms 8257536

@[expose] def lkSfV3EntryBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfV3DecSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV2NbHelper_fns.map Fn.name).contains nm then 8192
  else if (lkSfV3GuardSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfV3AdCbSrc_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV3IndEntrySrc_fns.map Fn.name).contains nm then 8257536
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

@[expose] def lkSfV3EntryX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV3EntryAllExterns lkSfV3EntryBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
  emitDirectPlan "lkSfV3EntryX64" ``lkSfV2AdX64Isa ``lkSfV3EntryX64Ctx ``lkSfV3EntryX64Ext0
    (Lean.mkConst ``lkSfV3EntryAllExterns) lkSfV2AdX64Isa lkSfV3EntryX64Ctx 8
    lkSfV3EntryX64Ext0 lkSfV3EntryAll_fns 8388608 10
  emitDirectShard ns "lkSfV3EntryX64" ``lkSfV3EntryX64Ctx ``lkSfV2AdX64Isa 8 (List.range 19)
  emitDirectAssemble ns "lkSfV3EntryX64" (fun _ => ns)
    ``lkSfV2AdX64Targ ``lkSfV3EntryX64Ctx ``lkSfV2AdX64Isa ``lkSfV3EntryX64Ext0
    ``lkSfV3EntryAllMod ``lkSfV3EntryAllMod_fns_wf 8 8388608 [(0, 10), (10, 19)]

/-! ## 8. Bounds, Pass-1 Infixes, `abiClean`, & `noBareRelLabelProg` -/

theorem lkSfV3IndTcWrap_le_v2_bounds :
    lkSfV3IndTcWrapX64Cert.bound "lk_v2_ind_tc_whnf" ≤ lkSfV2AdX64_b12 ∧
    lkSfV3IndTcWrapX64Cert.bound "lk_v2_ind_tc_infer" ≤ lkSfV2AdX64_b13 ∧
    lkSfV3IndTcWrapX64Cert.bound "lk_v2_ind_tc_check" ≤ lkSfV2AdX64_b14 ∧
    lkSfV3IndTcWrapX64Cert.bound "lk_v2_ind_tc_ensure_sort" ≤ lkSfV2AdX64_b15 ∧
    lkSfV3IndTcWrapX64Cert.bound "lk_v2_ind_tc_is_def_eq" ≤ lkSfV2AdX64_b16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

theorem lkSfV3Guard_bound_le :
    ∀ g ∈ lkSfV3GuardSrc_fns, lkSfV3GuardCbX64Cert.bound g.name ≤ 2048 := by
  have hchk : (lkSfV3GuardSrc_fns.map Fn.name).all
      (fun nm => Nat.ble (lkSfV3GuardCbX64Cert.bound nm) 2048) = true := by t_kernel_rfl
  intro g hg
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk g.name (List.mem_map_of_mem hg))

theorem lkSfV3AdCb_bound_le :
    ∀ g ∈ lkSfV3AdCbSrc_fns, lkSfV3GuardCbX64Cert.bound g.name ≤ 8257536 := by
  have hchk : (lkSfV3AdCbSrc_fns.map Fn.name).all
      (fun nm => Nat.ble (lkSfV3GuardCbX64Cert.bound nm) 8257536) = true := by t_kernel_rfl
  intro g hg
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk g.name (List.mem_map_of_mem hg))

theorem lkSfV3IndEntry_bound_le :
    lkSfV3IndEntryX64Cert.bound "lk_sf_v3_add_inductive_budget" ≤ 8257536 :=
  Nat.le_of_ble_eq_true (by t_kernel_rfl)

theorem lkSfV3AdPre12X64Cert_bound_eq (nm : Sym) :
    lkSfV3AdPre12X64Cert.bound nm = (lookupFnBound lkSfV3AdPre12X64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3AdPre12X64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

theorem lkSfV3AdMid23X64Cert_bound_eq (nm : Sym) :
    lkSfV3AdMid23X64Cert.bound nm = (lookupFnBound lkSfV3AdMid23X64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3AdMid23X64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

theorem lkSfV3AdPost68X64Cert_bound_eq (nm : Sym) :
    lkSfV3AdPost68X64Cert.bound nm = (lookupFnBound lkSfV3AdPost68X64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3AdPost68X64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

theorem lkSfV3EntryX64Cert_bound_eq (nm : Sym) :
    lkSfV3EntryX64Cert.bound nm = (lookupFnBound lkSfV3EntryX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3EntryX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

private theorem lkSfV3AdMid23X64_bound_le_8257536_of_ble (nm : Sym)
    (h : Nat.ble ((lookupFnBound lkSfV3AdMid23X64AllBnds nm).getD 0) 8257536 = true) :
    lkSfV3AdMid23X64Cert.bound nm ≤ 8257536 := by
  rw [lkSfV3AdMid23X64Cert_bound_eq]
  exact Nat.le_of_ble_eq_true h

theorem lkSfV3AdMid23_adCb_bounds :
    ∀ g ∈ lkSfV2AdCbSrc_fns, lkSfV3AdMid23X64Cert.bound g.name ≤ 8257536 := by
  have hchk : (lkSfV2AdCbSrc_fns.map Fn.name).all
      (fun nm => Nat.ble ((lookupFnBound lkSfV3AdMid23X64AllBnds nm).getD 0) 8257536) = true := by
    t_kernel_rfl
  intro g hg
  exact lkSfV3AdMid23X64_bound_le_8257536_of_ble g.name
    (List.all_eq_true.mp hchk g.name (List.mem_map_of_mem hg))

theorem lkSfV3AdMid23_addInd_bound_le :
    lkSfV3AdMid23X64Cert.bound "lk_sf_v2_ad_add_inductive" ≤ 8257536 :=
  lkSfV3AdMid23X64_bound_le_8257536_of_ble "lk_sf_v2_ad_add_inductive" (by t_kernel_rfl)

private theorem v3_list_append_eq {α : Type _} (a b : List α) : List.append a b = a ++ b := rfl

theorem lkSfV3SyncX64PlainCert_sub :
    ∃ pre suf, lkSfV3AdPre12X64Cert.code = pre ++ lkSfV2SyncX64PlainCert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV3AdPre12X64AllCode = pre ++ lkSfV2SyncX64PlainAllCode ++ suf := by
    refine ⟨lkSfV3AdPre12X64_g0_code, lkSfV3AdPre12X64_g2_code, ?_⟩
    dsimp only [lkSfV3AdPre12X64AllCode, lkSfV3AdPre12X64_g1_code,
      lkSfV2SyncX64PlainAllCode, lkSfV2SyncX64Plain_g0_code]
    simp only [v3_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV3AdPre12X64Cert_code_eq, lkSfV2SyncX64PlainCert_code_eq]
  exact hsub

theorem lkSfV3CbCoreX64Cert_sub :
    ∃ pre suf, lkSfV3AdPost68X64Cert.code = pre ++ lkSfV2CbCoreX64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV3AdPost68X64AllCode = pre ++ lkSfV2CbCoreX64AllCode ++ suf := by
    refine ⟨lkSfV3AdPost68X64_g0_code ++ lkSfV3AdPost68X64_g1_code,
      lkSfV3AdPost68X64_g3_code ++ lkSfV3AdPost68X64_g4_code ++ lkSfV3AdPost68X64_g5_code, ?_⟩
    dsimp only [lkSfV3AdPost68X64AllCode, lkSfV3AdPost68X64_g2_code,
      lkSfV2CbCoreX64AllCode, lkSfV2CbCoreX64_g0_code]
    simp only [v3_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV3AdPost68X64Cert_code_eq, lkSfV2CbCoreX64Cert_code_eq]
  exact hsub

theorem lkSfV3AccelCbX64Cert_sub :
    ∃ pre suf, lkSfV3AdPost68X64Cert.code = pre ++ lkSfV2AccelCbX64Cert.code ++ suf := by
  have hsub : ∃ pre suf : List lkSfV2AdX64Isa.Directive,
      lkSfV3AdPost68X64AllCode = pre ++ lkSfV2AccelCbX64AllCode ++ suf := by
    refine ⟨lkSfV3AdPost68X64_g0_code ++ lkSfV3AdPost68X64_g1_code ++
      lkSfV3AdPost68X64_g2_code ++ lkSfV3AdPost68X64_g3_code,
      lkSfV3AdPost68X64_g5_code, ?_⟩
    dsimp only [lkSfV3AdPost68X64AllCode, lkSfV3AdPost68X64_g4_code,
      lkSfV2AccelCbX64AllCode, lkSfV2AccelCbX64_g0_code]
    simp only [v3_list_append_eq, List.append_assoc, List.append_nil]
  rw [lkSfV3AdPost68X64Cert_code_eq, lkSfV2AccelCbX64Cert_code_eq]
  exact hsub

theorem lkSfV3DecX64Code_abiClean : abiClean lkSfV3DecX64Cert.code = true := by t_kernel_rfl
theorem lkSfV3DecX64Code_noBareRel : noBareRelLabelProg lkSfV3DecX64Cert.code = true := by
  t_kernel_rfl

theorem lkSfV3IndTcWrapX64Code_abiClean : abiClean lkSfV3IndTcWrapX64Cert.code = true := by
  t_kernel_rfl
theorem lkSfV3IndTcWrapX64Code_noBareRel :
    noBareRelLabelProg lkSfV3IndTcWrapX64Cert.code = true := by t_kernel_rfl

theorem lkSfV3IndEntryX64Code_abiClean : abiClean lkSfV3IndEntryX64Cert.code = true := by
  t_kernel_rfl
theorem lkSfV3IndEntryX64Code_noBareRel :
    noBareRelLabelProg lkSfV3IndEntryX64Cert.code = true := by t_kernel_rfl

theorem lkSfV3GuardCbX64Code_abiClean : abiClean lkSfV3GuardCbX64Cert.code = true := by
  t_kernel_rfl
theorem lkSfV3GuardCbX64Code_noBareRel :
    noBareRelLabelProg lkSfV3GuardCbX64Cert.code = true := by t_kernel_rfl

theorem lkSfV3AdPre12X64Code_abiClean : abiClean lkSfV3AdPre12X64AllCode = true := by t_kernel_rfl
theorem lkSfV3AdPre12X64Code_noBareRel : noBareRelLabelProg lkSfV3AdPre12X64AllCode = true := by
  t_kernel_rfl

theorem lkSfV3AdMid23X64Code_abiClean : abiClean lkSfV3AdMid23X64AllCode = true := by t_kernel_rfl
theorem lkSfV3AdMid23X64Code_noBareRel : noBareRelLabelProg lkSfV3AdMid23X64AllCode = true := by
  t_kernel_rfl

theorem lkSfV3AdPost68X64Code_abiClean : abiClean lkSfV3AdPost68X64AllCode = true := by
  have h0 : abiClean lkSfV3AdPost68X64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV3AdPost68X64_g1_code = true := by t_kernel_rfl
  have h2 : abiClean lkSfV3AdPost68X64_g2_code = true := by t_kernel_rfl
  have h3 : abiClean lkSfV3AdPost68X64_g3_code = true := by t_kernel_rfl
  have h4 : abiClean lkSfV3AdPost68X64_g4_code = true := by t_kernel_rfl
  have h5 : abiClean lkSfV3AdPost68X64_g5_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0
    (lkSfV2AdX64_abiClean_append _ _ h1
      (lkSfV2AdX64_abiClean_append _ _ h2
        (lkSfV2AdX64_abiClean_append _ _ h3
          (lkSfV2AdX64_abiClean_append _ _ h4 h5))))

theorem lkSfV3AdPost68X64Code_noBareRel :
    noBareRelLabelProg lkSfV3AdPost68X64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV3AdPost68X64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV3AdPost68X64_g1_code = true := by t_kernel_rfl
  have h2 : noBareRelLabelProg lkSfV3AdPost68X64_g2_code = true := by t_kernel_rfl
  have h3 : noBareRelLabelProg lkSfV3AdPost68X64_g3_code = true := by t_kernel_rfl
  have h4 : noBareRelLabelProg lkSfV3AdPost68X64_g4_code = true := by t_kernel_rfl
  have h5 : noBareRelLabelProg lkSfV3AdPost68X64_g5_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0
    (lkSfV2AdX64_noBareRel_append _ _ h1
      (lkSfV2AdX64_noBareRel_append _ _ h2
        (lkSfV2AdX64_noBareRel_append _ _ h3
          (lkSfV2AdX64_noBareRel_append _ _ h4 h5))))

theorem lkSfV3EntryX64Code_abiClean : abiClean lkSfV3EntryX64AllCode = true := by
  have h0 : abiClean lkSfV3EntryX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV3EntryX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

theorem lkSfV3EntryX64Code_noBareRel : noBareRelLabelProg lkSfV3EntryX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV3EntryX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV3EntryX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

end

/-! ## 9. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV3DecExterns
#assert_std3 lkSfV3DecMod
#assert_std3 lkSfV3DecMod_fns_wf
#assert_std3 lkSfV3AdPre12_fns
#assert_std3 lkSfV3AdPre12Mod
#assert_std3 lkSfV3AdPre12Mod_fns_wf
#assert_std3 lkSfV3IndTcWrapExterns
#assert_std3 lkSfV3IndTcWrapMod
#assert_std3 lkSfV3IndTcWrapMod_fns_wf
#assert_std3 lkSfV3AdMid23_fns
#assert_std3 lkSfV3AdMid23Mod
#assert_std3 lkSfV3AdMid23Mod_fns_wf
#assert_std3 lkSfV3AdPost68_fns
#assert_std3 lkSfV3AdPost68Mod
#assert_std3 lkSfV3AdPost68Mod_fns_wf
#assert_std3 lkSfV3IndEntryExterns
#assert_std3 lkSfV3IndEntryMod
#assert_std3 lkSfV3IndEntryMod_fns_wf
#assert_std3 lkSfV3GuardCb_fns
#assert_std3 lkSfV3GuardCbExterns
#assert_std3 lkSfV3GuardCbMod
#assert_std3 lkSfV3GuardCbMod_fns_wf
#assert_std3 lkSfV3EntryAll_fns
#assert_std3 lkSfV3EntryAllExterns
#assert_std3 lkSfV3EntryAllMod
#assert_std3 lkSfV3EntryAllMod_fns_wf
#assert_std3 lkSfV3DecX64Ext0
#assert_std3 lkSfV3DecX64Cert
#assert_std3 lkSfV3DecX64Cert.exportedExt
#assert_std3 lkSfV3AdPre12X64Cert
#assert_std3 lkSfV3AdPre12X64Cert_code_eq
#assert_std3 lkSfV3AdMid23X64Cert
#assert_std3 lkSfV3AdMid23X64Cert_code_eq
#assert_std3 lkSfV3AdPost68X64Cert
#assert_std3 lkSfV3AdPost68X64Cert_code_eq
#assert_std3 lkSfV3IndTcWrapBoundOf
#assert_std3 lkSfV3IndTcWrapX64Ext0
#assert_std3 lkSfV3IndTcWrapX64Cert
#assert_std3 lkSfV3IndTcWrapX64Cert.exportedExt
#assert_std3 lkSfV3IndEntryBoundOf
#assert_std3 lkSfV3IndEntryX64Ext0
#assert_std3 lkSfV3IndEntryX64Cert
#assert_std3 lkSfV3IndEntryX64Cert.exportedExt
#assert_std3 lkSfV3GuardCbBoundOf
#assert_std3 lkSfV3GuardCbX64Ext0
#assert_std3 lkSfV3GuardCbX64Cert
#assert_std3 lkSfV3GuardCbX64Cert.exportedExt
#assert_std3 lkSfV3EntryFnAddrSyms
#assert_std3 lkSfV3EntryX64Ctx
#assert_std3 lkSfV3EntryBoundOf
#assert_std3 lkSfV3EntryX64Ext0
#assert_std3 lkSfV3EntryX64Cert
#assert_std3 lkSfV3EntryX64Cert_code_eq
#assert_std3 lkSfV3AdPre12Mod_fns_slice
#assert_std3 lkSfV3AdMid23Mod_fns_slice
#assert_std3 lkSfV3AdPost68Mod_fns_slice
#assert_std3 lkSfV3AdPre12X64Cert_bound_eq
#assert_std3 lkSfV3AdMid23X64Cert_bound_eq
#assert_std3 lkSfV3AdPost68X64Cert_bound_eq
#assert_std3 lkSfV3EntryX64Cert_bound_eq
#assert_std3 lkSfV3IndTcWrap_le_v2_bounds
#assert_std3 lkSfV3Guard_bound_le
#assert_std3 lkSfV3AdCb_bound_le
#assert_std3 lkSfV3IndEntry_bound_le
#assert_std3 lkSfV3AdMid23_adCb_bounds
#assert_std3 lkSfV3AdMid23_addInd_bound_le
#assert_std3 lkSfV3SyncX64PlainCert_sub
#assert_std3 lkSfV3CbCoreX64Cert_sub
#assert_std3 lkSfV3AccelCbX64Cert_sub
#assert_std3 lkSfV3DecX64Code_abiClean
#assert_std3 lkSfV3DecX64Code_noBareRel
#assert_std3 lkSfV3IndTcWrapX64Code_abiClean
#assert_std3 lkSfV3IndTcWrapX64Code_noBareRel
#assert_std3 lkSfV3IndEntryX64Code_abiClean
#assert_std3 lkSfV3IndEntryX64Code_noBareRel
#assert_std3 lkSfV3GuardCbX64Code_abiClean
#assert_std3 lkSfV3GuardCbX64Code_noBareRel
#assert_std3 lkSfV3AdPre12X64Code_abiClean
#assert_std3 lkSfV3AdPre12X64Code_noBareRel
#assert_std3 lkSfV3AdMid23X64Code_abiClean
#assert_std3 lkSfV3AdMid23X64Code_noBareRel
#assert_std3 lkSfV3AdPost68X64Code_abiClean
#assert_std3 lkSfV3AdPost68X64Code_noBareRel
#assert_std3 lkSfV3EntryX64Code_abiClean
#assert_std3 lkSfV3EntryX64Code_noBareRel

end LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
