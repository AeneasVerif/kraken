/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafWitness
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
import LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileSfImgBuilt
import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
import LeanQbeTest.T.Lk4fSingleFileKissatImgChk3
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgLit
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk1
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgChk3
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Universal Arbitrary-File Headroom-7 `LkSfTc7StepLeaf` X64 Convergence Leaf Test
(`LeanQbeTest.T.Lk4fSingleFileUnivTc7StepX64`)

Strictly X64-isolated leaf convergence test (`checkEnvNoArm`, `0` `public import` per `[M6]`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `checkAllowedAxioms`, compile-time `isForall = false` guards, `0` `sorry`, `0`
`maxHeartbeats`) directly constructing `MR 94`'s **`LkSfTc7StepLeaf`** for ANY arbitrary valid
single-file input `bs` (`∀ bs`, NOT restricted to `bs_kissat`) and plugging it straight into the
real `1,398`-fn Kissat x86-64 `RoCodeImage` (`Amd64.Native.byteSemRoRel`):

1. **Unconditional `0`-Hyp Leaf 1 (`univTc7X64EmitLeaf_uncond`):**
   closes all `5/5` fields of `LkSfX64EmitLeaf` via `MR 70` + `MR 100` (`kissat1398Img`).
2. **Direct Universal Arbitrary-File `LkSfTc7StepLeaf` Constructors:**
   - `mkLkSfTc7StepLeaf_univ_x64` (from `LkSfUnivTc7X64Leaf`: Track-3 `SfUnivModeVNonIndWiring`,
     `SfUnivNonIndSemStep` [`0` obligations on `quotDecl`!], and `SfUnivIndBridgeStd`),
   - `mkLkSfTc7StepLeaf_univ_loops8_x64` (directly from `SfUnivIndLoops8Wiring`: `SfNestedInner7`
     + `SfIndNonLoopStages6` + `SfIndLoopOkObligs8`, plus Track-3 `SfUnivModeVNonIndWiring`),
   both instantiating `ExtraInv := sfUnivTc7ExtraInv` (`SfMetaInd7GEnvExtraInv sfUnivGEnvIndInv`,
   i.e., `SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`) and unconditional `0`-hyp
   `hExtra0 := sfUnivTc7ExtraInv_empty`.
3. **Universal Arbitrary-File X64 `byteSemRoRel` Capstone
   (`kraken_x64_leankernel_univ_sound_of_indAndWire`):**
   consumes ONLY `hSafe` (Leaf 2) and `hTc7Univ` (Leaf 3 parameterized over Track 3 + inductive
   interfaces) to deliver BOTH universal `∀ bs mv : List UInt8` `Amd64.Native.byteSemRoRel`
   soundness AND zero-policy concrete `#[bs_kissat, mv_kissat]` soundness on `kissat1398Img`.
4. **Standalone `0`-Hyp (`isForall = false`) X64 Capstone (`univTc7_x64_zero_hyp`):**
   unites `exists_lkSfNbX64Built_univ_zero_hyp`, `univTc7X64EmitLeaf_uncond`,
   `wit_univTc7_live_loop_false_zero_hyp` (non-vacuous 1-decl `[pDecl]` live loop execution on
   real mapped `Mem 64` advancing `sfUnivTc7ExtraInv`), `sfUnivTc7ExtraInv_empty`, and canonical
   Pass-2 `WithNb` X64 wiring in one `<= std3` `0`-Arm64 module.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSingleFileUnivTc7StepX64

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (SpecVEnv)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile
open Kernel Wp ByteSemBridge FullWpCanon FullWpPlain FullWpL2Api
  KissatWitness NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
  UnivNativeBinSlabIndepBitblast UnivNativeBinSlabIndepAll UnivCanonAxiomsWpBase
  UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWp UnivAddDeclIndWpBase
  UnivSingleFileTopWp UnivSingleFileModeVWp UnivArenaDriverWpBase UnivArenaDriverWpExt
  UnivArenaDriverWpPlain UnivArenaTotalSafetyWpBase UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
  UnivPolicyEnforceWpArena UnivModeVTotalSafeGates UnivModeVTotalSafeCb UnivModeVTotalSafeAll
  UnivMetaIndPreserveBase UnivTcFullCicBase UnivTcFullCicCastEnv
  UnivArenaTotalSafetyWpLoop UnivSafeSnapPrepBase UnivSafeSnapPrepTop
  UnivTcEnvBridgeBase UnivTcEnvBridgeKissatPol UnivTcEnvBridgeTop
  UnivLoopCastB7Base UnivLoopCastB7Arena UnivTc7StepLeafBase UnivTc7StepLeafNonInd
  UnivTc7StepLeafTop UnivTc7StepLeafWitness
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivModeVTotalSafeBase hiding sfSafeEnvInv sfSafeEnvInv_empty
open UnivAddDeclIndWp (lkAddDeclFullEntrySpec lkAddDeclFullBodySpec)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
  LeanQbeTest.T.Lk4fSingleFileX64RtCert LeanQbeTest.T.Lk4fSingleFileX64TcPlan
  LeanQbeTest.T.Lk4fSingleFileX64TcFlat LeanQbeTest.T.Lk4fSingleFileX64AdCert
  LeanQbeTest.T.Lk4fSingleFileX64Emit LeanQbeTest.T.Lk4fSingleFileSoundCommon
  LeanQbeTest.T.Lk4fSingleFileRoImgExistBase LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
  LeanQbeTest.T.Lk4fSingleFileSfImgBuilt LeanQbeTest.T.Lk4fSingleFileKissatImgNb
  LeanQbeTest.T.Lk4fSingleFileKissatImg1398Chunks LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
  LeanQbeTest.T.Lk4fSingleFileKissatImgLit LeanQbeTest.T.Lk4fSingleFileKissatImgChk0
  LeanQbeTest.T.Lk4fSingleFileKissatImgChk1 LeanQbeTest.T.Lk4fSingleFileKissatImgChk2
  LeanQbeTest.T.Lk4fSingleFileKissatImgChk3

/-! ## 0. Strict Arm64-Isolation Guard & Real `1,398`-Fn Kissat Image Chaining -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileUnivTc7StepX64"

x64_ro_chain_image_p kissat1398Img := kissat1398Code
  from kissat1398Chunks
  with
    [ chkK0, chkK1, chkK2, chkK3, chkK4, chkK5, chkK6, chkK7, chkK8, chkK9, chkK10, chkK11, chkK12
    , chkK13, chkK14, chkK15, chkK16, chkK17, chkK18, chkK19, chkK20, chkK21, chkK22, chkK23
    , chkK24, chkK25, chkK26, chkK27, chkK28, chkK29, chkK30, chkK31, chkK32, chkK33, chkK34
    , chkK35, chkK36, chkK37, chkK38, chkK39, chkK40, chkK41, chkK42, chkK43, chkK44, chkK45
    , chkK46, chkK47, chkK48, chkK49, chkK50, chkK51, chkK52, chkK53, chkK54, chkK55, chkK56
    , chkK57, chkK58, chkK59, chkK60, chkK61, chkK62, chkK63, chkK64, chkK65, chkK66, chkK67
    , chkK68, chkK69, chkK70, chkK71, chkK72, chkK73, chkK74, chkK75, chkK76, chkK77, chkK78
    , chkK79, chkK80, chkK81, chkK82, chkK83, chkK84, chkK85, chkK86, chkK87, chkK88, chkK89
    , chkK90, chkK91, chkK92, chkK93, chkK94, chkK95, chkK96, chkK97 ]
  ro chkK98 pack kissatPack imgLit kissatLit using kissatMeta
  (sorted := kissatSorted) exports kissatRoExports rodata kissatTableRoDefs
  proof kissat1398Code_eq_chunks_flatten
  (symsA := lkSfAllFnAddrSyms) (symsB := ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"])

private theorem u_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem u_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem u_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem u_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem u_nbDisjL1 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
  rw [u_rtNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfRtLiveFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  rw [List.contains_iff_mem.mpr hmem] at h1; cases h1

private theorem u_nbDisjL2Plain :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  rw [congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq, u_tcSccNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfTcSccFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  rw [List.contains_iff_mem.mpr hmem] at h1; cases h1

private theorem u_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of u_rtNames_eq u_tcSccNames_eq u_indNames_eq u_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem u_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by t_kernel_rfl

private theorem u_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq u_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert u_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of u_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of u_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem u_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of u_tcSccNames_eq hf

private theorem u_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [u_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem u_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

/-! ## 1. Unconditional `0`-Hyp Leaf 1 (`LkSfX64EmitLeaf`) & Pass-2 `WithNb` Wiring -/

/-- Exact `16`-fn `NativeBinCb` x86-64 directive-stream equality (`MR 70` = `MR 100`). -/
theorem u_kissatNbCode_eq : kissatNbCode = Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code := by
  t_kernel_rfl

/-- Exact `1,398`-fn x86-64 directive-stream equality (`kissat1398Code = lkSfNbAllX64Code`). -/
theorem u_kissat1398Code_eq :
    kissat1398Code = Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code := by
  dsimp only [kissat1398Code, Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code]
  rw [Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode_eq_cert]
  exact congrArg (fun c => lkSfX64AllCode ++ c ++ NativeBvSolve.bvSolveNativeCert.code)
    u_kissatNbCode_eq

/-- Unconditional unfolding bridge from `Kissat1398RoBuilt` to `lkSfNbX64Built`. -/
theorem u_kissat1398RoBuilt_to_lkSfNbX64Built :
    ∀ img : RoCodeImage,
      Kissat1398RoBuilt img → Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img := by
  intro img ⟨hAsm, hVal, hNx, hConf, hSf, hPos⟩
  exact ⟨u_kissat1398Code_eq ▸ hAsm, hVal, hNx, hConf, hSf, hPos⟩

/-- Exact `MR 94` Leaf-1 x86-64 emit-leaf structure (`LkSfX64EmitLeaf`). -/
structure LkSfX64EmitLeaf : Prop where
  hBuiltOfKissat : ∀ img : RoCodeImage,
    Kissat1398RoBuilt img → Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img
  hBinEq : Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin = bvSolveVerifiedBin
  hCsEq : ∀ Γp Γn roS,
    Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec Γp Γn roS =
      sfModeVAndNbCodeSpec Γp Γn roS
  hExtDisj : ∀ p ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0,
    p.1.1 ∉ lkSfNativeBinMod.fns.map Fn.name
  hCodeAddrs : ∀ roS,
    Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS → LkSfCodeAddrsNonNull roS

/-- Unconditional `0`-hyp (`isForall = false`) discharge of all `5/5` fields of
`LkSfX64EmitLeaf`. -/
theorem univTc7X64EmitLeaf_uncond : LkSfX64EmitLeaf where
  hBuiltOfKissat := u_kissat1398RoBuilt_to_lkSfNbX64Built
  hBinEq := rfl
  hCsEq := fun _ _ _ => rfl
  hExtDisj := Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0_disj
  hCodeAddrs := fun _ h => Lk4fSingleFileNativeBinX64Emit.lkSfNbCodeAddrsNonNull_to_base h

/-- `0`-hypothesis kernel existence of the real `1,398`-fn Kissat x86-64 `RoCodeImage`. -/
theorem exists_lkSfNbX64Built_univ_zero_hyp :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true := by
  have hb := kissat1398Img.built6
  have hK : Kissat1398RoBuilt kissat1398Img.roImg :=
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
  refine ⟨kissat1398Img.roImg, hK, u_kissat1398RoBuilt_to_lkSfNbX64Built _ hK, ?_, rfl, rfl⟩
  have hr : kissat1398Img.roImg.roRelocs = kissatPack.roRelocs := hb.2.2.2.2.2.2.2.2
  rw [hr]; rfl

/-- Bridges `LkSfCodeAddrsNonNull roS` directly into `SfSnapRoAddrs roS`. -/
theorem exists_sfSnapRoAddrs_univ {roS : RoState} (h : LkSfCodeAddrsNonNull roS) :
    Nonempty (SfSnapRoAddrs roS) := by
  obtain ⟨pWhnf, hWhnf, _⟩ := h "lk_sf_ind_whnf" (by decide)
  obtain ⟨pInf, hInf, _⟩ := h "lk_sf_ind_infer" (by decide)
  obtain ⟨pIChk, hIChk, _⟩ := h "lk_sf_ind_check" (by decide)
  obtain ⟨pIEs, hIEs, _⟩ := h "lk_sf_ind_ensure_sort" (by decide)
  obtain ⟨pIEt, hIEt, _⟩ := h "lk_sf_ind_ensure_type" (by decide)
  obtain ⟨pIDeq, hIDeq, _⟩ := h "lk_sf_ind_is_def_eq" (by decide)
  obtain ⟨pChk, hChk, _⟩ := h "lk_sf_ad_check" (by decide)
  obtain ⟨pES, hES, _⟩ := h "lk_sf_ad_ensure_sort" (by decide)
  obtain ⟨pIP, hIP, _⟩ := h "lk_sf_ad_is_prop" (by decide)
  obtain ⟨pDE, hDE, _⟩ := h "lk_sf_ad_is_def_eq" (by decide)
  obtain ⟨pAI, hAI, _⟩ := h "lk_sf_ad_add_inductive" (by decide)
  obtain ⟨pCb, hCb, _⟩ := h "lk_sf_mode_v_cb" (by decide)
  obtain ⟨pExec, hExec, _⟩ := h "lk_sf_corevm_exec_cb" (by decide)
  exact ⟨⟨⟨pChk, pES, pIP, pDE, pAI, hChk, hES, hIP, hDE, hAI⟩,
    ⟨pWhnf, pInf, pIChk, pIEs, pIEt, pIDeq, hWhnf, hInf, hIChk, hIEs, hIEt, hIDeq⟩,
    pCb, pExec, hCb, hExec⟩⟩

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-- Unconditional `0`-hypothesis `hpolyBv` discharge directly on
`Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin`. -/
theorem u_hpolyBv_emit_zero_hyp :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
          b0 b1 workCap rc := by
  rw [univTc7X64EmitLeaf_uncond.hBinEq]
  exact bvSolve_universal_alignedSlabIndep

/-- Canonical Pass-1 `Γplain` for the x86-64 SingleFile stack. -/
def uΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

/-- Canonical Pass-1 `Γnb` for `lkSfNativeBinMod`. -/
def uΓnb (bins : List VerifiedNativeBin) : RoState → Env :=
  fun roS => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS bins

/-- Canonical Pass-2 `Γ` (`sfCanonΓWithNb`) dispatching Mode-V and NativeBin callbacks. -/
def uΓwithNb (bins : List VerifiedNativeBin) : RoState → Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) bins

/-- `0`-hypothesis `LkSf5StageWpHypWithAddrs` discharge for `uΓwithNb`. -/
theorem u_hwp_withNb (bins : List VerifiedNativeBin) :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule uΓplain (uΓwithNb bins)
      (lkSfCoreVmCodeSpec uΓplain) (sfModeVAndNbCodeSpec uΓplain (uΓnb bins))
      (lkSfIndCodeSpec (uΓwithNb bins)) (lkSfAdCodeSpec uΓplain (uΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  let ok := sfCanonΓWithNb_ok u_canonDeps bins
  { hnoexPlain := ok.hnoexPlain, hnoex := ok.hnoex
    hL1Plain := fun roS hc _ => ok.hL1Plain roS hc
    hL1bPlain := fun roS hc _ => ok.hL1bPlain roS hc
    hL2PlainRef := fun roS hc _ => ok.hL2PlainRef roS hc
    hSyncPlain := fun roS _ _ => ok.hSyncPlain roS, hModeV := fun roS _ _ => ok.hModeV roS
    hL1 := fun roS hc _ => ok.hL1 roS hc, hL1b := fun roS hc _ => ok.hL1b roS hc
    hL2Ref := fun roS hc _ => ok.hL2Ref roS hc, hL3aPre := fun roS hc _ => ok.hL3aPre roS hc
    hL3aPost := fun roS hc _ => ok.hL3aPost roS hc, hL3bPre := fun roS hc _ => ok.hL3bPre roS hc
    hL3bPost := fun roS hc _ => ok.hL3bPost roS hc
    hbody := fun hmem roS hc _ => ok.hbody hmem roS hc }

/-- `0`-hypothesis `hwpNb` discharge for `uΓnb bins`. -/
theorem u_hwpNb (bins : List VerifiedNativeBin) (roS : RoState) :
    ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, uΓnb bins roS g.name g.as g.rs xs m P E →
        Func.wpRoInd roS (uΓnb bins roS) (lkSfNativeBinsCodeSpec roS bins) g.body xs m P E :=
  sfNativeBinPlainΓ_wpNb roS bins u_nbDisjL1 u_nbDisjL2Plain

/-- `0`-hypothesis `hnbExtAgree` discharge for `uΓnb bins` vs `uΓplain`. -/
theorem u_hnbExtAgree (bins : List VerifiedNativeBin) (roS : RoState) {g : Sym}
    (hg : g ∉ lkSfNativeBinMod.fns.map Fn.name) {as bs : List Ty} :
    ∀ xs m Q X, uΓnb bins roS g as bs xs m Q X → uΓplain roS g as bs xs m Q X :=
  fun xs m Q X h => sfNativeBinPlainΓ_extAgree roS bins hg xs m Q X h

/-! ## 2. Exact `MR 94` `LkSfSafeSnapLeaf` & `LkSfTc7StepLeaf` + Universal X64 Constructors -/

/-- Exact `MR 94` Leaf-2 total-safety convergence slot (`LkSfSafeSnapLeaf`). -/
structure LkSfSafeSnapLeaf (roS : RoState) : Type 1 where
  S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]
  S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]
  hInM : SpecMono S_declIn
  hOutM : SpecMono S_declOut
  hDeclOut :
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks" S_declOut
  hSafePlainIn : ∀ (slabPtr : BitVec 64),
    SfDeclStepTotalSafe S_declIn (fun _ => True)
      LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv
      sfSnapTcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False)
  hSafePlainOut : ∀ (slabPtr : BitVec 64),
    SfDeclStepTotalSafe S_declOut (fun _ => True)
      LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv
      sfSnapTcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False)
  hSafeMvIn : ∀ (mv : List UInt8) (slabPtr pCb pExec blk rsl ev roH pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    roS.codeAddr "lk_sf_mode_v_cb" = some pCb →
    roS.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
    blk ≠ 0#64 → univDecodeModeVBlobPure mv = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_declIn (fun _ => True) sfSnapEnvInv sfSnapTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec
        pes mvM)
      (fun q => q = blk ∨ q = pins)
  hSafeMvOut : ∀ (mv : List UInt8) (slabPtr pCb pExec blk rsl ev roH pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    roS.codeAddr "lk_sf_mode_v_cb" = some pCb →
    roS.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
    blk ≠ 0#64 → univDecodeModeVBlobPure mv = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_declOut (fun _ => True) sfSnapEnvInv sfSnapTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec
        pes mvM)
      (fun q => q = blk ∨ q = pins)

/-- Exact `MR 94` Leaf-3 headroom-7 `CastB7` step-soundness slot (`LkSfTc7StepLeaf`, verbatim
signature from `Lk4fSingleFileKissatUncondWire.lean:600-610`). -/
structure LkSfTc7StepLeaf
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]) : Type 1 where
  ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
    LkEnv → SpecVEnv → Prop
  hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {}
    LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty
  hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
    SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 ExtraInv sfTcStateInitMem
      (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks

/-- **Clean Universal Arbitrary-File X64 Leaf-3 Interface (`LkSfUnivTc7X64Leaf`):**
packages ONLY the exact Track-3 (`SfUnivModeVNonIndWiring`), minimal non-inductive semantic step
(`SfUnivNonIndSemStep`, `0` obligations on `quotDecl`), `.inductDecl` bridge (`SfUnivIndBridgeStd`,
constructible directly from `SfIndCoreEntry7Bundle` or `SfNestedInner7` + `SfIndNonLoopStages6` +
`SfIndLoopOkObligs8`), and hook spec-implication slots on the real x86-64 SingleFile modules! -/
structure LkSfUnivTc7X64Leaf (roS : RoState)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]) : Type 1 where
  Γext : Env
  Γcb : Env
  Ψ : RoState → CodeSpecEnv
  Ψtc : CodeSpecEnv
  hΨm : ∀ roS', CodeSpecMono (Ψ roS')
  hcs : CodeSpec.Conforms roS (lkAddDeclIndFullEnv Γext Ψ roS) (Ψ roS)
  wiring : ∀ slabPtr envRaw : BitVec 64,
    SfUnivModeVNonIndWiring lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      roS Γext Γcb Ψ Ψtc slabPtr 0#64 envRaw sfTcStateInitMem
  hSem : SfUnivNonIndSemStep
  indBridge : ∀ slabPtr envRaw : BitVec 64,
    SfUnivIndBridgeStd Γext Ψ roS slabPtr 0#64 envRaw sfTcStateInitMem
  hIn : ∀ xs m Q, S_declIn xs m Q (fun _ _ _ _ => False) →
    lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullEntrySpec Γext Ψ roS) xs m Q (fun _ _ _ _ => False)
  hOut : ∀ xs m Q,
    lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
      (lkAddDeclFullBodySpec Γext Ψ roS) xs m Q (fun _ _ _ _ => False) →
    S_declOut xs m Q (fun _ _ _ _ => False)

/-- **Direct Universal Arbitrary-File `LkSfTc7StepLeaf` Constructor
(`mkLkSfTc7StepLeaf_univ_x64`):**
constructs `MR 94`'s `LkSfTc7StepLeaf` with `ExtraInv := sfUnivTc7ExtraInv` (`SfMetaIndState7 ∧
GEnvIndState boundedHierarchy8`), unconditional `0`-hyp `hExtra0 := sfUnivTc7ExtraInv_empty`, and
`hStep := sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire`! -/
def mkLkSfTc7StepLeaf_univ_x64 {roS : RoState}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (u : LkSfUnivTc7X64Leaf roS S_declIn S_declOut) :
    LkSfTc7StepLeaf S_declIn S_declOut where
  ExtraInv := sfUnivTc7ExtraInv
  hExtra0 := sfUnivTc7ExtraInv_empty
  hStep := fun slabPtr _hooks envRaw _stRaw _declsPtr =>
    sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire u.hΨm u.hcs u.hIn u.hOut
      (u.wiring slabPtr envRaw) u.hSem (u.indBridge slabPtr envRaw)

/-- **Direct `SfNestedInner7` + `SfIndNonLoopStages6` + `SfIndLoopOkObligs8` → `LkSfTc7StepLeaf`
Constructor (`mkLkSfTc7StepLeaf_univ_loops8_x64`):** builds `LkSfTc7StepLeaf` directly from
`SfUnivIndLoops8Wiring` + Track-3 `SfUnivModeVNonIndWiring` + `SfUnivNonIndSemStep`! -/
def mkLkSfTc7StepLeaf_univ_loops8_x64 {roS : RoState}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (Γext Γcb : Env) (Ψ : RoState → CodeSpecEnv) (Ψtc : CodeSpecEnv)
    (hΨm : ∀ roS', CodeSpecMono (Ψ roS'))
    (hcs : CodeSpec.Conforms roS (lkAddDeclIndFullEnv Γext Ψ roS) (Ψ roS))
    (wiring : ∀ slabPtr envRaw : BitVec 64,
      SfUnivModeVNonIndWiring lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
        roS Γext Γcb Ψ Ψtc slabPtr 0#64 envRaw sfTcStateInitMem)
    (hSem : SfUnivNonIndSemStep)
    (hL8 : ∀ slabPtr envRaw : BitVec 64,
      SfUnivIndLoops8Wiring Γext Ψ roS slabPtr 0#64 envRaw)
    (hIn : ∀ xs m Q, S_declIn xs m Q (fun _ _ _ _ => False) →
      lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ roS) xs m Q (fun _ _ _ _ => False))
    (hOut : ∀ xs m Q,
      lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ roS) xs m Q (fun _ _ _ _ => False) →
      S_declOut xs m Q (fun _ _ _ _ => False)) :
    LkSfTc7StepLeaf S_declIn S_declOut :=
  mkLkSfTc7StepLeaf_univ_x64
    ⟨Γext, Γcb, Ψ, Ψtc, hΨm, hcs, wiring, hSem,
      fun slabPtr envRaw => sfUnivIndBridgeStd_of_nestedAndLoops8 hΨm hcs (hL8 slabPtr envRaw),
      hIn, hOut⟩

/-! ## 3. Universal Arbitrary-File X64 `byteSemRoRel` Capstone -/

/-- **End-to-End `1,398`-Fn X64 Mode-V `byteSemRoRel` Spec from `hSafe` + Universal
`LkSfTc7StepLeaf` (`wire_nbX64_spec_univ_of_2leaves`):** Leaf 1 (`univTc7X64EmitLeaf_uncond`) is
already `0`-hyp discharged! -/
theorem wire_nbX64_spec_univ_of_2leaves
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS → LkSfSafeSnapLeaf roS)
    (hTc7 : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS),
      LkSfTc7StepLeaf (hSafe roS hc hA).S_declIn (hSafe roS hc hA).S_declOut) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) := by
  let bins := [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin]
  have hCsFun : Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec uΓplain (uΓnb bins) =
      sfModeVAndNbCodeSpec uΓplain (uΓnb bins) :=
    funext fun roS => univTc7X64EmitLeaf_uncond.hCsEq uΓplain (uΓnb bins) roS
  have hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule uΓplain (uΓwithNb bins)
      (lkSfCoreVmCodeSpec uΓplain)
      (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec uΓplain (uΓnb bins))
      (lkSfIndCodeSpec (uΓwithNb bins))
      (lkSfAdCodeSpec uΓplain (uΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) := by
    rw [hCsFun]; exact u_hwp_withNb bins
  exact Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
    uΓplain (uΓnb bins) (uΓwithNb bins) hwp
    (fun roS _ _ => u_hwpNb bins roS)
    (fun roS p hp => u_hnbExtAgree bins roS (univTc7X64EmitLeaf_uncond.hExtDisj p hp))
    u_hpolyBv_emit_zero_hyp
    Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
    lk_sf_check_arena_native.body u_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen)
    sfUnivModeVArenaDomChecked_implies_arenaDom
    fun roS hc hA ins hdom inBufs scrBufs hin hscr hnwi _ m hm _ => by
      obtain ⟨ra⟩ := exists_sfSnapRoAddrs_univ (univTc7X64EmitLeaf_uncond.hCodeAddrs roS hA)
      let sl := hSafe roS hc hA
      let tc7 := hTc7 roS hc hA
      by_cases hmv0 : (inBufs[1]!).1 = 0#64
      · exact lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
          (MvTcInv := sfSafeMvTcInv) u_canonDeps u_budgetApi u_tcSub_l2 roS bins
          (Env.le_refl _) u_rtNames_nodup (by decide) (by decide)
          sl.hInM sl.hOutM sl.hDeclOut hdom hin hscr hnwi
          (fun _ => ra.hCb) (fun _ => ra.hExec) hm
          LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty
          sfSnapTcInv_init (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
          (fun _ => sl.hSafePlainIn (scrBufs[0]!).1)
          (fun _ => sl.hSafePlainOut (scrBufs[0]!).1)
          (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
          tc7.hExtra0 tc7.hStep
      · exact lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
          u_canonDeps u_budgetApi u_tcSub_l2 roS bins (Env.le_refl _)
          u_rtNames_nodup (by decide) (by decide)
          sl.hInM sl.hOutM sl.hDeclOut hdom hin hscr hnwi
          (fun _ => ra.hCb) (fun _ => ra.hExec) hm
          sfSnapEnvInv_empty sfSnapTcInv_init
          (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
          (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
          (fun _ blk rsl ev roH pm cw cs pins np pes mvM hblk hdec h1 h256 hpins hlen =>
            sl.hSafeMvIn ins[1]! (scrBufs[0]!).1 ra.pCb ra.pExec blk rsl ev roH pm cw cs pins np
              pes mvM ra.hCb ra.hExec hblk hdec h1 h256 hpins hlen)
          (fun _ blk rsl ev roH pm cw cs pins np pes mvM hblk hdec h1 h256 hpins hlen =>
            sl.hSafeMvOut ins[1]! (scrBufs[0]!).1 ra.pCb ra.pExec blk rsl ev roH pm cw cs pins np
              pes mvM ra.hCb ra.hExec hblk hdec h1 h256 hpins hlen)
          tc7.hExtra0 tc7.hStep

/-- **HEADLINE UNIVERSAL ARBITRARY-FILE X64 `byteSemRoRel` SOUNDNESS CAPSTONE
(`kraken_x64_leankernel_univ_sound_of_indAndWire`, `<= std3`):**
closes Leaf 1 unconditionally (`univTc7X64EmitLeaf_uncond`) and instantiates Leaf 3 via
`mkLkSfTc7StepLeaf_univ_x64` (`sfUnivTc7ExtraInv` + `sfUnivTc7ExtraInv_empty` +
`sfLoopStepSoundCastB7Step_univ_weaken_of_indAndWire`), delivering BOTH universal
`∀ bs mv : List UInt8` `Amd64.Native.byteSemRoRel` soundness AND zero-policy concrete
`#[bs_kissat, mv_kissat]` soundness on the real `1,398`-fn Kissat x86-64 `RoCodeImage`! -/
theorem kraken_x64_leankernel_univ_sound_of_indAndWire
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS → LkSfSafeSnapLeaf roS)
    (hTc7Univ : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS),
      LkSfUnivTc7X64Leaf roS (hSafe roS hc hA).S_declIn (hSafe roS hc hA).S_declOut) :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
      -- 1. Universal `∀ bs mv : List UInt8` Mode-V `byteSemRoRel` soundness:
      (img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) ∧
        img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
        (∀ (bs mv : List UInt8) (obs : NativeObs),
          bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
          8 ≤ mv.length →
          (∀ tl rest, univDecU64 mv = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
            tl ≤ mv.length) →
          sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs →
          img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
            #[bs, mv] obs →
          obs.rc = 0#64 →
            ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : SpecVEnv),
              sfDecodeFilePure bs = some ds ∧
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
              (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
                ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))) ∧
      -- 2. Concrete `#[bs_kissat, mv_kissat]` Mode-V soundness with ZERO policy hypothesis!
      (∀ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[bs_kissat, mv_kissat] obs →
        obs.rc = 0#64 →
          ∃ (budSub' bud' : VBudget)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : SpecVEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))) := by
  obtain ⟨img, hK, hbuilt, hRel, hTbl, hTrig⟩ := exists_lkSfNbX64Built_univ_zero_hyp
  have hSpecStep := wire_nbX64_spec_univ_of_2leaves img hbuilt hSafe
    (fun roS hc hA => mkLkSfTc7StepLeaf_univ_x64 (hTc7Univ roS hc hA))
  have hSpecLegacy : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecStep.1, Amd64.Native.byteSemRoRel.wp_mono
      (fun ins obs _ h => sfUnivStepNativePostCastB_to_sfUnivNativePostCastB h) hSpecStep.2⟩
  have hCor : ∀ (bs mv : List UInt8) (obs : NativeObs),
      bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      8 ≤ mv.length →
      (∀ tl rest, univDecU64 mv = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 → tl ≤ mv.length) →
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs →
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
        #[bs, mv] obs →
      obs.rc = 0#64 →
        ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : SpecVEnv),
          sfDecodeFilePure bs = some ds ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧
          LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) := fun bs mv obs hlen h8 htl hpol hret hrc0 =>
    RoCodeImage.post_of_returns hSpecStep (sfUnivModeVArenaDomChecked_of_lens hlen h8 htl)
      hret hpol hrc0
  refine ⟨img, hK, hbuilt, hRel, hTbl, hTrig, ⟨hSpecStep, hSpecLegacy, hCor⟩,
    fun obs hret hrc0 => ?_⟩
  obtain ⟨_, budSub', bud', oc', lkenv', env', _, hwf, htr, hal, hle, hcons⟩ :=
    RoCodeImage.post_of_returns hSpecStep sfUnivModeVArenaDomChecked_bs_mv_kissat hret
      sfUnivStepStreamPolicyOk_kissat_uncond hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcons⟩

/-! ## 4. Standalone `0`-Hypothesis (`isForall = false`) X64 Convergence Coexistence Witness -/

/-- **Standalone `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) X64 +
Universal `Tc7StepLeaf` Coexistence Capstone (`univTc7_x64_zero_hyp`, `<= std3`):**
unites `exists_lkSfNbX64Built_univ_zero_hyp`, `univTc7X64EmitLeaf_uncond`,
`wit_univTc7_live_loop_false_zero_hyp` (non-vacuous 1-decl `[pDecl]` / `[witFalseIndDecl]` live
loop execution on mapped `Mem 64` advancing `sfUnivTc7ExtraInv` and `SfStreamSoundCastB8`),
`sfUnivTc7ExtraInv_empty`, and canonical Pass-2 `WithNb` X64 wiring in ONE `<= std3` `0`-Arm64
module! -/
theorem univTc7_x64_zero_hyp :
    (∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2) ∧
    LkSfX64EmitLeaf ∧
    sfUnivTc7ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {}
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty ∧
    (∃ (m0 : Mem 64) (pDecl : BitVec 64)
      (S_step : Spec [i64, i64, i64, i64, i32, i64] [i32]),
      SpecMono S_step ∧
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3
        [UnivAddIndTotalSafeWitnessBase.witFalseIndDecl] witUnivTc7FalsePrefixInv
        (fun _ _ _ _ => emp) emp (fun _ => True) S_step S_step
        UnivAddIndTotalSafeWitnessBase.witRt 0#64 0#64
        UnivAddIndTotalSafeWitnessBase.witEnv UnivAddIndTotalSafeWitnessBase.witSt 0#64 ∧
      lkSfDeclLoopSpec S_step UnivAddIndTotalSafeWitnessBase.witRt 0#64 0#64
        UnivAddIndTotalSafeWitnessBase.witSt 0#64 0 [pDecl] m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧ SfStreamSoundCastB7Ext (witUnivTc7FalsePrefixInv 1) ∧
          SfStreamSoundCastB7Ext sfUnivTc7ExtraInv ∧ SfStreamSoundCastB8)) ∧
    Sf5StageCanonOk lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      uΓplain (uΓwithNb [bvSolveVerifiedBin])
      (sfCoreVmCodeSpec uΓplain)
      (sfModeVAndNbCodeSpec uΓplain (uΓnb [bvSolveVerifiedBin]))
      (sfIndCodeSpec (uΓwithNb [bvSolveVerifiedBin]))
      (sfAdCodeSpec uΓplain (uΓwithNb [bvSolveVerifiedBin]))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) := by
  obtain ⟨img, hK, hbuilt, hRel, _, _⟩ := exists_lkSfNbX64Built_univ_zero_hyp
  exact ⟨⟨img, hK, hbuilt, hRel⟩, univTc7X64EmitLeaf_uncond, sfUnivTc7ExtraInv_empty,
    wit_univTc7_live_loop_false_zero_hyp, sfCanonΓWithNb_ok u_canonDeps [bvSolveVerifiedBin]⟩

/-! ## 5. Compile-Time `isForall = false`, `checkAllowedAxioms`, & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``univTc7X64EmitLeaf_uncond, ``exists_lkSfNbX64Built_univ_zero_hyp,
             ``univTc7_x64_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``u_kissatNbCode_eq, ``u_kissat1398Code_eq, ``u_kissat1398RoBuilt_to_lkSfNbX64Built
  , ``univTc7X64EmitLeaf_uncond, ``exists_lkSfNbX64Built_univ_zero_hyp
  , ``mkLkSfTc7StepLeaf_univ_x64, ``mkLkSfTc7StepLeaf_univ_loops8_x64
  , ``wire_nbX64_spec_univ_of_2leaves, ``kraken_x64_leankernel_univ_sound_of_indAndWire
  , ``univTc7_x64_zero_hyp ]

#assert_std3 u_kissatNbCode_eq
#assert_std3 u_kissat1398Code_eq
#assert_std3 u_kissat1398RoBuilt_to_lkSfNbX64Built
#assert_std3 LkSfX64EmitLeaf
#assert_std3 univTc7X64EmitLeaf_uncond
#assert_std3 exists_lkSfNbX64Built_univ_zero_hyp
#assert_std3 exists_sfSnapRoAddrs_univ
#assert_std3 u_hpolyBv_emit_zero_hyp
#assert_std3 uΓplain
#assert_std3 uΓnb
#assert_std3 uΓwithNb
#assert_std3 u_hwp_withNb
#assert_std3 u_hwpNb
#assert_std3 u_hnbExtAgree
#assert_std3 LkSfSafeSnapLeaf
#assert_std3 LkSfTc7StepLeaf
#assert_std3 LkSfUnivTc7X64Leaf
#assert_std3 mkLkSfTc7StepLeaf_univ_x64
#assert_std3 mkLkSfTc7StepLeaf_univ_loops8_x64
#assert_std3 wire_nbX64_spec_univ_of_2leaves
#assert_std3 kraken_x64_leankernel_univ_sound_of_indAndWire
#assert_std3 univTc7_x64_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileUnivTc7StepX64
