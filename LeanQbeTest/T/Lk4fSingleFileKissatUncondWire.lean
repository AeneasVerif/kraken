/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop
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
# Wave-E6 Final x86-64 Kissat Unconditional Convergence Wiring
(`LeanQbeTest.T.Lk4fSingleFileKissatUncondWire`)

Strictly X64-isolated leaf convergence capstone (`checkEnvNoArm`, `0` `public import` per M6
leaf-test hygiene, `<= std3`, `100%` direct `#assert_std3`, `checkAllowedAxioms`, compile-time
`isForall = false` guards, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0`
`maxHeartbeats`) wiring all merged Wave-E6 stacks directly into the final x86-64
`Amd64.Native.byteSemRoRel` Kissat unconditional capstone:

1. **Direct `1,398`-Fn Kissat `RoCodeImage` Existence (`RoImgExist`):**
   - `exists_kissat1398_roCodeImage_built6` (`0` hyps, `isForall = false`): chains all `99`
     kernel-checked `DirChunkOk` shards for the real `1,398`-fn Kissat x86-64 `RoCodeImage`.
   - `exists_lkSfX64Built_closed` (`0` hyps): re-exports the `899`-fn SingleFile `RoCodeImage`.
   - `exists_lkSfNbX64Built_of_unfoldBridge`: 1-line `lkSfNbX64Built` unfolding bridge once
     `SF-E2a` exposes `Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built`.
   - `exists_sfSnapRoAddrs_of_codeAddrsNonNull`: bridges `LkSfCodeAddrsNonNull` (`13` callbacks)
     into `UnivSafeSnapPrepBase.SfSnapRoAddrs`.
2. **Unconditional Discharges (`TcEnvBridge` + `KissatGEnv` + `SF-D1b` + `ModeVAccelBridge` +
   `SafeSnapPrep` + `SafeSnapTcTotal`):**
   - `wire_hpolyBv_zero_hyp` & `wire_hpolyBv_emit_of_binEq` (`bvSolve_universal_alignedSlabIndep`),
   - `wire_hwp_withNb`, `wire_hwpNb`, `wire_hnbExtAgree` (`0`-hyp Pass-2 `WithNb` 5-stage wiring),
   - `wire_sfTcSnap7_modeV_withNb_bvSolve_x64` (`sfTcSnap7_modeV_withNb_bvSolve_wiring` on real
     compiled x86-64 `WithNb` modules), `wire_plain_declStepTotalSafe_x64` (`SafeSnapTcTotal`),
     and `wire_hbody_snap3Slots_withNb_x64` (`SafeSnapPrep`).
3. **Exact 3-Leaf Convergence (`kraken_x64_leankernel_kissat_sound_uncond_of_3leaves`):**
   - Consumes ONLY the exact 3 remaining in-flight leaves (`LkSfX64EmitLeaf`, `LkSfSafeSnapLeaf`,
     `LkSfTc7StepLeaf`) wired through `LoopCastB7` (`CastB7` `WithNb` arena capstone) +
     `RoImgExist` + `TcEnvBridge` + `SF-D1b`, delivering BOTH universal `∀ bs mv` soundness AND
     zero-policy concrete `#[bs_kissat, mv_kissat]` soundness on `Amd64.Native.byteSemRoRel`.
4. **Standalone `0`-Hyp Capstone (`kissat_x64_uncond_wire_zero_hyp`, `isForall = false`):**
   - Coexistence proof uniting `exists_kissat1398_roCodeImage_built6`, `exists_lkSfX64Built_closed`,
     `sfUnivStepStreamPolicyOk_kissat_uncond`, `wit_kissat10_crNorm_zero_hyp`,
     `bvSolve_universal_alignedSlabIndep`, `nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp`,
     `sfStrict_modeV_accel_unfold_zero_hyp_witness`, `bvSolveNativeCert ≤ 2048 B`,
     `kissatUnsatExpr.Unsat`, `¬ kissatSatExpr.Unsat`, and `mv_kissat` `12` pins!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatUncondWire

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkHeapDen)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (SpecVEnv)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv (DefEqsLamInvCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
  (SfDeclPolicyOn SfAdOpsRoMatch SfStreamPolicyOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop (lkAddDeclIndFull_addIndSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase (GEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase (DefEqsSynInvB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
  (budKissat10 envKissat10 ocKissat10)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv (lkenvKissat10Mk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (WFStd3CastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TrEnvCastB TcSoundOpsBCast)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7 (PinEntryTuple)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
  (sfTcStateInitMem sfScratchPad sfScratchOwn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV (lkSfModeVArenaSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
  (SfDeclStepTotalSafe sfModeVRootsBag sfPlainHookInv lkDecodeModeVBlkInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll (nvPosModeVDeclStepSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterTcCbClosedEnv sfMasterTcCbMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
  (SfStrictModeVAllClosedBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile
open Kernel ByteSemBridge ConcreteWitnesses FullWpCanon FullWpPlain FullWpL2Api
  KissatWitness NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
  UnivNativeBinSlabIndepBitblast UnivNativeBinSlabIndepAll UnivCanonAxiomsWpBase
  UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWp UnivAddDeclIndWpBase
  UnivSingleFileTopWp UnivSingleFileModeVWp UnivArenaDriverWpExt UnivArenaDriverWpPlain
  UnivArenaTotalSafetyWpBase UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
  UnivPolicyEnforceWpArena UnivKissatPosWit UnivModeVAccelStrictWitness
  UnivModeVTotalSafeAll UnivModeVTotalSafeWitness UnivMetaIndPreserveBase
  UnivLoopCastB7Base UnivLoopCastB7Arena UnivLoopCastB7Witness UnivKissatGEnvWitness
  UnivTcEnvBridgeBase UnivTcEnvBridgeKissatPol UnivTcEnvBridgeTop
  UnivSafeSnapPrepBase UnivSafeSnapPrepTop UnivSafeSnapTcTotalTop UnivSafeSnapTcTotalBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase (SfAdCbAddrs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc (SfIndCbAddrs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll
  (lkSfCheckDeclHooksTotalSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
  (lkExprCheckStructuralSafeSpec)
open Lk4fSingleFileCommon Lk4fSingleFileRoSpec Lk4fSingleFileX64RtCert
  Lk4fSingleFileX64TcPlan Lk4fSingleFileX64TcFlat Lk4fSingleFileX64AdCert
  Lk4fSingleFileX64Emit Lk4fSingleFileSoundCommon Lk4fSingleFileRoImgExistBase
  Lk4fSingleFileRoImgExistElab Lk4fSingleFileSfImgBuilt Lk4fSingleFileKissatImgNb
  Lk4fSingleFileKissatImg1398Chunks Lk4fSingleFileKissatImgMeta Lk4fSingleFileKissatImgLit
  Lk4fSingleFileKissatImgChk0 Lk4fSingleFileKissatImgChk1 Lk4fSingleFileKissatImgChk2
  Lk4fSingleFileKissatImgChk3

/-! ## 0. Strict Arm64-Isolation Guard & Private `1,398`-Fn Shard Chaining -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatUncondWire"

x64_ro_chain_image_p kissat1398Img := kissat1398Code
  from kissat1398Chunks
  with
    [ chkK0, chkK1, chkK2, chkK3, chkK4, chkK5, chkK6, chkK7, chkK8, chkK9
    , chkK10, chkK11, chkK12, chkK13, chkK14, chkK15, chkK16, chkK17, chkK18, chkK19
    , chkK20, chkK21, chkK22, chkK23, chkK24, chkK25, chkK26, chkK27, chkK28, chkK29
    , chkK30, chkK31, chkK32, chkK33, chkK34, chkK35, chkK36, chkK37, chkK38, chkK39
    , chkK40, chkK41, chkK42, chkK43, chkK44, chkK45, chkK46, chkK47, chkK48, chkK49
    , chkK50, chkK51, chkK52, chkK53, chkK54, chkK55, chkK56, chkK57, chkK58, chkK59
    , chkK60, chkK61, chkK62, chkK63, chkK64, chkK65, chkK66, chkK67, chkK68, chkK69
    , chkK70, chkK71, chkK72, chkK73, chkK74, chkK75, chkK76, chkK77, chkK78, chkK79
    , chkK80, chkK81, chkK82, chkK83, chkK84, chkK85, chkK86, chkK87, chkK88, chkK89
    , chkK90, chkK91, chkK92, chkK93, chkK94, chkK95, chkK96, chkK97 ]
  ro chkK98
  pack kissatPack
  imgLit kissatLit
  using kissatMeta
  (sorted := kissatSorted)
  exports kissatRoExports
  rodata kissatTableRoDefs
  proof kissat1398Code_eq_chunks_flatten
  (symsA := lkSfAllFnAddrSyms)
  (symsB := ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"])

private theorem wire_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem wire_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem wire_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem wire_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem wire_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [wire_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem wire_coreVmCb_mem_rt :
    "lk_sf_corevm_exec_cb" ∈ lkSfRtLiveMod.fns.map Fn.name := by
  rw [wire_rtNames_eq]
  exact List.contains_iff_mem.mp (by t_kernel_rfl)

private theorem wire_nbDisjL1 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
  rw [wire_rtNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfRtLiveFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : lkSfRtLiveFnNamesLit.contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

private theorem wire_nbDisjL2Plain :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  rw [congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq, wire_tcSccNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfTcSccFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : lkSfTcSccFnNamesLit.contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

private theorem wire_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of wire_rtNames_eq wire_tcSccNames_eq
      wire_indNames_eq wire_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem wire_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem wire_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq wire_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert wire_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of wire_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of wire_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem wire_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of wire_tcSccNames_eq hf

private theorem wire_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem wire_streamPolicyOn_of_all {CanonAxOk : LkAxiomVal → Prop} :
    ∀ (ds : List LkDecl) (budSub bud : VBudget)
      (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (env : SpecVEnv),
      (∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d) →
      SfStreamPolicyOnCastB CanonAxOk budSub bud oc lkenv env ds
  | [], _, _, _, _, _, _ => trivial
  | d :: rest, _, _, _, _, _, hall =>
    ⟨fun _ _ _ => hall d List.mem_cons_self _ _,
     fun budSub' bud' oc' lkenv' env' _ =>
       wire_streamPolicyOn_of_all rest budSub' bud' oc' lkenv' env'
         (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd'))⟩

/-! ## 1. Direct `1,398`-Fn Kissat `RoCodeImage` Existence & `SF-E2a` 1-Line Bridge -/

/-- **Zero-hypothesis (`isForall = false`) kernel existence of `Lk4fSingleFileX64Emit.lkSfX64Built`
on the real `899`-fn SingleFile x86-64 `RoCodeImage` (`<= std3`).** -/
theorem exists_lkSfX64Built_closed : ∃ img : RoCodeImage, lkSfX64Built img :=
  exists_lkSfX64Built

/-- **Zero-hypothesis (`isForall = false`) kernel existence of the real `1,398`-fn Kissat x86-64
`RoCodeImage`** satisfying all `6` `lkSfNbX64Built`-equivalent conjuncts (`Kissat1398RoBuilt`)
plus `2` `.data.rel.ro` relocations and both `.data.rel.ro` dispatch table entries (`<= std3`). -/
theorem exists_kissat1398_roCodeImage_built6 :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true := by
  have hb := kissat1398Img.built6
  refine ⟨kissat1398Img.roImg,
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · have hr : kissat1398Img.roImg.roRelocs = kissatPack.roRelocs := hb.2.2.2.2.2.2.2.2
    rw [hr]; rfl
  · rfl
  · rfl

/-- **Exact 1-Line `SF-E2a` Unfolding Bridge from `Kissat1398RoBuilt` to `lkSfNbX64Built`:**
once `SF-E2a` exposes `Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built` and aligns `kissat1398Code`
with `lkSfNbAllX64Code`, `exists_kissat1398_roCodeImage_built6` yields a closed witness of
`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built` in 1 line (`0` `hImgExist` hypothesis!). -/
theorem exists_lkSfNbX64Built_of_unfoldBridge
    (hUnfold : ∀ img : RoCodeImage,
      Kissat1398RoBuilt img → Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img) :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true := by
  obtain ⟨img, hK, hRel, hTbl, hTrig⟩ := exists_kissat1398_roCodeImage_built6
  exact ⟨img, hK, hUnfold img hK, hRel, hTbl, hTrig⟩

/-- Extract all `13` SingleFile callback pointers (`SfSnapRoAddrs roS`) directly from
`LkSfCodeAddrsNonNull roS` (`0` extra hypotheses!). -/
theorem exists_sfSnapRoAddrs_of_codeAddrsNonNull {roS : RoState}
    (h : LkSfCodeAddrsNonNull roS) : Nonempty (SfSnapRoAddrs roS) := by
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
  obtain ⟨pExec, hExec, _⟩ := h "lk_sf_corevm_exec_cb" (by decide)
  obtain ⟨pCb, hCb, _⟩ := h "lk_sf_mode_v_cb" (by decide)
  exact ⟨{ ad := ⟨pChk, pES, pIP, pDE, pAI, hChk, hES, hIP, hDE, hAI⟩
           ind := ⟨pWhnf, pInf, pIChk, pIEs, pIEt, pIDeq, hWhnf, hInf, hIChk, hIEs, hIEt, hIDeq⟩
           pCb := pCb
           pExec := pExec
           hCb := hCb
           hExec := hExec }⟩

/-! ## 2. Unconditional `hpolyBv`, Policy, `KissatGEnv`, & Pass-2 `WithNb` X64 Discharges -/

/-- **`0`-Hypothesis Pre-Discharge of `hpolyBv`** directly from `SF-D1b`'s
`bvSolve_universal_alignedSlabIndep` (`NativeBinMulti.bvSolveVerifiedBin`)! -/
theorem wire_hpolyBv_zero_hyp :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod
        bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  bvSolve_universal_alignedSlabIndep

/-- **1-Line `SF-E2a` Bridge for `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin`:**
discharges `lkSfNativeBinX64_spec_byteSemRoRel`'s `hpolyBv` immediately from `wire_hpolyBv_zero_hyp`
once `SF-E2a` exposes/unifies `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin`. -/
theorem wire_hpolyBv_emit_of_binEq
    (hBinEq : Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin = bvSolveVerifiedBin) :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
          b0 b1 workCap rc := by
  rw [hBinEq]
  exact wire_hpolyBv_zero_hyp

/-- Legacy stateless `sfUnivStreamPolicyOk` implies step-indexed `sfUnivStepStreamPolicyOk`. -/
theorem wire_sfUnivStreamPolicyOk_implies_step {CanonAxOk : LkAxiomVal → Prop} {bs : List UInt8}
    (h : sfUnivStreamPolicyOk CanonAxOk bs) :
    sfUnivStepStreamPolicyOk CanonAxOk bs := fun ds hdec =>
  wire_streamPolicyOn_of_all ds VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
    {} LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty (h ds hdec)

/-- Non-vacuous step-indexed `sfUnivStepNativePostCastB` implies legacy `sfUnivNativePostCastB`. -/
theorem wire_sfUnivStepNativePostCastB_implies_univ {CanonAxOk : LkAxiomVal → Prop}
    (ins : NativeInputs) (obs : NativeObs)
    (h : sfUnivStepNativePostCastB CanonAxOk ins obs) :
    sfUnivNativePostCastB CanonAxOk ins obs := by
  unfold sfUnivStepNativePostCastB at h
  unfold sfUnivNativePostCastB
  cases h0 : ins[0]? with
  | none => trivial
  | some bs =>
    rw [h0] at h
    exact fun hpol hrc0 => h (wire_sfUnivStreamPolicyOk_implies_step hpol) hrc0

/-- Headroom-7 `WFStd3CastB7` (`LoopCastB7`) lifts directly to full `Sort 0..8`
`WFStd3CastB (fun k => k ≤ 8)` AND `False` consistency (`<= std3`, `0` `OmegaInaccessible`). -/
theorem wire_wfStd3CastB7_to_castB8_bundle {budSub7 bud7 : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf7 : WFStd3CastB7 budSub7 bud7 env oc) :
    (∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env oc) ∧
    (env.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud7 env oc 0 (fun _ => 0) [] t
        (.const stdFalseName [])) :=
  ⟨wfStd3CastB7_to_wfStd3CastB8 hwf7, fun hFalse => wfStd3CastB7_consistent hwf7 hFalse⟩

/-- Canonical Pass-1 `Γplain` for the x86-64 SingleFile stack. -/
def wireΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

/-- Canonical Pass-1 `Γnb` for `lkSfNativeBinMod` parameterized by `bins`. -/
def wireΓnb (bins : List VerifiedNativeBin) : RoState → Env :=
  fun roS => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS bins

/-- Canonical Pass-2 `Γ` (`sfCanonΓWithNb`) dispatching BOTH `lk_sf_mode_v_cb` AND
`lk_sf_native_bin_cb`. -/
def wireΓwithNb (bins : List VerifiedNativeBin) : RoState → Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) bins

/-- **`0`-Hypothesis `LkSf5StageWpHypWithAddrs` Discharge** for `wireΓwithNb` via
`sfCanonΓWithNb_ok`! -/
theorem wire_hwp_withNb (bins : List VerifiedNativeBin) :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule wireΓplain (wireΓwithNb bins)
      (lkSfCoreVmCodeSpec wireΓplain) (sfModeVAndNbCodeSpec wireΓplain (wireΓnb bins))
      (lkSfIndCodeSpec (wireΓwithNb bins)) (lkSfAdCodeSpec wireΓplain (wireΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  let ok := sfCanonΓWithNb_ok wire_canonDeps bins
  { hnoexPlain := ok.hnoexPlain
    hnoex := ok.hnoex
    hL1Plain := fun roS hc _ => ok.hL1Plain roS hc
    hL1bPlain := fun roS hc _ => ok.hL1bPlain roS hc
    hL2PlainRef := fun roS hc _ => ok.hL2PlainRef roS hc
    hSyncPlain := fun roS _ _ => ok.hSyncPlain roS
    hModeV := fun roS _ _ => ok.hModeV roS
    hL1 := fun roS hc _ => ok.hL1 roS hc
    hL1b := fun roS hc _ => ok.hL1b roS hc
    hL2Ref := fun roS hc _ => ok.hL2Ref roS hc
    hL3aPre := fun roS hc _ => ok.hL3aPre roS hc
    hL3aPost := fun roS hc _ => ok.hL3aPost roS hc
    hL3bPre := fun roS hc _ => ok.hL3bPre roS hc
    hL3bPost := fun roS hc _ => ok.hL3bPost roS hc
    hbody := fun hmem roS hc _ => ok.hbody hmem roS hc }

/-- **`0`-Hypothesis `hwpNb` Discharge** for `wireΓnb bins` over `lkSfNativeBinMod.fns`! -/
theorem wire_hwpNb (bins : List VerifiedNativeBin) (roS : RoState) :
    ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, wireΓnb bins roS g.name g.as g.rs xs m P E →
        Func.wpRoInd roS (wireΓnb bins roS) (lkSfNativeBinsCodeSpec roS bins) g.body xs m P E :=
  sfNativeBinPlainΓ_wpNb roS bins wire_nbDisjL1 wire_nbDisjL2Plain

/-- **`0`-Hypothesis `hnbExtAgree` Discharge** for `wireΓnb bins` vs `wireΓplain` on every
external symbol `g ∉ lkSfNativeBinMod.fns.map Fn.name`! -/
theorem wire_hnbExtAgree (bins : List VerifiedNativeBin) (roS : RoState) {g : Sym}
    {as bs : List Ty} (hnin : g ∉ lkSfNativeBinMod.fns.map Fn.name) :
    ∀ xs m Q X, wireΓnb bins roS g as bs xs m Q X → wireΓplain roS g as bs xs m Q X :=
  sfNativeBinPlainΓ_extAgree roS bins hnin

/-- Direct x86-64 instantiation of `UnivTcEnvBridgeTop.sfTcSnap7_modeV_withNb_bvSolve_wiring`
on the real compiled `WithNb` SingleFile x86-64 modules (`0` module-dep or `"lk_sf_corevm_exec_cb"`
membership hypotheses!). -/
theorem wire_sfTcSnap7_modeV_withNb_bvSolve_x64 (roS : RoState)
    {Ψmv Ψtc : CodeSpecEnv} {Ψind : RoState → CodeSpecEnv} {Γext Γalg : Env}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {cfg : SfUnifiedTcCfg InBound8 bud8 env oc lkenv v okV}
    {den denInd : LkHeapDen}
    {rt pool envPtr declPtr opsPtr' : BitVec 64}
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {bs : List UInt8}
    (hAd : SfAdOpsRoMatch roS pChk pES pIP pDE pAI)
    (S : SfTcSnap7Components lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS
      (sfModeVAdCodeWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
        [bvSolveVerifiedBin] roS)
      Ψmv Ψtc Ψind Γext Γalg budSub7 bud7 budSub8 bud8 env oc lkenv v okV okVal cfg den denInd
      rt pool envPtr declPtr opsPtr' pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
      lps np tys bs) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψall := sfModeVAdCodeWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      [bvSolveVerifiedBin] roS
    SfStrictModeVAllClosedBundle roS cfg Ψall ∧
    Env.le (sfMasterTcIndCbClosedEnv roS Ψtc) (wireΓwithNb [bvSolveVerifiedBin] roS) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    TcSoundOpsBCast InBound8 bud8 env oc okVal den addrs Ψall lkenv envPtr ∧
    AddIndFaithfulB budSub8 (lkAddDeclIndFull_addIndSpec Γext Ψind roS) denInd
      (SfIndDeclAt rt lps np tys) env lkenv rt pool envPtr declPtr opsPtr' lps np tys ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) :=
  sfTcSnap7_modeV_withNb_bvSolve_wiring wire_canonDeps roS wire_coreVmCb_mem_rt hAd S

/-- Direct x86-64 instantiation of `sfDeclStepTotalSafe_plain_of_tcTotalTerm_and_glue`
on the real compiled x86-64 SingleFile modules (`0` module-dep or budget-api hypotheses!). -/
theorem wire_plain_declStepTotalSafe_x64 (modeV : Bool) (roS : RoState)
    (addrs : SfAdCbAddrs roS) (iAddrs : SfIndCbAddrs roS) {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) modeV roS rt)
    (addInd : SfAddIndSafeSlot lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) modeV roS rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod roS) rt) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksTotalSafeSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) modeV roS
        lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot)
      (fun _ => True)
      LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv
      LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeTcInv
      bagEmpty rt 0#64 sfPlainHookInv (fun _ => False) :=
  sfDeclStepTotalSafe_plain_of_tcTotalTerm_and_glue wire_canonDeps wire_budgetApi wire_tcSub_l2
    modeV roS (Env.le_refl _) wire_rtNames_nodup (by decide) (by decide) addrs iAddrs
    tc4 addInd updQuot

/-! ## 3. Exact 3-Leaf Convergence (`hEmit`, `hSafe`, `hTc7`) & X64 Unconditional Capstone -/

/-- **Leaf 1 (`SF-E2a` Reduced x86-64 `RoCodeImage.Spec` Bridge, `LkSfX64EmitLeaf`):**
holds ONLY the 5 module-opacity 1-liners currently hidden behind non-`@[expose]` `public def`s in
unmodified `Lk4fSingleFileNativeBinX64Emit.lean`. Notice `hImgExist` is GONE — instantiated
directly from `exists_kissat1398_roCodeImage_built6` + `hBuiltOfKissat`! -/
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

/-- **Leaf 2 (`SF-E6-SafeSnap` Total-Safety Convergence Slot, `LkSfSafeSnapLeaf`):**
packages per-declaration Plain (`UnivDeclStepTotalSafeBase.sfSafeEnvInv` + `sfSnapTcInv`) and
Mode-V (`sfSnapEnvInv` + `sfSnapTcInv` + `sfSafeMvTcInv`) total memory safety over
`lk_sf_check_decl_hooks` matching `UnivSafeSnapPrepTop` and `UnivSafeSnapTcTotalTop`. -/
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

/-- **Leaf 3 (`SF-E6-TcSnap` Headroom-7 `CastB7` Step-Soundness Slot, `LkSfTc7StepLeaf`):**
packages ONLY the headroom-7 `CastB7` per-declaration soundness transformer
`SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 ExtraInv` (consumed directly by `LoopCastB7`'s
`lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked`!). -/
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

/-- **Direct x86-64 `UnivSafeSnapPrepTop` (`SfSafeSnap3Slots`) + `WithNb` Arena Wiring:**
instantiates `lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked` directly on the
real compiled x86-64 SingleFile `WithNb` modules (`0` module-dep or budget-api hypotheses!). -/
theorem wire_hbody_snap3Slots_withNb_x64 (roS : RoState) (ra : SfSnapRoAddrs roS)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (slots : SfSafeSnap3Slots lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS ra (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn slots.declSpec
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn
        LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv
        sfSnapTcInv (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd roS (wireΓwithNb [bvSolveVerifiedBin] roS)
      (sfAdCodeSpec wireΓplain (wireΓwithNb [bvSolveVerifiedBin]) roS)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked wire_canonDeps wire_budgetApi
    wire_tcSub_l2 roS [bvSolveVerifiedBin] (Env.le_refl _) wire_rtNames_nodup (by decide)
    (by decide) ra slots hInM hDom hin hscr hnwi hMvMetaAll hm hStep hSafePlainIn hSafeMvIn

/-- **End-to-End `1,398`-Fn X64 Mode-V `byteSemRoRel` Realization Wire
(`wire_nbX64_spec_of_3leaves`):** discharges `hwp`, `hwpNb`, `hnbExtAgree`, `hpolyBv` (`SF-D1b`),
`SfSnapRoAddrs`, and safety-invariant init/locality/null-file obligations, routing directly through
`LoopCastB7`'s `lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked`. -/
theorem wire_nbX64_spec_of_3leaves
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hEmit : LkSfX64EmitLeaf)
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS → LkSfSafeSnapLeaf roS)
    (hTc7 : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS),
      LkSfTc7StepLeaf (hSafe roS hc hA).S_declIn (hSafe roS hc hA).S_declOut) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) := by
  let bins := [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin]
  have hCsFun : Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec wireΓplain (wireΓnb bins) =
      sfModeVAndNbCodeSpec wireΓplain (wireΓnb bins) :=
    funext fun roS => hEmit.hCsEq wireΓplain (wireΓnb bins) roS
  have hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule wireΓplain (wireΓwithNb bins)
      (lkSfCoreVmCodeSpec wireΓplain)
      (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec wireΓplain (wireΓnb bins))
      (lkSfIndCodeSpec (wireΓwithNb bins))
      (lkSfAdCodeSpec wireΓplain (wireΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) := by
    rw [hCsFun]; exact wire_hwp_withNb bins
  exact Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
    wireΓplain (wireΓnb bins) (wireΓwithNb bins) hwp
    (fun roS _ _ => wire_hwpNb bins roS)
    (fun roS p hp => wire_hnbExtAgree bins roS (hEmit.hExtDisj p hp))
    (wire_hpolyBv_emit_of_binEq hEmit.hBinEq)
    Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
    lk_sf_check_arena_native.body wire_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen)
    sfUnivModeVArenaDomChecked_implies_arenaDom
    fun roS hc hA ins hdom inBufs scrBufs hin hscr hnwi _ m hm _ => by
      obtain ⟨ra⟩ := exists_sfSnapRoAddrs_of_codeAddrsNonNull (hEmit.hCodeAddrs roS hA)
      let sl := hSafe roS hc hA
      let tc7 := hTc7 roS hc hA
      by_cases hmv0 : (inBufs[1]!).1 = 0#64
      · exact lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
          (MvTcInv := sfSafeMvTcInv) wire_canonDeps wire_budgetApi wire_tcSub_l2 roS bins
          (Env.le_refl _) wire_rtNames_nodup (by decide) (by decide)
          sl.hInM sl.hOutM sl.hDeclOut hdom hin hscr hnwi
          (fun _ => ra.hCb) (fun _ => ra.hExec) hm
          LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty
          sfSnapTcInv_init (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
          (fun _ => sl.hSafePlainIn (scrBufs[0]!).1)
          (fun _ => sl.hSafePlainOut (scrBufs[0]!).1)
          (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
          tc7.hExtra0 tc7.hStep
      · exact lk_sf_check_arena_native_modeV_hbody_castB7_withNb_stepPost_total_domChecked
          wire_canonDeps wire_budgetApi wire_tcSub_l2 roS bins (Env.le_refl _)
          wire_rtNames_nodup (by decide) (by decide)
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

/-- **Final Wave-E6 x86-64 Kissat Unconditional Soundness Capstone from Exact 3 In-Flight Leaves
(`kraken_x64_leankernel_kissat_sound_uncond_of_3leaves`, `<= std3`):**
Instantiates the real `1,398`-fn Kissat x86-64 `RoCodeImage` from
`exists_kissat1398_roCodeImage_built6` (`RoImgExist`), discharges `hpolyBv` (`SF-D1b`) and
`sfUnivStepStreamPolicyOk_kissat_uncond` (`TcEnvBridge`), and consumes ONLY the exact 3 remaining
in-flight leaves (`hEmit`, `hSafe`, `hTc7`) to deliver BOTH universal `∀ bs mv`
`Amd64.Native.byteSemRoRel` soundness AND zero-policy concrete `#[bs_kissat, mv_kissat]`
soundness! -/
theorem kraken_x64_leankernel_kissat_sound_uncond_of_3leaves
    (hEmit : LkSfX64EmitLeaf)
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS → LkSfSafeSnapLeaf roS)
    (hTc7 : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS),
      LkSfTc7StepLeaf (hSafe roS hc hA).S_declIn (hSafe roS hc hA).S_declOut) :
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
      (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
        sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
        sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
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
                  (.const stdFalseName []))) ∧
        NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
        BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
        BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat ∧
        (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
          blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
          blob.pins.length = 12 ∧
          blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) := by
  obtain ⟨img, hK, hbuilt, hRel, hTbl, hTrig⟩ :=
    exists_lkSfNbX64Built_of_unfoldBridge hEmit.hBuiltOfKissat
  have hSpecStep := wire_nbX64_spec_of_3leaves img hbuilt hEmit hSafe hTc7
  have hSpecLegacy : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecStep.1, Amd64.Native.byteSemRoRel.wp_mono
      (fun ins obs _ => wire_sfUnivStepNativePostCastB_implies_univ ins obs) hSpecStep.2⟩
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
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  refine ⟨img, hK, hbuilt, hRel, hTbl, hTrig, ⟨hSpecStep, hSpecLegacy, hCor⟩,
    sfUnivModeVArenaDomChecked_bs_mv_kissat, sfUnivModeVArenaDom_bs_mv_kissat,
    sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2,
    fun obs hret hrc0 => ?_,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩
  obtain ⟨_, budSub', bud', oc', lkenv', env', _, hwf, htr, hal, hle, hcons⟩ :=
    RoCodeImage.post_of_returns hSpecStep sfUnivModeVArenaDomChecked_bs_mv_kissat hret
      sfUnivStepStreamPolicyOk_kissat_uncond hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcons⟩

/-! ## 4. Standalone `0`-Hypothesis (`isForall = false`) X64 Convergence Coexistence Capstone -/

/-- **Standalone `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) X64 +
SingleFile Convergence Capstone (`kissat_x64_uncond_wire_zero_hyp`, `<= std3`):**
Proves that ALL already-unconditional Wave-E6 artifacts (`RoImgExist`, `SF-D1b`, `TcEnvBridge`,
`KissatGEnv`, `LoopCastB7`, `ModeVAccelBridge`, `ModeVSafe`, and canonical Pass-2 `WithNb` X64
wiring) coexist in ONE `<= std3` `0`-Arm64 module! -/
theorem kissat_x64_uncond_wire_zero_hyp :
    -- 1. `RoImgExist`: closed `899`-fn SingleFile + `1,398`-fn Kissat x86-64 `RoCodeImage`s:
    ((∃ imgSf : RoCodeImage, lkSfX64Built imgSf) ∧
      (∃ imgK : RoCodeImage,
        Kissat1398RoBuilt imgK ∧
        imgK.roRelocs.length = 2 ∧
        (imgK.roEntry? "lk_sf_native_bin_table").isSome = true ∧
        (imgK.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true)) ∧
    -- 2. `SF-D1b` `hpolyBv`/`multi5` + real x86-64 `bvSolveNativeCert ≤ 2048 B` + BV truth:
    ((∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bvSolveVerifiedBin.unit.mod
          bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc) ∧
      (∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
      NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        ByteArray.empty ByteArray.empty 0 0 ∧
      lkSfArenaEntrySym ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports ∧
      NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
      BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
      BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧ kissatXorSelfExpr.Unsat ∧
      BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat) ∧
    -- 3. `TcEnvBridge` unconditional Kissat policy + domain + `10`-decl decode + `12` pins:
    (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty
        bs_kissat_decls ∧
      sfCheckStreamPolicyBool bs_kissat = true ∧
      ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.pins.length = 12 ∧
        blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) ∧
    -- 4. `KissatGEnv` (`wit_kissat10_crNorm_zero_hyp`) full `10`-decl semantic model:
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
        TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk) ∧
      EnvFreshAligned lkenvKissat10Mk envKissat10 ∧
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1) M) ∧
      DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
      DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat10) ∧
    -- 5. Pass-2 `WithNb` + `LoopCastB7` + `ModeVAccelBridge` + `ModeVSafe` anchors:
    (Sf5StageCanonOk lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        wireΓplain (wireΓwithNb [bvSolveVerifiedBin])
        (sfCoreVmCodeSpec wireΓplain)
        (sfModeVAndNbCodeSpec wireΓplain (wireΓnb [bvSolveVerifiedBin]))
        (sfIndCodeSpec (wireΓwithNb [bvSolveVerifiedBin]))
        (sfAdCodeSpec wireΓplain (wireΓwithNb [bvSolveVerifiedBin]))
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ∧
      (∀ roS g, g ∈ lkSfNativeBinMod.fns → g.Wf ∧
        ∀ xs m P E,
          wireΓnb [bvSolveVerifiedBin] roS g.name g.as g.rs xs m P E →
          Func.wpRoInd roS (wireΓnb [bvSolveVerifiedBin] roS)
            (lkSfNativeBinsCodeSpec roS [bvSolveVerifiedBin]) g.body xs m P E) ∧
      (∀ roS g as bs, g ∉ lkSfNativeBinMod.fns.map Fn.name →
        ∀ xs m Q X,
          wireΓnb [bvSolveVerifiedBin] roS g as bs xs m Q X →
          wireΓplain roS g as bs xs m Q X) ∧
      sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨0#64, #[]⟩ ∧
      (∀ nm as bs xs m Q X,
        sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv nm as bs xs m Q X →
        ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty (sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv)
            sfMissCodeSpecEnv f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
      let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat.length
      let inBufs : List (BitVec 64 × List UInt8) :=
        [(0x140008#64, bs_kissat), (mvAddr, mv_kissat)]
      let scrBufs : List (BitVec 64 × List UInt8) :=
        [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)]
      lkSfModeVArenaSpec witRo lkTcStateDestroyExtSpec (nvPosModeVDeclStepSpec 0#32)
        (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList)
        (nvModeVArenaMem bs_kissat mv_kissat)
        (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
          (cell64 0x140000#64 hits ⋆ Rh) m') (fun _ _ _ _ => False)) := by
  have hG := wit_kissat10_crNorm_zero_hyp
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  exact
    ⟨⟨exists_lkSfX64Built_closed, exists_kissat1398_roCodeImage_built6⟩,
     ⟨wire_hpolyBv_zero_hyp,
      multi5_universal_alignedSlabIndep,
      Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty,
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports,
      NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
      kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
      kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat,
      kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩,
     ⟨sfUnivModeVArenaDomChecked_bs_mv_kissat,
      sfUnivModeVArenaDom_bs_mv_kissat,
      sfUnivStepStreamPolicyOk_kissat_uncond,
      sfStreamPolicyOn_kissat_uncond,
      sfCheckStreamPolicyBool_bs_kissat,
      not_sfUnivStreamPolicyOk_bs_kissat,
      fun d hd => (sfKissat10_maxLevel_le7.2.2 d hd).1,
      sfDecodeFilePure_bs_kissat.1,
      sfDecodeFilePure_bs_kissat.2.2,
      ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩,
     ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩,
     ⟨sfCanonΓWithNb_ok wire_canonDeps [bvSolveVerifiedBin],
      fun roS g hg => wire_hwpNb [bvSolveVerifiedBin] roS g hg,
      fun roS _ _ _ hnin => wire_hnbExtAgree [bvSolveVerifiedBin] roS hnin,
      nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp.2.2.2.2.2.1,
      sfStrict_modeV_accel_unfold_zero_hyp_witness.1,
      mvWit_kissat_modeV_arena_safeInv_zeroHyp.2.2.2.2.2.2.1⟩⟩

/-! ## 5. Compile-Time `isForall = false` & Strict `<= std3` Axiom Hygiene Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``exists_lkSfX64Built_closed
            , ``exists_kissat1398_roCodeImage_built6
            , ``kissat_x64_uncond_wire_zero_hyp ] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``exists_lkSfX64Built_closed
  , ``exists_kissat1398_roCodeImage_built6
  , ``kraken_x64_leankernel_kissat_sound_uncond_of_3leaves
  , ``kissat_x64_uncond_wire_zero_hyp
  ]

#assert_std3 exists_lkSfX64Built_closed
#assert_std3 exists_kissat1398_roCodeImage_built6
#assert_std3 exists_lkSfNbX64Built_of_unfoldBridge
#assert_std3 exists_sfSnapRoAddrs_of_codeAddrsNonNull
#assert_std3 wire_hpolyBv_zero_hyp
#assert_std3 wire_hpolyBv_emit_of_binEq
#assert_std3 wire_sfUnivStreamPolicyOk_implies_step
#assert_std3 wire_sfUnivStepNativePostCastB_implies_univ
#assert_std3 wire_wfStd3CastB7_to_castB8_bundle
#assert_std3 wireΓplain
#assert_std3 wireΓnb
#assert_std3 wireΓwithNb
#assert_std3 wire_hwp_withNb
#assert_std3 wire_hwpNb
#assert_std3 wire_hnbExtAgree
#assert_std3 wire_sfTcSnap7_modeV_withNb_bvSolve_x64
#assert_std3 wire_plain_declStepTotalSafe_x64
#assert_std3 LkSfX64EmitLeaf
#assert_std3 LkSfSafeSnapLeaf
#assert_std3 LkSfTc7StepLeaf
#assert_std3 wire_hbody_snap3Slots_withNb_x64
#assert_std3 wire_nbX64_spec_of_3leaves
#assert_std3 kraken_x64_leankernel_kissat_sound_uncond_of_3leaves
#assert_std3 kissat_x64_uncond_wire_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileKissatUncondWire
