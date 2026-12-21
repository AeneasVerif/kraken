/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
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
# Wave-E6 Flagship x86-64 Kissat Convergence Assembly
(`LeanQbeTest.T.Lk4fSingleFileKissatAssembledX64`)

Strictly X64-isolated leaf convergence capstone (`checkEnvNoArm`, `0` `public import` per `[M6]`
leaf-test hygiene, `set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `checkAllowedAxioms`, compile-time `isForall = false` guards, `0`
`sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0` `maxHeartbeats`) assembling ALL
merged MRs through MR 106 (`MR 70`, `MR 95`, `MR 96`, `MR 98`, `MR 100`, `MR 101`, `MR 102`,
`MR 103`, `MR 105`, `MR 106`) + `UnivKissat10Bucket1Plug` directly onto `Amd64.Native.byteSemRoRel`
and the real `1,398`-fn Kissat x86-64 `RoCodeImage`:

1. **Headline `0`-Hypothesis Image Existence & Unconditional 5/5 Emit Leaf Discharge (`MR 70` +
   `MR 100`):**
   - `kissatNbCode_eq_lkSfNbX64Code` & `kissat1398Code_eq_lkSfNbAllX64Code`: proves exact
     directive-stream equality `kissat1398Code = Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code`
     via `bvSolveFlatCode_eq_cert`.
   - `kissat1398RoBuilt_to_lkSfNbX64Built`: proves `Kissat1398RoBuilt img → lkSfNbX64Built img`.
   - `kissatX64EmitLeaf_uncond` (`0` hyps, `isForall = false`): discharges ALL `5/5` fields of
     `LkSfX64EmitLeaf` (`hBuiltOfKissat`, `hBinEq`, `hCsEq`, `hExtDisj`, `hCodeAddrs`)!
   - **`exists_lkSfNbX64Built_kissat1398_zero_hyp`** (`0` hyps, `isForall = false`): proves
     `∃ img : RoCodeImage, Kissat1398RoBuilt img ∧ lkSfNbX64Built img ∧ img.roRelocs.length = 2
     ∧ (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧ ...`!
2. **Bucket-1 (`UnivKissat10Bucket1Plug`: `MR 95 + 98 + 101 + 106`, `0` Leaf Hyps) + Bucket-2
   (`MR 103 + 105 + 96`) X64 Wiring:**
   - `LkSfBucket1ReachMpzLeaf`: exact remaining Bucket-1 total-safety slots (`tc4` parametric in
     `invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred`, `addIndGlue`, `hModeVHook`, `hMvSafe`,
     `hNbSafe`) with ALL THREE add-decl leaves (`lk_expr_check_structural`,
     `lk_env_update_clean_single`, `lk_env_add_quot`) AND `hndRt` unconditionally discharged (`0`
     leaf hypotheses!).
   - `LkSfBucket2HookStepLeaf`: exact remaining Bucket-2 builder slots wired through `MR 103`
     (`sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd`) + `MR 105` (`kissat10ModeVPrefixInv`),
     with `hExtra0` (`kissat10ModeVPrefixInv_zero`), terminal `rc = 0` closure
     (`kissat10ModeVPrefixInv_ten_closed`), and `bvSolve_kissatUnsat_evalNativeBinRc_20` (`= 20#64`)
     all unconditionally discharged (`0` hypotheses!).
3. **Headline Assembled x86-64 Kissat Capstone (`kraken_x64_leankernel_kissat_sound_assembled`):**
   - Wires `exists_lkSfNbX64Built_kissat1398_zero_hyp` + `kissatX64EmitLeaf_uncond` (`0` emit/image
     hyps!) + `UnivKissat10Bucket1Plug` (`0` leaf hyps!) + `MR 103` + `MR 105` + `MR 96` directly
     onto `Amd64.Native.byteSemRoRel` on `#[bs_kissat, mv_kissat]`, leaving ONLY the two explicitly
     documented unmerged builder slots (`LkSfBucket1ReachMpzLeaf` and `LkSfBucket2HookStepLeaf`).
4. **Standalone `0`-Hypothesis (`isForall = false`) Assembled Convergence Witness
   (`kissat_x64_assembled_zero_hyp`):**
   - Certifies `exists_lkSfX64Built_closed`, `exists_lkSfNbX64Built_kissat1398_zero_hyp`,
     `kissatX64EmitLeaf_uncond`, `wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp`,
     `bvSolve_kissatUnsat_evalNativeBinRc_20`, `kissat10ModeVPrefixInv_zero`,
     `kissat10_modeV_step10_accel_closed`, `sfTcSnapKissat10_crNorm_and_policy_closed`,
     `asm_hpolyBv_emit_zero_hyp`, `mv_kissat_safeMeta`, and Pass-2 `WithNb` X64 wiring in ONE
     `<= std3` `0`-Arm64 module! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSingleFileKissatAssembledX64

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
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (SpecVEnv)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv (DefEqsLamInvCastB)
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
  (SfDeclPolicyOn lkAddDeclFullEntrySpec lkAddDeclFullBodySpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase (GEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase (DefEqsSynInvB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
  (budKissat10 envKissat10 ocKissat10 vNameKissatUnsatOk vNameEvalNativeBinRc
   vThmTy vEvalBinVal vEvalBinTy kissatSymNat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv (lkenvKissat10Mk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (WFStd3CastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7 (PinEntryTuple)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
  (sfTcStateInitMem sfScratchPad sfScratchOwn c0MheapMallocSpec_mono_d2)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
  (SfDeclStepTotalSafe sfModeVRootsBag SfModeVRootsIn sfPlainHookInv lkDecodeModeVBlkInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile
open Kernel Wp ByteSemBridge ConcreteWitnesses FullWpCanon FullWpPlain FullWpL2Api
  KissatWitness NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
  UnivNativeBinSlabIndepBitblast UnivNativeBinSlabIndepAll UnivCanonAxiomsWpBase
  UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWp UnivAddDeclIndWpBase
  UnivSingleFileTopWp UnivSingleFileModeVWp UnivArenaDriverWpExt UnivArenaDriverWpPlain
  UnivArenaTotalSafetyWpBase UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
  UnivPolicyEnforceWpArena UnivModeVTotalSafeGates UnivModeVTotalSafeCb
  UnivModeVTotalSafeAll UnivMetaIndPreserveBase
  UnivLoopCastB7Base UnivLoopCastB7Arena UnivKissatGEnvWitness
  UnivTcEnvBridgeBase UnivTcEnvBridgeKissatPol UnivTcEnvBridgeTop
  UnivSafeSnapPrepBase UnivSafeSnapPrepTop UnivSafeSnapTcTotalTop UnivSafeSnapTcTotalBridge
  UnivSafeSnapFinalBase UnivSafeSnapFinalTop UnivSafeSnapReachMpzTop UnivKissat10Bucket1Plug
  UnivTcSnapKissatFinalTop UnivKissat10HookStepModeV
  UnivKissat10ModeVStepsAccel UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
  (lkEnvAddDeclExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
  (lkExprCheckStructuralSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
  (lkEnvUpdateCleanSingleSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
  (lkEnvAddQuotSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
  (lkSfRtLiveMod_fns_nodup)
open Lk4fSingleFileCommon Lk4fSingleFileRoSpec Lk4fSingleFileX64RtCert
  Lk4fSingleFileX64TcPlan Lk4fSingleFileX64TcFlat Lk4fSingleFileX64AdCert
  Lk4fSingleFileX64Emit Lk4fSingleFileSoundCommon Lk4fSingleFileRoImgExistBase
  Lk4fSingleFileRoImgExistElab Lk4fSingleFileSfImgBuilt Lk4fSingleFileKissatImgNb
  Lk4fSingleFileKissatImg1398Chunks Lk4fSingleFileKissatImgMeta Lk4fSingleFileKissatImgLit
  Lk4fSingleFileKissatImgChk0 Lk4fSingleFileKissatImgChk1 Lk4fSingleFileKissatImgChk2
  Lk4fSingleFileKissatImgChk3

/-! ## 0. Strict Arm64-Isolation Guard & Private `1,398`-Fn Shard Chaining -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatAssembledX64"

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

private theorem asm_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem asm_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem asm_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem asm_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem asm_nbDisjL1 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
  rw [asm_rtNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfRtLiveFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  rw [List.contains_iff_mem.mpr hmem] at h1; cases h1

private theorem asm_nbDisjL2Plain :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  rw [congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq, asm_tcSccNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfTcSccFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  rw [List.contains_iff_mem.mpr hmem] at h1; cases h1

private theorem asm_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  ⟨lkSfRtLive_fns_wf, congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq,
   congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq,
   by rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
      exact lkSf_all5Stage_names_nodup_of asm_rtNames_eq asm_tcSccNames_eq
        asm_indNames_eq asm_adNames_eq,
   fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert,
   fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert⟩

private theorem asm_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem asm_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq asm_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert asm_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of asm_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of asm_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem asm_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of asm_tcSccNames_eq hf

private theorem asm_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem asm_opt_bind_some {α β : Type _} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem asm_bind_opt {α β : Type _} (o : Option α) (f : α → Option β) :
    (o >>= f) = o.bind f := rfl

private theorem asm_sfDecU8_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU8 bs = ConcreteWitnesses.sfDecU8 bs := by cases bs <;> rfl
private theorem asm_sfDecU32_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl
private theorem asm_sfDecU64_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl
private theorem asm_sfDecU64_drop8 {bs r : List UInt8} {n : Nat}
    (h : ConcreteWitnesses.sfDecU64 bs = some (n, r)) : r = bs.drop 8 := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [ConcreteWitnesses.sfDecU64, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm
private theorem asm_sfDecBytesExact_eq :
    ∀ k bs, UnivDecodeSpec.sfDecBytesExact k bs = ConcreteWitnesses.sfDecBytesExact k bs
  | 0, _ => rfl | _ + 1, [] => rfl
  | k + 1, _ :: r => by
    simp only [UnivDecodeSpec.sfDecBytesExact, ConcreteWitnesses.sfDecBytesExact,
      asm_sfDecBytesExact_eq k r]

private theorem asm_sfDecString_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold UnivDecodeSpec.sfDecString ConcreteWitnesses.sfDecString
  rw [asm_bind_opt, asm_sfDecU32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with | none => rfl | some p =>
    dsimp only [Option.bind, sfMaxStrLen]; by_cases hc : p.1 > 65536 <;>
      simp [hc, asm_sfDecBytesExact_eq]

private theorem asm_sfDecIdxListAux_eq {α : Type} (tbl : Array α) :
    ∀ k bs, UnivDecodeSpec.sfDecIdxListAux tbl k bs = ConcreteWitnesses.sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
    rw [asm_bind_opt, asm_sfDecU32_eq]
    cases ConcreteWitnesses.sfDecU32 bs with | none => rfl | some p =>
      dsimp only [Option.bind]; cases tbl[p.1]? with | none => rfl | some _ =>
        dsimp only [bind, Option.bind]; rw [asm_sfDecIdxListAux_eq tbl k p.2]
        cases ConcreteWitnesses.sfDecIdxListAux tbl k p.2 <;> rfl

private theorem asm_sfDecIdxList_eq {α : Type} (tbl : Array α) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold UnivDecodeSpec.sfDecIdxList ConcreteWitnesses.sfDecIdxList
  rw [asm_bind_opt, asm_sfDecU32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with | none => rfl | some p =>
    dsimp only [Option.bind, sfMaxListLen]; by_cases hc : p.1 > 256 <;>
      simp [hc, asm_sfDecIdxListAux_eq]

private theorem asm_sfDecLimbsAux_eq :
    ∀ k bs, UnivDecodeSpec.sfDecLimbsAux k bs = ConcreteWitnesses.sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
    rw [asm_bind_opt, asm_sfDecU64_eq]
    cases ConcreteWitnesses.sfDecU64 bs with | none => rfl | some p =>
      dsimp only [Option.bind]; rw [asm_sfDecLimbsAux_eq k p.2]
      cases ConcreteWitnesses.sfDecLimbsAux k p.2 <;> rfl

private theorem asm_sfLimbsToNat_eq :
    ∀ ls, UnivDecodeSpec.sfLimbsToNat ls = ConcreteWitnesses.sfLimbsToNat ls
  | [] => rfl
  | _ :: ws => by
    simp only [UnivDecodeSpec.sfLimbsToNat, ConcreteWitnesses.sfLimbsToNat, asm_sfLimbsToNat_eq ws]

private theorem asm_sfDecNamesAux_eq :
    ∀ k acc bs, sfDecodeNamesPure k acc bs = ConcreteWitnesses.sfDecNamesAux k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold sfDecodeNamesPure sfDecodeNamePure ConcreteWitnesses.sfDecNamesAux
    simp only [asm_bind_opt, asm_sfDecU8_eq, asm_sfDecU32_eq, asm_sfDecU64_eq, asm_sfDecString_eq]
    cases ConcreteWitnesses.sfDecU8 bs with | none => rfl | some p =>
      rcases p with ⟨tag, bs1⟩; simp only [Option.bind_some]
      by_cases h0 : tag == 0
      · simp only [h0, ↓reduceIte, Option.bind_some, asm_sfDecNamesAux_eq k]
      by_cases h1 : tag == 1
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
        cases ConcreteWitnesses.sfDecU32 bs1 with | none => rfl | some q =>
          simp only [Option.bind_some]; cases acc[q.1]? with
          | none => cases ConcreteWitnesses.sfDecString q.2 <;> rfl
          | some _ => simp only [Option.bind_some]; cases ConcreteWitnesses.sfDecString q.2 with
            | none => rfl
            | some _ => simp only [Option.map_some, Option.bind_some, asm_sfDecNamesAux_eq k]
      by_cases h2 : tag == 2
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases ConcreteWitnesses.sfDecU32 bs1 with | none => rfl | some q =>
          simp only [Option.bind_some]; cases ConcreteWitnesses.sfDecU64 q.2 with
          | none => rfl
          | some _ => simp only [Option.bind_some]; cases acc[q.1]? with
            | none => rfl
            | some _ => simp only [Option.map_some, Option.bind_some, asm_sfDecNamesAux_eq k]
      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

private theorem asm_sfDecLevelsAux_of_pure (names : Array LkName) :
    ∀ {k : Nat} {acc ls : Array LkLevel} {bs rem : List UInt8},
      sfDecodeLevelsPure names k acc bs = some (ls, rem) →
      ConcreteWitnesses.sfDecLevelsAux names k acc bs = some (ls, rem)
  | 0, _, _, _, _, h => h
  | k + 1, acc, ls, bs, rem, h => by
    unfold sfDecodeLevelsPure sfDecodeLevelPure at h; unfold ConcreteWitnesses.sfDecLevelsAux
    simp only [asm_bind_opt, asm_sfDecU8_eq, asm_sfDecU32_eq] at h ⊢
    obtain ⟨⟨lv, bs'⟩, hL, hRest⟩ := asm_opt_bind_some h
    obtain ⟨⟨tag, bs1⟩, hU8, hL⟩ := asm_opt_bind_some hL; rw [hU8]; simp only [Option.bind_some]
    by_cases h0 : tag == 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hL ⊢
      rcases hL with ⟨rfl, rfl⟩; exact asm_sfDecLevelsAux_of_pure names hRest
    by_cases h1 : tag == 1
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hL ⊢
      obtain ⟨⟨u, bs2⟩, h32, hL⟩ := asm_opt_bind_some hL
      obtain ⟨lu, hlu, hL⟩ := asm_opt_bind_some hL
      rw [h32, Option.bind_some, hlu, Option.bind_some]; split at hL
      · cases hL
      · simp only [Option.some.injEq, Prod.mk.injEq] at hL; rcases hL with ⟨rfl, rfl⟩
        exact asm_sfDecLevelsAux_of_pure names hRest
    by_cases h23 : (tag == 2 || tag == 3) = true
    · simp only [h0, h1, h23, Bool.false_eq_true, ↓reduceIte] at hL ⊢
      obtain ⟨⟨u, bs2⟩, h32a, hL⟩ := asm_opt_bind_some hL
      obtain ⟨⟨v, bs3⟩, h32b, hL⟩ := asm_opt_bind_some hL
      obtain ⟨lu, hlu, hL⟩ := asm_opt_bind_some hL
      obtain ⟨lv0, hlv, hL⟩ := asm_opt_bind_some hL
      rw [h32a, Option.bind_some, h32b, Option.bind_some, hlu, Option.bind_some, hlv,
        Option.bind_some]; split at hL
      · cases hL
      · simp only [Option.some.injEq, Prod.mk.injEq] at hL; rcases hL with ⟨rfl, rfl⟩
        exact asm_sfDecLevelsAux_of_pure names hRest
    by_cases h4 : tag == 4
    · simp only [h0, h1, h23, h4, Bool.false_eq_true, ↓reduceIte] at hL ⊢
      obtain ⟨⟨ni, bs2⟩, h32, hL⟩ := asm_opt_bind_some hL; rw [h32, Option.bind_some]
      cases hn : names[ni]? with
      | none => rw [hn] at hL; cases hL
      | some nm =>
        rw [hn] at hL; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
        rcases hL with ⟨rfl, rfl⟩; simp only [Option.bind_some]
        exact asm_sfDecLevelsAux_of_pure names hRest
    simp only [h0, h1, h23, h4, Bool.false_eq_true, ↓reduceIte] at hL; cases hL

private theorem asm_sfDecExprOne_of_pure (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) {bs : List UInt8} {res : LkExpr × List UInt8}
    (h : sfDecodeExprPure names levels exprs bs = some res) :
    ConcreteWitnesses.sfDecExprOne names levels exprs bs = some res := by
  unfold sfDecodeExprPure at h; unfold ConcreteWitnesses.sfDecExprOne
  simp only [asm_bind_opt, asm_sfDecU8_eq, asm_sfDecU32_eq, asm_sfDecU64_eq,
    asm_sfDecString_eq, asm_sfDecIdxList_eq, asm_sfDecLimbsAux_eq, asm_sfLimbsToNat_eq] at h ⊢
  obtain ⟨⟨tag, bs1⟩, hU8, h⟩ := asm_opt_bind_some h; rw [hU8, Option.bind_some]
  by_cases h0 : tag == 0
  · simp only [h0, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := asm_opt_bind_some h; rw [hq, Option.bind_some]
    split at h
    · exact h
    · cases h
  by_cases h3 : tag == 3
  · simp only [h0, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := asm_opt_bind_some h; rw [hq, Option.bind_some]
    cases hl : levels[q.1]? <;> rw [hl] at h <;> exact h
  by_cases h4 : tag == 4
  · simp only [h0, h3, h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := asm_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := asm_opt_bind_some h
    rw [hq, Option.bind_some, hnm, Option.bind_some]
    cases hl : ConcreteWitnesses.sfDecIdxList levels q.2 <;> rw [hl] at h <;> exact h
  by_cases h5 : tag == 5
  · simp only [h0, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := asm_opt_bind_some h
    obtain ⟨fe, hfe, h⟩ := asm_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hfe, Option.bind_some]
    cases ha : exprs[q2.1]? <;> rw [ha] at h <;> exact h
  by_cases h67 : (tag == 6 || tag == 7) = true
  · simp only [h0, h3, h4, h5, h67, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := asm_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := asm_opt_bind_some h; obtain ⟨q4, hq4, h⟩ := asm_opt_bind_some h
    obtain ⟨nm, hnm, h⟩ := asm_opt_bind_some h; obtain ⟨te, hte, h⟩ := asm_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hq4, Option.bind_some,
      hnm, Option.bind_some, hte, Option.bind_some]
    cases hb : exprs[q3.1]? with
    | none => rw [hb] at h; cases h
    | some _ =>
      rw [hb] at h
      have hbi : UnivDecodeSpec.sfDecBinderInfo (q4.1 % 4) =
          ConcreteWitnesses.sfDecBinderInfo (q4.1 % 4) := by
        cases q4.1 % 4 with
        | zero => rfl
        | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl
      simp only [Option.map_some, hbi] at h ⊢; exact h
  by_cases h8 : tag == 8
  · simp only [h0, h3, h4, h5, h67, h8, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := asm_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := asm_opt_bind_some h; obtain ⟨q4, hq4, h⟩ := asm_opt_bind_some h
    obtain ⟨q5, hq5, h⟩ := asm_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := asm_opt_bind_some h
    obtain ⟨te, hte, h⟩ := asm_opt_bind_some h; obtain ⟨ve, hve, h⟩ := asm_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hq4, Option.bind_some,
      hq5, Option.bind_some, hnm, Option.bind_some, hte, Option.bind_some, hve, Option.bind_some]
    cases hbd : exprs[q4.1]? <;> rw [hbd] at h <;> exact h
  by_cases h9 : tag == 9
  · simp only [h0, h3, h4, h5, h67, h8, h9, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : ConcreteWitnesses.sfDecU64 bs1 <;> rw [h1] at h <;> exact h
  by_cases h10 : tag == 10
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : ConcreteWitnesses.sfDecString bs1 <;> rw [h1] at h <;> exact h
  by_cases h11 : tag == 11
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := asm_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := asm_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := asm_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hnm, Option.bind_some]
    cases hs : exprs[q3.1]? <;> rw [hs] at h <;> exact h
  by_cases h12 : tag == 12
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; rw [hq1, Option.bind_some]
    by_cases hnl : q1.1 > 4096
    · simp only [sfMaxLimbs, hnl, ↓reduceIte] at h; cases h
    · simp only [sfMaxLimbs, hnl, ↓reduceIte] at h ⊢
      cases hl : ConcreteWitnesses.sfDecLimbsAux q1.1 q1.2 <;> rw [hl] at h <;> exact h
  by_cases h13 : tag == 13
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, h13,
      Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := asm_opt_bind_some h; rw [hq1, Option.bind_some]
    cases he : exprs[q1.1]? <;> rw [he] at h <;> exact h
  simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, h13, Bool.false_eq_true, ↓reduceIte] at h
  cases h

private theorem asm_sfDecExprsAux_of_pure (names : Array LkName) (levels : Array LkLevel) :
    ∀ {k : Nat} {acc es : Array LkExpr} {bs rem : List UInt8},
      sfDecodeExprsPure names levels k acc bs = some (es, rem) →
      ConcreteWitnesses.sfDecExprsAux names levels k acc bs = some (es, rem)
  | 0, _, _, _, _, h => h
  | k + 1, acc, es, bs, rem, h => by
    unfold sfDecodeExprsPure at h; unfold ConcreteWitnesses.sfDecExprsAux; rw [asm_bind_opt]
    obtain ⟨p, hp, h⟩ := asm_opt_bind_some h
    rw [asm_sfDecExprOne_of_pure names levels acc hp, Option.bind_some]
    exact asm_sfDecExprsAux_of_pure names levels h

private theorem asm_univOptTableGet_eq {α : Type} (tbl : Array α) (idx : Nat) :
    univOptTableGet tbl idx = sfOptTableGet tbl idx := rfl

private theorem asm_univDecodeModeV_headers_eq {bs : List UInt8}
    {blob : LkSfModeVBlob} {mvM : UnivModeVBlob}
    (hLkmv : decodeLkmvBlob bs = some blob)
    (hUniv : univDecodeModeVBlobPure bs = some mvM) :
    mvM.rslWpName = blob.rslWpName ∧ mvM.evalWpName = blob.evalWpName ∧
    mvM.resOkHead = blob.resOkHead ∧ mvM.prodMkHead = blob.prodMkHead := by
  unfold decodeLkmvBlob at hLkmv; unfold univDecodeModeVBlobPure univDecModeVSpec at hUniv
  simp only [asm_bind_opt, univDecU64_eq_sfDecU64, univDecU32_eq_sfDecU32,
    asm_sfDecU64_eq, asm_sfDecU32_eq, asm_univOptTableGet_eq] at hLkmv hUniv
  obtain ⟨⟨totalLen, bs1⟩, h64, hLkmv⟩ := asm_opt_bind_some hLkmv
  rw [h64, Option.bind_some] at hUniv
  split at hLkmv; · cases hLkmv
  rename_i hG1; split at hUniv; · cases hUniv
  have hEqLen : totalLen = bs.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hG1
    exact Classical.not_not.mp fun hne => hG1 (Or.inr hne)
  rw [show (bs.take totalLen).drop 8 = bs1 by
    rw [hEqLen, List.take_length]; exact (asm_sfDecU64_drop8 h64).symm] at hUniv
  obtain ⟨_, hp2, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp2, Option.bind_some] at hUniv
  obtain ⟨_, hp3, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp3, Option.bind_some] at hUniv
  obtain ⟨_, hp4, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp4, Option.bind_some] at hUniv
  obtain ⟨_, hp5, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp5, Option.bind_some] at hUniv
  obtain ⟨_, hp6, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp6, Option.bind_some] at hUniv
  obtain ⟨_, hp7, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp7, Option.bind_some] at hUniv
  split at hLkmv; · cases hLkmv
  split at hUniv; · cases hUniv
  rw [univDecNamesAux_eq_sfDecodeNamesPure, asm_sfDecNamesAux_eq] at hUniv
  obtain ⟨p8, hp8, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hp8, Option.bind_some] at hUniv
  rw [univDecLevelsAux_eq_sfDecodeLevelsPure] at hUniv
  obtain ⟨p9, hp9, hUniv⟩ := asm_opt_bind_some hUniv
  rw [asm_sfDecLevelsAux_of_pure p8.1 hp9, Option.bind_some] at hLkmv
  rw [univDecExprsAux_eq_sfDecodeExprsPure] at hUniv
  obtain ⟨p10, hp10, hUniv⟩ := asm_opt_bind_some hUniv
  rw [asm_sfDecExprsAux_of_pure p8.1 p9.1 hp10, Option.bind_some] at hLkmv
  split at hUniv; · cases hUniv
  obtain ⟨_, hq1, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq1, Option.bind_some] at hUniv
  obtain ⟨_, hq2, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq2, Option.bind_some] at hUniv
  obtain ⟨_, hq3, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq3, Option.bind_some] at hUniv
  obtain ⟨_, hq4, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq4, Option.bind_some] at hUniv
  obtain ⟨_, hq5, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq5, Option.bind_some] at hUniv
  obtain ⟨_, hq6, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hq6, Option.bind_some] at hUniv
  obtain ⟨_, hrsl, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hrsl, Option.bind_some] at hUniv
  obtain ⟨_, hev, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hev, Option.bind_some] at hUniv
  obtain ⟨_, hro, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hro, Option.bind_some] at hUniv
  obtain ⟨_, hpm, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hpm, Option.bind_some] at hUniv
  obtain ⟨_, hcw, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hcw, Option.bind_some] at hUniv
  obtain ⟨_, hcs, hLkmv⟩ := asm_opt_bind_some hLkmv; rw [hcs, Option.bind_some] at hUniv
  obtain ⟨_, _, hLkmv⟩ := asm_opt_bind_some hLkmv
  obtain ⟨⟨mv', _⟩, hmv', hUniv⟩ := asm_opt_bind_some hUniv
  obtain ⟨_, _, hmv'⟩ := asm_opt_bind_some hmv'
  split at hLkmv
  · split at hUniv
    · cases hLkmv; cases hmv'; cases hUniv; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hUniv
  · cases hLkmv

private theorem asm_encodeBytes_lt {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes; have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

private theorem asm_kwBaseExprs_ok_gen (b0 b1 : Nat)
    (hsym : ("bv_solve_bytes_buf" : String).toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0 < (2 ^ 64) ^ 64) (hb1 : b1 < (2 ^ 64) ^ 64)
    (hw : kissatWorkCap < 2 ^ 64) (hs : (0 : Nat) < 2 ^ 64) (hc : (20 : Nat) < 2 ^ 64) :
    (kwBaseExprs "bv_solve_bytes_buf" b0 b1 kissatWorkCap 0 20).all kwExprEncOkB = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
    decide_eq_true hsym, decide_eq_true hb0, decide_eq_true hb1,
    decide_eq_true hw, decide_eq_true hs, decide_eq_true hc]; decide

private theorem asm_mv_kissat_lkmv_headers :
    ∃ blob, decodeLkmvBlob mv_kissat = some blob ∧ blob.rslWpName = none ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.resOkHead = none ∧ blob.prodMkHead = none := by
  obtain ⟨blob, hDec, _, hEv, _, _, _⟩ := mv_kissat_decode_ok
  have hLen : mv_kissat.length ≤ 16777216 := by
    unfold decodeLkmvBlob at hDec; rw [asm_bind_opt] at hDec
    obtain ⟨⟨tl, _⟩, _, hDec⟩ := asm_opt_bind_some hDec
    by_cases hG : (tl < 32 || tl > 16777216 || tl != mv_kissat.length) = true
    · simp only [hG, ↓reduceIte] at hDec; cases hDec
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hG
      have hEq : tl = mv_kissat.length := Classical.not_not.mp fun hne => hG (Or.inr hne)
      have hLe : tl ≤ 16777216 := Nat.not_lt.mp fun hgt => hG (Or.inl (Or.inr hgt)); omega
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hExOk : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 0 20).all kwExprEncOkB = true :=
    asm_kwBaseExprs_ok_gen kissatUnsatProgNat kissatFuelNat (by decide)
      (asm_encodeBytes_lt hU) (asm_encodeBytes_lt (by decide)) (by decide) (by decide) (by decide)
  have hEvalEq : decodeLkmvBlob mv_kissat = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
    unfold mv_kissat at hLen ⊢
    exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ (by decide) (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLen⟩
  have hEvBlob := hEvalEq.symm.trans hDec
  generalize kissatUnsatProgNat = pN at hEvBlob; generalize kissatFuelNat = fN at hEvBlob
  unfold kwEvalLkmv at hEvBlob
  have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
      kwBaseLevels.length > 65536 ||
      (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 0 20).length > 65536 ||
      mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
    simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
  simp only [hG, Bool.false_eq_true, ↓reduceIte, asm_bind_opt] at hEvBlob
  obtain ⟨ns, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  obtain ⟨_, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  obtain ⟨es, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  have hNoN : sfOptTableGet ns lkSfNoIdx = some none := rfl
  have hNoE : sfOptTableGet es lkSfNoIdx = some none := rfl
  change (sfOptTableGet ns lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [hNoN, Option.bind_some] at hEvBlob; obtain ⟨_, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [hNoE, Option.bind_some] at hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [hNoE, Option.bind_some] at hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [hNoE, Option.bind_some] at hEvBlob
  obtain ⟨_, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  obtain ⟨_, _, hEvBlob⟩ := asm_opt_bind_some hEvBlob
  cases hEvBlob; exact ⟨_, hDec, rfl, hEv, rfl, rfl⟩

/-! ## 1. Headline `0`-Hyp `lkSfNbX64Built` Existence & Unconditional 5/5 Emit Leaf Discharge -/

/-- Exact `16`-fn `NativeBinCb` x86-64 directive-stream equality between `MR 70`
(`Lk4fSingleFileKissatImgNb.kissatNbCode`) and `MR 100`
(`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code`). -/
theorem kissatNbCode_eq_lkSfNbX64Code :
    kissatNbCode = Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code := by
  t_kernel_rfl

/-- Exact `1,398`-fn x86-64 directive-stream equality between `MR 70` (`kissat1398Code`) and
`MR 100` (`Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code`) via `bvSolveFlatCode_eq_cert` and
`kissatNbCode_eq_lkSfNbX64Code` (`0` unfolding of `lkSfX64AllCode` or `bvSolveNativeCert.code`). -/
theorem kissat1398Code_eq_lkSfNbAllX64Code :
    kissat1398Code = Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code := by
  dsimp only [kissat1398Code, Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code]
  rw [Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode_eq_cert]
  exact congrArg (fun c => lkSfX64AllCode ++ c ++ NativeBvSolve.bvSolveNativeCert.code)
    kissatNbCode_eq_lkSfNbX64Code

/-- Unconditional unfolding bridge (`0` hypotheses!) proving ALL `6` conjuncts of
`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img` directly from `Kissat1398RoBuilt img`. -/
theorem kissat1398RoBuilt_to_lkSfNbX64Built :
    ∀ img : RoCodeImage,
      Kissat1398RoBuilt img → Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img := by
  intro img h
  obtain ⟨hAsm, hVal, hNx, hConf, hSf, hPos⟩ := h
  exact ⟨kissat1398Code_eq_lkSfNbAllX64Code ▸ hAsm, hVal, hNx, hConf, hSf, hPos⟩

/-- Exact `5`-field x86-64 emit-leaf interface (`MR 102` `LkSfX64EmitLeaf`). -/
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

/-- **Unconditional `0`-Hypothesis (`isForall = false`) Discharge of ALL `5/5` Fields of
`LkSfX64EmitLeaf` (`kissatX64EmitLeaf_uncond`):** closes Leaf 1 completely using `MR 100`
(`SF-E2a`) exposed definitions and equality lemmas! -/
theorem kissatX64EmitLeaf_uncond : LkSfX64EmitLeaf where
  hBuiltOfKissat := kissat1398RoBuilt_to_lkSfNbX64Built
  hBinEq := rfl
  hCsEq := fun _ _ _ => rfl
  hExtDisj := Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0_disj
  hCodeAddrs := fun _ h => Lk4fSingleFileNativeBinX64Emit.lkSfNbCodeAddrsNonNull_to_base h

/-- **Zero-hypothesis (`isForall = false`) kernel existence of `Lk4fSingleFileX64Emit.lkSfX64Built`
on the real `899`-fn SingleFile x86-64 `RoCodeImage` (`<= std3`).** -/
theorem exists_lkSfX64Built_closed : ∃ img : RoCodeImage, lkSfX64Built img :=
  exists_lkSfX64Built

/-- **HEADLINE `0`-HYPOTHESIS (`isForall = false`) KERNEL EXISTENCE OF THE REAL `1,398`-FN KISSAT
X86-64 `RoCodeImage` (`exists_lkSfNbX64Built_kissat1398_zero_hyp`, `<= std3`, `0` Arm64 imports):**
proves `∃ img : RoCodeImage, Kissat1398RoBuilt img ∧ lkSfNbX64Built img ∧ img.roRelocs.length = 2
∧ (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧ (img.roEntry?
"lk_sf_nb_trig_bv_solve").isSome = true` directly from `MR 70`'s 99-chunk `kissat1398Img` and
`kissat1398RoBuilt_to_lkSfNbX64Built`! -/
theorem exists_lkSfNbX64Built_kissat1398_zero_hyp :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true := by
  have hb := kissat1398Img.built6
  have hK : Kissat1398RoBuilt kissat1398Img.roImg :=
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
  refine ⟨kissat1398Img.roImg, hK, kissat1398RoBuilt_to_lkSfNbX64Built _ hK, ?_, rfl, rfl⟩
  have hr : kissat1398Img.roImg.roRelocs = kissatPack.roRelocs := hb.2.2.2.2.2.2.2.2
  rw [hr]; rfl

/-- Extract all `13` SingleFile callback pointers (`SfSnapRoAddrs roS`) directly from
`LkSfCodeAddrsNonNull roS` (`0` extra hypotheses). -/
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
  obtain ⟨pCb, hCb, _⟩ := h "lk_sf_mode_v_cb" (by decide)
  obtain ⟨pExec, hExec, _⟩ := h "lk_sf_corevm_exec_cb" (by decide)
  exact ⟨⟨⟨pChk, pES, pIP, pDE, pAI, hChk, hES, hIP, hDE, hAI⟩,
    ⟨pWhnf, pInf, pIChk, pIEs, pIEt, pIDeq, hWhnf, hInf, hIChk, hIEs, hIEt, hIDeq⟩,
    pCb, pExec, hCb, hExec⟩⟩

/-- Unconditional `SfModeVBlobSafeMeta` discharge for `mv_kissat` (`0` hypotheses). -/
theorem mv_kissat_safeMeta :
    ∀ mvM, univDecodeModeVBlobPure mv_kissat = some mvM → SfModeVBlobSafeMeta mvM := by
  intro mvM hDec
  obtain ⟨blob, hLkmv, hRsl, hEv, hRo, hPm⟩ := asm_mv_kissat_lkmv_headers
  obtain ⟨hRslEq, hEvEq, hRoEq, hPmEq⟩ := asm_univDecodeModeV_headers_eq hLkmv hDec
  refine ⟨fun nm h => (by rw [hRslEq, hRsl] at h; cases h),
    fun nm h => (by rw [hEvEq, hEv] at h; cases h; decide),
    fun e h => (by rw [hRoEq, hRo] at h; cases h),
    fun e h => (by rw [hPmEq, hPm] at h; cases h)⟩

/-! ## 2. Bucket-1 (`UnivKissat10Bucket1Plug`, `0` Leaf Hyps) & Bucket-2 (`MR 103 + 105`) Wiring -/

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-- Unconditional `0`-hypothesis `hpolyBv` discharge directly on
`Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin` via `kissatX64EmitLeaf_uncond.hBinEq` and
`SF-D1b`'s `bvSolve_universal_alignedSlabIndep`. -/
theorem asm_hpolyBv_emit_zero_hyp :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
          b0 b1 workCap rc := by
  rw [kissatX64EmitLeaf_uncond.hBinEq]
  exact bvSolve_universal_alignedSlabIndep

/-- Canonical Pass-1 plain `Γ` instantiated on the real x86-64 SingleFile modules. -/
def asmΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

/-- Canonical Pass-1 `Γnb` for `lkSfNativeBinMod` parameterized by `bins`. -/
def asmΓnb (bins : List VerifiedNativeBin) : RoState → Env :=
  fun roS => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS bins

/-- Canonical Pass-2 `Γ` (`sfCanonΓWithNb`) dispatching BOTH `lk_sf_mode_v_cb` AND
`lk_sf_native_bin_cb`. -/
def asmΓwithNb (bins : List VerifiedNativeBin) : RoState → Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) bins

/-- `0`-hypothesis `LkSf5StageWpHypWithAddrs` discharge for `asmΓwithNb` via `sfCanonΓWithNb_ok`. -/
theorem asm_hwp_withNb (bins : List VerifiedNativeBin) :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule asmΓplain (asmΓwithNb bins)
      (lkSfCoreVmCodeSpec asmΓplain) (sfModeVAndNbCodeSpec asmΓplain (asmΓnb bins))
      (lkSfIndCodeSpec (asmΓwithNb bins)) (lkSfAdCodeSpec asmΓplain (asmΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  let ok := sfCanonΓWithNb_ok asm_canonDeps bins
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

/-- `0`-hypothesis `hwpNb` discharge for `asmΓnb bins` over `lkSfNativeBinMod.fns`. -/
theorem asm_hwpNb (bins : List VerifiedNativeBin) (roS : RoState) :
    ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, asmΓnb bins roS g.name g.as g.rs xs m P E →
        Func.wpRoInd roS (asmΓnb bins roS) (lkSfNativeBinsCodeSpec roS bins) g.body xs m P E :=
  sfNativeBinPlainΓ_wpNb roS bins asm_nbDisjL1 asm_nbDisjL2Plain

/-- `0`-hypothesis `hnbExtAgree` discharge for `asmΓnb bins` vs `asmΓplain` on every non-`nb`
symbol. -/
theorem asm_hnbExtAgree (bins : List VerifiedNativeBin) (roS : RoState) {g : Sym}
    (hg : g ∉ lkSfNativeBinMod.fns.map Fn.name) {as bs : List Ty} :
    ∀ xs m Q X, asmΓnb bins roS g as bs xs m Q X → asmΓplain roS g as bs xs m Q X :=
  fun xs m Q X h => sfNativeBinPlainΓ_extAgree roS bins hg xs m Q X h

/-- Unconditional 3-leaf `lk_sf_check_decl_hooks` spec on the real x86-64 SingleFile modules
(ALL THREE add-decl leaf specs `lkExprCheckStructuralSafeSpec`, `lkEnvUpdateCleanSingleSafeSpec`,
and `lkEnvAddQuotSafeSpec` permanently plugged in by `UnivKissat10Bucket1Plug`). -/
abbrev asmUncondLeaf2DeclSpec (roS : RoState) : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfUncondLeaf2DeclSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS

/-- `0`-hypothesis monotonicity of `asmUncondLeaf2DeclSpec`. -/
theorem asmUncondLeaf2DeclSpec_mono (roS : RoState) :
    SpecMono (asmUncondLeaf2DeclSpec roS) :=
  sfUncondLeaf2DeclSpec_mono lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
    (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS

/-- `0`-hypothesis `sf3bEnvAt ... sf3bPreDeclsHooks` membership of `"lk_sf_check_decl_hooks"` at
`asmUncondLeaf2DeclSpec` (`0` leaf `.Has` hyps, `0` `hndRt` hyps). -/
theorem asmUncondLeaf2DeclSpec_has (roS : RoState) :
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks" (asmUncondLeaf2DeclSpec roS) :=
  sf3b_has_uncondLeaf2DeclSpec asm_canonDeps true roS (Env.le_refl _)

/-- Concrete domain specialized to `#[bs_kissat, mv_kissat]`. -/
def kissatConcreteDom : NativeDom :=
  fun ins => decide (ins = #[bs_kissat, mv_kissat])

/-- `kissatConcreteDom` holds on `#[bs_kissat, mv_kissat]`. -/
theorem kissatConcreteDom_bs_mv : kissatConcreteDom #[bs_kissat, mv_kissat] = true := by
  unfold kissatConcreteDom
  generalize (#[bs_kissat, mv_kissat] : NativeInputs) = ins
  exact decide_eq_true rfl

/-- `kissatConcreteDom` implies `nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes`.
-/
theorem kissatConcreteDom_implies_arenaDom (ins : NativeInputs)
    (h : kissatConcreteDom ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes ins = true := by
  unfold kissatConcreteDom at h
  have hEq : ins = #[bs_kissat, mv_kissat] := of_decide_eq_true h
  subst hEq
  exact sfUnivModeVArenaDomChecked_implies_arenaDom _ sfUnivModeVArenaDomChecked_bs_mv_kissat

/-- **Remaining Bucket-1 Total-Safety Builder Slot (`LkSfBucket1ReachMpzLeaf`):**
exact residual after `UnivKissat10Bucket1Plug` (`MR 95 + 98 + 101 + 106`) unconditionally
discharged ALL THREE add-decl leaves (`lk_expr_check_structural`, `lk_env_update_clean_single`,
`lk_env_add_quot`) AND `(lkSfRtLiveMod.fns.map Fn.name).Nodup` (`0` leaf hypotheses!). Holds ONLY
parametric `tc4 : SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`, `hModeVHook`, `hMvSafe`, and
`hNbSafe`. -/
structure LkSfBucket1ReachMpzLeaf {Ix : Type}
    (invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred)
    (roS : RoState) (ra : SfSnapRoAddrs roS) (rt : BitVec 64) : Type 1 where
  tc4 : SfSnapTc4ReachMpzBridge invMs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS rt
  addIndGlue : SfFinalAddIndGlueSlot lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS rt
  hModeVHook : SfUncondLeaf2ModeVHookHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS ra
    (rt := rt)
  hMvSafe : SfFinalMvProofSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS ra.pExec rt
  hNbSafe : SfFinalNbProofSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS rt

/-- Direct `UnivKissat10Bucket1Plug` `SfSafeSnap3Slots` projection (`0` leaf hyps;
`.declSpec = asmUncondLeaf2DeclSpec roS` by `rfl`). -/
noncomputable def LkSfBucket1ReachMpzLeaf.toSlots {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    (b1 : LkSfBucket1ReachMpzLeaf invMs roS ra rt) :
    SfSafeSnap3Slots lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS ra rt :=
  sfSafeSnap3Slots_of_reachMpz_uncondLeaf2 ra b1.tc4 b1.addIndGlue b1.hModeVHook b1.hMvSafe
    b1.hNbSafe

/-- Direct Plain-mode step-safety discharge via `sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2`
(`0` leaf hyps!). -/
theorem LkSfBucket1ReachMpzLeaf.plainStepSafe {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    (b1 : LkSfBucket1ReachMpzLeaf invMs roS ra rt) :
    SfSnapPlainStepSafeHyp (asmUncondLeaf2DeclSpec roS)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfSnapPlainStepSafeHyp_of_reachMpz_uncondLeaf2 asm_canonDeps asm_budgetApi asm_tcSub_l2 true roS
    (Env.le_refl _) (by decide) (by decide) ra b1.tc4 b1.addIndGlue

/-- Direct Mode-V step-safety discharge on `mv_kissat` via
`sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2` + `mv_kissat_safeMeta` (`0` leaf hyps!). -/
theorem LkSfBucket1ReachMpzLeaf.modeVStepSafe_kissat {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    (b1 : LkSfBucket1ReachMpzLeaf invMs roS ra rt) :
    SfSnapModeVStepSafeHyp (asmUncondLeaf2DeclSpec roS)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mv_kissat :=
  sfSnapModeVStepSafeHyp_of_reachMpz_uncondLeaf2 asm_canonDeps asm_budgetApi asm_tcSub_l2 true roS
    (Env.le_refl _) (by decide) (by decide) ra mv_kissat_safeMeta b1.tc4 b1.addIndGlue
    b1.hModeVHook b1.hMvSafe

/-- Direct Kissat `[bvSolveVerifiedBin]` `lk_sf_native_bin_cb` callback total-safety discharge. -/
theorem LkSfBucket1ReachMpzLeaf.kissatAccelCb {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    (b1 : LkSfBucket1ReachMpzLeaf invMs roS ra rt)
    {pNbCb : BitVec 64} (hNbCb : roS.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec asmΓplain (asmΓnb [bvSolveVerifiedBin]) roS)
      rt pNbCb cbCtx
      (SfNativeBinCtxInv roS [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) := by
  unfold asmΓplain asmΓnb
  exact sfSnapKissatAccelCb_of_compiled asm_canonDeps roS (Env.le_refl _) lkSfRtLiveMod_fns_nodup
    hNbCb b1.hNbSafe

/-- Direct x86-64 instantiation of `UnivKissat10Bucket1Plug`'s
`lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked` on real
compiled x86-64 `WithNb` modules for `#[bs_kissat, mv_kissat]` (`0` leaf hyps, `0` module-dep /
budget-api / `hDom` / `hMvMetaAll` / `hSafePlainIn` / `hSafeMvIn` hyps). -/
theorem asm_hbody_reachMpz_uncondLeaf2_withNb_kissat_x64 {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    (roS : RoState) (ra : SfSnapRoAddrs roS)
    {pNbCb : BitVec 64} (hNbCb : roS.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (b1 : LkSfBucket1ReachMpzLeaf invMs roS ra (scrBufs[0]!).1)
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (asmUncondLeaf2DeclSpec roS) (asmUncondLeaf2DeclSpec roS)
        slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd roS (asmΓwithNb [bvSolveVerifiedBin] roS)
      (sfAdCodeSpec asmΓplain (asmΓwithNb [bvSolveVerifiedBin]) roS)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) ∧
    (∀ (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64),
      SfModeVAccelCbTotalSafe
        (sfModeVAndNbCodeSpec asmΓplain (asmΓnb [bvSolveVerifiedBin]) roS)
        (scrBufs[0]!).1 pNbCb cbCtx
        (SfNativeBinCtxInv roS [bvSolveVerifiedBin] (scrBufs[0]!).1 cbCtx blk pins np tbl trBuf
          singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
        (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H)) := by
  unfold asmΓwithNb asmΓplain asmΓnb
  exact lk_sf_check_arena_native_modeV_hbody_reachMpz_uncondLeaf2_withNb_and_kissat_domChecked
    asm_canonDeps asm_budgetApi asm_tcSub_l2 roS (Env.le_refl _) (by decide) (by decide)
    ra hNbCb b1.tc4 b1.addIndGlue b1.hModeVHook b1.hMvSafe b1.hNbSafe
    (asmUncondLeaf2DeclSpec_mono roS)
    sfUnivModeVArenaDomChecked_bs_mv_kissat hin hscr hnwi
    (fun _ => mv_kissat_safeMeta) hm hStep
    (fun _ => b1.plainStepSafe) (fun _ => b1.modeVStepSafe_kissat)

private theorem lkSfCheckDeclHooksSpec_imp_addDecl {roS : RoState}
    {S1 S2 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hImp : ∀ xs m Q, S1 xs m Q (fun _ _ _ _ => False) → S2 xs m Q (fun _ _ _ _ => False))
    {xs m Q X}
    (h : lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec S1 xs m Q X) :
    lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec S2 xs m Q X := by
  rcases xs with ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩
  dsimp only [lkSfCheckDeclHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    refine ⟨env, upEnv, R0, hm0, ?_⟩
    by_cases he : env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact hbr
    · rw [ite_eq_right he] at hbr ⊢
      refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
      by_cases hc0 : ctxRaw = 0#64
      · rw [ite_eq_left hc0] at h1 ⊢; exact h1
      · rw [ite_eq_right hc0] at h1 ⊢
        refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
        by_cases ho0 : opsRaw = 0#64
        · rw [ite_eq_left ho0] at h2 ⊢; exact h2
        · rw [ite_eq_right ho0] at h2 ⊢
          rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, ha1, ha2, ha3, ha4, ha5, hm2, hcont⟩
          exact ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, ha1, ha2, ha3, ha4, ha5, hm2,
            fun m3 hm3 => hImp _ _ _ (hcont m3 hm3)⟩

private theorem sfLoopStepSoundPrefixGuided_weaken {CanonAxOk : LkAxiomVal → Prop}
    {dsAll : List LkDecl}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → SpecVEnv → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_in S_in' S_out S_out' : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hIn : ∀ xs m Q, S_in' xs m Q (fun _ _ _ _ => False) → S_in xs m Q (fun _ _ _ _ => False))
    (hOut : ∀ xs m Q, S_out xs m Q (fun _ _ _ _ => False) → S_out' xs m Q (fun _ _ _ _ => False))
    (hStep : SfLoopStepSoundPrefixGuided CanonAxOk dsAll PrefixInv StInitMem KeepFrame KeepMeta
      S_in S_out rt pool st envPtr declsPtr hooks) :
    SfLoopStepSoundPrefixGuided CanonAxOk dsAll PrefixInv StInitMem KeepFrame KeepMeta
      S_in' S_out' rt pool st envPtr declsPtr hooks :=
  fun idx p ps d ds budSub bud oc lkenv env H F_used m Q hLt hDrop hAt hInv hSup hPol hLive hKm
      hm hPre =>
    hOut _ _ _ (hStep idx p ps d ds budSub bud oc lkenv env H F_used m Q hLt hDrop hAt hInv hSup
      hPol hLive hKm hm (hIn _ _ _ hPre))

private abbrev asmAdExtSpec (roS : RoState) : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkEnvAddDeclExtSpec
    (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS)
    lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec

/-- **Remaining Bucket-2 Hook-Step Builder Slot (`LkSfBucket2HookStepLeaf`):**
wired directly through `MR 103` (`UnivKissat10HookStepModeV`'s `SfKissat10PrefixSemPack`,
`SfKissat10ModeVNonIndWiring`, `SfKissat10IndBridgePackStd`, and
`sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd`) with `PrefixInv := kissat10ModeVPrefixInv`
pinned from `MR 105` (`hExtra0 := kissat10ModeVPrefixInv_zero` and terminal `rc = 0` closure
`kissat10ModeVPrefixInv_ten_closed` are BOTH `0`-hypothesis!). Holds ONLY the unmerged semantic,
Mode-V non-inductive wiring, `.inductDecl` bridge, and inner `lkEnvAddDeclExtSpec ↔
lkAddDeclFull{Entry,Body}Spec` spec-implication slots. -/
structure LkSfBucket2HookStepLeaf (roS : RoState) : Type 1 where
  GEnvInv : VBudget → VBudget → SpecVEnv →
    (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop
  Γext : Env
  Γcb : Env
  Ψ : RoState → CodeSpecEnv
  Ψtc : CodeSpecEnv
  hΨm : ∀ roS', CodeSpecMono (Ψ roS')
  hcs : CodeSpec.Conforms roS (lkAddDeclIndFullEnv Γext Ψ roS) (Ψ roS)
  sem : SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv
  wiring : ∀ slabPtr envRaw : BitVec 64,
    SfKissat10ModeVNonIndWiring lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      roS Γext Γcb Ψ Ψtc slabPtr 0#64 envRaw sfTcStateInitMem
  indPack : ∀ slabPtr envRaw : BitVec 64,
    SfKissat10IndBridgePackStd kissat10ModeVPrefixInv Γext Ψ roS slabPtr 0#64 envRaw
      sfTcStateInitMem
  hEntryImp : ∀ xs m Q, asmAdExtSpec roS xs m Q (fun _ _ _ _ => False) →
    lkAddDeclFullEntrySpec Γext Ψ roS xs m Q (fun _ _ _ _ => False)
  hBodyImp : ∀ xs m Q, lkAddDeclFullBodySpec Γext Ψ roS xs m Q (fun _ _ _ _ => False) →
    asmAdExtSpec roS xs m Q (fun _ _ _ _ => False)

/-- Direct `MR 103 + MR 105` `SfLoopStepSoundPrefixGuided` lift onto `asmUncondLeaf2DeclSpec roS`
for `kissat10ModeVPrefixInv` on `bs_kissat_decls`. -/
theorem LkSfBucket2HookStepLeaf.toPrefixGuidedStep {roS : RoState}
    (b2 : LkSfBucket2HookStepLeaf roS) (slabPtr hooks envRaw stRaw declsPtr : BitVec 64) :
    SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 bs_kissat_decls kissat10ModeVPrefixInv
      sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      (asmUncondLeaf2DeclSpec roS) (asmUncondLeaf2DeclSpec roS)
      slabPtr 0#64 stRaw envRaw declsPtr hooks :=
  sfLoopStepSoundPrefixGuided_weaken
    (fun _ _ _ h => lkSfCheckDeclHooksSpec_imp_addDecl b2.hEntryImp h)
    (fun _ _ _ h => lkSfCheckDeclHooksSpec_imp_addDecl b2.hBodyImp h)
    (sfLoopStepSoundPrefixGuided_kissat10_of_prefixAndInd b2.hΨm b2.hcs b2.sem
      (b2.wiring slabPtr envRaw) (b2.indPack slabPtr envRaw))

/-! ## 3. Headline Assembled x86-64 Kissat Capstone -/

/-- Concrete `#[bs_kissat, mv_kissat]` assembled native postcondition uniting
`sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`, `SfStreamSoundCastB7Ext
(kissat10ModeVPrefixInv 10)`, and the unconditional `MR 105` `kissat10ModeVPrefixInv_ten_closed`
extraction (`WFStd3CastB7`, `TrEnvCastB7`, `EnvFreshAligned`, `¬ False` when `False` is declared,
`vNameKissatUnsatOk` constant entry, and `HasTypeCast` of `kissat_unsat_ok` at `ret = 20`). -/
def kissatAssembledPost (ins : NativeInputs) (obs : NativeObs) : Prop :=
  sfUnivStepNativePostCastB LkAxiomIsCanonStd3 ins obs ∧
  sfUnivNativePostCastB LkAxiomIsCanonStd3 ins obs ∧
  (obs.rc = 0#64 →
    SfStreamSoundCastB7Ext (kissat10ModeVPrefixInv 10) ∧
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv' : LkEnv) (env' : SpecVEnv),
      WFStd3CastB7 budSub' bud' env' oc' ∧
      TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
      kissat10ModeVPrefixInv 10 budSub' bud' oc' lkenv' env' ∧
      (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
        ¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      env'.constants vNameKissatUnsatOk =
        some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ ∧
      HasTypeCast env' oc' 0 [] (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20))

/-- **End-to-End `1,398`-Fn X64 Mode-V `byteSemRoRel` Assembled Spec
(`wire_nbX64_spec_assembled`):** plugs `kissatX64EmitLeaf_uncond` (`0` hyps!), `MR 100`
(`lkSfNativeBinX64_spec_byteSemRoRel`), `UnivKissat10Bucket1Plug` (`0` leaf hyps!), `MR 103`
(`LkSfBucket2HookStepLeaf.toPrefixGuidedStep`), `MR 105` (`kissat10ModeVPrefixInv_zero` +
`kissat10ModeVPrefixInv_ten_closed`), and `MR 96`
(`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`) directly onto `Amd64.Native.byteSemRoRel`! -/
theorem wire_nbX64_spec_assembled {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hB1 : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      ∀ (ra : SfSnapRoAddrs roS) (rt : BitVec 64), LkSfBucket1ReachMpzLeaf invMs roS ra rt)
    (hB2 : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      LkSfBucket2HookStepLeaf roS) :
    img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) kissatAssembledPost := by
  let bins : List VerifiedNativeBin := [bvSolveVerifiedBin]
  have hCsFun : Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec asmΓplain (asmΓnb bins) =
      sfModeVAndNbCodeSpec asmΓplain (asmΓnb bins) :=
    funext fun roS => kissatX64EmitLeaf_uncond.hCsEq asmΓplain (asmΓnb bins) roS
  have hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule asmΓplain (asmΓwithNb bins)
      (lkSfCoreVmCodeSpec asmΓplain)
      (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec asmΓplain (asmΓnb bins))
      (lkSfIndCodeSpec (asmΓwithNb bins))
      (lkSfAdCodeSpec asmΓplain (asmΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) := by
    rw [hCsFun]; exact asm_hwp_withNb bins
  exact Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
    asmΓplain (asmΓnb bins) (asmΓwithNb bins) hwp
    (fun roS _ _ => by rw [kissatX64EmitLeaf_uncond.hBinEq]; exact asm_hwpNb bins roS)
    (fun roS p hp => asm_hnbExtAgree bins roS (kissatX64EmitLeaf_uncond.hExtDisj p hp))
    asm_hpolyBv_emit_zero_hyp
    Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
    lk_sf_check_arena_native.body asm_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen)
    kissatConcreteDom_implies_arenaDom
    fun roS hc hA ins hdom inBufs scrBufs hin hscr hnwi _ m hm _ => by
      have hIns : ins = #[bs_kissat, mv_kissat] := of_decide_eq_true hdom
      subst hIns
      obtain ⟨ra⟩ :=
        exists_sfSnapRoAddrs_of_codeAddrsNonNull (kissatX64EmitLeaf_uncond.hCodeAddrs roS hA)
      let b1 := hB1 roS hc hA ra (scrBufs[0]!).1
      let b2 := hB2 roS hc hA
      have hWp :
          Func.wpRoInd roS (asmΓwithNb [bvSolveVerifiedBin] roS)
            (sfAdCodeSpec asmΓplain (asmΓwithNb [bvSolveVerifiedBin]) roS)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
                sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat]
                  ⟨rets.1, outs⟩ ∧
                sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
                (rets.1 = 0#64 →
                  SfStreamSoundCastB7Ext (kissat10ModeVPrefixInv bs_kissat_decls.length)))
            (fun _ _ _ _ => False) := by
        unfold asmΓwithNb asmΓplain
        by_cases hmv0 : (inBufs[1]!).1 = 0#64
        · exact sfTcSnapKissat10_modeV_withNb_prefixGuided_closed
            (EnvInv :=
              LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv)
            (TcInv := sfSnapTcInv) (MvTcInv := sfSafeMvTcInv)
            asm_canonDeps asm_budgetApi asm_tcSub_l2 roS (Env.le_refl _) lkSfRtLiveMod_fns_nodup
            (by decide) (by decide)
            (asmUncondLeaf2DeclSpec_mono roS) (asmUncondLeaf2DeclSpec_mono roS)
            (asmUncondLeaf2DeclSpec_has roS)
            hin hscr hnwi (fun _ => ra.hCb) (fun _ => ra.hExec) hm
            LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty
            sfSnapTcInv_init (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
            (fun _ => b1.plainStepSafe) (fun _ => b1.plainStepSafe)
            (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
            kissat10ModeVPrefixInv_zero b2.toPrefixGuidedStep
        · exact sfTcSnapKissat10_modeV_withNb_prefixGuided_closed
            (EnvInv := sfSnapEnvInv) (TcInv := sfSnapTcInv) (MvTcInv := sfSafeMvTcInv)
            asm_canonDeps asm_budgetApi asm_tcSub_l2 roS (Env.le_refl _) lkSfRtLiveMod_fns_nodup
            (by decide) (by decide)
            (asmUncondLeaf2DeclSpec_mono roS) (asmUncondLeaf2DeclSpec_mono roS)
            (asmUncondLeaf2DeclSpec_has roS)
            hin hscr hnwi (fun _ => ra.hCb) (fun _ => ra.hExec) hm
            sfSnapEnvInv_empty sfSnapTcInv_init
            (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
            (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
            (fun _ => b1.modeVStepSafe_kissat) (fun _ => b1.modeVStepSafe_kissat)
            kissat10ModeVPrefixInv_zero b2.toPrefixGuidedStep
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m hWp
      rintro rets m' ⟨outs, hRO, hSP, hNP, hB⟩
      refine ⟨outs, hRO, hSP, hNP, fun hrc => ?_⟩
      have hExt0 := hB hrc
      rw [bs_kissat_decls_length] at hExt0
      have ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hP, _⟩ := hExt0
      obtain ⟨_, _, _, hNotF, hConstOk, hTyOk⟩ := kissat10ModeVPrefixInv_ten_closed hP
      exact ⟨hExt0, budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hP,
        hNotF, hConstOk, hTyOk⟩

/-- **HEADLINE ASSEMBLED X86-64 KISSAT CAPSTONE (`kraken_x64_leankernel_kissat_sound_assembled`,
`<= std3`, `0` Arm64 imports):**
Instantiates the REAL `1,398`-fn Kissat x86-64 `RoCodeImage` with `0` image/emit hypotheses via
`exists_lkSfNbX64Built_kissat1398_zero_hyp` + `kissatX64EmitLeaf_uncond` (`MR 70 + MR 100`),
wires `UnivKissat10Bucket1Plug` (`MR 95 + 98 + 101 + 106`, `0` leaf hyps!), `MR 103`
(`LkSfBucket2HookStepLeaf`), `MR 105` (`kissat10ModeVPrefixInv`, `kissat10ModeVPrefixInv_zero`,
`kissat10ModeVPrefixInv_ten_closed`, `bvSolve_kissatUnsat_evalNativeBinRc_20`), and `MR 96`
(`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`) directly onto `Amd64.Native.byteSemRoRel` on
`#[bs_kissat, mv_kissat]`, leaving ONLY the two unmerged builder slots (`hB1` and `hB2`). -/
theorem kraken_x64_leankernel_kissat_sound_assembled {Ix : Type}
    {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    (hB1 : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      ∀ (ra : SfSnapRoAddrs roS) (rt : BitVec 64), LkSfBucket1ReachMpzLeaf invMs roS ra rt)
    (hB2 : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      LkSfBucket2HookStepLeaf roS) :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
      -- 1. Real `Amd64.Native.byteSemRoRel` execution specs on `#[bs_kissat, mv_kissat]`:
      (img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) kissatAssembledPost ∧
        img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) ∧
        img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3)) ∧
      -- 2. Concrete `#[bs_kissat, mv_kissat]` Mode-V `rc = 0` soundness + `MR 105` Kissat accel:
      (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
        sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
        sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
        (∀ obs : NativeObs,
          img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
            #[bs_kissat, mv_kissat] obs →
          obs.rc = 0#64 →
            SfStreamSoundCastB7Ext (kissat10ModeVPrefixInv 10) ∧
            ∃ (budSub' bud' : VBudget)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : SpecVEnv),
              WFStd3CastB7 budSub' bud' env' oc' ∧
              TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
              kissat10ModeVPrefixInv 10 budSub' bud' oc' lkenv' env' ∧
              (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                ¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])) ∧
              env'.constants vNameKissatUnsatOk =
                some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ ∧
              HasTypeCast env' oc' 0 [] (.const vNameKissatUnsatOk [])
                (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) ∧
        evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
        NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
        BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
        BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat ∧
        (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
          blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
          blob.pins.length = 12 ∧
          blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) := by
  obtain ⟨img, hK, hbuilt, hRel, hTbl, hTrig⟩ := exists_lkSfNbX64Built_kissat1398_zero_hyp
  have hSpecAsm := wire_nbX64_spec_assembled img hbuilt hB1 hB2
  have hSpecStep : img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecAsm.1, Amd64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.1) hSpecAsm.2⟩
  have hSpecLegacy : img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecAsm.1, Amd64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.2.1) hSpecAsm.2⟩
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  exact ⟨img, hK, hbuilt, hRel, hTbl, hTrig, ⟨hSpecAsm, hSpecStep, hSpecLegacy⟩,
    sfUnivModeVArenaDomChecked_bs_mv_kissat, sfUnivModeVArenaDom_bs_mv_kissat,
    sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2,
    fun obs hret hrc0 =>
      (RoCodeImage.post_of_returns hSpecAsm kissatConcreteDom_bs_mv hret).2.2 hrc0,
    bvSolve_kissatUnsat_evalNativeBinRc_20,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩

/-! ## 4. Standalone `0`-Hypothesis (`isForall = false`) Assembled X64 Convergence Witness -/

/-- **Standalone `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) Assembled X64
Convergence Capstone (`kissat_x64_assembled_zero_hyp`, `<= std3`):**
Unites `exists_lkSfX64Built_closed`, `exists_lkSfNbX64Built_kissat1398_zero_hyp` (`MR 70 + 100`),
`kissatX64EmitLeaf_uncond` (ALL `5/5` emit fields!), `wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp`
(`MR 98 + 101 + 106` all-3-leaf real-C0 execution!), `bvSolve_kissatUnsat_evalNativeBinRc_20` +
`kissat10ModeVPrefixInv_zero` + `kissat10_modeV_step10_accel_closed` (`MR 105`),
`sfTcSnapKissat10_crNorm_and_policy_closed` (`MR 96`), `asm_hpolyBv_emit_zero_hyp`,
`mv_kissat_safeMeta`, and Pass-2 `WithNb` X64 wiring in ONE `<= std3` `0`-Arm64 module! -/
theorem kissat_x64_assembled_zero_hyp :
    -- 1. `MR 70 + MR 100`: `0`-hyp `899`-fn SingleFile + `1,398`-fn Kissat `lkSfNbX64Built`
    --    images + unconditional 5/5 `LkSfX64EmitLeaf`:
    ((∃ imgSf : RoCodeImage, lkSfX64Built imgSf) ∧
      (∃ imgK : RoCodeImage,
        Kissat1398RoBuilt imgK ∧
        Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built imgK ∧
        imgK.roRelocs.length = 2 ∧
        (imgK.roEntry? "lk_sf_native_bin_table").isSome = true ∧
        (imgK.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true) ∧
      LkSfX64EmitLeaf) ∧
    -- 2. `UnivKissat10Bucket1Plug` (`MR 98 + 101 + 106`): all 3 real compiled leaves in
    --    `sfCanonΓL1 lkSfRtLiveMod`:
    ((sfCanonΓL1 lkSfRtLiveMod UnivLeafQuotSafeWitness.witQuotRo).Has
        "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
      (sfCanonΓL1 lkSfRtLiveMod UnivLeafQuotSafeWitness.witQuotRo).Has
        "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
      (sfCanonΓL1 lkSfRtLiveMod UnivLeafQuotSafeWitness.witQuotRo).Has
        "lk_env_add_quot" lkEnvAddQuotSafeSpec) ∧
    -- 3. `MR 105` + `MR 96`: Mode-V Kissat `evalNativeBinRc = 20#64`, `kissat10ModeVPrefixInv 0`,
    --    `envKissat10` consistency + `kissat_unsat_ok`, & `hpolyBv` on Emit `bvSolveVerifiedBin`:
    (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
        kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
      kissat10ModeVPrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
        {} LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty ∧
      WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      (∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
          Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64,
          NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
            b0 b1 workCap rc)) ∧
    -- 4. Concrete `#[bs_kissat, mv_kissat]` domain, SafeMeta, & Pass-2 `WithNb` X64 wiring:
    (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      (∀ mvM, univDecodeModeVBlobPure mv_kissat = some mvM → SfModeVBlobSafeMeta mvM) ∧
      (∀ roS : RoState,
        SpecMono (asmUncondLeaf2DeclSpec roS) ∧
        (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
          (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
          true roS sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks"
          (asmUncondLeaf2DeclSpec roS)) ∧
      Sf5StageCanonOk lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        asmΓplain (asmΓwithNb [bvSolveVerifiedBin])
        (sfCoreVmCodeSpec asmΓplain)
        (sfModeVAndNbCodeSpec asmΓplain (asmΓnb [bvSolveVerifiedBin]))
        (sfIndCodeSpec (asmΓwithNb [bvSolveVerifiedBin]))
        (sfAdCodeSpec asmΓplain (asmΓwithNb [bvSolveVerifiedBin]))
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)) := by
  have hB1 := wit_uncondLeaf2_all3_in_sfCanonΓL1_zero_hyp
  have hStep10 := kissat10_modeV_step10_accel_closed
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  exact ⟨⟨exists_lkSfX64Built_closed, exists_lkSfNbX64Built_kissat1398_zero_hyp,
      kissatX64EmitLeaf_uncond⟩,
    hB1.1,
    ⟨bvSolve_kissatUnsat_evalNativeBinRc_20, kissat10ModeVPrefixInv_zero,
      hK.1, hK.2.1, hStep10.2.2.2, asm_hpolyBv_emit_zero_hyp⟩,
    ⟨sfUnivModeVArenaDomChecked_bs_mv_kissat, mv_kissat_safeMeta,
      fun roS => ⟨asmUncondLeaf2DeclSpec_mono roS, asmUncondLeaf2DeclSpec_has roS⟩,
      sfCanonΓWithNb_ok asm_canonDeps [bvSolveVerifiedBin]⟩⟩

/-! ## 5. Compile-Time `isForall = false`, `checkAllowedAxioms`, & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``exists_lkSfX64Built_closed, ``exists_lkSfNbX64Built_kissat1398_zero_hyp,
             ``kissatX64EmitLeaf_uncond, ``kissat_x64_assembled_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``kissatNbCode_eq_lkSfNbX64Code, ``kissat1398Code_eq_lkSfNbAllX64Code
  , ``kissat1398RoBuilt_to_lkSfNbX64Built, ``kissatX64EmitLeaf_uncond
  , ``exists_lkSfX64Built_closed, ``exists_lkSfNbX64Built_kissat1398_zero_hyp
  , ``mv_kissat_safeMeta, ``asm_hbody_reachMpz_uncondLeaf2_withNb_kissat_x64
  , ``wire_nbX64_spec_assembled, ``kraken_x64_leankernel_kissat_sound_assembled
  , ``kissat_x64_assembled_zero_hyp ]

#assert_std3 kissatNbCode_eq_lkSfNbX64Code
#assert_std3 kissat1398Code_eq_lkSfNbAllX64Code
#assert_std3 kissat1398RoBuilt_to_lkSfNbX64Built
#assert_std3 LkSfX64EmitLeaf
#assert_std3 kissatX64EmitLeaf_uncond
#assert_std3 exists_lkSfX64Built_closed
#assert_std3 exists_lkSfNbX64Built_kissat1398_zero_hyp
#assert_std3 exists_sfSnapRoAddrs_of_codeAddrsNonNull
#assert_std3 mv_kissat_safeMeta
#assert_std3 asm_hpolyBv_emit_zero_hyp
#assert_std3 asmΓplain
#assert_std3 asmΓnb
#assert_std3 asmΓwithNb
#assert_std3 asm_hwp_withNb
#assert_std3 asm_hwpNb
#assert_std3 asm_hnbExtAgree
#assert_std3 asmUncondLeaf2DeclSpec
#assert_std3 asmUncondLeaf2DeclSpec_mono
#assert_std3 asmUncondLeaf2DeclSpec_has
#assert_std3 kissatConcreteDom
#assert_std3 kissatConcreteDom_bs_mv
#assert_std3 kissatConcreteDom_implies_arenaDom
#assert_std3 LkSfBucket1ReachMpzLeaf
#assert_std3 LkSfBucket1ReachMpzLeaf.toSlots
#assert_std3 LkSfBucket1ReachMpzLeaf.plainStepSafe
#assert_std3 LkSfBucket1ReachMpzLeaf.modeVStepSafe_kissat
#assert_std3 LkSfBucket1ReachMpzLeaf.kissatAccelCb
#assert_std3 asm_hbody_reachMpz_uncondLeaf2_withNb_kissat_x64
#assert_std3 LkSfBucket2HookStepLeaf
#assert_std3 LkSfBucket2HookStepLeaf.toPrefixGuidedStep
#assert_std3 kissatAssembledPost
#assert_std3 wire_nbX64_spec_assembled
#assert_std3 kraken_x64_leankernel_kissat_sound_assembled
#assert_std3 kissat_x64_assembled_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileKissatAssembledX64
