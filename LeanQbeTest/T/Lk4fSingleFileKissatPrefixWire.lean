/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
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
# Wave-E6 Final x86-64 Kissat Prefix-Guided Convergence Capstone
(`LeanQbeTest.T.Lk4fSingleFileKissatPrefixWire`)

Strictly X64-isolated leaf convergence capstone (`checkEnvNoArm`, `0` `public import` per `[M6]`
leaf-test hygiene, `set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `checkAllowedAxioms`, compile-time `isForall = false` guards, `0`
`sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0` `maxHeartbeats`) upgrading `MR 94`
by snapping **`MR 95` (`UnivSafeSnapFinalBase` + `UnivSafeSnapFinalTop`)** AND **`MR 96`
(`UnivTcSnapKissatFinalTop`)** directly onto the real `1,398`-fn Kissat x86-64 `RoCodeImage`
(`MR 70`) under `Amd64.Native.byteSemRoRel`:

1. **Direct `1,398`-Fn Kissat `RoCodeImage` Existence & Unconditional `mv_kissat` SafeMeta:**
   - `exists_kissat1398_roCodeImage_built6` (`0` hyps, `isForall = false`): chains all `99`
     kernel-checked `DirChunkOk` shards for the real `1,398`-fn Kissat x86-64 `RoCodeImage`.
   - `exists_lkSfX64Built_closed` (`0` hyps) & `exists_lkSfNbX64Built_of_unfoldBridge`.
   - `mv_kissat_safeMeta` (`0` hyps): proves `SfModeVBlobSafeMeta mvM` unconditionally for the
     decoded concrete `mv_kissat` blob (`0` metadata side-condition!).
2. **Direct `MR 95` SafeSnap Final X64 Wiring (`LkSfSafeSnap2Leaf.toSlots`,
   `LkSfSafeSnap2Leaf.plainStepSafe`, `LkSfSafeSnap2Leaf.modeVStepSafe_kissat`,
   `LkSfSafeSnap2Leaf.kissatAccelCb`, `wire_hbody_safeFinal_withNb_kissat_x64`):**
   - Instantiates `UnivSafeSnapFinalBase.sfSafeSnap3Slots_of_lower_and_updQuot`,
     `UnivSafeSnapFinalTop.sfSnapPlainStepSafeHyp_of_lower_and_updQuot`,
     `UnivSafeSnapFinalTop.sfSnapModeVStepSafeHyp_of_lower_and_updQuot`,
     `UnivSafeSnapFinalTop.sfSnapKissatAccelCb_of_compiled`, and
     `lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked` directly on the
     real compiled x86-64 SingleFile `WithNb` modules (`0` module-dep / budget-api / `hMvMetaAll`
     hyps!).
3. **Exact 3-Minimal-Leaf Prefix-Guided Capstone
   (`wire_nbX64_spec_prefixGuided_of_3leaves`,
   `kraken_x64_leankernel_kissat_sound_prefixGuided_of_3leaves`):**
   - **Leaf 1 (`LkSfX64EmitLeaf`):** exact 5 1-liners from `Lk4fSingleFileNativeBinX64Emit.lean`.
   - **Leaf 2 (`LkSfSafeSnap2Leaf`):** wired DIRECTLY through `MR 95`
     (`sfSafeSnap3Slots_of_lower_and_updQuot` + `sfSnapPlainStepSafeHyp_of_lower_and_updQuot` +
     `sfSnapModeVStepSafeHyp_of_lower_and_updQuot` + `sfSnapKissatAccelCb_of_compiled`) onto
     `wire_sfFinalDeclSpec`.
   - **Leaf 3 (`LkSfKissat10PrefixLeaf`):** wired DIRECTLY through `MR 96`
     (`UnivTcSnapKissatFinalTop.sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`), taking ONLY
     the concrete 10-decl `bs_kissat_decls` prefix-guided step soundness (`hExtra0`,
     `SfLoopStepSoundPrefixGuided`, plus `¬ False` and `kissat_unsat_ok` extraction from
     `PrefixInv bs_kissat_decls.length`).
   - Delivers real `Amd64.Native.byteSemRoRel` execution of the `1,398`-fn Kissat `RoCodeImage` on
     `#[bs_kissat, mv_kissat]` proving `kissatPrefixPost`, `sfUnivStepNativePostCastB`,
     `sfUnivNativePostCastB`, `rc = 0#64 → SfStreamSoundCastB7Ext (PrefixInv 10)`, `¬ False`, AND
     `HasTypeCastB ... vNameKissatUnsatOk (vThmTy ...)`!
4. **Standalone `0`-Hyp Capstone (`kissat_x64_prefix_wire_zero_hyp`, `isForall = false`):**
   - Unites `exists_kissat1398_roCodeImage_built6`, `sfTcSnapKissat10_crNorm_and_policy_closed`,
     `wire_hpolyBv_zero_hyp`, `sfUnivModeVArenaDomChecked_bs_mv_kissat`, `mv_kissat_safeMeta`,
     and `MR 95` compiled proof-gate `SpecMono`/`.Has` anchors in ONE `<= std3` `0`-Arm64 module!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSingleFileKissatPrefixWire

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp (SfDeclPolicyOn)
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
  (sfTcStateInitMem sfScratchPad sfScratchOwn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
  (SfDeclStepTotalSafe sfModeVRootsBag SfModeVRootsIn sfPlainHookInv lkDecodeModeVBlkInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile
open Kernel ByteSemBridge ConcreteWitnesses FullWpCanon FullWpPlain FullWpL2Api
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
  UnivSafeSnapFinalBase UnivSafeSnapFinalTop UnivTcSnapKissatFinalTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
  (lkExprCheckStructuralSafeSpec lkExprCheckStructuralSafeSpec_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
  (sfCanonΓL1_has_expr_check_structural_safe)
open Lk4fSingleFileCommon Lk4fSingleFileRoSpec Lk4fSingleFileX64RtCert
  Lk4fSingleFileX64TcPlan Lk4fSingleFileX64TcFlat Lk4fSingleFileX64AdCert
  Lk4fSingleFileX64Emit Lk4fSingleFileSoundCommon Lk4fSingleFileRoImgExistBase
  Lk4fSingleFileRoImgExistElab Lk4fSingleFileSfImgBuilt Lk4fSingleFileKissatImgNb
  Lk4fSingleFileKissatImg1398Chunks Lk4fSingleFileKissatImgMeta Lk4fSingleFileKissatImgLit
  Lk4fSingleFileKissatImgChk0 Lk4fSingleFileKissatImgChk1 Lk4fSingleFileKissatImgChk2
  Lk4fSingleFileKissatImgChk3

/-! ## 0. Strict Arm64-Isolation Guard & Private `1,398`-Fn Shard Chaining -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatPrefixWire"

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

private theorem wire_opt_bind_some {α β : Type _} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem wire_bind_opt {α β : Type _} (o : Option α) (f : α → Option β) :
    (o >>= f) = o.bind f := rfl

private theorem wire_sfDecU8_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU8 bs = ConcreteWitnesses.sfDecU8 bs := by cases bs <;> rfl

private theorem wire_sfDecU32_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem wire_sfDecU64_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem wire_sfDecU64_drop8 {bs r : List UInt8} {n : Nat}
    (h : ConcreteWitnesses.sfDecU64 bs = some (n, r)) : r = bs.drop 8 := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [ConcreteWitnesses.sfDecU64, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem wire_sfDecBytesExact_eq :
    ∀ k bs, UnivDecodeSpec.sfDecBytesExact k bs = ConcreteWitnesses.sfDecBytesExact k bs
  | 0, _ => rfl | _ + 1, [] => rfl
  | k + 1, b :: r => by
      simp only [UnivDecodeSpec.sfDecBytesExact, ConcreteWitnesses.sfDecBytesExact,
        wire_sfDecBytesExact_eq k r]

private theorem wire_sfDecString_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold UnivDecodeSpec.sfDecString ConcreteWitnesses.sfDecString
  rw [wire_bind_opt, wire_sfDecU32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p => dsimp only [Option.bind, sfMaxStrLen]; by_cases hc : p.1 > 65536 <;>
      simp [hc, wire_sfDecBytesExact_eq]

private theorem wire_sfDecIdxListAux_eq {α : Type} (tbl : Array α) :
    ∀ k bs, UnivDecodeSpec.sfDecIdxListAux tbl k bs = ConcreteWitnesses.sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
      unfold UnivDecodeSpec.sfDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
      rw [wire_bind_opt, wire_sfDecU32_eq]
      cases ConcreteWitnesses.sfDecU32 bs with
      | none => rfl
      | some p =>
        dsimp only [Option.bind]
        cases tbl[p.1]? with
        | none => rfl
        | some _ =>
          dsimp only [bind, Option.bind]; rw [wire_sfDecIdxListAux_eq tbl k p.2]
          cases ConcreteWitnesses.sfDecIdxListAux tbl k p.2 <;> rfl

private theorem wire_sfDecIdxList_eq {α : Type} (tbl : Array α) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold UnivDecodeSpec.sfDecIdxList ConcreteWitnesses.sfDecIdxList
  rw [wire_bind_opt, wire_sfDecU32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p => dsimp only [Option.bind, sfMaxListLen]; by_cases hc : p.1 > 256 <;>
      simp [hc, wire_sfDecIdxListAux_eq]

private theorem wire_sfDecLimbsAux_eq :
    ∀ k bs, UnivDecodeSpec.sfDecLimbsAux k bs = ConcreteWitnesses.sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
      unfold UnivDecodeSpec.sfDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
      rw [wire_bind_opt, wire_sfDecU64_eq]
      cases ConcreteWitnesses.sfDecU64 bs with
      | none => rfl
      | some p =>
        dsimp only [Option.bind]; rw [wire_sfDecLimbsAux_eq k p.2]
        cases ConcreteWitnesses.sfDecLimbsAux k p.2 <;> rfl

private theorem wire_sfLimbsToNat_eq :
    ∀ ls, UnivDecodeSpec.sfLimbsToNat ls = ConcreteWitnesses.sfLimbsToNat ls
  | [] => rfl
  | _ :: ws => by
      simp only [UnivDecodeSpec.sfLimbsToNat, ConcreteWitnesses.sfLimbsToNat,
        wire_sfLimbsToNat_eq ws]

private theorem wire_sfDecNamesAux_eq :
    ∀ k acc bs, sfDecodeNamesPure k acc bs = ConcreteWitnesses.sfDecNamesAux k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
      unfold sfDecodeNamesPure sfDecodeNamePure ConcreteWitnesses.sfDecNamesAux
      simp only [wire_bind_opt, wire_sfDecU8_eq, wire_sfDecU32_eq, wire_sfDecU64_eq,
        wire_sfDecString_eq]
      cases ConcreteWitnesses.sfDecU8 bs with
      | none => rfl
      | some p =>
        rcases p with ⟨tag, bs1⟩; simp only [Option.bind_some]
        by_cases h0 : tag == 0
        · simp only [h0, ↓reduceIte, Option.bind_some, wire_sfDecNamesAux_eq k]
        by_cases h1 : tag == 1
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            simp only [Option.bind_some]
            cases acc[q.1]? with
            | none => cases ConcreteWitnesses.sfDecString q.2 <;> rfl
            | some _ =>
              simp only [Option.bind_some]
              cases ConcreteWitnesses.sfDecString q.2 with
              | none => rfl
              | some _ => simp only [Option.map_some, Option.bind_some, wire_sfDecNamesAux_eq k]
        by_cases h2 : tag == 2
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
          cases ConcreteWitnesses.sfDecU32 bs1 with
          | none => rfl
          | some q =>
            simp only [Option.bind_some]
            cases ConcreteWitnesses.sfDecU64 q.2 with
            | none => rfl
            | some _ =>
              simp only [Option.bind_some]
              cases acc[q.1]? with
              | none => rfl
              | some _ => simp only [Option.map_some, Option.bind_some, wire_sfDecNamesAux_eq k]
        simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

private theorem wire_sfDecLevelsAux_of_pure (names : Array LkName) :
    ∀ {k : Nat} {acc ls : Array LkLevel} {bs rem : List UInt8},
      sfDecodeLevelsPure names k acc bs = some (ls, rem) →
      ConcreteWitnesses.sfDecLevelsAux names k acc bs = some (ls, rem)
  | 0, _, _, _, _, h => h
  | k + 1, acc, ls, bs, rem, h => by
      unfold sfDecodeLevelsPure sfDecodeLevelPure at h
      unfold ConcreteWitnesses.sfDecLevelsAux
      simp only [wire_bind_opt, wire_sfDecU8_eq, wire_sfDecU32_eq] at h ⊢
      obtain ⟨⟨lv, bs'⟩, hL, hRest⟩ := wire_opt_bind_some h
      obtain ⟨⟨tag, bs1⟩, hU8, hL⟩ := wire_opt_bind_some hL
      rw [hU8]; simp only [Option.bind_some]
      by_cases h0 : tag == 0
      · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hL ⊢
        rcases hL with ⟨rfl, rfl⟩; exact wire_sfDecLevelsAux_of_pure names hRest
      · by_cases h1 : tag == 1
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hL ⊢
          obtain ⟨⟨u, bs2⟩, h32, hL⟩ := wire_opt_bind_some hL
          obtain ⟨lu, hlu, hL⟩ := wire_opt_bind_some hL
          rw [h32, Option.bind_some, hlu, Option.bind_some]
          split at hL
          · cases hL
          · simp only [Option.some.injEq, Prod.mk.injEq] at hL
            rcases hL with ⟨rfl, rfl⟩; exact wire_sfDecLevelsAux_of_pure names hRest
        · by_cases h23 : (tag == 2 || tag == 3) = true
          · simp only [h0, h1, h23, Bool.false_eq_true, ↓reduceIte] at hL ⊢
            obtain ⟨⟨u, bs2⟩, h32a, hL⟩ := wire_opt_bind_some hL
            obtain ⟨⟨v, bs3⟩, h32b, hL⟩ := wire_opt_bind_some hL
            obtain ⟨lu, hlu, hL⟩ := wire_opt_bind_some hL
            obtain ⟨lv0, hlv, hL⟩ := wire_opt_bind_some hL
            rw [h32a, Option.bind_some, h32b, Option.bind_some, hlu, Option.bind_some, hlv,
              Option.bind_some]
            split at hL
            · cases hL
            · simp only [Option.some.injEq, Prod.mk.injEq] at hL
              rcases hL with ⟨rfl, rfl⟩; exact wire_sfDecLevelsAux_of_pure names hRest
          · by_cases h4 : tag == 4
            · simp only [h0, h1, h23, h4, Bool.false_eq_true, ↓reduceIte] at hL ⊢
              obtain ⟨⟨ni, bs2⟩, h32, hL⟩ := wire_opt_bind_some hL
              rw [h32, Option.bind_some]
              cases hn : names[ni]? with
              | none => rw [hn] at hL; cases hL
              | some nm =>
                rw [hn] at hL; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
                rcases hL with ⟨rfl, rfl⟩; simp only [Option.bind_some]
                exact wire_sfDecLevelsAux_of_pure names hRest
            · simp only [h0, h1, h23, h4, Bool.false_eq_true, ↓reduceIte] at hL; cases hL

private theorem wire_sfDecExprOne_of_pure (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) {bs : List UInt8} {res : LkExpr × List UInt8}
    (h : sfDecodeExprPure names levels exprs bs = some res) :
    ConcreteWitnesses.sfDecExprOne names levels exprs bs = some res := by
  unfold sfDecodeExprPure at h; unfold ConcreteWitnesses.sfDecExprOne
  simp only [wire_bind_opt, wire_sfDecU8_eq, wire_sfDecU32_eq, wire_sfDecU64_eq,
    wire_sfDecString_eq, wire_sfDecIdxList_eq, wire_sfDecLimbsAux_eq, wire_sfLimbsToNat_eq] at h ⊢
  obtain ⟨⟨tag, bs1⟩, hU8, h⟩ := wire_opt_bind_some h; rw [hU8, Option.bind_some]
  by_cases h0 : tag == 0
  · simp only [h0, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := wire_opt_bind_some h; rw [hq, Option.bind_some]
    split at h
    · exact h
    · cases h
  by_cases h3 : tag == 3
  · simp only [h0, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := wire_opt_bind_some h; rw [hq, Option.bind_some]
    cases hl : levels[q.1]? <;> rw [hl] at h <;> exact h
  by_cases h4 : tag == 4
  · simp only [h0, h3, h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q, hq, h⟩ := wire_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := wire_opt_bind_some h
    rw [hq, Option.bind_some, hnm, Option.bind_some]
    cases hl : ConcreteWitnesses.sfDecIdxList levels q.2 <;> rw [hl] at h <;> exact h
  by_cases h5 : tag == 5
  · simp only [h0, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := wire_opt_bind_some h
    obtain ⟨fe, hfe, h⟩ := wire_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hfe, Option.bind_some]
    cases ha : exprs[q2.1]? <;> rw [ha] at h <;> exact h
  by_cases h67 : (tag == 6 || tag == 7) = true
  · simp only [h0, h3, h4, h5, h67, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := wire_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := wire_opt_bind_some h; obtain ⟨q4, hq4, h⟩ := wire_opt_bind_some h
    obtain ⟨nm, hnm, h⟩ := wire_opt_bind_some h; obtain ⟨te, hte, h⟩ := wire_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hq4, Option.bind_some,
      hnm, Option.bind_some, hte, Option.bind_some]
    cases hb : exprs[q3.1]? with
    | none => rw [hb] at h; cases h
    | some be =>
      rw [hb] at h
      have hbi : UnivDecodeSpec.sfDecBinderInfo (q4.1 % 4) =
          ConcreteWitnesses.sfDecBinderInfo (q4.1 % 4) := by
        cases q4.1 % 4 with
        | zero => rfl
        | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl
      simp only [Option.map_some, hbi] at h ⊢; exact h
  by_cases h8 : tag == 8
  · simp only [h0, h3, h4, h5, h67, h8, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := wire_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := wire_opt_bind_some h; obtain ⟨q4, hq4, h⟩ := wire_opt_bind_some h
    obtain ⟨q5, hq5, h⟩ := wire_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := wire_opt_bind_some h
    obtain ⟨te, hte, h⟩ := wire_opt_bind_some h; obtain ⟨ve, hve, h⟩ := wire_opt_bind_some h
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
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; obtain ⟨q2, hq2, h⟩ := wire_opt_bind_some h
    obtain ⟨q3, hq3, h⟩ := wire_opt_bind_some h; obtain ⟨nm, hnm, h⟩ := wire_opt_bind_some h
    rw [hq1, Option.bind_some, hq2, Option.bind_some, hq3, Option.bind_some, hnm, Option.bind_some]
    cases hs : exprs[q3.1]? <;> rw [hs] at h <;> exact h
  by_cases h12 : tag == 12
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; rw [hq1, Option.bind_some]
    by_cases hnl : q1.1 > 4096
    · simp only [sfMaxLimbs, hnl, ↓reduceIte] at h; cases h
    · simp only [sfMaxLimbs, hnl, ↓reduceIte] at h ⊢
      cases hl : ConcreteWitnesses.sfDecLimbsAux q1.1 q1.2 <;> rw [hl] at h <;> exact h
  by_cases h13 : tag == 13
  · simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, h13,
      Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q1, hq1, h⟩ := wire_opt_bind_some h; rw [hq1, Option.bind_some]
    cases he : exprs[q1.1]? <;> rw [he] at h <;> exact h
  simp only [h0, h3, h4, h5, h67, h8, h9, h10, h11, h12, h13, Bool.false_eq_true, ↓reduceIte] at h
  cases h

private theorem wire_sfDecExprsAux_of_pure (names : Array LkName) (levels : Array LkLevel) :
    ∀ {k : Nat} {acc es : Array LkExpr} {bs rem : List UInt8},
      sfDecodeExprsPure names levels k acc bs = some (es, rem) →
      ConcreteWitnesses.sfDecExprsAux names levels k acc bs = some (es, rem)
  | 0, _, _, _, _, h => h
  | k + 1, acc, es, bs, rem, h => by
      unfold sfDecodeExprsPure at h; unfold ConcreteWitnesses.sfDecExprsAux; rw [wire_bind_opt]
      obtain ⟨p, hp, h⟩ := wire_opt_bind_some h
      rw [wire_sfDecExprOne_of_pure names levels acc hp, Option.bind_some]
      exact wire_sfDecExprsAux_of_pure names levels h

private theorem wire_univOptTableGet_eq {α : Type} (tbl : Array α) (idx : Nat) :
    univOptTableGet tbl idx = sfOptTableGet tbl idx := rfl

private theorem wire_univDecodeModeV_headers_eq {bs : List UInt8}
    {blob : LkSfModeVBlob} {mvM : UnivModeVBlob}
    (hLkmv : decodeLkmvBlob bs = some blob)
    (hUniv : univDecodeModeVBlobPure bs = some mvM) :
    mvM.rslWpName = blob.rslWpName ∧ mvM.evalWpName = blob.evalWpName ∧
    mvM.resOkHead = blob.resOkHead ∧ mvM.prodMkHead = blob.prodMkHead := by
  unfold decodeLkmvBlob at hLkmv; unfold univDecodeModeVBlobPure univDecModeVSpec at hUniv
  simp only [wire_bind_opt, univDecU64_eq_sfDecU64, univDecU32_eq_sfDecU32,
    wire_sfDecU64_eq, wire_sfDecU32_eq, wire_univOptTableGet_eq] at hLkmv hUniv
  obtain ⟨⟨totalLen, bs1⟩, h64, hLkmv⟩ := wire_opt_bind_some hLkmv
  rw [h64, Option.bind_some] at hUniv
  split at hLkmv; · cases hLkmv
  rename_i hG1
  split at hUniv; · cases hUniv
  have hEqLen : totalLen = bs.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hG1
    exact Classical.not_not.mp fun hne => hG1 (Or.inr hne)
  rw [show (bs.take totalLen).drop 8 = bs1 by
    rw [hEqLen, List.take_length]; exact (wire_sfDecU64_drop8 h64).symm] at hUniv
  obtain ⟨p2, hp2, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp2, Option.bind_some] at hUniv
  obtain ⟨p3, hp3, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp3, Option.bind_some] at hUniv
  obtain ⟨p4, hp4, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp4, Option.bind_some] at hUniv
  obtain ⟨p5, hp5, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp5, Option.bind_some] at hUniv
  obtain ⟨p6, hp6, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp6, Option.bind_some] at hUniv
  obtain ⟨p7, hp7, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp7, Option.bind_some] at hUniv
  split at hLkmv; · cases hLkmv
  split at hUniv; · cases hUniv
  rw [univDecNamesAux_eq_sfDecodeNamesPure, wire_sfDecNamesAux_eq] at hUniv
  obtain ⟨p8, hp8, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hp8, Option.bind_some] at hUniv
  rw [univDecLevelsAux_eq_sfDecodeLevelsPure] at hUniv
  obtain ⟨p9, hp9, hUniv⟩ := wire_opt_bind_some hUniv
  rw [wire_sfDecLevelsAux_of_pure p8.1 hp9, Option.bind_some] at hLkmv
  rw [univDecExprsAux_eq_sfDecodeExprsPure] at hUniv
  obtain ⟨p10, hp10, hUniv⟩ := wire_opt_bind_some hUniv
  rw [wire_sfDecExprsAux_of_pure p8.1 p9.1 hp10, Option.bind_some] at hLkmv
  split at hUniv; · cases hUniv
  obtain ⟨q1, hq1, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq1, Option.bind_some] at hUniv
  obtain ⟨q2, hq2, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq2, Option.bind_some] at hUniv
  obtain ⟨q3, hq3, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq3, Option.bind_some] at hUniv
  obtain ⟨q4, hq4, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq4, Option.bind_some] at hUniv
  obtain ⟨q5, hq5, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq5, Option.bind_some] at hUniv
  obtain ⟨q6, hq6, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hq6, Option.bind_some] at hUniv
  obtain ⟨rsl, hrsl, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hrsl, Option.bind_some] at hUniv
  obtain ⟨ev, hev, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hev, Option.bind_some] at hUniv
  obtain ⟨roHd, hro, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hro, Option.bind_some] at hUniv
  obtain ⟨pm, hpm, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hpm, Option.bind_some] at hUniv
  obtain ⟨cw, hcw, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hcw, Option.bind_some] at hUniv
  obtain ⟨cs, hcs, hLkmv⟩ := wire_opt_bind_some hLkmv; rw [hcs, Option.bind_some] at hUniv
  obtain ⟨_, _, hLkmv⟩ := wire_opt_bind_some hLkmv
  obtain ⟨⟨mv', bs11⟩, hmv', hUniv⟩ := wire_opt_bind_some hUniv
  obtain ⟨_, _, hmv'⟩ := wire_opt_bind_some hmv'
  split at hLkmv
  · split at hUniv
    · cases hLkmv; cases hmv'; cases hUniv; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hUniv
  · cases hLkmv

private theorem wire_encodeBytes_lt {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

private theorem wire_kwBaseExprs_ok_gen (b0 b1 : Nat)
    (hsym : ("bv_solve_bytes_buf" : String).toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0 < (2 ^ 64) ^ 64) (hb1 : b1 < (2 ^ 64) ^ 64)
    (hw : kissatWorkCap < 2 ^ 64) (hs : (0 : Nat) < 2 ^ 64) (hc : (20 : Nat) < 2 ^ 64) :
    (kwBaseExprs "bv_solve_bytes_buf" b0 b1 kissatWorkCap 0 20).all kwExprEncOkB = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
    decide_eq_true hsym, decide_eq_true hb0, decide_eq_true hb1,
    decide_eq_true hw, decide_eq_true hs, decide_eq_true hc]
  decide

private theorem wire_mv_kissat_lkmv_headers :
    ∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
      blob.rslWpName = none ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.resOkHead = none ∧
      blob.prodMkHead = none := by
  obtain ⟨blob, hDec, _, hEv, _, _, _⟩ := mv_kissat_decode_ok
  have hLen : mv_kissat.length ≤ 16777216 := by
    unfold decodeLkmvBlob at hDec; rw [wire_bind_opt] at hDec
    obtain ⟨⟨tl, _⟩, _, hDec⟩ := wire_opt_bind_some hDec
    by_cases hG : (tl < 32 || tl > 16777216 || tl != mv_kissat.length) = true
    · simp only [hG, ↓reduceIte] at hDec; cases hDec
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hG
      have hEq : tl = mv_kissat.length := Classical.not_not.mp fun hne => hG (Or.inr hne)
      have hLe : tl ≤ 16777216 := Nat.not_lt.mp fun hgt => hG (Or.inl (Or.inr hgt))
      omega
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hExOk : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 0 20).all kwExprEncOkB = true :=
    wire_kwBaseExprs_ok_gen kissatUnsatProgNat kissatFuelNat (by decide)
      (wire_encodeBytes_lt hU) (wire_encodeBytes_lt (by decide))
      (by decide) (by decide) (by decide)
  have hEvalEq : decodeLkmvBlob mv_kissat = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
    unfold mv_kissat at hLen ⊢
    exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ (by decide) (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLen⟩
  have hEvBlob := hEvalEq.symm.trans hDec
  generalize kissatUnsatProgNat = pN at hEvBlob
  generalize kissatFuelNat = fN at hEvBlob
  unfold kwEvalLkmv at hEvBlob
  have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
      kwBaseLevels.length > 65536 ||
      (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 0 20).length > 65536 ||
      mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
    simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
  simp only [hG, Bool.false_eq_true, ↓reduceIte, wire_bind_opt] at hEvBlob
  obtain ⟨ns, hns, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  obtain ⟨ls, hls, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  obtain ⟨es, hes, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  change (sfOptTableGet ns lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [show sfOptTableGet ns lkSfNoIdx = some none from rfl, Option.bind_some] at hEvBlob
  obtain ⟨ev0, _, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [show sfOptTableGet es lkSfNoIdx = some none from rfl, Option.bind_some] at hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [show sfOptTableGet es lkSfNoIdx = some none from rfl, Option.bind_some] at hEvBlob
  change (sfOptTableGet es lkSfNoIdx).bind _ = some blob at hEvBlob
  rw [show sfOptTableGet es lkSfNoIdx = some none from rfl, Option.bind_some] at hEvBlob
  obtain ⟨cs0, _, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  obtain ⟨ps0, _, hEvBlob⟩ := wire_opt_bind_some hEvBlob
  cases hEvBlob
  exact ⟨_, hDec, rfl, hEv, rfl, rfl⟩

/-! ## 1. `1,398`-Fn Kissat `RoCodeImage` Existence, `mv_kissat` SafeMeta & `SF-E2a` Bridge -/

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

/-- **Exact 1-Line `SF-E2a` Unfolding Bridge from `Kissat1398RoBuilt` to `lkSfNbX64Built`.** -/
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

/-- **Unconditional `SfModeVBlobSafeMeta` Discharge for `mv_kissat` (`0` hyps!):**
discharges `MR 95`'s `hMvMetaAll` side-condition automatically for the concrete `mv_kissat` blob. -/
theorem mv_kissat_safeMeta :
    ∀ mvM, univDecodeModeVBlobPure mv_kissat = some mvM → SfModeVBlobSafeMeta mvM := by
  intro mvM hDec
  obtain ⟨blob, hLkmv, hRsl, hEv, hRo, hPm⟩ := wire_mv_kissat_lkmv_headers
  obtain ⟨hRslEq, hEvEq, hRoEq, hPmEq⟩ := wire_univDecodeModeV_headers_eq hLkmv hDec
  refine ⟨fun nm h => ?_, fun nm h => ?_, fun e h => ?_, fun e h => ?_⟩
  · rw [hRslEq, hRsl] at h; cases h
  · rw [hEvEq, hEv] at h; cases h; decide
  · rw [hRoEq, hRo] at h; cases h
  · rw [hPmEq, hPm] at h; cases h

/-! ## 2. Unconditional `hpolyBv`, Pass-2 `WithNb`, & `MR 95` SafeSnap Final X64 Wiring -/

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-- **`0`-Hypothesis Pre-Discharge of `hpolyBv`** directly from `SF-D1b`'s
`bvSolve_universal_alignedSlabIndep` (`NativeBinMulti.bvSolveVerifiedBin`)! -/
theorem wire_hpolyBv_zero_hyp :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod
        bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  bvSolve_universal_alignedSlabIndep

/-- **1-Line `SF-E2a` Bridge for `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin`.** -/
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

/-- Canonical x86-64 Mode-V `lk_sf_check_decl_hooks` spec (`MR 95` `sfFinalDeclSpec`) with `#76`'s
`lkExprCheckStructuralSafeSpec` permanently plugged in and only `updQuot` parametric. -/
abbrev wire_sfFinalDeclSpec (roS : RoState) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod roS) rt) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfFinalDeclSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS updQuot

/-- `SpecMono` for `wire_sfFinalDeclSpec` (`0` extra hyps beyond `updQuot`). -/
theorem wire_sfFinalDeclSpec_mono (roS : RoState) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod roS) rt) :
    SpecMono (wire_sfFinalDeclSpec roS updQuot) :=
  sfCheckDeclHooksInSpec_mono lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM

/-- `sf3bEnvAt ... .Has "lk_sf_check_decl_hooks" (wire_sfFinalDeclSpec roS updQuot)` (`0` extra
hyps beyond `updQuot`). -/
theorem wire_sfFinalDeclSpec_has (roS : RoState) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod roS) rt) :
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" (wire_sfFinalDeclSpec roS updQuot) :=
  sf3b_has_checkDeclHooksInSpec wire_canonDeps true roS (Env.le_refl _) wire_rtNames_nodup
    lkExprCheckStructuralSafeSpec_mono updQuot.hUpdM updQuot.hQM
    (sfCanonΓL1_has_expr_check_structural_safe roS wire_rtNames_nodup)
    updQuot.hUpdHas updQuot.hQuotHas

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

/-! ## 3. Exact 3-Minimal-Leaf Convergence (`MR 70 + MR 95 + MR 96`) & X64 Capstone -/

/-- **Leaf 1 (`SF-E2a` Reduced x86-64 `RoCodeImage.Spec` Bridge, `LkSfX64EmitLeaf`):**
holds ONLY the 5 tiny 1-liners from `Lk4fSingleFileNativeBinX64Emit.lean` (`0` `hImgExist`,
`0` `hpolyBv`, `0` `hRo`, `0` `hModeV`). -/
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

/-- **Leaf 2 (`MR 95` Bucket-1 SafeSnap Final Slot, `LkSfSafeSnap2Leaf`):**
wires DIRECTLY through `UnivSafeSnapFinalBase.sfSafeSnap3Slots_of_lower_and_updQuot`,
`UnivSafeSnapFinalTop.sfSnapPlainStepSafeHyp_of_lower_and_updQuot`, and
`UnivSafeSnapFinalTop.sfSnapModeVStepSafeHyp_of_lower_and_updQuot`, eliminating all `S_declIn`,
`S_declOut`, `hInM`, `hOutM`, `hDeclOut`, `hSafePlain*`, and `hSafeMv*` obligations from `MR 94`! -/
structure LkSfSafeSnap2Leaf (roS : RoState) (ra : SfSnapRoAddrs roS) (rt : BitVec 64) : Type 1 where
  tc4 : SfSnapTc4RecBridge lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS rt
  addIndGlue : SfFinalAddIndGlueSlot lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS rt
  updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod roS) rt
  hModeVHook : SfFinalModeVHookHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS ra
    updQuot
  hMvSafe : SfFinalMvProofSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS ra.pExec rt
  hNbSafe : SfFinalNbProofSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS rt

/-- Direct `MR 95` `SfSafeSnap3Slots` projection from `LkSfSafeSnap2Leaf` (`declSpec =
wire_sfFinalDeclSpec roS leaf.updQuot` by `rfl`!). -/
noncomputable def LkSfSafeSnap2Leaf.toSlots {roS : RoState} {ra : SfSnapRoAddrs roS}
    {rt : BitVec 64} (leaf : LkSfSafeSnap2Leaf roS ra rt) :
    SfSafeSnap3Slots lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true roS ra rt :=
  sfSafeSnap3Slots_of_lower_and_updQuot wire_rtNames_nodup ra leaf.tc4 leaf.addIndGlue leaf.updQuot
    leaf.hModeVHook leaf.hMvSafe leaf.hNbSafe

/-- Direct `MR 95` Plain-mode step-safety discharge (`sfSnapPlainStepSafeHyp_of_lower_and_updQuot`)
on the real compiled x86-64 SingleFile modules. -/
theorem LkSfSafeSnap2Leaf.plainStepSafe {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    (leaf : LkSfSafeSnap2Leaf roS ra rt) :
    SfSnapPlainStepSafeHyp (wire_sfFinalDeclSpec roS leaf.updQuot)
      LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv
      sfSnapTcInv rt :=
  sfSnapPlainStepSafeHyp_of_lower_and_updQuot wire_canonDeps wire_budgetApi wire_tcSub_l2 true roS
    (Env.le_refl _) wire_rtNames_nodup (by decide) (by decide) ra
    leaf.tc4 leaf.addIndGlue leaf.updQuot

/-- Direct `MR 95` Mode-V Kissat step-safety discharge
(`sfSnapModeVStepSafeHyp_of_lower_and_updQuot` + `mv_kissat_safeMeta`) on the real compiled
x86-64 SingleFile modules, producing `MR 96`'s exact `SfKissatMvDeclSafe`! -/
theorem LkSfSafeSnap2Leaf.modeVStepSafe_kissat {roS : RoState} {ra : SfSnapRoAddrs roS}
    {rt : BitVec 64} (leaf : LkSfSafeSnap2Leaf roS ra rt) :
    SfKissatMvDeclSafe (wire_sfFinalDeclSpec roS leaf.updQuot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec :=
  sfSnapModeVStepSafeHyp_of_lower_and_updQuot wire_canonDeps wire_budgetApi wire_tcSub_l2 true roS
    (Env.le_refl _) wire_rtNames_nodup (by decide) (by decide) ra mv_kissat_safeMeta
    leaf.tc4 leaf.addIndGlue leaf.updQuot leaf.hModeVHook leaf.hMvSafe

/-- Direct `MR 95` Kissat (`[bvSolveVerifiedBin]`) `SfModeVAccelCbTotalSafe` discharge on
`sfModeVAndNbCodeSpec` from `LkSfSafeSnap2Leaf`! -/
theorem LkSfSafeSnap2Leaf.kissatAccelCb {roS : RoState} {ra : SfSnapRoAddrs roS} {rt : BitVec 64}
    {pNbCb : BitVec 64} (hNbCb : roS.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    (leaf : LkSfSafeSnap2Leaf roS ra rt)
    (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec wireΓplain (wireΓnb [bvSolveVerifiedBin]) roS)
      rt pNbCb cbCtx
      (SfNativeBinCtxInv roS [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) := by
  unfold wireΓplain wireΓnb
  exact sfSnapKissatAccelCb_of_compiled wire_canonDeps roS (Env.le_refl _) wire_rtNames_nodup hNbCb
    leaf.hNbSafe

/-- Direct x86-64 instantiation of `MR 95`'s
`lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked` on real compiled
x86-64 `WithNb` modules for `#[bs_kissat, mv_kissat]` (`0` module-dep / budget-api / `hDom` /
`hMvMetaAll` / `hSafePlainIn` / `hSafeMvIn` hyps!). -/
theorem wire_hbody_safeFinal_withNb_kissat_x64 (roS : RoState) (ra : SfSnapRoAddrs roS)
    {pNbCb : BitVec 64} (hNbCb : roS.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (leaf : LkSfSafeSnap2Leaf roS ra (scrBufs[0]!).1)
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (wire_sfFinalDeclSpec roS leaf.updQuot) (wire_sfFinalDeclSpec roS leaf.updQuot)
        slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd roS (wireΓwithNb [bvSolveVerifiedBin] roS)
      (sfAdCodeSpec wireΓplain (wireΓwithNb [bvSolveVerifiedBin]) roS)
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
        (sfModeVAndNbCodeSpec wireΓplain (wireΓnb [bvSolveVerifiedBin]) roS)
        (scrBufs[0]!).1 pNbCb cbCtx
        (SfNativeBinCtxInv roS [bvSolveVerifiedBin] (scrBufs[0]!).1 cbCtx blk pins np tbl trBuf
          singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
        (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H)) := by
  unfold wireΓwithNb wireΓplain wireΓnb
  exact lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked
    wire_canonDeps wire_budgetApi wire_tcSub_l2 roS (Env.le_refl _) wire_rtNames_nodup
    (by decide) (by decide) ra hNbCb leaf.tc4 leaf.addIndGlue leaf.updQuot
    leaf.hModeVHook leaf.hMvSafe leaf.hNbSafe
    (wire_sfFinalDeclSpec_mono roS leaf.updQuot)
    sfUnivModeVArenaDomChecked_bs_mv_kissat hin hscr hnwi
    (fun _ => mv_kissat_safeMeta) hm hStep
    (fun _ => leaf.plainStepSafe) (fun _ => leaf.modeVStepSafe_kissat)

/-- **Leaf 3 (`MR 96` Bucket-2 Concrete 10-Decl Kissat Prefix-Guided Leaf,
`LkSfKissat10PrefixLeaf`):** wired DIRECTLY into `MR 96`'s
`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`, taking ONLY the concrete 10-decl
`bs_kissat_decls` prefix-guided step soundness (`hExtra0`, `SfLoopStepSoundPrefixGuided`) plus
`¬ False` and `kissat_unsat_ok` extraction from `PrefixInv bs_kissat_decls.length`. -/
structure LkSfKissat10PrefixLeaf
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → SpecVEnv → Prop)
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]) : Prop where
  hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
    {} LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty
  hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
    SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 bs_kissat_decls PrefixInv sfTcStateInitMem
      (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
      S_decl S_decl slabPtr 0#64 stRaw envRaw declsPtr hooks
  hNotFalse : ∀ budSub bud oc lkenv env,
    WFStd3CastB7 budSub bud env oc →
    PrefixInv bs_kissat_decls.length budSub bud oc lkenv env →
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName [])
  hKissatUnsatOk : ∀ budSub bud oc lkenv env,
    WFStd3CastB7 budSub bud env oc →
    PrefixInv bs_kissat_decls.length budSub bud oc lkenv env →
    HasTypeCastB InBound8 bud env oc 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)

/-- Concrete `#[bs_kissat, mv_kissat]` prefix-guided native postcondition uniting
`sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`, `SfStreamSoundCastB7Ext`, `¬ False`, and
`HasTypeCastB ... vNameKissatUnsatOk (vThmTy ...)`. -/
def kissatPrefixPost
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → SpecVEnv → Prop)
    (ins : NativeInputs) (obs : NativeObs) : Prop :=
  sfUnivStepNativePostCastB LkAxiomIsCanonStd3 ins obs ∧
  sfUnivNativePostCastB LkAxiomIsCanonStd3 ins obs ∧
  (obs.rc = 0#64 →
    SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length) ∧
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv' : LkEnv) (env' : SpecVEnv),
      WFStd3CastB7 budSub' bud' env' oc' ∧
      TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
      PrefixInv bs_kissat_decls.length budSub' bud' oc' lkenv' env' ∧
      (¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20))

/-- **End-to-End `1,398`-Fn X64 Mode-V `byteSemRoRel` Prefix-Guided Realization Wire
(`wire_nbX64_spec_prefixGuided_of_3leaves`):** discharges `hwp`, `hwpNb`, `hnbExtAgree`, `hpolyBv`
(`SF-D1b`), `SfSnapRoAddrs`, `mv_kissat_safeMeta`, `sfUnivModeVArenaDomChecked_bs_mv_kissat`, and
`sfUnivStepStreamPolicyOk_kissat_uncond`, routing DIRECTLY through `MR 95` (`LkSfSafeSnap2Leaf`) +
`MR 96` (`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`)! -/
theorem wire_nbX64_spec_prefixGuided_of_3leaves
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → SpecVEnv → Prop}
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hEmit : LkSfX64EmitLeaf)
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      ∀ (ra : SfSnapRoAddrs roS) (rt : BitVec 64), LkSfSafeSnap2Leaf roS ra rt)
    (hPrefix : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS)
      (ra : SfSnapRoAddrs roS) (rt : BitVec 64),
      LkSfKissat10PrefixLeaf PrefixInv (wire_sfFinalDeclSpec roS (hSafe roS hc hA ra rt).updQuot)) :
    img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (kissatPrefixPost PrefixInv) := by
  let bins : List VerifiedNativeBin := [bvSolveVerifiedBin]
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
    (fun roS _ _ => by rw [hEmit.hBinEq]; exact wire_hwpNb bins roS)
    (fun roS p hp => wire_hnbExtAgree bins roS (hEmit.hExtDisj p hp))
    (wire_hpolyBv_emit_of_binEq hEmit.hBinEq)
    Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
    lk_sf_check_arena_native.body wire_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen)
    kissatConcreteDom_implies_arenaDom
    fun roS hc hA ins hdom inBufs scrBufs hin hscr hnwi _ m hm _ => by
      have hIns : ins = #[bs_kissat, mv_kissat] := of_decide_eq_true hdom
      subst hIns
      obtain ⟨ra⟩ := exists_sfSnapRoAddrs_of_codeAddrsNonNull (hEmit.hCodeAddrs roS hA)
      let leaf := hSafe roS hc hA ra (scrBufs[0]!).1
      let pref := hPrefix roS hc hA ra (scrBufs[0]!).1
      have hWp :
          Func.wpRoInd roS (wireΓwithNb [bvSolveVerifiedBin] roS)
            (sfAdCodeSpec wireΓplain (wireΓwithNb [bvSolveVerifiedBin]) roS)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
                sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat]
                  ⟨rets.1, outs⟩ ∧
                sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
                (rets.1 = 0#64 → SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length)))
            (fun _ _ _ _ => False) := by
        unfold wireΓwithNb wireΓplain
        by_cases hmv0 : (inBufs[1]!).1 = 0#64
        · exact sfTcSnapKissat10_modeV_withNb_prefixGuided_closed
            (EnvInv :=
              LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv)
            (TcInv := sfSnapTcInv) (MvTcInv := sfSafeMvTcInv)
            wire_canonDeps wire_budgetApi wire_tcSub_l2 roS (Env.le_refl _) wire_rtNames_nodup
            (by decide) (by decide)
            (wire_sfFinalDeclSpec_mono roS leaf.updQuot)
            (wire_sfFinalDeclSpec_mono roS leaf.updQuot)
            (wire_sfFinalDeclSpec_has roS leaf.updQuot)
            hin hscr hnwi (fun _ => ra.hCb) (fun _ => ra.hExec) hm
            LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty
            sfSnapTcInv_init (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
            (fun _ => leaf.plainStepSafe) (fun _ => leaf.plainStepSafe)
            (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
            pref.hExtra0 pref.hStep
        · exact sfTcSnapKissat10_modeV_withNb_prefixGuided_closed
            (EnvInv := sfSnapEnvInv) (TcInv := sfSnapTcInv) (MvTcInv := sfSafeMvTcInv)
            wire_canonDeps wire_budgetApi wire_tcSub_l2 roS (Env.le_refl _) wire_rtNames_nodup
            (by decide) (by decide)
            (wire_sfFinalDeclSpec_mono roS leaf.updQuot)
            (wire_sfFinalDeclSpec_mono roS leaf.updQuot)
            (wire_sfFinalDeclSpec_has roS leaf.updQuot)
            hin hscr hnwi (fun _ => ra.hCb) (fun _ => ra.hExec) hm
            sfSnapEnvInv_empty sfSnapTcInv_init
            (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
            (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
            (fun _ => leaf.modeVStepSafe_kissat) (fun _ => leaf.modeVStepSafe_kissat)
            pref.hExtra0 pref.hStep
      refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m hWp
      rintro rets m' ⟨outs, hRO, hSP, hNP, hB⟩
      refine ⟨outs, hRO, hSP, hNP, fun hrc => ?_⟩
      have hExt := hB hrc
      have ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hP, _⟩ := hExt
      exact ⟨hExt, budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hP,
        pref.hNotFalse _ _ _ _ _ hwf hP, pref.hKissatUnsatOk _ _ _ _ _ hwf hP⟩

/-- **Final Wave-E6 x86-64 Kissat Prefix-Guided Convergence Capstone from Exact 3 Minimal Leaves
(`kraken_x64_leankernel_kissat_sound_prefixGuided_of_3leaves`, `<= std3`):**
Instantiates the real `1,398`-fn Kissat x86-64 `RoCodeImage` from `MR 70`
(`exists_kissat1398_roCodeImage_built6`), snaps `MR 95` (`LkSfSafeSnap2Leaf`) + `MR 96`
(`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`), discharges `hpolyBv` (`SF-D1b`),
`mv_kissat_safeMeta`, `sfUnivModeVArenaDomChecked_bs_mv_kissat`, and
`sfUnivStepStreamPolicyOk_kissat_uncond`, and delivers real `Amd64.Native.byteSemRoRel` execution on
`#[bs_kissat, mv_kissat]` proving `sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`,
`SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length)`, `¬ False`, AND
`HasTypeCastB ... vNameKissatUnsatOk (vThmTy ...)`! -/
theorem kraken_x64_leankernel_kissat_sound_prefixGuided_of_3leaves
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → SpecVEnv → Prop}
    (hEmit : LkSfX64EmitLeaf)
    (hSafe : ∀ roS, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS →
      ∀ (ra : SfSnapRoAddrs roS) (rt : BitVec 64), LkSfSafeSnap2Leaf roS ra rt)
    (hPrefix : ∀ roS (hc : RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve roS)
      (hA : Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull roS)
      (ra : SfSnapRoAddrs roS) (rt : BitVec 64),
      LkSfKissat10PrefixLeaf PrefixInv (wire_sfFinalDeclSpec roS (hSafe roS hc hA ra rt).updQuot)) :
    ∃ img : RoCodeImage,
      Kissat1398RoBuilt img ∧
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
      img.roRelocs.length = 2 ∧
      (img.roEntry? "lk_sf_native_bin_table").isSome = true ∧
      (img.roEntry? "lk_sf_nb_trig_bv_solve").isSome = true ∧
      -- 1. Real `Amd64.Native.byteSemRoRel` execution specs on `#[bs_kissat, mv_kissat]`:
      (img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (kissatPrefixPost PrefixInv) ∧
        img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) ∧
        img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom lkSfArenaEntrySym
          (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3)) ∧
      -- 2. Concrete `#[bs_kissat, mv_kissat]` Mode-V `rc = 0` soundness
      -- (`¬ False` + `kissat_unsat_ok`):
      (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
        sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
        sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
        (∀ obs : NativeObs,
          img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
            #[bs_kissat, mv_kissat] obs →
          obs.rc = 0#64 →
            SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length) ∧
            ∃ (budSub' bud' : VBudget)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : SpecVEnv),
              WFStd3CastB7 budSub' bud' env' oc' ∧
              TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
              PrefixInv bs_kissat_decls.length budSub' bud' oc' lkenv' env' ∧
              (¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 1) []
                (.const vNameKissatUnsatOk [])
                (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) ∧
        NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
        BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
        BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat ∧
        (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
          blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
          blob.pins.length = 12 ∧
          blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) := by
  obtain ⟨img, hK, hbuilt, hRel, hTbl, hTrig⟩ :=
    exists_lkSfNbX64Built_of_unfoldBridge hEmit.hBuiltOfKissat
  have hSpecPref := wire_nbX64_spec_prefixGuided_of_3leaves img hbuilt hEmit hSafe hPrefix
  have hSpecStep : img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecPref.1, Amd64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.1) hSpecPref.2⟩
  have hSpecLegacy : img.Spec Amd64.Native.byteSemRoRel kissatConcreteDom
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecPref.1, Amd64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.2.1) hSpecPref.2⟩
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  exact ⟨img, hK, hbuilt, hRel, hTbl, hTrig, ⟨hSpecPref, hSpecStep, hSpecLegacy⟩,
    sfUnivModeVArenaDomChecked_bs_mv_kissat, sfUnivModeVArenaDom_bs_mv_kissat,
    sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2,
    fun obs hret hrc0 =>
      (RoCodeImage.post_of_returns hSpecPref kissatConcreteDom_bs_mv hret).2.2 hrc0,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩

/-! ## 4. Standalone `0`-Hypothesis (`isForall = false`) X64 Prefix-Wire Capstone -/

/-- **Standalone `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) X64 Prefix-Wire
Convergence Capstone (`kissat_x64_prefix_wire_zero_hyp`, `<= std3`):**
Unites `exists_lkSfX64Built_closed`, `exists_kissat1398_roCodeImage_built6` (`MR 70`),
`sfTcSnapKissat10_crNorm_and_policy_closed` (`MR 96`), `wire_hpolyBv_zero_hyp` (`SF-D1b`),
`sfUnivModeVArenaDomChecked_bs_mv_kissat`, `mv_kissat_safeMeta`, and `MR 95` compiled proof-gate
`SpecMono`/`.Has` anchors in ONE `<= std3` `0`-Arm64 module! -/
theorem kissat_x64_prefix_wire_zero_hyp :
    -- 1. `MR 70`: closed `899`-fn SingleFile + `1,398`-fn Kissat x86-64 `RoCodeImage`s:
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
    -- 3. `MR 96` `sfTcSnapKissat10_crNorm_and_policy_closed` + `mv_kissat_safeMeta` + concrete dom:
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      (∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
        TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk) ∧
      EnvFreshAligned lkenvKissat10Mk envKissat10 ∧
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1) M) ∧
      DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
      DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat10 ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      kissatConcreteDom #[bs_kissat, mv_kissat] = true ∧
      (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) ∧
      (∀ mvM, univDecodeModeVBlobPure mv_kissat = some mvM → SfModeVBlobSafeMeta mvM) ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.pins.length = 12 ∧
        blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) ∧
    -- 4. `MR 95` compiled proof-gate `SpecMono`/`.Has` anchors + Pass-2 `WithNb` X64 wiring:
    ((∀ roS : RoState,
        SpecMono (sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS) ∧
        (foldFnEnv roS (sfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod) roS)
          (sfCanonΓSyncPlain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS)
          [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
          "lk_sf_mode_v_check_proof"
          (sfFinalMvCheckProofSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS) ∧
        SpecMono (sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) [bvSolveVerifiedBin] roS) ∧
        (foldFnEnv roS (lkSfNativeBinsCodeSpec roS [bvSolveVerifiedBin])
          (sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS) nbPreCbGates).Has
          "lk_sf_nb_check_proof"
          (sfFinalNbCheckProofSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) [bvSolveVerifiedBin] roS)) ∧
      Sf5StageCanonOk lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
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
          wireΓplain roS g as bs xs m Q X)) := by
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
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
     ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, kissatConcreteDom_bs_mv,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mv_kissat_safeMeta,
      ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩,
     ⟨fun roS =>
        ⟨sfFinalMvCheckProofSpec_mono lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS,
         sfFinalMvCheckProof_has_compiled lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) roS,
         sfFinalNbCheckProofSpec_mono lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) [bvSolveVerifiedBin] roS,
         sfFinalNbCheckProof_has_compiled lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
            (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) [bvSolveVerifiedBin] roS⟩,
      sfCanonΓWithNb_ok wire_canonDeps [bvSolveVerifiedBin],
      fun roS g hg => wire_hwpNb [bvSolveVerifiedBin] roS g hg,
      fun roS _ _ _ hnin => wire_hnbExtAgree [bvSolveVerifiedBin] roS hnin⟩⟩

/-! ## 5. Compile-Time `isForall = false` & Strict `<= std3` Axiom Hygiene Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``exists_lkSfX64Built_closed
            , ``exists_kissat1398_roCodeImage_built6
            , ``kissatConcreteDom_bs_mv
            , ``kissat_x64_prefix_wire_zero_hyp ] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``exists_lkSfX64Built_closed
  , ``exists_kissat1398_roCodeImage_built6
  , ``mv_kissat_safeMeta
  , ``wire_hbody_safeFinal_withNb_kissat_x64
  , ``wire_nbX64_spec_prefixGuided_of_3leaves
  , ``kraken_x64_leankernel_kissat_sound_prefixGuided_of_3leaves
  , ``kissat_x64_prefix_wire_zero_hyp
  ]

#assert_std3 exists_lkSfX64Built_closed
#assert_std3 exists_kissat1398_roCodeImage_built6
#assert_std3 exists_lkSfNbX64Built_of_unfoldBridge
#assert_std3 exists_sfSnapRoAddrs_of_codeAddrsNonNull
#assert_std3 mv_kissat_safeMeta
#assert_std3 wire_hpolyBv_zero_hyp
#assert_std3 wire_hpolyBv_emit_of_binEq
#assert_std3 wireΓplain
#assert_std3 wireΓnb
#assert_std3 wireΓwithNb
#assert_std3 wire_hwp_withNb
#assert_std3 wire_hwpNb
#assert_std3 wire_hnbExtAgree
#assert_std3 wire_sfFinalDeclSpec
#assert_std3 wire_sfFinalDeclSpec_mono
#assert_std3 wire_sfFinalDeclSpec_has
#assert_std3 kissatConcreteDom
#assert_std3 kissatConcreteDom_bs_mv
#assert_std3 kissatConcreteDom_implies_arenaDom
#assert_std3 LkSfX64EmitLeaf
#assert_std3 LkSfSafeSnap2Leaf
#assert_std3 LkSfSafeSnap2Leaf.toSlots
#assert_std3 LkSfSafeSnap2Leaf.plainStepSafe
#assert_std3 LkSfSafeSnap2Leaf.modeVStepSafe_kissat
#assert_std3 LkSfSafeSnap2Leaf.kissatAccelCb
#assert_std3 wire_hbody_safeFinal_withNb_kissat_x64
#assert_std3 LkSfKissat10PrefixLeaf
#assert_std3 kissatPrefixPost
#assert_std3 wire_nbX64_spec_prefixGuided_of_3leaves
#assert_std3 kraken_x64_leankernel_kissat_sound_prefixGuided_of_3leaves
#assert_std3 kissat_x64_prefix_wire_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileKissatPrefixWire
