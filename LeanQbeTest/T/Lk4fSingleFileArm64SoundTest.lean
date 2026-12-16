/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileArm64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileArm64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unconditional Real AArch64 `Arm64.Native.byteSemRoRel` SingleFile Kernel Soundness
(`Lk4fSingleFileArm64SoundTest`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `#assert_std3` + `checkAllowedAxioms`,
`0` `sorry`, `0` custom axioms, `0` `maxHeartbeats`, **ZERO WP hypotheses**,
**ZERO `CodeSpecOk` hypotheses**, **ZERO mock `NativeSem`**, **ZERO `UpstreamEnv`**,
**ZERO C++17 shim**:

1. Discharges `Sf5StageCanonDeps` (for SWAR `lkSfRtLiveSwarMod` via `foldFnEnv_rtLive_le_swar`!)
   and `SfL2BudgetApi` for the REAL 5-stage compiled AArch64 SingleFile kernel
   (`lkSfRtLiveSwarMod` + `lkSfAccHookMod` + `lkSfTcArm64SccCert` (`136` fns incl. 56-fn cyclic
   SCC) + `lkSfIndLayerMod` + `lkSfAdLayerMod`, `900` functions total).
2. Plugs directly into `lkSfArm64_spec_of_entries_plain` AND `lkSfArm64_spec_of_entries_modeV` on
   the **EXACT SAME** compiled AArch64 `RoCodeImage` (`lkSfArm64Built img ablob`) under REAL
   `Arm64.Native.byteSemRoRel` + REAL `JitWpA64.jitWpA64Backend`:
   - **Master Plain Soundness (`lkSfArm64_unconditional_plain_sound`)**:
     - `img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
       (LkSingleFileNativePostB8 sfPlainDeclsOf)` (bounded `Sort 0..8`, `0` hyps beyond `std3`),
     - `img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
       (LkSingleFileNativePostStd3 sfPlainDeclsOf)` (unbounded `WFStd3StdHooks`),
     - Non-vacuity: `¬ img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
       (lkSfArenaAbi sfSlabLen) (fun _ _ => False)`,
     - **Exact Positive Acceptance (`obs.rc = 0#64`!)**:
       `∃ obs, img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
         #[sfStreamDefP0] obs ∧ obs.rc = 0#64 ∧ LkSingleFileNativePostB8 sfPlainDeclsOf
         #[sfStreamDefP0] obs ∧ LkSingleFileNativePostStd3 sfPlainDeclsOf #[sfStreamDefP0] obs`,
     - **Infinite Malformed-Header Rejection**:
       `∀ bs, sfIsBadLksfHeader bs = true → bs.length + sfSlabLen ≤ maxNativeArenaBytes →
         (∃ obs, img.Returns ... #[bs] obs) ∧ (∀ obs, img.Returns ... #[bs] obs → obs.rc ≠ 0#64)`.
   - **Master Mode-V + `JitWpA64` Coupled Soundness (`lkSfArm64_unconditional_modeV_sound`)**:
     - Same `img` realized via `lkSfArm64_spec_of_entries_modeV` on BOTH `sfPlainLiveDom` (exact
       `obs.rc = 0#64` on `#[sfStreamDefP0]` under `modeV = true`!) AND `sfModeVBadHdrDom`
       (`lkSfArenaAbiModeV sfSlabLen`, `trusted_mv_ptr = .ptr 1`, `out_hits_ptr = .scratchPtr 1`,
       strict trusted-pin separation `LkSfArenaModeVDom`, `obs.rc ≠ 0#64`, `decodeModeVHits obs =
       0`),
     - Coupled with real zero-SFI `JitWpA64.jitWpA64Backend`: universal `evalFuelFree` soundness +
       concrete `progCopyXor -> (4, sampleOutBuf)` agreement!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64SoundTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileArm64RtCert
open LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
open LeanQbeTest.T.Lk4fSingleFileArm64TcFlat
open LeanQbeTest.T.Lk4fSingleFileArm64AdCert
open LeanQbeTest.T.Lk4fSingleFileArm64Emit
open LeanQbeTest.T.Lk4fSingleFileSoundCommon

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64SoundTest"

attribute [local irreducible] sfCanonΓL1

-- Guard that the exact `RoCodeImage` assembled from `lkSfArm64AllCode` satisfies `lkSfArm64Built`.
#guard match assembleArm64RoCodeImage lkSfRoExports lkSfArm64AllCode [] with
  | .ok (img, _) =>
    img.nxValid lkSfRoExports && img.rodataOff == img.text.size && checkSfCbOffsetsPos img
  | .error _ => false

/-! ## 1. Unconditional 5-Stage Canonical Deps & Layer-2 Budget API for AArch64 (`<= std3`) -/

private theorem lkSfArm64_rtNames_eq :
    lkSfRtLiveSwarMod.fns.map Fn.name = "lk_sf_popcnt64_swar" :: lkSfRtLiveFnNamesLit := by
  rw [lkSfRtArm64MatMod_fns_eq.symm.trans lkSfRtArm64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem lkSfArm64_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcArm64BudgetMod_fns_scc_eq, lkSfTcArm64BudgetMod_fns_flat_eq,
    List.map_map]; t_kernel_rfl

private theorem lkSfArm64_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndArm64MatMod_fns_eq.symm.trans lkSfIndArm64MatMod_fns_flat_eq,
    List.map_map]; t_kernel_rfl

private theorem lkSfArm64_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdArm64MatMod_fns_eq.symm.trans lkSfAdArm64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem lkSfArm64_rtLiveNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have hTail := congrArg List.tail lkSfArm64_rtNames_eq
  dsimp only [lkSfRtLiveSwarMod, lkSfRtLiveSwar_fns] at hTail
  simp only [List.map_cons, List.tail_cons] at hTail
  have hMapEq : (lkSfRtLive_fns.map fun f =>
      if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then sfReplacePopcnt64Fn f else
        f).map
      Fn.name = lkSfRtLiveMod.fns.map Fn.name := by
    dsimp only [lkSfRtLiveMod]
    rw [List.map_map]
    apply List.map_congr_left
    intro f _
    dsimp only [Function.comp_def]
    split <;> rfl
  rw [hMapEq] at hTail
  rw [hTail]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem lkSfArm64CanonDeps :
    Sf5StageCanonDeps lkSfRtLiveSwarMod lkSfTcArm64PlainBudgetMod.toModule
      lkSfTcArm64BudgetMod.toModule
      (fun Γ₀ => lkSfTcArm64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcArm64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLiveSwar_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcArm64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcArm64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcArm64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_swar_names_nodup_of lkSfArm64_rtNames_eq lkSfArm64_tcSccNames_eq
      lkSfArm64_indNames_eq lkSfArm64_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcArm64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcArm64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcArm64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcArm64SccCert

private theorem lkSfTcArm64SccCert_chunks_budgetOk :
    lkSfTcArm64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem lkSfTcArm64BudgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcArm64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcArm64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcArm64BudgetMod_fns_scc_eq lkSfArm64_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcArm64SccCert lkSfTcArm64SccCert_chunks_budgetOk
      (lkSfTcArm64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of lkSfArm64_tcSccNames_eq)
      (lkSfTcArm64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of lkSfArm64_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcArm64BudgetMod_fns_scc_eq ▸ hf))))

private theorem lkSfTcArm64_sub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcArm64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcArm64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of lkSfArm64_tcSccNames_eq hf

private theorem lkSfArenaEntry_mem_roExports : lkSfArenaEntrySym ∈ lkSfRoExports := by
  decide

private theorem lkSfArenaEntry_mem_adLayer :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbi sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbi, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem lkSfArenaEntryModeV_mem_adLayer :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

/-! ## 2. Exact Positive Acceptance (`obs.rc = 0#64`) on Real `Arm64.Native.byteSemRoRel` -/

private theorem lkSfArm64_returns_defP0_rc0_aux {img : RoCodeImage}
    {ablob : Arm64.AsmV2.Arm64RoBlob} (hbuilt : lkSfArm64Built img ablob) (modeV : Bool) :
    ∃ obs : NativeObs,
      img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] obs := by
  letI : PostPairOkTables (targetNoPostPair arm64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair arm64Machine.abi.T)
  obtain ⟨_, _, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec lkSfRoExports lkSfArm64AllCode [] img ablob hbuilt.1
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    roTailDirsAuxGen_dataOnly ablob.bytes ablob.codeEnd ablob.roEntries
  have hok := RoImageOk.of_nxValid hnx
  obtain ⟨off, hent, hoff⟩ := hok.entry_ok lkSfArenaEntrySym lkSfArenaEntry_mem_roExports
  let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
  have hbaseNat : baseAddr.toUInt64.toNat = 2 ^ 63 := by
    change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  have halign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  obtain ⟨hprog, hlayout, _, hcodeEnd, hload, _⟩ :=
    arm64RoHostOfBuild_loaded lkSfRoExports lkSfArm64AllCode [] img ablob hbuilt.1
      baseAddr halign hfit
  let host := arm64RoHostOfBuild lkSfRoExports lkSfArm64AllCode [] img ablob hbuilt.1 baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hAddrs : LkSfCodeAddrsNonNull ro :=
    ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos hbuilt.2.2 baseAddr hfit
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hbuildOk := arm64_roHostBuildOk lkSfRoExports lkSfArm64AllCode [] img ablob hbuilt.1
    lkSfArm64AllCode_noLit
  have hfn : arm64Machine.abi.T.FnSpecGen host (some ro)
      (arm64Machine.abi.T.mach.labelAddr host lkSfArenaEntrySym)
      (sfCanonΓ lkSfRtLiveSwarMod lkSfTcArm64PlainBudgetMod.toModule
        lkSfTcArm64BudgetMod.toModule
        (fun Γ₀ => lkSfTcArm64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcArm64SccCert.sem Γ₀) modeV ro
        lkSfArenaEntrySym (nativeSig (lkSfArenaAbi sfSlabLen).args.toList) [i64])
      (lkSfArm64CompiledDag.certL3b.bound lkSfArenaEntrySym) 0 := by
    cases modeV
    · exact lkSf_realize5Stage_fnSpecGen_at_base lkSfArm64CompiledDag lkSfRoExports
        lkSfArm64AllCode lkSfArm64AllCode_eq img hbuilt.2.1 hbuilt.2.2 _ hbuildOk _ _ _ _ _ _
        (lkSf5StageWpHypWithAddrs_of_canonDeps_plain lkSfArm64CanonDeps)
        (lkSfArm64_codeSpecOk_plain hbuilt _ _) lkSfArenaEntry_mem_adLayer baseAddr halign hfit
    · exact lkSf_realize5Stage_fnSpecGen_at_base lkSfArm64CompiledDag lkSfRoExports
        lkSfArm64AllCode lkSfArm64AllCode_eq img hbuilt.2.1 hbuilt.2.2 _ hbuildOk _ _ _ _ _ _
        (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV lkSfArm64CanonDeps)
        (lkSfArm64_codeSpecOk_modeV hbuilt _ _) lkSfArenaEntry_mem_adLayer baseAddr halign hfit
  have hokC := sf5StageCanonOk_of_deps lkSfArm64CanonDeps modeV
  exact lkSf_returns_defP0_rc0 (N := arm64Machine) (L := arm64LowInitOps) rfl arm64LowInitOk
    (by decide) (by decide)
    (step1Ro := Arm64.Native.byteStep1Ro) (stepRelRo := Arm64.Native.byteStepRelRo)
    (fun {_ _ _ _} => Arm64.Native.byteStepRelRo_exists)
    hcr hbuilt.2.1 hsz63 hent hoff (hload.entry_label_eq hent).1
    (fun hra hP hev => Arm64.Native.eventually_byteStep1Ro_of_host hprog hlayout hcodeEnd
      (Nat.le_trans hcr hrt) hsz63 halign hload lkSfArm64AllCode_noLit hdo hra hP hev)
    (Nat.le_trans (lkSfArm64CompiledDag.certL3b.bound_le_max lkSfArenaEntrySym)
      lkSfArm64CompiledDag.hb3bMax)
    hfn fun inBufs scrBufs hin hscr hnwi hnws hfpNe hspNe m hm =>
      hokC.hbody lkSfArenaEntry_mem_adLayer ro hconfAd _ m _
        (sfDefP0_hbodySpec_nonNull lkSfArm64CanonDeps lkSfTcArm64BudgetApi lkSfTcArm64_sub_l2
          foldFnEnv_rtLive_le_swar lkSfArm64_rtLiveNames_nodup (by decide) (by decide) modeV ro
          (lkSfCodeAddrsNonNull_to_ad5 hAddrs) hin hscr hnwi hnws hfpNe hspNe hm)

/-! ## 3. Headline Unconditional AArch64 `Arm64.Native.byteSemRoRel` Soundness Theorems -/

/-- **Headline Unconditional AArch64 Plain SingleFile Soundness Theorem (`<= std3`, `0` WP hyps,
`0` `CodeSpecOk` hyps, `0` mock `NativeSem`, `0` `UpstreamEnv`):**
proves end-to-end bounded (`Sort 0..8`) & unbounded (`WFStd3StdHooks`) soundness on the REAL
compiled 900-function SWAR AArch64 `RoCodeImage` under REAL `Arm64.Native.byteSemRoRel`, TOGETHER
WITH:
- non-vacuity (`¬ img.Spec ... False`),
- **exact positive acceptance (`obs.rc = 0#64`)** on `#[sfStreamDefP0]` (`def P0 : Sort 1 := Sort
0`),
- **unconditional rejection (`obs.rc ≠ 0#64`)** across the entire infinite malformed-header family
  `sfIsBadLksfHeader`. -/
theorem lkSfArm64_unconditional_plain_sound {img : RoCodeImage} {ablob : Arm64.AsmV2.Arm64RoBlob}
    (hbuilt : lkSfArm64Built img ablob) :
    img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
      sfPlainLivePost ∧
    img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
      (LkSingleFileNativePostB8 sfPlainDeclsOf) ∧
    img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
      (LkSingleFileNativePostStd3 sfPlainDeclsOf) ∧
    (¬ img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
      (fun _ _ => False)) ∧
    (∃ obs : NativeObs,
      img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧
      LkSingleFileNativePostB8 sfPlainDeclsOf #[sfStreamDefP0] obs ∧
      LkSingleFileNativePostStd3 sfPlainDeclsOf #[sfStreamDefP0] obs) ∧
    (∀ bs : List UInt8, sfIsBadLksfHeader bs = true → bs.length + sfSlabLen ≤ maxNativeArenaBytes →
      (∃ obs : NativeObs,
        img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen) #[bs] obs)
          ∧
      (∀ obs : NativeObs,
        img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen) #[bs] obs →
        obs.rc ≠ 0#64)) := by
  have hSpec : img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) sfPlainLivePost :=
    lkSfArm64_spec_of_entries_plain hbuilt _ _
      (lkSf5StageWpHypWithAddrs_of_canonDeps_plain lkSfArm64CanonDeps)
      lkSfArenaEntry_mem_roExports lk_sf_check_arena_native.body lkSfArenaEntry_mem_adLayer
      (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfPlainLiveDom_implies_arenaDom
      (fun ro hc hA => sfPlainLive_hbodySpec lkSfArm64CanonDeps lkSfTcArm64BudgetApi
        lkSfTcArm64_sub_l2 foldFnEnv_rtLive_le_swar lkSfArm64_rtLiveNames_nodup (by decide) (by
          decide)
        false ro hc (lkSfCodeAddrsNonNull_to_ad5 hA))
  have hB8 : img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (LkSingleFileNativePostB8 sfPlainDeclsOf) :=
    ⟨hSpec.1, Arm64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.1) hSpec.2⟩
  have hStd3 : img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (LkSingleFileNativePostStd3 sfPlainDeclsOf) :=
    ⟨hSpec.1, Arm64.Native.byteSemRoRel.wp_mono (fun _ _ _ h => h.2.1) hSpec.2⟩
  obtain ⟨obs0, hret0, hrc0, hpost0⟩ := lkSfArm64_returns_defP0_rc0_aux hbuilt false
  have hNonVac : ¬ img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (fun _ _ => False) := fun hF =>
    RoCodeImage.post_of_returns hF sfPlainLiveDom_defP0 hret0
  refine ⟨hSpec, hB8, hStd3, hNonVac, ⟨obs0, hret0, hrc0, hpost0.1, hpost0.2.1⟩, ?_⟩
  intro bs hbad hlen
  have hdom := sfPlainLiveDom_badHdr hbad hlen
  refine ⟨(RoCodeImage.total_of_spec hSpec hdom).imp fun _ h => h.1, fun obs hret => ?_⟩
  exact (RoCodeImage.post_of_returns hSpec hdom hret).2.2.2 rfl (by simpa using hbad)

/-- **Headline Unconditional AArch64 Mode-V + `JitWpA64` Coupled Soundness Theorem (`<= std3`,
`0` WP hyps, `0` `CodeSpecOk` hyps, `0` mock `NativeSem`, `0` `UpstreamEnv`):**
on the **EXACT SAME** compiled AArch64 `RoCodeImage` (`lkSfArm64Built img ablob`), proves:
1. Live Mode-V 5-stage realization (`lkSfArm64_spec_of_entries_modeV`) accepts `#[sfStreamDefP0]`
   with **exact `obs.rc = 0#64`** under `lkSfArenaAbi sfSlabLen`,
2. Live Mode-V 5-stage realization under the strict trusted-pin-separated `lkSfArenaAbiModeV` ABI
   (`trusted_mv_ptr = .ptr 1`, `out_hits_ptr = .scratchPtr 1`, `outs = #[(1, 8)]`) satisfies
   `sfModeVBadHdrPost` (`LkSingleFileNativePostB8`, `LkSingleFileNativePostStd3`, `obs.rc ≠ 0#64`,
   exact machine-observed `decodeModeVHits obs = 0`) across the infinite malformed-header family,
3. Coupled real zero-SFI `JitWpA64.jitWpA64Backend`: universal `evalFuelFree` soundness + concrete
   `progCopyXor -> (4, sampleOutBuf)` agreement! -/
theorem lkSfArm64_unconditional_modeV_sound {img : RoCodeImage} {ablob : Arm64.AsmV2.Arm64RoBlob}
    (hbuilt : lkSfArm64Built img ablob) :
    img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
      sfPlainLivePost ∧
    (∃ obs : NativeObs,
      img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧
      LkSingleFileNativePostB8 sfPlainDeclsOf #[sfStreamDefP0] obs ∧
      LkSingleFileNativePostStd3 sfPlainDeclsOf #[sfStreamDefP0] obs) ∧
    img.Spec Arm64.Native.byteSemRoRel sfModeVBadHdrDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) sfModeVBadHdrPost ∧
    (¬ img.Spec Arm64.Native.byteSemRoRel sfModeVBadHdrDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False)) ∧
    (∀ bs : List UInt8, sfIsBadLksfHeader bs = true →
      bs.length + 32 + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      (∃ obs : NativeObs,
        img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[bs, sfModeVTrustedBlob32] obs) ∧
      (∀ obs : NativeObs,
        img.Returns Arm64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[bs, sfModeVTrustedBlob32] obs →
        obs.rc ≠ 0#64 ∧ decodeModeVHits obs = 0)) ∧
    jitWpA64Backend.arch = .aarch64 ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen)
      (hdomB : jitWpA64Backend.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen
          ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        jitWpA64Backend.toSoundInterp.run prog inBuf scrLen hsafe hdomB) ∧
    (∃ (hsafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8)
       (hdomB : jitWpA64Backend.Dom (encodeMod0 progCopyXor) sampleInBuf 8),
      jitWpA64Backend.toSoundInterp.run (encodeMod0 progCopyXor) sampleInBuf 8 hsafe hdomB =
        (4, sampleOutBuf)) := by
  have hSpecPlain : img.Spec Arm64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) sfPlainLivePost :=
    lkSfArm64_spec_of_entries_modeV hbuilt _ _
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV lkSfArm64CanonDeps)
      lkSfArenaEntry_mem_roExports lk_sf_check_arena_native.body lkSfArenaEntry_mem_adLayer
      (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfPlainLiveDom_implies_arenaDom
      (fun ro hc hA => sfPlainLive_hbodySpec lkSfArm64CanonDeps lkSfTcArm64BudgetApi
        lkSfTcArm64_sub_l2 foldFnEnv_rtLive_le_swar lkSfArm64_rtLiveNames_nodup (by decide) (by
          decide)
        true ro hc (lkSfCodeAddrsNonNull_to_ad5 hA))
  obtain ⟨obs0, hret0, hrc0, hpost0⟩ := lkSfArm64_returns_defP0_rc0_aux hbuilt true
  have hSpecMv : img.Spec Arm64.Native.byteSemRoRel sfModeVBadHdrDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) sfModeVBadHdrPost :=
    lkSfArm64_spec_of_entries_modeV hbuilt _ _
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV lkSfArm64CanonDeps)
      lkSfArenaEntry_mem_roExports lk_sf_check_arena_native.body lkSfArenaEntryModeV_mem_adLayer
      (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen) sfModeVBadHdrDom_implies_arenaDom
      (fun ro hc _ => sfModeVBadHdr_hbodySpec lkSfArm64CanonDeps foldFnEnv_rtLive_le_swar
        lkSfArm64_rtLiveNames_nodup true ro hc)
  have hNonVacMv : ¬ img.Spec Arm64.Native.byteSemRoRel sfModeVBadHdrDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False) := fun hF =>
    let ⟨_, hret, _⟩ := RoCodeImage.total_of_spec hSpecMv sfModeVBadHdrDom_empty
    RoCodeImage.post_of_returns hF sfModeVBadHdrDom_empty hret
  have hSafeXor : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
    (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, by rw [nv_progCopyXor_runSafe]; rfl⟩
  have hDomXor : jitWpA64Backend.Dom (encodeMod0 progCopyXor) sampleInBuf 8 :=
    ⟨progCopyXor, by decide, show wpTotalArmInstrs progCopyXor < wpMaxInstrs by decide⟩
  refine ⟨hSpecPlain, ⟨obs0, hret0, hrc0, hpost0.1, hpost0.2.1⟩, hSpecMv, hNonVacMv, ?_,
    rfl, fun prog inBuf scrLen hsafe hdomB =>
      jitWpA64Backend.interp_eq_evalFuelFree prog inBuf scrLen hsafe hdomB,
    ⟨hSafeXor, hDomXor, ?_⟩⟩
  · intro bs hbad hlen
    have hdom := sfModeVBadHdrDom_badHdr hbad hlen
    refine ⟨(RoCodeImage.total_of_spec hSpecMv hdom).imp fun _ h => h.1, fun obs hret => ?_⟩
    have hp := RoCodeImage.post_of_returns hSpecMv hdom hret
    exact ⟨hp.2.2.1, hp.2.2.2⟩
  · rw [← jitWpA64Backend.interp_eq_evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8
      hSafeXor hDomXor]
    exact nv_progCopyXor_evalFuelFree _

/-! ## 4. Strict `<= std3` Axiom Hygiene Verification -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfArm64_unconditional_plain_sound, ``lkSfArm64_unconditional_modeV_sound]

#assert_std3 lkSfArm64_unconditional_plain_sound
#assert_std3 lkSfArm64_unconditional_modeV_sound

end LeanQbeTest.T.Lk4fSingleFileArm64SoundTest
