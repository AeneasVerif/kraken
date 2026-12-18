/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
import LeanQbeTest.T.Lk4fSingleFileMultiBinX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Master Universal AMD64 SingleFile + Kissat & 6-Binary Soundness
(`kraken_x64_leankernel_kissat_sound` & `kraken_x64_leankernel_multibin_sound`)

Strictly X64-isolated leaf theorem suite (`checkEnvNoArm`, `0` `public import`, `<= std3`,
`#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0`
`maxHeartbeats`):

1. **Master `1,398`-Fn Kissat Mode-V AMD64 Theorem (`kraken_x64_leankernel_kissat_sound`):**
   Targets the REAL **`1,398`-fn Kissat x86-64 `RoCodeImage`**
   (`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img` + `lkSfNativeBinX64_spec_byteSemRoRel`,
   `899` SingleFile + `16` `lk_sf_native_bin_cb` + `483` `bv_solve_bytes_buf`, `≤ 32,768 B` stack)
   under REAL `Amd64.Native.byteSemRoRel` in **Mode-V (`lkSfArenaAbiModeV sfSlabLen`)**, wired
   directly through `UnivSingleFileModeVWp.sfUnivModeV_hbodySpec_of_allWaves` (invoking
   `sfUnivModeVArenaRuntimeBridge_of_allWaves` → `sfUniv_stepSound_of_allWaves` →
   `sfUniv_tcSoundOpsBCast_of_bundle` + `SF-C1`'s `lk_sf_decode_file_contract` + REAL `SF-3a` +
   `SF-3b` + `SF-C2` + `SF-2a1..2d`, ZERO Wave-B/C bypass!):
   - Universal **`∀ bs mv : List UInt8`** Mode-V soundness on `sfUnivModeVArenaDom`:
     `obs.rc = 0#64` implies exact pure decoding `sfDecodeFilePure bs = some ds`, 19-rule
     `WFStd3CastB (fun k => k ≤ 8)`, `TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE env'`, and
     **19-rule `False` consistency** (`¬ ∃ t, HasTypeCastB ... (.const stdFalseName [])`)!
   - Concrete Mode-V **`#[bs_kissat, mv_kissat]`** instantiation
     (`sfUnivModeVArenaDom_bs_mv_kissat`, `10` decls, `mv_kissat` `12` pins omitting
     `fakeNativeBinRc`, `bvSolveNativeCert ≤ 2048 B`, `kissatUnsatExpr.Unsat`,
     `¬ kissatSatExpr.Unsat`)!
2. **Master `1,514`-Fn 6-Binary Mode-V AMD64 Theorem (`kraken_x64_leankernel_multibin_sound`):**
   Targets the REAL **`1,514`-fn 6-binary x86-64 `RoCodeImage`**
   (`Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img` + `lkSfMultiBinX64_spec_byteSemRoRel`,
   `multi6VerifiedBins`: `bv_solve_bytes_buf`, `cec_check_bytes`, `cec_fd_check_bytes`,
   `arisca_check_bytes`, `lrat_check_bytes`, `order_check_unsat_bytes`) in Mode-V, concretely
   instantiated on **`#[bs_kissat, mv_kissat]`** with all 6 non-vacuity witnesses!
3. **Plain Universal Soundness, Unconditional x86-64 Acceptance/Rejection, & Joint Non-Vacuity
   (`kraken_x64_leankernel_plain_uncond_and_nonvacuity`):**
   - Plain-mode universal `∀ bs` soundness on `lkSfX64Built img`,
   - Unconditional positive x86-64 acceptance `obs.rc = 0#64` on `#[sfStreamDefP0]`,
   - Strict non-vacuity (`¬ img.Spec ... sfUnivPlainArenaDom ... False`),
   - Unconditional real x86-64 rejection (`obs.rc ≠ 0#64`) of `bs_kissat_bad_hdr`,
   - `bs_kissat_cic` (`10` decls), `bs_kissat_sorry` (`sorryAx` rejected by `LkAxiomIsCanonStd3`),
     `bs_kissat_sat_forged` (`¬ kissatSatExpr.Unsat`),
   - Full joint positive non-vacuity across ALL merged Wave-A/B/C tracks (`SF-2a1..SF-C3a`) +
     `nv_sfUnivArenaRuntimeBridge_inhabited`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileUnivKissatX64SoundTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileSoundCommon

/-! ## 1. Strict Arm64-Isolation Guard & Canonical x86-64 5-Stage Deps (`<= std3`) -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileUnivKissatX64SoundTest"

private theorem uks_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem uks_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem uks_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem uks_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem uks_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [uks_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem uks_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of uks_rtNames_eq uks_tcSccNames_eq
      uks_indNames_eq uks_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem uks_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem uks_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq uks_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert uks_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of uks_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of uks_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem uks_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of uks_tcSccNames_eq hf

private theorem uks_entry_mem_roExports : lkSfArenaEntrySym ∈ lkSfRoExports := by decide

private theorem uks_entry_mem_adLayer :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbi sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbi, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem uks_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem uks_modeV_scratchWellFormed :
    (lkSfArenaAbiModeV sfSlabLen).scratchWellFormed = true :=
  lkSfArenaAbiModeV_scratchWellFormed sfSlabLen

private def uks_canonΓ (modeV : Bool) : RoState → Env :=
  sfCanonΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) modeV

private def uks_canonΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

private theorem uks_returns_defP0_rc0 (img : RoCodeImage) (hbuilt : lkSfX64Built img) :
    ∃ obs : NativeObs,
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] obs := by
  letI : PostPairOkTables (targetNoPostPair x64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair x64Machine.abi.T)
  have hsp := assembleX64RoCodeImage_spec {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, _, hcr, hrt, hsz63, _, _, _, hnx⟩
  have hok := RoImageOk.of_nxValid hnx
  obtain ⟨off, hent, hoff⟩ := hok.entry_ok lkSfArenaEntrySym uks_entry_mem_roExports
  let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
  have hbaseNat : baseAddr.toUInt64.toNat = 2 ^ 63 := by
    change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  have halign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1 baseAddr hfit
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hAddrs : LkSfCodeAddrsNonNull ro :=
    ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos hbuilt.2.2 baseAddr hfit
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hbuildOk := x64_roHostBuildOk {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1
    lkSfX64AllCode_noBareRel
  have hfn := lkSf_realize5Stage_fnSpecGen_at_base lkSfX64CompiledDag lkSfRoExports lkSfX64AllCode
    lkSfX64AllCode_eq img hbuilt.2.1 hbuilt.2.2 _ hbuildOk _ _ _ _ _ _
    (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV uks_canonDeps)
    (lkSfX64_codeSpecOk_modeV img hbuilt _ _) uks_entry_mem_adLayer baseAddr halign hfit
  have hokC := sf5StageCanonOk_of_deps uks_canonDeps true
  exact lkSf_returns_defP0_rc0 (N := x64Machine) (L := x64LowInitOps) rfl x64LowInitOk
    (by decide) (by decide)
    (step1Ro := Amd64.Native.byteStep1Ro) (stepRelRo := Amd64.Native.byteStepRelRo)
    (fun {_ _ _ _} => Amd64.Native.byteStepRelRo_exists)
    hcr hbuilt.2.1 hsz63 hent hoff (hload.entry_label_eq hent).1
    (fun hra hP hev => Amd64.Native.eventually_byteStep1Ro_of_host hprog hcodeEnd
      (Nat.le_trans hcr hrt) hload lkSfX64AllCode_noBareRel hdo hra hP hev)
    (Nat.le_trans (lkSfX64CompiledDag.certL3b.bound_le_max lkSfArenaEntrySym)
      lkSfX64CompiledDag.hb3bMax)
    hfn fun inBufs scrBufs hin hscr hnwi hnws hfpNe hspNe m hm =>
      hokC.hbody uks_entry_mem_adLayer ro hconfAd _ m _
        (sfDefP0_hbodySpec_nonNull uks_canonDeps uks_budgetApi uks_tcSub_l2
          (fun _ => Env.le_refl _) uks_rtNames_nodup (by decide) (by decide) true ro
          (lkSfCodeAddrsNonNull_to_ad5 hAddrs) hin hscr hnwi hnws hfpNe hspNe hm)

/-! ## 2. Headline `1,398`-Fn Kissat Mode-V AMD64 Theorem (`kraken_x64_leankernel_kissat_sound`) -/

/-- **Master `1,398`-Fn Kissat Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_kissat_sound`, `<= std3`, `≤ 32,768 B` stack, real
`Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,398`-fn Kissat x86-64 `RoCodeImage`**
(`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`, statically linking `899` SingleFile +
`16` `lk_sf_native_bin_cb` + `483` `bv_solve_bytes_buf`) in **Mode-V
(`lkSfArenaAbiModeV sfSlabLen`)**, wired directly through `sfUnivModeV_hbodySpec_of_allWaves` →
`sfUnivModeVArenaRuntimeBridge_of_allWaves` → `sfUniv_stepSound_of_allWaves` →
`sfUniv_tcSoundOpsBCast_of_bundle` (`SF-2a1..2d` + `SF-3a` + `SF-3b` + `SF-C1` + `SF-C2`, ZERO
Wave-B/C bypass!):
1. **Universal `∀ bs mv : List UInt8` Mode-V `byteSemRoRel` Soundness** on `sfUnivModeVArenaDom`:
   for EVERY `(bs, mv)` within arena bounds where `bs` satisfies `sfUnivStreamPolicyOk
   LkAxiomIsCanonStd3 bs`, `img.Returns ... #[bs, mv] obs` with `obs.rc = 0#64` implies exact pure
   decoding `sfDecodeFilePure bs = some ds`, 19-rule `WFStd3CastB (fun k => k ≤ 8)`, `TrEnvCastB`,
   `EnvFreshAligned`, `VEnv.empty.LE env'`, and **19-rule `False` consistency**!
2. **Concrete Mode-V `#[bs_kissat, mv_kissat]` Instantiation:**
   `sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true`, `sfDecodeFilePure bs_kissat = some
   bs_kissat_decls` (`10` decls), Mode-V consistency corollary on `#[bs_kissat, mv_kissat]`,
   real x86-64 `NativeBvSolve.bvSolveNativeCert ≤ 2048 B`, `kissatUnsatExpr.Unsat`,
   `¬ kissatSatExpr.Unsat`, and `mv_kissat` (`12` pins, omits `fakeNativeBinRc`)! -/
theorem kraken_x64_leankernel_kissat_sound
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (Γplain Γnb Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec Γplain Γnb)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro)
            (lkSfNativeBinsCodeSpec ro [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin])
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        b0 b1 workCap rc)
    (hDriver : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      SfUnivModeVAllWavesDriver LkAxiomIsCanonStd3 ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro)) :
    -- 1. Universal Mode-V `∀ bs mv` real x86-64 `1,398`-fn `byteSemRoRel` spec & corollary:
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
    (∀ (bs mv : List UInt8) (obs : NativeObs),
      bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs →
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
              (.const stdFalseName []))) ∧
    -- 2. Concrete Mode-V `#[bs_kissat, mv_kissat]` instantiation on `1,398`-fn Kissat image:
    (sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
      (∀ obs : NativeObs,
        sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat →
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
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
      Γplain Γnb Γ hwp hwpNb hnbExtAgree hpolyBv
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
      lk_sf_check_arena_native.body uks_entry_mem_adLayer_modeV
      uks_modeV_scratchWellFormed sfUnivModeVArenaDom_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj =>
        sfUnivModeV_hbodySpec_of_allWaves ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro) (hDriver ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  have hCor : ∀ (bs mv : List UInt8) (obs : NativeObs),
      bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs →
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
              (.const stdFalseName [])) := fun bs mv obs hlen hpol hret hrc0 =>
    RoCodeImage.post_of_returns hSpec (sfUnivModeVArenaDom_of_lens hlen) hret hpol hrc0
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  refine ⟨hSpec, hCor, sfUnivModeVArenaDom_bs_mv_kissat, sfDecodeFilePure_bs_kissat.1,
    sfDecodeFilePure_bs_kissat.2.2, fun obs hpol hret hrc0 => ?_,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩
  obtain ⟨_, budSub', bud', oc', lkenv', env', _, hwf, htr, hal, hle, hcons⟩ :=
    hCor bs_kissat mv_kissat obs bs_kissat_mv_kissat_arena_fits hpol hret hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcons⟩

/-! ## 3. Headline `1,514`-Fn 6-Binary Mode-V Theorem (`kraken_x64_leankernel_multibin_sound`) -/

/-- **Master `1,514`-Fn 6-Binary Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_multibin_sound`, `<= std3`, `≤ 32,768 B` stack, real
`Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,514`-fn 6-binary x86-64 `RoCodeImage`**
(`Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img`, statically linking `899` SingleFile +
`16` `lk_sf_native_bin_cb` + ALL SIX verified solvers in `multi6VerifiedBins`: `bv_solve_bytes_buf`,
`cec_check_bytes`, `cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`,
`order_check_unsat_bytes`!) in Mode-V, instantiated on `#[bs_kissat, mv_kissat]` alongside all 6
arch-free solver non-vacuity witnesses! -/
theorem kraken_x64_leankernel_multibin_sound
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img)
    (Γplain Γnb Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (Lk4fSingleFileMultiBinX64Emit.lkSfModeVAndNbCodeSpec Γplain Γnb)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins)
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ Lk4fSingleFileMultiBinX64Emit.lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpoly : Lk4fSingleFileMultiBinX64Emit.Multi6AlignedSlabIndepHyp)
    (hDriver : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      SfUnivModeVAllWavesDriver LkAxiomIsCanonStd3 ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro)) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
    (∀ obs : NativeObs,
      sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat →
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
        #[bs_kissat, mv_kissat] obs →
      obs.rc = 0#64 →
        ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : SpecVEnv),
          sfDecodeFilePure bs_kissat = some ds ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧
          LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName []))) ∧
    (multi6VerifiedBins.length = 6 ∧
      (∃ rc, NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep cecVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep cecFdVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep ariscaVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep lratVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep orderVerifiedBin (ByteArray.mk #[0])
        ByteArray.empty 0 rc)) := by
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileMultiBinX64Emit.lkSfMultiBinX64_spec_byteSemRoRel img hbuilt
      Γplain Γnb Γ hwp hwpNb hnbExtAgree hpoly
      Lk4fSingleFileMultiBinX64Emit.lkSfArenaEntrySym_mem_lkSfMultiRoExports
      lk_sf_check_arena_native.body uks_entry_mem_adLayer_modeV
      uks_modeV_scratchWellFormed sfUnivModeVArenaDom_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj =>
        sfUnivModeV_hbodySpec_of_allWaves ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro) (hDriver ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  exact ⟨hSpec, fun obs hpol hret hrc0 =>
      RoCodeImage.post_of_returns hSpec sfUnivModeVArenaDom_bs_mv_kissat hret hpol hrc0,
    rfl, ⟨_, bvSolve_nonvacuous_empty.1⟩, ⟨_, cec_nonvacuous_empty.1⟩,
    ⟨_, cecFd_nonvacuous_empty.1⟩, ⟨_, arisca_nonvacuous_empty.1⟩,
    ⟨_, lrat_nonvacuous_empty.1⟩, ⟨_, order_nonvacuous_unaligned1.1⟩⟩

/-! ## 4. Plain Universal, Unconditional Acceptance/Rejection, & Joint Non-Vacuity (`<= std3`) -/

/-- **Plain Universal Soundness, Unconditional x86-64 Acceptance/Rejection, & Joint Non-Vacuity
(`kraken_x64_leankernel_plain_uncond_and_nonvacuity`, `<= std3`):**
Preserves ALL unconditional live x86-64 `byteSemRoRel` guarantees on `lkSfX64Built img` alongside
full joint positive non-vacuity across ALL 16 merged Wave-A/B/C tracks (`SF-2a1..SF-C3a`):
1. Plain-mode universal `∀ bs` `byteSemRoRel` soundness (`sfUnivPlainArenaDom`),
2. Unconditional positive x86-64 acceptance `obs.rc = 0#64` on `#[sfStreamDefP0]` (`[defP0Decl]`),
3. Strict non-vacuity (`¬ img.Spec ... sfUnivPlainArenaDom ... False`),
4. Unconditional real x86-64 rejection (`obs.rc ≠ 0#64`) of `bs_kissat_bad_hdr`,
5. Concrete `bs_kissat_cic` (`10` decls), `bs_kissat_sorry` (`sorryAx` rejected by
   `LkAxiomIsCanonStd3`), and `bs_kissat_sat_forged` (`¬ kissatSatExpr.Unsat`),
6. Joint positive non-vacuity of REAL `SF-2a1 + SF-2a2`, `SF-2b1 + SF-2b2` bridges, heap-indexed
   `SF-2c` + `SF-2d` bridges, positive `rc = 0#32` `SfLoopStepSoundCastB`, REAL compiled-C0 `SF-3a`,
   `SfUnivArenaRuntimeBridge`, `SfUnivModeVArenaRuntimeBridge`, and
   `Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty`!
-/
theorem kraken_x64_leankernel_plain_uncond_and_nonvacuity
    (img : RoCodeImage) (hbuilt : lkSfX64Built img) (ro : RoState)
    (cfg2a2 : SfTcConfig) (hMeta : SfTcCicEnvMeta LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty {})
    (hBridge : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      SfUnivArenaRuntimeBridge LkAxiomIsCanonStd3 ro (uks_canonΓ true ro)
        (lkSfAdCodeSpec uks_canonΓplain (uks_canonΓ true) ro)) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
    (∃ obs : NativeObs,
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧ sfDecodeFilePure sfStreamDefP0 = some [defP0Decl]) ∧
    (¬ img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (fun _ _ => False)) ∧
    ((∃ obs : NativeObs,
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[bs_kissat_bad_hdr] obs) ∧
      (∀ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
          #[bs_kissat_bad_hdr] obs →
        obs.rc ≠ 0#64)) ∧
    (sfDecodeFilePure bs_kissat_cic = some bs_kissat_cic_decls ∧
      bs_kissat_cic_decls.length = 10 ∧
      sfDecodeFilePure bs_kissat_sat_forged = some bs_kissat_sat_forged_decls ∧
      ¬ kissatSatExpr.Unsat ∧
      ∃ ds, sfDecodeFilePure bs_kissat_sorry = some ds ∧ ds.length = 11 ∧
        ds.any (fun d => match d with
          | .axDecl av => av.toConstantVal.name == lkStrName1 "sorryAx"
          | _ => false) = true ∧
        ∀ av, av.toConstantVal.name = lkStrName1 "sorryAx" → ¬ LkAxiomIsCanonStd3 av) ∧
    (NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        ByteArray.empty ByteArray.empty 0 (0 : UInt64) ∧
      LkRuntimeCoreSpecs (sfLowerCompiledEnv sfMissCodeSpecEnv) ∧
      SfTcLowerCicEnvBundle cfg2a2 LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty {}
        sfMissCodeSpecEnv (sfLowerCompiledEnv sfMissCodeSpecEnv) ∧
      AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
      (∃ bud env oc lkenv v, SfCastB13Bridge (fun k => k ≤ 8) bud env oc lkenv v) ∧
      (∃ Γnv, Nonempty (SfUnivArenaRuntimeBridge LkAxiomIsCanonStd3 ro Γnv sfMissCodeSpecEnv)) ∧
      (∃ Γnv, Nonempty
        (SfUnivModeVArenaRuntimeBridge LkAxiomIsCanonStd3 ro Γnv sfMissCodeSpecEnv))) := by
  have hUnivSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    lkSfX64_spec_of_entries_modeV img hbuilt uks_canonΓplain (uks_canonΓ true)
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV uks_canonDeps)
      uks_entry_mem_roExports lk_sf_check_arena_native.body uks_entry_mem_adLayer
      (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfUnivPlainArenaDom_implies_arenaDom
      fun ro0 hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj =>
        sfUnivPlain_hbodySpec_of_bridge ro0 (uks_canonΓ true ro0)
          (lkSfAdCodeSpec uks_canonΓplain (uks_canonΓ true) ro0) (hBridge ro0 hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  have hSpecPlain : img.Spec Amd64.Native.byteSemRoRel sfPlainLiveDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) sfPlainLivePost :=
    lkSfX64_spec_of_entries_modeV img hbuilt uks_canonΓplain (uks_canonΓ true)
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV uks_canonDeps)
      uks_entry_mem_roExports lk_sf_check_arena_native.body uks_entry_mem_adLayer
      (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfPlainLiveDom_implies_arenaDom
      fun ro0 hc hA => sfPlainLive_hbodySpec uks_canonDeps uks_budgetApi uks_tcSub_l2
        (fun _ => Env.le_refl _) uks_rtNames_nodup (by decide) (by decide) true
        ro0 hc (lkSfCodeAddrsNonNull_to_ad5 hA)
  obtain ⟨obs0, hret0, hrc0, _⟩ := uks_returns_defP0_rc0 img hbuilt
  have hNonVac : ¬ img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (fun _ _ => False) := fun hF =>
    RoCodeImage.post_of_returns hF sfUnivPlainArenaDom_defP0 hret0
  have hBadDom := sfPlainLiveDom_badHdr sfIsBadLksfHeader_bs_kissat_bad_hdr
    bs_kissat_bad_hdr_arena_fits
  obtain ⟨dsS, hdecS, hlenS, hanyS⟩ := sfDecodeFilePure_bs_kissat_sorry
  obtain ⟨⟨hRtC, hEnvC⟩, _, _, _, _, h3aW, _⟩ :=
    nv_univSingleFileTopWp_joint_inhabited ro cfg2a2 hMeta uks_rtNames_nodup
  exact ⟨hUnivSpec,
    ⟨obs0, hret0, hrc0, sfDecodeFilePure_defP0⟩,
    hNonVac,
    ⟨(RoCodeImage.total_of_spec hSpecPlain hBadDom).imp fun _ h => h.1, fun obs hret =>
      (RoCodeImage.post_of_returns hSpecPlain hBadDom hret).2.2.2 rfl
        (by simpa using sfIsBadLksfHeader_bs_kissat_bad_hdr)⟩,
    ⟨sfDecodeFilePure_bs_kissat_cic, rfl,
      sfDecodeFilePure_bs_kissat_sat_forged.1, kissatSatExpr_not_unsat,
      ⟨dsS, hdecS, hlenS, hanyS, sf_kissat_sorryAx_rejected_by_canonStd3⟩⟩,
    ⟨Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty, hRtC, hEnvC, h3aW,
      nv_sfCastB13Bridge_bounded8_inhabited,
      nv_sfUnivArenaRuntimeBridge_inhabited ro sfMissCodeSpecEnv,
      nv_sfUnivModeVArenaRuntimeBridge_inhabited ro sfMissCodeSpecEnv⟩⟩

/-! ## 5. Strict `<= std3` Axiom Hygiene Verification -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``kraken_x64_leankernel_kissat_sound
  , ``kraken_x64_leankernel_multibin_sound
  , ``kraken_x64_leankernel_plain_uncond_and_nonvacuity
  ]

#assert_std3 kraken_x64_leankernel_kissat_sound
#assert_std3 kraken_x64_leankernel_multibin_sound
#assert_std3 kraken_x64_leankernel_plain_uncond_and_nonvacuity

end LeanQbeTest.T.Lk4fSingleFileUnivKissatX64SoundTest
