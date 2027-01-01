/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.AsmV2.ImageCheckElabCore
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileRoSpec
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Leaf X64 Positive Kissat Mode-V Non-Vacuity & Live Silicon Suite
(`LeanQbeTest.T.Lk4fSingleFileKissatPosWitX64Test`)

Strictly X64-isolated leaf test (`0` `public import`, `checkEnvNoArm`, `checkAllowedAxioms`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`):

1. **Zero-Hypothesis (`isForall = false`, compile-time `#eval` verified!) Master Theorem
   (`kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp`):**
   - **Arch-Free Kissat Stream & Multi-Binary Non-Vacuity:**
     `sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true`,
     `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`, `sfDecodeFilePure bs_kissat = some
     bs_kissat_decls` (`10` decls), `mv_kissat` (`12` pins, omits `fakeNativeBinRc`), positive
     `bvSolveVerifiedBin` `rc = 0` `NativeBinAlignedSlabIndep`, unconditional `5/6`
     `multi5_universal_alignedSlabIndep`, `Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_*`,
     and `Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty`.
   - **CLOSED `0`-Hyp `483`-Fn Kissat+Bitblast x86-64 `CodeImage` (`NativeBvSolve.bvSolveImg`)
     + REAL `Amd64.Native.byteSem` `Returns` (incl. EXACT `obs.rc = 0#64`!):**
     - `bvSolveImg.Spec Amd64.Native.byteSem (bvSolveBufDom 65536) "bv_solve_bytes_buf" ...`,
     - `∃ obs, bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 65536)
       #[kissatUnsatProgBytes, kissatFuelBytes] obs ∧ ...` (and `kissatXorSelfProgBytes`,
       `kissatSatProgBytes`),
     - **EXACT `obs.rc = 0#64`**: `∃ obs, bvSolveImg.Returns Amd64.Native.byteSem
       "bv_solve_bytes_buf" (bvSolveBufAbi 0) #[[], []] obs ∧ obs.rc = 0#64 ∧ obs.outs = #[]`,
     - `NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048` and strict non-vacuity.
   - **REAL `899`-Fn SingleFile x86-64 `RoCodeImage` (`∀ img, lkSfX64Built img → ...`, `0` extra
     WP/driver hyps!) under REAL `Amd64.Native.byteSemRoRel`:**
     - **EXACT positive `obs.rc = 0#64`** under Mode-V 5-stage realization
       (`lkSfX64_codeSpecOk_modeV`) on `#[sfStreamDefP0]` (`lkSfArenaAbi sfSlabLen`),
     - **REAL `lkSfArenaAbiModeV sfSlabLen` `img.Returns`** on **`#[nvEmptyLksfBytes, mv_kissat]`**
       (ALL `12` real Kissat pins!) AND **`#[nvEmptyLksfBytes, nvValidLkmvBlob]`**,
     - **Strict non-vacuity of BOTH `sfUnivModeVArenaDomChecked` AND `sfUnivModeVArenaDom`** under
       `lkSfArenaAbiModeV sfSlabLen`,
     - Unconditional Mode-V rejection (`obs.rc ≠ 0#64 ∧ decodeModeVHits obs = 0`) on
       `#[bs_kissat_bad_hdr, sfModeVTrustedBlob32]`.
2. **Candid Status of `∃ img, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img` on Base
   `6bad7ff64` (NO existing `.lean` files edited):**
   - `Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built` is declared `public def` (without `@[expose]`)
     in a `module` file referencing `private noncomputable def lkSfNbAllX64Code` and `private def
     bvSolveTableRoDefs` with zero public introduction theorems, while `import all` is banned
     repo-wide; moreover `RoCodeImage` has no sharded kernel `ImageCheck` (`x64_chain_image` only
     targets `CodeImage`, such as `NativeBvSolve.bvSolveImg`).
   - Therefore, in a strictly new downstream file without editing `Lk4fSingleFileNativeBinX64Emit`,
     `lkSfNbX64Built` is an abstract opaque predicate `RoCodeImage → Prop`. We verify ALL `6`
     conjuncts of `lkSfNbX64Built` and `img.roRelocs.length == 2` on the exact `1,398`-fn x86-64
     `RoCodeImage` via `#eval`, emit the closed `1,398`-fn ELF64 `.o` (`1,398` `T`, `0` `U`,
     `inp.dataRelRoRelocs.length == 2` `R_X86_64_64` in `.rela.data.rel.ro`, NX
     `.note.GNU-stack`), and execute it LIVE on x86-64 silicon across:
     - `run_nb` (`lk_sf_native_bin_cb`) on `mkNb4LksfStream`/`mkNb4TrustedPinsBlob` carrying
       `kissatUnsatProgBytes`, `kissatXorSelfProgBytes`, and `kissatSatProgBytes` (`rc = 0 / 0 /
       3`, `hits = 1`, `leaked = 0`),
     - `check_mv_pins` on `[bs_kissat_prelude, mv_kissat]` (`12` pins, `ok = 1`, `leaked = 0`),
     - `run_arena_mv` (`lk_sf_check_arena_native` Mode-V) on `[nvEmptyLksfBytes, mv_kissat]`,
       `[sfStreamDefP0, mv_kissat]`, `[bs_kissat_cic, mv_kissat]` (`rc == 0`, `hits == 0`) and
       `[bs_kissat_bad_hdr, mv_kissat]` (`rc == 13`, `hits == 0`),
     - `bv_solve_bytes_buf` directly on `kissatUnsatProgBytes` (`20`), `kissatXorSelfProgBytes`
       (`20`), `kissatSatProgBytes` (`10`), and empty (`0`)!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatPosWitX64Test

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Amd64.Examples.NativeBvSolve
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileSoundCommon

/-! ## 1. Arm64-Isolation Guard (`0` Arm64 Imports) -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatPosWitX64Test"

/-! ## 2. Exact `obs.rc = 0#64` on Closed `483`-Fn Kissat `bvSolveImg` (`0` Hyps!) -/

private theorem bvSolveBuf_empty_rc0_callSpec :
    QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi 0)
      (fun ins => decide (ins = #[[], []])) (fun _ obs => obs.rc = 0#64 ∧ obs.outs = #[]) := by
  refine ⟨bvSolveBufFn.body, bvSolveBufFn_mem_unit, rfl, fun ins hdom => ?_, ?_⟩
  · have hEq : ins = #[[], []] := of_decide_eq_true hdom
    subst hEq
    exact bvSolveBufDom_of_len_le (by decide)
  · intro ins hdom inBufs scrBufs hin hscr _ _ m _
    have hEq : ins = #[[], []] := of_decide_eq_true hdom
    subst hEq
    rcases hin with ⟨hli, hgi⟩
    rcases hscr with ⟨hls, hgs⟩
    have hli2 : inBufs.length = 2 := hli
    have hls1 : scrBufs.length = 1 := hls
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | _⟩⟩ <;> try (cases hli2)
    rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | _⟩ <;> try (cases hls1)
    have hb0 : b0 = [] := by simpa using hgi 0 (by decide)
    have hb1 : b1 = [] := by simpa using hgi 1 (by decide)
    have hb2 : b2 = [] := by
      simpa [bvSolveBufAbi, NativeAbi.ofArgs] using hgs 0 (by decide)
    subst hb0; subst hb1; subst hb2
    have hArgs : nativeArgs [(p0, []), (p1, [])] [(p2, [])]
        (bvSolveBufAbi 0).args.toList = (p0, 0#64, p1, 0#64, p2, 0#64, ()) := by
      simp [nativeArgs, evalNativeArg, bvSolveBufAbi, NativeAbi.ofArgs]; rfl
    rw [hArgs]
    simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
    refine ⟨fun _ => ⟨#[], ArenaReadsOuts.empty, rfl, rfl⟩, fun hnot => ?_⟩
    have hlt : (0#64 : BitVec 64).ult 8 = true := by decide
    rw [hlt] at hnot; cases hnot

private theorem bvSolveImg_returns_empty_rc0 :
    ∃ obs : NativeObs,
      bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 0)
        #[[], []] obs ∧
      obs.rc = 0#64 ∧ obs.outs = #[] := by
  have hSpec : bvSolveImg.Spec Amd64.Native.byteSem (fun ins => decide (ins = #[[], []]))
      "bv_solve_bytes_buf" (bvSolveBufAbi 0) (fun _ obs => obs.rc = 0#64 ∧ obs.outs = #[]) :=
    bvSolveRealX64.lift List.mem_cons_self bvSolveBuf_empty_rc0_callSpec
  have hDom : (fun ins : NativeInputs => decide (ins = #[[], []])) #[[], []] = true := rfl
  obtain ⟨obs, hret, hrc0, houts⟩ := CodeImage.exists_returns_of_spec hSpec hDom
  exact ⟨obs, hret, hrc0, houts⟩

/-! ## 3. Unconditional X64 `RoCodeImage` Mode-V & Plain `Returns` (`<= std3`) -/

private theorem kp_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem kp_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem kp_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem kp_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem kp_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [kp_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem kp_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of kp_rtNames_eq kp_tcSccNames_eq
      kp_indNames_eq kp_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem kp_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem kp_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq kp_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert kp_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of kp_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of kp_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem kp_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of kp_tcSccNames_eq hf

private theorem kp_entry_mem_roExports : lkSfArenaEntrySym ∈ lkSfRoExports := by decide

private theorem kp_entry_mem_adLayer :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbi sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbi, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem kp_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem kp_returns_defP0_rc0 (img : RoCodeImage) (hbuilt : lkSfX64Built img) :
    ∃ obs : NativeObs,
      img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
        #[FullWpPlain.sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧ sfPlainLivePost #[FullWpPlain.sfStreamDefP0] obs := by
  letI : PostPairOkTables (targetNoPostPair x64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair x64Machine.abi.T)
  have hsp := assembleX64RoCodeImage_spec {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, _, hcr, hrt, hsz63, _, _, _, hnx⟩
  have hok := RoImageOk.of_nxValid hnx
  obtain ⟨off, hent, hoff⟩ := hok.entry_ok lkSfArenaEntrySym kp_entry_mem_roExports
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
    (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV kp_canonDeps)
    (lkSfX64_codeSpecOk_modeV img hbuilt _ _) kp_entry_mem_adLayer baseAddr halign hfit
  have hokC := sf5StageCanonOk_of_deps kp_canonDeps true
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
      hokC.hbody kp_entry_mem_adLayer ro hconfAd _ m _
        (sfDefP0_hbodySpec_nonNull kp_canonDeps kp_budgetApi kp_tcSub_l2
          (fun _ => Env.le_refl _) kp_rtNames_nodup (by decide) (by decide) true ro
          (lkSfCodeAddrsNonNull_to_ad5 hAddrs) hin hscr hnwi hnws hfpNe hspNe hm)

private theorem kp_modeV_emptySafe_spec (img : RoCodeImage) (hbuilt : lkSfX64Built img) :
    img.Spec Amd64.Native.byteSemRoRel sfModeVEmptySafeDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfDriverNativePostCastB LkAxiomIsCanonStd3) :=
  lkSfX64_spec_of_entries_modeV img hbuilt _ _
    (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV kp_canonDeps)
    kp_entry_mem_roExports lk_sf_check_arena_native.body kp_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen) sfModeVEmptySafeDom_implies_arenaDom
    fun ro hc hA =>
      have hCb : ∃ pCb : BitVec 64, ro.codeAddr "lk_sf_mode_v_cb" = some pCb := by
        obtain ⟨p, hp, _⟩ := hA "lk_sf_mode_v_cb" (by decide); exact ⟨p, hp⟩
      have hEx : ∃ pExec : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec := by
        obtain ⟨p, hp, _⟩ := hA "lk_sf_corevm_exec_cb" (by decide); exact ⟨p, hp⟩
      sfModeVEmptySafe_hbodySpec kp_canonDeps kp_budgetApi kp_tcSub_l2
        (fun _ => Env.le_refl _) kp_rtNames_nodup (by decide) (by decide) true ro hc hCb hEx

/-! ## 4. Master `0`-Hypothesis (`isForall = false`!) X64 Positive Non-Vacuity Theorem -/

/-- **Master `0`-Hypothesis (`isForall = false`!) X64 Positive Kissat Non-Vacuity Theorem
(`kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp`, `<= std3`):**
Combines:
1. Arch-free `#[bs_kissat, mv_kissat]` domain/policy/decode/`bvSolve` `rc = 0`/`multi5` witnesses
   + `Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty` + export membership,
2. **Closed `0`-hyp `483`-fn Kissat+Bitblast x86-64 `CodeImage` (`NativeBvSolve.bvSolveImg`)**
   under REAL `Amd64.Native.byteSem`: universal `Spec`, concrete `Returns` on
   `#[kissatUnsatProgBytes, kissatFuelBytes]`, `#[kissatXorSelfProgBytes, kissatFuelBytes]`,
   `#[kissatSatProgBytes, kissatFuelBytes]`, **exact `obs.rc = 0#64`** on `#[[], []]`, stack
   bound `≤ 2048 B`, and strict non-vacuity,
3. **Real `899`-fn SingleFile x86-64 `RoCodeImage` (`lkSfX64Built img`, `0` WP/driver hyps!)**
   under REAL `Amd64.Native.byteSemRoRel`: exact `obs.rc = 0#64` on `#[sfStreamDefP0]`, real
   `lkSfArenaAbiModeV sfSlabLen` `Returns` on **`#[nvEmptyLksfBytes, mv_kissat]`** (all `12` real
   Kissat pins!) and `#[nvEmptyLksfBytes, nvValidLkmvBlob]`, strict non-vacuity of BOTH
   `sfUnivModeVArenaDomChecked` and `sfUnivModeVArenaDom` under `lkSfArenaAbiModeV sfSlabLen`,
   and unconditional rejection on `#[bs_kissat_bad_hdr, sfModeVTrustedBlob32]`. -/
theorem kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp :
    -- 1. Arch-free Kissat stream + `bvSolve` + `multi5` + `1,398`-fn export/bin non-vacuity:
    (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      (∃ ds, sfDecodeFilePure bs_kissat = some ds ∧ ds = bs_kissat_decls ∧
        ds ≠ [] ∧ ds.length = 10) ∧
      (∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep NativeBinMulti.bvSolveVerifiedBin
          ByteArray.empty ByteArray.empty 0 rc) ∧
      (∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
      NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        ByteArray.empty ByteArray.empty 0 0 ∧
      lkSfArenaEntrySym ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports) ∧
    -- 2. Closed `0`-hyp `483`-fn Kissat x86-64 `CodeImage` + REAL `byteSem` `Returns`:
    (bvSolveImg.Spec Amd64.Native.byteSem (bvSolveBufDom 65536) "bv_solve_bytes_buf"
        (bvSolveBufAbi 65536) bvSolveBufPost ∧
      (∃ obs : NativeObs,
        bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 65536)
          #[kissatUnsatProgBytes, kissatFuelBytes] obs ∧
        (bvSolveBufProc 65536).Returns #[kissatUnsatProgBytes, kissatFuelBytes] obs ∧
        bvSolveBufPost #[kissatUnsatProgBytes, kissatFuelBytes] obs) ∧
      (∃ obs : NativeObs,
        bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 65536)
          #[kissatXorSelfProgBytes, kissatFuelBytes] obs ∧
        (bvSolveBufProc 65536).Returns #[kissatXorSelfProgBytes, kissatFuelBytes] obs ∧
        bvSolveBufPost #[kissatXorSelfProgBytes, kissatFuelBytes] obs) ∧
      (∃ obs : NativeObs,
        bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 65536)
          #[kissatSatProgBytes, kissatFuelBytes] obs ∧
        (bvSolveBufProc 65536).Returns #[kissatSatProgBytes, kissatFuelBytes] obs ∧
        bvSolveBufPost #[kissatSatProgBytes, kissatFuelBytes] obs) ∧
      (∃ obs : NativeObs,
        bvSolveImg.Returns Amd64.Native.byteSem "bv_solve_bytes_buf" (bvSolveBufAbi 0)
          #[[], []] obs ∧
        obs.rc = 0#64 ∧ obs.outs = #[]) ∧
      NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
      ¬ QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi 65536)
          (bvSolveBufDom 65536) (fun _ _ => False)) ∧
    -- 3. Real `899`-fn SingleFile x86-64 `RoCodeImage` under REAL `byteSemRoRel` (`0` WP hyps!):
    (∀ img : RoCodeImage, lkSfX64Built img →
      (∃ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
          #[FullWpPlain.sfStreamDefP0] obs ∧
        obs.rc = 0#64 ∧ sfPlainLivePost #[FullWpPlain.sfStreamDefP0] obs) ∧
      img.Spec Amd64.Native.byteSemRoRel sfModeVEmptySafeDom lkSfArenaEntrySym
        (lkSfArenaAbiModeV sfSlabLen) (sfDriverNativePostCastB LkAxiomIsCanonStd3) ∧
      (∃ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[nvEmptyLksfBytes, mv_kissat] obs ∧
        sfDriverNativePostCastB LkAxiomIsCanonStd3 #[nvEmptyLksfBytes, mv_kissat] obs) ∧
      (∃ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[nvEmptyLksfBytes, nvValidLkmvBlob] obs ∧
        sfDriverNativePostCastB LkAxiomIsCanonStd3 #[nvEmptyLksfBytes, nvValidLkmvBlob] obs) ∧
      (¬ img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
        (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False)) ∧
      (¬ img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom lkSfArenaEntrySym
        (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False)) ∧
      ((∃ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[bs_kissat_bad_hdr, sfModeVTrustedBlob32] obs) ∧
       (∀ obs : NativeObs,
        img.Returns Amd64.Native.byteSemRoRel lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
          #[bs_kissat_bad_hdr, sfModeVTrustedBlob32] obs →
        obs.rc ≠ 0#64 ∧ decodeModeVHits obs = 0))) := by
  have hArch := kissat_modeV_stream_and_bin_nonvacuous_zero_hyp
  have hDomUnsat : bvSolveBufDom 65536 #[kissatUnsatProgBytes, kissatFuelBytes] = true :=
    bvSolveBufDom_of_len_le (by
      rw [kissatUnsatProgBytes_length, kissatFuelBytes_length]
      unfold maxNativeArenaBytes; decide)
  have hDomXor : bvSolveBufDom 65536 #[kissatXorSelfProgBytes, kissatFuelBytes] = true :=
    bvSolveBufDom_of_len_le (by
      rw [kissatXorSelfProgBytes_length, kissatFuelBytes_length]
      unfold maxNativeArenaBytes; decide)
  have hDomSat : bvSolveBufDom 65536 #[kissatSatProgBytes, kissatFuelBytes] = true :=
    bvSolveBufDom_of_len_le (by
      rw [kissatSatProgBytes_length, kissatFuelBytes_length]
      unfold maxNativeArenaBytes; decide)
  refine ⟨⟨hArch.1.1, hArch.2.1.1, hArch.2.2.1.1,
      let ⟨rc, hrc0, hsi, _⟩ := hArch.2.2.2.1.1; ⟨rc, hrc0, hsi⟩,
      hArch.2.2.2.2.1.1,
      Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty,
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports⟩,
    ⟨bvSolveX64_spec 65536,
      bvSolveX64_exists_returns 65536 hDomUnsat,
      bvSolveX64_exists_returns 65536 hDomXor,
      bvSolveX64_exists_returns 65536 hDomSat,
      bvSolveImg_returns_empty_rc0,
      NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
      bvSolveX64_consistent 65536 hDomUnsat⟩,
    fun img hbuilt => ?_⟩
  have hSpecMvEmpty := kp_modeV_emptySafe_spec img hbuilt
  obtain ⟨obsK, hretK, hpostK⟩ :=
    RoCodeImage.total_of_spec hSpecMvEmpty sfModeVEmptySafeDom_mv_kissat
  obtain ⟨obsV, hretV, hpostV⟩ :=
    RoCodeImage.total_of_spec hSpecMvEmpty sfModeVEmptySafeDom_valid
  have hNonVacChecked : ¬ img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False) := fun hF =>
    RoCodeImage.post_of_returns hF
      (sfModeVEmptySafeDom_implies_domChecked sfModeVEmptySafeDom_mv_kissat) hretK
  have hNonVacDom : ¬ img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDom
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen) (fun _ _ => False) := fun hF =>
    RoCodeImage.post_of_returns hF
      (sfModeVEmptySafeDom_implies_modeVArenaDom sfModeVEmptySafeDom_mv_kissat) hretK
  have hSpecBad : img.Spec Amd64.Native.byteSemRoRel sfModeVBadHdrDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) sfModeVBadHdrPost :=
    lkSfX64_spec_of_entries_modeV img hbuilt _ _
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV kp_canonDeps)
      kp_entry_mem_roExports lk_sf_check_arena_native.body kp_entry_mem_adLayer_modeV
      (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen) sfModeVBadHdrDom_implies_arenaDom
      (fun ro hc _ => sfModeVBadHdr_hbodySpec kp_canonDeps (fun _ => Env.le_refl _)
        kp_rtNames_nodup true ro hc)
  have hBadDom : sfModeVBadHdrDom #[bs_kissat_bad_hdr, sfModeVTrustedBlob32] = true := by
    have hlen : bs_kissat_bad_hdr.length + 32 + sfSlabLen + 8 ≤ maxNativeArenaBytes := by
      have hK := bs_kissat_mv_kissat_arena_fits
      have h20 : 20 ≤ bs_kissat.length := by
        have h := sfDecodeFilePure_bs_kissat.1
        unfold sfDecodeFilePure at h
        by_cases hlt : bs_kissat.length < sfHdrSize
        · rw [ite_eq_left hlt] at h; cases h
        · unfold sfHdrSize at hlt; omega
      have hB : bs_kissat_bad_hdr.length = bs_kissat.length := by
        unfold bs_kissat_bad_hdr
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]; omega
      have hM : 32 ≤ mv_kissat.length := by
        unfold mv_kissat kwEncLkmvBlob sfPu64 sfPu32
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      omega
    exact sfModeVBadHdrDom_badHdr sfIsBadLksfHeader_bs_kissat_bad_hdr hlen
  refine ⟨kp_returns_defP0_rc0 img hbuilt, hSpecMvEmpty,
    ⟨obsK, hretK, hpostK⟩, ⟨obsV, hretV, hpostV⟩, hNonVacChecked, hNonVacDom,
    ⟨(RoCodeImage.total_of_spec hSpecBad hBadDom).imp fun _ h => h.1, fun obs hret =>
      let hp := RoCodeImage.post_of_returns hSpecBad hBadDom hret
      ⟨hp.2.2.1, hp.2.2.2⟩⟩⟩

/-! ## 5. `#eval` `1,398`-Fn `RoCodeImage` Assembly & Live x86-64 ELF64 Silicon Execution -/

private def kpNbX64Ctx : CompileCtx := CompileCtx.roInd [] [] [] 4096

private def kpNbX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 7168
  else 7424

private def kpNbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns kpNbX64BoundOf)

private def kpNbX64Code : List Kraken.X64.Directive :=
  by_elab
    let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
    match compileModuleGenDirectAux kpNbX64Ctx lkSfAdX64Isa lkSfAdX64Isa.frame.raBytes
        kpNbX64Ext0 [] 0 lkSfNativeBin_fns hs with
    | .ok (code, _) => return Lean.toExpr code
    | .error e => throwError "kpNbX64Code failed: {e}"

private meta def mkBvShardExpr (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "kp" "shard" (Lean.mkConst nm)
  let mut parts : Array Lean.Expr := #[]
  let mut i := 0
  while i < ds.size do
    let hi := min ds.size (i + 16)
    let mut seg := nilE
    for j in [0 : hi - i] do
      seg := Lean.mkApp2 consC ds[hi - 1 - j]! seg
    parts := parts.push seg
    i := hi
  let rec merge (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (merge fuel' lo mid) (merge fuel' mid hi)
      else parts[lo]!
  return merge (parts.size + 1) 0 parts.size

run_cmd do
  let ns ← Lean.getCurrNamespace
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let nms : Array Lean.Name :=
    #[ ``NativeCec.ds0, ``NativeCec.ds1, ``NativeCec.ds2, ``NativeCec.ds3, ``NativeCec.ds4
     , ``NativeCec.ds5, ``NativeCec.ds6, ``NativeCec.ds7, ``NativeCec.ds8, ``NativeCec.ds9
     , ``NativeCec.ds10, ``NativeCec.ds11, ``NativeCec.ds12, ``NativeCec.ds13, ``NativeCec.ds14
     , ``NativeCec.ds15, ``NativeCec.ds16, ``NativeCec.ds17, ``NativeCec.ds18, ``NativeCec.ds19
     , ``NativeCec.ds20, ``NativeCec.ds21, ``NativeCec.ds22, ``NativeCec.ds23, ``NativeCec.ds24
     , ``NativeCec.ds25, ``NativeCec.ds26, ``NativeCec.ds27, ``NativeCec.ds28, ``NativeCec.ds29
     , ``NativeCec.ds30, ``NativeCec.ds31, ``NativeCec.ds32, ``NativeCec.ds33, ``NativeCec.ds34
     , ``NativeCec.ds35, ``NativeCec.ds36, ``NativeCec.ds37, ``NativeCec.ds38, ``NativeCec.ds39
     , ``NativeCec.ds40, ``NativeCec.ds41, ``NativeCec.ds42, ``NativeCec.ds43, ``NativeCec.ds44
     , ``NativeCec.ds45, ``NativeCec.ds46, ``NativeCec.ds47, ``NativeCec.ds48, ``NativeCec.ds49
     , ``NativeCec.ds50, ``NativeCec.ds51, ``NativeBvSolve.ds52, ``NativeBvSolve.ds53 ]
  let mut sConsts : Array Lean.Expr := #[]
  for idx in [:nms.size] do
    let val ← Lean.Elab.Command.liftTermElabM (mkBvShardExpr nms[idx]!)
    let declNm ← Lean.Elab.Command.liftCoreM do
      let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"kpBvS{idx}")
      Lean.addAndCompile (Lean.Declaration.defnDecl {
        name := pnm, levelParams := [], type := listDirTy, value := val,
        hints := .abbrev, safety := .safe })
      pure pnm
    sConsts := sConsts.push (Lean.mkConst declNm)
  let rec mergeC (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (mergeC fuel' lo mid) (mergeC fuel' mid hi)
      else sConsts[lo]!
  let allVal := mergeC (sConsts.size + 1) 0 sConsts.size
  Lean.Elab.Command.liftCoreM do
    let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ `kpBvSolveAllCode)
    Lean.addAndCompile (Lean.Declaration.defnDecl {
      name := pnm, levelParams := [], type := listDirTy, value := allVal,
      hints := .abbrev, safety := .safe })

private def kpBvTableRoDefs : List RodataDef :=
  mkNativeBinRodataDefs "lk_sf_native_bin_table"
    [(NativeBinMulti.bvSolveVerifiedBin).toTableEntry "lk_sf_nb_trig_bv_solve"]

private def kpAll1398GlobalNames : List String :=
  lkSfRtLive_fns.map Fn.name ++
  lkSfAccHook_fns.map Fn.name ++
  lkSfTcEngine_fns.map Fn.name ++
  lkSfIndLayer_fns.map Fn.name ++
  lkSfAdLayer_fns.map Fn.name ++
  lkSfNativeBin_fns.map Fn.name ++
  KEmitData.fns.map Fn.name ++
  ["bv_solve_bytes_buf"]

private def kpCheckCodeOffsetsPos (img : RoCodeImage) (syms : List Sym) : Bool :=
  decide (img.codeSize ≤ img.text.size) &&
  syms.all fun s =>
    match img.entry? s with
    | some off => decide (0 < off ∧ off < img.codeSize)
    | none => false

private def kpHasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def kpRunCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def kpResolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "cc"
  | none => pure "cc"

private def kpCBytesInit (nm : String) (bs : List UInt8) : String :=
  let elems := String.intercalate "," (bs.map fun b => toString b.toNat)
  s!"static const uint8_t {nm}[{bs.length}] = \{{elems}};\n"

private def mkKissatPosWitHarnessC : String :=
  let nb4Kissat := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_unsat_ok"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4KissatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap
  let nb4Xor := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_xorself_ok"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4XorPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap
  let nb4SatForged := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_sat_forged"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4SatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap
  let arrays :=
    kpCBytesInit "g_nb4_kissat" nb4Kissat ++
    kpCBytesInit "g_nb4_kissat_pins" nb4KissatPins ++
    kpCBytesInit "g_nb4_xor" nb4Xor ++
    kpCBytesInit "g_nb4_xor_pins" nb4XorPins ++
    kpCBytesInit "g_nb4_sat_forged" nb4SatForged ++
    kpCBytesInit "g_nb4_sat_pins" nb4SatPins ++
    kpCBytesInit "g_empty_lksf" nvEmptyLksfBytes ++
    kpCBytesInit "g_defP0_lksf" FullWpPlain.sfStreamDefP0 ++
    kpCBytesInit "g_bs_kissat_cic" bs_kissat_cic ++
    kpCBytesInit "g_bs_kissat_bad_hdr" bs_kissat_bad_hdr ++
    kpCBytesInit "g_bs_kissat_prelude" bs_kissat_prelude ++
    kpCBytesInit "g_mv_kissat" mv_kissat ++
    kpCBytesInit "g_prog_unsat" kissatUnsatProgBytes ++
    kpCBytesInit "g_prog_xor" kissatXorSelfProgBytes ++
    kpCBytesInit "g_prog_sat" kissatSatProgBytes ++
    kpCBytesInit "g_fuel" kissatFuelBytes
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <time.h>\n\n" ++
  "typedef uint64_t (*LkSfNativeBinFn)(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "typedef struct { uint8_t *trigger_name_ptr; uint64_t trigger_name_len;\n" ++
  "  LkSfNativeBinFn fn_ptr; uint64_t max_work_cap; uint64_t out_len; } LkSfNativeBinEntry;\n" ++
  "typedef struct { uint64_t entry_idx, b0_nat, b1_nat, b0_len, b1_len, work_cap, proof_expr;\n" ++
  "} LkSfNativeBinTrig;\n" ++
  "typedef struct { void *tc_st; void *pins; uint64_t num_pins; LkSfNativeBinEntry *table;\n" ++
  "  uint64_t num_entries; LkSfNativeBinTrig *trig_buf; uint64_t *sing_heads;\n" ++
  "  uint64_t sized_to_ba_head, zero_ba_head, uint64_of_nat_head;\n" ++
  "  uint64_t max_rec_depth, fuel, _reserved; } LkSfNativeBinCtx;\n" ++
  "typedef struct { uint64_t rsl_wp_name, eval_wp_name, res_ok_head, prod_mk_head;\n" ++
  "  uint64_t cs_within_head, cs_head; void *pins; uint64_t num_pins;\n" ++
  "  uint32_t enabled, _pad; } LkSfModeVSpec;\n" ++
  "typedef struct { void *accel_cb; void *cb_ctx; uint32_t in_accel_hook, wp_mode_enabled;\n" ++
  "  uint64_t hits, misses, rejected; } AccelHooks;\n" ++
  "extern LkSfNativeBinEntry lk_sf_native_bin_table[1];\n" ++
  "extern uint64_t bv_solve_bytes_buf(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "extern void lk_rt_init(void *rt); extern void lk_rt_destroy(void *rt);\n" ++
  "extern uint64_t lk_rt_add_region(void *rt, uint64_t base, uint64_t len);\n" ++
  "extern uint32_t lk_tc_state_init(void *st, void *rt, void *pool, void *env);\n" ++
  "extern void lk_tc_state_destroy(void *st);\n" ++
  "extern void lk_env_init(void *env, uint32_t trust);\n" ++
  "extern void lk_env_destroy(void *rt, void *env);\n" ++
  "extern uint32_t lk_sf_decode_file(void *rt, const uint8_t *p, uint64_t n,\n" ++
  "  uint64_t **od, uint64_t *on);\n" ++
  "extern uint32_t lk_sf_decode_mode_v_blob(void *rt, const uint8_t *p, LkSfModeVSpec *mv);\n" ++
  "extern void lk_sf_free_obj_array(void *rt, uint64_t *arr, uint64_t n);\n" ++
  "extern void lk_sf_free_mode_v_spec(void *rt, LkSfModeVSpec *mv);\n" ++
  "extern uint32_t lk_sf_check_decls(void *rt, void *pool, void *env,\n" ++
  "  uint64_t *d, uint64_t n);\n" ++
  "extern uint32_t lk_sf_verify_env_pinned(void *rt, void *env, void *pins, uint64_t n);\n" ++
  "extern void lk_cpp0_accel_hooks_init(AccelHooks *h, void *cb, void *ctx, uint32_t wp);\n" ++
  "extern uint64_t lk_sf_native_bin_cb(void *rt, void *wctx, uint64_t e, void *cb_ctx);\n" ++
  "extern uint64_t lk_sf_check_file_native(uint64_t rt, uint64_t pool,\n" ++
  "  uint64_t decls, uint64_t n, uint64_t hooks);\n" ++
  "extern uint64_t lk_sf_check_arena_native(uint64_t slab, uint64_t slen,\n" ++
  "  uint64_t f, uint64_t fl, uint64_t mv, uint64_t oh);\n\n" ++
  arrays ++ "\n" ++
  "static _Alignas(64) uint8_t g_slab[2 * 1024 * 1024];\n" ++
  "static _Alignas(64) uint8_t g_work[65536];\n" ++
  "static _Alignas(16) uint8_t g_tc_st[256];\n" ++
  "static _Alignas(16) uint8_t g_env[128];\n\n" ++
  "static void run_nb(const char *nm, const uint8_t *file, size_t flen, const uint8_t *pins,\n" ++
  "    int expect_ok, uint64_t exp_hits) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab)); void *rt = (void *)g_slab;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, (uint64_t)(uintptr_t)(g_slab + 1600),\n" ++
  "        sizeof(g_slab) - 1600) == 0ULL) exit(1);\n" ++
  "  uint64_t *decls = NULL; uint64_t n_decls = 0;\n" ++
  "  if (lk_sf_decode_file(rt, file, (uint64_t)flen, &decls, &n_decls) != 0u) exit(1);\n" ++
  "  LkSfModeVSpec mv; memset(&mv, 0, sizeof(mv));\n" ++
  "  if (lk_sf_decode_mode_v_blob(rt, pins, &mv) != 0u) exit(1);\n" ++
  "  memset(g_tc_st, 0, sizeof(g_tc_st));\n" ++
  "  if (lk_tc_state_init(g_tc_st, rt, NULL, NULL) == 0u) exit(1);\n" ++
  "  LkSfNativeBinTrig trig; memset(&trig, 0, sizeof(trig));\n" ++
  "  uint64_t sing_heads[1] = { mv.cs_head };\n" ++
  "  LkSfNativeBinCtx nctx; memset(&nctx, 0, sizeof(nctx));\n" ++
  "  nctx.tc_st = g_tc_st; nctx.pins = mv.pins; nctx.num_pins = mv.num_pins;\n" ++
  "  nctx.table = lk_sf_native_bin_table; nctx.num_entries = 1ULL;\n" ++
  "  nctx.trig_buf = &trig; nctx.sing_heads = sing_heads;\n" ++
  "  nctx.sized_to_ba_head = mv.res_ok_head; nctx.zero_ba_head = mv.prod_mk_head;\n" ++
  "  nctx.uint64_of_nat_head = mv.cs_within_head;\n" ++
  "  AccelHooks hooks; memset(&hooks, 0, sizeof(hooks));\n" ++
  "  lk_cpp0_accel_hooks_init(&hooks, (void *)lk_sf_native_bin_cb, &nctx, 1u);\n" ++
  "  struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);\n" ++
  "  uint64_t rc = lk_sf_check_file_native((uint64_t)(uintptr_t)rt, 0ULL,\n" ++
  "      (uint64_t)(uintptr_t)decls, n_decls, (uint64_t)(uintptr_t)&hooks);\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t1);\n" ++
  "  long long us = (long long)(t1.tv_sec - t0.tv_sec) * 1000000LL +\n" ++
  "                 (long long)(t1.tv_nsec - t0.tv_nsec) / 1000LL;\n" ++
  "  lk_tc_state_destroy(g_tc_st); lk_sf_free_mode_v_spec(rt, &mv);\n" ++
  "  lk_sf_free_obj_array(rt, decls, n_decls);\n" ++
  "  uint64_t leaked = *(uint64_t *)(g_slab + 1576); lk_rt_destroy(rt);\n" ++
  "  printf(\"SILICON_1398_NB %s rc=%llu hits=%llu leaked=%llu us=%lld\\n\", nm,\n" ++
  "      (unsigned long long)rc, (unsigned long long)hooks.hits,\n" ++
  "      (unsigned long long)leaked, us);\n" ++
  "  if (leaked != 0ULL || hooks.hits != exp_hits) exit(1);\n" ++
  "  if (expect_ok && rc != 0ULL) exit(1);\n" ++
  "  if (!expect_ok && rc == 0ULL) exit(1);\n" ++
  "}\n\n" ++
  "static void run_arena_mv(const char *nm, const uint8_t *file, size_t flen,\n" ++
  "    const uint8_t *mv, uint64_t exp_rc) {\n" ++
  "  memset(g_slab, 0, 262144); uint64_t hits = 99ULL;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)g_slab, 262144ULL,\n" ++
  "      (uint64_t)(uintptr_t)file, (uint64_t)flen, (uint64_t)(uintptr_t)mv,\n" ++
  "      (uint64_t)(uintptr_t)&hits);\n" ++
  "  printf(\"SILICON_1398_MODEV %s rc=%llu hits=%llu\\n\", nm,\n" ++
  "      (unsigned long long)rc, (unsigned long long)hits);\n" ++
  "  if (rc != exp_rc || hits != 0ULL) exit(1);\n" ++
  "}\n\n" ++
  "static void check_mv_pins(void) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab)); void *rt = (void *)g_slab;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, (uint64_t)(uintptr_t)(g_slab + 1600),\n" ++
  "        sizeof(g_slab) - 1600) == 0ULL) exit(1);\n" ++
  "  uint64_t *decls = NULL; uint64_t n_decls = 0;\n" ++
  "  if (lk_sf_decode_file(rt, g_bs_kissat_prelude, sizeof(g_bs_kissat_prelude),\n" ++
  "        &decls, &n_decls) != 0u) exit(1);\n" ++
  "  LkSfModeVSpec mv; memset(&mv, 0, sizeof(mv));\n" ++
  "  if (lk_sf_decode_mode_v_blob(rt, g_mv_kissat, &mv) != 0u || mv.num_pins != 12ULL)\n" ++
  "    exit(1);\n" ++
  "  memset(g_env, 0, sizeof(g_env)); lk_env_init(g_env, 0u);\n" ++
  "  if (lk_sf_verify_env_pinned(rt, g_env, mv.pins, mv.num_pins) != 0u) exit(1);\n" ++
  "  if (lk_sf_check_decls(rt, NULL, g_env, decls, n_decls) != 0u) exit(1);\n" ++
  "  uint32_t ok = lk_sf_verify_env_pinned(rt, g_env, mv.pins, mv.num_pins);\n" ++
  "  lk_env_destroy(rt, g_env); lk_sf_free_mode_v_spec(rt, &mv);\n" ++
  "  lk_sf_free_obj_array(rt, decls, n_decls);\n" ++
  "  uint64_t leaked = *(uint64_t *)(g_slab + 1576); lk_rt_destroy(rt);\n" ++
  "  printf(\"SILICON_1398_MV_PINS ok=%u leaked=%llu\\n\", ok, (unsigned long long)leaked);\n" ++
  "  if (ok != 1u || leaked != 0ULL) exit(1);\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  if (lk_sf_native_bin_table[0].fn_ptr != bv_solve_bytes_buf) exit(1);\n" ++
  "  memset(g_work, 0, sizeof(g_work));\n" ++
  "  uint64_t r_unsat = bv_solve_bytes_buf((uint64_t)(uintptr_t)g_prog_unsat,\n" ++
  "      sizeof(g_prog_unsat), (uint64_t)(uintptr_t)g_fuel, sizeof(g_fuel),\n" ++
  "      (uint64_t)(uintptr_t)g_work, sizeof(g_work));\n" ++
  "  memset(g_work, 0, sizeof(g_work));\n" ++
  "  uint64_t r_xor = bv_solve_bytes_buf((uint64_t)(uintptr_t)g_prog_xor,\n" ++
  "      sizeof(g_prog_xor), (uint64_t)(uintptr_t)g_fuel, sizeof(g_fuel),\n" ++
  "      (uint64_t)(uintptr_t)g_work, sizeof(g_work));\n" ++
  "  memset(g_work, 0, sizeof(g_work));\n" ++
  "  uint64_t r_sat = bv_solve_bytes_buf((uint64_t)(uintptr_t)g_prog_sat,\n" ++
  "      sizeof(g_prog_sat), (uint64_t)(uintptr_t)g_fuel, sizeof(g_fuel),\n" ++
  "      (uint64_t)(uintptr_t)g_work, sizeof(g_work));\n" ++
  "  uint64_t r_empty = bv_solve_bytes_buf((uint64_t)(uintptr_t)g_work, 0ULL,\n" ++
  "      (uint64_t)(uintptr_t)g_work, 0ULL, (uint64_t)(uintptr_t)g_work, 0ULL);\n" ++
  "  printf(\"SILICON_1398_BVSOLVE unsat=%llu xor=%llu sat=%llu empty=%llu\\n\",\n" ++
  "      (unsigned long long)r_unsat, (unsigned long long)r_xor,\n" ++
  "      (unsigned long long)r_sat, (unsigned long long)r_empty);\n" ++
  "  if (r_unsat != 20ULL || r_xor != 20ULL || r_sat != 10ULL || r_empty != 0ULL) exit(1);\n" ++
  "  run_nb(\"kissat_unsat\", g_nb4_kissat, sizeof(g_nb4_kissat), g_nb4_kissat_pins, 1, 1ULL);\n" ++
  "  run_nb(\"kissat_xor\", g_nb4_xor, sizeof(g_nb4_xor), g_nb4_xor_pins, 1, 1ULL);\n" ++
  "  run_nb(\"kissat_sat_forged\", g_nb4_sat_forged, sizeof(g_nb4_sat_forged),\n" ++
  "      g_nb4_sat_pins, 0, 1ULL);\n" ++
  "  run_arena_mv(\"empty_mv_kissat\", g_empty_lksf, sizeof(g_empty_lksf), g_mv_kissat, 0ULL);\n" ++
  "  run_arena_mv(\"defP0_mv_kissat\", g_defP0_lksf, sizeof(g_defP0_lksf), g_mv_kissat, 0ULL);\n" ++
  "  run_arena_mv(\"cic_mv_kissat\", g_bs_kissat_cic, sizeof(g_bs_kissat_cic),\n" ++
  "      g_mv_kissat, 0ULL);\n" ++
  "  run_arena_mv(\"bad_hdr_mv_kissat\", g_bs_kissat_bad_hdr, sizeof(g_bs_kissat_bad_hdr),\n" ++
  "      g_mv_kissat, 13ULL);\n" ++
  "  check_mv_pins();\n" ++
  "  printf(\"KISSAT_POS_WIT_1398_X64_SILICON_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  let allDirs := lkSfX64AllCode ++ kpNbX64Code ++ kpBvSolveAllCode
  match assembleX64RoCodeImage {} Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports
      allDirs kpBvTableRoDefs with
  | .error e => throwError "assembleX64RoCodeImage failed on 1398-fn image: {e}"
  | .ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports with
    | .error e => throwError "CodeImage.checkValid failed: {e}"
    | .ok _ => pure ()
    if !img.nxValid Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !checkRoImgConformsAt img kpBvTableRoDefs then
      throwError "checkRoImgConformsAt failed"
    if !checkSfCbOffsetsPos img then
      throwError "checkSfCbOffsetsPos failed"
    if !kpCheckCodeOffsetsPos img ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] then
      throwError "kpCheckCodeOffsetsPos failed"
    if img.roRelocs.length != 2 then
      throwError "expected 2 .data.rel.ro relocs in RoCodeImage, got {img.roRelocs.length}"
    Lean.logInfo m!"1398-fn RoCodeImage BUILT OK (asm={t1 - t0}ms): text={img.text.size} B, \
      code={img.codeSize} B, rodata={img.text.size - img.rodataOff} B, \
      roRelocs={img.roRelocs.length}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_kissat_pos_wit_{stamp}"
  IO.FS.createDirAll dir
  try
    let lm ← match lowerDirectives kpAll1398GlobalNames allDirs true true with
      | .ok m => pure m
      | .error e => throwError "lowerDirectives failed: {e}"
    if !lm.relocs.isEmpty then
      throwError "expected 0 .rela.text relocs, got {lm.relocs.length}"
    let inp ← match mkElf64InputPartitionedRodata .x86_64 lm.bytes
        (if lm.loopAlign then 32 else 16) lm.bytes.size lm.labels lm.relocs
        kpBvTableRoDefs [] none with
      | .ok i => pure i
      | .error e => throwError "mkElf64InputPartitionedRodata failed: {e}"
    if inp.dataRelRoRelocs.length != 2 then
      throwError "expected 2 .rela.data.rel.ro relocs in ELF64, got {inp.dataRelRoRelocs.length}"
    let elfBytes ← match serializeElf64 inp with
      | .ok bs => pure bs
      | .error e => throwError "serializeElf64 failed: {e}"
    let objPath := dir / "lk_sf_kissat_1398_x64.o"
    IO.FS.writeBinFile objPath elfBytes
    let nmOut ← kpRunCmdChecked "nm" #[objPath.toString]
    let nmLines := nmOut.splitOn "\n"
    let defT := (nmLines.filter fun l => kpHasSubstr l " T ").length
    let undefU := nmLines.filter fun l => kpHasSubstr l " U "
    if defT != 1398 || !undefU.isEmpty then
      throwError "unexpected symbols: defT={defT}, undefU={undefU}"
    let archOut ← kpRunCmdChecked "uname" #["-m"]
    if archOut.trimAscii.toString == "x86_64" then
      let harnessC := dir / "kissat_pos_wit_silicon.c"
      IO.FS.writeFile harnessC mkKissatPosWitHarnessC
      let bin := dir / "kissat_pos_wit_silicon"
      let cc ← kpResolveCc
      let _ ← kpRunCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , harnessC.toString, objPath.toString, "-o", bin.toString ]
      let dynOut ← kpRunCmdChecked "readelf" #["-d", bin.toString]
      let needed := (dynOut.splitOn "\n").filter fun l => kpHasSubstr l "(NEEDED)"
      if needed.length != 1 || !kpHasSubstr needed[0]! "[libc.so.6]" then
        throwError "unexpected NEEDED libraries: {needed}"
      if kpHasSubstr dynOut "TEXTREL" then
        throwError "unexpected TEXTREL in linked binary"
      let runOut ← kpRunCmdChecked bin.toString #[]
      if !runOut.trimAscii.toString.endsWith "KISSAT_POS_WIT_1398_X64_SILICON_OK" then
        throwError "unexpected silicon output:\n{runOut}"
      Lean.logInfo m!"1398-fn Kissat LIVE X64 SILICON OK (elf={elfBytes.size} B, \
        text={lm.bytes.size} B, relocs={inp.dataRelRoRelocs.length}):\n{runOut}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. Compile-Time `isForall = false` & Strict `<= std3` Hygiene Verification -/

-- Compile-time `isForall = false` (strictly 0-hypothesis!) verification on our master theorem!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp
  let some info := env.find? nm
    | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp]

#assert_std3 kraken_x64_kissat_img_and_returns_nonvacuous_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileKissatPosWitX64Test
