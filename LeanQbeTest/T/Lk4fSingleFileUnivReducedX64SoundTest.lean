/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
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
# Reduced-Assumption Universal AMD64 SingleFile + Kissat & 6-Binary Soundness
(`kraken_x64_leankernel_kissat_sound_reduced` & `kraken_x64_leankernel_multibin_sound_reduced`)

Strictly X64-isolated additive leaf theorem suite (`checkEnvNoArm`, `0` `public import`, `<= std3`,
`#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0`
`maxHeartbeats`) for Wave-E Track `SF-E2a`:

Directly instantiates ALL canonical Pass-1/Pass-2 semantic environments (`sfCanonΓplain`,
`sfNativeBinPlainΓ`, `sfCanonΓWithNb`) and discharges **`hwp`**, **`hwpNb`**, **`hnbExtAgree`**,
**`hStD`**, **`hDeclOut`**, **`hStep`**, **`hDriver`**, **`CodeSpec.Conforms`**, **`hKmF`**, and
**`hEnvWf3a`** cleanly from merged `SF-3a` + `SF-3b` + `SF-C1` + `SF-C2` + `SF-D2` + `SF-4a`:

1. **`kraken_x64_leankernel_kissat_sound_reduced`** (`1,398`-fn Kissat x86-64 `RoCodeImage`):
   takes ONLY `hpolyBv` (being discharged by `SF-D1b`) + `(hTc, hPre)` (being discharged by `SF-E1`
   & `SF-E2b`) — ZERO `Γplain`/`Γnb`/`Γ`/`hwp`/`hwpNb`/`hnbExtAgree`/`hStD`/`hDriver`!
2. **`kraken_x64_leankernel_multibin_sound_reduced`** (`1,514`-fn 6-binary x86-64 `RoCodeImage`):
   same reduced `(hpoly, hTc, hPre)` contract instantiated concretely on `#[bs_kissat, mv_kissat]`
   alongside all 6 verified solver non-vacuity witnesses!
3. **`kraken_x64_leankernel_plain_reduced_and_nonvacuity`**:
   Plain-mode universal soundness on `lkSfX64Built img` taking ONLY `(hTc, hPre)` + concrete
   positive finite-`Mem 64` non-vacuity witnesses directly on real x86-64 `red_canonDeps` +
   `red_budgetApi` + `SF-4a` Pass-2 `L1b` `lk_tc_accel_dispatch` wiring!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileUnivReducedX64SoundTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileSoundCommon

/-! ## 1. Strict Arm64-Isolation Guard & Canonical x86-64 5-Stage + NativeBin Instantiations -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileUnivReducedX64SoundTest"

private theorem red_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem red_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem red_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem red_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem red_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [red_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem red_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of red_rtNames_eq red_tcSccNames_eq
      red_indNames_eq red_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem red_semPlain_postMono :
    ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (lkSfTcX64PlainSccCert.sem Γ₀) := fun _ =>
  linkedCertSccTables_sem_postMono lkSfTcX64PlainSccCert

private theorem red_sem_postMono :
    ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (lkSfTcX64SccCert.sem Γ₀) := fun _ =>
  linkedCertSccTables_sem_postMono lkSfTcX64SccCert

private theorem red_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem red_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq red_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert red_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of red_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of red_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem red_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of red_tcSccNames_eq hf

private theorem red_entry_mem_roExports : lkSfArenaEntrySym ∈ lkSfRoExports := by decide

private theorem red_entry_mem_adLayer :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbi sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbi, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem red_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

private theorem red_modeV_scratchWellFormed :
    (lkSfArenaAbiModeV sfSlabLen).scratchWellFormed = true :=
  lkSfArenaAbiModeV_scratchWellFormed sfSlabLen

private theorem red_nbDisjL1 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
  have hB : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfRtLiveFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hm; rw [red_rtNames_eq] at hm
  have h1 := List.all_eq_true.mp hB nm hnm
  rw [List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem red_nbDisjL2 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  have hB : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfTcSccFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hm
  rw [congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq, red_tcSccNames_eq] at hm
  have h1 := List.all_eq_true.mp hB nm hnm
  rw [List.contains_iff_mem.mpr hm] at h1; cases h1

private abbrev redΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

private abbrev redΓnb (bins : List VerifiedNativeBin) : RoState → Env :=
  fun ro => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) ro bins

private abbrev redΓwithNb (bins : List VerifiedNativeBin) : RoState → Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) bins

private theorem red_wpHypWithNb (bins : List VerifiedNativeBin) :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule redΓplain (redΓwithNb bins)
      (lkSfCoreVmCodeSpec redΓplain)
      (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec redΓplain (redΓnb bins))
      (lkSfIndCodeSpec (redΓwithNb bins))
      (lkSfAdCodeSpec redΓplain (redΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  let ok := sfCanonΓWithNb_ok red_canonDeps bins
  { hnoexPlain := ok.hnoexPlain
    hnoex := ok.hnoex
    hL1Plain := fun ro hc _ => ok.hL1Plain ro hc
    hL1bPlain := fun ro hc _ => ok.hL1bPlain ro hc
    hL2PlainRef := fun ro hc _ => ok.hL2PlainRef ro hc
    hSyncPlain := fun ro _ _ => ok.hSyncPlain ro
    hModeV := fun ro _ _ => ok.hModeV ro
    hL1 := fun ro hc _ => ok.hL1 ro hc
    hL1b := fun ro hc _ => ok.hL1b ro hc
    hL2Ref := fun ro hc _ => ok.hL2Ref ro hc
    hL3aPre := fun ro hc _ => ok.hL3aPre ro hc
    hL3aPost := fun ro hc _ => ok.hL3aPost ro hc
    hL3bPre := fun ro hc _ => ok.hL3bPre ro hc
    hL3bPost := fun ro hc _ => ok.hL3bPost ro hc
    hbody := fun hmem ro hc _ => ok.hbody hmem ro hc }

private theorem red_wpHypWithNb_multi :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule redΓplain (redΓwithNb multi6VerifiedBins)
      (lkSfCoreVmCodeSpec redΓplain)
      (Lk4fSingleFileMultiBinX64Emit.lkSfModeVAndNbCodeSpec redΓplain
        (redΓnb multi6VerifiedBins))
      (lkSfIndCodeSpec (redΓwithNb multi6VerifiedBins))
      (lkSfAdCodeSpec redΓplain (redΓwithNb multi6VerifiedBins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  red_wpHypWithNb multi6VerifiedBins

/-! ## 2. Reduced-Assumption `1,398`-Fn Kissat Mode-V AMD64 Soundness Theorem -/

/-- **Reduced-Assumption `1,398`-Fn Kissat Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_kissat_sound_reduced`, `<= std3`, real `Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,398`-fn Kissat x86-64 `RoCodeImage`**
(`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`), with **ZERO** `Γplain`, **ZERO** `Γnb`,
**ZERO** `Γ`, **ZERO** `hwp`, **ZERO** `hwpNb`, **ZERO** `hnbExtAgree`, **ZERO** `hStD`,
**ZERO** `hDeclOut`, **ZERO** `hStep`, **ZERO** `hDriver`, and **ZERO** `CodeSpec.Conforms` —
taking ONLY:
- `hpolyBv` (being discharged by `SF-D1b`),
- `hTc : SfSnapTcIndHyp` (being discharged by `SF-E1`), and
- `hPre : SfSnapModeVSafePre` (being discharged by `SF-E2b`)! -/
theorem kraken_x64_leankernel_kissat_sound_reduced
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        b0 b1 workCap rc)
    (hTc : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro)
    (hPre : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      SfSnapModeVSafePre lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ro) :
    -- 1. Universal Mode-V `∀ bs mv` real x86-64 `1,398`-fn `byteSemRoRel` spec & corollary:
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVWellSizedDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
    (∀ (bs mv : List UInt8) (obs : NativeObs),
      bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      sfMvBlobSelfBounded mv = true →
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
    (sfUnivModeVWellSizedDom #[bs_kissat, mv_kissat] = true ∧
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
  let bins := [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin]
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVWellSizedDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
      redΓplain (redΓnb bins) (redΓwithNb bins) (red_wpHypWithNb bins)
      (fun ro _ _ => sfNativeBinPlainΓ_wpNb ro bins red_nbDisjL1 red_nbDisjL2)
      (fun ro p hp => sfNativeBinPlainΓ_extAgree ro bins
        (Lk4fSingleFileNativeBinX64Emit.lkSfNbX64_hExtDisj p hp))
      hpolyBv
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
      lk_sf_check_arena_native.body red_entry_mem_adLayer_modeV
      red_modeV_scratchWellFormed sfUnivModeVWellSizedDom_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
        sfUnivModeV_reduced_hbodySpec_withNb red_canonDeps red_semPlain_postMono red_sem_postMono
          red_budgetApi red_tcSub_l2 bins ro (Env.le_refl _) red_rtNames_nodup
          (by decide) (by decide) (hTc ro hc hA) (hPre ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hCor : ∀ (bs mv : List UInt8) (obs : NativeObs),
      bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes →
      sfMvBlobSelfBounded mv = true →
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
              (.const stdFalseName [])) := fun bs mv obs hlen hmv hpol hret hrc0 =>
    RoCodeImage.post_of_returns hSpec (sfUnivModeVWellSizedDom_of_lens hlen hmv) hret hpol hrc0
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  refine ⟨hSpec, hCor, sfUnivModeVWellSizedDom_bs_mv_kissat, sfDecodeFilePure_bs_kissat.1,
    sfDecodeFilePure_bs_kissat.2.2, fun obs hpol hret hrc0 => ?_,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩
  obtain ⟨_, budSub', bud', oc', lkenv', env', _, hwf, htr, hal, hle, hcons⟩ :=
    hCor bs_kissat mv_kissat obs bs_kissat_mv_kissat_arena_fits sfMvBlobSelfBounded_mv_kissat
      hpol hret hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcons⟩

/-! ## 3. Reduced-Assumption `1,514`-Fn 6-Binary Mode-V AMD64 Soundness Theorem -/

/-- **Reduced-Assumption `1,514`-Fn 6-Binary Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_multibin_sound_reduced`, `<= std3`, real `Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,514`-fn 6-binary x86-64 `RoCodeImage`**
(`Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img`), taking ONLY `(hpoly, hTc, hPre)` — ZERO
`Γplain`/`Γnb`/`Γ`/`hwp`/`hwpNb`/`hnbExtAgree`/`hStD`/`hDriver`! -/
theorem kraken_x64_leankernel_multibin_sound_reduced
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img)
    (hpoly : Lk4fSingleFileMultiBinX64Emit.Multi6AlignedSlabIndepHyp)
    (hTc : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro)
    (hPre : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      SfSnapModeVSafePre lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ro) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVWellSizedDom lkSfArenaEntrySym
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
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVWellSizedDom lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileMultiBinX64Emit.lkSfMultiBinX64_spec_byteSemRoRel img hbuilt
      redΓplain (redΓnb multi6VerifiedBins) (redΓwithNb multi6VerifiedBins)
      red_wpHypWithNb_multi
      (fun ro _ _ => sfNativeBinPlainΓ_wpNb ro multi6VerifiedBins red_nbDisjL1 red_nbDisjL2)
      (fun ro p hp => sfNativeBinPlainΓ_extAgree ro multi6VerifiedBins
        (Lk4fSingleFileMultiBinX64Emit.lkSfNbX64_hExtDisj p hp))
      hpoly
      Lk4fSingleFileMultiBinX64Emit.lkSfArenaEntrySym_mem_lkSfMultiRoExports
      lk_sf_check_arena_native.body red_entry_mem_adLayer_modeV
      red_modeV_scratchWellFormed sfUnivModeVWellSizedDom_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
        sfUnivModeV_reduced_hbodySpec_withNb red_canonDeps red_semPlain_postMono red_sem_postMono
          red_budgetApi red_tcSub_l2 multi6VerifiedBins ro (Env.le_refl _) red_rtNames_nodup
          (by decide) (by decide) (hTc ro hc hA) (hPre ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  exact ⟨hSpec, fun obs hpol hret hrc0 =>
      RoCodeImage.post_of_returns hSpec sfUnivModeVWellSizedDom_bs_mv_kissat hret hpol hrc0,
    rfl, ⟨_, bvSolve_nonvacuous_empty.1⟩, ⟨_, cec_nonvacuous_empty.1⟩,
    ⟨_, cecFd_nonvacuous_empty.1⟩, ⟨_, arisca_nonvacuous_empty.1⟩,
    ⟨_, lrat_nonvacuous_empty.1⟩, ⟨_, order_nonvacuous_unaligned1.1⟩⟩

/-! ## 4. Reduced Plain Soundness & Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses -/

/-- **Reduced Plain Soundness & Positive Concrete Finite-`Mem 64` Non-Vacuity Suite
(`kraken_x64_leankernel_plain_reduced_and_nonvacuity`, `<= std3`):**
1. Plain-mode universal `∀ bs` `byteSemRoRel` soundness on `lkSfX64Built img` taking ONLY
   `(hTc, hPre)`,
2. Concrete finite-`Mem 64` Mode-V `sfCheckDeclHooksInSpec` precondition witness on
   `nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` (`0` extra hyps!),
3. Concrete finite-`Mem 64` `Func.wpRoInd` Mode-V execution directly in real x86-64 Pass-2
   `sfCanonΓWithNb` (`redΓwithNb multi6VerifiedBins`) on `nvModeVArenaMem nvEmptyLksfBytes
   nvValidLkmvBlob`,
4. Real compiled-C0 `SF-3a` + unconditional `sfKeepMetaOnFrame_ctxSt` + live ST-refcount/mpz
   witness, plus live `SF-4a` Pass-2 `L1b` `lk_tc_accel_dispatch` and local `lk_env_add_decl`! -/
theorem kraken_x64_leankernel_plain_reduced_and_nonvacuity
    (img : RoCodeImage) (hbuilt : lkSfX64Built img) (ro : RoState)
    {pCb pExec : BitVec 64} (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hTc : ∀ ro0, RoConformsAt lkSfAdLayerMod ro0 → LkSfCodeAddrsNonNull ro0 →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro0)
    (hPre : ∀ ro0, RoConformsAt lkSfAdLayerMod ro0 → LkSfCodeAddrsNonNull ro0 →
      SfSnapPlainSafePre lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro0) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) ∧
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec
      (sfCheckDeclHooksInSpec ro (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro))
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ())
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob)
      (fun _ m' => ∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro (redΓwithNb multi6VerifiedBins ro)
      (sfAdCodeSpec redΓplain (redΓwithNb multi6VerifiedBins) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ())
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob)
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) ∧
    (sfCanonΓ1bWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) multi6VerifiedBins ro).Has
      "lk_tc_accel_dispatch"
      (lkTcAccelDispatchSpec (sfModeVAndNbCodeSpec redΓplain (redΓnb multi6VerifiedBins) ro)) ∧
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro
        sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (sfEnvAddDeclLocalSpec (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro)) ∧
    AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv := by
  have hUnivSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    lkSfX64_spec_of_entries_modeV img hbuilt redΓplain
      (sfCanonΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true)
      (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV red_canonDeps)
      red_entry_mem_roExports lk_sf_check_arena_native.body red_entry_mem_adLayer
      (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfUnivPlainArenaDom_implies_arenaDom
      fun ro0 hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
        sfUnivPlain_reduced_hbodySpec red_canonDeps red_semPlain_postMono red_sem_postMono
          red_budgetApi red_tcSub_l2 true ro0 (Env.le_refl _) red_rtNames_nodup
          (by decide) (by decide) (hTc ro0 hc hA) (hPre ro0 hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  exact ⟨hUnivSpec,
    nv_sfCheckDeclHooksInSpec_modeV_empty_pre ro _ hCb hEx,
    (nv_sfCanonΓWithNb_modeV_concrete_mem red_canonDeps red_budgetApi red_tcSub_l2
      multi6VerifiedBins ro (Env.le_refl _) red_rtNames_nodup (by decide) (by decide) hCb hEx).2,
    sfCanonΓ1bWithNb_has_accel_dispatch ro multi6VerifiedBins (Env.le_refl _) red_rtNames_nodup,
    sf3bEnvAt_has_env_add_decl_local red_canonDeps red_semPlain_postMono red_sem_postMono true ro
      (Env.le_refl _) red_rtNames_nodup,
    sfRealC0AddDeclCoreExtEnv_compat⟩

/-! ## 5. Strict `<= std3` Axiom Hygiene Verification -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``kraken_x64_leankernel_kissat_sound_reduced
  , ``kraken_x64_leankernel_multibin_sound_reduced
  , ``kraken_x64_leankernel_plain_reduced_and_nonvacuity
  ]

#assert_std3 kraken_x64_leankernel_kissat_sound_reduced
#assert_std3 kraken_x64_leankernel_multibin_sound_reduced
#assert_std3 kraken_x64_leankernel_plain_reduced_and_nonvacuity

end LeanQbeTest.T.Lk4fSingleFileUnivReducedX64SoundTest
