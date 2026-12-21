/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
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
(`kraken_x64_leankernel_kissat_sound_reduced`, `kraken_x64_leankernel_multibin_sound_reduced`,
`kraken_x64_leankernel_plain_sound_reduced`, & `0`-Hyp `kraken_x64_leankernel_reduced_nonvacuity`)

Strictly X64-isolated additive leaf theorem suite (`checkEnvNoArm`, `0` `public import`, `<= std3`,
`#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0`
`maxHeartbeats`) for Wave-E Track `SF-E2a` (Round-3 populated-cache zone WPs + `SF-D1b` + `SF-E2b`
+ `SF-E2c`):

Directly instantiates ALL canonical Pass-1/Pass-2 semantic environments (`sfCanonΓplain`,
`sfNativeBinPlainΓ`, `sfCanonΓWithNb`), wires directly onto merged `SF-E2b`+`SF-E2c` total-safety
step-indexed drivers (`sfUnivStepNativePostCastB`, `sfUnivStepStreamPolicyOk`,
`sfUnivModeVArenaDomChecked`), populated-cache `LkIndHeapZoneFaithful`, general 12-ctor/8-ctor C0
WPs (`sfExprCheckStructuralGenSpec`, `sfEnvUpdateCleanSingleGenSpec`), AND `SF-D1b` universal slab
independence:

1. **`kraken_x64_leankernel_kissat_sound_reduced`** (`1,398`-fn Kissat x86-64 `RoCodeImage`):
   - **ZERO `hpolyBv`!** (discharged unconditionally by `bvSolve_universal_alignedSlabIndep`!)
   - **ZERO `hPre`, ZERO `filePtr ≠ 0`, ZERO policy/domain hyps on `#[bs_kissat, mv_kissat]`!**
   - Takes ONLY `(hTc, hSafe)` — single-step `SF-E1` + `SF-E2b` contracts!
2. **`kraken_x64_leankernel_multibin_sound_reduced`** (`1,514`-fn 6-binary x86-64 `RoCodeImage`):
   - Takes `hpoly : Lk4fSingleFileMultiBinX64Emit.Multi6AlignedSlabIndepHyp` plus `(hTc, hSafe)`
     (while `kraken_x64_leankernel_reduced_nonvacuity` additionally witnesses `SF-D1b`'s
     unconditional `multi5_universal_alignedSlabIndep` for `5/6` binaries and
     `multi6_universal_alignedSlabIndep_of_fdPairHyp` for `6/6` modulo `CecFdPairTailRelocHyp`),
   - **ZERO policy/domain hyps on concrete `#[bs_kissat, mv_kissat]`!**
3. **`kraken_x64_leankernel_plain_sound_reduced`** (`lkSfX64Built img`):
   - Plain-mode universal soundness taking ONLY `(hTc, hSafe)` over non-vacuous
     `sfUnivStepNativePostCastB`!
4. **`kraken_x64_leankernel_reduced_nonvacuity`** (**`0` hypotheses — `type.isForall == false`!**):
   - Standalone zero-assumption witness suite proving non-empty 3-decl (`axDecl` + non-`Sort 0/1`
     `defnDecl` + `thmDecl`) `sfCheckDeclHooksInSpec`, populated-cache `inductDecl` inhabitation,
     real Pass-2 `sfCanonΓWithNb` Mode-V concrete execution, `SF-4a` dispatch + local `add_decl`,
     general compiled-C0 `SF-3a` compat, concrete Kissat/BVProg/Lkmv checks, and all 6 native
     solver non-vacuity witnesses!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileUnivReducedX64SoundTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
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

private theorem red_bvSolveBin_eq :
    Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin =
      LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti.bvSolveVerifiedBin := rfl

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

/-! ## 2. Reduced-Assumption `1,398`-Fn Kissat Mode-V AMD64 Soundness (`0` Slab-Indep Hyps!) -/

/-- **Reduced-Assumption `1,398`-Fn Kissat Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_kissat_sound_reduced`, `<= std3`, real `Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,398`-fn Kissat x86-64 `RoCodeImage`**
(`Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`) with:
- **ZERO `hpolyBv`!** (eliminated unconditionally by `SF-D1b`'s
  `bvSolve_universal_alignedSlabIndep`!)
- **ZERO** `Γplain`/`Γnb`/`Γ`/`hwp`/`hwpNb`/`hnbExtAgree`/`hStD`/`hDriver`/`CodeSpec.Conforms`,
- **ZERO** whole-arena `hPre` / `filePtr ≠ 0` (`SF-E2b` total safety),
- **ZERO** policy or domain hypotheses on concrete `#[bs_kissat, mv_kissat]` (`SF-E2c` step-indexed
  `sfUnivStepStreamPolicyOk_bs_kissat` + `sfUnivModeVArenaDomChecked_bs_mv_kissat`!),
- Round-3 populated-cache `SfSnapTcIndHyp` (`SfTcStateOwnedZoneMem`, `LkIndHeapZoneFaithful`,
  ZERO `sfTcStateInitMem`, ZERO `ExtraLivePinSafe`, ZERO `SfDeclStepWfAt`, ZERO
  `c0MheapFreeCap64Spec`) & general 12-ctor/8-ctor C0 WPs,
taking ONLY `(hTc, hSafe)`! -/
theorem kraken_x64_leankernel_kissat_sound_reduced
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hTc : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro)
    (hSafe : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      SfSnapModeVStepSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ro) :
    -- 1. Universal Mode-V `∀ bs mv` real x86-64 `1,398`-fn `byteSemRoRel` spec & step-policy cor:
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) ∧
    (∀ (bs mv : List UInt8) (obs : NativeObs),
      sfUnivModeVArenaDomChecked #[bs, mv] = true →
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
              (.const stdFalseName []))) ∧
    -- 2. Concrete Mode-V `#[bs_kissat, mv_kissat]` corollary (`0` domain hyps, `0` policy hyps!):
    (∀ obs : NativeObs,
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
              (.const stdFalseName []))) := by
  let bins := [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin]
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
      redΓplain (redΓnb bins) (redΓwithNb bins) (red_wpHypWithNb bins)
      (fun ro _ _ => sfNativeBinPlainΓ_wpNb ro bins red_nbDisjL1 red_nbDisjL2)
      (fun ro p hp => sfNativeBinPlainΓ_extAgree ro bins
        (Lk4fSingleFileNativeBinX64Emit.lkSfNbX64_hExtDisj p hp))
      (fun b0 b1 workCap hwp =>
        red_bvSolveBin_eq ▸ bvSolve_universal_alignedSlabIndep b0 b1 workCap
          (red_bvSolveBin_eq ▸ hwp))
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
      lk_sf_check_arena_native.body red_entry_mem_adLayer_modeV
      red_modeV_scratchWellFormed sfUnivModeVArenaDomChecked_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
        sfUnivModeV_reduced_hbodySpec_withNb red_canonDeps red_semPlain_postMono red_sem_postMono
          red_budgetApi red_tcSub_l2 bins ro (Env.le_refl _) red_rtNames_nodup
          (by decide) (by decide) (hTc ro hc hA) (hSafe ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hCor : ∀ (bs mv : List UInt8) (obs : NativeObs),
      sfUnivModeVArenaDomChecked #[bs, mv] = true →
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
              (.const stdFalseName [])) := fun bs mv obs hdom hpol hret hrc0 =>
    RoCodeImage.post_of_returns hSpec hdom hret hpol hrc0
  exact ⟨hSpec, hCor, fun obs hret hrc0 =>
    hCor bs_kissat mv_kissat obs sfUnivModeVArenaDomChecked_bs_mv_kissat
      sfUnivStepStreamPolicyOk_bs_kissat hret hrc0⟩

/-! ## 3. Reduced-Assumption `1,514`-Fn 6-Binary Mode-V AMD64 Soundness (`5/6` Slab-Indep Free!) -/

/-- **Reduced-Assumption `1,514`-Fn 6-Binary Mode-V AMD64 Soundness Theorem
(`kraken_x64_leankernel_multibin_sound_reduced`, `<= std3`, real `Amd64.Native.byteSemRoRel`):**
Directly targets the REAL **`1,514`-fn 6-binary x86-64 `RoCodeImage`**
(`Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img`, kept 100% untouched!), discharging ALL
policy/domain hyps on concrete `#[bs_kissat, mv_kissat]` via `SF-E2c` (`sfUnivStepStreamPolicyOk` +
`sfUnivModeVArenaDomChecked`), wiring onto Round-3 `SF-E2b` total safety (`SfSnapModeVStepSafeHyp`)
and populated-cache `LkIndHeapZoneFaithful` (`SfSnapTcIndHyp`) — while
`kraken_x64_leankernel_reduced_nonvacuity`
additionally witnesses `SF-D1b`'s unconditional `multi5_universal_alignedSlabIndep` (`5/6` binaries)
and `multi6_universal_alignedSlabIndep_of_fdPairHyp` (`6/6` modulo `CecFdPairTailRelocHyp`)! -/
theorem kraken_x64_leankernel_multibin_sound_reduced
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileMultiBinX64Emit.lkSfMultiX64Built img)
    (hpoly : Lk4fSingleFileMultiBinX64Emit.Multi6AlignedSlabIndepHyp)
    (hTc : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro)
    (hSafe : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro →
      Lk4fSingleFileMultiBinX64Emit.LkSfMultiCodeAddrsNonNull ro →
      SfSnapModeVStepSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ro) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) ∧
    (∀ obs : NativeObs,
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
              (.const stdFalseName []))) := by
  have hSpec : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) :=
    Lk4fSingleFileMultiBinX64Emit.lkSfMultiBinX64_spec_byteSemRoRel img hbuilt
      redΓplain (redΓnb multi6VerifiedBins) (redΓwithNb multi6VerifiedBins)
      red_wpHypWithNb_multi
      (fun ro _ _ => sfNativeBinPlainΓ_wpNb ro multi6VerifiedBins red_nbDisjL1 red_nbDisjL2)
      (fun ro p hp => sfNativeBinPlainΓ_extAgree ro multi6VerifiedBins
        (Lk4fSingleFileMultiBinX64Emit.lkSfNbX64_hExtDisj p hp))
      hpoly
      Lk4fSingleFileMultiBinX64Emit.lkSfArenaEntrySym_mem_lkSfMultiRoExports
      lk_sf_check_arena_native.body red_entry_mem_adLayer_modeV
      red_modeV_scratchWellFormed sfUnivModeVArenaDomChecked_implies_arenaDom
      fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
        sfUnivModeV_reduced_hbodySpec_withNb red_canonDeps red_semPlain_postMono red_sem_postMono
          red_budgetApi red_tcSub_l2 multi6VerifiedBins ro (Env.le_refl _) red_rtNames_nodup
          (by decide) (by decide) (hTc ro hc hA) (hSafe ro hc hA)
          ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  exact ⟨hSpec, fun obs hret hrc0 =>
    RoCodeImage.post_of_returns hSpec sfUnivModeVArenaDomChecked_bs_mv_kissat hret
      sfUnivStepStreamPolicyOk_bs_kissat hrc0⟩

/-! ## 4. Reduced-Assumption Plain AMD64 Soundness Theorem -/

/-- **Reduced-Assumption Plain AMD64 Soundness Theorem
(`kraken_x64_leankernel_plain_sound_reduced`, `<= std3`, real `Amd64.Native.byteSemRoRel`):**
Plain-mode universal `∀ bs` soundness on `lkSfX64Built img` over non-vacuous step-indexed
`sfUnivStepNativePostCastB`, null-file-safe `SF-E2b` total safety, populated-cache
`LkIndHeapZoneFaithful`, and general C0 WPs — taking ONLY `(hTc, hSafe)`! -/
theorem kraken_x64_leankernel_plain_sound_reduced
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (hTc : ∀ ro0, RoConformsAt lkSfAdLayerMod ro0 → LkSfCodeAddrsNonNull ro0 →
      SfSnapTcIndHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro0)
    (hSafe : ∀ ro0, RoConformsAt lkSfAdLayerMod ro0 → LkSfCodeAddrsNonNull ro0 →
      SfSnapPlainStepSafeHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true ro0) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivPlainArenaDom lkSfArenaEntrySym
      (lkSfArenaAbi sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) :=
  lkSfX64_spec_of_entries_modeV img hbuilt redΓplain
    (sfCanonΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true)
    (lkSf5StageWpHypWithAddrs_of_canonDeps_modeV red_canonDeps)
    red_entry_mem_roExports lk_sf_check_arena_native.body red_entry_mem_adLayer
    (lkSfArenaAbi_scratchWellFormed sfSlabLen) sfUnivPlainArenaDom_implies_arenaDom
    fun ro0 hc hA ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _ =>
      sfUnivPlain_reduced_hbodySpec red_canonDeps red_semPlain_postMono red_sem_postMono
        red_budgetApi red_tcSub_l2 true ro0 (Env.le_refl _) red_rtNames_nodup
        (by decide) (by decide) (hTc ro0 hc hA) (hSafe ro0 hc hA)
        ins hdom inBufs scrBufs hin hscr hnwi hnws m hm

/-! ## 5. Standalone `0`-Hypothesis Concrete Non-Vacuity Theorem (`[P1-2]`, `isForall == false`!) -/

/-- **Standalone `0`-Hypothesis Concrete Non-Vacuity Suite
(`kraken_x64_leankernel_reduced_nonvacuity`, `<= std3`, `type.isForall == false`):**
Takes **ZERO** hypotheses (`0` `hTc`/`hSafe`/`hPre`/`hpoly`/`hfd`/`img`/`ro`!), proving
unconditionally:
1. Non-empty 3-declaration stream (`axDecl` + non-`Sort 0/1` `defnDecl` (`forallE`/`lam`/`bvar`/
   `const`) + `thmDecl` (`app`/`const`)) `lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi)`
   witness traversing general `sfExprCheckStructuralGenSpec` and `sfEnvUpdateCleanSingleGenSpec`,
2. Real `LkIndHeapZoneFaithful` + Round-3 `sfCheckDeclHooksInSpec` `.inductDecl` witness (`[P0-2]`),
3. Concrete finite-`Mem 64` `Func.wpRoInd` Mode-V execution directly in real x86-64 Pass-2
   `redΓwithNb multi6VerifiedBins witRo` on `nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob`,
4. Live `SF-4a` Pass-2 `L1b` `lk_tc_accel_dispatch`, local `lk_env_add_decl`, general compiled-C0
   `AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnvGen`, `sfUnivModeVArenaDomChecked_bs_mv_kissat`,
   and `sfUnivStepStreamPolicyOk_bs_kissat`,
5. Concrete Kissat/BVProg/Lkmv checks AND all `6` verified native solver `NativeBinAlignedSlabIndep`
   non-vacuity witnesses! -/
theorem kraken_x64_leankernel_reduced_nonvacuity :
    -- 1. Non-empty 3-decl (`axDecl`, non-`Sort 0/1` `defnDecl`, `thmDecl`) hooks witness:
    (∃ (m0 : Mem 64) (H0 : LkHeapMap),
      witStream3.length = 3 ∧
      witStream3 = [witDeclAx, witDeclDef, witDeclThm] ∧
      witExForall ≠ .sort .zero ∧ witExForall ≠ .sort (.succ .zero) ∧
      witExLam ≠ .sort .zero ∧ witExLam ≠ .sort (.succ .zero) ∧
      SfDeclsLiveIn [witSlot 1, witSlot 2, witSlot 3] witStream3 H0 ∧
      lkSfDeclLoopSpec (sfCheckDeclHooksInSpec witRo witPsi) witRt 0#64 witSt witDeclsPtr 0#64
        0 [witSlot 1, witSlot 2, witSlot 3] m0
        (fun (rc, ()) m' =>
          rc = 0#32 →
            ∃ (H' : LkHeapMap) (es ver : BitVec 64) (slots : List LkEnvSlot) (Rf : Mem 64 → Prop),
              LkHeapLe H0 H' ∧ slots.length = 16 ∧ lkEnvCountUsed slots = 3 ∧
              (LkLiveHeapInvCore witRt H' ⋆
               lkEnvFullMem (witSlot 0) es 16#64 3#64 0#64 0#32 0#32 ver 0#64 0#64 ⋆
               lkEnvSlots es slots ⋆ Rf) m')) ∧
    -- 2. Real `LkIndHeapZoneFaithful` + `.inductDecl` Round-3 `sfCheckDeclHooksInSpec`:
    (∃ (m0 : Mem 64) (H0 : LkHeapMap),
      LiveDeclIn H0 (witSlot 4) witDeclInd ∧
      sfCheckDeclHooksInSpec witRo witPsi (witRt, 0#64, witSt, witSlot 4, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' => rc = 0#32 → ∃ Rf : Mem 64 → Prop,
          (LkLiveHeapInvCore witRt H0 ⋆ lkEnvLiveMem H0 (witSlot 0) {} ⋆ Rf) m')
        (fun _ _ _ _ => False)) ∧
    -- 3. Concrete finite-`Mem 64` Pass-2 `redΓwithNb multi6VerifiedBins witRo` Mode-V execution:
    Func.wpRoInd witRo (redΓwithNb multi6VerifiedBins witRo)
      (sfAdCodeSpec redΓplain (redΓwithNb multi6VerifiedBins) witRo)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ())
      (nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob)
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) ∧
    -- 4. Pass-2 `L1b` accel dispatch, local `add_decl`, general C0 `SF-3a`, Kissat dom & policy:
    (sfCanonΓ1bWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) multi6VerifiedBins witRo).Has
      "lk_tc_accel_dispatch"
      (lkTcAccelDispatchSpec (sfModeVAndNbCodeSpec redΓplain (redΓnb multi6VerifiedBins) witRo)) ∧
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true witRo
        sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (sfEnvAddDeclLocalSpec (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true witRo)) ∧
    AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnvGen ∧
    sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
    -- 5. Concrete Kissat/BVProg/Lkmv & all 6 verified solver non-vacuity witnesses:
    (sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
      NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
      BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
      BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.pins.length = 12 ∧
        blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true) ∧
      multi6VerifiedBins.length = 6 ∧
      (∃ rc, NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep cecVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep cecFdVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep ariscaVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep lratVerifiedBin ByteArray.empty ByteArray.empty 0 rc) ∧
      (∃ rc, NativeBinAlignedSlabIndep orderVerifiedBin (ByteArray.mk #[0])
        ByteArray.empty 0 rc)) ∧
    -- 6. Unconditional `SF-D1b` `5/6` slab-independence + `6/6` modulo `CecFdPairTailRelocHyp`:
    (∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
    (CecFdPairTailRelocHyp → ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) := by
  have hCb : witRo.codeAddr "lk_sf_mode_v_cb" = some witMvCb := rfl
  have hEx : witRo.codeAddr "lk_sf_corevm_exec_cb" = some witExCb := rfl
  have hStr := nv_sfCheckDeclHooksInSpec_stream3_nonempty
  obtain ⟨m0, H0, h1, h2, h3, h4, h5, h6, h7, _, h8⟩ := hStr
  obtain ⟨_, mInd, HInd, hIndL, hIndS⟩ := nv_inductDecl_freeing_inhabited
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  have hMvRun := (nv_sfCanonΓWithNb_modeV_concrete_mem red_canonDeps red_budgetApi red_tcSub_l2
    multi6VerifiedBins witRo (Env.le_refl _) red_rtNames_nodup (by decide) (by decide) hCb hEx).2
  have hAcc := sfCanonΓ1bWithNb_has_accel_dispatch (L2PlainMod := lkSfTcX64PlainBudgetMod.toModule)
    (semL2Plain := fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) witRo multi6VerifiedBins (Env.le_refl _)
    red_rtNames_nodup
  have hAd := sf3bEnvAt_has_env_add_decl_local red_canonDeps red_semPlain_postMono red_sem_postMono
    true witRo (Env.le_refl _) red_rtNames_nodup
  exact ⟨⟨m0, H0, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    ⟨mInd, HInd, hIndL, hIndS⟩, hMvRun, hAcc, hAd,
    sfRealC0AddDeclCoreExtEnvGen_compat,
    sfUnivModeVArenaDomChecked_bs_mv_kissat,
    sfUnivStepStreamPolicyOk_bs_kissat,
    ⟨sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2,
     NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
     kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
     kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
     ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩,
     rfl, ⟨_, bvSolve_nonvacuous_empty.1⟩, ⟨_, cec_nonvacuous_empty.1⟩,
     ⟨_, cecFd_nonvacuous_empty.1⟩, ⟨_, arisca_nonvacuous_empty.1⟩,
     ⟨_, lrat_nonvacuous_empty.1⟩, ⟨_, order_nonvacuous_unaligned1.1⟩⟩,
    multi5_universal_alignedSlabIndep,
    multi6_universal_alignedSlabIndep_of_fdPairHyp⟩

/-! ## 5b. Downstream `LkSfX64EmitLeaf` Unfolding & Equality Verification (`0` `import all`) -/

private theorem emitLeaf_lkSfNbRoExports_rfl :
    Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports =
      lkSfRoExports ++ ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] := rfl

private theorem emitLeaf_bvSolveTableRoDefs_rfl :
    Lk4fSingleFileNativeBinX64Emit.bvSolveTableRoDefs =
      [ RodataDef.ofBytes "lk_sf_nb_trig_bv_solve"
          "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf".toUTF8
          (align := 1) (isGlobal := false)
      , { name := "lk_sf_native_bin_table", align := 8
          items :=
            [ .roPtr "lk_sf_nb_trig_bv_solve" 0
            , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64
                "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf".utf8ByteSize)).toArray)
            , .fnPtr "bv_solve_bytes_buf"
            , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 262144)).toArray)
            , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 0)).toArray) ]
          isGlobal := true } ] := rfl

private theorem emitLeaf_checkCodeOffsetsPos_rfl (img : RoCodeImage) (syms : List Sym) :
    Lk4fSingleFileNativeBinX64Emit.checkCodeOffsetsPos img syms =
      (decide (img.codeSize ≤ img.text.size) &&
       syms.all fun s =>
         match img.entry? s with
         | some off => decide (0 < off ∧ off < img.codeSize)
         | none => false) := rfl

private theorem emitLeaf_lkSfNbAllX64Code_rfl :
    Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code =
      lkSfX64AllCode ++ Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code ++
        Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode := rfl

private theorem emitLeaf_lkSfNbX64Code_unfold_and_direct :
    Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code =
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Raw.1 ∧
    compileModuleGenDirectAux Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ctx
      Lk4fSingleFileX64AdPlan.lkSfAdX64Targ.toIsa
      Lk4fSingleFileX64AdPlan.lkSfAdX64Targ.frame.raBytes
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0 [] 0 lkSfNativeBinMod.fns
      Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Hints =
      .ok (Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Code,
           Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Bounds) :=
  ⟨rfl, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64_direct_eq⟩

private theorem emitLeaf_bvSolveFlatCode_unfold_and_cert :
    Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode =
      [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
      , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
      , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
      , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
      , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
      , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
      , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
      , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
      , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
      , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
      , NativeBvSolve.ds52, NativeBvSolve.ds53 ].flatten ∧
    Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode = NativeBvSolve.bvSolveNativeCert.code :=
  ⟨rfl, Lk4fSingleFileNativeBinX64Emit.bvSolveFlatCode_eq_cert⟩

private theorem emitLeaf_lkSfNbX64Built_rfl (img : RoCodeImage) :
    Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img =
      (assembleX64RoCodeImage {} Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports
          Lk4fSingleFileNativeBinX64Emit.lkSfNbAllX64Code
          Lk4fSingleFileNativeBinX64Emit.bvSolveTableRoDefs = .ok img ∧
       img.toCodeImage.checkValid Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports =
          .ok img.toCodeImage ∧
       img.nxValid Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports = true ∧
       checkRoImgConformsAt img Lk4fSingleFileNativeBinX64Emit.bvSolveTableRoDefs = true ∧
       checkSfCbOffsetsPos img = true ∧
       Lk4fSingleFileNativeBinX64Emit.checkCodeOffsetsPos img
          ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] = true) := rfl

/-! ## 6. Strict `0`-Hyp (`isForall == false`) & `<= std3` Axiom Hygiene Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``kraken_x64_leankernel_reduced_nonvacuity
    | throwError "missing kraken_x64_leankernel_reduced_nonvacuity"
  if info.type.isForall then
    throwError "kraken_x64_leankernel_reduced_nonvacuity MUST have 0 hypotheses (isForall = false)"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``kraken_x64_leankernel_kissat_sound_reduced
  , ``kraken_x64_leankernel_multibin_sound_reduced
  , ``kraken_x64_leankernel_plain_sound_reduced
  , ``kraken_x64_leankernel_reduced_nonvacuity
  ]

#assert_std3 kraken_x64_leankernel_kissat_sound_reduced
#assert_std3 kraken_x64_leankernel_multibin_sound_reduced
#assert_std3 kraken_x64_leankernel_plain_sound_reduced
#assert_std3 kraken_x64_leankernel_reduced_nonvacuity

end LeanQbeTest.T.Lk4fSingleFileUnivReducedX64SoundTest
