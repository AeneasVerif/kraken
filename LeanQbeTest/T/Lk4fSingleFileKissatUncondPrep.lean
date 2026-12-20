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
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave-E6 Zero-Assumption x86-64 Kissat Capstone Pre-Builder
(`LeanQbeTest.T.Lk4fSingleFileKissatUncondPrep`)

Strictly X64-isolated leaf convergence harness (`checkEnvNoArm`, `0` `public import`, `<= std3`,
`100%` direct `#assert_std3`, `checkAllowedAxioms`, compile-time `isForall = false` guard, `0`
`sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0` `maxHeartbeats`, ZERO edits to
`Lk4fSingleFile{NativeBin,MultiBin}X64Emit.lean` or `Lk4fSingleFileUnivKissatX64SoundTest.lean`):

1. **Pre-Discharged `hpolyBv` & Canonical Pass-2 `WithNb` 5-Stage X64 Builders (`0` Hyps!):**
   - `prep_hpolyBv_zero_hyp`: discharges `hpolyBv` directly from `SF-D1b`'s
     `bvSolve_universal_alignedSlabIndep` (`0` hypotheses!) + `prep_hpolyBv_emit_of_binEq` bridging
     `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin` in 1 line once `SF-E2a` unifies/exposes
     it.
   - `prep_hwp_withNb`, `prep_hwpNb`, `prep_hnbExtAgree`: discharge ALL THREE Pass-1/Pass-2 WP
     wiring obligations (`hwp`, `hwpNb`, `hnbExtAgree`) of `lkSfNativeBinX64_spec_byteSemRoRel`
     directly via `sfCanonΓWithNb_ok`, `sfNativeBinPlainΓ_wpNb`, and `sfNativeBinPlainΓ_extAgree`!
   - `prep_nbX64_spec_of_emitBridge_and_stepSafe`: snaps `SF-E2a` (`LkSfNbEmitOpacityBridge`) +
     `SF-E6-LoopCastB7`/`SF-E6-TcSnap` (`hStep`) + `SF-E6-SafeSnap` (`hSafe`) straight through
     `SF-E5-ModeVSafe`'s `lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked` into
     `img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
     (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3)`.
   - `prep_sfUnivStepNativePostCastB_implies_univ` & `prep_wfStd3CastB7_to_castB8_bundle`:
     connect headroom-7 `WFStd3CastB7` (`SF-E6-LoopCastB7`) and step-indexed 19-rule CastB
     `sfUnivStepNativePostCastB` directly to `WFStd3CastB (fun k => k ≤ 8)` and
     `sfUnivNativePostCastB`!
2. **Minimal Non-Vacuous Convergence Bundle (`LkSfKissatUncondInputs`) & Final Target Theorem
   (`kraken_x64_leankernel_kissat_sound_uncond_of_inputs`):**
   - **Critical Non-Vacuity Hygiene:** `UnivPolicyEnforceWpAll.not_sfUnivStreamPolicyOk_bs_kissat`
     proves that legacy stateless `sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat` is
     uninhabited (`→ False`), whereas `UnivPolicyEnforceWpAll.sfUnivStepStreamPolicyOk_bs_kissat`
     ALREADY proves step-indexed `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat` with `0`
     hypotheses on `main`! Therefore `LkSfKissatUncondInputs` needs **NO** `hKissatPol` slot at
     all — ONLY:
     1. `hImgExist : ∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`
        (`SF-E6-RoImgExist`),
     2. `hDriverModeV_from_Tc7Safe`: Mode-V `byteSemRoRel` realization on
        `sfUnivModeVArenaDomChecked` (`SF-E2a` + `SF-E6-LoopCastB7` + `SF-E6-SafeSnap` +
        `SF-E6-TcSnap`, constructible directly via
        `LkSfKissatUncondInputs.of_emitBridge_and_stepSafe`!).
   - Delivers the complete zero-residual-assumption target statement:
     - `∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`,
     - **(1) Universal `∀ bs mv : List UInt8` Mode-V `byteSemRoRel` soundness**
       (`sfUnivStepNativePostCastB`, `sfUnivNativePostCastB`, and unpacked 19-rule `WFStd3CastB` +
       `TrEnvCastB` + `EnvFreshAligned` + `VEnv.empty.LE` + `False` consistency!),
     - **(2) Concrete `#[bs_kissat, mv_kissat]` Mode-V soundness with ZERO policy hypothesis on
       the corollary** (`sfUnivModeVArenaDomChecked`, `sfUnivModeVArenaDom`, `10` decls,
       `obs.rc = 0#64 → ... False consistency`, `bvSolveNativeCert ≤ 2048 B`,
       `kissatUnsatExpr.Unsat`, `¬ kissatSatExpr.Unsat`, `mv_kissat` `12` pins omitting
       `fakeNativeBinRc`!).
3. **Standalone Concrete `0`-Hypothesis (`isForall = false`) Static Facts Theorem
   (`kissat_x64_uncond_static_facts_zero_hyp`):**
   - Compile-time `#eval`-verified `isForall = false` bundle uniting `SF-D1b`'s `hpolyBv` /
     `multi5_universal_alignedSlabIndep`, `SF-E6-ModeVAccelBridge` (`#67`), `SF-E5-ModeVSafe`
     (`#68`), `UnivKissatPosWit` (`#61`), domain/policy/decode/cert/Kissat facts, and
     `Lk4fSingleFileNativeBinX64Emit` export/non-vacuity anchors!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatUncondPrep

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
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (SpecVEnv)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp (SfDeclPolicyOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (WFStd3CastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatPosWit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit
open LeanQbeTest.T.Lk4fSingleFileSoundCommon

/-! ## 1. Strict Arm64-Isolation Guard & Pre-Discharged `hpolyBv` / Policy / CastB7 Bridges -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatUncondPrep"

/-- **`0`-Hypothesis Pre-Discharge of `hpolyBv`** directly from `SF-D1b`'s
`bvSolve_universal_alignedSlabIndep` (`NativeBinMulti.bvSolveVerifiedBin`)! -/
theorem prep_hpolyBv_zero_hyp :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod
        bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  bvSolve_universal_alignedSlabIndep

/-- **1-Line `SF-E2a` Bridge for `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin`:**
discharges `lkSfNativeBinX64_spec_byteSemRoRel`'s `hpolyBv` immediately from `prep_hpolyBv_zero_hyp`
once `SF-E2a` exposes/unifies `Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin` with
`NativeBinMulti.bvSolveVerifiedBin`! -/
theorem prep_hpolyBv_emit_of_binEq
    (hBinEq : Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin = bvSolveVerifiedBin) :
    ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.unit.mod
        Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64,
        NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
          b0 b1 workCap rc := by
  rw [hBinEq]
  exact prep_hpolyBv_zero_hyp

private theorem prep_streamPolicyOn_of_all {CanonAxOk : LkAxiomVal → Prop} :
    ∀ (ds : List LkDecl) (budSub bud : VBudget)
      (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (env : SpecVEnv),
      (∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d) →
      SfStreamPolicyOnCastB CanonAxOk budSub bud oc lkenv env ds
  | [], _, _, _, _, _, _ => trivial
  | d :: rest, _, _, _, _, _, hall =>
    ⟨fun _ _ _ => hall d List.mem_cons_self _ _,
     fun budSub' bud' oc' lkenv' env' _ =>
       prep_streamPolicyOn_of_all rest budSub' bud' oc' lkenv' env'
         (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd'))⟩

/-- Legacy stateless `sfUnivStreamPolicyOk` implies step-indexed `sfUnivStepStreamPolicyOk`. -/
theorem prep_sfUnivStreamPolicyOk_implies_step {CanonAxOk : LkAxiomVal → Prop} {bs : List UInt8}
    (h : sfUnivStreamPolicyOk CanonAxOk bs) :
    sfUnivStepStreamPolicyOk CanonAxOk bs := fun ds hdec =>
  prep_streamPolicyOn_of_all ds VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
    {} LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty (h ds hdec)

/-- Non-vacuous step-indexed `sfUnivStepNativePostCastB` is strictly stronger than legacy
`sfUnivNativePostCastB`! -/
theorem prep_sfUnivStepNativePostCastB_implies_univ {CanonAxOk : LkAxiomVal → Prop}
    (ins : NativeInputs) (obs : NativeObs)
    (h : sfUnivStepNativePostCastB CanonAxOk ins obs) :
    sfUnivNativePostCastB CanonAxOk ins obs := by
  unfold sfUnivStepNativePostCastB at h
  unfold sfUnivNativePostCastB
  cases h0 : ins[0]? with
  | none => trivial
  | some bs =>
    rw [h0] at h
    exact fun hpol hrc0 => h (prep_sfUnivStreamPolicyOk_implies_step hpol) hrc0

/-- Headroom-7 `WFStd3CastB7` (`SF-E6-LoopCastB7`) lifts directly to full `Sort 0..8`
`WFStd3CastB (fun k => k ≤ 8)` AND `False` consistency (`<= std3`, `0` `OmegaInaccessible`). -/
theorem prep_wfStd3CastB7_to_castB8_bundle {budSub7 bud7 : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf7 : WFStd3CastB7 budSub7 bud7 env oc) :
    (∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env oc) ∧
    (env.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud7 env oc 0 (fun _ => 0) [] t
        (.const stdFalseName [])) :=
  ⟨wfStd3CastB7_to_wfStd3CastB8 hwf7, fun hFalse => wfStd3CastB7_consistent hwf7 hFalse⟩

/-! ## 2. Canonical Pass-2 `WithNb` 5-Stage X64 Wiring (`0` `hwp`/`hwpNb`/`hnbExtAgree` Hyps!) -/

private theorem prep_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem prep_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem prep_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem prep_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem prep_rtNames_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [prep_rtNames_eq]
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp lkSf_all5Stage_lit_nodup).1).1).1).1

private theorem prep_nbDisjL1 :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
  rw [prep_rtNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfRtLiveFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : lkSfRtLiveFnNamesLit.contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

private theorem prep_nbDisjL2Plain :
    ∀ nm ∈ lkSfNativeBinMod.fns.map Fn.name,
      nm ∉ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  rw [congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq, prep_tcSccNames_eq]
  have hchk : (lkSfNativeBinMod.fns.map Fn.name).all
      (fun nm => !lkSfTcSccFnNamesLit.contains nm) = true := by t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : lkSfTcSccFnNamesLit.contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

private theorem prep_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq
  hL2Names := congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq
  hAllNodup := by
    rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
    exact lkSf_all5Stage_names_nodup_of prep_rtNames_eq prep_tcSccNames_eq
      prep_indNames_eq prep_adNames_eq
  hSemPlainMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert
  hSemPlainXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert
  hSemMono := fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert
  hSemXMono := fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert

private theorem prep_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

private theorem prep_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq prep_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert prep_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of prep_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of prep_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

private theorem prep_tcSub_l2 :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfTcX64BudgetMod.toModule.fns := fun _ hf =>
  lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_mem_flatten_sccOrder_of prep_tcSccNames_eq hf

private theorem prep_entry_mem_adLayer_modeV :
    (⟨lkSfArenaEntrySym, nativeSig (lkSfArenaAbiModeV sfSlabLen).args.toList, [i64],
      lk_sf_check_arena_native.body⟩ : Fn) ∈ lkSfAdLayerMod.fns := by
  simp [lkSfArenaEntrySym, lkSfArenaAbiModeV, NativeAbi.ofArgs, nativeSig, lkSfAdLayerMod,
    lkSfAdLayer_fns, lkSfEntrySrc_fns, lk_sf_check_arena_native]

/-- Canonical Pass-1 `Γplain` for the x86-64 SingleFile stack. -/
def prepΓplain : RoState → Env :=
  sfCanonΓplain lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)

/-- Canonical Pass-1 `Γnb` for `lkSfNativeBinMod` parameterized by `bins`. -/
def prepΓnb (bins : List VerifiedNativeBin) : RoState → Env :=
  fun ro => sfNativeBinPlainΓ lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) ro bins

/-- Canonical Pass-2 `Γ` (`sfCanonΓWithNb`) dispatching BOTH `lk_sf_mode_v_cb` AND
`lk_sf_native_bin_cb`. -/
def prepΓwithNb (bins : List VerifiedNativeBin) : RoState → Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) bins

/-- **`0`-Hypothesis `LkSf5StageWpHypWithAddrs` Discharge** for `prepΓwithNb` via
`sfCanonΓWithNb_ok`! -/
theorem prep_hwp_withNb (bins : List VerifiedNativeBin) :
    LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule prepΓplain (prepΓwithNb bins)
      (lkSfCoreVmCodeSpec prepΓplain) (sfModeVAndNbCodeSpec prepΓplain (prepΓnb bins))
      (lkSfIndCodeSpec (prepΓwithNb bins)) (lkSfAdCodeSpec prepΓplain (prepΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  let ok := sfCanonΓWithNb_ok prep_canonDeps bins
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

/-- **`0`-Hypothesis `hwpNb` Discharge** for `prepΓnb bins` over `lkSfNativeBinMod.fns`! -/
theorem prep_hwpNb (bins : List VerifiedNativeBin) (ro : RoState) :
    ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, prepΓnb bins ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (prepΓnb bins ro) (lkSfNativeBinsCodeSpec ro bins) g.body xs m P E :=
  sfNativeBinPlainΓ_wpNb ro bins prep_nbDisjL1 prep_nbDisjL2Plain

/-- **`0`-Hypothesis `hnbExtAgree` Discharge** for `prepΓnb bins` vs `prepΓplain` on every
external symbol `g ∉ lkSfNativeBinMod.fns.map Fn.name`! -/
theorem prep_hnbExtAgree (bins : List VerifiedNativeBin) (ro : RoState) {g : Sym}
    {as bs : List Ty} (hnin : g ∉ lkSfNativeBinMod.fns.map Fn.name) :
    ∀ xs m Q X, prepΓnb bins ro g as bs xs m Q X → prepΓplain ro g as bs xs m Q X :=
  sfNativeBinPlainΓ_extAgree ro bins hnin

/-- **4-Field Module-Opacity Bridge for `Lk4fSingleFileNativeBinX64Emit` (`SF-E2a`):**
captures the ONLY 4 facts currently hidden behind non-`@[expose]` `public def`s in unmodified
`Lk4fSingleFileNativeBinX64Emit.lean` (`bvSolveVerifiedBin`, `lkSfModeVAndNbCodeSpec`,
`lkSfNbX64Ext0`, `LkSfNbCodeAddrsNonNull`). All 4 collapse to 1-line `rfl` / existing lemmas the
moment `SF-E2a` lands! -/
structure LkSfNbEmitOpacityBridge : Prop where
  hBinEq : Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin = bvSolveVerifiedBin
  hCsEq : ∀ Γp Γn ro,
    Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec Γp Γn ro =
      sfModeVAndNbCodeSpec Γp Γn ro
  hExtDisj : ∀ p ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Ext0,
    p.1.1 ∉ lkSfNativeBinMod.fns.map Fn.name
  hAddrsMv : ∀ ro, Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
    (∃ pCb : BitVec 64, ro.codeAddr "lk_sf_mode_v_cb" = some pCb) ∧
    (∃ pExec : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)

/-- **Clean 2-Slot Wave-E6 Per-`RoState` Convergence Slot (`LkSfKissatModeVStepSafeSlot`):**
packages ONLY the exact two Wave-E6 proof obligations consumed by `SF-E5-ModeVSafe` (`#68`)'s
`lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked`:
1. **`hStep` (`SF-E6-LoopCastB7` + `SF-E6-TcSnap`):** 19-rule CastB step-indexed declaration loop
   soundness (`SfLoopStepSoundCastBStep LkAxiomIsCanonStd3`),
2. **`hSafePlain` / `hSafeMv` (`SF-E6-SafeSnap`):** per-declaration total memory safety
   (`SfDeclStepTotalSafe` over `sfSafeEnvInv` + `sfSafeMvTcInv`). -/
structure LkSfKissatModeVStepSafeSlot (ro : RoState) : Type 1 where
  S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]
  S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]
  hInM : SpecMono S_declIn
  hOutM : SpecMono S_declOut
  hDeclOut :
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
      true ro sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks" S_declOut
  hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
    SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
      slabPtr 0#64 stRaw envRaw declsPtr hooks
  hSafePlainIn : ∀ (slabPtr : BitVec 64),
    SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
      slabPtr 0#64 sfPlainHookInv (fun _ => False)
  hSafePlainOut : ∀ (slabPtr : BitVec 64),
    SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
      slabPtr 0#64 sfPlainHookInv (fun _ => False)
  hSafeMvIn : ∀ (mv : List UInt8) (slabPtr pCb pExec blk rsl ev roH pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    ro.codeAddr "lk_sf_mode_v_cb" = some pCb →
    ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
    blk ≠ 0#64 → univDecodeModeVBlobPure mv = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec
        pes mvM)
      (fun q => q = blk ∨ q = pins)
  hSafeMvOut : ∀ (mv : List UInt8) (slabPtr pCb pExec blk rsl ev roH pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    ro.codeAddr "lk_sf_mode_v_cb" = some pCb →
    ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
    blk ≠ 0#64 → univDecodeModeVBlobPure mv = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec
        pes mvM)
      (fun q => q = blk ∨ q = pins)

/-- **End-to-End `1,398`-Fn X64 Mode-V `byteSemRoRel` Realization Wire:**
automatically discharges `hwp`, `hwpNb`, `hnbExtAgree`, `hpolyBv` (via `SF-D1b`!), AND
`SF-E2b`/`#68` total-safety invariant init/locality/null-file obligations, reducing `img.Spec ...`
strictly to `LkSfNbEmitOpacityBridge` (`SF-E2a`) + `LkSfKissatModeVStepSafeSlot` (`SF-E6-LoopCastB7`
+ `SF-E6-SafeSnap` + `SF-E6-TcSnap`)! -/
theorem prep_nbX64_spec_of_emitBridge_and_stepSafe
    (img : RoCodeImage) (hbuilt : Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hEmit : LkSfNbEmitOpacityBridge)
    (hSlot : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      LkSfKissatModeVStepSafeSlot ro) :
    img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
      (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3) := by
  let bins := [Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin]
  have hCsFun : Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec prepΓplain (prepΓnb bins) =
      sfModeVAndNbCodeSpec prepΓplain (prepΓnb bins) :=
    funext fun ro => hEmit.hCsEq prepΓplain (prepΓnb bins) ro
  have hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule prepΓplain (prepΓwithNb bins)
      (lkSfCoreVmCodeSpec prepΓplain)
      (Lk4fSingleFileNativeBinX64Emit.lkSfModeVAndNbCodeSpec prepΓplain (prepΓnb bins))
      (lkSfIndCodeSpec (prepΓwithNb bins))
      (lkSfAdCodeSpec prepΓplain (prepΓwithNb bins))
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) := by
    rw [hCsFun]; exact prep_hwp_withNb bins
  exact Lk4fSingleFileNativeBinX64Emit.lkSfNativeBinX64_spec_byteSemRoRel img hbuilt
    prepΓplain (prepΓnb bins) (prepΓwithNb bins) hwp
    (fun ro _ _ => prep_hwpNb bins ro)
    (fun ro p hp => prep_hnbExtAgree bins ro (hEmit.hExtDisj p hp))
    (prep_hpolyBv_emit_of_binEq hEmit.hBinEq)
    Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports
    lk_sf_check_arena_native.body prep_entry_mem_adLayer_modeV
    (lkSfArenaAbiModeV_scratchWellFormed sfSlabLen)
    sfUnivModeVArenaDomChecked_implies_arenaDom
    fun ro hc hA ins hdom inBufs scrBufs hin hscr hnwi _ m hm _ => by
      obtain ⟨⟨pCb, hCb⟩, ⟨pExec, hEx⟩⟩ := hEmit.hAddrsMv ro hA
      let sl := hSlot ro hc hA
      exact lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked
        prep_canonDeps prep_budgetApi prep_tcSub_l2 ro bins (Env.le_refl _) prep_rtNames_nodup
        (by decide) (by decide) sl.hInM sl.hOutM sl.hDeclOut hdom hin hscr hnwi
        (fun _ => hCb) (fun _ => hEx) hm sl.hStep
        (fun _ => sl.hSafePlainIn (scrBufs[0]!).1)
        (fun _ => sl.hSafePlainOut (scrBufs[0]!).1)
        (fun _ blk rsl ev roH pm cw cs pins np pes mvM hblk hdec h1 h256 hpins hlen =>
          sl.hSafeMvIn ins[1]! (scrBufs[0]!).1 pCb pExec blk rsl ev roH pm cw cs pins np pes mvM
            hCb hEx hblk hdec h1 h256 hpins hlen)
        (fun _ blk rsl ev roH pm cw cs pins np pes mvM hblk hdec h1 h256 hpins hlen =>
          sl.hSafeMvOut ins[1]! (scrBufs[0]!).1 pCb pExec blk rsl ev roH pm cw cs pins np pes mvM
            hCb hEx hblk hdec h1 h256 hpins hlen)

/-! ## 3. Minimal Non-Vacuous Convergence Bundle `LkSfKissatUncondInputs` & Target Capstone -/

/-- **Minimal Non-Vacuous Wave-E6 Convergence Bundle (`LkSfKissatUncondInputs`):**
takes ONLY the exact two remaining Wave-E6 convergence outputs needed to snap together the
zero-assumption `1,398`-fn x86-64 Kissat Mode-V capstone (`0` `hKissatPol` slot needed because
`UnivPolicyEnforceWpAll.sfUnivStepStreamPolicyOk_bs_kissat` is ALREADY proved with `0` hypotheses
on `main`, while legacy stateless `sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat` is provably
false via `not_sfUnivStreamPolicyOk_bs_kissat`!):
1. `hImgExist`: closed `1,398`-fn x86-64 `RoCodeImage` existence (`SF-E6-RoImgExist`),
2. `hDriverModeV_from_Tc7Safe`: Mode-V `byteSemRoRel` realization on `sfUnivModeVArenaDomChecked`
   (`SF-E2a` + `SF-E6-LoopCastB7` + `SF-E6-SafeSnap` + `SF-E6-TcSnap`, constructible in 1 call via
   `LkSfKissatUncondInputs.of_emitBridge_and_stepSafe`!). -/
structure LkSfKissatUncondInputs : Prop where
  hImgExist : ∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img
  hDriverModeV_from_Tc7Safe :
    ∀ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img →
      img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked lkSfArenaEntrySym
        (lkSfArenaAbiModeV sfSlabLen) (sfUnivStepNativePostCastB LkAxiomIsCanonStd3)

/-- Construct `LkSfKissatUncondInputs` directly from `hImgExist` (`SF-E6-RoImgExist`) +
`LkSfNbEmitOpacityBridge` (`SF-E2a`) + `LkSfKissatModeVStepSafeSlot` (`SF-E6-LoopCastB7` +
`SF-E6-SafeSnap` + `SF-E6-TcSnap`) with `hwp`, `hwpNb`, `hnbExtAgree`, `hpolyBv`, and `#68`
total-safety scaffolding all pre-discharged! -/
theorem LkSfKissatUncondInputs.of_emitBridge_and_stepSafe
    (hImgExist : ∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img)
    (hEmit : LkSfNbEmitOpacityBridge)
    (hSlot : ∀ ro, RoConformsAt Lk4fSingleFileNativeBinX64Emit.lkSfNbModWithBvSolve ro →
      Lk4fSingleFileNativeBinX64Emit.LkSfNbCodeAddrsNonNull ro →
      LkSfKissatModeVStepSafeSlot ro) :
    LkSfKissatUncondInputs where
  hImgExist := hImgExist
  hDriverModeV_from_Tc7Safe := fun img hbuilt =>
    prep_nbX64_spec_of_emitBridge_and_stepSafe img hbuilt hEmit hSlot

/-- **Complete Zero-Residual-Assumption Target Statement
(`kraken_x64_leankernel_kissat_sound_uncond_of_inputs`, `<= std3`):**
Given `inp : LkSfKissatUncondInputs`, delivers:
- Closed `1,398`-fn x86-64 Kissat `RoCodeImage` witness
  `∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img`,
- **(1) Universal `∀ bs mv : List UInt8` Mode-V `byteSemRoRel` Soundness** (both non-vacuous
  `sfUnivStepNativePostCastB` AND backward-compatible `sfUnivNativePostCastB`, plus unpacked
  `WFStd3CastB (≤ 8)` + `TrEnvCastB` + `EnvFreshAligned` + `VEnv.empty.LE` + 19-rule `False`
  consistency!),
- **(2) Concrete `#[bs_kissat, mv_kissat]` Mode-V Soundness with ZERO Policy Hypothesis on the
  Corollary** (`sfUnivModeVArenaDomChecked`, `sfUnivModeVArenaDom`, `sfDecodeFilePure bs_kissat =
  some bs_kissat_decls`, `10` decls, `∀ obs, img.Returns ... #[bs_kissat, mv_kissat] obs →
  obs.rc = 0#64 → ... False consistency`, `bvSolveNativeCert ≤ 2048 B`, `kissatUnsatExpr.Unsat`,
  `¬ kissatSatExpr.Unsat`, `mv_kissat` `12` pins omitting `fakeNativeBinRc`!). -/
theorem kraken_x64_leankernel_kissat_sound_uncond_of_inputs
    (inp : LkSfKissatUncondInputs) :
    ∃ img : RoCodeImage, Lk4fSingleFileNativeBinX64Emit.lkSfNbX64Built img ∧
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
  obtain ⟨img, hbuilt⟩ := inp.hImgExist
  have hSpecStep := inp.hDriverModeV_from_Tc7Safe img hbuilt
  have hSpecLegacy : img.Spec Amd64.Native.byteSemRoRel sfUnivModeVArenaDomChecked
      lkSfArenaEntrySym (lkSfArenaAbiModeV sfSlabLen)
      (sfUnivNativePostCastB LkAxiomIsCanonStd3) :=
    ⟨hSpecStep.1, Amd64.Native.byteSemRoRel.wp_mono
      (fun ins obs _ => prep_sfUnivStepNativePostCastB_implies_univ ins obs) hSpecStep.2⟩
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
  refine ⟨img, hbuilt, ⟨hSpecStep, hSpecLegacy, hCor⟩,
    sfUnivModeVArenaDomChecked_bs_mv_kissat, sfUnivModeVArenaDom_bs_mv_kissat,
    sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2,
    fun obs hret hrc0 => ?_,
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
    ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩
  obtain ⟨_, budSub', bud', oc', lkenv', env', _, hwf, htr, hal, hle, hcons⟩ :=
    RoCodeImage.post_of_returns hSpecStep sfUnivModeVArenaDomChecked_bs_mv_kissat hret
      sfUnivStepStreamPolicyOk_bs_kissat hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcons⟩

/-! ## 4. Standalone Concrete `0`-Hyp (`isForall = false`) Static Facts Capstone -/

/-- **Standalone `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) Static Facts
Theorem (`kissat_x64_uncond_static_facts_zero_hyp`, `<= std3`):**
Bundles ALL non-input static facts already proved unconditionally on `main`:
1. `SF-D1b`'s `bvSolve_universal_alignedSlabIndep` discharging `hpolyBv` (`0` hyps!) +
   `multi5_universal_alignedSlabIndep` (`5/6` unconditional) +
   `Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty` + export membership,
2. Concrete `#[bs_kissat, mv_kissat]` domain (`sfUnivModeVArenaDomChecked` & `sfUnivModeVArenaDom`),
   non-vacuous step-indexed policy (`sfUnivStepStreamPolicyOk_bs_kissat`), boolean policy check,
   sharpness obstruction (`¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat`), exact `10`-decl
   decoding, and `mv_kissat` (`12` pins omitting `fakeNativeBinRc`),
3. Real x86-64 `NativeBvSolve.bvSolveNativeCert.bound ≤ 2048 B`, `kissatUnsatExpr.Unsat`,
   `kissatXorSelfExpr.Unsat`, and `¬ kissatSatExpr.Unsat`,
4. Canonical Pass-2 `WithNb` 5-stage soundness (`Sf5StageCanonOk` + `hwpNb` + `hnbExtAgree` for
   `[NativeBinMulti.bvSolveVerifiedBin]`),
5. Live `SF-E6-ModeVAccelBridge` (`#67`) closed `725`-fn `sfMasterTcCbClosedEnv` soundness anchor
   + `SF-E5-ModeVSafe` (`#68`) concrete Kissat Mode-V `sfSafeEnvInv`/`sfSafeMvTcInv` arena
   anchor! -/
theorem kissat_x64_uncond_static_facts_zero_hyp :
    -- 1. `SF-D1b` `hpolyBv` & `multi5` pre-discharges + `1,398`-fn emit anchors:
    ((∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bvSolveVerifiedBin.unit.mod
          bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64,
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc) ∧
      (∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
      NativeBinAlignedSlabIndep Lk4fSingleFileNativeBinX64Emit.bvSolveVerifiedBin
        ByteArray.empty ByteArray.empty 0 0 ∧
      lkSfArenaEntrySym ∈ Lk4fSingleFileNativeBinX64Emit.lkSfNbRoExports) ∧
    -- 2. Concrete `#[bs_kissat, mv_kissat]` domain, non-vacuous step policy, decode, & pins:
    (sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      sfUnivModeVArenaDom #[bs_kissat, mv_kissat] = true ∧
      sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfCheckStreamPolicyBool bs_kissat = true ∧
      ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧ bs_kissat_decls.length = 10 ∧
      (∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
        blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
        blob.pins.length = 12 ∧
        blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true)) ∧
    -- 3. Real x86-64 `bvSolveNativeCert ≤ 2048 B` & Kissat BV ground truth:
    (NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
      BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
      BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧ kissatXorSelfExpr.Unsat ∧
      BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat) ∧
    -- 4. Canonical Pass-2 `WithNb` 5-stage `hwp`/`hwpNb`/`hnbExtAgree` (`0` hyps!):
    (Sf5StageCanonOk lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        prepΓplain (prepΓwithNb [bvSolveVerifiedBin])
        (sfCoreVmCodeSpec prepΓplain)
        (sfModeVAndNbCodeSpec prepΓplain (prepΓnb [bvSolveVerifiedBin]))
        (sfIndCodeSpec (prepΓwithNb [bvSolveVerifiedBin]))
        (sfAdCodeSpec prepΓplain (prepΓwithNb [bvSolveVerifiedBin]))
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ∧
      (∀ ro g, g ∈ lkSfNativeBinMod.fns → g.Wf ∧
        ∀ xs m P E,
          prepΓnb [bvSolveVerifiedBin] ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (prepΓnb [bvSolveVerifiedBin] ro)
            (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) g.body xs m P E) ∧
      (∀ ro g as bs, g ∉ lkSfNativeBinMod.fns.map Fn.name →
        ∀ xs m Q X,
          prepΓnb [bvSolveVerifiedBin] ro g as bs xs m Q X →
          prepΓplain ro g as bs xs m Q X)) ∧
    -- 5. Live `#67` (`ModeVAccelBridge`) + `#68` (`ModeVSafe`) zero-hyp convergence anchors:
    ((∀ nm as bs xs m Q X,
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
  obtain ⟨blob, hdecMv, _, hevMv, _, hlenMv, hnofakeMv⟩ := mv_kissat_decode_ok
  exact
    ⟨⟨prep_hpolyBv_zero_hyp,
      multi5_universal_alignedSlabIndep,
      Lk4fSingleFileNativeBinX64Emit.bvSolve_alignedSlabIndep_empty,
      Lk4fSingleFileNativeBinX64Emit.lkSfArenaEntrySym_mem_lkSfNbRoExports⟩,
     ⟨sfUnivModeVArenaDomChecked_bs_mv_kissat,
      sfUnivModeVArenaDom_bs_mv_kissat,
      sfUnivStepStreamPolicyOk_bs_kissat,
      sfCheckStreamPolicyBool_bs_kissat,
      not_sfUnivStreamPolicyOk_bs_kissat,
      sfDecodeFilePure_bs_kissat.1,
      sfDecodeFilePure_bs_kissat.2.2,
      ⟨blob, hdecMv, hevMv, hlenMv, hnofakeMv⟩⟩,
     ⟨NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
      kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
      kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat,
      kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩,
     ⟨sfCanonΓWithNb_ok prep_canonDeps [bvSolveVerifiedBin],
      fun ro g hg => prep_hwpNb [bvSolveVerifiedBin] ro g hg,
      fun ro _ _ _ hnin => prep_hnbExtAgree [bvSolveVerifiedBin] ro hnin⟩,
     ⟨sfStrict_modeV_accel_unfold_zero_hyp_witness.1,
      mvWit_kissat_modeV_arena_safeInv_zeroHyp.2.2.2.2.2.2.1⟩⟩

/-! ## 5. Compile-Time `isForall = false` & Strict `<= std3` Axiom Hygiene Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``kissat_x64_uncond_static_facts_zero_hyp
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``prep_hpolyBv_zero_hyp
  , ``prep_hpolyBv_emit_of_binEq
  , ``prep_sfUnivStreamPolicyOk_implies_step
  , ``prep_sfUnivStepNativePostCastB_implies_univ
  , ``prep_wfStd3CastB7_to_castB8_bundle
  , ``prep_hwp_withNb
  , ``prep_hwpNb
  , ``prep_hnbExtAgree
  , ``prep_nbX64_spec_of_emitBridge_and_stepSafe
  , ``LkSfKissatUncondInputs.of_emitBridge_and_stepSafe
  , ``kraken_x64_leankernel_kissat_sound_uncond_of_inputs
  , ``kissat_x64_uncond_static_facts_zero_hyp
  ]

#assert_std3 prep_hpolyBv_zero_hyp
#assert_std3 prep_hpolyBv_emit_of_binEq
#assert_std3 prep_sfUnivStreamPolicyOk_implies_step
#assert_std3 prep_sfUnivStepNativePostCastB_implies_univ
#assert_std3 prep_wfStd3CastB7_to_castB8_bundle
#assert_std3 prepΓplain
#assert_std3 prepΓnb
#assert_std3 prepΓwithNb
#assert_std3 prep_hwp_withNb
#assert_std3 prep_hwpNb
#assert_std3 prep_hnbExtAgree
#assert_std3 LkSfNbEmitOpacityBridge
#assert_std3 LkSfKissatModeVStepSafeSlot
#assert_std3 prep_nbX64_spec_of_emitBridge_and_stepSafe
#assert_std3 LkSfKissatUncondInputs
#assert_std3 LkSfKissatUncondInputs.of_emitBridge_and_stepSafe
#assert_std3 kraken_x64_leankernel_kissat_sound_uncond_of_inputs
#assert_std3 kissat_x64_uncond_static_facts_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileKissatUncondPrep
