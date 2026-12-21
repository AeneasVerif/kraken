/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireWitness
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
import LeanQbeTest.T.Lk4fSingleFileX64Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave-E6 x86-64 Mode-V Non-Inductive TC & Kissat-Hook Wiring
(`LeanQbeTest.T.Lk4fSingleFileModeVNonIndX64`)

Strictly X64-isolated leaf convergence test (`checkEnvNoArm`, `0` `public import` per `[M6]`
leaf-test hygiene, `set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `checkAllowedAxioms`, compile-time `isForall = false` guard, `0`
`sorry`, `0` custom axioms, `0` `maxHeartbeats`) instantiating `UnivModeVNonIndWire{Base,Top,
Witness}` directly on the REAL compiled x86-64 SingleFile modules (`lkSfRtLiveMod`,
`lkSfTcX64PlainBudgetMod.toModule`, `lkSfTcX64BudgetMod.toModule`, `lkSfTcX64PlainSccCert.sem`,
`lkSfTcX64SccCert.sem`):

1. **Real x86-64 `Sf5StageCanonDeps`, `SfL2BudgetApi`, & Concrete `(Γext, Ψ)` Discharge:**
   - `x64ModeV_canonDeps` & `x64ModeV_budgetApi`: exact `0`-hypothesis 5-stage dependencies and
     Layer-2 budget API on `lkSfTcX64PlainBudgetMod` / `lkSfTcX64BudgetMod`.
   - `x64ModeVNonIndPsi` & `x64ModeVRealCompiledPsi`: concrete x86-64 `CodeSpecEnv`s discharging
     `CodeSpecMono` (`hΨm`), `CodeSpecAll`, `sfCbOnlyRo_conforms` (`hcs` with `0` mocks),
     `sfModeVRealCompiledPsi_conforms_fold` (`609`-fn `sfAddDeclWpFold`), and `CodeSpecLe` from
     `sf3bAdCode` & `sf3bAdCodeWithNb`!
2. **Compiled `lk_env_add_decl` Soundness, `sf3b_has_uncondLeaf2DeclSpec`, & `MR 105` Pack:**
   - `x64ModeV_entry_to_body_fullRo`: full-`roS` compiled `lk_env_add_decl` entry-to-body soundness
     on literal `x64ModeVNonIndPsi roS` (its `lkSfCheckDeclHooksSpec` lift is exported as conjunct
     7 of `x64ModeV_nonInd_wire_bundle`).
   - `x64ModeV_nonInd_wire_bundle`: complete `0`-hypothesis bundle (discharging `hCoreVm`
     internally as an argument to `sfModeV_nonInd_wire_core_bundle`) exporting `hΨm`, `hcs`,
     `x64ModeVRealCompiledPsi` closure, `CodeSpecLe` embeddings, `ext3a`, `entry_to_body_fullRo`,
     `lkSfCheckDeclHooksSpec` lift, `sf3b_has_uncondLeaf2DeclSpec` (`MR 76 + 98 + 106`), `kmF`
     (`[(216#64, st)]`), `noQuot` (`bs_kissat_decls` & `kissat10MkDecls`), and
     `SfKissat10PrefixSemPackClean`.
   - `x64ModeV_withNb_allClosed_and_tcOps`: clean x86-64 Mode-V `WithNb` + `MR 67 + 82 + 89 + 90`
     transfer from `SfModeVNonIndWiringClean`.
3. **Direct x86-64 Obstructions & `0`-Hypothesis Capstone (`x64_modeV_nonInd_wire_zero_hyp`):**
   - `x64ModeV_obstruct_bucket2_hBodyImp`: proves `LkSfBucket2HookStepLeaf.hBodyImp` fails on
     exact x86-64 `x64ModeV_adExtSpec roS` for every `(Γext, Ψ)` with `hΨm` + `hcs`.
   - `x64_modeV_nonInd_wire_zero_hyp` (`isForall = false`): standalone `0`-hyp x86-64 capstone!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSingleFileModeVNonIndX64

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec (LkName)
open LeanQbe.T.Examples.LeanKernel.Env.Spec (LkDecl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCheckDeclHooksSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
  (lkEnvAddDeclExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
  (lkExprCheckStructuralSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
  (lkEnvUpdateCleanSingleSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
  (lkEnvAddQuotSafeSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg SfUnifiedCicMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
  (SfStrictModeVAllClosedBundle)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (CodeSpecAll)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireWitness
open Lk4fSingleFileCommon Lk4fSingleFileRoSpec Lk4fSingleFileX64RtCert
open Lk4fSingleFileX64TcPlan Lk4fSingleFileX64TcFlat Lk4fSingleFileX64AdCert
open Lk4fSingleFileX64Emit Lk4fSingleFileSoundCommon
open Std.Alloc.Growable.Spec.MultiHeap

/-! ## 0. Strict Arm64-Isolation Guard & Real x86-64 `Sf5StageCanonDeps` / `SfL2BudgetApi` -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileModeVNonIndX64"

attribute [local irreducible] sfCanonΓL1

private theorem x64_rtNames_eq : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit := by
  rw [lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem x64_tcSccNames_eq :
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit := by
  rw [← lkSfTcX64BudgetMod_fns_scc_eq, lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem x64_indNames_eq : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit := by
  rw [lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem x64_adNames_eq : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit := by
  rw [lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq, List.map_map]; t_kernel_rfl

private theorem x64_tcChunks_budgetOk :
    lkSfTcX64SccCert.chunks.all (chunkTablesBudgetOk 1024 12288 16384) = true := by
  t_kernel_rfl

/-- Real x86-64 `Sf5StageCanonDeps` on compiled `lkSfRtLiveMod`, `lkSfTcX64PlainBudgetMod`, and
`lkSfTcX64BudgetMod` (`0` hypotheses). -/
theorem x64ModeV_canonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) :=
  ⟨lkSfRtLive_fns_wf, congrArg (List.map Fn.name) lkSfTcX64PlainBudgetMod_fns_scc_eq,
   congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq,
   by rw [congrArg (List.map Fn.name) lkSfTcX64BudgetMod_fns_scc_eq]
      exact lkSf_all5Stage_names_nodup_of x64_rtNames_eq x64_tcSccNames_eq
        x64_indNames_eq x64_adNames_eq,
   fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64PlainSccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfTcX64PlainSccCert,
   fun _ _ => linkedCertSccTables_sem_mono lkSfTcX64SccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfTcX64SccCert⟩

/-- Real x86-64 `SfL2BudgetApi` on compiled `lkSfTcX64SccCert` (`0` hypotheses). -/
theorem x64ModeV_budgetApi :
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) :=
  sfL2BudgetApi_of_sccPerm lkSfTcX64BudgetMod_fns_scc_eq x64_tcSccNames_eq
    (sfL2BudgetApi_of_linkedCertSccTables lkSfTcX64SccCert x64_tcChunks_budgetOk
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_names_nodup_of x64_tcSccNames_eq)
      (lkSfTcX64BudgetMod_fns_scc_eq ▸ lkSfTcEngine_scc_disj_ext_of x64_tcSccNames_eq)
      (fun f hf => lkSfTcEngine_fns_wf f
        (mem_of_mem_flatten_sccOrder_sf (lkSfTcX64BudgetMod_fns_scc_eq ▸ hf))))

/-! ## 1. Concrete x86-64 `(Γext, Ψ)`, `hΨm`, `hcs`, & Compiled Non-Inductive Wiring -/

/-- Concrete x86-64 Mode-V `WithNb` indirect-call spec environment (`sfModeVAdCodeWithNb` on real
compiled `lkSfRtLiveMod` / `lkSfTcX64PlainBudgetMod` / `lkSfTcX64BudgetMod`). -/
abbrev x64ModeVNonIndPsi (roS : RoState) : CodeSpecEnv :=
  sfModeVNonIndPsi lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) roS

/-- Concrete x86-64 Knaster-Tarski real-compiled closure (`CodeSpecMono`, `CodeSpecAll`, and
`CodeSpec.Conforms` of `609`-fn `sfAddDeclWpFold` for every `roS : RoState`). -/
abbrev x64ModeVRealCompiledPsi (roS : RoState) : CodeSpecEnv :=
  sfModeVRealCompiledPsi lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
    (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) roS

/-- Exact x86-64 `lkEnvAddDeclExtSpec` matching `Lk4fSingleFileKissatAssembledX64.asmAdExtSpec`
verbatim (`sf3bAdCode ... true roS` + all `3/3` add-decl leaf specs). -/
abbrev x64ModeV_adExtSpec (roS : RoState) : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkEnvAddDeclExtSpec
    (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS)
    lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec

/-- Unconditional x86-64 `hΨm` (`∀ roS, CodeSpecMono (x64ModeVNonIndPsi roS)`). -/
theorem x64ModeVNonIndPsi_mono (roS : RoState) : CodeSpecMono (x64ModeVNonIndPsi roS) :=
  sfModeVNonIndPsi_mono x64ModeV_canonDeps sfModeVWire_corevm_in_rtLive roS

/-- Unconditional x86-64 zero-mock `hcs` on `sfCbOnlyRo roS`. -/
theorem x64ModeVNonIndPsi_conforms_cbRo (roS : RoState) :
    CodeSpec.Conforms (sfCbOnlyRo roS)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv x64ModeVNonIndPsi (sfCbOnlyRo roS))
      (x64ModeVNonIndPsi (sfCbOnlyRo roS)) :=
  sfCbOnlyRo_conforms x64ModeVNonIndPsi roS

/-- Full-`roS` x86-64 compiled `lk_env_add_decl` entry-to-body soundness on literal
`x64ModeVNonIndPsi roS` (`0` `hcs` hyp at `roS`!). -/
theorem x64ModeV_entry_to_body_fullRo (roS : RoState) :
    ∀ xs m Q,
      lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False) →
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False) :=
  sfModeVWire_entry_to_body_fullRo (x64ModeVNonIndPsi roS) (x64ModeVNonIndPsi_mono roS) roS

/-- Full x86-64 core non-inductive wiring bundle on real compiled `lkSfRtLiveMod` /
`lkSfTcX64PlainBudgetMod` / `lkSfTcX64BudgetMod` for EVERY `roS : RoState` (`0` hypotheses!). -/
theorem x64ModeV_nonInd_wire_bundle (roS : RoState) :
    (∀ ro', CodeSpecMono (x64ModeVNonIndPsi ro')) ∧
    CodeSpec.Conforms (sfCbOnlyRo roS)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv x64ModeVNonIndPsi (sfCbOnlyRo roS))
      (x64ModeVNonIndPsi (sfCbOnlyRo roS)) ∧
    (CodeSpecMono (x64ModeVRealCompiledPsi roS) ∧ CodeSpecAll (x64ModeVRealCompiledPsi roS) ∧
      CodeSpecLe (x64ModeVNonIndPsi roS) (x64ModeVRealCompiledPsi roS) ∧
      CodeSpec.Conforms roS (sfAddDeclWpFold roS (x64ModeVRealCompiledPsi roS))
        (x64ModeVRealCompiledPsi roS)) ∧
    (CodeSpecLe
        (sf3bAdCode lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
          (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS)
        (x64ModeVNonIndPsi roS) ∧
      CodeSpecLe
        (sf3bAdCodeWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
          (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
          [bvSolveVerifiedBin] roS)
        (x64ModeVNonIndPsi roS)) ∧
    AddDeclCoreExtCompat sfModeVWireExtEnv ∧
    (∀ xs m Q,
      lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False) →
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False)) ∧
    (∀ xs m Q,
      lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS) xs m Q
        (fun _ _ _ _ => False) →
      lkSfCheckDeclHooksSpec roS c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS) xs m Q
        (fun _ _ _ _ => False)) ∧
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS
      sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks"
      (sfUncondLeaf2DeclSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS) ∧
    (∀ rt pool envPtr st hooks ctxRaw opsRaw RoFrame,
      KeepMetaOnFrame rt
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
          RoFrame)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])) ∧
    (∀ (idx : Nat) (decl : LkDecl), bs_kissat_decls[idx]? = some decl →
      lkDeclPinOn decl = false) ∧
    (∀ (idx : Nat) (decl : LkDecl), (kissat10MkDecls 20 20)[idx]? = some decl →
      lkDeclPinOn decl = false) ∧
    SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20) :=
  sfModeV_nonInd_wire_core_bundle x64ModeV_canonDeps roS (Env.le_refl _)
    sfModeVWire_corevm_in_rtLive

/-- Direct x86-64 Mode-V `WithNb` + `MR 67 + 82 + 89 + 90 + 105 + 106` transfer on real compiled
`lkSfRtLiveMod` / `lkSfTcX64PlainBudgetMod` / `lkSfTcX64BudgetMod`. -/
theorem x64ModeV_withNb_allClosed_and_tcOps (roS : RoState) {Γcb : Env} {Ψtc : CodeSpecEnv}
    {rt pool envPtr : BitVec 64}
    (W : SfModeVNonIndWiringClean lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) roS Γcb Ψtc rt pool envPtr)
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch roS pChk pES pIP pDE pAI)
    {idx : Nat} {decl : LkDecl} (hLt : idx < (kissat10MkDecls 20 20).length)
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV)
    (hMeta : SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx)) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) [bvSolveVerifiedBin] roS
    let Ψall := x64ModeVNonIndPsi roS
    SfStrictModeVAllClosedBundle roS cfg Ψall ∧
    Env.le (sfMasterTcIndCbClosedEnv roS Ψtc)
      (sfCanonΓWithNb lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)
        [bvSolveVerifiedBin] roS) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv roS Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS
      sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks"
      (sfUncondLeaf2DeclSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
        lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS) :=
  sfModeV_withNb_allClosed_and_tcOps_clean x64ModeV_canonDeps roS (Env.le_refl _)
    sfModeVWire_corevm_in_rtLive W hAd hLt hAt hNotInd cfg hMeta

/-! ## 2. Direct x86-64 Formal Obstructions & `0`-Hypothesis Capstone Witness -/

/-- Direct x86-64 refutation of `LkSfBucket2HookStepLeaf.hBodyImp` on exact x86-64
`x64ModeV_adExtSpec roS` for EVERY `(Γext, Ψ)` satisfying `hΨm` + `hcs`! -/
theorem x64ModeV_obstruct_bucket2_hBodyImp (roS : RoState) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (hΨm : ∀ ro', CodeSpecMono (Ψ ro'))
    (hcs : CodeSpec.Conforms roS (lkAddDeclIndFullEnv Γext Ψ roS) (Ψ roS)) :
    ¬ (∀ xs m Q,
      lkAddDeclFullBodySpec Γext Ψ roS xs m Q (fun _ _ _ _ => False) →
      x64ModeV_adExtSpec roS xs m Q (fun _ _ _ _ => False)) :=
  obstruct_bucket2_hBodyImp Γext Ψ roS _ hΨm hcs

/-- **Genuine `0`-Hypothesis (`isForall = false`) x86-64 Mode-V Non-Inductive Wiring Capstone
(`x64_modeV_nonInd_wire_zero_hyp`):**
certifies real compiled x86-64 `Sf5StageCanonDeps`, `SfL2BudgetApi`, `x64ModeVNonIndPsi`
`CodeSpecMono` (`hΨm`) + `sfCbOnlyRo` `CodeSpec.Conforms` (`hcs`), `x64ModeVRealCompiledPsi`
`CodeSpec.Conforms` on `sfAddDeclWpFold`, full-`roS` `lk_env_add_decl` entry-to-body soundness,
`sf3b_has_uncondLeaf2DeclSpec` (`MR 76 + 98 + 106`), `MR 105` `SfKissat10PrefixSemPackClean`,
direct x86-64 refutations of both `SfKissat10PrefixSemPack` and `LkSfBucket2HookStepLeaf.hBodyImp`,
AND the concrete `24`-byte `quotInit = 1#32` `lkAddDeclFullBodySpec` (`rc = 0#32`) execution
sub-conjunct! -/
theorem x64_modeV_nonInd_wire_zero_hyp :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) ∧
    SfL2BudgetApi (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) 1024 12288 16384
      (fun Γ₀ k => semChunksTablesAt 16384 (lkSfTcEngineSccMod.externs.map Extern.sig) Γ₀ k
        lkSfTcX64SccCert.chunks) ∧
    (∀ roS, CodeSpecMono (x64ModeVNonIndPsi roS)) ∧
    (∀ roS, CodeSpec.Conforms (sfCbOnlyRo roS)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv x64ModeVNonIndPsi (sfCbOnlyRo roS))
      (x64ModeVNonIndPsi (sfCbOnlyRo roS))) ∧
    (∀ roS, CodeSpec.Conforms roS (sfAddDeclWpFold roS (x64ModeVRealCompiledPsi roS))
      (x64ModeVRealCompiledPsi roS)) ∧
    (∀ roS xs m Q,
      lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False) →
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => x64ModeVNonIndPsi roS) roS xs m Q
        (fun _ _ _ _ => False)) ∧
    (∀ roS,
      (sf3bEnvAt lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
        (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS
        sf3bPreDeclsHooks).Has "lk_sf_check_decl_hooks"
        (sfUncondLeaf2DeclSpec lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
          lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
          (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) true roS)) ∧
    SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20) ∧
    (¬ ∃ GEnvInv, SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv) ∧
    (¬ ∀ xs m Q,
      lkAddDeclFullBodySpec sfModeVWireExtEnv x64ModeVNonIndPsi (sfCbOnlyRo RoState.empty) xs m Q
        (fun _ _ _ _ => False) →
      x64ModeV_adExtSpec (sfCbOnlyRo RoState.empty) xs m Q (fun _ _ _ _ => False)) ∧
    (∃ m : Mem 64,
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => sfBotCodeSpec) RoState.empty
        (0x1000#64, 0#64, 0x2000#64, 9#64, 1#32, 0x3000#64, ()) m
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = m) (fun _ _ _ _ => False)) :=
  ⟨x64ModeV_canonDeps, x64ModeV_budgetApi, x64ModeVNonIndPsi_mono, x64ModeVNonIndPsi_conforms_cbRo,
   fun roS => sfModeVRealCompiledPsi_conforms_fold lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
     lkSfTcX64BudgetMod.toModule (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀)
     (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀) roS,
   x64ModeV_entry_to_body_fullRo,
   fun roS => (x64ModeV_nonInd_wire_bundle roS).2.2.2.2.2.2.2.1,
   sfKissat10PrefixSemPackClean_uncond,
   obstruct_sfKissat10PrefixSemPack_kissat10ModeV,
   x64ModeV_obstruct_bucket2_hBodyImp (sfCbOnlyRo RoState.empty) sfModeVWireExtEnv x64ModeVNonIndPsi
     x64ModeVNonIndPsi_mono (x64ModeVNonIndPsi_conforms_cbRo RoState.empty),
   nv_modeV_nonInd_wire_master_zero_hyp.1.2.2.2⟩

/-! ## 3. Compile-Time `isForall = false`, `checkAllowedAxioms`, & `100%` `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``x64ModeV_canonDeps, ``x64ModeV_budgetApi, ``x64_modeV_nonInd_wire_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``x64ModeV_canonDeps, ``x64ModeV_budgetApi, ``x64ModeVNonIndPsi_mono
  , ``x64ModeVNonIndPsi_conforms_cbRo, ``x64ModeV_entry_to_body_fullRo
  , ``x64ModeV_nonInd_wire_bundle, ``x64ModeV_withNb_allClosed_and_tcOps
  , ``x64ModeV_obstruct_bucket2_hBodyImp, ``x64_modeV_nonInd_wire_zero_hyp ]

#assert_std3 x64ModeV_canonDeps
#assert_std3 x64ModeV_budgetApi
#assert_std3 x64ModeVNonIndPsi
#assert_std3 x64ModeVRealCompiledPsi
#assert_std3 x64ModeV_adExtSpec
#assert_std3 x64ModeVNonIndPsi_mono
#assert_std3 x64ModeVNonIndPsi_conforms_cbRo
#assert_std3 x64ModeV_entry_to_body_fullRo
#assert_std3 x64ModeV_nonInd_wire_bundle
#assert_std3 x64ModeV_withNb_allClosed_and_tcOps
#assert_std3 x64ModeV_obstruct_bucket2_hBodyImp
#assert_std3 x64_modeV_nonInd_wire_zero_hyp

end LeanQbeTest.T.Lk4fSingleFileModeVNonIndX64
