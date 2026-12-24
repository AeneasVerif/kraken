/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Unconditional Closure of `hDecMvRo` (Gap 1) & `hΓ1b` (Gap 2) on `lkSfV2KissatX64Img`
(`Lk4fSfV2Layer1bGlueX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **Part 1 — Gap 1 (`hDecMvRo`) Unconditional Closure on Real `lkSfV2KissatX64Img`:**
   - `lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro` & `lkSfV2X64CanonΓ_has_decode_mode_v_blob_ro`:
     proves `(lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))`
     directly from `UnivV2DecMvRoTop.sfCanonΓL1_has_decode_mode_v_blob_ro` (`0` hypotheses!).
   - `lkSfV2X64CanonΓ_has_all_driver_wrappers_noDecMvRo`: discharges ALL `6/6` acyclic driver
     wrappers in `lkSfV2X64CanonΓ ro` with **ZERO `hDecMvRo` hypothesis**!
   - `lkSfV2KissatX64_v2Std3_bodyClosed_noDecMvRo_byteSemRoRel8M`: end-to-end
     `Amd64.Native.byteSemRoRel8M` (`8 MiB`) master theorem on real `1,345`-fn `670 KB`
     `lkSfV2KissatX64Img` with **ZERO `hDecMvRo` hypothesis**!
2. **Part 2 — Gap 2 (`hΓ1b`) Unconditional Closure on Real `lkSfV2KissatX64Img`:**
   - `lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_uncond_M0_fl128`: discharges ALL `7` TC entries
     (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`,
     `lk_tc_infer`, `lk_tc_ensure_sort_core`) directly in `lkSfV2X64CanonΓ ro` via
     `UnivV2Layer1bGlueTop.sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live` +
     `lkSfV2TcX64BudgetApi` with **ZERO `hΓ1b` hypothesis**!
   - `lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_uncond_M0_fl128`: discharges ALL `4` V2 TC adapters
     (`lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`,
     `lk_sf_v2_ad_is_def_eq`) directly in BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2AdCodeSpec` via
     `UnivV2Layer1bGlueTop.lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live` + `lkSfV2TcX64BudgetApi` with
     **ZERO `hΓ1b` hypothesis**!
3. **Part 3 — Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`)
   X64 Master Witness (`lkSfV2Layer1bGlueX64_zero_hyp_witness`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2Layer1bGlueX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.Engine TypeChecker.LiveAccelWp TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Accel.Hook.Spec
open Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpDecode SingleFile.FullWpBadHdr
open SingleFile.FullWpL1Check SingleFile.FullWpL1Env SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2
open SingleFile.UnivDecodeHelpersWp6 SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivAddDeclIndWpBase SingleFile.UnivAddDeclIndWp
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivDeclStepTotalSafeBase SingleFile.UnivDeclStepTotalSafeDec
open SingleFile.UnivDeclStepTotalSafeAddDeclBase
open SingleFile.UnivAddDeclLeafTotalSafeStructBase SingleFile.UnivAddDeclLeafTotalSafeStruct
open SingleFile.UnivLeafUpdQuotSafeUpd SingleFile.UnivLeafQuotSafeCore
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec
  lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcTotalTermBase
open SingleFile.UnivTcFullCicBase (WFStd3CastB)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivAddDeclCoreWpBase (AddDeclCoreExtCompat)
open SingleFile.UnivAddDeclCoreWpWitness (sfRealC0AddDeclCoreExtEnv)
open SingleFile.UnivV2PinDynWitness (lkenvPinWit8K)
open SingleFile.UnivMpzBoundLeBase SingleFile.UnivMpzBoundLeReach
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase SingleFile.UnivTcBudgetStepMemSafeTop
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivModeVTotalSafeBase hiding sfSafeEnvInv
open SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivSingleFileTcBase SingleFile.UnivSingleFileDeclLoop
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpDeclStep
open SingleFile.UnivV2DriverWpLoop SingleFile.UnivV2DriverWpModeV
open SingleFile.UnivV2DriverWpTopBase SingleFile.UnivV2DriverWpTop
open SingleFile.UnivV2Std3GateWpBase SingleFile.UnivV2Std3GateWpTop
open SingleFile.UnivV2CapstoneWireGates
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2AccelTcPlugBridge SingleFile.UnivV2AccelTcPlugTop
open SingleFile.UnivV2PinRoDecode SingleFile.UnivV2PinRoDecodeTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinFullLink
open SingleFile.UnivV2DriverBodyCloseChain
open SingleFile.UnivV2DriverBodyCloseSafe
open SingleFile.UnivV2DriverBodyCloseSound
open SingleFile.UnivV2Layer1bGlue
open SingleFile.UnivV2Layer1bGlueTop
open SingleFile.UnivV2DecMvRoTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2Layer1bGlueX64Test"

/-! ## 0. Private Stage Inclusion & Disjointness Helpers -/

private theorem lgX64_rtLive_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
  SingleFile.UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup

private theorem lgX64_tcNames_perm :
    ∀ s, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  intro s; rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem lgX64_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem lgX64_full6_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++
     (lkSfAccHookMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2AdPre_fns.map Fn.name ++ lkSfV2AdPost_fns.map Fn.name))))).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨h1, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, ⟨hpost, _, _⟩, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩,
    d1Rest⟩ := hnd
  have hTc := lgX64_tcNames_perm
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨lgX64_tcBudget_nodup, hNbRest, fun a ha b hb =>
    dTcRest a ((hTc a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((hTc b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hTc b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem lgX64_canon_disj :
    (∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) ∧
    (∀ nm ∈ lkSfV2AdPre_fns.map Fn.name,
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) ∧
    (∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
  have hnd := lgX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, dPP⟩, dNA⟩, dTR⟩, d1bR⟩, d1R⟩ := hnd
  refine ⟨fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl,
    fun n hn h => (List.mem_append.mp h).elim
      (fun h => d1bR n h n (List.mem_append_left _ hn) rfl)
      (fun h => d1R n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl),
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h
      · exact dTR n h n (List.mem_append_left _ hn) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h
      · exact dNA n h n (List.mem_append_left _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h | h
      · exact dPP n h n hn rfl
      · exact dNA n h n (List.mem_append_right _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_right _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hn)))) rfl⟩

private theorem lgX64_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem lgX64_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

private theorem lgX64_codeAddrs_extract {ro : RoState} (hAddrs : LkSfV2CodeAddrsNonNull ro) :
    ∃ pCb pExec pChk pES pIP pDE pAI : BitVec 64,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI := by
  have get : ∀ s ∈ lkSfV2AllFnAddrSyms, ∃ p, ro.codeAddr s = some p := fun s hs =>
    let ⟨p, hp, _⟩ := hAddrs.1 s hs; ⟨p, hp⟩
  obtain ⟨pChk, hChk⟩ := get "lk_sf_v2_ad_check" (by decide)
  obtain ⟨pES, hES⟩ := get "lk_sf_v2_ad_ensure_sort" (by decide)
  obtain ⟨pIP, hIP⟩ := get "lk_sf_v2_ad_is_prop" (by decide)
  obtain ⟨pDE, hDE⟩ := get "lk_sf_v2_ad_is_def_eq" (by decide)
  obtain ⟨pAI, hAI⟩ := get "lk_sf_v2_ad_add_inductive" (by decide)
  obtain ⟨pExec, hExec⟩ := get "lk_sf_corevm_exec_cb" (by decide)
  obtain ⟨pCb, hCb⟩ := get "lk_sf_v2_accel_cb" (by decide)
  exact ⟨pCb, pExec, pChk, pES, pIP, pDE, pAI, hCb, hExec, hChk, hES, hIP, hDE, hAI⟩

attribute [local irreducible] sfCanonΓL1 kBudget

private def lgX64_Γ2 (ro : RoState) : Env :=
  extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (lkSfV2X64CanonΓ1b ro)

private def lgX64_Γnb (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (lgX64_Γ2 ro)
    lkSfV2NbHelperMod.fns

private theorem lgX64_canonΓPre_eq (ro : RoState) :
    lkSfV2X64CanonΓPre ro = foldFnEnv ro lkSfBotCodeSpec (lgX64_Γnb ro) lkSfV2AdPreFns := rfl

private theorem lgX64_Γnb_xFree (ro : RoState) : EnvXFree (lgX64_Γnb ro) := by
  unfold lgX64_Γnb; exact foldFnEnv_xFree _ _ _ _

private theorem lgX64_stage_inclusions (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ1b ro) ∧
    Env.le (lkSfV2X64CanonΓ1b ro) (lgX64_Γ2 ro) ∧
    Env.le (lgX64_Γ2 ro) (lgX64_Γnb ro) ∧
    Env.le (lgX64_Γnb ro) (lkSfV2X64CanonΓPre ro) ∧
    Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := by
  have hnd := lgX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := lgX64_canon_disj
  have hdom1 := lgX64_sfCanonΓL1_dom ro
  have hdom1b : EnvDomSub (lkSfV2X64CanonΓ1b ro)
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub (lgX64_Γ2 ro)
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
      (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb : EnvDomSub (lgX64_Γnb ro)
      (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre : EnvDomSub (lkSfV2X64CanonΓPre ro)
      (lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 := lgX64_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (lkSfV2X64CanonΓ1b ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree (lgX64_Γ2 ro) := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree (lgX64_Γnb ro) := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := foldFnEnv_xFree _ _ _ _
  exact ⟨foldFnEnv_le hx1 hdom1 h1b d1b,
    extendSemEnv_le hx1b hdom1b d2,
    foldFnEnv_le hx2 hdom2 hnb dNb,
    foldFnEnv_le hxNb hdomNb hpre dPre',
    foldFnEnv_le hxPre hdomPre hpost dPost'⟩

private theorem lgX64_tcInit_mem_budgetMod :
    "lk_tc_state_init" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains "lk_tc_state_init" = true := by
    rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
  exact List.contains_iff_mem.mp h

private theorem lgX64_tcDest_mem_budgetMod :
    "lk_tc_state_destroy" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains
      "lk_tc_state_destroy" = true := by
    rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
  exact List.contains_iff_mem.mp h

private theorem lgX64_canonΓPre_xFree (ro : RoState) : EnvXFree (lkSfV2X64CanonΓPre ro) := by
  unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _

private theorem lgX64_adPost_eq : lkSfV2AdPost_fns = lkSfV2AdPostFns := rfl

private theorem lgX64_canonΓPre_has_lifecycle_and_gates (ro : RoState) :
    (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec) ∧
    (lkSfV2X64CanonΓPre ro).Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) ∧
    (lkSfV2X64CanonΓPre ro).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_env_init" sfEnvInitSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_env_destroy" lkEnvDestroyExtSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_rt_destroy" lkRtDestroySpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_file" sfDecodeFileShortSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
  obtain ⟨h1_1b, h1b_2, h2_nb, hnb_pre, _⟩ := lgX64_stage_inclusions ro
  have h1_nb : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lgX64_Γnb ro) :=
    fun g a b x m P E h => h2_nb g a b x m P E (h1b_2 g a b x m P E (h1_1b g a b x m P E h))
  have h1_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPre ro) :=
    fun g a b x m P E h => hnb_pre g a b x m P E (h1_nb g a b x m P E h)
  have L1 : ∀ {nm as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S → (lkSfV2X64CanonΓPre ro).Has nm S :=
    fun h xs m Q X hs => h1_pre _ _ _ xs m Q X (h xs m Q X hs)
  have hnd := lgX64_rtLive_nodup
  have hStInitSem := sfL2_has_tc_state_init_ext lkSfV2TcX64BudgetApi h1_1b hnd
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStDestSem := sfL2_has_tc_state_destroy_ext lkSfV2TcX64BudgetApi h1_1b hnd
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStInit : (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec := by
    intro xs m Q X hs
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold lgX64_Γ2 extendSemEnv; rw [ite_eq_left lgX64_tcInit_mem_budgetMod]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStInitSem xs m Q _ hs)
  have hStDest : (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := by
    intro xs m Q X hs
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold lgX64_Γ2 extendSemEnv; rw [ite_eq_left lgX64_tcDest_mem_budgetMod]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStDestSem xs m Q _ hs)
  have hHkInit1b : (lkSfV2X64CanonΓ1b ro).Has "lk_cpp0_accel_hooks_init"
      lkCpp0AccelHooksInitSpec := by
    unfold lkSfV2X64CanonΓ1b
    exact foldFnEnv_has_of_wpRoInd_split (pre := [lk_tc_set_err])
      (post := lkTcAccel_fns.drop 1 ++ lkTcAccelLive_fns)
      (lgX64_sfCanonΓL1_xFree ro) (by decide)
      (fun xs m Q hs => lk_cpp0_accel_hooks_init_wpRoInd ro _ _ xs m Q _ hs)
      lkCpp0AccelHooksInitSpec_xfree
  have hHkInit : (lkSfV2X64CanonΓPre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec :=
    fun xs m Q X hs => hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X
      (h1b_2 _ _ _ xs m Q X (hHkInit1b xs m Q X hs)))
  have hPreGS0 := v2AdPre_has_guard_and_shortName ro lkSfBotCodeSpec (lgX64_Γnb_xFree ro)
    (fun g a b x m P E h => h1_nb g a b x m P E (sfCanonΓL1_empty_le_ro ro g a b x m P E h))
  have hPreGS : (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec ∧
      (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
    rw [lgX64_canonΓPre_eq]; exact hPreGS0
  have h4 := sfCanonΓL1_has_4_roDisj ro
  exact ⟨hStInit, hStDest, hHkInit,
    L1 h4.1, L1 h4.2.1, L1 h4.2.2.1, L1 h4.2.2.2,
    L1 (sfCanonΓL1_has_mheap_malloc ro hnd), L1 (sfCanonΓL1_has_mheap_free ro hnd),
    L1 (sfCanonΓL1_has_env_init ro hnd), L1 (sfCanonΓL1_has_env_destroy_ext ro hnd),
    L1 (sfCanonΓL1_has_rt_destroy ro hnd), L1 (sfCanonΓL1_has_decode_file_short ro hnd),
    L1 (sfCanonΓL1_has_free_mode_v_spec_univ ro hnd),
    L1 (sfCanonΓL1_has_free_obj_array_univ ro hnd),
    hPreGS.1, hPreGS.2⟩

attribute [local irreducible] lgX64_Γ2 lgX64_Γnb
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-! ## 1. Gap 1 (`hDecMvRo`) Unconditional Closure on Real `lkSfV2KissatX64Img` -/

/-- **Gap 1 (`hDecMvRo`) Unconditional Closure in `lkSfV2X64CanonΓPre ro` (`0` Hypotheses!):**
lifts `UnivV2DecMvRoTop.sfCanonΓL1_has_decode_mode_v_blob_ro` directly through Stages 1b/2/Nb/Pre
into real compiled `lkSfV2X64CanonΓPre ro`! -/
theorem lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro (ro : RoState) :
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) := by
  obtain ⟨h1_1b, h1b_2, h2_nb, hnb_pre, _⟩ := lgX64_stage_inclusions ro
  intro xs m Q X hs
  exact hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X (h1b_2 _ _ _ xs m Q X (h1_1b _ _ _ xs m Q X
    (sfCanonΓL1_has_decode_mode_v_blob_ro ro lgX64_rtLive_nodup xs m Q X hs))))

/-- **Gap 1 (`hDecMvRo`) Unconditional Closure in `lkSfV2X64CanonΓ ro` (`0` Hypotheses!):**
lifts `lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro` into real compiled `lkSfV2X64CanonΓ ro`! -/
theorem lkSfV2X64CanonΓ_has_decode_mode_v_blob_ro (ro : RoState) :
    (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) := by
  obtain ⟨_, _, _, _, hpre_fin⟩ := lgX64_stage_inclusions ro
  intro xs m Q X hs
  exact hpre_fin _ _ _ xs m Q X (lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro ro xs m Q X hs)

/-- **Complete `6/6` Acyclic Driver Wrapper Elimination in `lkSfV2X64CanonΓ ro` with ZERO
`hDecMvRo` Hypothesis:**
discharges `lk_sf_v2_check_decls_hooks` → `lk_sf_v2_check_file_from_empty` →
`lk_sf_v2_check_file_mode_v_with_jit` → `lk_sf_v2_run_arena_decoded` →
`lk_sf_v2_check_arena_native` → `lk_sf_v2_check_single_file_std3` directly inside real compiled
`lkSfV2X64CanonΓ ro`, discharging `hDecMvRo` unconditionally via
`lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro`! -/
theorem lkSfV2X64CanonΓ_has_all_driver_wrappers_noDecMvRo (ro : RoState)
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hDeclM : SpecMono S_decl)
    (hDeclAt : (foldFnEnv ro
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
      (lkSfV2X64CanonΓPre ro) lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks" S_decl) :
    let S_declsH := lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
      lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
      sfEnvInitSpec lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
      S_modeV S_file (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
    let S_arena := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_run lkRtDestroySpec
    (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) := by
  have hPre := lgX64_canonΓPre_has_lifecycle_and_gates ro
  unfold lkSfV2X64CanonΓ; rw [lgX64_adPost_eq]
  exact (v2AdPost_has_all_driver_wrappers ro
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    (lgX64_canonΓPre_xFree ro) hDeclM hDeclAt
    hPre.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.1
    hPre.1 hPre.2.1 hPre.2.2.1
    hPre.2.2.2.1 hPre.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.1
    (lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro ro)
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1

/-- **Real `1,345`-Fn `lkSfV2KissatX64Img` Body-Closed `Amd64.Native.byteSemRoRel8M` Master
Theorem with ZERO `hDecMvRo` Hypothesis
(`lkSfV2KissatX64_v2Std3_bodyClosed_noDecMvRo_byteSemRoRel8M`):**
discharges `hDecMvRo` unconditionally via `lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro` inside
real compiled `1,345`-fn `670 KB` `lkSfV2KissatX64Img` (`Amd64.Native.byteSemRoRel8M`, `8 MiB`),
eliminating ALL `6/6` `hWrap` wrappers, `hMvPtrNe`, ALL lifecycle hyps, BOTH MR 132 gates, ALL `3`
MR 106 non-inductive leaves + ALL `4` non-inductive decl kinds, `hDeclOut`, ALL global pin hyps,
AND `hDecMvRo`! -/
theorem lkSfV2KissatX64_v2Std3_bodyClosed_noDecMvRo_byteSemRoRel8M
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declOut : RoState → Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : ∀ ro, SpecMono (S_declOut ro))
    (hDeclOutPre : ∀ ro,
      (foldFnEnv ro
        (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
        (lkSfV2X64CanonΓPre ro) lkSfV2AdPostPreDeclsHooks).Has
        "lk_sf_v2_check_decl_hooks" (S_declOut ro))
    (hTc4Plain : ∀ (ro : RoState) (pChk pES pIP pDE pAI slabPtr envRaw stRaw ctxRaw opsRaw
        : BitVec 64) (cCap oCap : Nat) (F_frame : Mem 64 → Prop),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      v2AdTc4Safe Ψp slabPtr 0#64 envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        sfPlainHookInv (fun _ => False) bagEmpty
        (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame))
    (hTc4Mv : ∀ (ro : RoState) (pCb pExec pChk pES pIP pDE pAI : BitVec 64),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb →
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        ∀ (envRaw stRaw ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (F_frame : Mem 64 → Prop),
          v2AdTc4Safe Ψp slabPtr (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
              (BitVec.ofNat 64 [lkSfV2BvSolveTableEntry].length) pCb pExec pes mvM)
            (fun q => q = blk) (sfModeVRootsBag rsl ev roH pm cw cs pes)
            (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
              F_frame))
    (hIndPlain : ∀ (ro : RoState) (pChk pES pIP pDE pAI slabPtr envRaw stRaw declPtr ctxRaw opsRaw
        : BitVec 64) (cCap oCap : Nat)
        (lps : List LkName) (npI : Nat) (tys : List LkInductiveType) (isU : Bool)
        (st : DecodeSt) (restRoots hBag : Bag)
        (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
        (F_frame : Mem 64 → Prop) (m : Mem 64),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      slabPtr ≠ 0#64 → envRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps npI tys isU) → 0 < restRoots declPtr →
      (lkDecodeModel.inv slabPtr st
          (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw slabPtr 0#64 envRaw ⋆
        sfPlainHookInv st hBag ⋆ lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
      lkTcAddInductiveExtSpec Ψp (slabPtr, opsRaw, 0#64, envRaw, declPtr, ()) m
        (fun (_ok, _err, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
            (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
            (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                False ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv slabPtr st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw slabPtr 0#64 envRaw ⋆
              sfPlainHookInv st' hBag' ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
              lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
              lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
              lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m')
        (fun _ _ _ _ => False))
    (hIndMv : ∀ (ro : RoState) (pCb pExec pChk pES pIP pDE pAI : BitVec 64),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb →
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec →
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat)
          (lps : List LkName) (npI : Nat) (tys : List LkInductiveType) (isU : Bool)
          (st : DecodeSt) (restRoots hBag : Bag)
          (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
          (F_frame : Mem 64 → Prop) (m : Mem 64),
          slabPtr ≠ 0#64 → envRaw ≠ 0#64 →
          sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
          (∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q → 0 < restRoots q) →
          lkDecodeModel.denDecl st declPtr (.inductDecl lps npI tys isU) → 0 < restRoots declPtr →
          (lkDecodeModel.inv slabPtr st
              (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
            envData.mem st envRaw ⋆ tcData.mem st stRaw slabPtr 0#64 envRaw ⋆
            lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
              (BitVec.ofNat 64 [lkSfV2BvSolveTableEntry].length) pCb pExec pes mvM st hBag ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
          lkTcAddInductiveExtSpec Ψp (slabPtr, opsRaw, 0#64, envRaw, declPtr, ()) m
            (fun (_ok, _err, ()) m' =>
              ∃ (st' : DecodeSt) (ex' hBag' : Bag)
                (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
                (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
                (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
                LkDecodePreservesOn st st' restRoots
                  (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                    q = blk ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
                sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
                (lkDecodeModel.inv slabPtr st'
                    (bagAdd ex'
                      (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
                  envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw slabPtr 0#64 envRaw ⋆
                  lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
                    (BitVec.ofNat 64 [lkSfV2BvSolveTableEntry].length) pCb pExec pes mvM st'
                    hBag' ⋆
                  lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
                  lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
                  lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m')
            (fun _ _ _ _ => False))
    (hStepPlainSound : ∀ (ro : RoState) (slabPtr envRaw stRaw declsPtr : BitVec 64),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (S_declOut ro) slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hStepMvSound : ∀ (ro : RoState) (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
      let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (S_declOut ro) slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64)) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (lkSfV2SingleFileStd3Dom slabLen maxNativeArenaBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) lkSfV2SingleFileStd3Post ∧
    (∀ ins obs, lkSfV2SingleFileStd3Dom slabLen maxNativeArenaBytes ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs →
      obs.rc = 0#64 →
      match ins[0]? with
      | none => False
      | some bs => ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))) := by
  have ⟨hspec, hret⟩ := lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom
    (slabLen := slabLen) (dom := lkSfV2SingleFileStd3Dom slabLen maxNativeArenaBytes)
    (Q := lkSfV2SingleFileStd3Post)
    (fun ins hd => (lkSfV2SingleFileStd3Dom_implies_arenaDom hd).1)
    fun ro hconf hAddrs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ins hdom inBufs scrBufs hin hscr hnwi hnws
      m hm hdisj => by
    obtain ⟨pCb, pExec, pChk, pES, pIP, pDE, pAI, hCb, hEx, hAdOps⟩ :=
      lgX64_codeAddrs_extract hAddrs
    have hPre := lgX64_canonΓPre_has_lifecycle_and_gates ro
    let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    have hAdM : SpecMono (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) :=
      lkEnvAddDeclExtSpec_mono Ψp lkExprCheckStructuralSafeSpec_mono
        lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono
    have hInM : SpecMono (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec
        lkSfV2CheckStd3DeclSpec c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :=
      lkSfV2CheckDeclHooksSpec_mono lkSfV2DeclDepthNoMDataSpec_mono lkSfV2CheckStd3DeclSpec_mono
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
    unfold lkSfV2X64CanonΓ; rw [lgX64_adPost_eq]
    exact v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe ro Ψp (Γ0 := lkSfV2X64CanonΓPre ro)
      (entries := [lkSfV2BvSolveTableEntry]) (pCb := pCb) (pExec := pExec)
      (slabLen := slabLen) (maxArena := maxNativeArenaBytes)
      (lgX64_canonΓPre_xFree ro) hInM (hOutM ro) (hDeclOutPre ro)
      hPre.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.1
      hPre.1 hPre.2.1 hPre.2.2.1
      hPre.2.2.2.1 hPre.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.1
      (lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro ro)
      hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hconf (by decide) hCb hEx hSlabFit (by decide)
      (fun slabPtr => lkSfV2CheckDeclHooks_total_safe_of_addDecl hAdM hAdOps
        (fun _ hInv _ _ => hInv) (fun _ hInv _ _ _ => hInv)
        fun envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st restRoots hBag envData tcData
            F_frame m0 hrtNe henvNe _ hSup hEnv hTc hNeed hden hrootD _ hopsLive _ hm0 =>
          v2AddDeclNonIndSafe_of_tc4_and_ind (fun hInv _ => hInv)
            (fun _ _ _ _ _ (h : False) => h.elim)
            hrtNe henvNe hSup hEnv hTc hNeed hden hrootD hopsLive
            (hTc4Plain ro pChk pES pIP pDE pAI slabPtr envRaw stRaw ctxRaw opsRaw cCap oCap F_frame
              hAdOps)
            (fun lps npI tys isU hEq =>
              hIndPlain ro pChk pES pIP pDE pAI slabPtr envRaw stRaw declPtr ctxRaw opsRaw
                cCap oCap lps npI tys isU st restRoots hBag envData tcData F_frame m0 hAdOps
                hrtNe henvNe hEnv hTc (hEq ▸ hden) hrootD hm0)
            hm0)
      (hStepPlainSound ro)
      (fun slabPtr nbTbl blk rsl ev roH pm cw cs pins np pes mvM hTbl hblk hMv hnp1 hnp2 hpins
          hplen =>
        lkSfV2CheckDeclHooks_total_safe_of_addDecl hAdM hAdOps
          (fun _ hInv hpr hden => lkSfV2ModeVBlkInv_preservesRoots hInv hpr hden)
          (fun _ hInv hpr hnm hden => lkSfV2ModeVBlkInv_preservesRootsExcept hInv hpr hnm hden)
          fun envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st restRoots hBag envData tcData
              F_frame m0 hrtNe henvNe _ hSup hEnv hTc hNeed hden hrootD _ hopsLive _ hm0 =>
            v2AddDeclNonIndSafe_of_tc4_and_ind
              (lkSfV2ModeVBlkInv_local (sfSafeTcInv_mvLocal slabPtr blk) fun _ h => h)
              (fun _ _ _ hInv q (hq : q = blk) => hq ▸ lkSfV2ModeVBlkInv_blk_mem hInv)
              hrtNe henvNe hSup hEnv hTc hNeed hden hrootD hopsLive
              (hTc4Mv ro pCb pExec pChk pES pIP pDE pAI hCb hEx hAdOps slabPtr nbTbl blk rsl ev
                roH pm cw cs pins np pes mvM hTbl hblk hMv hnp1 hnp2 hpins hplen envRaw stRaw
                ctxRaw opsRaw cCap oCap F_frame)
              (fun lps npI tys isU hEq =>
                hIndMv ro pCb pExec pChk pES pIP pDE pAI hCb hEx hAdOps slabPtr nbTbl blk rsl ev
                  roH pm cw cs pins np pes mvM hTbl hblk hMv hnp1 hnp2 hpins hplen envRaw stRaw
                  declPtr ctxRaw opsRaw cCap oCap lps npI tys isU st restRoots hBag envData tcData
                  F_frame m0 hrtNe henvNe hEnv hTc hNeed (hEq ▸ hden) hrootD hm0)
              hm0)
      (hStepMvSound ro) ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  refine ⟨hspec, fun ins obs hdom hobs hrc0 => ?_⟩
  have hpost := hret ins obs hdom hobs
  have hSz1 : ins.size = 1 := (lkSfV2SingleFileStd3Dom_implies_arenaDom hdom).2.2
  cases h0 : ins[0]? with
  | none =>
    have hlt : 0 < ins.size := by omega
    rw [Array.getElem?_eq_getElem hlt] at h0; cases h0
  | some bs =>
    have hp := hpost.2.2; rw [h0] at hp
    exact hp hrc0

/-! ## 2. Gap 2 (`hΓ1b`) Unconditional Closure on Real `lkSfV2KissatX64Img` -/

/-- **Gap 2 (`hΓ1b`) Unconditional Closure for ALL `7` TC Entries in `lkSfV2X64CanonΓ ro`
(`lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_uncond_M0_fl128`, ZERO `hΓ1b`!):**
instantiates `UnivV2Layer1bGlueTop.sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live` directly onto
real compiled `8 MiB` `lkSfV2TcX64BudgetApi` and real `lkSfV2X64CanonΓ1b ro`, then lifts ALL `7`
TC entries directly into `lkSfV2X64CanonΓ ro` with **ZERO `hΓ1b` hypothesis**! -/
theorem lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_uncond_M0_fl128
    (ro : RoState) (Ψ_inner : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat} (hfl : fl ≤ 128)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ())
        m Q (fun _ _ _ _ => False)) := by
  have hB : 4194304 + tcMemSafeDagConst cfg.M * 129 * 1024 ≤ 7864320 := by
    rw [hM0]; decide
  have h7 := sfMpzBoundLe_budgetApi_7entries_Γ1b_v2Plug_live lkSfV2TcX64BudgetApi ro Ψ_inner
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    Γbase hxb hΨM (lkSfV2X64_kissatAccelCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h) hΓ₀_in hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase
    (pAccelCb := pAccelCb) (actx := actx) (tcSt := tcSt) (hkCfg := hkCfg) (mvTrig := mvTrig)
    (mctx := mctx) (nbTrig := nbTrig) (nbCtx := nbCtx) (pins := pins) (np := np) (tbl := tbl)
    (singH := singH) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw) (csH := csH)
    (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (pes := pes) (mvM := mvM)
    (shWords := shWords) (rest := rest) (rawOuter := rawOuter) (F_outer := F_outer)
    hCb0 hCb hRoGnd hPmGnd hJitExec (fl := 128) hB hB hEP hHP
  exact ⟨fun hk hi he hre hlp hrlp hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.1 (Nat.le_trans hk hfl) hi he hre hlp hrlp hq),
    fun hk hi he hre hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.1 (Nat.le_trans hk hfl) hi he hre hs hrs hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.2.1 (Nat.le_trans hk hfl) hi he hre hq),
    fun hk hi ht hrt hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.2.2.1 (Nat.le_trans hk hfl) hi ht hrt hs hrs hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.2.2.2.1 (Nat.le_trans hk hfl) hi he hre hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.2.2.2.2.1 (Nat.le_trans hk hfl) hi he hre hq),
    fun hk hi he hre hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (by decide)
        (h7.2.2.2.2.2.2 (Nat.le_trans hk hfl) hi he hre hs hrs hq)⟩

/-- **Gap 2 (`hΓ1b`) Unconditional Closure for ALL `4` V2 TC Adapters in `lkSfV2X64CanonΓ ro` &
`lkSfV2AdCodeSpec` (`lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_uncond_M0_fl128`, ZERO `hΓ1b`!):**
instantiates `UnivV2Layer1bGlueTop.lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live` directly onto real compiled
`8 MiB` `lkSfV2TcX64BudgetApi` and real `lkSfV2X64CanonΓ1b ro`, then lifts ALL `4` V2 TC adapters
directly into BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2AdCodeSpec` with **ZERO `hΓ1b` hypothesis**! -/
theorem lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_uncond_M0_fl128
    (ro : RoState) (Ψ_inner : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec pChk pES pIP pDE : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    let ΨAd := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 7864320 := by decide
  have h4 := lkSfV2Ad4_budgetApi_Γ1b_v2Plug_live lkSfV2TcX64BudgetApi ro Ψ_inner
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    Γbase hxb hΨM (lkSfV2X64_kissatAccelCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h) hΓ₀_in hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd (rt := rt) (pool := pool)
    (envP := envP) (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := hooks)
    (mrd := mrd) (fuel := fuel) (pAccelCb := pAccelCb) (actx := actx) (tcSt := tcSt)
    (hkCfg := hkCfg) (mvTrig := mvTrig) (mctx := mctx) (nbTrig := nbTrig) (nbCtx := nbCtx)
    (pins := pins) (np := np) (tbl := tbl) (singH := singH) (rsl := rsl) (ev := ev) (roH := roH)
    (pm := pm) (cw := cw) (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H)
    (pExec := pExec) (le := le) (pad := pad) (lkenv := lkenv) (R_env := R_env) (pes := pes)
    (mvM := mvM) (shWords := shWords) (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter)
    (F_outer := F_outer) hB hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig
  obtain ⟨_, hLeΓ, hLeCode⟩ := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
  have hM1 : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_self
  have hM2 : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hM3 : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM4 : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  exact ⟨fun hPre he hre hlp hrlp hOut =>
      let h := h4.1 hPre he hre hlp hrlp hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_check hM1 hAd.1 _ _ _ _ h⟩,
    fun hPre hse hrse hoe hroe hOut =>
      let h := h4.2.1 hPre hse hrse hoe hroe hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 _ _ _ _ h⟩,
    fun hPre hty hrty hOut =>
      let h := h4.2.2.1 hPre hty hrty hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 _ _ _ _ h⟩,
    fun hPre ht hrt hs hrs hOut =>
      let h := h4.2.2.2 hPre ht hrt hs hrs hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 _ _ _ _ h⟩⟩

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Layer-1b & `hDecMvRo` Glue Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies BOTH Gap 1 (`hDecMvRo`) and Gap 2 (`hΓ1b`) closures on real `1,345`-fn
`lkSfV2KissatX64Img` at `baseAddr = 2^63` with `0` hypotheses:
1. Gap 1 (`hDecMvRo` closed): BOTH `lkSfV2X64CanonΓPre ro` and `lkSfV2X64CanonΓ ro` satisfy
   `.Has "lk_sf_decode_mode_v_blob"
     (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))`!
2. Gap 2 (`hΓ1b` closed): real `8 MiB` `lkSfV2TcX64BudgetApi` over real `lkSfV2X64CanonΓ1b ro`
   satisfies `sfV2AdBridge_extSem_has_lifecycle_Γ1b` (`c0_mheap_malloc`, `c0_mheap_free`, `lk_inc`,
   `lk_tc_init`, `lk_tc_destroy`) with ZERO `hΓ1b` hypothesis!
3. Real compiled C0 `AddDeclCoreExtCompat`, dynamic 12-pin `lkenvPinWit8K` match, and
   `WFStd3CastB` consistency! -/
theorem lkSfV2Layer1bGlueX64_zero_hyp_witness :
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
       (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (lkSfV2X64CanonΓ1b ro)
     (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) ∧
     Γ2.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
     Γ2.Has "c0_mheap_free" c0MheapFreeSpec ∧
     Γ2.Has "lk_inc" lkIncSpec ∧
     Γ2.Has "lk_tc_init" lkTcInitSpec ∧
     Γ2.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec) ∧
    (AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
     LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
     lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
     WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False)) := by
  let ro := lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none)
  have hDecPre := lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro ro
  have hDecFin := lkSfV2X64CanonΓ_has_decode_mode_v_blob_ro ro
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ := sfV2AdBridge_extSem_has_lifecycle_Γ1b
    lkSfV2TcX64BudgetApi ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) (by decide)
  obtain ⟨hExt, _, ⟨hBlob, hPass, _⟩, ⟨hWf, _⟩⟩ :=
    lk_sf_v2_driver_body_close_sound_zero_hyp_witness
  exact ⟨⟨hDecPre, hDecFin, hMal, hFree, hInc, hInit, hDest⟩,
    ⟨hExt, hBlob, hPass, hWf⟩⟩

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2Layer1bGlueX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2Layer1bGlueX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2X64CanonΓPre_has_decode_mode_v_blob_ro
#assert_std3 lkSfV2X64CanonΓ_has_decode_mode_v_blob_ro
#assert_std3 lkSfV2X64CanonΓ_has_all_driver_wrappers_noDecMvRo
#assert_std3 lkSfV2KissatX64_v2Std3_bodyClosed_noDecMvRo_byteSemRoRel8M
#assert_std3 lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_uncond_M0_fl128
#assert_std3 lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_uncond_M0_fl128
#assert_std3 lkSfV2Layer1bGlueX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2Layer1bGlueX64Test
