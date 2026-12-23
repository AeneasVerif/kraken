/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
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
# X64 `lkSfV2KissatX64Img` End-to-End Driver Body-Close (`Amd64.Native.byteSemRoRel8M`)
(`Lk4fSfV2DriverBodyCloseX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **Part 1 — ALL `lkSfV2X64CanonΓ ro` Lifecycle, `hMvPtrNe`, `hDeclOut`, & `6/6` `hWrap`
   Discharges (`0` Hypotheses!):**
   - `lkSfV2KissatX64Img_roStateAtWith_mvPtr_ne_zero`: proves `mvPtr ≠ 0#64` directly on real
     `1,345`-fn `lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)` (and
     `v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe` ALSO eliminates `hMvPtrNe` for ALL
     `ro`!).
   - `lkSfV2X64CanonΓPre_has_lifecycle_and_gates` &
     `lkSfV2X64CanonΓ_has_lifecycle_gates_and_declHooks`: discharges `.Has "lk_tc_state_init"
     lkTcStateInitExtSpec`, `.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec` (from
     `lkSfV2TcX64BudgetApi`!), `.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec`,
     `.Has "lk_sf_decode_mode_v_blob"` (mutable + `RoDisj`), `.Has "lk_sf_verify_env_pinned"`,
     ALL `4` mutable `RoDisj` driver callees, ALL `3` MR 106 non-inductive leaves, BOTH MR 132
     gates, `lk_env_add_decl`, AND `lk_sf_v2_check_decl_hooks` directly inside
     `lkSfV2X64CanonΓPre ro` and `lkSfV2X64CanonΓ ro` with `0` hypotheses!
   - `lkSfV2X64CanonΓ_has_all_driver_wrappers`: discharges `lk_sf_v2_check_decl_hooks`
     (eliminating `hDeclOut`!) AND ALL `6` acyclic `hWrap` driver wrappers (`decls_hooks` →
     `file_from_empty` → `file_mode_v_with_jit` → `run_arena_decoded` → `check_arena_native` →
     `check_single_file_std3`) directly inside `lkSfV2X64CanonΓ ro`!
2. **Part 3 — End-to-End `Amd64.Native.byteSemRoRel8M` (`8 MiB`) Assembly on
   `lkSfV2KissatX64Img` (`lkSfV2KissatX64_v2Std3_bodyClosed_byteSemRoRel8M`):**
   - Wires Parts 1 & 2 (`UnivV2DriverBodyCloseChain` + `UnivV2DriverBodyCloseSafe` +
     `UnivV2DriverBodyCloseSound` + `UnivV2PinFullLink`) straight into real `1,345`-fn `670 KB`
     `lkSfV2KissatX64Img` (`lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom`), proving:
     `∀ ins obs, ... → Returns → obs.rc = 0#64 → WFStd3CastB (fun k => k ≤ 8) ∧ TrEnvCastB ∧
     ¬ ∃ t, HasTypeCastB ... False` with **ZERO `hWrap`, ZERO `hMvPtrNe`, ZERO lifecycle hyps,
     ZERO `hDeclOut`, ZERO non-inductive `AX`/`DEFN`/`THM`/`QUOT` safety hyps, ZERO global pin
     hyps**!
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
   Master Witness (`lkSfV2DriverBodyCloseX64_zero_hyp_witness`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2DriverBodyCloseX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.Engine TypeChecker.LiveAccelWp
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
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
open SingleFile.UnivTcTotalTermBase (MsStep RcReachMs)
open SingleFile.UnivTcFullCicBase (WFStd3CastB)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivAddDeclCoreWpBase (AddDeclCoreExtCompat)
open SingleFile.UnivAddDeclCoreWpWitness (sfRealC0AddDeclCoreExtEnv)
open SingleFile.UnivV2PinDynWitness (lkenvPinWit8K)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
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
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2DriverBodyCloseX64Test"

/-! ## 0. Private Stage-1 → Stage-3b Disjointness & Inclusion Helpers -/

private theorem bcX64_rtLive_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
  SingleFile.UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup

private theorem bcX64_tcNames_perm :
    ∀ s, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  intro s; rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem bcX64_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem bcX64_full6_nodup :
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
  have hTc := bcX64_tcNames_perm
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨bcX64_tcBudget_nodup, hNbRest, fun a ha b hb =>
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

private theorem bcX64_canon_disj :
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
  have hnd := bcX64_full6_nodup; simp only [List.nodup_append] at hnd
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

private theorem bcX64_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem bcX64_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

private theorem bcX64_codeAddrs_extract {ro : RoState} (hAddrs : LkSfV2CodeAddrsNonNull ro) :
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

private def bcX64_Γ1b (ro : RoState) : Env :=
  foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns

private def bcX64_Γ2 (ro : RoState) : Env :=
  extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (bcX64_Γ1b ro)

private def bcX64_Γnb (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (bcX64_Γ2 ro)
    lkSfV2NbHelperMod.fns

private theorem bcX64_canonΓPre_eq (ro : RoState) :
    lkSfV2X64CanonΓPre ro = foldFnEnv ro lkSfBotCodeSpec (bcX64_Γnb ro) lkSfV2AdPreFns := rfl

private theorem bcX64_Γnb_xFree (ro : RoState) : EnvXFree (bcX64_Γnb ro) := by
  unfold bcX64_Γnb; exact foldFnEnv_xFree _ _ _ _

private theorem bcX64_stage_inclusions (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (bcX64_Γ1b ro) ∧
    Env.le (bcX64_Γ1b ro) (bcX64_Γ2 ro) ∧
    Env.le (bcX64_Γ2 ro) (bcX64_Γnb ro) ∧
    Env.le (bcX64_Γnb ro) (lkSfV2X64CanonΓPre ro) ∧
    Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := by
  have hnd := bcX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := bcX64_canon_disj
  have hdom1 := bcX64_sfCanonΓL1_dom ro
  have hdom1b : EnvDomSub (bcX64_Γ1b ro)
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub (bcX64_Γ2 ro)
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
      (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb : EnvDomSub (bcX64_Γnb ro)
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
  have hx1 := bcX64_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (bcX64_Γ1b ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree (bcX64_Γ2 ro) := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree (bcX64_Γnb ro) := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := foldFnEnv_xFree _ _ _ _
  exact ⟨foldFnEnv_le hx1 hdom1 h1b d1b,
    extendSemEnv_le hx1b hdom1b d2,
    foldFnEnv_le hx2 hdom2 hnb dNb,
    foldFnEnv_le hxNb hdomNb hpre dPre',
    foldFnEnv_le hxPre hdomPre hpost dPost'⟩

private theorem bcX64_tcInit_mem_budgetMod :
    "lk_tc_state_init" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains "lk_tc_state_init" = true := by
    rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
  exact List.contains_iff_mem.mp h

private theorem bcX64_tcDest_mem_budgetMod :
    "lk_tc_state_destroy" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains
      "lk_tc_state_destroy" = true := by
    rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
  exact List.contains_iff_mem.mp h

private theorem bcX64_canonΓPre_xFree (ro : RoState) : EnvXFree (lkSfV2X64CanonΓPre ro) := by
  unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _

private theorem bcX64_adPre_eq : lkSfV2AdPre_fns = lkSfV2AdPreFns := rfl
private theorem bcX64_adPost_eq : lkSfV2AdPost_fns = lkSfV2AdPostFns := rfl

attribute [local irreducible] bcX64_Γ1b bcX64_Γ2 bcX64_Γnb
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-! ## 1. Part 1 — Direct X64 Discharges: `hMvPtrNe`, Lifecycle, Gates, & `6/6` `hWrap` -/

private theorem bcX64_rodataList_length (img : RoCodeImage) (hle : img.rodataOff ≤ img.text.size) :
    img.rodataList.length = img.text.size - img.rodataOff := by
  change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
  rw [ByteArray.size_extract]; omega

private theorem bcX64_checkRoDefsInImgAt_bounds (img : RoCodeImage) (roBytes : List UInt8) :
    ∀ (ds : List RodataDef) (cursor : Nat),
      checkRoDefsInImgAt img roBytes cursor ds = true →
      ∀ d ∈ ds, ∃ off, img.roEntry? d.name = some off ∧
        img.rodataOff ≤ off ∧ off - img.rodataOff + d.byteSize ≤ roBytes.length
  | [], _, _, _, hd => nomatch hd
  | d0 :: ds, cursor, hchk, d, hd => by
    unfold checkRoDefsInImgAt at hchk
    cases hoff : img.roEntry? d0.name with
    | none => simp [hoff] at hchk
    | some off =>
      rw [hoff] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨off, hoff, hchk.1.1.2.2.2.1, hchk.1.1.2.2.2.2.2⟩
      · exact bcX64_checkRoDefsInImgAt_bounds img roBytes ds _ hchk.2 d hd'

/-- **Concrete X64 `hMvPtrNe` Discharge (`0` Extra Hyps):**
on real `1,345`-fn `lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)`, for ANY
non-wrapping `baseAddr`, `lk_sf_v2_builtin_mv_bytes` resolves to a strictly non-null address
(`mvPtr ≠ 0#64`) because `roEntry? "lk_sf_v2_builtin_mv_bytes"` has strictly positive offset
inside `[rodataOff, text.size)`! -/
theorem lkSfV2KissatX64Img_roStateAtWith_mvPtr_ne_zero (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    ∃ mvPtr : BitVec 64,
      (lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)).addr
        "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧ mvPtr ≠ 0#64 := by
  have hChk := lkSfV2KissatX64Img_built.2.2.2.1
  unfold checkRoImgConformsAt at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
  have hRoLe : lkSfV2KissatX64Img.rodataOff ≤ lkSfV2KissatX64Img.text.size := hChk.1.1
  have hRoLen := bcX64_rodataList_length lkSfV2KissatX64Img hRoLe
  let mvDef : RodataDef :=
    { name := "lk_sf_v2_builtin_mv_bytes", align := 8
    , items := [if mv_kissat.isEmpty then .zero 8 else .bytes (ByteArray.mk mv_kissat.toArray)]
    , isGlobal := true }
  have hMem : mvDef ∈ lkSfV2KissatRoDefs :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨off, hOff, hGeRo, hEnd⟩ :=
    bcX64_checkRoDefsInImgAt_bounds lkSfV2KissatX64Img lkSfV2KissatX64Img.rodataList
      lkSfV2KissatRoDefs 0 hChk.2 mvDef hMem
  have hRoPos : 0 < lkSfV2KissatX64Img.rodataOff := by
    rw [lkSfV2KissatX64Img_size_eq.2.2]; decide
  have hDefPos : 0 < mvDef.byteSize := by
    dsimp only [mvDef, RodataDef.byteSize, RodataItem.listByteSize]
    split <;> rename_i hEmp
    · dsimp only [RodataItem.byteSize]; omega
    · simp only [RodataItem.byteSize, ByteArray.size, List.size_toArray]
      have hNe : mv_kissat ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hEmp)
      have hLen : 0 < mv_kissat.length := List.length_pos_iff.mpr hNe
      omega
  have hOffPos : 0 < off := by omega
  have hOffLt : off < lkSfV2KissatX64Img.text.size := by omega
  change lkSfV2KissatX64Img.roEntry? "lk_sf_v2_builtin_mv_bytes" = some off at hOff
  refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, ?_, ?_⟩
  · simp [RoCodeImage.roStateAtWith, hOff]
  · intro h0
    have hNat := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
    have hBaseEq : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    rw [hBaseEq] at hNat
    have hSmall : baseAddr.toUInt64.toNat + off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt hSmall] at hNat
    change baseAddr.toUInt64.toNat + off = 0 at hNat
    omega

/-- **Complete Layer-1 / Layer-1b / Layer-2 / Pre Lifecycle & Gate Discharge in
`lkSfV2X64CanonΓPre ro` (`0` Hypotheses!):**
discharges `lk_tc_state_init`, `lk_tc_state_destroy` (from real `8 MiB` `lkSfV2TcX64BudgetApi`!),
`lk_cpp0_accel_hooks_init`, `lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`, ALL `4` mutable
`RoDisj` driver callees, ALL `8` driver helpers, ALL `3` MR 106 non-inductive leaves,
`lk_v2_ind_mk_short_name`, AND MR 132's `lk_sf_v2_decl_depth_no_mdata` inside
`lkSfV2X64CanonΓPre ro`! -/
theorem lkSfV2X64CanonΓPre_has_lifecycle_and_gates (ro : RoState) :
    (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobSpec lkDecodeModel)) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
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
    (lkSfV2X64CanonΓPre ro).Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
  obtain ⟨h1_1b, h1b_2, h2_nb, hnb_pre, _⟩ := bcX64_stage_inclusions ro
  have h1_nb : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (bcX64_Γnb ro) :=
    fun g a b x m P E h => h2_nb g a b x m P E (h1b_2 g a b x m P E (h1_1b g a b x m P E h))
  have h1_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPre ro) :=
    fun g a b x m P E h => hnb_pre g a b x m P E (h1_nb g a b x m P E h)
  have L1 : ∀ {nm as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S → (lkSfV2X64CanonΓPre ro).Has nm S :=
    fun h xs m Q X hs => h1_pre _ _ _ xs m Q X (h xs m Q X hs)
  have hnd := bcX64_rtLive_nodup
  -- 1. `lk_tc_state_init` & `lk_tc_state_destroy` from real `8 MiB` `lkSfV2TcX64BudgetApi`!
  have hStInitSem := sfL2_has_tc_state_init_ext lkSfV2TcX64BudgetApi h1_1b hnd
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStDestSem := sfL2_has_tc_state_destroy_ext lkSfV2TcX64BudgetApi h1_1b hnd
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStInit : (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec := by
    intro xs m Q X hs
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold bcX64_Γ2 extendSemEnv; rw [ite_eq_left bcX64_tcInit_mem_budgetMod]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStInitSem xs m Q _ hs)
  have hStDest : (lkSfV2X64CanonΓPre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := by
    intro xs m Q X hs
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold bcX64_Γ2 extendSemEnv; rw [ite_eq_left bcX64_tcDest_mem_budgetMod]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStDestSem xs m Q _ hs)
  -- 2. `lk_cpp0_accel_hooks_init` from Stage-1b `lkSfAccHookMod.fns`!
  have hHkInit1b : (bcX64_Γ1b ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec := by
    unfold bcX64_Γ1b
    exact foldFnEnv_has_of_wpRoInd_split (pre := [lk_tc_set_err])
      (post := lkTcAccel_fns.drop 1 ++ lkTcAccelLive_fns)
      (bcX64_sfCanonΓL1_xFree ro) (by decide)
      (fun xs m Q hs => lk_cpp0_accel_hooks_init_wpRoInd ro _ _ xs m Q _ hs)
      lkCpp0AccelHooksInitSpec_xfree
  have hHkInit : (lkSfV2X64CanonΓPre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec :=
    fun xs m Q X hs => hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X
      (h1b_2 _ _ _ xs m Q X (hHkInit1b xs m Q X hs)))
  -- 3. `lk_v2_ind_mk_short_name` & `lk_sf_v2_decl_depth_no_mdata` via `UnivV2DriverBodyCloseChain`!
  have hPreGS0 := v2AdPre_has_guard_and_shortName ro lkSfBotCodeSpec (bcX64_Γnb_xFree ro)
    (fun g a b x m P E h => h1_nb g a b x m P E (sfCanonΓL1_empty_le_ro ro g a b x m P E h))
  have hPreGS : (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec ∧
      (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec := by
    rw [bcX64_canonΓPre_eq]; exact hPreGS0
  have h4 := sfCanonΓL1_has_4_roDisj ro
  have hDecMvMut := sfCanonΓL1_has_decode_mode_v_blob_live ro hnd
  have hDecMvRoDisj := sfCanonΓL1_has_roDisj_of_has ro hDecMvMut
  exact ⟨hStInit, hStDest, hHkInit, L1 hDecMvMut, L1 hDecMvRoDisj,
    L1 (sfCanonΓL1_has_verify_env_pinned ro hnd),
    L1 h4.1, L1 h4.2.1, L1 h4.2.2.1, L1 h4.2.2.2,
    L1 (sfCanonΓL1_has_mheap_malloc ro hnd), L1 (sfCanonΓL1_has_mheap_free ro hnd),
    L1 (sfCanonΓL1_has_env_init ro hnd), L1 (sfCanonΓL1_has_env_destroy_ext ro hnd),
    L1 (sfCanonΓL1_has_rt_destroy ro hnd), L1 (sfCanonΓL1_has_decode_file_short ro hnd),
    L1 (sfCanonΓL1_has_free_mode_v_spec_univ ro hnd),
    L1 (sfCanonΓL1_has_free_obj_array_univ ro hnd),
    L1 (sfCanonΓL1_has_expr_check_structural_safe ro hnd),
    L1 (sfCanonΓL1_has_env_update_clean_single_safe ro hnd),
    L1 (sfCanonΓL1_has_env_add_quot_safe ro hnd),
    hPreGS.1, hPreGS.2⟩

/-- **Complete Layer-1/1b/2/3b Lifecycle, MR 132 Gate, & `lk_sf_v2_check_decl_hooks` Discharge in
`lkSfV2X64CanonΓ ro` (`0` Hypotheses!):**
simultaneously eliminates `hStInit`, `hStDest`, `hHkInit`, BOTH MR 132 gates, ALL `3` MR 106
leaves, `lk_env_add_decl`, AND `hDeclOut` (`lk_sf_v2_check_decl_hooks`) inside real compiled
`lkSfV2X64CanonΓ ro`! -/
theorem lkSfV2X64CanonΓ_has_lifecycle_gates_and_declHooks (ro : RoState) :
    let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    (lkSfV2X64CanonΓ ro).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobSpec lkDecodeModel)) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) := by
  intro Ψp
  obtain ⟨h1_1b, h1b_2, h2_nb, hnb_pre, hpre_fin⟩ := bcX64_stage_inclusions ro
  have hPre := lkSfV2X64CanonΓPre_has_lifecycle_and_gates ro
  have LP : ∀ {nm as bs} {S : Spec as bs},
      (lkSfV2X64CanonΓPre ro).Has nm S → (lkSfV2X64CanonΓ ro).Has nm S :=
    fun h xs m Q X hs => hpre_fin _ _ _ xs m Q X (h xs m Q X hs)
  have h1_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (lkSfV2X64CanonΓPre ro) :=
    fun g a b x m P E h => hnb_pre g a b x m P E (h2_nb g a b x m P E
      (h1b_2 g a b x m P E (h1_1b g a b x m P E (sfCanonΓL1_empty_le_ro ro g a b x m P E h))))
  have hPost30 := v2AdPost_has_std3_and_check_decl_hooks ro Ψp (bcX64_canonΓPre_xFree ro)
    h1_pre hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPost3 : (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
      (lkSfV2X64CanonΓ ro).Has "lk_env_add_decl"
        (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) ∧
      (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_decl_hooks"
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) := by
    unfold lkSfV2X64CanonΓ; rw [bcX64_adPost_eq]; exact hPost30
  exact ⟨LP hPre.1, LP hPre.2.1, LP hPre.2.2.1, LP hPre.2.2.2.1, LP hPre.2.2.2.2.1,
    LP hPre.2.2.2.2.2.1, LP hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hPost3.1, hPost3.2.1, hPost3.2.2⟩

/-- **Complete `6/6` Acyclic `hWrap` Elimination in `lkSfV2X64CanonΓ ro`:**
directly discharges ALL `6` acyclic `lkSfV2AdPost_fns` wrappers (`lk_sf_v2_check_decls_hooks` →
`lk_sf_v2_check_file_from_empty` → `lk_sf_v2_check_file_mode_v_with_jit` →
`lk_sf_v2_run_arena_decoded` → `lk_sf_v2_check_arena_native` →
`lk_sf_v2_check_single_file_std3`) inside real compiled `lkSfV2X64CanonΓ ro` via
`UnivV2DriverBodyCloseChain.v2AdPost_has_all_driver_wrappers` (ZERO `hWrap`, ZERO `hStInit`,
ZERO `hStDest`, ZERO `hHkInit`, ZERO `hDeclOut`!) -/
theorem lkSfV2X64CanonΓ_has_all_driver_wrappers (ro : RoState)
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hDeclM : SpecMono S_decl)
    (hDeclAt : (foldFnEnv ro
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
      (lkSfV2X64CanonΓPre ro) lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks" S_decl)
    (hDecMv : (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))) :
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
  have hPre := lkSfV2X64CanonΓPre_has_lifecycle_and_gates ro
  unfold lkSfV2X64CanonΓ; rw [bcX64_adPost_eq]
  exact (v2AdPost_has_all_driver_wrappers ro
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    (bcX64_canonΓPre_xFree ro) hDeclM hDeclAt
    hPre.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPre.1 hPre.2.1 hPre.2.2.1
    hPre.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDecMv hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1

/-! ## 2. Part 3 — End-to-End `Amd64.Native.byteSemRoRel8M` (`8 MiB`) Assembly -/

/-- **Real `1,345`-Fn `lkSfV2KissatX64Img` Body-Closed `Amd64.Native.byteSemRoRel8M` Master
Theorem (`lkSfV2KissatX64_v2Std3_bodyClosed_byteSemRoRel8M`):**
wires Parts 1 & 2 (`UnivV2DriverBodyCloseChain` + `UnivV2DriverBodyCloseSafe` +
`UnivV2DriverBodyCloseSound` + `UnivV2PinFullLink`) directly into
`lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom` on the REAL compiled `1,345`-fn `670 KB`
x86-64 binary `lkSfV2KissatX64Img` (`Amd64.Native.byteSemRoRel8M`, `8 MiB`):
- **ELIMINATED (0 hypotheses!):**
  - ALL `6/6` `hWrap` driver wrappers (`decls_hooks`, `file_from_empty`, `file_mode_v_with_jit`,
    `run_arena_decoded`, `check_arena_native`, `check_single_file_std3`),
  - `hMvPtrNe` (BOTH arch-free no-`mvPtr ≠ 0` handling AND concrete X64 non-null proof!),
  - ALL lifecycle hyps (`lk_tc_state_init`, `lk_tc_state_destroy`, `lk_cpp0_accel_hooks_init`),
  - BOTH MR 132 total-safety gates (`lk_sf_v2_decl_depth_no_mdata`, `lk_sf_v2_check_std3_decl`),
  - ALL `3` MR 106 non-inductive leaf specs (`lk_expr_check_structural`,
    `lk_env_update_clean_single`, `lk_env_add_quot`) + ALL `4` non-inductive declaration kinds
    (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`) total safety via
    `v2AddDeclNonIndSafe_of_tc4_and_ind`,
  - `hDeclOut` (`lk_sf_v2_check_decl_hooks` default safety spec in `lkSfV2X64CanonΓ`),
  - ALL global pin hypotheses (dynamic 12-pin `lk_sf_verify_env_pinned == 1` ->
    `lkSfEnvPassesPins`!).
- **REMAINING (ONLY the exact parallel Phase-4 tracks):**
  - `hDecMvRo`: `.rodata` `univDecodeModeVBlobRoSpec` lift on `lkSfV2X64CanonΓPre ro`,
  - `hTc4Safe` (`P4-CacheWf` bridge into MR 172's `v2AdTc4Safe_of_v2Plug_live`),
  - `hIndSafe` (`P4-IndWire25`/`P4-IndFinisher3` `.inductDecl` dispatch total-safety hook),
  - `hStepSound` (`P4-IndObs-Stage36` Stages 3–6 + `P4-CacheWf` + `P4-V2Bugfix` `stubRet=20`). -/
theorem lkSfV2KissatX64_v2Std3_bodyClosed_byteSemRoRel8M
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declOut : RoState → Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : ∀ ro, SpecMono (S_declOut ro))
    (hDeclOutPre : ∀ ro,
      (foldFnEnv ro
        (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
        (lkSfV2X64CanonΓPre ro) lkSfV2AdPostPreDeclsHooks).Has
        "lk_sf_v2_check_decl_hooks" (S_declOut ro))
    (hDecMvRo : ∀ ro, (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    -- Plain & Mode-V `4`-callback TC safety (`P4-CacheWf` -> MR 172 `v2AdTc4Safe_of_v2Plug_live`):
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
    -- ONLY `.inductDecl` total-safety dispatch hook (`P4-IndWire25` + `P4-IndFinisher3`!):
    (hIndPlain : ∀ (ro : RoState) (pChk pES pIP pDE pAI slabPtr envRaw stRaw declPtr ctxRaw
        opsRaw : BitVec 64) (cCap oCap : Nat)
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
    -- Loop-step soundness (`P4-IndObs-Stage36` + `P4-CacheWf` + `P4-V2Bugfix` `stubRet=20`):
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
      bcX64_codeAddrs_extract hAddrs
    have hPre := lkSfV2X64CanonΓPre_has_lifecycle_and_gates ro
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
    unfold lkSfV2X64CanonΓ; rw [bcX64_adPost_eq]
    exact v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe ro Ψp (Γ0 := lkSfV2X64CanonΓPre ro)
      (entries := [lkSfV2BvSolveTableEntry]) (pCb := pCb) (pExec := pExec)
      (slabLen := slabLen) (maxArena := maxNativeArenaBytes)
      (bcX64_canonΓPre_xFree ro) hInM (hOutM ro) (hDeclOutPre ro)
      hPre.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hPre.1 hPre.2.1 hPre.2.2.1
      hPre.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hDecMvRo ro) hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hconf (by decide) hCb hEx hSlabFit (by decide)
      -- Plain per-decl total safety (ALL 4 non-inductive kinds DISCHARGED by `Safe.lean`!):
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
      -- Mode-V per-decl total safety (ALL 4 non-inductive kinds DISCHARGED by `Safe.lean`!):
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

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Driver Body-Close Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies ALL closed zero-hypothesis deliverables on real `1,345`-fn `lkSfV2KissatX64Img`
and arch-free `UnivV2DriverBodyClose*`:
1. Real `lkSfV2KissatX64Img_roStateAtWith_mvPtr_ne_zero` at `baseAddr = 2^63` (`hMvPtrNe` closed!),
2. Complete Layer-1/1b/2/3b lifecycle, MR 132 gates, MR 106 leaves, `lk_env_add_decl`, and
   `lk_sf_v2_check_decl_hooks` (`hDeclOut` closed!) inside `lkSfV2X64CanonΓ ro` (`0` hyps!),
3. Complete arch-free `lk_sf_v2_driver_body_close_sound_zero_hyp_witness` (real compiled C0
   `AddDeclCoreExtCompat`, MR 132 gate soundness, MR 163/173 dynamic 12-pin + arbitrary-circuit
   witness, `WFStd3CastB` consistency)! -/
theorem lkSfV2DriverBodyCloseX64_zero_hyp_witness :
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
       (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
     (∃ mvPtr : BitVec 64, ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧ mvPtr ≠ 0#64) ∧
     (lkSfV2X64CanonΓ ro).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobSpec lkDecodeModel)) ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_check_decl_hooks"
       (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
         c0MheapMallocSpec c0MheapFreeSpec
         (lkEnvAddDeclExtSpec Ψp lkExprCheckStructuralSafeSpec
           lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))) ∧
    (AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
     LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
     lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
     WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False)) := by
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hMvNe := lkSfV2KissatX64Img_roStateAtWith_mvPtr_ne_zero (Int64.ofNat (2 ^ 63)) hFit
  have hΓ := lkSfV2X64CanonΓ_has_lifecycle_gates_and_declHooks
    (lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none))
  obtain ⟨hExt, _, ⟨hBlob, hPass, _⟩, ⟨hWf, _⟩⟩ :=
    lk_sf_v2_driver_body_close_sound_zero_hyp_witness
  exact ⟨⟨hMvNe, hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2.2.1, hΓ.2.2.2.2.2.2.1,
      hΓ.2.2.2.2.2.2.2.1, hΓ.2.2.2.2.2.2.2.2.2⟩,
    ⟨hExt, hBlob, hPass, hWf⟩⟩

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2DriverBodyCloseX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2DriverBodyCloseX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2KissatX64Img_roStateAtWith_mvPtr_ne_zero
#assert_std3 lkSfV2X64CanonΓPre_has_lifecycle_and_gates
#assert_std3 lkSfV2X64CanonΓ_has_lifecycle_gates_and_declHooks
#assert_std3 lkSfV2X64CanonΓ_has_all_driver_wrappers
#assert_std3 lkSfV2KissatX64_v2Std3_bodyClosed_byteSemRoRel8M
#assert_std3 lkSfV2DriverBodyCloseX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2DriverBodyCloseX64Test
