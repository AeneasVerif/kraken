/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksAlign
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksCtx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 3a: `.thmDecl` Step Helpers & `Γ17` Bundle
  (`SingleFile/UnivV2LiveKissatDeclHooksStepBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides the reusable `.thmDecl` step infrastructure consumed by
`UnivV2LiveKissatDeclHooksStep` (`kf_addDecl_thm_liveKissat_noStore_sound`):
1. **`kfs_ctx_*` runtime helpers**: `KfCtxGenPreInv` `MsStep`/`RcReachMs` monotonicity,
   `LkLiveHeapInv` extraction, `lk_dec`, `lk_env_check_name_local`, structural expr checks,
   and `opsRaw` error-slot updates.
2. **`kfs_lean_add_thm_split_wp`**: split-spec WP for `lean__add_thm` separating pre-store
   verification (`lean__check_constant_val`, `lean__add_decl_tc_is_prop`,
   `lean__check_val_has_type`) from `lean__env_store_const`.
3. **`kfs_claimRet_eq_20_of_defEq` & `kfs_pack_ctxPre_from_runMem`**: derives `claimRet = 20`
   from `IsDefEqCastB` on `kfUnsatCallVExpr` and packs `v2AdAlignRunMem` (with `kfMvBlkHookInv`)
   into `KfCtxPreInv`.
4. **`kfsPreThmFns` & `kfs_preThm_bundle`**: builds the `17`-fn prefix `Γ17` conjoining Track A
   (`v2AdAlignRunMem` + `kfSafe_ad4_align_pin`) and Track B (`KfCtxPreInv` + live Kissat HIT)
   via `v2Obs_foldFnEnv_conj` for downstream `lk_env_add_decl` assembly.
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatDeclHooksStepBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksStepBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkFieldGetSpec_mono)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivDeclStepTotalSafeEnvBase (lkEnvFindSlot_none_not_in sfCanonΓL1_has_env_contains_local
  sfCanonΓL1_has_env_add_const_local sfCanonΓL1_has_env_invalidate_clean
  sfCanonΓL1_has_list_head sfCanonΓL1_has_list_tail)
open UnivArenaDriverWpModeV (sfCanonΓL1_has_name_eq_ro)
open UnivDeclStepTotalSafeAddDeclBase (lkCheckNameLocalSpec lkCheckNameLocalSpec_mono
  lkTcIsPropExtSpec lkTcIsDefEqExtSpec lean__add_decl_tc_is_prop_ext_wp
  lean__add_decl_tc_is_def_eq_ext_wp sfCanonΓL1_has_quot_err_of_env_rc)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpBase (lkEnvEntryToSlot lkEnvEntriesMem_eq_slots)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LkHeapNoDanglingH)
open UnivTcTotalTermBase (MsStep RcReachMs SfMemSafeCachesWf
  sfMemSafeCachesWf_mono_on sfMemSafeCachesWf_extFramed)
open UnivTcTotalTermEnv (AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapStrictSub_to_mpzOnReach allocMapUnion_none_iff)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  liveNameIn_mask_iff rcReachMs_mask_iff msStep_mask)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivArenaSnapWpBase (sfEnvAddConstLocalSpec sfEnvAddConstLocalSpec_mono)
open UnivArenaSnapWpCleanCore (sfEnvUpdateCleanSingleGenSpec sfEnvUpdateCleanSingleGenSpec_mono
  sfCanonΓL1_has_env_update_clean_single_gen)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2CapstoneWireInd2Lctx (sfCanonΓL1_has_v2_expr_check_structural)
open UnivV2PinDynSem (lkSfEnvPassesPins kwPinSpecs kissatWorkCap8K trNatLit_inj_of_envModel)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (sfV2AdBridge_extFramed_pre)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_strictSub)
open UnivV2SimpleIndSafeSpecs (v2ExprCheckStructSpec v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2LeanCheckConstantValSpec
  v2LeanCheckValHasTypeSpec v2TcExprCallSpec)
open UnivV2LoopAlignDriverLoopStepBase (dl_envPin dl_ed_split_pin dl_tc_cacheBufs_mem
  dl_tc_mem_base dl_cell64_base dl_ctx_to_region40 dl_ops_to_region56 dl_reg_join)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsEnvAll_to_conj
  v2ObsCodeSpecMono v2ObsCodeSpecAll v2Obs_foldFnEnv_postMono v2Obs_foldFnEnv_all
  v2Obs_envXFree_to_xMono)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks lkSfV2AdPostPreDeclHooks_wf)
open UnivV2GfNonIndCloseWalk
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches)
open UnivV2KissatSoundCbRecog (SfNativeBinTableExactMem)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatToCicBase (V2KissatPinnedEnvRecsOk)
open UnivV2LiveKissatFileBase
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatDeclHooksSafe
open UnivV2LiveKissatDeclHooksSafeAd4 (kfMvBlkHookInv)
open UnivV2LiveKissatDeclHooksCtx
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. `KfCtxGenPreInv` Runtime Helpers -/

private theorem sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (P ⋆ Q) m) (hp : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp h
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hp m1 h1)

private theorem kfs_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1

private theorem kfs_ctx_live_mask {P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
    le pad oldErr lkenv R_env rawBase envPin extInv H R A F m}
    (h : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m) :
    LkHeapNoDanglingH H ∧ ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, H_sub, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, hHeq,
    _, _, _, _, _, _, _, _, _, hSub, _, _, _, _, hwf, hnd, _, _, _, _, _, hLive, _, _, _, hmem⟩
  subst hHeq
  refine ⟨UnivMpzBoundLeReach.lkHeapMaskTwoZone_noDangling hSub hwf hnd
    (kfs_payWf (by fperm hmem)), fun q hq => ?_⟩
  have hqTot : rcSupp (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p +
      rcUnit ngPfx p) + R_ext p) + rcFull R_env R p) q := by
    unfold rcSupp at hq ⊢; dsimp only; omega
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
      (Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))

public theorem kfs_ctx_msStep_trans {P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
    le pad oldErr lkenv R_env rawBase envPin extInv H H1 H2 R A F m}
    (h : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) : MsStep R_env R H H2 :=
  let ⟨hnd, hL⟩ := kfs_ctx_live_mask h; UnivTcTotalTermBase.msStep_trans hnd hL h01 h12

public theorem kfs_ctx_msStep_trans_add1 {P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
    le pad oldErr lkenv R_env rawBase envPin extInv H H1 H2 R x A F m}
    (h : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H (rcAdd1 R x) A F m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) : MsStep R_env R H H2 :=
  let ⟨hnd, hL⟩ := kfs_ctx_live_mask h
  UnivTcTotalTermBase.msStep_trans hnd (fun q hq => hL q (by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)) h01 h12

public theorem kfs_ctx_rcReachMs_step {P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
    le pad oldErr lkenv R_env rawBase envPin extInv H H1 R A F m p}
    (h : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hst : MsStep R_env R H H1) (hp : RcReachMs R_env R H p) : RcReachMs R_env R H1 p :=
  let ⟨hnd, hL⟩ := kfs_ctx_live_mask h; UnivTcTotalTermBase.rcReachMs_step hnd hL hst hp

public theorem kfs_ctx_liveHeapInv {P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
    le pad oldErr lkenv R_env rawBase envPin extInv H R A F m}
    (hPre : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m) :
    ∃ H_real, LkLiveHeapInv rt H_real m ∧
      (∀ p e, LiveExprIn H p e → LiveExprIn H_real p e) ∧
      (∀ p n, LiveNameIn H p n → LiveNameIn H_real p n) ∧
      (∀ p l, LiveLpsIn H p l → LiveLpsIn H_real p l) ∧
      (∀ p tag objs sc, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
        LkTwoZoneCtor H_real LkPersistMap.empty p tag objs sc) := by
  rcases hPre with ⟨_, _, _, _, _, _, _, _, _, H_sub, H_real, _, _, _, _, _, _, _, hHeq, _, _, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, hm0⟩
  have hle := UnivMpzBoundLeBase.lkHeapStrictSub_le hSub
  refine ⟨H_real, lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hcsSz,
    fun p e h => liveExprIn_mono hle (liveExprIn_mask_iff.mp (hHeq ▸ h)),
    fun p n h => liveNameIn_mono hle (liveNameIn_mask_iff.mp (hHeq ▸ h)),
    fun p l h => liveLpsIn_mono hle (liveLpsIn_mask_iff.mp (hHeq ▸ h)),
    fun p t o s h => by
      rcases UnivMpzBoundLeReach.lkTwoZoneCtor_mask_iff.mp (hHeq ▸ h) with
        ⟨h1, h2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
      · obtain ⟨ob', hob', hp', ht', ho', _⟩ := hle p ob trivial hob
        exact ⟨h1, h2, Or.inl ⟨ob', hob', by rw [ht', ht], by rw [ho', ho], by rw [hp', hp]⟩⟩
      · cases hpe⟩

public theorem kfs_ctx_dec_gen {P_cache}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPmono : ∀ {H1 H2 R_pin R_tot cs},
      (∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_tot q) →
      (∀ q, 0 < R_pin q → 0 < R_tot q) →
      SfMemSafeCachesWf H1 R_pin cs →
      LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H2 → P_cache H1 cs → P_cache H2 cs)
    (hPre : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H (rcAdd1 R x) A F m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64), MsStep R_env R H H' →
      KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
        lkenv R_env rawBase envPin extInv H' R A F m' → ∀ rv, Q (rv, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hCache, hmCO, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
  let R_tot0 : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
  have hReq : (fun p => R_loc p + rcFull R_env (rcAdd1 R x) p) = rcAdd1 R_tot0 x := by
    funext p; dsimp only [R_tot0, rcAdd1, rcFull]; split <;> omega
  have hAlg0 : LkAlgHeapInvLe 0 H_real (rcAdd1 R_tot0 x) :=
    hReq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrAll := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64)
    (envP := envP) (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx) (R_rest := emp)
    hRaw (extFramed hmExt) hcsWf hFrA
  refine lkAlgLe_dec
    (F := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps)
    (fun q c hq mx hmx => hFrAll q c hq mx (by fperm hmx))
    hAlg0 (by fperm hm0) fun rv H1 m1 hle hsub hAlg1 hm1 => ?_
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by rw [hReq]; dsimp only [rcSupp, rcAdd1] at hq ⊢; omega)
  have hEnv1 : lkEnvLiveMemVerCov H1 R_env envP envVer lkenv mEnv :=
    lkEnvLiveMemVerCov_mono_on hnd
      (fun q hq => hLive0 q (by dsimp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega))
      (hle.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega)) hmEnv
  have hExt1 : extInv H1 R_ext A_ext mExt :=
    extMono (hle.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega)) hmExt
  have hcsWf1 : SfMemSafeCachesWf H1 R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd
      (fun q hq => hLive0 q (by dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega))
      (hle.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega)) hcsWf
  have hCache1 : P_cache H1 cs :=
    hPmono (R_tot := R_tot0) (fun q hq => by dsimp only [R_tot0, R_loc]; omega)
      (fun q hq => by dsimp only [R_tot0, R_loc]; omega) hcsWf hle hCache
  have hng1 : LiveNameIn H1 ngPfx pfxNm :=
    liveNameIn_mono_on (hle.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot0, R_loc, rcUnit] at hq ⊢; omega))
      (heapClosed_reach _ _) (TwoZoneReach.root (by rw [ite_eq_left rfl]; omega)) hng
  have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_tot0) := by
    refine ⟨hAlg1.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
    obtain ⟨o0, h0, heqP⟩ := hsub p o hp
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hBackAll : ∀ q, HeapReach H1 (rcSupp R_tot0) q → HeapReach H_real (rcSupp R_tot0) q := by
      intro q hq; induction hq with
      | root hrt => exact TwoZoneReach.root hrt
      | step _ hedge ih =>
        refine TwoZoneReach.step ih ?_
        rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', hot', _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox0, hox0, ht' ▸ ht, hot' ▸ hot,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', _, _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox0, ac, hox0, ht' ▸ ht,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
    have hr0 : HeapReach H_real (rcSupp (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q)) p :=
      heapReach_mono_root (fun q hq => by rw [hReq]; dsimp only [rcSupp, rcAdd1] at hq ⊢; omega)
        p (hBackAll p hr)
    exact hB0.2 p o0 a s d ls c hr0 h0 (heqP.symm.trans hpay)
  let H1_sub := lkHeapReachPart H1 (rcSupp R_tot0)
  have hSub1 := lkHeapReachPart_strictSub hB1
  have hSub0 : LkHeapStrictSub H_sub H_real (rcSupp R_tot0) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hq ho =>
      hSub.2.2.2 q o (heapReach_mono_root (fun p hp => by
        rw [hReq]; dsimp only [rcSupp, rcAdd1] at hp ⊢; omega) q hq) ho⟩
  have hStep1 : MsStep R_env R H (lkHeapMaskTwoZone H1_sub) := by
    rw [hHeq]
    exact msStep_mask (kfc_strictSub_msStep hSub0 hle
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega))
  exact hQ (lkHeapMaskTwoZone H1_sub) m1 hStep1
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr, mCtxOps, mF, mExt, mEnv, H1_sub, H1, cs, R_pin, R_ext,
     A_ext, ngPfx, ngIdx, pfxNm, rfl, hCache1, hmCO, hmF, hAF, hFrA, hExt1, hEnv1, hPinE, hRaw,
     hSub1, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1,
     hAlg1.2.2.2.2.1, hAlg1.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2, hcsWf1, hng1,
     hngIdx, by fperm hm1⟩ rv

public theorem kfs_ctx_checkName_thm_ok {bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {nmPtr : BitVec 64} {thmNm : LkName} {m : Mem 64} {Q : Post [i32]}
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hnm : LiveNameIn H nmPtr thmNm)
    (hQ : ∀ rc, (rc = 0#32 → lkenv.find? thmNm = none) → Q (rc, ()) m) :
    lkCheckNameLocalSpec (0#64, envP, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨_, _, _, henvNe, _, mCtxOps, _, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, hHeq, _, _, _, _, _, _, hmEnv, hPinE, _, hSub, _, _, _, _,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, _, _, _, hm0⟩
  have hAlg : LkAlgHeapInvLe 0 H_real (fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p) := ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    UnivV2AccelTcPlugRo.plug_twoZoneExt_split_goodMpz hAlg (by fperm hm0)
  obtain ⟨mRestSp, hmSp'⟩ : ∃ Rsp, (Eq mObjOk ⋆ Eq mObjBad ⋆ Rsp) m := ⟨_, by fperm hmSp⟩
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H_real q qn →
      Env.ProofsUpstreamBase.UpNameAt m q qn :=
    fun hq => UnivV2AccelTcPlugRo.plug_liveName_to_upNameAt hRoOk hBad hmpzLe hmSp' hq
  have hnmR : LiveNameIn H_real nmPtr thmNm :=
    liveNameIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveNameIn_mask_iff.mp (hHeq ▸ hnm))
  have hUpQ := hUpOf hnmR
  dsimp only [lkCheckNameLocalSpec, Env.QuotProofs.lkCps, TypeChecker.EngineWpState.lkCps,
    lkSfEnvContainsLocalSpec, lkSfEnvFindLocalSpec]
  rw [ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero),
    ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero)]
  rcases hmEnv.1 with ⟨_, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, _, hsl, hcn,
    hsnd, hcmp, hmE⟩
  have hmFull := sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmE) (by fperm hm0 : (Eq mEnv ⋆ _) m)
  unfold lkEnvStructMem at hmFull
  refine ⟨es, cap, _, by fperm hmFull, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc]; rw [ite_eq_right hloc.1] at hmE hmFull
    have hPow : (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      unfold lkEnvStructMem at hmE; exact hmEnv.2.2 cap _ (by fperm hmE) hloc.1
    have hPwf : LkEnvProbeWf (slots.map lkEnvEntryToSlot) := by
      unfold lkEnvStructMem at hmE; exact hEnvProbe mEnv hPinE es cap slots _ (by fperm hmE) hsl
    rw [lkEnvEntriesMem_eq_slots] at hmFull
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by simpa [mslots, lkEnvEntryToSlot] using hst
      obtain ⟨_, hnmI, _, _, _, _⟩ := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
      have hUpI := hUpOf hnmI
      exact ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, by simp [kns, hi', hst'],
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
    refine ⟨mslots, kns, thmNm, _, hPow.1, hPow.2, by simp [mslots, hsl], by fperm hmFull, hUpQ,
      hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns thmNm.hash thmNm (cap - 1#64)
        (thmNm.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      dsimp only
      obtain ⟨hj, hstj, _, _⟩ := UnivTcCicEnvWpBase.lkEnvFindSlot_some_props mslots kns
        thmNm.hash thmNm (cap - 1#64) cap.toNat (thmNm.hash &&& (cap - 1#64)) j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstj' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstj
      obtain ⟨_, _, _, ci, _, _, hciL, _, _⟩ := hsnd slots[j] (List.getElem_mem hj') hstj'
      have hciNe : slots[j].cinfo ≠ 0#64 := by
        cases ci <;> rcases hciL with ⟨_, hc, _⟩ <;> exact hc.1
      have hciNe' : mslots[j]!.cinfo ≠ 0#64 := by
        rw [getElem!_pos mslots j hj]; simpa [mslots, lkEnvEntryToSlot] using hciNe
      rw [ite_eq_left hciNe', ite_eq_left (by decide)]; exact hQ 2#32 fun h => by cases h
    | none =>
      dsimp only; rw [ite_eq_right (by decide)]
      refine hQ 0#32 fun _ => ?_
      cases hfnd : lkenv.find? thmNm with
      | none => rfl
      | some ci0 =>
        exfalso; obtain ⟨ent0, hent0, hst0, hnm0, _, _⟩ := hcmp thmNm ci0 hfnd
        have hNo := lkEnvFindSlot_none_not_in hloc.1 hPow.1 (by simp [hsl]) hPwf
          (fun s hs hst => by
            obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs
            have hst' : (ent.state &&& 3#64) = 1#64 := by simpa [lkEnvEntryToSlot] using hst
            obtain ⟨_, _, nm', _, hnm', hh', _, _, _⟩ := hsnd ent hent hst'
            exact ⟨nm', by simpa [lkEnvEntryToSlot] using hnm',
              by simpa [lkEnvEntryToSlot] using hh'⟩)
          (fun i hi hst => by
            have hi' : i < slots.length := by simpa [mslots] using hi
            have hst' : (slots[i].state &&& 3#64) = 1#64 := by
              simpa [mslots, lkEnvEntryToSlot] using hst
            obtain ⟨_, hnmI, _, _, _, _⟩ :=
              (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
            exact ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose,
              by simp [kns, hi', hst'], by simpa [mslots, lkEnvEntryToSlot] using hnmI⟩)
          hwf hfs (lkEnvEntryToSlot ent0) (List.mem_map.mpr ⟨ent0, hent0, rfl⟩)
          (by simpa [lkEnvEntryToSlot] using hst0)
        exact hNo (by simpa [lkEnvEntryToSlot] using hnm0)
  · rw [ite_eq_right hloc, ite_eq_right (by decide)]
    refine hQ 0#32 fun _ => ?_
    cases hfnd : lkenv.find? thmNm with
    | none => rfl
    | some ci0 =>
      exfalso; obtain ⟨ent0, hent0, _, _, _, _⟩ := hcmp thmNm ci0 hfnd
      have hpos : 0 < cap.toNat := by rw [← hsl]; exact List.length_pos_of_mem hent0
      have hc0 : cap ≠ 0#64 := fun h => by rw [h] at hpos; simp at hpos
      exact hloc ⟨hc0, hcn hc0⟩

public theorem kfs_ctx_exprStruct_ok {bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ rc m', KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
      oldErr lkenv R_env rawBase envPin extInv H R A F m' → Q (rc, ()) m') :
    v2ExprCheckStructSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hCache, hmCO, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot : BitVec 64 → Nat := fun p =>
    ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) + rcFull R_env R p
  have hv2 : v2HeapInv H_real R_tot :=
    ⟨⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩, lkHeapStrictSub_to_mpzOnReach hSub hmpzLe⟩
  have heR : LiveExprIn H_real e eE :=
    liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveExprIn_mask_iff.mp (hHeq ▸ he))
  have hReR : HeapReach H_real (rcSupp R_tot) e :=
    heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) e
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub).to_on (fun _ h => TwoZoneReach.root h) e
        (rcReachMs_mask_iff.mp (hHeq ▸ hRe)))
  have hFr := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
    (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx) (R_rest := emp)
    hRaw (extFramed hmExt) hcsWf hFrA
  refine ⟨H_real, allocMapUnion A_base A, R_tot, eE,
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps,
    hv2, heR, hReR, (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx)), by fperm hm0,
    fun rc m' hm' => hQ rc m' ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr, mCtxOps, mF, mExt, mEnv, H_sub,
      H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, hHeq, hCache, hmCO, hmF, hAF, hFrA,
      hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz,
      hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, by fperm hm'⟩⟩

public theorem kfs_ctx_noMVarFVar_ok {bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfs_ctx_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoMVarNoFVarSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left h0]; exact hQ _
  rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2]; exact hQ _
  rw [ite_eq_right h2]
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11]; exact hQ _
  rw [ite_eq_right h11]
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8; · rw [ite_eq_left hcs]; exact hQ _
  rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩

public theorem kfs_ctx_noLooseBVars_ok {bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfs_ctx_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoLooseBVarsSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left h0]; exact hQ _
  rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h2]; exact hQ _
  rw [ite_eq_right h2]
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8; · rw [ite_eq_left hcs]; exact hQ _
  rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩

public theorem kfs_ctx_opsUpdErr {P_cache}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel pChk pES pIP pDE pAI : BitVec 64}
    {le pad err0 err1 : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H' : LkHeapMap} {R' : BitVec 64 → Nat} {A : AllocMap} {F_rest : Mem 64 → Prop} {m' : Mem 64}
    (hOps48 : opsRaw + 48#64 ≠ 0#64)
    (hP : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
      err0 lkenv R_env rawBase envPin extInv H' R' A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) m') :
    ∃ R1, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err0 ⋆ R1) m' ∧
      ∀ m'', (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ R1) m'' →
        KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
          err1 lkenv R_env rawBase envPin extInv H' R' A
          (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) m'' := by
  have hCell64Uniq : ∀ {a v m1 m2}, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
    fun h1 h2 => h1.symm.trans h2
  rcases hP with ⟨h1, h2, h3, h4, h5, mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, hHeq, hC, hmCO, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hm0⟩
  rw [ite_eq_right hOps48] at hmCO
  obtain ⟨mCtx, mErr, huCE, hdCE, hmCtx, hmErr⟩ := sep_iff.mp (by fperm hmCO :
    ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF) ⋆ cell (t := i32) (opsRaw + 48#64) err0)
      mCtxOps)
  obtain ⟨mS, mF', huSF, hdSF, hmS, hmF'⟩ := sep_iff.mp hmCtx; subst hmF'
  obtain ⟨m0, m1, hu0, hd0, h0c, hm1⟩ := sep_iff.mp (by fperm hmF :
    (cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆ (cell64 (opsRaw + 16#64) pIP ⋆
      (cell64 (opsRaw + 24#64) pDE ⋆ (cell64 (opsRaw + 32#64) pAI ⋆
      (cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest)))))) mF)
  obtain ⟨m2, m3, hu2, hd2, h2c, hm3⟩ := sep_iff.mp hm1
  obtain ⟨m4, m5, hu4, hd4, h4c, hm5⟩ := sep_iff.mp hm3
  obtain ⟨m6, m7, hu6, hd6, h6c, hm7⟩ := sep_iff.mp hm5
  obtain ⟨m8, m9, hu8, hd8, h8c, hm9⟩ := sep_iff.mp hm7
  obtain ⟨m10, mRestF, hu10, hd10, h10c, hmRestF⟩ := sep_iff.mp hm9
  have hmFsp : (cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆
      (cell64 (opsRaw + 16#64) pIP ⋆ (cell64 (opsRaw + 24#64) pDE ⋆
      (cell64 (opsRaw + 32#64) pAI ⋆ (cell64 (opsRaw + 40#64) ctxRaw ⋆ Eq mRestF)))))) mF :=
    sep_iff.mpr ⟨m0, m1, hu0, hd0, h0c, sep_iff.mpr ⟨m2, m3, hu2, hd2, h2c,
      sep_iff.mpr ⟨m4, m5, hu4, hd4, h4c, sep_iff.mpr ⟨m6, m7, hu6, hd6, h6c,
        sep_iff.mpr ⟨m8, m9, hu8, hd8, h8c, sep_iff.mpr ⟨m10, mRestF, hu10, hd10, h10c, rfl⟩⟩⟩⟩⟩⟩
  have hmCOsp : (Eq mS ⋆ cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆ (cell64 (opsRaw + 16#64) pIP ⋆
        (cell64 (opsRaw + 24#64) pDE ⋆ (cell64 (opsRaw + 32#64) pAI ⋆
        (cell64 (opsRaw + 40#64) ctxRaw ⋆ Eq mRestF))))))) mCtxOps := by
    have h0 := sep_iff.mpr ⟨mCtx, mErr, huCE, hdCE,
      sep_iff.mpr ⟨mS, mF, huSF, hdSF, rfl, hmFsp⟩, hmErr⟩; fperm h0
  have hComb := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmCOsp)
    (by fperm hm0 : (Eq mCtxOps ⋆ _) m')
  refine ⟨Eq mRestF ⋆ Eq mS ⋆ LkTwoZoneExtInv rt H_real LkPersistMap.empty
    (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
    lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt,
    by fperm hComb, fun m'' hm'' => ?_⟩
  obtain ⟨mF'', mTail'', huT, hdT, hmF''sp, hmTail''⟩ := sep_iff.mp (by fperm hm'' :
    ((cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆ (cell64 (opsRaw + 16#64) pIP ⋆
      (cell64 (opsRaw + 24#64) pDE ⋆ (cell64 (opsRaw + 32#64) pAI ⋆
      (cell64 (opsRaw + 40#64) ctxRaw ⋆ Eq mRestF)))))) ⋆ _) m'')
  have hmF''Eq : mF'' = mF := by
    obtain ⟨a0, a1, ha0, _, ha0c, ha1⟩ := sep_iff.mp hmF''sp
    obtain ⟨a2, a3, ha2, _, ha2c, ha3⟩ := sep_iff.mp ha1
    obtain ⟨a4, a5, ha4, _, ha4c, ha5⟩ := sep_iff.mp ha3
    obtain ⟨a6, a7, ha6, _, ha6c, ha7⟩ := sep_iff.mp ha5
    obtain ⟨a8, a9, ha8, _, ha8c, ha9⟩ := sep_iff.mp ha7
    obtain ⟨a10, aR, ha10, _, ha10c, haR⟩ := sep_iff.mp ha9
    rw [hCell64Uniq ha0c h0c] at ha0; rw [hCell64Uniq ha2c h2c] at ha2
    rw [hCell64Uniq ha4c h4c] at ha4; rw [hCell64Uniq ha6c h6c] at ha6
    rw [hCell64Uniq ha8c h8c] at ha8; rw [hCell64Uniq ha10c h10c] at ha10
    rw [← haR, hu10] at ha10; rw [← ha10, hu8] at ha8
    rw [← ha8, hu6] at ha6; rw [← ha6, hu4] at ha4; rw [← ha4, hu2] at ha2
    rw [← ha2, hu0] at ha0; exact ha0.symm
  have hm''1 : (((Eq mS ⋆ Eq mF) ⋆ cell (t := i32) (opsRaw + 48#64) err1) ⋆
      (LkTwoZoneExtInv rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
       cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt)) m'' := by
    have h0 := sep_iff.mpr ⟨mF'', mTail'', huT, hdT, hmF''Eq.symm, hmTail''⟩; fperm h0
  obtain ⟨mCtxOps', mRest', huCO', hdCO', hmCO'sp, hmRest'⟩ := sep_iff.mp hm''1
  obtain ⟨mCtx', mErr', huCE', hdCE', hmCtx', hmErr'⟩ := sep_iff.mp hmCO'sp
  have hCtx'Eq : mCtx' = mCtx := by
    obtain ⟨s', f', hu', _, hs', hf'⟩ := sep_iff.mp hmCtx'; subst hs' hf'; exact hu'.symm.trans huSF
  have hsdCO : ∀ k, k ∈ mCtxOps' ↔ k ∈ mCtxOps := fun k => by
    rw [← huCE', ← huCE, hCtx'Eq, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    have hcd : k ∈ mErr' ↔ k ∈ mErr :=
      (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) hmErr') k).trans
        (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) hmErr) k).symm
    rw [hcd]
  have hAF' : AllocFramedIn A mCtxOps' := fun q c hq =>
    let ⟨a, b, c0, d⟩ := hAF q c hq; ⟨a, b, fun i hi => (hsdCO _).mpr (c0 i hi), d⟩
  have hFrA' : LkExtFramed A (Eq mCtxOps') := fun q c hq _ hmx =>
    hmx ▸ (hsdCO q).mpr (hFrA q c hq mCtxOps rfl)
  have hmCO' : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF ⋆
      (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) err1)) mCtxOps' := by
    rw [ite_eq_right hOps48]
    have h0 := sep_iff.mpr ⟨mCtx', mErr', huCE', hdCE',
      sep_mono (P := Eq mS) (fun _ hx => hx ▸ hmS) hmCtx', hmErr'⟩
    fperm h0
  exact ⟨h1, h2, h3, h4, h5, mCtxOps', mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hC, hmCO', hmF, hAF', hFrA', hmExt, hmEnv, hPinE, hRaw, hSub,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    by have h0 := sep_iff.mpr ⟨mCtxOps', mRest', huCO', hdCO', rfl, hmRest'⟩; fperm h0⟩

/-! ## 2. Split-Spec `lean__add_thm` & Conjoined `lk_env_add_decl` Lift -/

private theorem kfs_preThm_conj (ro : RoState) {Ψ : CodeSpecEnv} {Γ0 : Env}
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hxb : EnvXFree Γ0) (hA0 : v2ObsEnvAll Γ0)
    (fs : List Fn) (hSub : ∀ f ∈ fs, f ∈ lkSfV2AdPostPreDeclHooks) :
    v2ObsEnvConj (foldFnEnv ro Ψ Γ0 fs) :=
  v2ObsEnvAll_to_conj (v2Obs_foldFnEnv_postMono hM0 fs)
    (v2Obs_foldFnEnv_all hΨM hΨA hM0 (v2Obs_envXFree_to_xMono hxb) hA0 fs
      fun f hf => lkSfV2AdPostPreDeclHooks_wf f (hSub f hf))

private theorem kfs_guard4_split {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G) (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rw [ite_eq_right] at h; exact h
        rintro (rfl | rfl | rfl | hs') <;>
          first | exact hr rfl | exact he rfl | exact hd rfl | exact hs hs')

/-- Generalized `lean__add_thm` WP accepting arbitrary conjoined `S_chkCv`, `S_isProp`, `S_chkVal`,
and `S_store` specs (zero duplication of `lean__add_thm` body!). -/
public theorem kfs_lean_add_thm_split_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_isProp : Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32])
    (S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hCvM : SpecMono S_chkCv) (hIpM : SpecMono S_isProp)
    (hVtM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" S_isProp)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ (rt pool env decl : BitVec 64) (check : BitVec 32) (ops : BitVec 64) m Q X,
      (if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
        Q (false, 13#32, ()) m
       else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m0 =>
        if k ≠ 2#32 then Q (false, 13#32, ()) m0
        else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (tv, ()) m1 =>
          if check ≠ 0#32 then
            if ops = 0#64 then Q (false, 13#32, ()) m1
            else ∃ propFn Rp, (cell64 (ops + 16#64) propFn ⋆ Rp) m1 ∧
              if propFn = 0#64 then Q (false, 13#32, ()) m1
              else lkCps lkCtorGetSpec (tv, 0#32, ()) (fun (cval, ()) m2 =>
                lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) m3 =>
                  lkCps (lkFieldGetSpec 1) (tv, ()) (fun (val, ()) m4 =>
                    lkExpVoidCps S_chkCv (rt, pool, env, cval, 1#32, ops, ())
                      (fun e m5 => Q (false, e, ()) m5)
                      (fun m5 => lkExpBoolCps S_isProp (rt, ops, env, 1#32, ty, ())
                        (fun e m6 => Q (false, e, ()) m6)
                        (fun isP m6 =>
                          if isP = false then Q (false, 12#32, ()) m6
                          else lkExpVoidCps S_chkVal (rt, env, cval, val, 1#32, ops, ())
                            (fun e m7 => Q (false, e, ()) m7)
                            (fun m7 => lkCps S_store (rt, pool, env, decl, check, ()) Q m7) m6)
                        m5) m4) m3) m2) m1
          else lkCps S_store (rt, pool, env, decl, check, ()) Q m1) m0) m) →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body (rt, pool, env, decl, check, ops, ()) m Q X := by
  intro rt pool env decl check ops m Q X h
  dsimp [lean__add_thm]; unfold Func.wpRoInd lean__add_thm_body
  refine kfs_guard4_split h (fun hr hp => by subst hr; sym => fsteps)
    (fun _ he hp => by subst he; sym => fsteps) (fun _ _ hd hp => by subst hd; sym => fsteps)
    (fun _ _ _ hand hp => by sym => fsteps) fun h1 h2 h3 h4 h => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m (S := lkObjTagSpec) hKind
    (fun _ _ _ _ _ _ h' hi' => lkCinfoKindSpec_mono h' hi') h ?_
  clear h; rintro ⟨k, ⟨⟩⟩ _ h; dsimp only at h
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hVal (lkFieldGetSpec_mono 0) h ?_
  clear h; rintro ⟨tv, ⟨⟩⟩ _ h; dsimp only at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h; subst hops; sym => fsteps
    rw [ite_eq_right hops] at h; rcases h with ⟨propFn, Rp, hmp, hbr⟩
    by_cases hpf : propFn = 0#64; · rw [ite_eq_left hpf] at hbr; subst hpf; sym => fsteps
    rw [ite_eq_right hpf] at hbr; sym => fsteps; ftactic =>
    clear Rp hmp
    refine wpRoInd_call_m hGet (fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩) hbr ?_
    clear hbr; rintro ⟨cval, ⟨⟩⟩ _ hbr; dsimp only at hbr
    refine wpRoInd_call_m hTy (lkFieldGetSpec_mono 2) hbr ?_
    clear hbr; rintro ⟨ty, ⟨⟩⟩ _ hbr; dsimp only at hbr
    refine wpRoInd_call_m hThmV (lkFieldGetSpec_mono 1) hbr ?_
    clear hbr; rintro ⟨val, ⟨⟩⟩ _ hbr; dsimp only at hbr
    refine wpRoInd_call_m hChkCv hCvM hbr ?_
    clear hbr; rintro ⟨ok1, e1, ⟨⟩⟩ _ hbr; dsimp only at hbr
    cases ok1; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hIsProp hIpM hbr ?_
    clear hbr; rintro ⟨ok2, isP, e2, ⟨⟩⟩ _ hbr; dsimp only at hbr
    cases ok2; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr
    cases isP; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hChkVal hVtM hbr ?_
    clear hbr; rintro ⟨ok3, e3, ⟨⟩⟩ _ hbr; dsimp only at hbr
    cases ok3; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

/-! ## 2b. `claimRet = 20`, `v2AdAlignRunMem → KfCtxPreInv`, & `Γ17` Compiled Specs -/

public theorem kfs_claimRet_eq_20_of_defEq {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {claimRet : Nat}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero)) :
    claimRet = 20 := by
  have hT := kfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet
  have hReflIn : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmValV claimRet) (kfUnsatThmTypeV claimRet) :=
    .defeq (u := .zero) (by decide) hDefEq hT.2.2.2.2.2.2.1
  obtain ⟨hcl, huses, _, M, hM, _, hStdH, hDefSem, h1c⟩ :=
    UnivTcFullCicBase.wfStd3CastB_model_exists_cast Spec.Consistency.boundedHierarchy8 hTr.wf_cast
  obtain ⟨vcEq, hEqC, _, _, _⟩ := hTr.consts_tr _ _ hEqEnv.1
  have hCanEq : HasCanonicalEq Spec.Consistency.boundedHierarchy8 M :=
    (hStdH.1 (by rw [show vNameEq = lkNameToVName (lkStrName1 "Eq") from rfl, hEqC]; rfl)).1
  have hU64Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const UnivMetaIndPreserveWitness.vNameUInt64W []) (.sort (.succ .zero)) := by
    have h0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (.const UnivMetaIndPreserveWitness.vNameUInt64W []) ((VExpr.sort (.succ .zero)).instL []) :=
      .constDF hRecs.2.2.2.1.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        (VLevel.listEquiv_refl []) hRecs.2.2.2.1.2.2.2.2.2.2.2.2.1
    simpa [VExpr.instL, VLevel.inst] using h0
  have hU64Nat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const UnivMetaIndPreserveWitness.vNameUInt64W []) (.const Spec.vNameNat [])
      (.sort (.succ .zero)) :=
    .extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have hClaimTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (.const UnivMetaIndPreserveWitness.vNameUInt64W []) := by
    have hNatTy : ∀ k : Nat, HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit k) (.const Spec.vNameNat []) := fun k => by
      induction k with
      | zero =>
        exact .constDF (ls1 := []) (ls2 := []) hRecs.2.1.2.1 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) (VLevel.listEquiv_refl []) hRecs.2.1.2.2.2.2.2.2.2.1
      | succ k ih =>
        exact .appDF (.constDF (ls1 := []) (ls2 := []) hRecs.2.1.2.2.1 rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) (VLevel.listEquiv_refl [])
          hRecs.2.1.2.2.2.2.2.2.2.2.1) ih
    exact .defeq (u := .succ .zero) (by decide) (.symm hU64Nat) (hNatTy claimRet)
  have hMemU64 : Spec.Consistency.boundedHierarchy8.mem
      (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (Spec.Consistency.boundedHierarchy8.car
        (Spec.Consistency.boundedHierarchy8.USetoid 1 (by decide))) := by
    have hs := hU64Ty.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr, evalSort_inBound, VLevel.eval] using hs.2.1.sEq_mem_left hs.2.2.1
  have hMemCall : Spec.Consistency.boundedHierarchy8.mem
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (Spec.Consistency.boundedHierarchy8.car
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])) := by
    have hs := hT.2.2.2.2.1.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hMemClaim : Spec.Consistency.boundedHierarchy8.mem
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      (Spec.Consistency.boundedHierarchy8.car
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])) := by
    have hs := hClaimTy.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hReflSem := hReflIn.sound hcl huses hM hDefSem h1c
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hEvalEq : evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) []
      (kfUnsatThmTypeV claimRet) =
      @dite _ (Spec.Consistency.boundedHierarchy8.sEq
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
        (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
        (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet)))
        (Classical.propDecidable _)
        (fun _ => Spec.Consistency.boundedHierarchy8.propTrue)
        (fun _ => Spec.Consistency.boundedHierarchy8.propFalse) := by
    have hEq := hCanEq 1 (by decide) (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      hMemU64 hMemCall hMemClaim
    simpa [kfUnsatThmTypeV, VExpr.apps, evalExpr, VLevel.eval] using hEq
  have hSEqU64 : Spec.Consistency.boundedHierarchy8.sEq
      (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet)) :=
    Classical.byContradiction fun hne => by
      have hm1 := hReflSem.2.1.sEq_mem_left hReflSem.2.2.1
      rw [hEvalEq, dite_eq_right hne, SemHierarchy.propFalse, SemHierarchy.sDisc,
        Spec.Consistency.boundedHierarchy8.car_mkSetoid] at hm1
      exact Spec.Consistency.boundedHierarchy8.not_mem_empty _ hm1
  have hU64EqM : M.val UnivMetaIndPreserveWitness.vNameUInt64W [] = M.val Spec.vNameNat [] := by
    have hs := hU64Nat.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    have hEq := (Spec.Consistency.boundedHierarchy8.sEq_USetoid.mp
      (by simpa [evalExpr, evalSort_inBound, VLevel.eval] using hs.2.2.1)).2
    simpa [evalExpr] using hEq
  have hCall20M : Spec.Consistency.boundedHierarchy8.sEq (M.val Spec.vNameNat [])
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit 20)) := by
    have h20 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        kfUnsatCallVExpr (trNatLit 20) (.const Spec.vNameNat []) :=
      .defeq (u := .succ .zero) (by decide) hU64Nat hT.2.2.2.2.2.2.2.2.1
    have hs := h20.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.2.1
  rw [hU64EqM] at hSEqU64
  have hNatS := Spec.Consistency.boundedHierarchy8.isSetoid_of_mem_USetoid (hU64EqM ▸ hMemU64)
  exact trNatLit_inj_of_envModel hM hRecs.2.1
    (hNatS.sEq_trans (hNatS.sEq_symm hSEqU64) hCall20M)

private theorem kfs_ed_to_lkEnvLiveMemVerCov {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {rest : Bag} {lkenv lkenv0 : LkEnv} {mEnv : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hPin : dl_envPin ed envRaw mEnv)
    (hmEnv0 : lkEnvLiveMemVerCov H (bagAdd ed.bag rest) envRaw ed.ver lkenv0 mEnv)
    (hMatch : qi_envMatches H ed lkenv) :
    lkEnvLiveMemVerCov H (bagAdd ed.bag rest) envRaw ed.ver lkenv mEnv ∧
    (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) := by
  let slotVals : List LkEnvEntryVal := ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩
  have hMapBack : slotVals.map lkEnvEntryToSlot = ed.slots := by
    simp only [slotVals, List.map_map]; exact List.map_id' _
  rcases hPin with ⟨qi0, ug0, hQi0, hmPin⟩
  have hQi : ((qi0 &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hQi0]; exact hMatch.1
  have hSlLen : slotVals.length = ed.cap.toNat := by
    simp only [slotVals, List.length_map]
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hCapIff : ed.es = 0#64 ↔ ed.cap = 0#64 :=
    ⟨fun h => (hEnv.1.2.1 h).1, fun hc => Classical.byContradiction fun hne => by
      have hpos := (hEnv.1.2.2 hne).1; rw [hc] at hpos; simp at hpos⟩
  have hBagSlot : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    have go : ∀ (xs : List LkEnvSlot) (s : LkEnvSlot), s ∈ xs → (s.state &&& 3#64) = 1#64 →
        0 < bagOfEnvSlots xs s.name ∧ 0 < bagOfEnvSlots xs s.cinfo := by
      intro xs s; induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h hst; rcases List.mem_cons.mp h with rfl | htl
        · unfold bagOfEnvSlots; rw [ite_eq_left hst]
          dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
        · obtain ⟨a, b⟩ := ih htl hst; unfold bagOfEnvSlots
          by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; dsimp only [bagAdd]; omega
          · rw [ite_eq_right hx]; exact ⟨a, b⟩
    exact fun s hs hst => go ed.slots s hs hst
  have hSnd : ∀ ent ∈ slotVals, (ent.state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp (bagAdd ed.bag rest)) ent.name ∧
      HeapReach H (rcSupp (bagAdd ed.bag rest)) ent.cinfo ∧
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    obtain ⟨hn, hc⟩ := hBagSlot s hs hst
    exact ⟨TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega),
      TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega), hMatch.2.2.1 s hs hst⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slotVals, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hfd
    obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hMatch.2.2.2 nm ci hfd
    exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map.mpr ⟨s, hs, rfl⟩, hst, hnm, hh, hci⟩
  have hmCov : (lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs qi0 ed.tl ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug0 ⋆
      (if ed.cap = 0#64 then emp else lkEnvEntriesMem ed.es slotVals)) mEnv := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 := hCapIff.mpr hc0
      rw [ite_eq_left hc0, hes0]; rw [hes0, ite_eq_left rfl] at hmPin
      unfold lkEnvFullMem at hmPin; fperm hmPin
    · rw [ite_eq_right hc0, lkEnvEntriesMem_eq_slots, hMapBack]
      rw [ite_eq_right (mt hCapIff.mp hc0)] at hmPin
      unfold lkEnvFullMem at hmPin; fperm hmPin
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 := by
    intro nm rv hfd; obtain ⟨s, hs, hst, _, _, hci⟩ := hMatch.2.2.2 nm (.recInfo rv) hfd
    exact hEnv.2 s rv hs hst hci
  exact ⟨⟨⟨hEnv.1.1, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ug0, qi0, ed.tl, slotVals, hQi,
    hMatch.2.1, hSlLen, fun hc h0 => hc (hCapIff.mp h0), hSnd, hCmp, hmCov⟩, hmEnv0.2⟩, hRecAr⟩

private theorem kfs_allocFramed_ctxOps {ctxRaw opsRaw stRaw hooks pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {le errSlot : BitVec 32} {A_co : AllocMap} {mCO : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hA : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap))
    (hmCO : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) mCO) :
    AllocFramedIn A_co mCO ∧ LkExtFramed A_co (Eq mCO) := by
  have hmReg : (region ctxRaw cCap ⋆ region opsRaw oCap) mCO := by
    have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hmCO)
    have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm h1)
    have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
    rw [show 40 + (cCap - 40) = cCap by omega] at h3
    have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
    rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
  obtain ⟨mC, mO, huCO, hdCO, hC, hO⟩ := sep_iff.mp hmReg
  have hMemC : ∀ i, i < cCap → ctxRaw + BitVec.ofNat 64 i ∈ mC := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hC _).mpr ⟨i, hi, rfl⟩
  have hMemO : ∀ i, i < oCap → opsRaw + BitVec.ofNat 64 i ∈ mO := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hO _).mpr ⟨i, hi, rfl⟩
  have hDisjCO : ∀ i j, i < cCap → j < oCap →
      ctxRaw + BitVec.ofNat 64 i ≠ opsRaw + BitVec.ofNat 64 j := fun i j hi hj heq => by
    have h1 := hMemC i hi; have h2 := hMemO j hj; rw [heq] at h1
    have := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
    rw [← ExtHashMap.inter_eq, hdCO] at this; exact ExtHashMap.not_mem_empty this
  have hAF : AllocFramedIn A_co mCO := fun q c hq => by
    rcases hA q c hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by omega, fun i hi => by
        rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hMemC i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hA q' c' hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact hDisjCO i j hi hj
    · refine ⟨by omega, by omega, fun i hi => by
        rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hMemO i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hA q' c' hq' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact fun heq => hDisjCO j i hj hi heq.symm
      · exact absurd rfl hne
  exact ⟨hAF, UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF⟩

private theorem kfs_tcBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) :
    ∀ p cp, v2TcCacheBufs td p = some cp → ext p = some cp := by
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨mc0, mR0, _, _, hmc0, hmR0⟩ :=
    sep_iff.mp (by fperm hmT : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) mT)
  obtain ⟨mc1, mR1, _, _, hmc1, hmR1⟩ :=
    sep_iff.mp (by fperm hmR0 : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, _, _, hmc2, hmR2⟩ :=
    sep_iff.mp (by fperm hmR1 : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, _, _, hmc3, hmR3⟩ :=
    sep_iff.mp (by fperm hmR2 : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, _, _, hmc4, hmR4⟩ :=
    sep_iff.mp (by fperm hmR3 : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, _, _, hms0, hmR5⟩ :=
    sep_iff.mp (by fperm hmR4 : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, _, _, _, hms1, _⟩ :=
    sep_iff.mp (by fperm hmR5 : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) mR5)
  have hMapExt : ∀ {dm : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      dm.mem (H, ext) p mx → dm.es ≠ 0#64 → ∀ c, dm.tokEs = some c → ext dm.es = some c := by
    intro dm p mx hD hne c ht; unfold LkDecodeExprMapData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hPsetExt : ∀ {dp : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      dp.mem (H, ext) p mx → dp.es ≠ 0#64 → ∀ c, dp.tokEs = some c → ext dp.es = some c := by
    intro dp p mx hD hne c ht; unfold LkDecodeExprPsetData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
      (∀ y cy, am y = some cy → ext y = some cy) →
      (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
      ∀ y cy, (if x = 0#64 then am else
        match tok with | some v => AllocMap.insert am x v | none => am) y = some cy →
      ext y = some cy := fun am x tok hA hX y cy hy => by
    by_cases hx : x = 0#64
    · rw [ite_eq_left hx] at hy; exact hA y cy hy
    · rw [ite_eq_right hx] at hy; cases ht : tok with
      | none => rw [ht] at hy; exact hA y cy hy
      | some vx =>
        rw [ht] at hy; dsimp only at hy
        by_cases hyx : y = x
        · subst hyx; rw [AllocMap.insert_self] at hy; cases Option.some.inj hy; exact hX hx cy ht
        · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
  intro p cp hp; unfold v2TcCacheBufs at hp
  exact hStep _ td.s1.es td.s1.tokEs
    (hStep _ td.s0.es td.s0.tokEs
      (hStep _ td.c4.es td.c4.tokEs
        (hStep _ td.c3.es td.c3.tokEs
          (hStep _ td.c2.es td.c2.tokEs
            (hStep _ td.c1.es td.c1.tokEs
              (hStep AllocMap.empty td.c0.es td.c0.tokEs (fun _ _ h => by cases h)
                (hMapExt hmc0)) (hMapExt hmc1)) (hMapExt hmc2)) (hMapExt hmc3))
          (hMapExt hmc4)) (hPsetExt hms0)) (hPsetExt hms1) p cp hp

private theorem kfs_pack_extEq
    {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO rawOuter : AllocMap} {ed_i : LkDecodeEnvData}
    {td_i mvTc : LkDecodeTcStateData} {cs tcCs : UnivTcCicEnvWpInv.SfTcCaches}
    {mH mCtxOps m3 : Mem 64} {R_co : Mem 64 → Prop}
    (hCtxE : extCO ctxRaw = some cCap) (hOpsE : extCO opsRaw = some oCap)
    (hROext : ∀ q c, rawOuter q = some c → extCO q = some c)
    (hTdSub : ∀ q c, v2TcCacheBufs td_i q = some c → extCO q = some c)
    (hMvSub : ∀ q c, v2TcCacheBufs mvTc q = some c → extCO q = some c)
    (hBufEq : cs.bufLive = v2TcCacheBufs td_i) (hMvBufEq : tcCs.bufLive = v2TcCacheBufs mvTc)
    (hExtH : ∀ q c, extCO q = some c → q ∈ mH → v2TcCacheBufs mvTc q = some c ∨ rawOuter q = some c)
    (hSp : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hDisjEC : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ cs.bufLive p = none)
    (hDisjBA : ∀ p,
      allocMapUnion (fun q => if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es)
        then extCO q else none) (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) cs.bufLive) p =
        none ∨
      (if p = ctxRaw ∨ p = opsRaw then extCO p else none) = none)
    (hmRegCO : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps)
    (hmCO_sep : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ Eq mCtxOps ⋆ R_co) m3)
    (hSlackIn : ∀ q,
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF) → q ∈ mCtxOps) :
    let rawBase : AllocMap := fun q =>
      if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) then extCO q else none
    let A_ext : AllocMap := allocMapUnion tcCs.bufLive rawOuter
    let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then extCO q else none
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co = extCO := by
  intro rawBase A_ext A_co
  funext q
  by_cases h1 : q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es)
  · cases hq : extCO q with
    | some c =>
      have hr : rawBase q = some c := by dsimp only [rawBase]; rw [ite_eq_left h1]; exact hq
      simp [allocMapUnion, hr]
    | none =>
      have hr : rawBase q = none := by dsimp only [rawBase]; rw [ite_eq_left h1]; exact hq
      have htc : tcCs.bufLive q = none := by
        cases h : tcCs.bufLive q with
        | none => rfl
        | some cb => have hE := hMvSub q cb (hMvBufEq ▸ h); rw [hq] at hE; cases hE
      have hro : rawOuter q = none := by
        cases h : rawOuter q with
        | none => rfl
        | some cr => have := hROext q cr h; rw [hq] at this; cases this
      have hcs : cs.bufLive q = none := by
        cases h : cs.bufLive q with
        | none => rfl
        | some cb => have hE := hTdSub q cb (hBufEq ▸ h); rw [hq] at hE; cases hE
      have hco : A_co q = none := by dsimp only [A_co]; split; · exact hq
                                     · rfl
      simp [allocMapUnion, A_ext, hr, htc, hro, hcs, hco]
  · have hr : rawBase q = none := by dsimp only [rawBase]; rw [ite_eq_right h1]
    by_cases h2 : q = ctxRaw ∨ q = opsRaw
    · cases hq : extCO q with
      | some c =>
        have hco : A_co q = some c := by dsimp only [A_co]; rw [ite_eq_left h2]; exact hq
        have hba := (hDisjBA q).resolve_right (by dsimp only [A_co] at hco; rw [hco]; simp)
        change (match allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) q with
          | some x => some x | none => A_co q) = some c; rw [hba, hco]
      | none =>
        exfalso; rcases h2 with rfl | rfl
        · rw [hCtxE] at hq; cases hq
        · rw [hOpsE] at hq; cases hq
    · have hco : A_co q = none := by dsimp only [A_co]; rw [ite_eq_right h2]
      cases hq : extCO q with
      | some c =>
        rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hTb | hHm | rfl | rfl | hOut
        · exact absurd (Or.inl rfl) h1
        · exact absurd (Or.inr (Or.inl rfl)) h1
        · exact absurd (Or.inr (Or.inr ⟨hne, rfl⟩)) h1
        · have hcs : cs.bufLive q = some c := hBufEq.symm ▸ hTb
          have hae : A_ext q = none := (hDisjEC q).resolve_right (by rw [hcs]; simp)
          simp [allocMapUnion, hr, hae, hcs]
        · rcases hExtH q c hq hHm with hMb | hRo
          · have htc : tcCs.bufLive q = some c := hMvBufEq.symm ▸ hMb
            simp [allocMapUnion, A_ext, hr, htc]
          · cases htc : tcCs.bufLive q with
            | some cb =>
              have hE := hMvSub q cb (hMvBufEq ▸ htc)
              rw [hq] at hE; cases Option.some.inj hE; simp [allocMapUnion, A_ext, hr, htc]
            | none => simp [allocMapUnion, A_ext, hr, htc, hRo]
        · exact absurd (Or.inl rfl) h2
        · exact absurd (Or.inr rfl) h2
        · exfalso
          have hqCO := hSlackIn q hOut
          obtain ⟨mC, mO, huCO, _, hC, hO⟩ := sep_iff.mp hmRegCO
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqCO
          have hmReg3 := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmRegCO)
            (by fperm hmCO_sep :
              (Eq mCtxOps ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ R_co)) m3)
          rcases hqCO with hqC | hqO
          · exact h2 (Or.inl (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
              (by fperm hmReg3) hCtxE hq ⟨mC, hC, hqC⟩).1)
          · exact h2 (Or.inr (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
              (by fperm hmReg3) hOpsE hq ⟨mO, hO, hqO⟩).1)
      | none =>
        have htc : tcCs.bufLive q = none := by
          cases h : tcCs.bufLive q with
          | none => rfl
          | some cb => have hE := hMvSub q cb (hMvBufEq ▸ h); rw [hq] at hE; cases hE
        have hro : rawOuter q = none := by
          cases h : rawOuter q with
          | none => rfl
          | some cr => have := hROext q cr h; rw [hq] at this; cases this
        have hcs : cs.bufLive q = none := by
          cases h : cs.bufLive q with
          | none => rfl
          | some cb => have hE := hTdSub q cb (hBufEq ▸ h); rw [hq] at hE; cases hE
        simp [allocMapUnion, A_ext, hr, htc, hro, hcs, hco]

public theorem kfs_pack_ctxPre_from_runMem
    (ro : RoState) {bud env oc lkenv}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {m3 : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hExEd : ∀ q, 0 < ed_i.bag q → 0 < ex_i q)
    (hClEd : UnivV2AccelTcPlugRo.LkMpzAllocClosedOn H1 (rcSupp ed_i.bag))
    (hPinCache : (ed_i.qi &&& 0x100#32) = 0#32 ∨ UnivV2PinRoDecode.LkEnvPinsMatch lkenv mvM.pins)
    (hTdVer : td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hCache : KfCacheInv bud env oc lkenv H1 (lkDecodeTcToSfCaches td_i))
    (hMatch1 : qi_envMatches H1 ed_i lkenv)
    (hRun3 :
      let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
        cCap oCap pes mvM rawOuter F_outer
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3) :
    let F_ops : Mem 64 → Prop :=
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆
      (cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
    let edUnit : Bag := fun q => if 0 < ed_i.bag q then 1 else 0
    let restAll : Bag := bagAdd edUnit (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)
    ∃ (rawBase A_co : AllocMap) (H_sub : LkHeapMap) (mSl : Mem 64),
      let extInv := SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
        (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64)
        pins np nbTbl (blk + 624#64) rsl ev csH pExec ed_i.bag
        pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32
      KfCtxPreInv bud env oc rt envRaw ed_i.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase
        (fun mE => dl_envPin ed_i envRaw mE ∧
          UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mE)
        extInv (lkHeapMaskTwoZone H_sub) rest_i A_co F_ops m3 ∧
      (∀ p e, LiveExprIn H1 p e → HeapReach H1 (fun q => 0 < rest_i q) p →
        LiveExprIn (lkHeapMaskTwoZone H_sub) p e ∧
        RcReachMs ed_i.bag rest_i (lkHeapMaskTwoZone H_sub) p) ∧
      (∀ p n, LiveNameIn H1 p n → HeapReach H1 (fun q => 0 < rest_i q) p →
        LiveNameIn (lkHeapMaskTwoZone H_sub) p n) ∧
      (∀ p t objs sc, LkTwoZoneCtor H1 LkPersistMap.empty p t objs sc →
        HeapReach H1 (fun q => 0 < rest_i q) p →
        LkTwoZoneCtor (lkHeapMaskTwoZone H_sub) LkPersistMap.empty p t objs sc ∧
        RcReachMs ed_i.bag rest_i (lkHeapMaskTwoZone H_sub) p) := by
  rcases hRun3 with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨⟨hBlkNe, h216, h248, h296, h400, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL,
      hTblNe, hFrO, hROext, hNoMd, hCl, hDen, hCsD,
      mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hExtH, hMvTc, hmH⟩, hCtxE, hOpsE⟩,
    hSp, hm⟩
  obtain ⟨mEd, mRemEd, huEd, hdEd, hmEd, hmRemEd⟩ := sep_iff.mp (by fperm hm :
    (ed_i.mem (H1, extCO) envRaw ⋆ _) m3)
  obtain ⟨lkenv0, mEnv, mSl, huES, hdES, hmEnv0, hPin0, hmSl, _, hEnvIn, hEsIn⟩ :=
    dl_ed_split_pin (rest := bagEmpty) hInv.1.1 hEnv hmEd
  have hBagEmptyR : bagAdd ed_i.bag bagEmpty = ed_i.bag := by funext q; simp [bagAdd, bagEmpty]
  rw [hBagEmptyR] at hmEnv0
  obtain ⟨hmEnv, hRecAr⟩ := kfs_ed_to_lkEnvLiveMemVerCov (rest := bagEmpty) hEnv hPin0
    (hBagEmptyR.symm ▸ hmEnv0) hMatch1
  rw [hBagEmptyR] at hmEnv
  let rawBase : AllocMap := fun q =>
    if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) then extCO q else none
  let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then extCO q else none
  have hAcoSpec : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap) := by
    intro q c hq; dsimp only [A_co] at hq; split at hq
    · rename_i hc; rcases hc with rfl | rfl
      · dsimp only at hCtxE; rw [hCtxE] at hq; exact Or.inl ⟨rfl, (Option.some.inj hq).symm⟩
      · dsimp only at hOpsE; rw [hOpsE] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · cases hq
  have hmUnp : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
      mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ Eq mEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have h1 := sep_iff.mpr ⟨mEd, mRemEd, huEd, hdEd, sep_iff.mpr ⟨mEnv, mSl, huES, hdES, rfl, rfl⟩,
      hmRemEd⟩
    have h2 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) (by fperm h1)
    fperm h2
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hmUnp :
    (td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ _) m3)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ _) mR0)
  obtain ⟨mCtxOps, mR2, hu2, hd2, hmCtxOpsRaw, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) ⋆ _) mR1)
  obtain ⟨hAFco, hFrAco⟩ := kfs_allocFramed_ctxOps hc40 hcFit ho56 hoFit hAcoSpec hmCtxOpsRaw
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆
    (cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
     region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
  obtain ⟨mOps, mCO1, huOps, hdOps, hmOps, hmCO1⟩ := sep_iff.mp (by
    unfold lkAddDeclTcOpsMem at hmCtxOpsRaw; fperm hmCtxOpsRaw : (F_ops ⋆ _) mCtxOps)
  have hmCtxOps : (sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆ Eq mOps ⋆
      (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) 0#32)) mCtxOps := by
    rw [ite_eq_right hops48]
    have h0 := sep_iff.mpr ⟨mOps, mCO1, huOps, hdOps, rfl, hmCO1⟩
    unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc.1 hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc.1 hmMv
  let cs := lkDecodeTcToSfCaches td_i
  let R_pin := bagAdd td_i.s0.bag td_i.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let mvRoots := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  let edUnit : Bag := fun q => if 0 < ed_i.bag q then 1 else 0
  let restAll : Bag := bagAdd edUnit mvRoots
  let ex0 : Bag := fun q => ex_i q - edUnit q
  let R_ext : BitVec 64 → Nat := bagAdd ex0
    (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
      restAll)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td_i.ngPfx p) + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull ed_i.bag rest_i p
  have hInvTot : v2HeapInv H1 R_tot := by
    have h2 := v2HeapInv_add_scalar (s := 1#64)
      (v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))) (Or.inr (by decide))
    refine v2HeapInv_weaken (fun p => ?_) h2
    have h1 := hRcCs p; have h2p := hMvRcCs p
    have hExP : edUnit p ≤ ex_i p := by
      dsimp only [edUnit]; split; · exact hExEd p (by assumption)
      · exact Nat.zero_le _
    dsimp only [R_tot, R_loc, R_ext, ex0, cs, R_pin, tcCs, R_pinMv, restAll, mvRoots,
      bagAdd, rcAdd1, rcUnit, rcFull] at h1 h2p ⊢
    by_cases hp1 : p = 1#64
    · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
    · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
  have hClAll : UnivV2AccelTcPlugRo.LkMpzAllocClosedOn H1 (rcSupp restAll) := by
    obtain ⟨S1, hR1, hC1, hT1⟩ := hClEd
    obtain ⟨S2, hR2, hC2, hT2⟩ := hCl
    refine ⟨fun p => S1 p ∨ S2 p, fun p hp => ?_, fun p hp => ?_, fun q hq => ?_⟩
    · rcases hp with h1 | h2
      · exact heapReach_mono_root (fun x hx => by
          dsimp only [rcSupp, restAll, edUnit, bagAdd] at hx ⊢
          rw [ite_eq_left hx]; omega) p (hR1 p h1)
      · exact heapReach_mono_root (fun x hx => by
          dsimp only [rcSupp, restAll, mvRoots, bagAdd] at hx ⊢; omega) p (hR2 p h2)
    · rcases hp with h1 | h2
      · obtain ⟨o, ho, hma, hE⟩ := hC1 p h1
        exact ⟨o, ho, hma, fun q hq => (hE q hq).imp_right fun h => h.imp_right Or.inl⟩
      · obtain ⟨o, ho, hma, hE⟩ := hC2 p h2
        exact ⟨o, ho, hma, fun q hq => (hE q hq).imp_right fun h => h.imp_right Or.inr⟩
    · have hOr : rcSupp ed_i.bag q ∨ rcSupp mvRoots q := by
        dsimp only [rcSupp, restAll, edUnit, mvRoots, bagAdd] at hq ⊢
        by_cases h1 : 0 < ed_i.bag q
        · exact Or.inl h1
        · rw [ite_eq_right h1] at hq; exact Or.inr (by omega)
      rcases hOr with h1 | h2
      · exact (hT1 q h1).imp_right fun h => h.imp_right Or.inl
      · exact (hT2 q h2).imp_right fun h => h.imp_right Or.inr
  let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hInvTot
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hSepNotBoth : ∀ {P1 P2 R : Mem 64 → Prop} {p : BitVec 64},
      (P1 ⋆ P2 ⋆ R) m3 → (∀ mA, P1 mA → p ∈ mA) → (∀ mB, P2 mB → p ∈ mB) → False := by
    intro P1 P2 R p h hp1 hp2
    obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
    obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp h12
    have hmem : p ∈ mA.inter mB := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hp1 mA hA, hp2 mB hB⟩
    rw [hd1] at hmem; exact ExtHashMap.not_mem_empty hmem
  have hInBase : ∀ {p c}, rawBase p = some c →
      ∀ mA, (td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [rawBase] at hp; split at hp
    · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
      · exact sep_mem_of_left hmA fun _ hT => dl_tc_mem_base hT
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEnvIn
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEsIn hne
    · cases hp
  have hInTdBuf : ∀ {p c}, cs.bufLive p = some c →
      ∀ mA, td_i.mem (H1, extCO) stRaw rt 0#64 envRaw mA → p ∈ mA := fun hp _ hT =>
    dl_tc_cacheBufs_mem hTc.1 (hBufEq ▸ hp) hT
  have hInExt : ∀ {p c}, A_ext p = some c →
      ∀ mA, (mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [A_ext, allocMapUnion] at hp
    cases hmb : tcCs.bufLive p with
    | some cb =>
      exact sep_mem_of_left hmA fun _ hM => dl_tc_cacheBufs_mem hMvTc.1 (hMvBufEq ▸ hmb) hM
    | none =>
      rw [hmb] at hp
      exact sep_mem_of_left (by fperm hmA : (F_outer ⋆ _) mA) fun _ hF => hFrO p c hp _ hF
  have hInCO : ∀ {p c}, A_co p = some c → ∀ mA, Eq mCtxOps mA → p ∈ mA := fun {p c} hp _ he =>
    hFrAco p c hp _ he
  have hDisjRE : ∀ p, rawBase p = none ∨ A_ext p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases he : A_ext p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth
          (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv)
          (P2 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer)
          (by fperm hmUnp) (hInBase hr) (hInExt he))
  have hDisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some c2 =>
        dsimp only [rawBase] at hr; split at hr
        · rename_i hc0; rcases hc0 with rfl | rfl | ⟨hne, rfl⟩
          · exfalso
            obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmTdCs :
              (cell64 p rt ⋆ (cs.mem p ⋆ _)) mTd)
            have hm0 : p ∈ mCell.inter mCs := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs
                (sfMemSafeCachesWf_extFramed (st := p) hCsWf p c2 hc)⟩
            rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
          · exact False.elim (hSepNotBoth
              (P1 := Eq mEnv) (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 p)
              (by fperm hmUnp) (fun _ he => he ▸ hEnvIn) (hInTdBuf hc))
          · exact False.elim (hSepNotBoth
              (P1 := Eq mEnv) (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw)
              (by fperm hmUnp) (fun _ he => he ▸ hEsIn hne) (hInTdBuf hc))
        · cases hr
  have hDisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none := fun p => by
    cases he : A_ext p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth
          (P1 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer)
          (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw)
          (by fperm hmUnp) (hInExt he) (hInTdBuf hc))
  have hDisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨
      A_co p = none := fun p => by
    cases ha : A_co p with
    | none => exact Or.inr rfl
    | some _ =>
      left; simp only [allocMapUnion_none_iff]
      refine ⟨?_, ?_, ?_⟩
      · cases hr : rawBase p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInBase hr) (hInCO ha))
      · cases he : A_ext p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInExt he) (hInCO ha))
      · cases hc : cs.bufLive p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInTdBuf hc) (hInCO ha))
  have hmRegCO : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps := by
    have ha := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hmCtxOpsRaw)
    have hb := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm ha)
    have hc := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm hb)
    rw [show 40 + (cCap - 40) = cCap by omega] at hc
    have hd := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm hc)
    rw [show 56 + (oCap - 56) = oCap by omega] at hd; fperm hd
  have hExtEq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co =
      extCO :=
    kfs_pack_extEq (rt := rt) (envRaw := envRaw) (stRaw := stRaw) (ctxRaw := ctxRaw)
      (opsRaw := opsRaw) hCtxE hOpsE hROext (kfs_tcBufs_sub_ext hmTd)
      (kfs_tcBufs_sub_ext hmMv) hBufEq hMvBufEq hExtH hSp hDisjEC hDisjBA hmRegCO
      (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
            sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
              sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
      fun q hOut => by
        obtain ⟨mF, _, _, _, hmF, _⟩ := sep_iff.mp (by fperm hmUnp :
          ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m3)
        have hqF := hOut mF hmF
        obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
        rcases hqF with hqC | hqO
        · exact sep_mem_of_left
            (by fperm hmCtxOpsRaw : (region (ctxRaw + 40#64) (cCap - 40) ⋆ _) mCtxOps)
            fun _ hx => (UnivAddDeclIndWpBase.region_mem_iff hx q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hCs q).mp hqC)
        · exact sep_mem_of_left
            (by fperm hmCtxOpsRaw : (region (opsRaw + 56#64) (oCap - 56) ⋆ _) mCtxOps)
            fun _ hx => (UnivAddDeclIndWpBase.region_mem_iff hx q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hOs q).mp hqO)
  have hmExtAll : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td_i.ngPfx td_i.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆
      Eq mEnv ⋆ Eq mCtxOps ⋆
      (cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
       lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆ tcCs.mem blk ⋆
       cell64 (blk + 208#64) mvTc.envVer ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl)) m3 := by
    have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs,
      sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMvCs,
        sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩
    fperm h0
  obtain ⟨mExt, mRestExt, huExt, hdExt, hmExt0, hmRestExt⟩ := sep_iff.mp (by fperm hmExtAll :
    ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆ tcCs.mem blk ⋆
      cell64 (blk + 208#64) mvTc.envVer ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl) ⋆ _) m3)
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.1.2.2.1
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.1.2.2.1
  have hFrO' : LkExtFramed rawOuter (F_outer ⋆ Eq mSl) := fun q c hq mx hmx =>
    sep_mem_of_left hmx fun _ hF => hFrO q c hq _ hF
  have hExtInv : SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
      (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64)
      pins np nbTbl (blk + 624#64) rsl ev csH pExec ed_i.bag
      pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32 H1 R_ext A_ext mExt :=
    ⟨hFrO', (fun q hq => by dsimp only [restAll, edUnit, bagAdd]; rw [ite_eq_left hq]; omega),
     hClAll, hNoMd, ex0, hits, misses, rej, mvEnv, mvTc.envVer, tcCs, R_pinMv, mvTc.ngPfx,
     mvTc.ngIdx, mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
     h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
     hMvCsWf, hMvPfxDen.2, hMvTc.2, hDen, hCsD,
     (fun q hq => by dsimp only [restAll, mvRoots, bagAdd]; omega), by fperm hmExt0⟩
  have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq => by
    dsimp only [rawBase] at hq; split at hq
    · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr hEnvIn
      · exact Or.inr (hEsIn hne)
    · cases hq
  have hmFinal : (LkTwoZoneExtInv rt H1 LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co) ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td_i.ngPfx td_i.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps) m3 := by
    rw [hExtEq]; have h0 := sep_iff.mpr ⟨mExt, mRestExt, huExt, hdExt, rfl, hmRestExt⟩; fperm h0
  have hPinCacheM : UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes
      mvM.pins mEnv := by
    rcases hPinCache with hUnc | hPm
    · intro qi _ R1 _ hQi _ hBit _ _ _
      have hQiEd : (cell (t := i32) (envRaw + 32#64) qi ⋆ (R1 ⋆ Eq mSl)) mEd := by
        have h0 := sep_iff.mpr ⟨mEnv, mSl, huES, hdES, hQi, rfl⟩; fperm h0
      have hEdQi : ∃ Rq, (cell (t := i32) (envRaw + 32#64) ed_i.qi ⋆ Rq) mEd := by
        unfold LkDecodeEnvData.mem at hmEd; by_cases hes : ed_i.es = 0#64
        · rw [ite_eq_left hes] at hmEd
          exact ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hmEd; fperm hmEd.2.2⟩
        · rw [ite_eq_right hes] at hmEd; cases htk : ed_i.tokEs with
          | none => rw [htk] at hmEd; exact False.elim hmEd
          | some _ =>
            rw [htk] at hmEd
            exact ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hmEd; fperm hmEd.2.2⟩
      obtain ⟨Rq, hRq⟩ := hEdQi
      have hEqQi : qi = ed_i.qi :=
        Option.some.inj ((loadVal_cell (t := i32) (by decide) hQiEd).symm.trans
          (loadVal_cell (t := i32) (by decide) hRq))
      exact absurd (hEqQi ▸ hUnc) hBit
    · exact fun _ _ _ _ _ _ _ _ _ _ => hPm
  have hPre : KfCtxPreInv bud env oc rt envRaw ed_i.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
      (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase
      (fun mE => dl_envPin ed_i envRaw mE ∧
        UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mE)
      (SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64)
        (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64)
        rsl ev csH pExec ed_i.bag pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32)
      (lkHeapMaskTwoZone H_sub) rest_i A_co F_ops m3 :=
    ⟨hctxNe, hTc.1.1, hrtNe, hEnv.1.1, hRecAr, mCtxOps, mOps, mExt, mEnv, H_sub, H1, cs, R_pin,
     R_ext, A_ext, td_i.ngPfx, td_i.ngIdx, pfxNm, rfl, hCache, hmCtxOps, hmOps, hAFco, hFrAco,
     hExtInv, hmEnv, ⟨hPin0, hPinCacheM⟩, hRawEnv, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
     hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
     hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2, hCsWf,
     hPfxDen.2, hTc.2, hmFinal⟩
  have hSubRest : ∀ q, 0 < rest_i q → rcSupp R_tot q := fun q hq => by
    dsimp only [rcSupp, R_tot, rcFull]; omega
  have hSubLe : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub :=
    fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
  have hReachLift : ∀ {p}, HeapReach H1 (fun q => 0 < rest_i q) p →
      HeapReach H_sub (rcSupp (rcFull ed_i.bag rest_i)) p := fun hRp =>
    heapReach_mono_roots
      (fun q hq => by show 0 < rcFull ed_i.bag rest_i q; dsimp only [rcFull]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hSubLe
        (fun q hq => TwoZoneReach.root (hSubRest q hq)) _ hRp)
  refine ⟨rawBase, A_co, H_sub, mSl, hPre, ?_, ?_, ?_⟩
  · intro p e he hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    exact ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hSubLe (heapClosed_reach _ _) hRtot he),
      rcReachMs_mask_iff.mpr (hReachLift hRp)⟩
  · intro p n hn hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    exact liveNameIn_mask_iff.mpr (liveNameIn_mono_on hSubLe (heapClosed_reach _ _) hRtot hn)
  · intro p t objs sc hc hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    rcases hc with ⟨h1, h2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
    · exact ⟨UnivMpzBoundLeReach.lkTwoZoneCtor_mask_iff.mpr
        ⟨h1, h2, Or.inl ⟨ob, hSub.2.2.2 p ob hRtot hob, ht, ho, hp⟩⟩,
        rcReachMs_mask_iff.mpr (hReachLift hRp)⟩
    · cases hpe

private theorem kfs_decExt_mono : SpecMono lkDecExtCoreSpec :=
  fun _ _ _ _ _ _ h hi => UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h hi

private theorem kfs_struct_mono : SpecMono v2ExprCheckStructSpec := by
  rintro ⟨rt, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, eE, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, eE, F, h1, h2, h3, h4, h5, fun rc m' hm' => hi _ _ (h6 rc m' hm')⟩

private theorem kfs_dup_mono : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨_, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem kfs_noMf_mono : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht2] at hbr ⊢
      by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hgt] at hbr ⊢
        by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
          exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem kfs_noLb_mono : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
        exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem kfs_okRc_mono : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, err, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

private theorem kfs_tcExprCall_mono (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    SpecMono (v2TcExprCallSpec Ψ off fb) := by
  rintro ⟨rt, ops, env, safety, e, a5, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fn, ctx, oe, R1, hm1, hk1⟩ hi
  refine ⟨fn, ctx, oe, R1, hm1, fun mw hmw => ?_⟩
  obtain ⟨Q0, hΨ, hk2⟩ := hk1 mw hmw
  refine ⟨Q0, hΨ, fun raw m1 hq0 => ?_⟩
  obtain ⟨err, R2, hm2, hbr⟩ := hk2 raw m1 hq0; refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢; exact lkCps_mono kfs_decExt_mono hbr fun _ _ => hi _ _
    · rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr

private theorem kfs_tc_check_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, v2TcExprCallSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  obtain ⟨Q0, hΨ, hk2⟩ := hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw)
  refine wpRoInd_callInd hΨ ?_; clear hk1 hm1 hmw R1 oldE
  rintro ⟨raw, ⟨⟩⟩ m1 hq0; obtain ⟨err, R2, hm2, hbr⟩ := hk2 raw m1 hq0
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem kfs_tc_ensure_sort_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, v2TcExprCallSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw
  obtain ⟨Q0, hΨ, hk2⟩ := hk1 mw (by framecalc using hmw)
  refine wpRoInd_callInd hΨ ?_; clear hk1 hm1 hmw R1 oldE
  rintro ⟨raw, ⟨⟩⟩ m1 hq0; obtain ⟨err, R2, hm2, hbr⟩ := hk2 raw m1 hq0
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem kfs_check_cval_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" lkCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (v2TcExprCallSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, v2LeanCheckConstantValSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body; dsimp only [v2LeanCheckConstantValSpec] at h
  refine kfs_guard4_split h (fun hr hp => by subst hr; sym => fsteps)
    (fun _ he hp => by subst he; sym => fsteps) (fun _ _ hd hp => by subst hd; sym => fsteps)
    (fun _ _ _ hand hp => by sym => fsteps) fun h1 h2 h3 h4 h => ?_
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  refine wpRoInd_call_m hNm (lkFieldGetSpec_mono 0) hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hLps (lkFieldGetSpec_mono 1) hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hTy (lkFieldGetSpec_mono 2) hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hChkNm lkCheckNameLocalSpec_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok1, _, ⟨⟩⟩ _ hbr
  cases ok1; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDup kfs_dup_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok2, _, ⟨⟩⟩ _ hbr
  cases ok2; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hStruct kfs_struct_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok3, _, ⟨⟩⟩ _ hbr
  cases ok3; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMv kfs_noMf_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok4, _, ⟨⟩⟩ _ hbr
  cases ok4; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLb kfs_noLb_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok5, _, ⟨⟩⟩ _ hbr
  cases ok5; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChk (kfs_tcExprCall_mono Ψ 0#64 13#32) hbr ?_
  rintro ⟨ok6, sortE, _, ⟨⟩⟩ _ hbr
  cases ok6; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (kfs_tcExprCall_mono Ψ 8#64 7#32) hbr ?_
  rintro ⟨ok7, ens, e7, ⟨⟩⟩ _ hbr; cases ok7
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec kfs_decExt_mono hbr ?_; rintro _ _ hbr
  exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ _ => by sym => fsteps

private theorem kfs_check_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ)) :
    ∀ xs m Q X, v2LeanCheckValHasTypeSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [v2LeanCheckValHasTypeSpec] at h
  refine kfs_guard4_split h (fun hr hp => by subst hr; sym => fsteps)
    (fun _ he hp => by subst he; sym => fsteps) (fun _ _ hd hp => by subst hd; sym => fsteps)
    (fun _ _ _ hand hp => by sym => fsteps) fun h1 h2 h3 h4 h => ?_
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  refine wpRoInd_call_m hStruct kfs_struct_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok1, _, ⟨⟩⟩ _ hbr
  cases ok1; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMv kfs_noMf_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok2, _, ⟨⟩⟩ _ hbr
  cases ok2; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLb kfs_noLb_mono hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hOk kfs_okRc_mono hbr ?_; rintro ⟨ok3, _, ⟨⟩⟩ _ hbr
  cases ok3; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLps (lkFieldGetSpec_mono 1) hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hTy (lkFieldGetSpec_mono 2) hbr ?_; rintro _ _ hbr
  refine wpRoInd_call_m hChk (kfs_tcExprCall_mono Ψ 0#64 13#32) hbr ?_
  rintro ⟨ok4, valTy, _, ⟨⟩⟩ _ hbr
  cases ok4; · simp only [↓reduceIte] at hbr; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨f, c, oe, R, hm, hk⟩ hi =>
    ⟨f, c, oe, R, hm, fun mw hmw => let ⟨Q0, hΨ, hk0⟩ := hk mw hmw
      ⟨Q0, hΨ, fun r m1 hr => let ⟨e, R2, hm2, hb⟩ := hk0 r m1 hr
        ⟨e, R2, hm2, by
          by_cases he : e ≠ 0#32
          · rw [ite_eq_left he] at hb ⊢; exact hi _ _ hb
          · rw [ite_eq_right he] at hb ⊢; exact hi _ _ hb⟩⟩⟩) hbr ?_
  rintro ⟨ok5, eqB, e5, ⟨⟩⟩ _ hbr; cases ok5
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr
  cases eqB
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ _ => by sym => fsteps
  · simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec kfs_decExt_mono hbr fun _ _ _ => by sym => fsteps

@[expose] public def kfsPreThmFns : List Fn :=
  [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
   lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
   lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
   lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
   lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn]

private def kfsPreThmNames : List Sym := kfsPreThmFns.map Fn.name

/-- Builds `Γ17 := foldFnEnv ro Ψ_ad Γ0 kfsPreThmFns` with `v2LeanCheckConstantValSpec`,
`lkTcIsPropExtSpec`, `v2LeanCheckValHasTypeSpec`, `lkEnvStoreConstSpec` (`allowOverwrite = 0`),
`v2ObsEnvConj Γ17`, and a direct `lean__add_thm → lk_env_add_decl` lifter inside
`foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks`! -/
public theorem kfs_preThm_bundle (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0) :
    let Γ17 := foldFnEnv ro Ψ Γ0 kfsPreThmFns
    let S_store0 := lkEnvStoreConstSpec sfEnvAddConstLocalSpec (fun _ _ _ _ => False)
      sfEnvUpdateCleanSingleGenSpec
    Γ17.Has "lean__check_constant_val" (v2LeanCheckConstantValSpec Ψ) ∧
    Γ17.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ) ∧
    Γ17.Has "lean__check_val_has_type" (v2LeanCheckValHasTypeSpec Ψ) ∧
    Γ17.Has "lean__env_store_const" S_store0 ∧
    v2ObsEnvConj Γ17 ∧
    (∀ (S_thm : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]), SpecMono S_thm →
      (∀ xs m Q X, S_thm xs m Q X →
        Func.wpRoInd ro Γ17 Ψ lean__add_thm.body xs m Q X) →
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
        (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) S_thm (fun _ _ _ _ => False) (fun _ _ _ _ => False)))) := by
  intro Γ17 S_store0
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hExtSelf : ∀ {G : Env} {f : Fn} {S : Spec f.as f.rs},
      S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro G Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (extendFnEnv ro Ψ G f).Has f.name S := fun hxf hwp xs m Q X hs => by
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hwp xs m Q (hxf _ _ _ _ _ hs)⟩
  have hExtPrev : ∀ {G : Env} {f : Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree G → G.Has g S → g ≠ f.name → (extendFnEnv ro Ψ G f).Has g S :=
    fun hxf hG hne xs m Q X hs => by
      dsimp only [extendFnEnv]; rw [ite_eq_right hne]; exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
  have hFoldPrev : ∀ {G : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree G → G.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ G fs).Has g S := by
    intro G fs g as bs S hxf hG hnin
    induction fs generalizing G with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ G f) (hExtPrev hxf hG hnin.1) hnin.2
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  let L1Ok (G : Env) : Prop := EnvXFree G ∧
    ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      kfsPreThmNames.contains g = false → G.Has g S
  have hL0 : L1Ok Γ0 := ⟨hxb, fun h _ => hL1Has h⟩
  have hStep : ∀ {G : Env} {f : Fn}, L1Ok G → kfsPreThmNames.contains f.name = true →
      L1Ok (extendFnEnv ro Ψ G f) := fun {G f} hG hf =>
    ⟨extendFnEnv_xFree ro Ψ _ f, fun h hnin =>
      hExtPrev hG.1 (hG.2 h hnin) fun heq => by rw [heq, hf] at hnin; cases hnin⟩
  have hL : ∀ {G : Env} {g as bs} {S : Spec as bs}, L1Ok G →
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      kfsPreThmNames.contains g = false → G.Has g S := fun hG h hc => hG.2 h hc
  let Γ1 := extendFnEnv ro Ψ Γ0 lk_check_name
  have hL1' : L1Ok Γ1 := hStep hL0 (by decide)
  have hCn1 : Γ1.Has "lk_check_name" lkCheckNameLocalSpec :=
    hExtSelf (fun _ _ _ _ _ h => lkCheckNameLocalSpec_mono _ _ _ _ _ _ h fun _ _ hr => hr)
      fun xs m Q hs => func_wp_to_wpRoInd (UnivArenaSnapWpBase.sf_lk_check_name_local_wp Γ0
        (hL hL0 (sfCanonΓL1_has_env_contains_local RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ2 := extendFnEnv ro Ψ Γ1 lk_check_dup_univ_params
  have hL2 : L1Ok Γ2 := hStep hL1' (by decide)
  have hDup2 : Γ2.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      func_wp_to_wpRoInd (lk_check_dup_univ_params_wp Γ1
        (hL hL1' (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ3 := extendFnEnv ro Ψ Γ2 lk_check_no_mvar_no_fvar
  have hL3 : L1Ok Γ3 := hStep hL2 (by decide)
  have hNoMf3 : Γ3.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      func_wp_to_wpRoInd (lk_check_no_mvar_no_fvar_wp Γ2
        (hL hL2 (sfCanonΓL1_has_expr_has_mvar RoState.empty hndRt) (by decide))
        (hL hL2 (sfCanonΓL1_has_expr_has_fvar RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ4 := extendFnEnv ro Ψ Γ3 lk_check_no_loose_bvars
  have hL4 : L1Ok Γ4 := hStep hL3 (by decide)
  have hNoLb4 : Γ4.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      func_wp_to_wpRoInd (lk_check_no_loose_bvars_wp Γ3
        (hL hL3 (sfCanonΓL1_has_expr_has_loose_bvars RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ5 := extendFnEnv ro Ψ Γ4 lk_name_list_eq
  have hL5 : L1Ok Γ5 := hStep hL4 (by decide)
  let Γ6 := extendFnEnv ro Ψ Γ5 lk_env_rollback_mutual
  have hL6 : L1Ok Γ6 := hStep hL5 (by decide)
  let Γ7 := extendFnEnv ro Ψ Γ6 lean__add_decl_tc_check
  have hL7 : L1Ok Γ7 := hStep hL6 (by decide)
  have hTcChk7 : Γ7.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      kfs_tc_check_wp ro Γ6 Ψ
        (hL hL6 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide)) xs m Q _ hs
  let Γ8 := extendFnEnv ro Ψ Γ7 lean__add_decl_tc_ensure_sort
  have hL8 : L1Ok Γ8 := hStep hL7 (by decide)
  have hTcES8 : Γ8.Has "lean__add_decl_tc_ensure_sort" (v2TcExprCallSpec Ψ 8#64 7#32) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      kfs_tc_ensure_sort_wp ro Γ7 Ψ
        (hL hL7 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide)) xs m Q _ hs
  let Γ9 := extendFnEnv ro Ψ Γ8 lean__add_decl_tc_is_prop
  have hL9 : L1Ok Γ9 := hStep hL8 (by decide)
  have hTcIP9 : Γ9.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_prop_ext_wp ro Γ8 Ψ xs m Q _ hs
  let Γ10 := extendFnEnv ro Ψ Γ9 lean__add_decl_tc_is_def_eq
  have hL10 : L1Ok Γ10 := hStep hL9 (by decide)
  have hTcDE10 : Γ10.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_def_eq_ext_wp ro Γ9 Ψ xs m Q _ hs
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  have hL11 : L1Ok Γ11 := hStep hL10 (by decide)
  have hTcInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _ hs
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  have hL12 : L1Ok Γ12 := hStep hL11 (by decide)
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ hs
  let Γ13 := extendFnEnv ro Ψ Γ12 lean__env_store_const
  have hL13 : L1Ok Γ13 := hStep hL12 (by decide)
  have hBotM : ∀ {a b}, SpecMono (fun (_ : Tup Val a) (_ : Mem 64) (_ : Post b) (_ : XPost) =>
      False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hSto13 : Γ13.Has "lean__env_store_const" S_store0 :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__env_store_const_wp ro Γ12 Ψ
        sfEnvAddConstLocalSpec (fun _ _ _ _ => False) sfEnvUpdateCleanSingleGenSpec
        sfEnvAddConstLocalSpec_mono hBotM sfEnvUpdateCleanSingleGenSpec_mono
        (hL hL12 (sfCanonΓL1_has_env_add_const_local RoState.empty hndRt) (by decide))
        (fun _ _ _ _ h => False.elim h)
        (hL hL12 (sfCanonΓL1_has_env_update_clean_single_gen RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_env_invalidate_clean RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_quot_err_of_env_rc RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ14 := extendFnEnv ro Ψ Γ13 lean__check_constant_val
  have hL14 : L1Ok Γ14 := hStep hL13 (by decide)
  have hCv14 : Γ14.Has "lean__check_constant_val" (v2LeanCheckConstantValSpec Ψ) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      kfs_check_cval_wp ro Γ13 Ψ
        (hL hL13 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (hFoldPrev (fs := [lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
          lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL1'.1 hCn1 (by decide))
        (hFoldPrev (fs := [lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
          lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
          lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL2.1 hDup2 (by decide))
        (hFoldPrev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const]) hL3.1 hNoMf3 (by decide))
        (hL hL13 (sfCanonΓL1_has_v2_expr_check_structural RoState.empty hndRt)
          (by decide))
        (hFoldPrev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL4.1 hNoLb4 (by decide))
        (hExtPrev hL12.1 hOk12 (by decide))
        (hFoldPrev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL7.1 hTcChk7 (by decide))
        (hFoldPrev (fs := [lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL8.1 hTcES8 (by decide)) xs m Q _ hs
  let Γ15 := extendFnEnv ro Ψ Γ14 lean__check_val_has_type
  have hL15 : L1Ok Γ15 := hStep hL14 (by decide)
  have hVt15 : Γ15.Has "lean__check_val_has_type" (v2LeanCheckValHasTypeSpec Ψ) :=
    hExtSelf (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      kfs_check_val_wp ro Γ14 Ψ
        (hL hL14 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (hFoldPrev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val])
          hL3.1 hNoMf3 (by decide))
        (hL hL14 (sfCanonΓL1_has_v2_expr_check_structural RoState.empty hndRt)
          (by decide))
        (hFoldPrev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL4.1 hNoLb4 (by decide))
        (hFoldPrev (fs := [lean__env_store_const, lean__check_constant_val])
          hL12.1 hOk12 (by decide))
        (hFoldPrev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL7.1 hTcChk7 (by decide))
        (hFoldPrev (fs := [lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL10.1 hTcDE10 (by decide)) xs m Q _ hs
  let Γ16 := extendFnEnv ro Ψ Γ15 lean__add_axiom
  have hL16 : L1Ok Γ16 := hStep hL15 (by decide)
  have hL17 : L1Ok Γ17 := hStep hL16 (by decide)
  have hSubPre : ∀ f ∈ kfsPreThmFns, f ∈ lkSfV2AdPostPreDeclHooks := by
    have hAdEq : lkAddDecl_fns = kfsPreThmFns ++
        [lean__add_thm, lean__add_opaque, lean__add_mutual, lean__add_decl,
         lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom, lk_env_add_defn,
         lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual, lk_env_add_decl] := by t_kernel_rfl
    have hPostEq : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
        (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
         lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
      dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
    intro f hf; rw [hPostEq, hAdEq]
    exact List.mem_append_left _ (List.mem_append_left _ hf)
  refine ⟨hFoldPrev (fs := [lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL14.1
      hCv14 (by decide),
    hFoldPrev (fs := [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
      lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
      lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL9.1 hTcIP9 (by decide),
    hFoldPrev (fs := [lean__add_axiom, lean__add_defn]) hL15.1 hVt15 (by decide),
    hFoldPrev (fs := [lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
      lean__add_defn]) hL13.1 hSto13 (by decide),
    kfs_preThm_conj ro hΨM hΨA hM0 hxb hA0 kfsPreThmFns hSubPre,
    fun S_thm hThmM hThmWp => ?_⟩
  let Γ18 := extendFnEnv ro Ψ Γ17 lean__add_thm
  have hThm18 : Γ18.Has "lean__add_thm" S_thm :=
    hExtSelf (fun _ _ _ _ _ h => hThmM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
      hThmWp xs m Q _ hs
  let Γ20 := foldFnEnv ro Ψ Γ18 [lean__add_opaque, lean__add_mutual]
  have hThm20 : Γ20.Has "lean__add_thm" S_thm :=
    hFoldPrev (fs := [lean__add_opaque, lean__add_mutual]) (extendFnEnv_xFree ro Ψ Γ17 _)
      hThm18 (by decide)
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec :=
    hFoldPrev (fs := [lean__add_thm, lean__add_opaque, lean__add_mutual]) hL17.1
      (hL hL17 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide)) (by decide)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    hFoldPrev (fs := [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type,
      lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual])
      hL12.1 hOk12 (by decide)
  have hΨm : CodeSpecMono Ψ := fun p a b x mx Q1 Q2 h hi =>
    hΨM p a b x mx Q1 Q2 _ _ h hi fun _ _ _ _ hx => hx
  have hLdM : SpecMono (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) S_thm (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono (S := lkObjTagSpec)
      (fun _ _ _ _ _ _ h' hi' => lkCinfoKindSpec_mono h' hi') h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64; · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right h9] at h1; exact False.elim h1
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32
      · rw [ite_eq_left h2k, ite_eq_right hsc] at h1 ⊢; exact hThmM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢
        dsimp only [lkCps, lkTcAddInductiveSpec] at h1 ⊢
        by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h1 ⊢; exact hi _ _ h1
        rw [ite_eq_right ho] at h1 ⊢; rcases h1 with ⟨indFn, Ri, hmi, hbr⟩
        refine ⟨indFn, Ri, hmi, ?_⟩
        by_cases hi0 : indFn = 0#64; · rw [ite_eq_left hi0] at hbr ⊢; exact hi _ _ hbr
        rw [ite_eq_right hi0] at hbr ⊢; rcases hbr with ⟨tc, oe, R1, hm1, hk⟩
        refine ⟨tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) ?_⟩
        rintro ⟨rc, ⟨⟩⟩ m2 h2; dsimp only at h2 ⊢
        by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h2 ⊢; exact hi _ _ h2
        rw [ite_eq_right hrc] at h2 ⊢; rcases h2 with ⟨eb, R2, hm2, h3⟩
        refine ⟨eb, R2, hm2, ?_⟩
        by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h3 ⊢; exact hi _ _ h3
        rw [ite_eq_right heb] at h3 ⊢; exact hi _ _ h3
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) :=
    hFoldPrev (fs := [lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
      lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque,
      lean__add_mutual]) hL11.1 hTcInd11 (by decide)
  have hLd21 : Γ21.Has "lean__add_decl"
      (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        S_thm (fun _ _ _ _ => False) (fun _ _ _ _ => False)) :=
    hExtSelf (fun _ _ _ _ _ h => hLdM _ _ _ _ _ _ h fun _ _ hr => hr) fun xs m Q hs =>
      lean__add_decl_wp ro Γ20 Ψ hΨm _ _ _ _ _ _ hBotM hBotM hBotM hThmM hBotM hBotM
        hKind20 hOk20 (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) hThm20 (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) hInd20 xs m Q _ hs
  let skip7 : List Fn := [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
    lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) S_thm (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    have hSp : lkAddDecl_fns = kfsPreThmFns ++ ([lean__add_thm, lean__add_opaque,
        lean__add_mutual, lean__add_decl] ++ skip7 ++ [lk_env_add_decl]) := by t_kernel_rfl
    rw [hSp, foldFnEnv_append ro Ψ hxb]
    have hEq21 : foldFnEnv ro Ψ Γ17 [lean__add_thm, lean__add_opaque, lean__add_mutual,
        lean__add_decl] = Γ21 := rfl
    rw [foldFnEnv_append ro Ψ (foldFnEnv_xFree _ _ _ _),
      foldFnEnv_append ro Ψ (foldFnEnv_xFree _ _ _ _), hEq21]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl" _ :=
      hFoldPrev (fs := skip7) (extendFnEnv_xFree ro Ψ Γ20 _) hLd21 (by decide)
    exact hExtSelf (fun _ _ _ _ _ h => lkCps_mono hLdM h fun _ _ hr => hr) fun xs m Q hs =>
      lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLdM hLdSkip xs m Q _ hs
  have hPostEq : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hPostEq, foldFnEnv_append ro Ψ hxb]
  exact hFoldPrev (foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns) hAdIn (by decide)


#assert_std3 kfs_ctx_msStep_trans
#assert_std3 kfs_ctx_msStep_trans_add1
#assert_std3 kfs_ctx_rcReachMs_step
#assert_std3 kfs_ctx_liveHeapInv
#assert_std3 kfs_ctx_dec_gen
#assert_std3 kfs_ctx_checkName_thm_ok
#assert_std3 kfs_ctx_exprStruct_ok
#assert_std3 kfs_ctx_noMVarFVar_ok
#assert_std3 kfs_ctx_noLooseBVars_ok
#assert_std3 kfs_ctx_opsUpdErr
#assert_std3 kfs_lean_add_thm_split_wp
#assert_std3 kfs_claimRet_eq_20_of_defEq
#assert_std3 kfs_pack_ctxPre_from_runMem
#assert_std3 kfsPreThmFns
#assert_std3 kfs_preThm_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksStepBase
