/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`hToCic` Live Kissat HIT Compiled `lk_tc_unfold_definition` & `lk_tc_whnf`
(`SingleFile/UnivV2LiveKissatToCicWhnf`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Closes the `hToCic` / `hHitToDyn` gap on MR 215's live Kissat HIT `lk_tc_accel_dispatch`,
`lk_tc_unfold_definition`, and `lk_tc_whnf` by fixing `eE` via `LiveExprIn H e eE` (so the
well-typed input expression `hd : denVOfHC ... H Δ e e'` and `heT : HasTypeCastB ... e' Aty`
directly govern `eE`) and discharging `V2KissatLiveNb5Hit → V2MvKissatCicHitB8 → V2DynHitSoundB8`
automatically from `TrEnvCastB` + dynamically gated `lkSfEnvPassesPins → V2KissatPinnedEnvRecsOk`:

1. **`v2KissatToCic_accelDispatch_memReach_semAt_ok`**: fixed-`eE` `lk_tc_accel_dispatch` in
   `semAt Γ1b k` (`minFloor + 3 * stepCost ≤ k ≤ maxB`) directly on `v2KissatMsInvCs`.
2. **`v2KissatToCic_unfoldDef_hit_semAt_ok`**: fixed-`eE` real compiled `lk_tc_unfold_definition`
   in `semAt Γ1b k` (`minFloor + 4 * stepCost ≤ k ≤ maxB`).
3. **`v2KissatToCic_whnf_compiled_sound`**: fixed-`eE` real compiled `lk_tc_whnf` directly in
   `semL2 Γ1b` AND `extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b`
   (`minFloor + 7 * stepCost ≤ maxB`).
4. **`v2KissatToCic_whnf_noCicHyp_compiled_sound`**: **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO
   `hPrfTy`, ZERO `hCb`, ZERO `hJitExec`, ZERO `hΓ₀`, ZERO `TcLowerCicInvH`** — discharges the
   12-pin `mv_kissat_cic` CIC bridge automatically for both `NativeBinWp.mk_bv_unsat` constructor
   triggers AND `lk_env_const_proof_fastpath` constant proofs!
5. **`v2KissatToCic_whnf_constFastpath_compiled_sound`**: arbitrary `(lps, v, Δ, Aty)`
   zero-`hToCic` live Kissat HIT `lk_tc_whnf` for constant fastpath proofs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv)
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (lkExprMapHdrMem lkExprMapBufFoot)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Engine TypeChecker.LiveAccelWp
open TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open TypeChecker.EngineWpCore
  (lkTcWhnfSpec leanTcWhnfSpec leanTcWhnfAfterFvar leanTcWhnfLoop leanTcWhnfCoreSpec
   cWrapExpE cCall cCall1 cInc cDec mTcFailOom mTcErrCode mAdoptTcOptRes
   mRd32 scopedRecDepthEnter)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns lkTcCoreStepEnv)
open TypeChecker.EngineWpWhnf (leanTcWhnfCoreCachedSpec lkTcWhnfRemFns lkTcWhnfRemStepEnv)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns
   lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_whnfRem_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_whnfRem)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpState (lkTcEnvVerTag SpecMono)
open Accel.Hook.Spec
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore NativeBinWp
  NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapState SfCacheSlot SfMapSemOk SfPsetSemOk)
open UnivTcCicEnvWpCacheBase (sfGetMap sfRestMapMem sfTcCaches_map_focus sfTcCaches_map_unfocus)
open UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH liveExprIn_liveObjAtH
  liveExprIn_lkObjTagSpec lkExprTag)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1
   RcReachMs liveExprIn_msStep liveExprIn_ne_zero diagRc
   SfMemSafeCachesWf SfMemSafePairOk
   LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcFullCicBase (denVOfHC TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprMapFindRcLeSpec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache
  (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr lkExprSubHeap_tcWf
   msReach_mapInsert_spec)
open UnivTcBudgetStepMemSafeBase
  (tcMemSafeDagConst lk_sf_tc_unfold_definition_cCall_wp)
open UnivTcBudgetStepSoundBase (lkTcFullRecEnv_self_le_semL2 lkTcFullRecMod_fns_sub_l2)
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynKissat UnivV2PinFullLink
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2LiveKissatHitAccel
open UnivV2LiveKissatHitWhnf (v2KissatMsInvCs v2KissatMsInvCs_to_inv v2KissatMsInvCs_of_inv)
open UnivV2LiveKissatHitDefEqBase
  (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans khd_msStep_mask_trans_add1)
open UnivV2LiveKissatToCicBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatToCicWhnf leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_tcw" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers: Hooks Lens, `AllocMap` Algebra, & Cache/Post Monotonicity -/

private theorem ktcw_cachesWf_mask_mono_on {H0 H1 : LkHeapMap} {R_pin R_ext : BitVec 64 → Nat}
    {cs : SfTcCaches}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_ext))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hsubM : ∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_ext q)
    (hsubP : ∀ q, 0 < R_pin q → 0 < R_ext q)
    (hcs : SfMemSafeCachesWf H0 R_pin cs) :
    SfMemSafeCachesWf H1 R_pin cs := by
  have hcl : HeapClosed (lkHeapMaskTwoZone H0) (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_ext)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hMapOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal},
      (∀ e ∈ es, e.state ≠ 0#32 → 0 < R_ext e.key ∧ 0 < R_ext e.val) →
      SfMapSemOk (SfMemSafePairOk H0) es → SfMapSemOk (SfMemSafePairOk H1) es := by
    intro es hIn hSem e he hst
    obtain ⟨kE, vE, hk, hv⟩ := hSem e he hst
    have ⟨hkR, hvR⟩ := hIn e he hst
    exact ⟨kE, vE,
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl (TwoZoneReach.root hkR)
        (liveExprIn_mask_iff.mpr hk)),
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl (TwoZoneReach.root hvR)
        (liveExprIn_mask_iff.mpr hv))⟩
  have hPsetOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H0 (rcSupp R_pin) e.a ∧
        HeapReach H0 (rcSupp R_pin) e.b) →
      SfPsetSemOk (SfMemSafePairOk H0) es → SfPsetSemOk (SfMemSafePairOk H1) es := by
    intro es hReach hSem e he hst
    obtain ⟨aE, bE, ha, hb⟩ := hSem e he hst
    have ⟨haR, hbR⟩ := hReach e he hst
    exact ⟨aE, bE,
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl
        (heapReach_mono_root hsubP _ (heapReach_mask_iff.mpr haR)) (liveExprIn_mask_iff.mpr ha)),
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl
        (heapReach_mono_root hsubP _ (heapReach_mask_iff.mpr hbR)) (liveExprIn_mask_iff.mpr hb))⟩
  have hSlotPos : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal}
      (e : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal), e ∈ es → e.state ≠ 0#32 →
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val := by
    intro es; induction es with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro e hm hst
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [UnivTcCicUnifiedWpBase.sfMapSlotRc, rcUnit, ite_eq_left hst]
        constructor <;> (simp; omega)
      · have ⟨h1, h2⟩ := ih e htl hst
        unfold UnivTcCicUnifiedWpBase.sfMapSlotRc; split <;> omega
  have hPinReach : ∀ {p : BitVec 64}, HeapReach H0 (rcSupp R_pin) p →
      HeapReach H1 (rcSupp R_pin) p := fun {p} hp =>
    heapReach_mask_iff.mp (heapReach_mono_leOn_sub (heapClosed_reach (lkHeapMaskTwoZone H0) _)
      (hle.anti (heapReach_mono_root hsubP)) (fun _ hq => TwoZoneReach.root hq) p
      (heapReach_mask_iff.mpr hp))
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7, hSlab⟩
  exact ⟨w1, z1,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s1,
    w2, z2,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s2,
    w3, z3,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s3,
    w4, z4,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s4,
    w5, z5,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s5,
    w6, z6, hPsetOk r6 s6, fun e he hst => ⟨hPinReach (r6 e he hst).1, hPinReach (r6 e he hst).2⟩,
    w7, z7, hPsetOk r7 s7, fun e he hst => ⟨hPinReach (r7 e he hst).1, hPinReach (r7 e he hst).2⟩,
    hSlab⟩

private theorem ktcw_extInv_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    ∃ (hits misses rej : BitVec 64) (Fh : Mem 64 → Prop),
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ Fh) mExt ∧
      ∀ (inH' : BitVec 32) (hi' mi' rj' : BitVec 64) (mExt' : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ Fh) mExt' →
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inH' H R_ext
          A_ext mExt' := by
  rcases hPlug with ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs,
    R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hmE⟩
  refine ⟨hits, misses, rej,
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer,
    by fperm hmE, fun inH' hi' mi' rj' mExt' hmE' =>
    ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      by fperm hmE'⟩⟩

private theorem ktcw_allocMapUnion_comm_disj {A B : AllocMap}
    (h : ∀ p, A p = none ∨ B p = none) : allocMapUnion A B = allocMapUnion B A := by
  funext p; unfold allocMapUnion
  rcases h p with hA | hB
  · rw [hA]; cases B p <;> rfl
  · rw [hB]; cases A p <;> rfl

private theorem ktcw_allocMapUnion_assoc (A B C : AllocMap) :
    allocMapUnion (allocMapUnion A B) C = allocMapUnion A (allocMapUnion B C) := by
  funext p; unfold allocMapUnion; cases A p <;> rfl

private theorem ktcw_allocMapUnion_insert_left {A B : AllocMap} {p : BitVec 64} {n : Nat} :
    (allocMapUnion A B).insert p n = allocMapUnion (A.insert p n) B := by
  funext q; unfold allocMapUnion AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

private theorem ktcw_allocMapUnion_erase_left {A B : AllocMap} {p : BitVec 64}
    (hB : B p = none) :
    (allocMapUnion A B).erase p = allocMapUnion (A.erase p) B := by
  funext q; unfold allocMapUnion AllocMap.erase
  by_cases hq : q = p
  · subst hq; simp [hB]
  · simp [hq]

private theorem ktcw_allocMap_erase_insert {A : AllocMap} {p : BitVec 64} {n : Nat}
    (hA : A p = none) : (A.insert p n).erase p = A := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp [hA]
  · simp [hq]

private theorem ktcw_allocMapUnion_none_iff {A B : AllocMap} {p : BitVec 64} :
    allocMapUnion A B p = none ↔ A p = none ∧ B p = none := by
  unfold allocMapUnion; cases hA : A p <;> simp

private theorem ktcw_cell64_split_eq {p v : BitVec 64} {m0 : Mem 64}
    (h : ∃ R, (cell64 p v ⋆ R) m0) :
    ∃ mR : Mem 64, (∀ m, Eq m0 m ↔ (cell64 p v ⋆ Eq mR) m) := by
  obtain ⟨R, hm⟩ := h
  obtain ⟨mC, mR, hu, hd, hC, _⟩ := sep_iff.mp hm
  refine ⟨mR, fun m => ⟨fun heq => heq ▸ sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun hsep => ?_⟩⟩
  obtain ⟨mC', mR', hu', _, hC', hR'⟩ := sep_iff.mp hsep
  subst hR'; have hEqC : mC' = mC := hC'.symm.trans hC; subst hEqC
  exact (hu'.symm.trans hu).symm

private theorem ktcw_whnfCtx_mem_base
    {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64}
    (h : TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr uc pi
      cpi cenv cver m) : raw ∈ m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h
  exact sep_mem_of_left (by fperm h : (cell64 raw envP ⋆ _) m) (fun _ => cell64_mem_base)

private theorem ktcw_liveExpr_ptr_props {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false :=
  ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1,
   (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1⟩

private theorem ktcw_setErr_mem {cfg : SfTcMemSafeCfg} {dyn : SfTcDyn} {c : BitVec 32}
    {ngPfx ngIdx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ R) m)
    (hQ : ∀ err' m', (err' = 0#32 → dyn.err = 0#32) →
      (msTcFixedMem cfg { dyn with err := err' } ngPfx ngIdx ⋆ R) m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hQ dyn.err m id hm
  · rw [ite_eq_right he0]; intro m1 hm1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ c m1 (fun _ => Decidable.of_not_not he0)
      (by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1)

private theorem ktcw_liveObjAtH_mono_on {S : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
    (hle : LkHeapLeOn S H0 H1) {p : BitVec 64} (hp : S p)
    (hl : LkLiveObjAtH H0 p) : LkLiveObjAtH H1 p := by
  rcases hl with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hle p o hp ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

private theorem ktcw_lctxChain_mono_on {S : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
    (hle : LkHeapLeOn S H0 H1) (hcl : HeapClosed H0 S)
    {nodes : List (BitVec 64)} {hd : BitVec 64}
    (hS : hd ≠ 1#64 → S hd) (h : LiveLctxChainMemSafe H0 nodes hd) :
    LiveLctxChainMemSafe H1 nodes hd := by
  cases h with
  | nil => exact .nil
  | cons hnot hc he hrest =>
    have hpNe1 : hd ≠ 1#64 := fun h1 => by
      subst h1; rcases hc with ⟨_, hns, _⟩; simp [isTaggedScalar] at hns
    exact liveLctxChainMemSafe_mono_on hle hcl (hS hpNe1) (.cons hnot hc he hrest)

private theorem ktcw_lps_mono_on {S : BitVec 64 → Prop} {H0 H1 : LkHeapMap}
    (hle : LkHeapLeOn S H0 H1) (hcl : HeapClosed H0 S)
    {p : BitVec 64} {lps : List LkName} (hS : p ≠ 1#64 → S p) (h : LiveLpsIn H0 p lps) :
    LiveLpsIn H1 p lps := by
  cases lps with
  | nil => exact h
  | cons nm rest =>
    rcases h with ⟨np, tl, hc, hnm, htl⟩
    have hpNe1 : p ≠ 1#64 := fun h1 => by
      subst h1; rcases hc with ⟨_, hns, _⟩; simp [isTaggedScalar] at hns
    exact liveLpsIn_mono_on hle hcl (hS hpNe1) ⟨np, tl, hc, hnm, htl⟩

private theorem ktcw_emptyMapFind_spec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k}
    {slot : SfCacheSlot} {e eE m} {Q : Post [i64]}
    (he : LiveExprIn H e eE)
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs slot).cap = 0#64 ∧ (sfGetMap cs slot).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      extInv H_real R_ext A_ext mExt ∧ SfEnvCovPinned cfg H_real mEnv ∧
      RawBaseFramedIn cfg rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ k ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hQ : ∀ hit m', (hit = 0#64 ∨ hit = 2#64) →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hEmpAt with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hCap0, hEsNil, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestMapMem cs slot cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  refine ⟨cfg.M, lkExprSubHeap H, H_real, fun _ => eE, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr he,
    fun hc0 _ => absurd hCap0 hc0, fun ret regs' m' hgeom hm' hret => ?_⟩
  have hret02 : ret = 0#64 ∨ ret = 2#64 := by
    rcases hret with rfl | rfl | ⟨ent, hent, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hEsNil] at hent; cases hent
  have hmUnp' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    have hCore : (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      lkZoneCore_pack { w0 with regs := regs' } (by
        dsimp only [LkZoneCoreData.mem]; unfold SfMapState.mem; dsimp only [Ftail] at h1
        fperm h1)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore⟩
  have hmRe : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
    have h2 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail, ms] at hmUnp'; fperm hmUnp')
    have hsetEq : UnivTcCicEnvWpCacheBase.sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h2; fperm h2
  exact hQ ret m' hret02 ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf,
    hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp,
    hng, hngIdx, hmRe⟩

private theorem ktcw_postFields_mono
    {cfgMs : SfTcMemSafeCfg} {R_env R R_pin R_ext R_ext' : BitVec 64 → Nat}
    {H H_real H_r' : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {ngPfx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)} {ar : BitVec 64}
    (hRenv : cfgMs.R_env = R_env)
    (hSub : LkHeapStrictSub H H_real (rcSupp (fun p =>
      (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfgMs.R_env R p)))
    (hle03 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_real)
      (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H_real) (lkHeapMaskTwoZone H_r'))
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) :
    let R_loc0 := msLocRc dyn cs R_pin ngPfx
    let R_tot3 := fun q => (R_loc0 q + R_ext' q) +
      rcFull R_env (if ar = 0#64 then R else rcAdd1 R ar) q
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
      (lkHeapMaskTwoZone (lkHeapReachPart H_r' (rcSupp R_tot3))) ∧
    SfMemSafeCachesWf H_r' R_pin cs ∧
    LkLiveObjAtH H_r' dyn.d1 ∧ LkLiveObjAtH H_r' dyn.d2 ∧ LkLiveObjAtH H_r' dyn.dn ∧
    LiveLctxChainMemSafe H_r' lctxNodes dyn.head ∧
    (dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_r' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_r' (rcSupp cfgMs.R_env) dyn.lpP))) ∧
    LiveNameIn H_r' ngPfx pfxNm := by
  let R_loc0 := msLocRc dyn cs R_pin ngPfx
  let R_tot3 := fun q => (R_loc0 q + R_ext' q) +
    rcFull R_env (if ar = 0#64 then R else rcAdd1 R ar) q
  let H_sub' := lkHeapReachPart H_r' (rcSupp R_tot3)
  have hMs3 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_sub') := by
    intro p o hr hp
    have hSubR : ∀ q, rcSupp (rcFull R_env R) q →
        rcSupp (fun x => R_loc0 x + rcFull R_env R x) q := fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only; omega
    have hrM : HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull R_env R)) p := hRenv ▸ hr
    have hrRealM : HeapReach (lkHeapMaskTwoZone H_real)
        (rcSupp (fun x => R_loc0 x + rcFull R_env R x)) p :=
      heapReach_mask_iff.mpr (heapReach_mono_root hSubR p
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hrM)))
    have hSub3R : ∀ q, rcSupp (rcFull R_env R) q → rcSupp R_tot3 q := fun q hq => by
      by_cases har0 : ar = 0#64
      · simp only [rcSupp, R_tot3, rcFull, har0, ↓reduceIte] at hq ⊢; omega
      · simp only [rcSupp, R_tot3, rcFull, rcAdd1, har0, ↓reduceIte] at hq ⊢; split <;> omega
    have hrReal' : HeapReach H_r' (rcSupp R_tot3) p :=
      heapReach_mono_root hSub3R p (heapReach_mask_iff.mp
        (heapReach_mono_leOn_sub (heapClosed_reach (lkHeapMaskTwoZone H_real) _) hle03
          (fun q hq => TwoZoneReach.root (hSubR q hq)) p
          (heapReach_mask_iff.mpr
            (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hrM)))))
    have hpRealM : lkHeapMaskTwoZone H_real p = some o := by
      unfold lkHeapMaskTwoZone at hp ⊢
      cases hHp : H p with
      | none => rw [hHp] at hp; cases hp
      | some o0 => rw [hHp] at hp; rw [hSub.1 p o0 hHp]; exact hp
    obtain ⟨o', ho'M, hpay, ht, hot, hcs⟩ := hle03 p o hrRealM hpRealM
    refine ⟨o', ?_, hpay, ht, hot, hcs⟩
    unfold lkHeapMaskTwoZone at ho'M
    unfold lkHeapMaskTwoZone H_sub' lkHeapReachPart
    rw [ite_eq_left hrReal']; exact ho'M
  have hclM0 : HeapClosed (lkHeapMaskTwoZone H_real)
      (HeapReach (lkHeapMaskTwoZone H_real) (rcSupp (fun q => R_loc0 q + rcFull R_env R q))) :=
    heapClosed_reach (lkHeapMaskTwoZone H_real) _
  have hcsWf3 : SfMemSafeCachesWf H_r' R_pin cs :=
    ktcw_cachesWf_mask_mono_on hle03
      (fun q _ => by unfold msLocRc; omega)
      (fun q _ => by unfold msLocRc; omega) hcsWf
  have hd1_3 : LkLiveObjAtH H_r' dyn.d1 :=
    if h0 : dyn.d1 = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (ktcw_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega))
      (lkLiveObjAtH_mask_iff.mpr hd1))
  have hd2_3 : LkLiveObjAtH H_r' dyn.d2 :=
    if h0 : dyn.d2 = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (ktcw_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega))
      (lkLiveObjAtH_mask_iff.mpr hd2))
  have hd3_3 : LkLiveObjAtH H_r' dyn.dn :=
    if h0 : dyn.dn = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (ktcw_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega))
      (lkLiveObjAtH_mask_iff.mpr hd3))
  have hch3 : LiveLctxChainMemSafe H_r' lctxNodes dyn.head :=
    liveLctxChainMemSafe_mask_iff.mp (ktcw_lctxChain_mono_on hle03 hclM0
      (fun _ => TwoZoneReach.root (by
        unfold rcSupp msLocRc rcUnit
        by_cases h0 : dyn.head = 0#64
        · rw [h0] at hch
          cases hch with
          | cons _ hc _ _ => exact absurd rfl hc.1
        · simp; omega))
      (liveLctxChainMemSafe_mask_iff.mpr hch))
  have hlp3 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_r' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_r' (rcSupp cfgMs.R_env) dyn.lpP)) := by
    rcases hlp with h0 | ⟨lps0, hlpL, h1 | hRlp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨lps0, liveLpsIn_mask_iff.mp (ktcw_lps_mono_on hle03 hclM0
        (fun hn => absurd h1 hn) (liveLpsIn_mask_iff.mpr hlpL)), Or.inl h1⟩
    · have hRlp' : HeapReach H_r' (rcSupp cfgMs.R_env) dyn.lpP :=
        heapReach_mask_iff.mp (heapReach_mono_leOn_sub
          (heapClosed_reach (lkHeapMaskTwoZone H_real) _) hle03
          (fun q hq => TwoZoneReach.root (by
            unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; rw [← hRenv]; omega)) dyn.lpP
          (heapReach_mask_iff.mpr hRlp))
      exact Or.inr ⟨lps0,
        liveLpsIn_mask_iff.mp (ktcw_lps_mono_on hle03 hclM0
          (fun _ => heapReach_mono_root (fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; rw [← hRenv]; omega) dyn.lpP
            (heapReach_mask_iff.mpr hRlp))
          (liveLpsIn_mask_iff.mpr hlpL)),
        Or.inr hRlp'⟩
  have hng3 : LiveNameIn H_r' ngPfx pfxNm :=
    liveNameIn_mask_iff.mp (liveNameIn_mono_on hle03 hclM0
      (TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp; omega))
      (liveNameIn_mask_iff.mpr hng))
  exact ⟨hMs3, hcsWf3, hd1_3, hd2_3, hd3_3, hch3, hlp3, hng3⟩

private theorem ktcw_framed_post_free
    {cfgMs : SfTcMemSafeCfg} {dyn : SfTcDyn} {cs : SfTcCaches} {ngPfx ngIdx raw : BitVec 64}
    {capRaw : Nat} {rawBase A_ext' A : AllocMap} {mEnv mEnv' mExt' mF : Mem 64}
    (hRawFr : RawBaseFramedIn cfgMs rawBase mEnv)
    (hFrCs : LkExtFramed cs.bufLive (cs.mem cfgMs.st))
    (hFrExt' : LkExtFramed A_ext' (Eq mExt'))
    (hFrF : LkExtFramed A (Eq mF))
    (hrawParts : (allocMapUnion rawBase cs.bufLive) raw = none ∧ A raw = none)
    (hDisjBcA : ∀ p, (allocMapUnion rawBase cs.bufLive) p = none ∨ A p = none)
    (hDBE3 : ∀ p, ((allocMapUnion rawBase cs.bufLive).insert raw capRaw) p = none ∨ A_ext' p = none)
    (hDEA3 : ∀ p, A_ext' p = none ∨ A p = none)
    (hDom03 : ∀ q c, allocMapUnion ((allocMapUnion rawBase cs.bufLive).insert raw capRaw) A q =
      some c → q ∈ mEnv → q ∈ mEnv') :
    let A_bc := allocMapUnion rawBase cs.bufLive
    let FrM4 : Mem 64 → Prop :=
      msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF
    (∀ p, rawBase p = none ∨ A_ext' p = none) ∧
    (∀ p, A_ext' p = none ∨ cs.bufLive p = none) ∧
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive)) A =
      allocMapUnion A_bc (allocMapUnion A_ext' A) ∧
    (∀ p, allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive) p = none ∨ A p = none) ∧
    RawBaseFramedIn cfgMs rawBase mEnv' ∧
    (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)).erase raw =
      allocMapUnion A_bc (allocMapUnion A_ext' A) ∧
    LkExtFramed (allocMapUnion A_bc (allocMapUnion A_ext' A)) FrM4 := by
  let A_bc := allocMapUnion rawBase cs.bufLive
  let FrM4 : Mem 64 → Prop :=
    msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF
  have hAextRaw : A_ext' raw = none := by
    rcases hDBE3 raw with h | h
    · rw [AllocMap.insert_self] at h; cases h
    · exact h
  have hDisjBcE3 : ∀ p, A_bc p = none ∨ A_ext' p = none := fun p => by
    by_cases hp : p = raw
    · subst hp; exact Or.inr hAextRaw
    · rcases hDBE3 p with h | h
      · rw [AllocMap.insert_ne _ hp] at h; exact Or.inl h
      · exact Or.inr h
  have hDisjRE3 : ∀ p, rawBase p = none ∨ A_ext' p = none := fun p =>
    (hDisjBcE3 p).imp (fun h => (ktcw_allocMapUnion_none_iff.mp h).1) id
  have hDisjEC3 : ∀ p, A_ext' p = none ∨ cs.bufLive p = none := fun p =>
    (hDisjBcE3 p).symm.imp id (fun h => (ktcw_allocMapUnion_none_iff.mp h).2)
  have hAbase3_eq : allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive) =
      allocMapUnion A_bc A_ext' := by
    rw [ktcw_allocMapUnion_comm_disj hDisjEC3, ← ktcw_allocMapUnion_assoc]
  have hAfull3_eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive)) A =
      allocMapUnion A_bc (allocMapUnion A_ext' A) := by
    rw [hAbase3_eq, ktcw_allocMapUnion_assoc]
  have hDisjBA3 : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive) p = none ∨
      A p = none := fun p => by
    rw [hAbase3_eq]
    rcases hDisjBcA p with h1 | h2
    · rcases hDEA3 p with h3 | h4
      · exact Or.inl (ktcw_allocMapUnion_none_iff.mpr ⟨h1, h3⟩)
      · exact Or.inr h4
    · exact Or.inr h2
  have hRawFr3 : RawBaseFramedIn cfgMs rawBase mEnv' := fun q c hqc =>
    (hRawFr q c hqc).imp id fun hInE => by
      have hqNe : q ≠ raw := fun h => by
        subst h; have := (ktcw_allocMapUnion_none_iff.mp hrawParts.1).1
        rw [hqc] at this; cases this
      exact hDom03 q c (by
        unfold allocMapUnion; rw [AllocMap.insert_ne _ hqNe, hqc]) hInE
  have hEraseEq :
      (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)).erase raw =
        allocMapUnion A_bc (allocMapUnion A_ext' A) := by
    rw [ktcw_allocMapUnion_erase_left
      (ktcw_allocMapUnion_none_iff.mpr ⟨hAextRaw, hrawParts.2⟩),
      ktcw_allocMap_erase_insert hrawParts.1]
  have hFrM4 : LkExtFramed (allocMapUnion A_bc (allocMapUnion A_ext' A)) FrM4 := by
    intro q c hqc mX hmX; unfold allocMapUnion at hqc
    cases h1 : A_bc q with
    | some v1 =>
      unfold A_bc allocMapUnion at h1
      cases hr1 : rawBase q with
      | some vr =>
        rcases hRawFr3 q vr hr1 with hInM | hInE
        · exact sep_mem_of_left
            (by dsimp only [FrM4] at hmX; fperm hmX : (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ _) mX)
            (fun _ hmT => hInM dyn ngPfx ngIdx _ hmT)
        · exact sep_mem_of_left
            (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mEnv' ⋆ _) mX)
            (fun _ hx => hx ▸ hInE)
      | none =>
        rw [hr1] at h1
        exact sep_mem_of_left
          (by dsimp only [FrM4] at hmX; fperm hmX : (cs.mem cfgMs.st ⋆ _) mX) (hFrCs q v1 h1)
    | none =>
      rw [h1] at hqc; dsimp only at hqc
      cases h2 : A_ext' q with
      | some v2 =>
        exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mExt' ⋆ _) mX)
          (hFrExt' q v2 h2)
      | none =>
        rw [h2] at hqc
        exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mF ⋆ _) mX)
          (hFrF q c hqc)
  exact ⟨hDisjRE3, hDisjEC3, hAfull3_eq, hDisjBA3, hRawFr3, hEraseEq, hFrM4⟩

private theorem ktcw_whnfCoreFail0 {Γext Ψ cfgMs rawBase extInv H0 R0 A F d x m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0)
    (hK : ∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 →
      Q0 (false, 0#64, ec, ()) m1) :
    lkTcFullRecEnv Γext 2 "lean__tc_whnf_core" [i64, i64, i64, .bool, .bool] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, x, false, false, ()) m0 Q0 (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hSetErr : ∀ {H1 m1 code Q1}, code ≠ 0#32 →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 →
      (∀ H2 m2, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R0 A F d 0 m2 → Q1 () m2) →
      cCall Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] []
        (cfgMs.tc, code, 0#64, 0#64, 0#64, ()) Q1 m1 := fun {H1 m1 code Q1} hc hI1 hK1 =>
    ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
        (msReach_setErr_spec hI1 (fun hle h => extMono hle h) hc (Or.inl rfl) (Or.inl rfl)
          (Or.inl rfl) fun H2 m2 hext hI2 =>
            hK1 H2 m2 (msStep_mask (msStep_of_heapExt hext)) hI2)),
      fun _ _ hp => hp⟩
  have hFnC : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnC ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  have hMemW : (lean__tc_whnf_core_cached.sig) ∈ lkTcFullRecMod.fns.map Fn.sig :=
    List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mfn))
  refine ⟨Q0, Or.inl ⟨hMemW, (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega, ?_⟩⟩,
    fun _ _ hp => hp⟩
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_whnfRem_intro hFnW ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter]
  have hErr := hI0
  rcases hErr with ⟨_, _, _, _, dyn0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hfl0, _, _, _, _, _, _, _, _, hm0⟩
  have hflEq0 : dyn0.fl = 0#64 := BitVec.eq_of_toNat_eq (by change dyn0.fl.toNat = 0; omega)
  have hOnFail : ∀ {H1 m1}, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 →
      mTcErrCode (lkTcFullStepPrev Γext 0) cfgMs.tc 14#32
        (fun ec m' => Q0 (false, 0#64, ec, ()) m') m1 := by
    intro H1 m1 hMs1 hI1
    have hE1 := hI1
    rcases hE1 with ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
    refine ⟨dyn1.err, _,
      by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; fperm hm1, ?_⟩
    dsimp only
    by_cases he1 : dyn1.err ≠ 0#32
    · rw [ite_eq_left he1]; exact hK dyn1.err H1 m1 hMs1 hI1
    · rw [ite_eq_right he1]
      have hSet0 := hSetErr (code := 14#32)
        (Q1 := fun () m2 => mRd32 (cfgMs.tc + 72#64)
          (fun err => Q0 (false, 0#64, if err ≠ 0#32 then err else 14#32, ())) m2)
        (by decide) hI1 fun H2 m2 hMs2 hI2 => by
          have hE2 := hI2
          rcases hE2 with ⟨_, _, _, _, dyn2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2⟩
          exact ⟨dyn2.err, _,
            by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2,
            hK _ H2 m2 (khd_msStep_mask_trans hI0 hMs1 hMs2) hI2⟩
      rcases hSet0 with ⟨P0, hG0, hP0⟩
      exact ⟨P0, Or.inr ⟨by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn, hG0⟩, hP0⟩
  refine ⟨dyn0.err, _,
    by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm0; fperm hm0, ?_⟩
  dsimp only
  by_cases he0 : dyn0.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hOnFail (msStep_refl _ _ _) hI0
  · rw [ite_eq_right he0]
    refine ⟨dyn0.recD, dyn0.maxRecD, dyn0.fl, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm0; fperm hm0, ?_⟩
    by_cases hrd : dyn0.recD.ult dyn0.maxRecD = false
    · rw [ite_eq_left hrd]
      have hS := hSetErr (code := 14#32)
        (Q1 := fun () m1 => mTcErrCode (lkTcFullStepPrev Γext 0) cfgMs.tc 14#32
          (fun ec m' => Q0 (false, 0#64, ec, ()) m') m1)
        (by decide) hI0 fun H1 m1 hMs1 hI1 => hOnFail hMs1 hI1
      rcases hS with ⟨P0, hG0, hP0⟩
      exact ⟨P0, Or.inr ⟨by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn, hG0⟩, hP0⟩
    · rw [ite_eq_right hrd, ite_eq_left hflEq0]
      have hS := hSetErr (code := 17#32)
        (Q1 := fun () m1 => mTcErrCode (lkTcFullStepPrev Γext 0) cfgMs.tc 14#32
          (fun ec m' => Q0 (false, 0#64, ec, ()) m') m1)
        (by decide) hI0 fun H1 m1 hMs1 hI1 => hOnFail hMs1 hI1
      rcases hS with ⟨P0, hG0, hP0⟩
      exact ⟨P0, Or.inr ⟨by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn, hG0⟩, hP0⟩

private theorem ktcw_ensureErr_ok {Γext Ψ cfgMs rawBase extInv H0 R0 A F d err m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0)
    (hK : ∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 → Q0 m1) :
    TypeChecker.EngineWpCore.mTcEnsureErr Γext cfgMs.tc err Q0 m0 := by
  have hE := hI0
  rcases hE with ⟨_, _, _, _, dyn0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm0⟩
  refine ⟨dyn0.err, _,
    by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm0; fperm hm0, ?_⟩
  dsimp only
  by_cases hc : dyn0.err = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
        (msReach_setErr_spec hI0 (fun hle h => extMono hle h) hc.2 (Or.inl rfl) (Or.inl rfl)
          (Or.inl rfl) fun H1 m1 hext hI1 =>
            hK H1 m1 (msStep_mask (msStep_of_heapExt hext)) hI1)),
      fun _ _ hp => hp⟩
  · rw [ite_eq_right hc]; exact hK H0 m0 (msStep_refl _ _ _) hI0

private theorem ktcw_whnf_hitInsert_ok {Γext Ψ cfgMs rawBase extInv H H3 R A F d e ar eE0 rE m0 m3}
    {Qlean : Post [.bool, i64, i32]}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d 0 m0)
    (hMs3 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3))
    (hInv3 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 (rcAdd1 R ar) A F d 0 m3)
    (he3 : LiveExprIn H3 e eE0) (hrL3 : LiveExprIn H3 ar rE)
    (hRetErr : ∀ {H1 m1 err1}, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d 0 m1 →
      Qlean (false, 0#64, err1, ()) m1)
    (hRetOk : ∀ {H4 m4},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 (rcAdd1 R ar) A F d 0 m4 →
      LiveExprIn H4 ar rE → Qlean (true, ar, 0#32, ()) m4) :
    cCall1 (lkTcFullStepPrev Γext 2) "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
      (cfgMs.rt, cfgMs.pool, cfgMs.st + 112#64, e, ar, ()) (fun ins m4 =>
        if ins = 2#32 then
          mTcFailOom (lkTcFullStepPrev Γext 2) cfgMs.tc
            (fun ec => cDec (lkTcFullStepPrev Γext 2) cfgMs.rt ar
              (fun m' => Qlean (false, 0#64, ec, ()) m')) m4
        else Qlean (true, ar, 0#32, ()) m4) m3 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLift3 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m1 Q1}, Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 2 ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hIns : Γext "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfgMs.rt, cfgMs.pool, cfgMs.st + 112#64, e, ar, ()) m3
      (fun (ins, ()) m4 => ∃ H4,
        MsStep cfgMs.R_env (rcAdd1 R ar) (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 (rcAdd1 R ar) A F d 0 m4)
      (fun _ _ _ _ => False) :=
    hLiftExt (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_tcw 33) _ _ _ _
        (msReach_mapInsert_spec (slot := .whnfCore) hInv3
          (fun hle h => extMono hle h) (fun h => extFramed h)
          he3 hrL3 fun _ H4 m4 hMs4 hI4 => ⟨H4, msStep_mask hMs4, hI4⟩))
  refine ⟨_, hLift3 (ex := Extern.mk "lk_expr_map_insert"
    [i64, i64, i64, i64, i64] [i32]) (by mext) hIns, ?_⟩
  rintro ⟨ins, ⟨⟩⟩ m4 ⟨H4, hMs4, hInv4⟩
  by_cases hins2 : ins = 2#32
  · rw [ite_eq_left hins2]
    have hS := hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
        (msReach_setErr_spec
          (Q := fun () m5 => mRd32 (cfgMs.tc + 72#64) (fun err =>
            cDec (lkTcFullStepPrev Γext 2) cfgMs.rt ar
              (fun m' => Qlean (false, 0#64, if err ≠ 0#32 then err else 15#32, ()) m')) m5)
          hInv4 (fun hle h => extMono hle h) (by decide : (15#32 : BitVec 32) ≠ 0#32)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H5 m5 hext hI5 => by
            have hE5 := hI5
            rcases hE5 with ⟨_, _, _, _, dyn5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩
            refine ⟨dyn5.err, _,
              by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm5; fperm hm5, ?_⟩
            have hD := hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm hC.hDecExt _ _ _ _
                (msReach_lk_dec_spec
                  (Q := fun _ m' =>
                    Qlean (false, 0#64, if dyn5.err ≠ 0#32 then dyn5.err else 15#32, ()) m')
                  hI5 (fun hle h => extMono hle h) (fun h => extFramed h) fun _ H6 m6 hMs6 hI6 =>
                    hRetErr (khd_msStep_mask_trans hInv0 hMs3
                      (khd_msStep_mask_trans_add1 (R := R) (x := ar) hInv3 (msStep_weaken_add1 hMs4)
                        (khd_msStep_mask_trans_add1 (R := R) (x := ar) hInv4
                          (msStep_weaken_add1
                            (msStep_mask (msStep_of_heapExt (R := rcAdd1 R ar) hext)))
                          (msStep_mask hMs6)))) hI6))
            exact ⟨_, hLift3 (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) hD,
              fun _ _ hp => hp⟩))
    exact ⟨_, hLift3 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) hS, fun _ _ hp => hp⟩
  · rw [ite_eq_right hins2]
    have hrL4 : LiveExprIn H4 ar rE :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
        (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
        (liveExprIn_mask_iff.mpr hrL3))
    exact hRetOk (khd_msStep_mask_trans hInv0 hMs3 (msStep_weaken_add1 hMs4)) hInv4 hrL4

private theorem ktcw_failOom_ok {Γext Ψ cfgMs rawBase extInv H0 R0 A F d m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0)
    (hK : ∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 → Q0 ec m1) :
    mTcFailOom Γext cfgMs.tc Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
      (msReach_setErr_spec hI0 (fun hle h => extMono hle h) (by decide) (Or.inl rfl) (Or.inl rfl)
        (Or.inl rfl) fun H1 m1 hext hI1 => by
          have hE1 := hI1
          rcases hE1 with ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
          exact ⟨dyn1.err, _,
            by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; fperm hm1,
            hK _ H1 m1 (msStep_mask (msStep_of_heapExt hext)) hI1⟩)),
    fun _ _ hp => hp⟩

/-! ## 1. Fixed-`eE` Live Kissat HIT `lk_tc_accel_dispatch` & `lk_tc_unfold_definition` -/

public section

/-- **Fixed-`eE` Live Kissat HIT+MISS `lk_tc_accel_dispatch` in `semAt Γ1b k`
(`v2KissatToCic_accelDispatch_memReach_semAt_ok`):**
identical to `v2KissatHit_accelDispatch_memReach_semAt_ok`, EXCEPT `hHitToDyn` is linked directly
to the exact input expression `eE` via `LiveExprIn H e eE`, enabling zero-`hToCic` discharge from
the input expression's `HasTypeCastB` typing derivation! -/
theorem v2KissatToCic_accelDispatch_memReach_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    {P_cs : SfTcCaches → Prop}
    (hInv : v2KissatMsInvCs cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) P_cs H R A F d kf m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2KissatMsInvCs cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) P_cs H' (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m' →
      (ar ≠ 0#64 →
        (∃ eE H_r, LiveExprIn H e eE ∧
          V2KissatLiveNb5Hit lkenv mvM H_r eE ar ∧
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H_r eE ar) ∧
        (∃ rc : Nat, LiveExprIn H' ar (.lit (.natVal rc))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hTc, hSt, hRt, hPool, hEnvP, hEnvV, hHk, hSaf, hNatM, hM0, hRenv, hLke⟩ := hCfgEq
  have hSpec : lkTcAccelDispatchSpec Ψ (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    obtain ⟨eE, hE, _, hcohE, htrE⟩ := hd
    rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hPcs, hmF, hAF, hFrF, hPlug, hmEnvMs, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
      hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hm⟩
    let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32
    let R_loc0 : BitVec 64 → Nat := msLocRc dyn cs R_pin ngPfx
    let R_tot0 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q
    have hAlg : LkAlgHeapInvLe 0 H_real R_tot0 := by
      refine ⟨hwf, hnd, ?_, hmpz, hmpzLe, hcsSz, ?_, ?_⟩
      · intro p ex hex; rw [← hM0]; exact hmd p ex hex
      · simpa only [R_tot0, R_loc0, hRenv] using hrc
      · intro p hp; exact hLive p (by simpa only [R_tot0, R_loc0, hRenv] using hp)
    have hMpzR : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
      have h0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      simpa only [R_tot0, R_loc0, hRenv] using h0
    have hE_r : LiveExprIn H_real e eE := liveExprIn_mono (lkHeapStrictSub_le hSub) hE
    have hRE_r : HeapReach H_real (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
      heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; omega) e
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) e (hRenv ▸ hRE))
    have hinv : LkLiveHeapInv cfg.base.rt H_real m :=
      lkTwoZoneExt_to_liveHeapInv (by rw [← hRt]; fperm hm) hcsSz
    obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := ktcw_extInv_hooks_lens hPlug
    let A_bc : AllocMap := allocMapUnion rawBase cs.bufLive
    have hAbase_eq : allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) =
        allocMapUnion A_bc A_ext := by
      rw [ktcw_allocMapUnion_comm_disj hDisjEC, ← ktcw_allocMapUnion_assoc]
    have hAfull_eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A =
        allocMapUnion A_bc (allocMapUnion A_ext A) := by
      rw [hAbase_eq, ktcw_allocMapUnion_assoc]
    have hDisjBcE : ∀ p, A_bc p = none ∨ A_ext p = none := fun p => by
      rcases hDisjRE p with h1 | h2
      · rcases hDisjEC p with h3 | h4
        · exact Or.inr h3
        · exact Or.inl ((ktcw_allocMapUnion_none_iff).mpr ⟨h1, h4⟩)
      · exact Or.inr h2
    have hDisjBcA : ∀ p, A_bc p = none ∨ A p = none := fun p => by
      rcases hDisjBA p with h1 | h2
      · rw [hAbase_eq] at h1
        exact Or.inl (ktcw_allocMapUnion_none_iff.mp h1).1
      · exact Or.inr h2
    have hDisjEA : ∀ p, A_ext p = none ∨ A p = none := fun p => by
      rcases hDisjBA p with h1 | h2
      · rw [hAbase_eq] at h1
        exact Or.inl (ktcw_allocMapUnion_none_iff.mp h1).2
      · exact Or.inr h2
    let FtcRest : Mem 64 → Prop :=
      msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mF
    have hmHook : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
      have hm1 : (Eq mExt ⋆ (LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
        rw [← hAfull_eq, ← hRt]; dsimp only [FtcRest]; fperm hm
      have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH) hm1
      fperm h1
    have mkRej : ∀ m',
        (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
         (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
           (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ FtcRest)) m' → Q (0#64, ()) m' :=
      fun m' hm' => by
        obtain ⟨mExt', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
          ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses
            (rej + 1#64) ⋆ Fh) ⋆ _) m')
        exact hQ 0#64 H m' (msStep_refl _ _ _)
          (by rw [ite_eq_left rfl]
              exact ⟨mF, mExt', mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
                lctxNodes, hPcs, hmF, hAF, hFrF, hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE',
                hmEnvMs, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz,
                hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
                hngIdx, by
                  have h1 := sep_iff.mpr ⟨mExt', mR', hu', hd', rfl, hmR'⟩
                  dsimp only [FtcRest] at h1; rw [← hAfull_eq, ← hRt] at h1; fperm h1⟩)
          (fun h => absurd rfl h)
    unfold lkTcAccelDispatchSpec
    refine ⟨cfgMs.hooks, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
    rw [hHk, ite_eq_right hHooksNe]
    refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmHook, ?_⟩
    have hnotDis : ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
      rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
    have heP := ktcw_liveExpr_ptr_props hE_r
    rw [ite_eq_right hnotDis,
      ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
    obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE_r
    refine ⟨eHdr, _, by fperm hmED, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; exact mkRej
    rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact mkRej
    rw [ite_eq_right hgrE]
    refine ⟨cfgMs.st, cfgMs.rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by rw [← hAfull_eq]; dsimp only [FtcRest]; fperm hm :
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty
         (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ (Eq mExt ⋆ FtcRest)) m)
      fun raw m1 hres => ?_
    dsimp only
    rcases hres with ⟨rfl, hm1⟩ |
      ⟨capRaw, hrawNe, _, h96le, _, _, _, _, hrawNone, _, hm1⟩
    · rw [ite_eq_left rfl]
      refine ktcw_setErr_mem (by dsimp only [FtcRest] at hm1; fperm hm1) fun err' m2 hE0 hm2 => ?_
      exact hQ 0#64 H m2 (msStep_refl _ _ _)
        (by rw [ite_eq_left rfl]
            exact ⟨mF, mExt, mEnv, H_real, { dyn with err := err' }, cs, R_pin, R_ext, A_ext,
              ngPfx, ngIdx, pfxNm, lctxNodes, hPcs, hmF, hAF, hFrF, hPlug, hmEnvMs, hRawFr, hSub,
              hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive,
              hcsWf, hfl, fun h => herr0 (hE0 h), hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
              by rw [hAfull_eq]; fperm hm2⟩)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hrawNe]
      have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
      have hspRaw := TypeChecker.EngineWpState.region_split_r (p := raw) (n1 := 96)
        (n2 := capRaw - 96) (n := capRaw) (by omega) (by omega)
        (by fperm hm1 :
          (region raw capRaw ⋆
           (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty
              ((allocMapUnion A_bc (allocMapUnion A_ext A)).insert raw capRaw) ⋆
            Eq mExt ⋆ FtcRest)) m1)
      have hrawParts := ktcw_allocMapUnion_none_iff.mp hrawNone
      have hrawParts2 := ktcw_allocMapUnion_none_iff.mp hrawParts.2
      rw [ktcw_allocMapUnion_insert_left] at hspRaw
      have hmEnvCov : lkEnvLiveMemVerCov H_real cfg.R_env cfg.base.envP cfg.base.envVer lkenv
          mEnv := by
        simpa only [hRenv, hEnvP, hEnvV, hLke] using hmEnvMs.1
      have hCache : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv :=
        hEnvPin mEnv hmEnvMs.2.1
      have henvNe : cfg.base.envP ≠ 0#64 := hmEnvCov.1.1
      obtain ⟨mEnvR, hmEnvIff⟩ := ktcw_cell64_split_eq hmEnvCov.2.1
      have hspRawV : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR ⋆
          region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
          LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
            (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
          msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mExt ⋆ Eq mF) m1 := by
        have hPre : (Eq mEnv ⋆ (region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
            LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
              (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
            msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mExt ⋆ Eq mF)) m1 := by
          dsimp only [FtcRest] at hspRaw; rw [← hRt]; fperm hspRaw
        have h1 := sep_mono (P := Eq mEnv)
          (P' := cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR)
          (fun _ hx => (hmEnvIff _).mp hx) hPre
        fperm h1
      let FdispRest : Mem 64 → Prop :=
        msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ Eq mF
      let R1 : Mem 64 → Prop :=
        lkLocalCtxMem (cfgMs.tc + 8#64) dyn.head dyn.numIdx cfgMs.pool ⋆
        cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆
        cell (t := i32) (cfgMs.tc + 36#64) dyn.er ⋆
        cell64 (cfgMs.tc + 40#64) dyn.lpP ⋆ cell64 (cfgMs.tc + 48#64) dyn.recD ⋆
        cell64 (cfgMs.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfgMs.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆
        cell64 cfgMs.st cfgMs.rt ⋆ cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆
        lkNameGenMem (cfgMs.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆
        cell64 (cfgMs.st + 208#64) (lkTcEnvVerTag cfgMs.envP cfgMs.envVer) ⋆
        Eq mEnvR ⋆ region (raw + 96#64) (capRaw - 96) ⋆
        LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        Eq mExt ⋆ Eq mF
      refine ⟨cfgMs.envP, dyn.fl, R1, ?_⟩; rw [hEnvP, ite_eq_right henvNe]
      refine ⟨cfg.base.envVer, by
        dsimp only [R1]; rw [hEnvP]; unfold msTcFixedMem lkTypeCheckerMem at hspRawV
        rw [hEnvP] at hspRawV; fperm hspRawV, fun m2 hm2 => ?_⟩
      have hm2Env : (LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv ⋆ Eq mExt ⋆ FdispRest) m2 := by
        have h1 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR) ⋆
            (LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
              (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
               dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
             Eq mExt ⋆ FdispRest)) m2 := by
          dsimp only [R1] at hm2; dsimp only [FdispRest]; unfold msTcFixedMem lkTypeCheckerMem
          rw [hEnvP, hEnvV] at hm2 ⊢; fperm hm2
        have h2 := sep_mono (P' := Eq mEnv) (fun _ hx => (hmEnvIff _).mpr hx) h1; fperm h2
      have hDisjBE' : ∀ p, (A_bc.insert raw capRaw) p = none ∨ A_ext p = none := fun p => by
        by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.1
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBcE p
      have hDisjBA' : ∀ p, (A_bc.insert raw capRaw) p = none ∨ A p = none := fun p => by
        by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.2
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBcA p
      have hFrCs : LkExtFramed cs.bufLive (cs.mem cfgMs.st) :=
        UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed hcsWf
      have hFrRest' : LkExtFramed (allocMapUnion (A_bc.insert raw capRaw) A)
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
            dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ FdispRest) := by
        intro q c hqc mX hmX; unfold allocMapUnion at hqc
        cases h1 : (A_bc.insert raw capRaw) q with
        | some v1 =>
          by_cases hqr : q = raw
          · subst hqr
            exact sep_mem_of_left
              (by fperm hmX : (TypeChecker.LiveAccelWp.lkWhnfCtxMem q cfg.base.envP 0#64 0#64
                0#64 0#64 0#64 0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ _)
                mX) (fun _ => ktcw_whnfCtx_mem_base)
          · rw [AllocMap.insert_ne _ hqr] at h1
            unfold A_bc allocMapUnion at h1
            cases hr1 : rawBase q with
            | some vr =>
              rcases hRawFr q vr hr1 with hInM | hInE
              · exact sep_mem_of_left
                  (by dsimp only [FdispRest] at hmX; fperm hmX :
                    (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ _) mX)
                  (fun _ hmT => hInM dyn ngPfx ngIdx _ hmT)
              · exact sep_mem_of_left (by fperm hmX : (Eq mEnv ⋆ _) mX) (fun _ hx => hx ▸ hInE)
            | none =>
              rw [hr1] at h1
              exact sep_mem_of_left
                (by dsimp only [FdispRest] at hmX; fperm hmX : (cs.mem cfgMs.st ⋆ _) mX)
                (hFrCs q v1 h1)
        | none =>
          rw [h1] at hqc
          exact sep_mem_of_left
            (by dsimp only [FdispRest] at hmX; fperm hmX : (Eq mF ⋆ _) mX)
            (hFrF q c hqc)
      rw [hRt]
      refine v2KissatHit_tryReduceAccelGated_live_sound apiP ro Ψ_in Ψ hΨinM hΨNb hCkM hDqM
        cfg hmE hBP hHooksNe hCb0 hCbBind (hRt ▸ cfgMs.rtNe) hrawNe (hLke ▸ cfgMs.recArityLt)
        (fun H' res hLH => hHitToDyn eE H' res hE hLH) hPlug hmEnvCov hCache hDisjBE' hDisjEA
        hFrRest' hAlg hMpzR hE_r hRE_r hm2Env
        fun ar werr' H_r' R_ext' A_ext' mEnv' mExt' m3 hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hCache3
          hDom03 hDBE3 hDEA3 hWerr3 hHit3 hm3 => ?_
      have hAextRaw : A_ext' raw = none := by
        rcases hDBE3 raw with h | h
        · rw [AllocMap.insert_self] at h; cases h
        · exact h
      let R3 : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.base.rt H_r' LkPersistMap.empty
          (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
        cell64 cfgMs.tc cfgMs.st ⋆
        lkLocalCtxMem (cfgMs.tc + 8#64) dyn.head dyn.numIdx cfgMs.pool ⋆
        cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆
        cell (t := i32) (cfgMs.tc + 36#64) dyn.er ⋆
        cell64 (cfgMs.tc + 40#64) dyn.lpP ⋆ cell64 (cfgMs.tc + 48#64) dyn.recD ⋆
        cell64 (cfgMs.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfgMs.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆
        cell64 cfgMs.st cfgMs.rt ⋆ cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆
        cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆
        lkNameGenMem (cfgMs.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆
        cell64 (cfgMs.st + 208#64) (lkTcEnvVerTag cfgMs.envP cfgMs.envVer) ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF
      refine ⟨dyn.fl, dyn.fl, werr', cfg.base.envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        cfg.base.envP, cfg.base.envVer, 0#32, 1#32, 1#32, R3,
        by dsimp only [FdispRest, R3] at hm3 ⊢; unfold msTcFixedMem lkTypeCheckerMem at hm3
           fperm hm3,
        fun m4 hm4 => ?_⟩
      let FrM4 : Mem 64 → Prop :=
        msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF
      obtain ⟨hDisjRE3, hDisjEC3, hAfull3_eq, hDisjBA3, hRawFr3, hEraseEq, hFrM4⟩ :=
        ktcw_framed_post_free (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
          hRawFr hFrCs (khd_extInv_framed hPlug3) hFrF ⟨hrawParts.1, hrawParts2.2⟩ hDisjBcA
          hDBE3 hDEA3 hDom03
      have hm4Mrg : (LkTwoZoneExtInv cfg.base.rt H_r' LkPersistMap.empty
          (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
          region raw capRaw ⋆ FrM4) m4 := by
        have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
            (LkTwoZoneExtInv cfg.base.rt H_r' LkPersistMap.empty
              (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆ FrM4)) m4 := by
          dsimp only [R3] at hm4; dsimp only [FrM4]; unfold msTcFixedMem lkTypeCheckerMem
          fperm hm4
        rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
          (by omega) (by omega)] at hsp4
        fperm hsp4
      refine lkTwoZoneExt_free_buf hrawNe (by omega)
        (by rw [← ktcw_allocMapUnion_insert_left]; exact AllocMap.insert_self _ _ _)
        (hEraseEq.symm ▸ hFrM4) hm4Mrg fun m5 hm5 => ?_
      rw [hEraseEq, ← hRt] at hm5
      let R_tot3 : BitVec 64 → Nat :=
        fun q => (R_loc0 q + R_ext' q) + rcFull cfg.R_env (if ar = 0#64 then R else rcAdd1 R ar) q
      let H_sub' := lkHeapReachPart H_r' (rcSupp R_tot3)
      have hSub3 : LkHeapStrictSub H_sub' H_r' (rcSupp R_tot3) :=
        lkHeapReachPart_strictSub hMpz3
      obtain ⟨hMs3, hcsWf3, hd1_3, hd2_3, hd3_3, hch3, hlp3, hng3⟩ :=
        ktcw_postFields_mono (R_ext' := R_ext') (ar := ar) hRenv hSub hle03 hcsWf hd1 hd2 hd3 hch
          hlp hng
      have hmEnv3Ms : SfEnvCovPinned cfgMs H_r' mEnv' :=
        ⟨by simpa only [hRenv, hEnvP, hEnvV, hLke] using hmEnv3,
         hEnvPinOut mEnv' hCache3, hHeapPinOut H_r'⟩
      have mkInv : ∀ (dyn' : SfTcDyn) (mX : Mem 64),
          dyn'.head = dyn.head → dyn'.lpP = dyn.lpP → dyn'.d1 = dyn.d1 → dyn'.d2 = dyn.d2 →
          dyn'.dn = dyn.dn → dyn'.fl = dyn.fl →
          (dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64) →
          (LkTwoZoneExtInv cfgMs.rt H_r' LkPersistMap.empty
            (allocMapUnion A_bc (allocMapUnion A_ext' A)) ⋆
           msTcFixedMem cfgMs dyn' ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆
           Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF) mX →
          v2KissatMsInvCs cfgMs rawBase extInv P_cs H_sub'
            (if ar = 0#64 then R else rcAdd1 R ar) A F d kf mX := by
        intro dyn' mX h1 h2 h3 h4 h5 h6 herr' hmX
        have hLocEq : msLocRc dyn' cs R_pin ngPfx = R_loc0 := by
          funext q; unfold R_loc0 msLocRc diagRc; rw [h1, h3, h4, h5]
        have hRtotEq : (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext' p) +
            rcFull cfgMs.R_env (if ar = 0#64 then R else rcAdd1 R ar) p) = R_tot3 := by
          funext q; simp only [hLocEq, R_tot3, hRenv]
        refine ⟨mF, mExt', mEnv', H_r', dyn', cs, R_pin, R_ext', A_ext', ngPfx, ngIdx, pfxNm,
          lctxNodes, hPcs, hmF, hAF, hFrF, hPlug3, hmEnv3Ms, hRawFr3, hRtotEq.symm ▸ hSub3,
          hDisjRE3, hDisjRC, hDisjEC3, hDisjBA3, hAlg3.1, hAlg3.2.1,
          fun p ex hex => by rw [hM0]; exact hAlg3.2.2.1 p ex hex,
          hAlg3.2.2.2.1, hAlg3.2.2.2.2.1, hAlg3.2.2.2.2.2.1,
          hRtotEq.symm ▸ hAlg3.2.2.2.2.2.2.1, hRtotEq.symm ▸ hAlg3.2.2.2.2.2.2.2,
          hcsWf3, h6 ▸ hfl, herr', h3 ▸ hd1_3, h4 ▸ hd2_3, h5 ▸ hd3_3, hlen, h1 ▸ hch3,
          h2 ▸ hlp3, hng3, hngIdx, by rw [hAfull3_eq]; fperm hmX⟩
      by_cases hw0 : werr' ≠ 0#32
      · rw [ite_eq_left hw0]
        have har0 : ar = 0#64 := hWerr3 hw0; subst har0
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        refine ktcw_setErr_mem (by dsimp only [FrM4] at hm5; fperm hm5) fun err' m6 hE0 hm6 => ?_
        exact hQ 0#64 H_sub' m6 hMs3
          (mkInv { dyn with err := err' } m6 rfl rfl rfl rfl rfl rfl
            (fun he => herr0 (hE0 he)) (by fperm hm6))
          (fun h => absurd rfl h)
      · rw [ite_eq_right hw0]
        have hwEq : werr' = 0#32 := Decidable.of_not_not hw0
        exact hQ ar H_sub' m5 hMs3
          (mkInv dyn m5 rfl rfl rfl rfl rfl rfl herr0 (by dsimp only [FrM4] at hm5; fperm hm5))
          (fun harNe => by
            obtain ⟨hL, hD, hCast⟩ := hHit3 hwEq harNe
            obtain ⟨r', ⟨rE, hrL_r, hlcR, hcohR, htrR⟩, hDef⟩ := hCast hcohE htrE heT
            have hrReach : HeapReach H_r' (rcSupp R_tot3) ar :=
              TwoZoneReach.root (by
                unfold rcSupp R_tot3 rcFull rcAdd1; rw [ite_eq_right harNe]; simp; omega)
            have hrL_sub : LiveExprIn H_sub' ar rE :=
              liveExprIn_mono_on
                (fun p o hr hp => ⟨o, by
                  unfold H_sub' lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
                  rfl, rfl, rfl, rfl⟩)
                (heapClosed_reach H_r' _) hrReach hrL_r
            have hrLit : ∃ rc : Nat, LiveExprIn H_sub' ar (.lit (.natVal rc)) := by
              rcases hL.2 with ⟨_, _, b0, b1, wc, _, hwp, _, _, _, _, _, _, hOutL, _⟩
              exact ⟨(evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 wc hwp).toNat,
                liveExprIn_mono_on
                  (fun p o hr hp => ⟨o, by
                    unfold H_sub' lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
                    rfl, rfl, rfl, rfl⟩)
                  (heapClosed_reach H_r' _) hrReach hOutL⟩
            exact ⟨⟨eE, H_r', hE, hL, hD⟩, hrLit,
              ⟨r', ⟨rE, hrL_sub, hlcR, hcohR, htrR⟩, hDef⟩⟩)
  have hMem : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by mext
  exact sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hk3 hkb
    (Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64]) hMem (by decide) (by decide) _ _ _ _ _
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec)

/-- **Fixed-`eE` Real Compiled `lk_tc_unfold_definition` Live Kissat HIT in `semAt Γ1b k`
(`minFloor + 4 * stepCost ≤ k ≤ maxB`):**
executes `lk_sf_tc_unfold_definition` calling `v2KissatToCic_accelDispatch_memReach_semAt_ok` FIRST
so `hHitToDyn` is linked directly to `LiveExprIn H e eE`! -/
theorem v2KissatToCic_unfoldDef_hit_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {k : Nat} (hk4 : minFloor + 4 * stepCost ≤ k) (hkb : k ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    {P_cs : SfTcCaches → Prop}
    (hInv : v2KissatMsInvCs cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) P_cs H R A F d kf m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hMiss : ∀ H1 m1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
      v2KissatMsInvCs cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) P_cs H1 R A F d kf m1 →
      let Γ' := semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        (k - stepCost)
      cCall Γ' "lk_obj_tag" [i64] [i32] (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          cCall Γ' "lk_sf_tc_unfold_app_spine" [i64, i64] [i64] (cfgMs.tc, e, ()) Q m2
        else
          cCall Γ' "lk_tc_unfold_definition_core" [i64, i64] [i64] (cfgMs.tc, e, ()) Q m2) m1)
    (hQ : ∀ ar H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2KissatMsInvCs cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) (fun cs => ar ≠ 0#64 → P_cs cs) H'
        (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m' →
      (ar ≠ 0#64 →
        (∃ eE H_r, LiveExprIn H e eE ∧
          V2KissatLiveNb5Hit lkenv mvM H_r eE ar ∧
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H_r eE ar) ∧
        (∃ rc : Nat, LiveExprIn H' ar (.lit (.natVal rc))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (k - stepCost)
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hFnMem : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    have hInOwn : TypeChecker.State.lk_tc_unfold_definition ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns]; mfn
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨TypeChecker.State.lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hInv0 := v2KissatMsInvCs_to_inv hInv
  have hR0 : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
      cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ R0) m := by
    rcases hInv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
    unfold msTcFixedMem lkTypeCheckerMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hmR0⟩ := hR0
  refine api.hstep Γ1b k
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by omega) (by omega) hkb (cfgMs.tc, e, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp Γ' hmR0 ?_)
  rw [ite_eq_right (hCfgEq.2.2.2.2.2.2.1 ▸ hHooksNe)]
  refine ⟨_, v2KissatToCic_accelDispatch_memReach_semAt_ok api apiP ro Ψ_in Ψ Ψ1b
    hΨinM hΨM hΨLe hΨNb hCkM hDqM (k := k - stepCost) (by omega) (by omega)
    cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut hHitToDyn
    hInv hd hRE heT fun ar H1 m1 hMs1 hInv1 hHit1 => ?_, fun _ _ hp => hp⟩
  have hInv1Raw := v2KissatMsInvCs_to_inv hInv1
  have hErr1 : ∃ err Re, (cell (t := i32) (cfgMs.tc + 72#64) err ⋆ Re) m1 := by
    rcases hInv1Raw with ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; exact ⟨dyn1.err, _, by fperm hm1⟩
  obtain ⟨err, Re, hmErr⟩ := hErr1
  refine ⟨err, Re, hmErr, ?_⟩
  have hMkZero : ∀ {H' m'},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m' →
      v2KissatMsInvCs cfgMs rawBase extInv (fun cs => (0#64 : BitVec 64) ≠ 0#64 → P_cs cs) H'
        (if (0#64 : BitVec 64) = 0#64 then R else rcAdd1 R 0#64) A F d kf m' := by
    intro H' m' h
    rw [ite_eq_left rfl]
    rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, rest⟩
    exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, fun h0 => absurd rfl h0, rest⟩
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr]
    by_cases har0 : ar ≠ 0#64
    · rw [ite_eq_left har0]
      have hDecMem : Extern.mk "lk_dec" [i64, i64] [i32] ∈ lkTcFullRecMod.externs := by mext
      rw [ite_eq_right har0] at hInv1Raw
      refine ⟨_, sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := k - stepCost)
        (by omega) (by omega) _ hDecMem (by decide) (by decide) _ _ _
        (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
          (msReach_lk_dec_spec hInv1Raw (fun hle h => khd_extInv_mono hle h)
            (fun h => khd_extInv_framed h) fun _ H2 m2 hMs2 hInv2 =>
              hQ 0#64 H2 m2 (khd_msStep_mask_trans hInv0 hMs1 (msStep_mask hMs2))
                (hMkZero hInv2) (fun h => absurd rfl h))),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right har0]
      have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
      rw [ite_eq_left rfl] at hInv1Raw
      exact hQ 0#64 H1 m1 hMs1 (hMkZero hInv1Raw) (fun h => absurd rfl h)
  · rw [ite_eq_right herr]
    by_cases har0 : ar ≠ 0#64
    · rw [ite_eq_left har0]
      have hInv1' : v2KissatMsInvCs cfgMs rawBase extInv (fun cs => ar ≠ 0#64 → P_cs cs) H1
          (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m1 := by
        rcases hInv1 with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hP, rest⟩
        exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, fun _ => hP, rest⟩
      exact hQ ar H1 m1 hMs1 hInv1' hHit1
    · rw [ite_eq_right har0]
      have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
      rw [ite_eq_left rfl] at hInv1
      exact hMiss H1 m1 hMs1 hInv1

/-! ## 2. Fixed-`eE` & ZERO-`hToCic` Compiled `lk_tc_whnf` Live Kissat HIT -/

/-- **Fixed-`eE` Real Compiled `lk_tc_whnf` Live Kissat HIT+MISS Soundness
(`v2KissatToCic_whnf_compiled_sound`):**
same real compiled `lk_tc_whnf` proof in `semL2 Γ1b` AND `extendSemEnv ... semL2 Γ1b`, with
`hHitToDyn` fixed to the exact input expression `LiveExprIn H e eE`! -/
theorem v2KissatToCic_whnf_compiled_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' e' Aty) ∨
         (∃ eE H_r, LiveExprIn H e eE ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
             (lps := lps) (Δ := Δ) PinPass H_r eE r)) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 3 * stepCost)) 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 3 * stepCost
  let Γext := semAt Γ1b B_ext
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hBextLe : B_ext + 4 * stepCost ≤ maxB := by dsimp only [B_ext]; omega
  have hBextMax : B_ext ≤ maxB := by omega
  have hFloorB : minFloor ≤ B_ext := Nat.le_add_right _ _
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
    sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext) (Nat.le_refl _) hBextMax
      ex hex h1 h2 xs m0 Q0 _ _ h
  have hFailOom : ∀ {H0 R0 m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0 →
      (∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 → Q0 ec m1) →
      mTcFailOom Γext cfgMs.tc Q0 m0 :=
    fun hI0 hK => ktcw_failOom_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      hLiftExt hI0 hK
  have hDec1 : ∀ {H0 R0 m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0 →
      (Q0 m0) → cDec Γext cfgMs.rt 1#64 Q0 m0 := fun _ hK =>
    ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hDecExt _ _ _ _ (Or.inl (Or.inr (by
        dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hK)))),
      fun _ _ hp => hp⟩
  have hDecObj : ∀ {H0 R0 x m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 (rcAdd1 R0 x) A F d 0 m0 →
      (∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 → Q0 m1) →
      cDec Γext cfgMs.rt x Q0 m0 := fun hI0 hK =>
    ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hDecExt _ _ _ _
        (msReach_lk_dec_spec hI0 (fun hle h => khd_extInv_mono hle h)
          (fun h => khd_extInv_framed h) fun _ H1 m1 hMs1 hI1 =>
            hK H1 m1 (msStep_mask hMs1) hI1)),
      fun _ _ hp => hp⟩
  have hIncObj : ∀ {H0 R0 x m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0 →
      LkLiveObjAtH H0 x →
      (∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 (rcAdd1 R0 x) A F d 0 m1 → Q0 m1) →
      cInc Γext x Q0 m0 := fun hI0 hx hK =>
    ⟨_, hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has _ _ _ _
        (msReach_lk_inc_spec hI0 (fun hle h => khd_extInv_mono hle h) hx fun H1 m1 hext hI1 =>
          hK H1 m1 (msStep_mask (msStep_of_heapExt hext)) hI1)),
      fun _ _ hp => hp⟩
  have hEnsureErr : ∀ {H0 R0 err m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0 →
      (∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 → Q0 m1) →
      TypeChecker.EngineWpCore.mTcEnsureErr Γext cfgMs.tc err Q0 m0 :=
    fun hI0 hK => ktcw_ensureErr_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      hLiftExt hI0 hK
  have hWhnfCore0 : ∀ {H0 R0 x m0 Q0},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d 0 m0 →
      (∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d 0 m1 →
        Q0 (false, 0#64, ec, ()) m1) →
      lkTcFullRecEnv Γext 2 "lean__tc_whnf_core"
        [i64, i64, i64, .bool, .bool] [.bool, i64, i32]
        (cfgMs.rt, cfgMs.tc, x, false, false, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hI0 hK => ktcw_whnfCoreFail0 (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      hLiftExt hI0 hK
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d 0 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  have hRec4 : lkTcFullRecEnv Γext 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    have hFnLk : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hFnLean : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    refine lkTcFullRecEnv_core_intro hFnLk ?_
    dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
    have hPtrs : ∃ R1 R2, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
        (cell64 cfgMs.st cfgMs.rt ⋆ R2) m := by
      rcases hInv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
      unfold msTcFixedMem lkTypeCheckerMem at hm
      exact ⟨_, _, by fperm hm, by fperm hm⟩
    obtain ⟨R1, R2, hm1, hm2⟩ := hPtrs
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qlean : Post [.bool, i64, i32] := fun (ok, v, err, ()) m1 =>
      if ok = false then
        TypeChecker.EngineWpCore.mTcEnsureErr (lkTcFullStepPrev Γext 3) cfgMs.tc err
          (fun m' => Q (0#64, ()) m') m1
      else cDec (lkTcFullStepPrev Γext 3) cfgMs.rt 1#64 (fun m' => Q (v, ()) m') m1
    have hMemL : lean__tc_whnf.sig ∈ lkTcFullRecMod.fns.map Fn.sig :=
      List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLean)
    refine ⟨Qlean, Or.inl ⟨hMemL,
      (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
        lkTcFullRecEnv_core_intro hFnLean ?_⟩⟩, fun _ _ hp => hp⟩
    dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec]
    have hLift3 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
        ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext 2 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
      fun {ex} hex {xs m0 Q0} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
    have hLift3b : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
        ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext 3 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
      fun {ex} hex {xs m0 Q0} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
    have hRetErr : ∀ {H1 m1 err1},
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d 0 m1 →
        Qlean (false, 0#64, err1, ()) m1 := by
      intro H1 m1 err1 hMs1 hI1
      dsimp only [Qlean]; rw [ite_eq_left rfl]
      have hE := hEnsureErr (err := err1) hI1 fun H2 m2 hMs2 hI2 =>
        hQ 0#64 H2 m2 (khd_msStep_mask_trans hInv0 hMs1 hMs2) (by rw [ite_eq_left rfl]; exact hI2)
          (fun h => absurd rfl h)
      rcases hE with ⟨cur, Rcur, hmcur, hbr⟩
      refine ⟨cur, Rcur, hmcur, ?_⟩
      dsimp only at hbr ⊢
      by_cases hc : cur = 0#32 ∧ err1 ≠ 0#32
      · rw [ite_eq_left hc] at hbr ⊢
        rcases hbr with ⟨P0, hG0, hP0⟩
        exact ⟨P0, hLift3b (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) hG0, hP0⟩
      · rw [ite_eq_right hc] at hbr ⊢; exact hbr
    have hRetOk : ∀ {r H1 m1},
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 (if r = 0#64 then R else rcAdd1 R r)
          A F d 0 m1 →
        (r ≠ 0#64 →
          ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' e' Aty) ∨
           (∃ eE H_r, LiveExprIn H e eE ∧
             V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
             V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
               (lps := lps) (Δ := Δ) PinPass H_r eE r)) ∧
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Qlean (true, r, 0#32, ()) m1 := by
      intro r H1 m1 hMs1 hI1 hPost
      dsimp only [Qlean]; rw [ite_eq_right (by decide)]
      have hD := hDec1 hI1 (hQ r H1 m1 hMs1 hI1 hPost)
      rcases hD with ⟨P0, hG0, hP0⟩
      exact ⟨P0, hLift3b (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) hG0, hP0⟩
    have hErr0 : ∃ err0 Re0, (cell (t := i32) (cfgMs.tc + 72#64) err0 ⋆ Re0) m := by
      rcases hInv0 with ⟨_, _, _, _, dyn0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; exact ⟨dyn0.err, _, by fperm hm⟩
    obtain ⟨err0, Re0, hmErr0⟩ := hErr0
    refine ⟨err0, Re0, hmErr0, ?_⟩
    dsimp only
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0]; exact hRetErr (msStep_refl _ _ _) hInv0
    rw [ite_eq_right herr0]
    obtain ⟨eE0, he0, hKind0⟩ := hAppOrEasy
    have hTag0 : Γext "lk_obj_tag" [i64] [i32] (e, ()) m
        (fun (t, ()) m1 => t = BitVec.ofNat 32 (lkExprTag eE0) ∧ m1 = m)
        (fun _ _ _ _ => False) := by
      refine hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _ ?_)
      exact liveExprIn_lkObjTagSpec (msReach_to_liveHeapInv hInv0) he0 ⟨rfl, rfl⟩
    refine ⟨_, hLift3 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag0, ?_⟩
    rintro ⟨tag, ⟨⟩⟩ m1 ⟨rfl, hm1Eq⟩; subst m1
    by_cases hEasy : BitVec.ofNat 32 (lkExprTag eE0) = 0#32 ∨
        BitVec.ofNat 32 (lkExprTag eE0) = 3#32 ∨ BitVec.ofNat 32 (lkExprTag eE0) = 2#32 ∨
        BitVec.ofNat 32 (lkExprTag eE0) = 7#32 ∨ BitVec.ofNat 32 (lkExprTag eE0) = 9#32
    · rw [ite_eq_left hEasy]
      have hInc := hIncObj hInv0 (liveExprIn_liveObjAtH he0) fun H1 m1 hMs1 hI1 =>
        hRetOk (r := e) hMs1 (by rw [ite_eq_right (liveExprIn_ne_zero he0)]; exact hI1)
          (fun _ => ⟨Or.inl ⟨rfl, heT⟩, ⟨e',
            let ⟨eE', he', hlc', hcoh', htr'⟩ := hd
            ⟨eE', liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRE)
              (liveExprIn_mask_iff.mpr he')), hlc', hcoh', htr'⟩, heT⟩⟩)
      rcases hInc with ⟨P0, hG0, hP0⟩
      exact ⟨P0, hLift3 (ex := Extern.mk "lk_inc" [i64] []) (by mext) hG0, hP0⟩
    · rw [ite_eq_right hEasy]
      have hTag5Nat : lkExprTag eE0 = 5 := by
        rcases hKind0 with h5 | h0 | h3 | h2 | h7 | h9
        · exact h5
        · exact absurd (Or.inl (by rw [h0])) hEasy
        · exact absurd (Or.inr (Or.inl (by rw [h3]))) hEasy
        · exact absurd (Or.inr (Or.inr (Or.inl (by rw [h2])))) hEasy
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h7]))))) hEasy
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h9]))))) hEasy
      have hTag5 : BitVec.ofNat 32 (lkExprTag eE0) = 5#32 := by rw [hTag5Nat]
      rw [hTag5, ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [leanTcWhnfAfterFvar]
      have hSync : Γext "lk_tc_sync_env" [i64] [] (cfgMs.tc, ()) m (fun () m1 => m1 = m)
          (fun _ _ _ _ => False) :=
        hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _ (msReach_syncEnv_spec hInv0 rfl))
      refine ⟨_, hLift3 (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
      rintro ⟨⟩ m1 hm1Eq; subst m1
      have hPool : ∃ Rp1 Rp2, (cell64 cfgMs.tc cfgMs.st ⋆ Rp1) m ∧
          (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ Rp2) m := by
        rcases hInv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
        unfold msTcFixedMem lkTypeCheckerMem at hm
        exact ⟨_, _, by fperm hm, by fperm hm⟩
      obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := hPool
      refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
      have hFind : Γext "lk_expr_map_find" [i64, i64, i64, i64] [i64]
          (cfgMs.rt, cfgMs.pool, cfgMs.st + 112#64, e, ()) m
          (fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d 0 m2)
          (fun _ _ _ _ => False) :=
        hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_extra (by mem_extra_idx_tcw 32) _ _ _ _
            (ktcw_emptyMapFind_spec (slot := .whnfCore) he0 hEmpAt
              fun hit m2 h02 hI2 => ⟨h02, hI2⟩))
      refine ⟨_, hLift3 (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
        (by mext) hFind, ?_⟩
      rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hInv2⟩
      by_cases h2 : hit = 2#64
      · rw [ite_eq_left h2]
        have hF := hFailOom (Q0 := fun ec m' => Qlean (false, 0#64, ec, ()) m') hInv2
          fun ec H3 m3 hMs3 hI3 => hRetErr (err1 := ec) hMs3 hI3
        rcases hF with ⟨P0, hG0, hP0⟩
        exact ⟨P0, hLift3 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) hG0, hP0⟩
      · have hHit0 : hit = 0#64 := h02.resolve_right h2; subst hHit0
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        have hHkCell : ∃ Rhk, (cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ Rhk) m2 := by
          rcases hInv2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2'⟩
          unfold msTcFixedMem lkTypeCheckerMem at hm2'; exact ⟨_, by fperm hm2'⟩
        obtain ⟨Rhk, hmHk⟩ := hHkCell
        refine ⟨cfgMs.hooks, Rhk, hmHk, ?_⟩
        dsimp only
        rw [ite_eq_left ⟨hCfgEq.2.2.2.2.2.2.1 ▸ hHooksNe, rfl⟩]
        have hAcc := v2KissatToCic_accelDispatch_memReach_semAt_ok api apiP ro Ψ_in Ψ Ψ1b
          hΨinM hΨM hΨLe hΨNb hCkM hDqM (k := B_ext) (Nat.le_refl _) hBextMax
          cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut hHitToDyn
          (v2KissatMsInvCs_of_inv hInv2) hd hRE heT
          (Q := fun (ar, ()) m3 =>
            ∃ H3, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
              SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3
                (if ar = 0#64 then R else rcAdd1 R ar) A F d 0 m3 ∧
              (ar ≠ 0#64 →
                (∃ eE H_r, LiveExprIn H e eE ∧
                  V2KissatLiveNb5Hit lkenv mvM H_r eE ar ∧
                  V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
                    (lps := lps) (Δ := Δ) PinPass H_r eE ar) ∧
                ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H3 Δ ar r' ∧
                  IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty))
          (fun ar H3 m3 hMs3 hI3 hH3 =>
            ⟨H3, hMs3, v2KissatMsInvCs_to_inv hI3, fun h => let ⟨h1, _, h2⟩ := hH3 h; ⟨h1, h2⟩⟩)
        refine ⟨_, hLift3 (ex := Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64])
          (by mext) hAcc, ?_⟩
        rintro ⟨ar, ⟨⟩⟩ m3 ⟨H3, hMs3, hInv3, hHit3⟩
        dsimp only [mAdoptTcOptRes]
        have hErr3 : ∃ err3 Re3, (cell (t := i32) (cfgMs.tc + 72#64) err3 ⋆ Re3) m3 := by
          rcases hInv3 with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm3⟩
          unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm3
          exact ⟨dyn3.err, _, by fperm hm3⟩
        obtain ⟨err3, Re3, hmErr3⟩ := hErr3
        refine ⟨err3, Re3, hmErr3, ?_⟩
        dsimp only
        by_cases herr3 : err3 ≠ 0#32
        · rw [ite_eq_left herr3]
          by_cases har0 : ar ≠ 0#64
          · rw [ite_eq_left har0]
            rw [ite_eq_right har0] at hInv3
            have hD := hDecObj (Q0 := mRd32 (cfgMs.tc + 72#64)
                (fun ec m' => Qlean (false, 0#64, ec, ()) m')) hInv3 fun H4 m4 hMs4 hI4 => by
              have hE4 := hI4
              rcases hE4 with ⟨_, _, _, _, dyn4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm4⟩
              exact ⟨dyn4.err, _,
                by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm4; fperm hm4,
                hRetErr (err1 := dyn4.err) (khd_msStep_mask_trans hInv0 hMs3 hMs4) hI4⟩
            rcases hD with ⟨P0, hG0, hP0⟩
            exact ⟨P0, hLift3 (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) hG0, hP0⟩
          · rw [ite_eq_right har0]
            have haEq : ar = 0#64 := Decidable.of_not_not har0; subst haEq
            rw [ite_eq_left rfl] at hInv3
            exact hRetErr hMs3 hInv3
        · rw [ite_eq_right herr3]
          by_cases har0 : ar = 0#64
          · subst har0; rw [ite_eq_left rfl] at hInv3 ⊢
            have he3 : LiveExprIn H3 e eE0 :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRE)
                (liveExprIn_mask_iff.mpr he0))
            have hInc := hIncObj (Q0 := fun m5 => ∃ n : Nat,
                leanTcWhnfLoop (lkTcFullStepPrev Γext 2) cfgMs.rt cfgMs.tc cfgMs.st cfgMs.pool
                  e Qlean n e m5) hInv3 (liveExprIn_liveObjAtH he3) fun H4 m4 hMs4 hI4 => by
              refine ⟨1, ?_⟩
              dsimp only [leanTcWhnfLoop]
              have hMemC : lean__tc_whnf_core.sig ∈ lkTcFullRecMod.fns.map Fn.sig :=
                List.mem_map_of_mem (lkTcFullRecMod_mem_core
                  (by dsimp only [lkTcCoreRecFns]; mfn))
              refine ⟨_, Or.inl ⟨hMemC,
                (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
                  hWhnfCore0 hI4 fun ec H5 m5 hMs5 hI5 => by
                    dsimp only; rw [ite_eq_left rfl]
                    have hD := hDecObj (Q0 := fun m' => Qlean (false, 0#64, ec, ()) m') hI5
                      fun H6 m6 hMs6 hI6 =>
                        hRetErr (err1 := ec) (khd_msStep_mask_trans hInv0 hMs3
                          (khd_msStep_mask_trans hInv3 hMs4
                            (khd_msStep_mask_trans_add1 hI4 (msStep_weaken_add1 hMs5) hMs6))) hI6
                    rcases hD with ⟨P0, hG0, hP0⟩
                    exact ⟨P0, hLift3 (ex := Extern.mk "lk_dec" [i64, i64] [i32])
                      (by mext) hG0, hP0⟩⟩⟩,
                fun _ _ hp => hp⟩
            rcases hInc with ⟨P0, hG0, hP0⟩
            exact ⟨P0, hLift3 (ex := Extern.mk "lk_inc" [i64] []) (by mext) hG0, hP0⟩
          · rw [ite_eq_right har0] at hInv3 ⊢
            obtain ⟨hNb5, r', ⟨rE, hrL3, hlcR, hcohR, htrR⟩, hDef3⟩ := hHit3 har0
            have he3 : LiveExprIn H3 e eE0 :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRE)
                (liveExprIn_mask_iff.mpr he0))
            exact ktcw_whnf_hitInsert_ok (extInv := extInv) (Qlean := Qlean)
              (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h) hLiftExt
              hInv0 hMs3 hInv3 he3 hrL3 (fun hMs hI => hRetErr hMs hI)
              (fun hMs4 hInv4 hrL4 => hRetOk (r := ar) hMs4 (by rw [ite_eq_right har0]; exact hInv4)
                (fun _ => ⟨Or.inr hNb5, ⟨r', ⟨rE, hrL4, hlcR, hcohR, htrR⟩, hDef3⟩⟩))
  have hFnMem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hSemL2 : semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
    lkTcFullRecEnv_self_le_semL2 api hFloorB hBextLe hFnMem hRec4
  refine ⟨hRec4, hSemL2, ?_⟩
  have hInScc : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 lk_tc_whnf hFnMem)
  dsimp only [extendSemEnv]; rw [ite_eq_left hInScc]; exact hSemL2

/-- **ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_whnf` Soundness
(`v2KissatToCic_whnf_noCicHyp_compiled_sound`):**
discharges `hToCic` / `hHitToDyn` AUTOMATICALLY from `TrEnvCastB` + dynamically gated
`lkSfEnvPassesPins → V2KissatPinnedEnvRecsOk` + well-typed input `heT` (`Aty = UInt64 ∨ Aty = Nat`)
for both `NativeBinWp.mk_bv_unsat` constructor triggers AND `lk_env_const_proof_fastpath` constant
proofs (`0` `hToCic`, `0` `hHitToDyn`, `0` `hPrfTy`, `0` `hCb`, `0` `hJitExec`, `0` `hΓ₀`,
`0` `TcLowerCicInvH`)! -/
theorem v2KissatToCic_whnf_noCicHyp_compiled_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hProofShape : ∀ eE symBs b0 b1 workCap proofExpr,
      LiveExprIn H e eE →
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []))
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' e' Aty) ∨
         (∃ eE H_r, LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           LkDefEqRel lkenv eE (.lit (.natVal 20)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H' .empty r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' r' Aty) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 3 * stepCost)) 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d 0 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  have hHitToCic : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv (fun _ => 0) [] .empty
        (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
    intro eE H' res hE hLiveHit
    have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    obtain ⟨eEd, hEd, _, _, htrEd⟩ := hd
    have hEqE : eE = eEd :=
      lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) hE hEd
    have htrE : TrExprS env lkenv [] .empty eE e' := hEqE ▸ htrEd
    have hLH := hLiveHit
    obtain ⟨_, evNm, symBs, b0, b1, workCap, proofExpr, _, hEvM, _, heEq, _⟩ := hLH
    have hEvNmEq : evNm = lkStrName1 "evalNativeBinRc" := Option.some.inj (hEvM.symm.trans hEvEq)
    subst hEvNmEq
    have heEqC : eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr := heEq
    rcases hProofShape eE symBs b0 b1 workCap proofExpr hE heEqC with hCtor | hFast
    · refine v2KissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass (hRecs hPass) hEvEq hLiveHit
        htrE heT hAty fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP
      injection h1 with h2 _
      injection h2 with h3 _
      injection h3 with h4 _
      injection h4 with _ hS
      injection hS with hL
      injection hL with hBs
      rw [hBs, hP]; exact hCtor
    · refine v2KissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq hLiveHit
        fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP
      injection h1 with h2 hW
      injection h2 with h3 hB1
      injection h3 with h4 hB0
      injection h4 with _ hS
      injection hS with hL; injection hL with hBs
      injection hW with hWL; injection hWL with hWn
      injection hB1 with _ hB1L; injection hB1L with hB1N; injection hB1N with hB1Eq
      injection hB0 with _ hB0L; injection hB0L with hB0N; injection hB0N with hB0Eq
      rw [hBs, hWn, hB1Eq, hB0Eq, hP]; exact hFast
  exact v2KissatToCic_whnf_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
    hBud7 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (fun eE H' res hE hLiveHit =>
      (v2MvKissatCicHitB8_to_dynHitSound hTr (hHitToCic eE H' res hE hLiveHit)).1)
    hEmpAt hd hRE heT hAppOrEasy
    fun r H' m' hMs hI hPost => hQ r H' m' hMs hI fun hr0 => by
      obtain ⟨hBr, hDen⟩ := hPost hr0
      refine ⟨?_, hDen⟩
      rcases hBr with hSelf | ⟨eE, H_r, hE, hLiveHit, _⟩
      · exact Or.inl hSelf
      · have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
          lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
            (hPinsEq ▸ hLiveHit.1)
        exact Or.inr ⟨eE, H_r, hE, hPass, hLiveHit,
          (v2MvKissatCicHitB8_to_dynHitSound hTr (hHitToCic eE H_r r hE hLiveHit)).2⟩

/-- **Arbitrary-`(lps, v, Δ, Aty)` ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_whnf` Soundness
for Constant Fastpath Proofs (`v2KissatToCic_whnf_constFastpath_compiled_sound`):**
works for arbitrary universe parameters `lps`, valuation `v`, local context `Δ`, and type `Aty`
whenever any 5-arg `evalNativeBinRc` trigger carries a constant proof accepted by
`lk_env_const_proof_fastpath`! -/
theorem v2KissatToCic_whnf_constFastpath_compiled_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env)
    (hFast : ∀ eE symBs b0 b1 workCap proofExpr,
      LiveExprIn H e eE →
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      ∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) [])
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' e' Aty) ∨
         (∃ eE H_r, LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           LkDefEqRel lkenv eE (.lit (.natVal 20)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 3 * stepCost)) 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  have hHitToCic : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv v lps Δ
        (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
    intro eE H' res hE hLiveHit
    have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    exact v2KissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq hLiveHit
      (fun symBs b0 b1 workCap proofExpr heEq => hFast eE symBs b0 b1 workCap proofExpr hE heEq)
  exact v2KissatToCic_whnf_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
    hBud7 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (fun eE H' res hE hLiveHit =>
      (v2MvKissatCicHitB8_to_dynHitSound hTr (hHitToCic eE H' res hE hLiveHit)).1)
    hEmpAt hd hRE heT hAppOrEasy
    fun r H' m' hMs hI hPost => hQ r H' m' hMs hI fun hr0 => by
      obtain ⟨hBr, hDen⟩ := hPost hr0
      refine ⟨?_, hDen⟩
      rcases hBr with hSelf | ⟨eE, H_r, hE, hLiveHit, _⟩
      · exact Or.inl hSelf
      · have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
          lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
            (hPinsEq ▸ hLiveHit.1)
        exact Or.inr ⟨eE, H_r, hE, hPass, hLiveHit,
          (v2MvKissatCicHitB8_to_dynHitSound hTr (hHitToCic eE H_r r hE hLiveHit)).2⟩

end

#assert_std3 v2KissatToCic_accelDispatch_memReach_semAt_ok
#assert_std3 v2KissatToCic_unfoldDef_hit_semAt_ok
#assert_std3 v2KissatToCic_whnf_compiled_sound
#assert_std3 v2KissatToCic_whnf_noCicHyp_compiled_sound
#assert_std3 v2KissatToCic_whnf_constFastpath_compiled_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf
