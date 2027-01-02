/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileAccelKf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbExec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitAccel
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 9:
  `AkfTcInv`-Preserving Arbitrary-Circuit Live Kissat `lk_tc_accel_dispatch` & `unfold_definition`
  (`SingleFile/UnivV2ArbCircuitDeclHooksAccel`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Lifts `v2KissatHit_tryReduceAccelGated_live_sound` + MR 227's zero-`hToCic`
`v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof` directly over **`AkfTcInv`** so BOTH HIT
(`ar` = `.lit (.natVal stubRet)` + Full-CIC `IsDefEqCastB ... (akfCallVExpr (encodeBytes progBytes)
    (encodeBytes fuelBytes) pinWorkCap) (trNatLit stubRet) Nat`)
AND MISS (`akf_unfoldAppSpine_evalNb_ok` → 5-arg `kwPinEvalNbVal stubRet` app) preserve the FULL
`AkfTcInv` (including `AkfCacheInv` over `mInfer`/`mInferOnly`/`mWhnf`/`mFail`/`mDefEq`) for
**arbitrary `claimRet : Nat`** at **unrestricted `kf`** (including `kf = 128`)!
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
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksAccel leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksAccel

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.State TypeChecker.Engine
open TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpState (SpecMono lkTcEnvVerTag)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns)
open Accel.Hook.Spec
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti NativeBinWpCore NativeBinWp KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple univPinArrayMem)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapSemOk SfPsetSemOk)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov rcUnit sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_lkObjTagSpec)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl RcReachMs lkExprGetAppFn
  liveExprIn_msStep diagRc SfMemSafeCachesWf SfMemSafePairOk
  LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcFullCicBase (TcCastMeta denVOfHC trExprCohSub_of_noProj)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst lk_sf_tc_unfold_definition_cCall_wp)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynKissat UnivV2PinFullLink
open UnivV2AccelSoundBase (lkV2Nb5TriggerExpr)
open UnivV2KissatSoundCb UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec
open UnivV2LiveKissatHitAccel (v2KissatHit_tryReduceAccelGated_live_sound)
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_extInv_framed khd_msStep_mask_trans)
open UnivV2LiveKissatFileBase (KfEqEnvOk)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksHitCore
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

/-! ## 0. Tiny Heap / Framing Helpers for `AkfTcInv` Accel-Dispatch Repacking -/

private theorem kfa_allocMapUnion_comm_disj {A B : AllocMap}
    (h : ∀ p, A p = none ∨ B p = none) : allocMapUnion A B = allocMapUnion B A := by
  funext p; unfold allocMapUnion
  rcases h p with hA | hB
  · rw [hA]; cases B p <;> rfl
  · rw [hB]; cases A p <;> rfl

private theorem kfa_allocMapUnion_assoc (A B C : AllocMap) :
    allocMapUnion (allocMapUnion A B) C = allocMapUnion A (allocMapUnion B C) := by
  funext p; unfold allocMapUnion; cases A p <;> rfl

private theorem kfa_allocMapUnion_insert_left {A B : AllocMap} {p : BitVec 64} {n : Nat} :
    (allocMapUnion A B).insert p n = allocMapUnion (A.insert p n) B := by
  funext q; unfold allocMapUnion
  by_cases hq : q = p
  · subst hq; simp [AllocMap.insert_self]
  · simp [AllocMap.insert_ne _ hq]

private theorem kfa_allocMapUnion_erase_left {A B : AllocMap} {p : BitVec 64} (hB : B p = none) :
    (allocMapUnion A B).erase p = allocMapUnion (A.erase p) B := by
  funext q; unfold allocMapUnion
  by_cases hq : q = p
  · subst hq; simp [AllocMap.erase_self, hB]
  · simp [AllocMap.erase_ne _ hq]

private theorem kfa_allocMap_erase_insert {A : AllocMap} {p : BitVec 64} {n : Nat}
    (h : A p = none) : (A.insert p n).erase p = A := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [AllocMap.erase_self, h]
  · simp [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]

private theorem kfa_allocMapUnion_none_iff {A B : AllocMap} {p : BitVec 64} :
    allocMapUnion A B p = none ↔ A p = none ∧ B p = none := by
  unfold allocMapUnion; cases A p <;> simp

private theorem kfa_cell64_split_eq {p v : BitVec 64} {m0 : Mem 64}
    (h : ∃ R, (cell64 p v ⋆ R) m0) :
    ∃ mR, ∀ m', m0 = m' ↔ (cell64 p v ⋆ Eq mR) m' := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨m1, m2, hu, hd, hm1, _⟩ := sep_iff.mp hR
  refine ⟨m2, fun m' => ⟨fun heq => heq ▸ sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩, ?_⟩⟩
  intro hsep
  obtain ⟨m1', m2', hu', _, hm1', hm2'⟩ := sep_iff.mp hsep
  subst hm2'; have h1 : m1' = m1 := hm1'.symm.trans hm1; subst h1
  exact (hu'.symm.trans hu).symm

private theorem kfa_whnfCtx_mem_base {raw e0 e1 e2 e3 e4 e5 e6 fl : BitVec 64}
    {d0 d1 d2 d3 : BitVec 32} {ev0 ev1 : BitVec 64} {m : Mem 64}
    (h : TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e0 e1 e2 e3 e4 e5 e6 fl d0 d1 d2 d3 ev0 ev1 m) :
    raw ∈ m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h
  exact sep_mem_of_left (by fperm h : (cell64 raw e0 ⋆ _) m) (fun _ => cell64_mem_base)

private theorem kfa_liveExpr_ptr_props {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false :=
  ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some h).1,
   (UnivTcCicRuntimeWpBase.liveExprIn_heap_some h).2.1⟩

private theorem kfa_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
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

private theorem kfa_setErr_mem {cfg : SfTcMemSafeCfg} {dyn : SfTcDyn} {c : BitVec 32}
    {ngPfx ngIdx : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hm : (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ F) m)
    (hQ : ∀ err' m', (err' = 0#32 → dyn.err = 0#32) →
      (msTcFixedMem cfg { dyn with err := err' } ngPfx ngIdx ⋆ F) m' → Q () m') :
    TypeChecker.EngineProofs.lkTcSetErrSpec (cfg.tc, c, 0#64, 0#64, 0#64, ()) m Q X := by
  dsimp only [TypeChecker.EngineProofs.lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
  by_cases h0 : dyn.err ≠ 0#32
  · rw [ite_eq_left h0]; exact hQ dyn.err m (fun h => h) hm
  · rw [ite_eq_right h0]; intro m' hm'
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact hQ c m' (fun _ => Decidable.of_not_not h0)
      (by unfold msTcFixedMem lkTypeCheckerMem; fperm hm')

private theorem kfa_slotPos : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal}
    (e : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal), e ∈ es → e.state ≠ 0#32 →
    0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
    0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val
  | [], _, hm, _ => by cases hm
  | x :: xs, e, hm, hst => by
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [UnivTcCicUnifiedWpBase.sfMapSlotRc, rcUnit, ite_eq_left hst]
      constructor <;> (simp; omega)
    · have ⟨h1, h2⟩ := kfa_slotPos e htl hst
      unfold UnivTcCicUnifiedWpBase.sfMapSlotRc; split <;> omega

private theorem kfa_cacheInv_mask_mono_on {progNat fuelNat workCap bud env oc lkenv}
    {R_pin R_ext : BitVec 64 → Nat} {H0 H1 : LkHeapMap} {cs : SfTcCaches}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_ext))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hsubM : ∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_ext q)
    (hsubP : ∀ q, 0 < R_pin q → 0 < R_ext q)
    (hcs : SfMemSafeCachesWf H0 R_pin cs)
    (hC : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H0 cs) :
    AkfCacheInv progNat fuelNat workCap bud env oc lkenv H1 cs := by
  have hcl : HeapClosed (lkHeapMaskTwoZone H0) (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_ext)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hL : ∀ {p e}, 0 < R_ext p → LiveExprIn H0 p e → LiveExprIn H1 p e := fun hpos he =>
    liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl (TwoZoneReach.root hpos)
      (liveExprIn_mask_iff.mpr he))
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6, _, _, _, _, _⟩
  refine ⟨fun ent hm hs => ?_, fun ent hm hs => ?_, hC.2.2.1, hC.2.2.2.1, fun ent hm hs => ?_⟩
  · obtain ⟨kE, vE, hk, hv, hexp⟩ := hC.1 ent hm hs
    obtain ⟨hkP, hvP⟩ := kfa_slotPos ent hm hs
    dsimp only [UnivTcCicEnvWpCacheBase.sfGetMap] at hkP hvP
    exact ⟨kE, vE, hL (hsubM _ (by unfold sfTcCachesMapRc; omega)) hk,
      hL (hsubM _ (by unfold sfTcCachesMapRc; omega)) hv, hexp⟩
  · obtain ⟨kE, vE, hk, hv, hexp⟩ := hC.2.1 ent hm hs
    obtain ⟨hkP, hvP⟩ := kfa_slotPos ent hm hs
    dsimp only [UnivTcCicEnvWpCacheBase.sfGetMap] at hkP hvP
    exact ⟨kE, vE, hL (hsubM _ (by unfold sfTcCachesMapRc; omega)) hk,
      hL (hsubM _ (by unfold sfTcCachesMapRc; omega)) hv, hexp⟩
  · obtain ⟨aE, bE, a', b', T, ha, hb, hta, htb, hdef⟩ := hC.2.2.2.2 ent hm hs
    have ⟨haR, hbR⟩ := r6 ent hm hs
    exact ⟨aE, bE, a', b', T,
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl
        (heapReach_mono_root hsubP _ (heapReach_mask_iff.mpr haR)) (liveExprIn_mask_iff.mpr ha)),
      liveExprIn_mask_iff.mp (liveExprIn_mono_on hle hcl
        (heapReach_mono_root hsubP _ (heapReach_mask_iff.mpr hbR)) (liveExprIn_mask_iff.mpr hb)),
      hta, htb, hdef⟩

private theorem kfa_liveObjAtH_mono_on {S : BitVec 64 → Prop} {H0 H1 : LkHeapMap} {p : BitVec 64}
    (hle : LkHeapLeOn S H0 H1) (hp : S p) (hl : LkLiveObjAtH H0 p) : LkLiveObjAtH H1 p := by
  rcases hl with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hle p o hp ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

private theorem kfa_cachesWf_mask_mono_on {H0 H1 : LkHeapMap} {R_pin R_ext : BitVec 64 → Nat}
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
  have hPinReach : ∀ {p : BitVec 64}, HeapReach H0 (rcSupp R_pin) p →
      HeapReach H1 (rcSupp R_pin) p := fun {p} hp =>
    heapReach_mask_iff.mp (heapReach_mono_leOn_sub (heapClosed_reach (lkHeapMaskTwoZone H0) _)
      (hle.anti (heapReach_mono_root hsubP)) (fun _ hq => TwoZoneReach.root hq) p
      (heapReach_mask_iff.mpr hp))
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7, hSlab⟩
  exact ⟨w1, z1,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := kfa_slotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s1,
    w2, z2,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := kfa_slotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s2,
    w3, z3,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := kfa_slotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s3,
    w4, z4,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := kfa_slotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s4,
    w5, z5,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := kfa_slotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s5,
    w6, z6, hPsetOk r6 s6, fun e he hst => ⟨hPinReach (r6 e he hst).1, hPinReach (r6 e he hst).2⟩,
    w7, z7, hPsetOk r7 s7, fun e he hst => ⟨hPinReach (r7 e he hst).1, hPinReach (r7 e he hst).2⟩,
    hSlab⟩

private theorem kfa_framed_post_free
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
  have hDisjBcE3 : ∀ p, A_bc p = none ∨ A_ext' p = none := fun p => by
    by_cases hp : p = raw
    · subst hp; exact Or.inl hrawParts.1
    · rcases hDBE3 p with h | h
      · rw [AllocMap.insert_ne _ hp] at h; exact Or.inl h
      · exact Or.inr h
  have hDisjRE3 : ∀ p, rawBase p = none ∨ A_ext' p = none := fun p =>
    (hDisjBcE3 p).imp (fun h => (kfa_allocMapUnion_none_iff.mp h).1) id
  have hDisjEC3 : ∀ p, A_ext' p = none ∨ cs.bufLive p = none := fun p =>
    (hDisjBcE3 p).elim (fun h => Or.inr (kfa_allocMapUnion_none_iff.mp h).2) Or.inl
  have hAbase3_eq : allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive) =
      allocMapUnion A_bc A_ext' := by
    rw [kfa_allocMapUnion_comm_disj hDisjEC3, ← kfa_allocMapUnion_assoc]
  have hAfull3_eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive)) A =
      allocMapUnion A_bc (allocMapUnion A_ext' A) := by
    rw [hAbase3_eq, kfa_allocMapUnion_assoc]
  have hDisjBA3 : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive) p = none ∨
      A p = none := fun p => by
    rw [hAbase3_eq]
    rcases hDisjBcA p with h1 | h2
    · rcases hDEA3 p with h3 | h4
      · exact Or.inl (kfa_allocMapUnion_none_iff.mpr ⟨h1, h3⟩)
      · exact Or.inr h4
    · exact Or.inr h2
  have hRawFr3 : RawBaseFramedIn cfgMs rawBase mEnv' := fun q c hqc => by
    rcases hRawFr q c hqc with hInM | hInE
    · exact Or.inl hInM
    · right
      have hne : q ≠ raw := fun heq => by
        subst heq; exact absurd (kfa_allocMapUnion_none_iff.mp hrawParts.1).1 (by rw [hqc]; simp)
      refine hDom03 q c ?_ hInE
      unfold allocMapUnion; rw [AllocMap.insert_ne _ hne]; rw [hqc]
  have hAextRaw : A_ext' raw = none := by
    rcases hDBE3 raw with h | h
    · rw [AllocMap.insert_self] at h; cases h
    · exact h
  have hEraseEq : (allocMapUnion (A_bc.insert raw capRaw) (allocMapUnion A_ext' A)).erase raw =
      allocMapUnion A_bc (allocMapUnion A_ext' A) := by
    rw [kfa_allocMapUnion_erase_left (kfa_allocMapUnion_none_iff.mpr ⟨hAextRaw, hrawParts.2⟩),
      kfa_allocMap_erase_insert hrawParts.1]
  have hFrM4 : LkExtFramed (allocMapUnion A_bc (allocMapUnion A_ext' A)) FrM4 := by
    intro q c hqc mX hmX; unfold allocMapUnion at hqc
    cases h1 : A_bc q with
    | some v1 =>
      unfold A_bc allocMapUnion at h1
      cases hr1 : rawBase q with
      | some vr =>
        rcases hRawFr3 q vr hr1 with hInM | hInE
        · exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX :
            (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ _) mX) (fun _ hmT => hInM dyn ngPfx ngIdx _ hmT)
        · exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mEnv' ⋆ _) mX)
            (fun _ hx => hx ▸ hInE)
      | none =>
        rw [hr1] at h1
        exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (cs.mem cfgMs.st ⋆ _) mX)
          (hFrCs q v1 h1)
    | none =>
      rw [h1] at hqc; dsimp only at hqc
      cases he1 : A_ext' q with
      | some ve =>
        exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mExt' ⋆ _) mX)
          (hFrExt' q ve he1)
      | none =>
        rw [he1] at hqc
        exact sep_mem_of_left (by dsimp only [FrM4] at hmX; fperm hmX : (Eq mF ⋆ _) mX)
          (hFrF q c hqc)
  exact ⟨hDisjRE3, hDisjEC3, hAfull3_eq, hDisjBA3, hRawFr3, hEraseEq, hFrM4⟩

/-! ## 1. `AkfTcInv`-Preserving Live Kissat `lk_tc_accel_dispatch` & `lk_tc_unfold_definition` -/

public section

/-- Monotonicity of `AkfTcInv` in `cfgMs.envMemPin`. -/
theorem akf_tcInv_envPin_mono {progNat fuelNat workCap bud env oc lkenv} {cfgMs : SfTcMemSafeCfg}
    {envPin' : Mem 64 → Prop} {rawBase extInv H R A F d kf m}
    (hPin : ∀ mEnv, cfgMs.envMemPin mEnv → envPin' mEnv)
    (h : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m) :
    AkfTcInv progNat fuelNat workCap bud env oc lkenv { cfgMs with envMemPin := envPin' }
      rawBase extInv H R A F d kf m := by
  rcases h with ⟨mF, mExt, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC0,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hm⟩
  exact ⟨mF, mExt, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC0,
    hmF, hAF, hFr, hmExt, ⟨hmEnv.1, hPin mEnv hmEnv.2.1, hmEnv.2.2⟩, hRaw, hSub,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hm⟩

/-- Post-`tryReduceAccelGated` `AkfTcInv` reconstruction for
`akf_accelDispatch_call_liveHit_ok`. -/
private theorem kfa_accelDispatch_post_ok
    {ro : RoState} {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {okV : List LkName → Prop}
    {cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV}
    {cfgMs : SfTcMemSafeCfg}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec ar : BitVec 64}
    {werr' : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A A_ext' : AllocMap} {F_outer F : Mem 64 → Prop}
    {H H_real H_r' : LkHeapMap} {R R_pin R_ext R_ext' : BitVec 64 → Nat} {d kf : Nat}
    {dyn : SfTcDyn} {cs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {lctxNodes : List (BitVec 64)} {mF mExt' mEnv' m5 : Mem 64} {Q : Post [i64]}
    (hEnvP : cfgMs.envP = cfg.base.envP)
    (hEnvV : cfgMs.envVer = cfg.base.envVer) (hM0 : cfgMs.M = 0)
    (hRenv : cfgMs.R_env = cfg.R_env) (hLke : cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hC0 : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      H_real cs)
    (hmF : F mF) (hAF : UnivTcTotalTermEnv.AllocFramedIn A mF) (hFrF : LkExtFramed A (Eq mF))
    (hSub : LkHeapStrictSub H H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfgMs.R_env R q)))
    (hDisjRE3 : ∀ p, rawBase p = none ∨ A_ext' p = none)
    (hDisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hDisjEC3 : ∀ p, A_ext' p = none ∨ cs.bufLive p = none)
    (hDisjBA3 : ∀ p, (allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive)) p = none ∨
      A p = none)
    (hAfull3_eq : allocMapUnion (allocMapUnion rawBase cs.bufLive) (allocMapUnion A_ext' A) =
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs.bufLive)) A)
    (hRawFr3 : RawBaseFramedIn cfgMs rawBase mEnv')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn.fl.toNat ≤ kf)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn) (hlen : lctxNodes.length = d)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle03 : LkHeapLeOn
      (HeapReach (lkHeapMaskTwoZone H_real)
        (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q)))
      (lkHeapMaskTwoZone H_real) (lkHeapMaskTwoZone H_r'))
    (hAlg3 : LkAlgHeapInvLe 0 H_r'
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext' q) +
        rcFull cfg.R_env (if ar = 0#64 then R else rcAdd1 R ar) q))
    (hMpz3 : LkHeapMpzBoundWfOnReach H_r'
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext' q) +
        rcFull cfg.R_env (if ar = 0#64 then R else rcAdd1 R ar) q)))
    (hPlug3 : SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
      rest rawOuter F_outer 0#32 H_r' R_ext' A_ext' mExt')
    (hmEnv3 : lkEnvLiveMemVerCov H_r' cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv')
    (hCache3 : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv')
    (hWerr3 : werr' ≠ 0#32 → ar = 0#64)
    (hHit3 : werr' = 0#32 → ar ≠ 0#64 →
      V2KissatLiveNb5Hit lkenv mvM H_r' (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap) ar ∧
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := fun _ => 0)
        (lps := []) (Δ := .empty) (lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes)
          (encodeBytes fuelBytes) pinWorkCap stubRet))
        H_r' (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) ar ∧
      ∀ {e' Aty : VExpr},
        UnivTcFullCicBase.TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) .empty
          (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) →
        TrExprS env lkenv [] .empty (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap) e' →
        HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' Aty →
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H_r' .empty ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' r' Aty)
    (hm5 : (LkTwoZoneExtInv cfgMs.rt H_r' LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase cs.bufLive) (allocMapUnion A_ext' A)) ⋆
      (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF)) m5)
    (hQ : ∀ ar H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
        rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m' →
      (ar ≠ 0#64 →
        LiveExprIn H' ar (.lit (.natVal stubRet)) ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit
            stubRet) (.const vNameNat [])) →
      Q (ar, ()) m') :
    (if werr' ≠ 0#32 then
      (if ar ≠ 0#64 then
        lkDecCoreSpec (cfg.base.rt, ar, ()) m5
          (fun _ m6 => TypeChecker.EngineProofs.lkTcSetErrSpec
            (cfgMs.tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr', 0#64, 0#64, 0#64, ()) m6
            (fun _ m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
       else TypeChecker.EngineProofs.lkTcSetErrSpec
         (cfgMs.tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr', 0#64, 0#64, 0#64, ()) m5
         (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
     else Q (ar, ()) m5) := by
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let R_loc0 : BitVec 64 → Nat := msLocRc dyn cs R_pin ngPfx
  let A_bc : AllocMap := allocMapUnion rawBase cs.bufLive
  let R_tot3 : BitVec 64 → Nat :=
    fun q => (R_loc0 q + R_ext' q) + rcFull cfg.R_env (if ar = 0#64 then R else rcAdd1 R ar) q
  let H_sub' := lkHeapReachPart H_r' (rcSupp R_tot3)
  have hSub3 : LkHeapStrictSub H_sub' H_r' (rcSupp R_tot3) := lkHeapReachPart_strictSub hMpz3
  have hT := akfThm_tr_and_types hTr hPins hRecs hEqEnv stubRet
  have hC3 : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
    H_r' cs :=
    kfa_cacheInv_mask_mono_on hle03
      (fun q hq => by unfold msLocRc; omega)
      (fun q hq => by unfold msLocRc; omega) hcsWf hC0
  have hMs3 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_sub') := by
    intro p o hrM hp
    have hSubR : ∀ q, rcSupp (rcFull cfg.R_env R) q →
        rcSupp (fun x => R_loc0 x + rcFull cfg.R_env R x) q :=
      fun q hq => by unfold rcSupp at hq ⊢; dsimp only; omega
    have hrRealM : HeapReach (lkHeapMaskTwoZone H_real)
        (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) p :=
      heapReach_mono_root hSubR p (heapReach_mask_iff.mpr
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p
          (heapReach_mask_iff.mp (hRenv ▸ hrM))))
    have hSub3R : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp R_tot3 q := fun q hq => by
      by_cases har0 : ar = 0#64
      · simp only [rcSupp, R_tot3, rcFull, har0, ↓reduceIte] at hq ⊢; omega
      · simp only [rcSupp, R_tot3, rcFull, rcAdd1, har0, ↓reduceIte] at hq ⊢; split <;> omega
    have hrReal' : HeapReach H_r' (rcSupp R_tot3) p :=
      heapReach_mono_root hSub3R p (heapReach_mask_iff.mp
        (heapReach_mono_leOn_sub (heapClosed_reach (lkHeapMaskTwoZone H_real) _) hle03
          (fun q hq => TwoZoneReach.root (hSubR q hq)) p
          (heapReach_mask_iff.mpr
            (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p
              (heapReach_mask_iff.mp (hRenv ▸ hrM))))))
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
  have hclM0 := heapClosed_reach (lkHeapMaskTwoZone H_real)
    (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q))
  have hcsWf3 : SfMemSafeCachesWf H_r' R_pin cs :=
    kfa_cachesWf_mask_mono_on hle03
      (fun q hq => by unfold msLocRc; omega)
      (fun q hq => by unfold msLocRc; omega) hcsWf
  have hd1_3 : LkLiveObjAtH H_r' dyn.d1 :=
    if h0 : dyn.d1 = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (kfa_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega)) (lkLiveObjAtH_mask_iff.mpr hd1))
  have hd2_3 : LkLiveObjAtH H_r' dyn.d2 :=
    if h0 : dyn.d2 = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (kfa_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega)) (lkLiveObjAtH_mask_iff.mpr hd2))
  have hd3_3 : LkLiveObjAtH H_r' dyn.dn :=
    if h0 : dyn.dn = 0#64 then Or.inl h0
    else lkLiveObjAtH_mask_iff.mp (kfa_liveObjAtH_mono_on hle03
      (TwoZoneReach.root (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        simp [h0]; omega)) (lkLiveObjAtH_mask_iff.mpr hd3))
  have hch3 : LiveLctxChainMemSafe H_r' lctxNodes dyn.head := by
    have hgo : ∀ hd, hd = dyn.head → LiveLctxChainMemSafe H_real lctxNodes hd →
        LiveLctxChainMemSafe H_r' lctxNodes hd := fun hd hEq h => by
      cases h with
      | nil => exact .nil
      | cons hnot hc he hrest =>
        exact liveLctxChainMemSafe_mask_iff.mp (liveLctxChainMemSafe_mono_on hle03 hclM0
          (TwoZoneReach.root (by
            rw [hEq]; unfold rcSupp msLocRc rcUnit; simp; omega))
          (liveLctxChainMemSafe_mask_iff.mpr (.cons hnot hc he hrest)))
    exact hgo dyn.head rfl hch
  have hlp3 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_r' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_r' (rcSupp cfgMs.R_env) dyn.lpP)) := by
    rcases hlp with h0 | ⟨lps0, hlpL, h1 | hRlp⟩
    · exact Or.inl h0
    · cases lps0 with
      | nil => exact Or.inr ⟨[], h1, Or.inl h1⟩
      | cons _ _ =>
        rcases hlpL with ⟨_, _, hc, _, _⟩
        rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · have hRlp' : HeapReach H_r' (rcSupp cfgMs.R_env) dyn.lpP :=
        heapReach_mask_iff.mp (heapReach_mono_leOn_sub hclM0 hle03
          (fun q hq => TwoZoneReach.root (by
            unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; rw [← hRenv]; omega)) dyn.lpP
          (heapReach_mask_iff.mpr hRlp))
      exact Or.inr ⟨lps0, liveLpsIn_mask_iff.mp (liveLpsIn_mono_on hle03 hclM0
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; rw [← hRenv]; omega) dyn.lpP
          (heapReach_mask_iff.mpr hRlp)) (liveLpsIn_mask_iff.mpr hlpL)), Or.inr hRlp'⟩
  have hng3 : LiveNameIn H_r' ngPfx pfxNm :=
    liveNameIn_mask_iff.mp (liveNameIn_mono_on hle03 hclM0
      (TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp; omega))
      (liveNameIn_mask_iff.mpr hng))
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
  have hmEnv3Ms : SfEnvCovPinned cfgMsOut H_r' mEnv' :=
    ⟨by simpa only [cfgMsOut, hRenv, hEnvP, hEnvV, hLke] using hmEnv3,
     hCache3, hHeapPinOut H_r'⟩
  have mkInv : ∀ (dyn' : SfTcDyn) (mX : Mem 64),
      dyn'.head = dyn.head → dyn'.lpP = dyn.lpP → dyn'.d1 = dyn.d1 → dyn'.d2 = dyn.d2 →
      dyn'.dn = dyn.dn → dyn'.fl = dyn.fl →
      (dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64) →
      (LkTwoZoneExtInv cfgMs.rt H_r' LkPersistMap.empty
        (allocMapUnion A_bc (allocMapUnion A_ext' A)) ⋆
       msTcFixedMem cfgMs dyn' ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆
       Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF) mX →
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMsOut
        rawBase extInv H_sub'
        (if ar = 0#64 then R else rcAdd1 R ar) A F d kf mX := by
    intro dyn' mX h1 h2 h3 h4 h5 h6 herr' hmX
    have hLocEq : msLocRc dyn' cs R_pin ngPfx = R_loc0 := by
      funext q; unfold R_loc0 msLocRc diagRc; rw [h1, h3, h4, h5]
    have hRtotEq : (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext' p) +
        rcFull cfgMs.R_env (if ar = 0#64 then R else rcAdd1 R ar) p) = R_tot3 := by
      funext q; simp only [hLocEq, R_tot3, hRenv]
    exact ⟨mF, mExt', mEnv', H_r', dyn', cs, R_pin, R_ext', A_ext', ngPfx, ngIdx, pfxNm,
      lctxNodes, hC3, hmF, hAF, hFrF, hPlug3, hmEnv3Ms, hRawFr3, hRtotEq.symm ▸ hSub3,
      hDisjRE3, hDisjRC, hDisjEC3, hDisjBA3, hAlg3.1, hAlg3.2.1,
      fun p ex hex => by rw [hM0]; exact hAlg3.2.2.1 p ex hex,
      hAlg3.2.2.2.1, hAlg3.2.2.2.2.1, hAlg3.2.2.2.2.2.1,
      hRtotEq.symm ▸ hAlg3.2.2.2.2.2.2.1, hRtotEq.symm ▸ hAlg3.2.2.2.2.2.2.2,
      hcsWf3, h6 ▸ hfl, herr', h3 ▸ hd1_3, h4 ▸ hd2_3, h5 ▸ hd3_3, hlen, h1 ▸ hch3,
      h2 ▸ hlp3, hng3, hngIdx, by
        dsimp only [A_bc] at hmX; rw [hAfull3_eq] at hmX
        unfold msTcFixedMem at hmX ⊢; dsimp only [cfgMsOut]; fperm hmX⟩
  by_cases hw0 : werr' ≠ 0#32
  · rw [ite_eq_left hw0]
    have har0 : ar = 0#64 := hWerr3 hw0; subst har0
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    refine kfa_setErr_mem (by fperm hm5) fun err' m6 hE0 hm6 => ?_
    exact hQ 0#64 H_sub' m6 hMs3
      (mkInv { dyn with err := err' } m6 rfl rfl rfl rfl rfl rfl
        (fun he => herr0 (hE0 he)) (by fperm hm6))
      (fun h => absurd rfl h)
  · rw [ite_eq_right hw0]
    have hwEq : werr' = 0#32 := Decidable.of_not_not hw0
    exact hQ ar H_sub' m5 hMs3
      (mkInv dyn m5 rfl rfl rfl rfl rfl rfl herr0 (by fperm hm5))
      (fun harNe => by
        obtain ⟨hL, _, hCast⟩ := hHit3 hwEq harNe
        have hrReach : HeapReach H_r' (rcSupp R_tot3) ar :=
          TwoZoneReach.root (by
            unfold rcSupp R_tot3 rcFull rcAdd1; rw [ite_eq_right harNe]; simp; omega)
        rcases hL.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOutL, _⟩
        obtain ⟨retNat, hOutL'⟩ : ∃ retNat, LiveExprIn H_r' ar (.lit (.natVal retNat)) :=
          ⟨_, hOutL⟩
        have hLitSub : LiveExprIn H_sub' ar (.lit (.natVal retNat)) :=
          liveExprIn_mono_on (fun p o hr hp => ⟨o, by
            unfold H_sub' lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
            rfl, rfl, rfl, rfl⟩) (heapClosed_reach H_r' _) hrReach hOutL'
        obtain ⟨r', ⟨rE, hrL_r, _, _, htrR⟩, hDef⟩ := hCast
          (trExprCohSub_of_noProj
            ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩, trivial⟩,
              trivial⟩) hT.1 hT.2.2.2.2.1
        have hrEq : rE = .lit (.natVal retNat) :=
          lkExpr_realizes_det (lkHeapWf_twoZoneWf hAlg3.1) hrL_r hOutL'
        subst hrEq
        have hr'Eq : r' = trNatLit retNat := by cases htrR; rfl
        subst hr'Eq
        have hRcS : retNat = stubRet :=
          Classical.byContradiction fun hne =>
            akfThm_claimRet_ne_stubRet_not_defEq hTr hPins hRecs hEqEnv hne (Or.inr rfl)
              (.symm hDef)
        rw [hRcS] at hLitSub hDef
        exact ⟨hLitSub, hDef⟩)

/-- **Zero-`hToCic`, `AkfTcInv`-Preserving Live Kissat `lk_tc_accel_dispatch` on
`akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap`:**
executes `lk_tc_accel_dispatch(tc, e)` in `semAt Γ1b k` (`minFloor + 3 * stepCost ≤ k ≤ maxB`),
preserving the FULL `AkfTcInv` (including `AkfCacheInv`!) on BOTH HIT (`ar ≠ 0#64` →
`LiveExprIn H' ar (.lit (.natVal stubRet))` + `IsDefEqCastB ... (akfCallVExpr ...)
(trNatLit stubRet) Nat`) AND MISS (`ar = 0#64`), with **ZERO `hToCic`, ZERO `hHitToDyn`,
ZERO `hPrfTy`**! -/
theorem akf_accelDispatch_call_liveHit_ok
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
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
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
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat} {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (_hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hInv : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d kf m)
    (he : LiveExprIn H e (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap))
      (hRE : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ ar H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
        rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m' →
      (ar ≠ 0#64 →
        LiveExprIn H' ar (.lit (.natVal stubRet)) ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit
            stubRet) (.const vNameNat [])) →
      Q (ar, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hTc, hSt, hRt, hPool, hEnvP, hEnvV, hHk, hSaf, hNatM, hM0, hRenv, hLke⟩ := hCfgEq
  have hT := akfThm_tr_and_types hTr hPins hRecs hEqEnv stubRet
  have hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' (akfCallExpr (encodeBytes progBytes)
    (encodeBytes fuelBytes) pinWorkCap) res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := fun _ => 0)
        (lps := []) (Δ := .empty) (lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes)
          (encodeBytes fuelBytes) pinWorkCap stubRet))
        H' (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) res := fun H'
          res hLH =>
    let ⟨_, _, _, _, _, _, _, _, hDyn, _⟩ := v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr
      (v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof hTr hPins hRecs hEvEq hLH hT.1
        hT.2.2.2.2.1 (Or.inr rfl) fun symBs b0 b1 wc pe hEq => by
          unfold akfCallExpr lkV2Nb5TriggerExpr lkMkAppSpine at hEq
          injection hEq with hEq hPe; injection hEq with hEq _
          injection hEq with hEq _; injection hEq with hEq _
          injection hEq with _ hSym; injection hSym with hSym; injection hSym with hSym
          exact ⟨hSym.symm, hPe.symm⟩)
    hDyn
  have hSpec : TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec Ψ (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
    rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hC0, hmF, hAF, hFrF, hPlug, hmEnvMs, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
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
    have hE_r : LiveExprIn H_real e (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap) := liveExprIn_mono (lkHeapStrictSub_le hSub) he
    have hRE_r : HeapReach H_real (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
      heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; omega) e
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) e (hRenv ▸ hRE))
    have hinv : LkLiveHeapInv cfg.base.rt H_real m :=
      lkTwoZoneExt_to_liveHeapInv (by rw [← hRt]; fperm hm) hcsSz
    obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := kfa_hooks_lens hPlug
    let A_bc : AllocMap := allocMapUnion rawBase cs.bufLive
    have hAbase_eq : allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) =
        allocMapUnion A_bc A_ext := by
      rw [kfa_allocMapUnion_comm_disj hDisjEC, ← kfa_allocMapUnion_assoc]
    have hAfull_eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A =
        allocMapUnion A_bc (allocMapUnion A_ext A) := by
      rw [hAbase_eq, kfa_allocMapUnion_assoc]
    have hDisjBcE : ∀ p, A_bc p = none ∨ A_ext p = none := fun p => by
      rcases hDisjRE p with h1 | h2
      · rcases hDisjEC p with h3 | h4
        · exact Or.inr h3
        · exact Or.inl (kfa_allocMapUnion_none_iff.mpr ⟨h1, h4⟩)
      · exact Or.inr h2
    have hDisjBcA : ∀ p, A_bc p = none ∨ A p = none := fun p => by
      rcases hDisjBA p with h1 | h2
      · rw [hAbase_eq] at h1; exact Or.inl (kfa_allocMapUnion_none_iff.mp h1).1
      · exact Or.inr h2
    have hDisjEA : ∀ p, A_ext p = none ∨ A p = none := fun p => by
      rcases hDisjBA p with h1 | h2
      · rw [hAbase_eq] at h1; exact Or.inl (kfa_allocMapUnion_none_iff.mp h1).2
      · exact Or.inr h2
    let FtcRest : Mem 64 → Prop :=
      msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mF
    have hmHook : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
      have hm1 : (Eq mExt ⋆ (LkTwoZoneExtInv cfg.base.rt H_real LkPersistMap.empty
          (allocMapUnion A_bc (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
        rw [← hAfull_eq, ← hRt]; dsimp only [FtcRest]; fperm hm
      have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH) hm1; fperm h1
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
              exact akf_tcInv_envPin_mono hEnvPin ⟨mF, mExt', mEnv, H_real, dyn, cs, R_pin, R_ext,
                A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, hC0, hmF, hAF, hFrF,
                hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE', hmEnvMs, hRawFr, hSub, hDisjRE,
                hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
                hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, by
                  have h1 := sep_iff.mpr ⟨mExt', mR', hu', hd', rfl, hmR'⟩
                  dsimp only [FtcRest] at h1; rw [← hAfull_eq, ← hRt] at h1; fperm h1⟩)
          (fun h => absurd rfl h)
    unfold TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec
    refine ⟨cfgMs.hooks, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
    rw [hHk, ite_eq_right hHooksNe]
    refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmHook, ?_⟩
    have hnotDis :
        ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
      rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
    have heP := kfa_liveExpr_ptr_props hE_r
    rw [ite_eq_right hnotDis,
      ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
    obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE_r
    refine ⟨eHdr, _, by fperm hmED, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; exact mkRej
    rw [ite_eq_right htag5]
    generalize (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap).data = eData
      at hmED
    refine ⟨eData, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eData = false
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
      refine kfa_setErr_mem (by dsimp only [FtcRest] at hm1; fperm hm1) fun err' m2 hE0 hm2 => ?_
      exact hQ 0#64 H m2 (msStep_refl _ _ _)
        (by rw [ite_eq_left rfl]
            exact akf_tcInv_envPin_mono hEnvPin ⟨mF, mExt, mEnv, H_real, { dyn with err := err' },
              cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, hC0, hmF, hAF, hFrF, hPlug,
              hmEnvMs, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz,
              hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, fun h => herr0 (hE0 h), hd1, hd2, hd3, hlen,
              hch, hlp, hng, hngIdx, by rw [hAfull_eq]; fperm hm2⟩)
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
      have hrawParts := kfa_allocMapUnion_none_iff.mp hrawNone
      have hrawParts2 := kfa_allocMapUnion_none_iff.mp hrawParts.2
      rw [kfa_allocMapUnion_insert_left] at hspRaw
      have hmEnvCov : lkEnvLiveMemVerCov H_real cfg.R_env cfg.base.envP cfg.base.envVer lkenv
          mEnv := by simpa only [hRenv, hEnvP, hEnvV, hLke] using hmEnvMs.1
      have hCache : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv :=
        hEnvPin mEnv hmEnvMs.2.1
      have henvNe : cfg.base.envP ≠ 0#64 := hmEnvCov.1.1
      obtain ⟨mEnvR, hmEnvIff⟩ := kfa_cell64_split_eq hmEnvCov.2.1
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
          (fun _ hx => (hmEnvIff _).mp hx) hPre; fperm h1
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
                mX) (fun _ => kfa_whnfCtx_mem_base)
          · rw [AllocMap.insert_ne _ hqr] at h1
            unfold A_bc allocMapUnion at h1
            cases hr1 : rawBase q with
            | some vr =>
              rcases hRawFr q vr hr1 with hInM | hInE
              · exact sep_mem_of_left (by dsimp only [FdispRest] at hmX; fperm hmX :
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
            (by dsimp only [FdispRest] at hmX; fperm hmX : (Eq mF ⋆ _) mX) (hFrF q c hqc)
      rw [hRt]
      refine v2KissatHit_tryReduceAccelGated_live_sound apiP ro Ψ_in Ψ hΨinM hΨNb hCkM hDqM
        cfg hmE hBP hHooksNe hCb0 hCbBind (hRt ▸ cfgMs.rtNe) hrawNe (hLke ▸ cfgMs.recArityLt)
        hHitToDyn hPlug hmEnvCov hCache hDisjBE' hDisjEA hFrRest' hAlg hMpzR hE_r hRE_r hm2Env
        fun ar werr' H_r' R_ext' A_ext' mEnv' mExt' m3 hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hCache3
          hDom03 hDBE3 hDEA3 hWerr3 hHit3 hm3 => ?_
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
           fperm hm3, fun m4 hm4 => ?_⟩
      let FrM4 : Mem 64 → Prop :=
        msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF
      obtain ⟨hDisjRE3, hDisjEC3, hAfull3_eq, hDisjBA3, hRawFr3, hEraseEq, hFrM4⟩ :=
        kfa_framed_post_free (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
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
        (by rw [← kfa_allocMapUnion_insert_left]; exact AllocMap.insert_self _ _ _)
        (hEraseEq.symm ▸ hFrM4) hm4Mrg fun m5 hm5 =>
          kfa_accelDispatch_post_ok (R_ext := R_ext) hEnvP hEnvV hM0 hRenv
            hLke hTr hHeapPinOut hPins hRecs hEqEnv hC0 hmF hAF hFrF hSub hDisjRE3
            hDisjRC hDisjEC3 hDisjBA3 hAfull3_eq.symm hRawFr3 hcsWf hfl herr0 hd1 hd2 hd3 hlen hch
            hlp hng hngIdx hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hCache3 hWerr3 hHit3
            (by rw [hEraseEq, ← hRt] at hm5; exact hm5) hQ
  have hMem : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by mext
  exact sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hk3 hkb
    (Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64]) hMem (by decide) (by decide) _ _ _ _ _
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec)

/-- **Zero-`hToCic`, `AkfTcInv`-Preserving Live Kissat `lk_tc_unfold_definition` on
`(akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap)`:** executes
    `lk_sf_tc_unfold_definition(tc, e)` in `semAt Γ1b k`
(`minFloor + 5 * stepCost ≤ k ≤ maxB`):
- On **HIT** (`lk_tc_accel_dispatch` returns `ar ≠ 0`): returns `ar` with
  `LiveExprIn H' ar (.lit (.natVal stubRet))` + Full-CIC `IsDefEqCastB ... (akfCallVExpr
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit stubRet)
  Nat`, preserving `AkfTcInv`!
- On **MISS** (`lk_tc_accel_dispatch` returns `0`): executes `lk_sf_tc_unfold_app_spine`, returning
  `out` with `LiveExprIn H' out outE`, `lkExprGetAppFn outE = kwPinEvalNbVal stubRet`, and
  `lkExprAppNumArgs outE = 5`, preserving `AkfTcInv`! -/
theorem akf_unfoldDef_call_liveHit_ok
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
    {k : Nat} (hk5 : minFloor + 5 * stepCost ≤ k) (hkb : k ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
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
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat} {m : Mem 64} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hInv : AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
      cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d kf m)
    (he : LiveExprIn H e (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap))
      (hRE : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ r H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d kf m') →
      (r ≠ 0#64 →
        AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv
          cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' (rcAdd1 R r) A F d kf m' ∧
        ((LiveExprIn H' r (.lit (.natVal stubRet)) ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
            (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit
              stubRet) (.const vNameNat [])) ∨
         (∃ outE, LiveExprIn H' r outE ∧ lkExprGetAppFn outE = kwPinEvalNbVal stubRet ∧
            Core.ProofsCoreAlgReplace.lkExprAppNumArgs outE = 5))) →
      Q (r, ()) m') :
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
      dsimp only [lkTcState_fns, lkTcStateSrc_fns]; mfn
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨TypeChecker.State.lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hR0 : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
      cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ R0) m := by
    rcases akf_inv_to_ms hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hmR0⟩ := hR0
  refine api.hstep Γ1b k { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by omega) (by omega) hkb (cfgMs.tc, e, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp Γ' hmR0 ?_)
  rw [ite_eq_right (hCfgEq.2.2.2.2.2.2.1 ▸ hHooksNe)]
  let cfgMsOut : SfTcMemSafeCfg :=
    { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
  let Qd : Post [i64] := fun (ar, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    AkfTcInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc lkenv cfgMsOut
      rawBase extInv H1
      (if ar = 0#64 then R else rcAdd1 R ar) A F d kf m1 ∧
    (ar ≠ 0#64 → LiveExprIn H1 ar (.lit (.natVal stubRet)) ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (akfCallVExpr (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap) (trNatLit stubRet)
          (.const vNameNat []))
  refine ⟨Qd, akf_accelDispatch_call_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb
    hCkM hDqM (k := k - stepCost) (by omega) (by omega) hFit hStub cfg cfgMs hCfgEq hTr hmE hBP
    hHooksNe
    hCb0 hCbBind hEnvPin hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hInv he hRE
    fun _ H1 m1 hMs1 hI1 hHit1 => ⟨H1, hMs1, hI1, hHit1⟩, ?_⟩
  rintro ⟨ar, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hHit1⟩
  obtain ⟨err1, Re1, hmErr1⟩ : ∃ err Re, (cell (t := i32) (cfgMs.tc + 72#64) err ⋆ Re) m1 := by
    rcases akf_inv_to_ms hI1 with ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem1
    exact ⟨dyn1.err, _, by fperm hmem1⟩
  refine ⟨err1, Re1, hmErr1, ?_⟩
  by_cases herr : err1 ≠ 0#32
  · rw [ite_eq_left herr]
    by_cases har0 : ar = 0#64
    · subst har0; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl] at hI1
      exact hQ 0#64 H1 m1 hMs1 (fun _ => akf_inv_to_ms hI1) (fun h => absurd rfl h)
    · rw [ite_eq_left har0]; rw [ite_eq_right har0] at hI1
      exact UnivV2ArbCircuitDeclHooksOps.akf_decObj_ok (cfgMs := cfgMsOut) (extInv := extInv)
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
        (fun {ex} hex h1 h2 {xs m0 Q0} h =>
          sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := k - stepCost)
            (by omega) (by omega) ex hex h1 h2 xs m0 Q0 _ _ h) hI1 fun H2 m2 hMs2 hI2 =>
        hQ 0#64 H2 m2 (khd_msStep_mask_trans (akf_inv_to_ms hInv) hMs1 hMs2)
          (fun _ => akf_inv_to_ms hI2) (fun h => absurd rfl h)
  · rw [ite_eq_right herr]
    by_cases har0 : ar ≠ 0#64
    · rw [ite_eq_left har0]; rw [ite_eq_right har0] at hI1
      exact hQ ar H1 m1 hMs1 (fun h => absurd h har0) fun _ => ⟨hI1, Or.inl (hHit1 har0)⟩
    · have haEq0 : ar = 0#64 := Decidable.of_not_not har0; subst haEq0
      rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl] at hI1
      have he1 : LiveExprIn H1 e (akfCallExpr (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRE)
          (liveExprIn_mask_iff.mpr he))
      have hRE1 : RcReachMs cfgMs.R_env R H1 e := kf_rcReachMs_step (akf_inv_to_ms hInv) hMs1 hRE
      have hTag5 : Γ' "lk_obj_tag" [i64] [i32] (e, ()) m1
          (fun x m' => x.1 = 5#32 ∧ m' = m1) (fun _ _ _ _ => False) :=
        sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := k - stepCost)
          (by omega) (by omega) (Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) _ _ _ _ _
          (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
              (X := fun _ _ _ _ => False) (msReach_to_liveHeapInv (akf_inv_to_ms hI1)) he1
              ⟨rfl, rfl⟩))
      refine ⟨_, hTag5, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2; dsimp only; rw [ite_eq_left rfl]
      exact ⟨Q, akf_unfoldAppSpine_evalNb_ok (cfgMs := cfgMsOut)
        (extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
          rest rawOuter F_outer 0#32)
        api ro hΨM hΨLe (kB := k - stepCost)
        (by omega) (by omega) hCfgEq.2.2.2.2.2.2.2.2.2.2.2
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h) hPins hI1 he1 hRE1
        fun r H2 m2 hMs2 hF2 hT2 =>
          hQ r H2 m2 (khd_msStep_mask_trans (akf_inv_to_ms hInv) hMs1 hMs2) hF2 fun hr0 =>
            let ⟨hI2, hOut⟩ := hT2 hr0; ⟨hI2, Or.inr hOut⟩, fun _ _ hp => hp⟩

end

#assert_std3 akf_tcInv_envPin_mono
#assert_std3 akf_accelDispatch_call_liveHit_ok
#assert_std3 akf_unfoldDef_call_liveHit_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksAccel
