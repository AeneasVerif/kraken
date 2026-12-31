/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BridgeB
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 3: Compiled Stage-1 `lk_v2_ind_tc_check` & Gap-1 Obstruction
  (`SingleFile/UnivV2IndObsTcEngStage1`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2IndTcEng_cachesValidB_monoOn` & `v2IndTcEng_exprWrap_any`:**
   heap monotonicity of `v2TcSemCachesValidB` over `LkDecodeTcStateData` and a reusable compiled
   `v2IndTcExprWrapSpec` stepper handling all 4 `(r, te)` branches of `v2IndTcExprTail` (`r ≠ 0`,
   `te ≠ 0`, `lk_dec` drop on `(r ≠ 0, te ≠ 0)`, and `errFallback ≠ 0`), shared by both Stage 1
   and Stage 3!
2. **`v2IndTcEngS1CacheReady` & `v2IndTcEng_s1_tcCheck_of_engine` (`0` TC hyps!):**
   discharges compiled `lk_v2_ind_tc_check(st, origTy, lparams)` inside real compiled
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY `tcBound8Expr` inductive type
   (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`, `MyProd.{u, v}`,
   `MyEq.{u}`, and arbitrary `tcBound8Expr` types) directly from MR 207 Part 2's compiled C0
   `lkSfTcEngineSccMod` (`v2Rank_lkCheck` at Plain `hooks = 0#64`), preserving BOTH
   `v2IndTcEngS1CacheReady` AND `td'.ngPfx ≠ lkKernelFreshName`!
3. **`v2IndTcEngS1CheckReady` & `v2IndTcEng_s1CheckReady_discharged` (`0` TC hyps!):**
   unconditional discharge of the cache-ready Stage-1 TC-check package for all `tcBound8Expr`
   inductives.
4. **`v2IndTcEngWireSt0Ready`:** `V2IndObsWireSt0` equipped with `v2IndTcEngS1CacheReady` at `m0`.
5. **`v2IndTcEng_gap1_poisoned_c0_obstruction` (`0` hyps!):**
   machine-verified obstruction certificate proving that `∀ _ : ConstBogus, Prop` satisfies all
   syntactic/bound preconditions of frozen `v2IndSemS1CheckOnly` in `({}, Spec.VEnv.empty)` yet
   has NO `HasTypeCastB` derivation — documenting the exact mathematical necessity of
   `v2IndTcEngS1CacheReady` on `td`!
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
    throwError "SingleFile.UnivV2IndObsTcEngStage1 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.Infer TypeChecker.Engine TypeChecker.EngineWpState
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecMod_mem_core)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase (sfCtxCompatCastB_empty)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcTotalTermBase (LiveLctxChainMemSafe RcReachMs)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivV2SimpleIndSoundBase (v2Call1)
open UnivV2SimpleIndSoundHelpers (v2IndTcExprTail v2IndTcExprWrapSpec v2IndTcCheckSpec)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_dec v2BagOfOptPtr v2BagOfTcTmp
  v2EnvRecArityOk)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost v2IndTcSliceMem v2IndTcOuterMem
  v2ExtFramed_of_split)
open UnivV2IndObsBase (V2IndObsEnvTableAligned sfV2IndCanonPreEnv v2ObsIsPiSort)
open UnivV2IndObsStage1 (v2Obs_extSplit_dom_eq v2Obs_envTableAligned_of_leOn)
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_sound_preFns)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet v2Obs_canon_has_allocTc_all5Clean
  v2Obs_fb_allocTc_all5Clean_step_gen v2Obs_fb_freeTc_post_step_gen)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_cell32_dom_eq v2Obs_fb2_exprTail_step)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase (V2IndObsWireSt0 v2ObsEnvMetaMatch v2ObsEnvNoLet v2ObsExprNoLit)
open UnivV2TcTriadCloseInv (tcBound8Expr lkExprNoFVar lkNameGenFresh v2TdClearedOrStale)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData tc_bound8Expr_noLitProjMData)
open UnivV2Tc4Part2Meta (v2TcSemCachesValidB v2TcSemCachesValidB_of_empty
  v2TcSemCachesValidB_transfer v2TcSemCachesValidB_reset_fvars v2Sort6Bound_of_tcBound8
  v2LkExprHasFVar_noFVar_false)
open UnivV2Tc4Part2Infer1 (v2Rank_lkCheck)
open UnivV2Tc4Part2BridgeB (v2ModeVTcCachesValidB v2TdClearedOrStale_to_cacheSoundB)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngBridge
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  UnivV2Tc4Part2Meta.v2TcSemInvB UnivV2Tc4Part2Core.v2SemCutAt
  TypeChecker.EngineWpFullRec.lkTcFullRecEnv
  lkSfRtLiveMod lkSfAccHookMod lkTcFullRecMod

/-! ## 1. Private Helpers: Slot Bag Positivity, NameGen Freshness, & `exprTail` -/

private theorem s1_map_bag_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (h1 : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left h1]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · obtain ⟨hk, hv⟩ := ih htl
      by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right hk), bagAdd_pos_right (bagAdd_pos_right hv)⟩
      · rw [ite_eq_right hx]; exact ⟨hk, hv⟩

private theorem s1_pset_bag_pos {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hs : s ∈ ss) (h1 : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfExprPsetSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left h1]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · obtain ⟨ha, hb⟩ := ih htl
      by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right ha), bagAdd_pos_right (bagAdd_pos_right hb)⟩
      · rw [ite_eq_right hx]; exact ⟨ha, hb⟩

private theorem s1_tcBound8_noFVar :
    ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s1_tcBound8_noFVar h.1, s1_tcBound8_noFVar h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s1_tcBound8_noFVar h.1, s1_tcBound8_noFVar h.2]
  | .letE _ t v b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s1_tcBound8_noFVar h.1.1, s1_tcBound8_noFVar h.1.2, s1_tcBound8_noFVar h.2]
  | .fvar _, h | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

private theorem s1_ngPfx_ne_fresh_of_imp {pfx0 pfx' : LkName} {ng0 : Nat} {ng' : BitVec 64}
    (hne0 : pfx0 ≠ lkKernelFreshName)
    (hImp : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx' ng'.toNat id) :
    pfx' ≠ lkKernelFreshName := by
  intro hEq; subst hEq
  have hNotU : UnivV2TcTriadCloseInv.lkNameNotUnder (.num pfx0 0xFFFFFFFF)
      (.num lkKernelFreshName (2 ^ 64)) :=
    ⟨(fun h => by unfold lkKernelFreshName at h; cases h),
     (fun h => by cases h), trivial⟩
  have h0 : lkNameGenFresh pfx0 ng0 (.num lkKernelFreshName (2 ^ 64)) :=
    ⟨fun k hk => by injection hk with hp _; exact absurd hp.symm hne0, hNotU⟩
  have h1 := (hImp (.num lkKernelFreshName (2 ^ 64)) h0).1 (2 ^ 64) rfl
  have hlt := ng'.isLt; omega

private theorem s1_post_setErr {st rt pool envRaw stRaw lh ln r : BitVec 64} {te0 te1 : BitVec 32}
    {H0 H' : LkHeapMap} {ext0 ext' : AllocMap} {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r te0 H0 H' ext0 ext' ed td' lctxN rest F m)
    (hm' : (cell (t := i32) (st + 164#64) te1 ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m') :
    v2IndTcPost st rt pool envRaw stRaw lh ln r te1 H0 H' ext0 ext' ed td' lctxN rest F m' := by
  rcases hPost with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
  have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1 F mx →
      (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te0 F mA → q ∈ mA) → q ∈ mx :=
    fun q mx hmx h0 =>
      v2Obs_fb2_cell32_dom_eq (st + 164#64) te0 te1
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
        (by unfold v2IndTcOuterMem at hmx; fperm hmx)
        (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
  have h8' := v2Obs_extSplit_dom_eq h8 hDom
  have h1' : LkDecodePreservesReach (H0, ext0) (H', ext')
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1 F mF → q ∈ mF) :=
    ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
      (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te1 te0
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmF; fperm hmF)
          (fun mA hmA => hF mA (by unfold v2IndTcOuterMem; fperm hmA)))))) hr⟩, h1.2⟩
  exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) h8' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm'⟩

private theorem s1_errToAd_ne_zero (te : BitVec 32) (hte : te ≠ 0#32) :
    lkSfTcErrToAdErr te ≠ 0#32 := by
  unfold lkSfTcErrToAdErr
  by_cases h13 : te.ule 13#32 = true
  · rw [ite_eq_left h13]; exact hte
  · rw [ite_eq_right h13]
    by_cases h1 : te = 14#32
    · rw [ite_eq_left h1]; decide
    · rw [ite_eq_right h1]
      by_cases h2 : te = 15#32
      · rw [ite_eq_left h2]; decide
      · rw [ite_eq_right h2]
        by_cases h3 : te = 16#32
        · rw [ite_eq_left h3]; decide
        · rw [ite_eq_right h3]
          by_cases h4 : te = 17#32
          · rw [ite_eq_left h4]; decide
          · rw [ite_eq_right h4]; decide

private theorem s1_exprTail_any {Γ : Env} {st rt pool envRaw stRaw lh ln r : BitVec 64}
    {te errFb : BitVec 32} {H0 H' : LkHeapMap} {ext0 ext' : AllocMap}
    {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {P : LkHeapMap → Prop}
    (hErrMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFbNe : errFb ≠ 0#32)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H' ext0 ext' ed td' lctxN rest F m)
    (hP : P H')
    (hPmono : ∀ H'', LkHeapWf H'' →
      LkHeapLeOn (HeapReach H' (rcSupp (bagAdd td'.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H' H'' → P H' → P H'')
    (hQ : ∀ (rOut : BitVec 64) (teOut : BitVec 32) (H'' : LkHeapMap) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln rOut teOut H0 H'' ext0 ext' ed td' lctxN rest F m' →
      P H'' →
      (rOut = 0#64 → teOut ≠ 0#32) →
      (rOut ≠ 0#64 → rOut = r ∧ H'' = H' ∧ teOut = 0#32) →
      Q (rOut, ()) m') :
    v2IndTcExprTail Γ st r te errFb Q m := by
  by_cases hOk : r ≠ 0#64 ∧ te = 0#32
  · exact v2Obs_fb2_exprTail_step hErrMap hPost hP (Or.inl hOk)
      fun rOut teOut m' hPost' hP' h0 hne =>
        hQ rOut teOut H' m' hPost' hP' h0 fun hr => let ⟨h1, h2⟩ := hne hr; ⟨h1, rfl, h2⟩
  · by_cases hr0 : r = 0#64
    · subst hr0
      by_cases hte : te ≠ 0#32
      · exact v2Obs_fb2_exprTail_step hErrMap hPost hP (Or.inr ⟨rfl, hte⟩)
          fun rOut teOut m' hPost' hP' h0 hne =>
            hQ rOut teOut H' m' hPost' hP' h0 fun hr => let ⟨h1, h2⟩ := hne hr; ⟨h1, rfl, h2⟩
      · have hte0 : te = 0#32 := Classical.not_not.mp hte; subst hte0
        unfold v2IndTcExprTail
        rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl]; dsimp only
        rw [ite_eq_right (fun h => h rfl)]
        have hmP := hPost.2.2.2.2.2.2.2.2.2
        refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmP; fperm hmP,
          fun m1 hm1 => ?_⟩
        exact hQ 0#64 errFb H' m1 (s1_post_setErr hPost (by fperm hm1)) hP
          (fun _ => hFbNe) (fun h => absurd rfl h)
    · have hte : te ≠ 0#32 := fun h0 => hOk ⟨hr0, h0⟩
      unfold v2IndTcExprTail
      rw [ite_eq_left (Or.inr hte), ite_eq_right hr0]
      have hmP := hPost.2.2.2.2.2.2.2.2.2
      refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmP; fperm hmP, ?_⟩
      let Rrest := bagAdd td'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      have hInv' := hPost.2.2.2.2.2.2.1
      have hBagEq : bagAdd (v2BagOfOptPtr r) Rrest = rcAdd1 Rrest r := by
        funext q; unfold v2BagOfOptPtr rcAdd1 bagAdd bagSingle
        simp only [hr0, ↓reduceIte]; by_cases hq : q = r <;> simp [hq] <;> omega
      have hInvDec : v2HeapInv H' (rcAdd1 Rrest r) := hBagEq ▸ hInv'
      have hFr' := hPost.2.2.2.2.2.2.2.2.1
      have hDecCall : Γ "lk_dec" [i64, i64] [i32] (rt, r, ()) m
          (fun _ m1 => ∃ H'', LkHeapLeOn (HeapReach H' (rcSupp Rrest)) H' H'' ∧
            v2HeapInv H'' Rrest ∧
            (LkTwoZoneExtInv rt H'' LkPersistMap.empty ext' ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H' ext' ed td' F) m1)
          (fun _ _ _ _ => False) :=
        hDec (rt, r, ()) m _ _ (v2HeapInv_dec hFr' hInvDec hmP fun _ H'' m1 hle' _ hInv'' hm1 =>
          ⟨H'', hle', hInv'', hm1⟩)
      refine ⟨_, hDecCall, fun _ m1 ⟨H'', hle', hInv'', hm1⟩ => ?_⟩
      dsimp only; rw [ite_eq_left hte]
      refine ⟨fun a m2 => a.1 = lkSfTcErrToAdErr te ∧ m2 = m1,
        hErrMap (te, ()) m1 _ _ ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨ae, ⟨⟩⟩ m2 ⟨rfl, hm2Eq⟩; cases hm2Eq
      have hBag0 : bagAdd (v2BagOfOptPtr 0#64) Rrest = Rrest := by
        funext q; unfold v2BagOfOptPtr bagAdd bagEmpty; simp
      have hm1Sw : (LkTwoZoneExtInv rt H'' LkPersistMap.empty ext' ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H'' ext' ed td' F) m1 := by
        unfold v2IndTcSliceMem at hm1 ⊢
        have h1 := sep_mono (fun _ hx => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono
          (HA := H') (HB := H'') hx)
          (by fperm hm1 : (td'.mem (H', ext') stRaw rt pool envRaw ⋆ _) m1)
        have h2 := sep_mono (fun _ hx => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono
          (HA := H') (HB := H'') hx)
          (by fperm h1 : (ed.mem (H', ext') envRaw ⋆ _) m1)
        fperm h2
      have hPost1 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H0 H'' ext0 ext' ed td'
          lctxN rest F m1 := by
        rcases hPost with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩
        have hleR : LkHeapLeOn (HeapReach H' (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            rest)))) H' H'' :=
          hle'.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega
        have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            rest)))) H0 H'' :=
          fun p o hp ho =>
            let ⟨o1, ho1, h1a, h1b, h1c, h1d⟩ := h1.2 p o hp ho
            let ⟨o2, ho2, h2a, h2b, h2c, h2d⟩ := hleR p o1
              (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H0 _) h1.2
                (fun _ hx => TwoZoneReach.root hx) p hp) ho1
            ⟨o2, ho2, h2a.trans h1a, h2b.trans h1b, h2c.trans h1c, h2d.trans h1d⟩
        have hPres'' : LkDecodePreservesReach (H0, ext0) (H'', ext')
            (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
            (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
              ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
          ⟨⟨fun q v hq hd =>
              UnivDecodeBridgeWpBase.lkDecodeDenNz_mono_on hle02
                (fun _ _ hSp hedge => TwoZoneReach.step hSp hedge)
                (TwoZoneReach.root hq) hd,
            h1.1.2⟩, hle02⟩
        have hEnv'' := UnivDeclStepTotalSafeBase.sfSafeEnvInv_preserve (KeepRaw := fun _ => True)
          h2 (UnivDeclStepTotalSafeBase.lkDecodePreservesOn_of_heapLeOn
            (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv''.1.1
        have hTc'' := UnivDeclStepTotalSafeBase.sfSafeTcInv_preserve (KeepRaw := fun _ => True)
          h3 (UnivDeclStepTotalSafeBase.lkDecodePreservesOn_of_heapLeOn
            (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
        have hAr'' := UnivV2SimpleIndSafePos.v2_pos_envRecArityOk_mono
          (R := bagAdd (v2BagOfOptPtr lh) rest) h2 h4 hInv''.1.1 hleR
        have hLc'' : LiveLctxChainMemSafe H'' lctxN lh := by
          cases h6 with
          | nil => exact .nil
          | cons hnin hc hent hrest =>
            exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on
              (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
                dsimp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega)
              (heapClosed_reach H' _)
              (TwoZoneReach.root (by
                unfold v2BagOfOptPtr bagSingle; simp only [hc.1, ↓reduceIte]; omega))
              (.cons hnin hc hent hrest)
        exact ⟨hPres'', hEnv'', hTc'', hAr'', h5, hLc'', hBag0.symm ▸ hInv'', h8,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H'') (rt := rt) (pool := pool)
            h8 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm1Sw⟩
      refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1Sw; fperm hm1Sw,
        fun m3 hm3 => ?_⟩
      exact hQ 0#64 (lkSfTcErrToAdErr te) H'' m3 (s1_post_setErr hPost1 (by fperm hm3))
        (hPmono H'' hInv''.1.1 hle' hP) (fun _ => s1_errToAd_ne_zero te hte)
        (fun h => absurd rfl h)

/-! ## 2. Public Cache Monotonicity & Generic Compiled `v2IndTcExprWrapSpec` Stepper -/

public section

/-- Heap-monotonicity of `v2TcSemCachesValidB` over `LkDecodeTcStateData` (`0` extra hyps!). -/
theorem v2IndTcEng_cachesValidB_monoOn {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfxNm : LkName} {idx0 idx : Nat}
    {fvSt : SfFVarStore} {H H' : LkHeapMap} {ext : AllocMap} {stRaw envRaw : BitVec 64}
    {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H')
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm idx0 idx fvSt H
      (lkDecodeTcToSfCaches td)) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm idx0 idx fvSt H'
      (lkDecodeTcToSfCaches td) := by
  have hMapOne : ∀ {mp : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) mp →
      (∀ q, 0 < mp.bag q → 0 < td.bag q) →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp).es, e.state ≠ 0#32 →
        (∀ kE, LiveExprIn H' e.key kE → LiveExprIn H e.key kE) ∧
        (∀ vE, LiveExprIn H' e.val vE → LiveExprIn H e.val vE) ∧
        (∀ vE, LiveExprIn H e.val vE → LiveExprIn H' e.val vE) := by
    intro mp hM hSub e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes : mp.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#32 := ((hM.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hpos := s1_map_bag_pos hs hs1
    have hRk : HeapReach H (rcSupp td.bag) s.key := TwoZoneReach.root (hSub s.key hpos.1)
    have hRv : HeapReach H (rcSupp td.bag) s.val := TwoZoneReach.root (hSub s.val hpos.2)
    have hk0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRk hk0
    have hv0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv0
    exact ⟨fun kE hk' => (liveExprIn_func hwf' hk' hk0') ▸ hk0,
      fun vE hv' => (liveExprIn_func hwf' hv' hv0') ▸ hv0,
      fun vE hv => liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv⟩
  have hPsetOne : ∀ {sp : LkDecodeExprPsetData}, sfSafeExprPsetInv (H, ext) sp →
      (∀ q, 0 < sp.bag q → 0 < td.bag q) →
      ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp).es, e.state ≠ 0#64 →
        (∀ aE, LiveExprIn H' e.a aE → LiveExprIn H e.a aE) ∧
        (∀ bE, LiveExprIn H' e.b bE → LiveExprIn H e.b bE) := by
    intro sp hP hSub e he hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hes : sp.es ≠ 0#64 := fun h0 => by rw [(hP.1 h0).2.2.1] at hs; cases hs
    have hs1 : s.st = 1#64 := ((hP.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
    obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hpos := s1_pset_bag_pos hs hs1
    have hRa : HeapReach H (rcSupp td.bag) s.a := TwoZoneReach.root (hSub s.a hpos.1)
    have hRb : HeapReach H (rcSupp td.bag) s.b := TwoZoneReach.root (hSub s.b hpos.2)
    have ha0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRa ha0
    have hb0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRb hb0
    exact ⟨fun aE ha' => (liveExprIn_func hwf' ha' ha0') ▸ ha0,
      fun bE hb' => (liveExprIn_func hwf' hb' hb0') ▸ hb0⟩
  rcases hTc with ⟨_, _, _, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  refine v2TcSemCachesValidB_transfer ?_ ?_ hV
  · intro e he hst; simp only [List.mem_append] at he
    rcases he with (((h0 | h1) | h2) | h3) | h4
    · exact hMapOne hc0 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h0 hst
    · exact hMapOne hc1 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h1 hst
    · exact hMapOne hc2 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h2 hst
    · exact hMapOne hc3 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h3 hst
    · exact hMapOne hc4 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h4 hst
  · intro e he hst; simp only [List.mem_append] at he
    rcases he with h0 | h1
    · exact hPsetOne hs0 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h0 hst
    · exact hPsetOne hs1 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h1 hst

/-- Reusable generic compiled `v2IndTcExprWrapSpec` stepper for `sfV2IndCanonPreEnv`, handling
`alloc_tc` (OOM + cache sync), caller's `hInner`, `free_tc`, and all 4 `(r, te)` branches of
`v2IndTcExprTail`! Shared by Stage 1 (`lk_v2_ind_tc_check`) and Stage 3 (`lk_v2_ind_tc_{check,
infer,ensure_sort}`). -/
theorem v2IndTcEng_exprWrap_any
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st envRaw stRaw lh ln : BitVec 64} {te errFb : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {as : List Ty} {tcFn : Sym} {mkArgs : BitVec 64 → Tup Val as}
    {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hFbNe : errFb ≠ 0#32)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td)
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1)
    (hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1)
    (hInner : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H1 →
      sfSafeEnvInv (H1, ext1) envRaw ed → sfSafeTcInv (H1, ext1) stRaw envRaw td1 →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H1, ext1) ed →
      td1.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H1 lctxN lh → P H1 td1 →
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td1
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro tcFn as [i64] (mkArgs tcRaw) m1
        (fun r m2 => ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData)
            (dyn' : SfTcDyn),
          LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
            (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
              ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          v2EnvRecArityOk (H2, ext2) ed ∧ td2.ngIdx.toNat ≤ 0xFFFFFFFF ∧
          P H2 td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1
            dyn'.d2 dyn'.dn) (bagAdd td2.bag Rbase))) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
               dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64
               134217728#64 ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
            sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
              dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64
              134217728#64 ⋆
            td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
          (r.1 ≠ 0#64 → ∀ (H3 : LkHeapMap),
            LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
              (bagAdd td2.bag Rbase)))) H2 H3 →
            v2IndTcPost st rt pool envRaw stRaw lh ln r.1 0#32 H H3 ext
              (AllocMap.erase ext2 tcRaw) ed td2 lctxN rest F m2 → False → False) ∧
          (∀ (rOut : BitVec 64) (teOut : BitVec 32) (H3 : LkHeapMap) (m3 : Mem 64),
            v2IndTcPost st rt pool envRaw stRaw lh ln rOut teOut H H3 ext
              (AllocMap.erase ext2 tcRaw) ed td2 lctxN rest F m3 →
            P H3 td2 →
            (rOut = 0#64 → teOut ≠ 0#32) →
            (rOut ≠ 0#64 → rOut = r.1 ∧ teOut = 0#32 ∧
              LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
                (bagAdd td2.bag Rbase)))) H2 H3) →
            Q (rOut, ()) m3))
        (fun _ _ _ _ => False))
    (hOomQ : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN rest F m1 →
      P H1 td1 → Q (0#64, ()) m1) :
    v2IndTcExprWrapSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tcFn mkArgs errFb st Q
      m := by
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1; have hDec := hAf.2.2.2
  dsimp only [v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  have hLctx0 := hPre0.2.2.2.2.2.2.2.1
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := P) hAlloc hPre0 hReady hPcl
    (fun _ _ _ hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun H1 td1 m1 hPost1 hP1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 _ hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    exact hOomQ H1 td1 m2 (s1_post_setErr hPost1 (by fperm hm2)) hP1
  · dsimp only; rw [ite_eq_right htcNe]
    refine ⟨_, hInner tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1
      hVer1 hAr1 hNg1 hLc1 hP1 hInv1 hSplit1 hm1,
      fun r m2 ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2, hP2, hInv2, hFr2,
        hm2, _, hQ2⟩ => ?_⟩
    rcases r with ⟨rVal, ⟨⟩⟩; dsimp only at hInv2 hQ2 ⊢
    refine ⟨dyn'.err, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := P) hFree htcNe hcap120 htcFit hextNone rfl
      hle01 hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hP2
      (fun H3 hLc2 hWf3 hle23 hPx => hPmono (R1 := bagAdd (v2BagOfOptPtr rVal) rest)
        hTc2 hLc2 hWf3 hle23 hPx)
      hInv2 hFr2 hm2 (fun H3 m3 hle23 hPost3 hP3 => ?_), fun _ _ h => h⟩
    refine s1_exprTail_any (P := fun Hx => P Hx td2) hErrMap hDec hFbNe hPost3 hP3
      (fun H4 hWf4 hle34 hPx =>
        hPmono (R1 := rest) hPost3.2.2.1 hPost3.2.2.2.2.2.1 hWf4 hle34 hPx)
      fun rOut teOut H4 m4 hPost4 hP4 h0 hne =>
        hQ2 rOut teOut H4 m4 hPost4 hP4 h0 fun hr => by
          obtain ⟨h1, rfl, h2⟩ := hne hr; exact ⟨h1, h2, hle23⟩

/-! ## 3. Stage-1 Cache-Ready Precondition & `0`-TC-Hyp Compiled `lk_v2_ind_tc_check` -/

/-- Version-aware Stage-1 19-rule `CastB` cache-soundness precondition on `td` for
`v2Obs_okInd1 lps`. Unconditionally implied by `v2TdClearedOrStale` (empty caches or stale
`envVer`), and strictly preserved across compiled `lk_v2_ind_tc_check`! -/
@[expose] def v2IndTcEngS1CacheReady (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (envRaw : BitVec 64) (ed : LkDecodeEnvData) (H : LkHeapMap)
    (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
  ∃ tdPfxNm : LkName, LiveNameIn H td.ngPfx tdPfxNm ∧
    ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      v2ModeVTcCachesValidB budSub env lkenv lps (fun i => us.getD i 0) tdPfxNm H td

theorem v2IndTcEng_s1CacheReady_of_clearedOrStale {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {envRaw stRaw : BitVec 64} {ed : LkDecodeEnvData}
    {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    (henvNe : envRaw ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (h : v2TdClearedOrStale envRaw ed td) :
    v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H td := by
  let us1 := List.replicate lps.length 1
  have h1 := v2TdClearedOrStale_to_cacheSoundB (bud := budSub) (env := env) (lkenv := lkenv)
    (lps := lps) (v := fun i => us1.getD i 0) henvNe hTc h
  rcases h1 with hNe | ⟨pfxNm, hPfx, hVal⟩
  · exact Or.inl hNe
  · refine Or.inr ⟨pfxNm, hPfx, fun us _ hOk => ?_⟩
    have hEq : us = us1 := hOk; subst hEq; exact hVal

/-- **0-TC-Hyp Compiled Stage-1 `lk_v2_ind_tc_check` (`v2IndTcEng_s1_tcCheck_of_engine`):**
discharges compiled `lk_v2_ind_tc_check(st, origTy, lparams)` inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY `tcBound8Expr` expression directly
from MR 207 Part 2's compiled C0 `lkSfTcEngineSccMod` (`v2Rank_lkCheck` at Plain `hooks = 0#64`),
with **ZERO TC hypotheses**, preserving BOTH `v2IndTcEngS1CacheReady` AND
`td'.ngPfx ≠ lkKernelFreshName`! -/
theorem v2IndTcEng_s1_tcCheck_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {origTyE : LkExpr}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hOrigL : LiveExprIn H origTy origTyE) (hOrigB8 : tcBound8Expr origTyE = true)
    (hOrigLc : lkExprLC origTyE)
    (hOrigR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) origTyE)
    (hNgNe : ∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hCache : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H td) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
            [] rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' chk rE) ∧
            (∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName) ∧
            v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H' td' ∧
            ∃ origTyV : VExpr,
              TrExprS env lkenv lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False)
                  lps.length v [] origTyV ty0)) m := by
  let us1 : List Nat := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]
    by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hChkSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    ∃ tdPfxNm : LkName, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧ tdPfxNm ≠ lkKernelFreshName ∧
      v2ModeVTcCachesValidB budSub env lkenv lps v1 tdPfxNm Hx tdx
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨pfx0, _, hPfx0⟩ := hPre.2.2.2.2.1.2.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx pfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEmp : v2ModeVTcCachesValidB budSub env lkenv lps v1 pfx0 H1 td1 :=
      v2TcSemCachesValidB_of_empty
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc1 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc2 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc3 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc4 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs1 s hs)
    exact ⟨pfx0, hPfx1, hNgNe pfx0 hPfx0, hEmp⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 [] 1#64 → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr 1#64) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨pfx, hPfx, hNe, hVal⟩
    have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hleTd (heapClosed_reach H1 _)
        (TwoZoneReach.root (by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨pfx, hPfx2, hNe, v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hVal⟩
  have hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td :=
    hCache.imp_right fun ⟨pfx, hPfx, hAll⟩ => ⟨pfx, hPfx, hNgNe pfx hPfx, hAll us1 hUs1L hUs1Ok⟩
  refine ⟨_, hChkSound (st, origTy, lparams, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcCheckSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hrtNe : rt ≠ 0#64 := hPre.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre hReady hPcl (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨tdPfxNm, hPfx1, hPfxNe1, hVal1⟩ := hP1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenv := by
    have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
        bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv0
      (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenv :=
    UnivV2IndObsFieldBridgeBase.v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr 1#64) rest)
      hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, hLpsSub, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budSub) (env := env) (lkenv := lkenv) (lps := lps) (v := v1)
      (pfx0 := tdPfxNm) (pfxNm := tdPfxNm) (ng0 := td1.ngIdx.toNat) (fvSt := SfFVarStore.empty)
      (Δ := .empty) hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1
      hSplit1 hAl1 hSlot1 hMeta hPfx1 rfl (fun _ h => h)
      (fun _ _ h => by cases h) trivial .nil rfl sfCtxCompatCastB_empty hVal1 rfl hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := tdPfxNm) (ng0 := td1.ngIdx.toNat)
  have hOrig1 : LiveExprIn H1 origTy origTyE :=
    liveExprIn_mono_on hle01 (heapClosed_reach H _) hOrigR hOrigL
  have hOrigR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))
      origTy :=
    UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) origTy hOrigR
  have hLps1 : LiveLpsIn H1 lparams lps :=
    liveLpsIn_mono_on hle01 (heapClosed_reach H _) hLpsR hLpsL
  have hLpsR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))
      lparams :=
    UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) lparams hLpsR
  have hFn : lk_tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [TypeChecker.EngineWpCore2.lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNotPre : "lk_tc_check" ∉ UnivV2SimpleIndSoundTop.sfV2IndPreFns.map Fn.name := by decide
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_check hFn rfl rfl rfl hNotPre ?_
  have hNf : lkExprNoFVar origTyE = true := s1_tcBound8_noFVar hOrigB8
  have hNo : tcNoLitProjMData origTyE = true := tc_bound8Expr_noLitProjMData hOrigB8
  have hS6 := v2Sort6Bound_of_tcBound8 (lps := lps) hv3 hOrigB8
  have hOrigRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) origTy :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) origTy (hReachSub origTy hOrigR1)
  have hChkRec := v2Rank_lkCheck (ro := RoState.empty) (Ψ := sfBotCodeSpec)
    (cfg := v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) H1 mEnv0 htc8 hrtNe henvNe
      hEnv.2.2.2.2.2.2.2.2.2.2.1)
    (rawBase := rawBase) (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    (bud := budSub) (env := env) (lps := lps) (v := v1) (pfx0 := tdPfxNm) (ng0 := td1.ngIdx.toNat)
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1
    ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    ⟨sfCtxCompatCastB_empty, fun _ _ _ _ h => by cases h⟩
    hS6 (hExprSub origTy origTyE hOrig1 hOrigR1) hOrigRc
    (hLpsSub lparams lps hLps1 hLpsR1) (hReachSub lparams hLpsR1) hOrigLc hNo
    (hLvlB us1 hUs1L hUs1Ok) (fun id hid => False.elim (v2LkExprHasFVar_noFVar_false hNf hid))
    (Q := fun r m2 => ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData)
        (dyn' : SfTcDyn),
      LkDecodePreservesReach (H1, AllocMap.insert ext tcRaw tcCap) (H2, ext2)
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F mF → q ∈ mF) ∧
      v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) ∧
      sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
      v2EnvRecArityOk (H2, ext2) ed ∧ td2.ngIdx.toNat ≤ 0xFFFFFFFF ∧ P H2 td2 ∧
      v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1
        dyn'.d2 dyn'.dn) (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))))) ∧
      LkExtFramed ext2
        (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
           dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
        sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
          dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
        td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) m2 ∧
      (r.1 ≠ 0#64 → ∀ (H3 : LkHeapMap),
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))))) H2 H3 →
        v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 r.1 0#32 H H3 ext
          (AllocMap.erase ext2 tcRaw) ed td2 [] rest F m2 → False → False) ∧
      (∀ (rOut : BitVec 64) (teOut : BitVec 32) (H3 : LkHeapMap) (m3 : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 rOut teOut H H3 ext
          (AllocMap.erase ext2 tcRaw) ed td2 [] rest F m3 →
        P H3 td2 →
        (rOut = 0#64 → teOut ≠ 0#32) →
        (rOut ≠ 0#64 → rOut = r.1 ∧ teOut = 0#32 ∧
          LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
            (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))))) H2 H3) →
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 rOut tmpErr' H H' ext ext' ed td'
            [] rest F m3 ∧
          (rOut = 0#64 → tmpErr' ≠ 0#32) ∧
          (rOut ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' rOut rE) ∧
            (∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName) ∧
            v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H' td' ∧
            ∃ origTyV : VExpr,
              TrExprS env lkenv lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False)
                  lps.length v [] origTyV ty0)))
    (fun r fvSt' dyn' H' m2 _ _ hSem2 hOk => ?_)
  · exact hChkRec
  obtain ⟨H2, ext2, td2, pfxNm', _, hPres12, hSplit2, hEnv2, hTc2, hVer2, hAr2, hNg2, hPfx2,
    hImpNg2, _, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hPfxNe2 : pfxNm' ≠ lkKernelFreshName := s1_ngPfx_ne_fresh_of_imp hPfxNe1 hImpNg2
  have hVal2 : v2ModeVTcCachesValidB budSub env lkenv lps v1 pfxNm' H2 td2 :=
    v2TcSemCachesValidB_reset_fvars hCaches2
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨pfxNm', hPfx2, hPfxNe2, hVal2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨tyE, htyH', hRel⟩ := hOk hrNe
  have hty2 : LiveExprIn H2 rOut tyE := hExpr2 rOut tyE htyH'
  have hty3 : LiveExprIn H3 rOut tyE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      hty2
  obtain ⟨pfx3, hPfx3, hPfxNe3, hVal3⟩ := hP3
  have hNg3 : ∀ tdPfxNm', LiveNameIn H3 td2.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName :=
    fun nm hnm => (liveNameIn_func hPost3.2.2.2.2.2.2.1.1.1 hnm hPfx3) ▸ hPfxNe3
  have hCache3 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H3 td2 :=
    Or.inr ⟨pfx3, hPfx3, fun us _ hOkUs => by
      have hEq : us = us1 := hOkUs; subst hEq; exact hVal3⟩
  obtain ⟨_, hTrEEx, _, hOpen⟩ := hRel.2.2.2.2.2.1 rfl
  obtain ⟨origTyV, hTrS, _⟩ := hTrEEx hNf
  obtain ⟨_, tyV, _, _, _, _, _, hHasTy, _⟩ :=
    hOpen .empty origTyV .nil (fun hf => by rw [hNf] at hf; cases hf) hTrS
  exact ⟨rfl, ⟨tyE, hty3⟩, hNg3, hCache3, origTyV, hTrS, fun us _ hOkUs => by
    have hEq : us = us1 := hOkUs; subst hEq; exact ⟨tyV, hHasTy⟩⟩

/-- Cache-ready Stage-1 TC-check package (identical to `v2IndSemS1CheckOnly` except adding the
mathematically necessary `v2IndTcEngS1CacheReady` precondition on `td`, documented by
`v2IndTcEng_gap1_poisoned_c0_obstruction`!). -/
@[expose] def v2IndTcEngS1CheckReady (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt pool : BitVec 64) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (declV : LkDecl) : Prop :=
  ∀ (lps' : List LkName) (lkIt : LkInductiveType),
    (∃ np', declV = .inductDecl lps' np' [lkIt] false) →
    (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt.type) ∧
    ∀ {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m →
      V2IndObsEnvTableAligned m ed lkenv →
      v2ObsEnvSlotsMatch H ed lkenv → v2ObsEnvMetaMatch ed lkenv →
      v2ObsEnvNoLet lkenv →
      LiveExprIn H origTy lkIt.type → v2ObsIsPiSort lkIt.type = true →
      v2ObsExprNoLet lkIt.type = true → v2ObsExprNoLit lkIt.type = true →
      lkExprLC lkIt.type → lkIt.type.structHasFVar = false →
      lkIt.type.structHasExprMVar = false → lkIt.type.structHasLevelMVar = false →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy →
      LiveLpsIn H lparams lps' →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams →
      (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) →
      v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed H td →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
        (fun chk m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
              [] rest F m' ∧
            (chk = 0#64 → tmpErr' ≠ 0#32) ∧
            (chk ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' chk rE) ∧
              (∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName) ∧
              v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed H' td' ∧
              ∃ origTyV : VExpr,
                TrExprS env lkenv lps' .empty lkIt.type origTyV ∧
                ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
                  let v := fun i => us.getD i 0
                  ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False)
                    lps'.length v [] origTyV ty0)) m

/-- **0-TC-Hyp Discharge of `v2IndTcEngS1CheckReady` (`v2IndTcEng_s1CheckReady_discharged`):**
discharges `v2IndTcEngS1CheckReady` for ANY `tcBound8Expr` inductive declaration directly from
compiled `lkSfTcEngineSccMod` (`0` TC hypotheses!). -/
theorem v2IndTcEng_s1CheckReady_discharged
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hB8 : tcBound8Expr lkIt.type = true)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) :
    v2IndTcEngS1CheckReady L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv
      (.inductDecl lps np [lkIt] false) := by
  intro lps' lkIt' ⟨np', hDecl⟩
  injection hDecl with h1 _ h3 _; subst h1
  have hItEq : lkIt' = lkIt := by cases h3; rfl
  subst hItEq
  refine ⟨hLvlB, fun hPre hAl hSlot hMeta _ hOrigL _ _ _ hOrigLc _ _ _ hOrigR hLpsL hLpsR hNgNe
      hCache =>
    v2IndTcEng_s1_tcCheck_of_engine deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv hPre
      hAl hSlot hMeta hOrigL hB8 hOrigLc hOrigR hLpsL hLpsR hLvlB hNgNe hCache⟩

/-- `V2IndObsWireSt0` equipped with the mathematically necessary `v2IndTcEngS1CacheReady`
precondition on `td` at `m0`. -/
@[expose] def v2IndTcEngWireSt0Ready (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m0 : Mem 64) : Prop :=
  V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0 ∧
  ∀ (envRaw stRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (R1 R2 R3 : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 4912#64) stRaw ⋆ R1) m0 →
    LkLiveHeapInv rt H m0 → sfSafeEnvInv (H, ext) envRaw ed →
    sfSafeTcInv (H, ext) stRaw envRaw td →
    (ed.mem (H, ext) envRaw ⋆ R2) m0 →
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m0 →
    v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H td

/-! ## 4. Machine-Verified Gap-1 Obstruction Certificate (`0` Hyps!) -/

/-- **Gap-1 Obstruction Certificate (`v2IndTcEng_gap1_poisoned_c0_obstruction`, `0` hyps!):**
`∀ _ : ConstBogus, Prop` satisfies EVERY syntactic, bound, and level precondition of frozen
`v2IndSemS1CheckOnly` in `(VBudget.empty, Spec.VEnv.empty, {})`, yet has **NO `HasTypeCastB`
derivation** in `Spec.VEnv.empty`! Hence a poisoned `td.c0` cache hit makes unconstrained
`v2IndSemS1CheckOnly` provably unprovable on compiled `lk_v2_ind_tc_check`, establishing the
exact mathematical necessity of `v2IndTcEngS1CacheReady` on `td`! -/
theorem v2IndTcEng_gap1_poisoned_c0_obstruction :
    let eBogus : LkExpr :=
      .forallE (.str .anonymous [120]) (.const (.num .anonymous 999) []) (.sort .zero) .default
    v2ObsIsPiSort eBogus = true ∧
    v2ObsExprNoLet eBogus = true ∧
    v2ObsExprNoLit eBogus = true ∧
    tcBound8Expr eBogus = true ∧
    lkExprLC eBogus ∧
    eBogus.structHasFVar = false ∧
    eBogus.structHasExprMVar = false ∧
    eBogus.structHasLevelMVar = false ∧
    LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => 0) eBogus ∧
    ∀ (eV ty0 : VExpr),
      TrExprS Spec.VEnv.empty ({} : LkEnv) [] .empty eBogus eV →
      HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] eV ty0 → False := by
  intro eBogus
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [eBogus, tcBound8Expr]
    have hNe : ∀ p s, (LkName.num .anonymous 999 == LkName.str p s) = false :=
      fun _ _ => beq_eq_false_iff_ne.mpr fun h => by cases h
    simp only [UnivV2TcTriadCloseInv.tcQuotConstArityOk, lkStrName1, lkStrName2, hNe,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true, List.all_nil,
      UnivV2TcTriadCloseInv.tcEvalLevel3]
    decide
  · refine ⟨fun us' _ hne => absurd rfl hne, fun u' hu' => ?_⟩
    simp [lkLevelToVLevel] at hu'; subst hu'; decide
  · intro eV ty0 hTr hTy
    dsimp only [eBogus] at hTr
    cases hTr with
    | forallE hDom hBod =>
      cases hDom with
      | const hUs =>
        have hUses : EnvUsesOnlyDeclared Spec.VEnv.empty :=
          ⟨fun _ _ hc => by simp [Spec.VEnv.empty] at hc, fun _ hd => False.elim hd⟩
        have hDecl := UnivV2Tc4DischargeMeta.hasTypeCastB_usesOnlyDeclared hUses
          (fun _ h => by cases h) hTy
        simp [VExpr.hasConst, Spec.VEnv.empty] at hDecl

end

#assert_std3 v2IndTcEng_cachesValidB_monoOn
#assert_std3 v2IndTcEng_exprWrap_any
#assert_std3 v2IndTcEngS1CacheReady
#assert_std3 v2IndTcEng_s1CacheReady_of_clearedOrStale
#assert_std3 v2IndTcEng_s1_tcCheck_of_engine
#assert_std3 v2IndTcEngS1CheckReady
#assert_std3 v2IndTcEng_s1CheckReady_discharged
#assert_std3 v2IndTcEngWireSt0Ready
#assert_std3 v2IndTcEng_gap1_poisoned_c0_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1
