/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPlan
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Whnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DeltaMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 1b: ALL 5 Compiled Stage-3 TC Wrappers
  (`SingleFile/UnivV2IndObsFull0TcWrappers`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges ALL 5 compiled Stage-3 TypeChecker wrappers inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO TC hypotheses**, anchored to
the deterministic pre-seeded Stage-3 plan store `plan : SfFVarStore` (`v2IndFull0TcS3CacheReady`):
1. `v2IndFull0Tc_s3_tcCheck_of_engine` (arbitrary open `Δpar` + non-empty `lctxN`!),
2. `v2IndFull0Tc_s3_tcIsDefEq_of_engine`,
3. `v2IndFull0Tc_s3_tcInfer_of_engine` (exact `rV` via `v2_sort6_hasTypeCastB_wellSorted` +
   `v2Tc4_vExprLevelEquiv_isDefEqCastB`!),
4. `v2IndFull0Tc_s3_tcEnsureSort_of_engine` (takes `TrExprCastB` directly, `0` `NoLet` needed!),
5. `v2IndFull0Tc_s3_tcWhnf_of_engine` (compiled `v2Rank_lkWhnf` rank 3!).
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
    throwError "SingleFile.UnivV2IndObsFull0TcWrappers leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcWrappers

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.Whnf TypeChecker.DefEq TypeChecker.Infer TypeChecker.Engine
open TypeChecker.EngineWpState
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecMod_mem_core)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcWhnfDeepWpBase (rcSupp rcFull)
open UnivTcTotalTermBase (LiveLctxChainMemSafe RcReachMs)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivV2SimpleIndSoundBase (v2Call1 v2EnvSub_refl)
open UnivV2SimpleIndSoundHelpers (v2IndTcCheckSpec v2IndTcInferSpec v2IndTcEnsureSortSpec
  v2IndTcWhnfSpec v2IndTcIsDefEqSpec lk_v2_ind_tc_is_def_eq_wp)
open UnivV2SimpleIndSoundTop (sfV2IndPreFns sfV2IndPreEnv)
open UnivV2SimpleIndSafeState (v2BagOfOptPtr)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost v2IndTcSliceMem v2IndTcOuterMem
  v2ExtFramed_of_split)
open UnivV2IndObsBase (V2IndObsEnvTableAligned sfV2IndCanonPreEnv)
open UnivV2IndObsStage1 (v2Obs_extSplit_dom_eq v2Obs_envTableAligned_of_leOn)
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_sound_preFns)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet v2Obs_canon_has_allocTc_all5Clean
  v2Obs_fb_allocTc_all5Clean_step_gen v2Obs_fb_freeTc_post_step_gen)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_cell32_dom_eq)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_lctxAllFvarPfx_mono
  v2ObsWire_lkKernelFreshName_ne_num)
open UnivV2TcTriadCloseInv (tcBound8Expr lkExprNoFVar)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData tc_bound8Expr_noLitProjMData vExprLevelEquiv_symm)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound v2Sort7Type v2Sort7OrBareSort
  v2Sort6Bound_of_tcBound8 v2Sort7OrBareSort_of_sort6 v2LkExprHasFVar_noFVar_false)
open UnivV2Tc4Part2DeltaMeta (v2Tc4_vExprLevelEquiv_isDefEqCastB)
open UnivV2Tc4Part2InferLamMeta (v2_sort6_hasTypeCastB_wellSorted)
open UnivV2Tc4Part2Core (v2DefEqSortOk v2DefEqPre v2CtxCompatCastB_of_callStep)
open UnivV2Tc4Part2Infer1 (v2Rank_lkCheck v2Rank_lkIsDefEq v2Rank_lkInfer v2Rank_lkEnsureSort)
open UnivV2Tc4Part2Whnf (v2Rank_lkWhnf)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngBridge
open UnivV2IndObsTcEngEnv (v2IndTcEng_trExprS_to_trExprCastB_noLet)
open UnivV2IndObsTcEngStage1 (v2IndTcEng_exprWrap_any)
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  UnivV2Tc4Part2Meta.v2TcSemInvB UnivV2Tc4Part2Core.v2SemCutAt
  TypeChecker.EngineWpFullRec.lkTcFullRecEnv
  lkSfRtLiveMod lkSfAccHookMod lkTcFullRecMod


private theorem pl_tcBound8_noFVar :
    ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, pl_tcBound8_noFVar h.1, pl_tcBound8_noFVar h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, pl_tcBound8_noFVar h.1, pl_tcBound8_noFVar h.2]
  | .letE _ t v b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, pl_tcBound8_noFVar h.1.1, pl_tcBound8_noFVar h.1.2, pl_tcBound8_noFVar h.2]
  | .fvar _, h | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

private theorem pl_post_setErr {st rt pool envRaw stRaw lh ln r : BitVec 64} {te0 te1 : BitVec 32}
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

private theorem pl_canon_has_isDefEq (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_v2_ind_tc_is_def_eq" (v2IndTcIsDefEqSpec Γc) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  let p16 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort]
  let suf17 := [lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity,
    lk_v2_ind_is_rec_arg] ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p16 ++ lk_v2_ind_tc_is_def_eq :: suf17 := by
    dsimp only [sfV2IndPreFns, p16, suf17, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  dsimp only; intro xs mx Qx Xx hS
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv; rw [hSp]
  rw [foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)]
  have hEq1 : foldFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16)
      (lk_v2_ind_tc_is_def_eq :: suf17) =
      foldFnEnv ro sfBotCodeSpec
        (extendFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) lk_v2_ind_tc_is_def_eq)
        suf17 := rfl
  rw [hEq1]
  have hNotSuf : "lk_v2_ind_tc_is_def_eq" ∉ suf17.map Fn.name := by decide
  rw [foldFnEnv_eq_of_not_mem hNotSuf]
  dsimp only [extendFnEnv, lk_v2_ind_tc_is_def_eq]
  rw [ite_eq_left rfl]
  have hBack : ∀ f as bs xs' m' Q' X',
      f ∈ ["lk_sf_v2_alloc_tc", "lk_tc_is_def_eq", "lk_sf_v2_free_tc",
           "lk_sf_v2_tc_err_to_ad_err"] →
      Γc f as bs xs' m' Q' X' →
      foldFnEnv ro sfBotCodeSpec Γ2 p16 f as bs xs' m' Q' X' := by
    intro f as bs xs' m' Q' X' hf h'
    have hNotTail : f ∉ (lk_v2_ind_tc_is_def_eq :: suf17).map Fn.name := by
      rcases List.mem_cons.mp hf with rfl | hf1
      · decide
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · decide
        · rcases List.mem_cons.mp hf2 with rfl | hf3
          · decide
          · rcases List.mem_singleton.mp hf3 with rfl; decide
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv at h'
    rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)] at h'
    rw [foldFnEnv_eq_of_not_mem hNotTail] at h'; exact h'
  have hRestr : v2IndTcIsDefEqSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) xs mx Qx Xx := by
    rcases xs with ⟨st', t', s', ⟨⟩⟩
    dsimp only [v2IndTcIsDefEqSpec] at hS ⊢
    obtain ⟨v0, F0, hm0, h0⟩ := hS
    refine ⟨v0, F0, hm0, fun m0 hm0' => ?_⟩
    obtain ⟨e0, Fe0, hme0, Q1, hQ1, hk1⟩ := h0 m0 hm0'
    refine ⟨e0, Fe0, hme0, Q1, hBack _ _ _ _ _ _ _ (by simp) hQ1, fun tc m1 hq1 => ?_⟩
    rcases tc with ⟨tc, ⟨⟩⟩; dsimp only at hk1 ⊢
    have h1 := hk1 (tc, ()) m1 hq1
    by_cases htc0 : tc = 0#64
    · rw [ite_eq_left htc0] at h1 ⊢; exact h1
    · rw [ite_eq_right htc0] at h1 ⊢
      obtain ⟨Q2, hQ2, hk2⟩ := h1
      refine ⟨Q2, hBack _ _ _ _ _ _ _ (by simp) hQ2, fun r m2 hq2 => ?_⟩
      rcases r with ⟨r, ⟨⟩⟩; dsimp only at hk2 ⊢
      obtain ⟨te, Fte, hmte, Q3, hQ3, hk3⟩ := hk2 (r, ()) m2 hq2
      refine ⟨te, Fte, hmte, Q3, hBack _ _ _ _ _ _ _ (by simp) hQ3, fun u m3 hq3 => ?_⟩
      have h3 := hk3 u m3 hq3; dsimp only at h3 ⊢
      by_cases hBad : r = 2#32 ∨ te ≠ 0#32
      · rw [ite_eq_left hBad] at h3 ⊢
        by_cases hte : te ≠ 0#32
        · rw [ite_eq_left hte] at h3 ⊢
          obtain ⟨Q4, hQ4, hk4⟩ := h3
          exact ⟨Q4, hBack _ _ _ _ _ _ _ (by simp) hQ4, hk4⟩
        · rw [ite_eq_right hte] at h3 ⊢; exact h3
      · rw [ite_eq_right hBad] at h3 ⊢; exact h3
  exact ⟨rfl, rfl, func_wp_to_wpRoInd
    (lk_v2_ind_tc_is_def_eq_wp (v2EnvSub_refl _) xs mx Qx _ hRestr)⟩

private theorem pl_mkRdyOut {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv}
    {lkenvTmp : LkEnv} {lps : List LkName} {H : LkHeapMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hPfxAll : UnivV2IndObsWireBase.v2ObsLctxAllFvarPfx lkKernelFreshName H lctxN)
    (hP : (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat) ∧
      v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H td) :
    v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw ed lctxN
      td :=
  ⟨⟨v2ObsWire_lkKernelFreshName_ne_num, hPfxAll,
    let ⟨nm, hnm, hng⟩ := hP.1; ⟨nm, hnm, hng.1⟩⟩, hP.1, Or.inr hP.2⟩

private theorem pl_trExprS_levelWF {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hNoStruct : v2Obs_noStructProj lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      (∀ entry ∈ Δ.entries,
        match entry.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      TrExprS env lkenv lps Δ e e' → e'.LevelWF lps.length := by
  have hLift : ∀ (a : VExpr) (d c : Nat),
      a.LevelWF lps.length → (a.liftN d c).LevelWF lps.length := by
    intro a; induction a with
    | bvar _ => intro _ _ _; unfold VExpr.liftN; split <;> trivial
    | sort _ => intro _ _ h; exact h
    | const _ _ => intro _ _ h; exact h
    | app _ _ ih1 ih2 => intro d c ⟨h1, h2⟩; exact ⟨ih1 d c h1, ih2 d c h2⟩
    | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro d c ⟨h1, h2⟩; exact ⟨ih1 d c h1, ih2 d (c + 1) h2⟩
  intro Δ e e' hLam h; induction h with
  | @bvar Δ0 i e0 hlu =>
    have go : ∀ {es : List (Option LkName × VLocalDecl)} {j : Nat} {x : VExpr},
        (∀ entry ∈ es,
          match entry.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
        vLCtxLookupBVar es j = some x → x.LevelWF lps.length := by
      intro es; induction es with
      | nil => intro _ _ _ h; simp [vLCtxLookupBVar] at h
      | cons hd tl ih =>
        intro j x hL hlu'; rcases hd with ⟨_, ld⟩
        have h0 := hL _ List.mem_cons_self
        cases ld with
        | vlam _ =>
          cases j with
          | zero => cases hlu'; trivial
          | succ j' =>
            simp only [vLCtxLookupBVar] at hlu'
            cases h1 : vLCtxLookupBVar tl j' with
            | none => rw [h1] at hlu'; cases hlu'
            | some w =>
              rw [h1] at hlu'; cases hlu'
              exact hLift w 1 0 (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h1)
        | vlet _ val =>
          cases j with
          | zero => cases hlu'; exact h0
          | succ j' =>
            simp only [vLCtxLookupBVar] at hlu'
            cases h1 : vLCtxLookupBVar tl j' with
            | none => rw [h1] at hlu'; cases hlu'
            | some w =>
              rw [h1] at hlu'; cases hlu'
              exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h1
    exact go hLam hlu
  | @fvar Δ0 fid e0 hlu =>
    have go : ∀ {es : List (Option LkName × VLocalDecl)} {x : VExpr},
        (∀ entry ∈ es,
          match entry.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
        vLCtxLookupFVar es fid = some x → x.LevelWF lps.length := by
      intro es; induction es with
      | nil => intro _ _ h; simp [vLCtxLookupFVar] at h
      | cons hd tl ih =>
        intro x hL hlu'; rcases hd with ⟨nm?, ld⟩
        have h0 := hL _ List.mem_cons_self
        cases ld with
        | vlam _ =>
          cases nm? with
          | none =>
            simp only [vLCtxLookupFVar] at hlu'
            cases h1 : vLCtxLookupFVar tl fid with
            | none => rw [h1] at hlu'; cases hlu'
            | some w =>
              rw [h1] at hlu'; cases hlu'
              exact hLift w 1 0 (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h1)
          | some g =>
            simp only [vLCtxLookupFVar] at hlu'
            split at hlu'
            · cases hlu'; trivial
            · cases h1 : vLCtxLookupFVar tl fid with
              | none => rw [h1] at hlu'; cases hlu'
              | some w =>
                rw [h1] at hlu'; cases hlu'
                exact hLift w 1 0 (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h1)
        | vlet _ val =>
          cases nm? with
          | none =>
            simp only [vLCtxLookupFVar] at hlu'
            exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hlu'
          | some g =>
            simp only [vLCtxLookupFVar] at hlu'
            split at hlu'
            · cases hlu'; exact h0
            · exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hlu'
    exact go hLam hlu
  | sort hu => exact lkLevelToVLevel_wf hu
  | const hus => exact (lkLevelsToVLevels_wf hus).2
  | lit =>
    have hNat : ∀ n, (trNatLit n).LevelWF lps.length := by
      intro n; induction n with
      | zero => exact fun _ h => by cases h
      | succ _ ih => exact ⟨(fun _ h => by cases h), ih⟩
    rename_i l; cases l with
    | natVal n => exact hNat n
    | strVal bs =>
      have hfold : ∀ cps : List Nat,
          (cps.foldr (fun cp acc => VExpr.app (VExpr.app (VExpr.app (.const vNameListCons [.zero])
            (.const vNameChar [])) (VExpr.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
            (VExpr.app (.const vNameListNil [.zero]) (.const vNameChar []))).LevelWF
              lps.length := by
        intro cps; induction cps with
        | nil =>
          exact ⟨(fun l hl => by simp at hl; subst hl; trivial), (fun _ h => by cases h)⟩
        | cons cp tl ih =>
          exact ⟨⟨⟨(fun l hl => by simp at hl; subst hl; trivial), (fun _ h => by cases h)⟩,
            ⟨(fun _ h => by cases h), hNat cp⟩⟩, ih⟩
      exact ⟨(fun _ h => by cases h), hfold _⟩
  | app _ _ ihf iha => exact ⟨ihf hLam, iha hLam⟩
  | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
    exact ⟨ihd hLam, ihb fun z hz => by
      rcases List.mem_cons.mp hz with rfl | htl; exact trivial; exact hLam z htl⟩
  | letE _ _ _ _ _ _ ihv ihb =>
    exact ihb fun z hz => by
      rcases List.mem_cons.mp hz with rfl | htl
      · exact ihv hLam
      · exact hLam z htl
  | mdata _ ih => exact ih hLam
  | proj _ _ hp => exact False.elim (UnivV2IndObsStage13SemProps.v2Obs_not_trProj_of_noStructProj
      hNoStruct hp)

private theorem pl_trExprS_hasFVar_lookup {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hNoStruct : v2Obs_noStructProj lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' →
      ∀ id, UnivV2Tc4Part2Meta.v2LkExprHasFVar id e → Δ.lookupFVar id ≠ none := by
  intro Δ e e' h; induction h with
  | bvar _ | sort _ | const _ | lit => intro _ hf; exact False.elim hf
  | fvar hlu => intro id hf; subst hf; rw [hlu]; simp
  | app _ _ ihf iha =>
    intro id hf; rcases hf with h1 | h2; exact ihf id h1; exact iha id h2
  | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
    intro id hf; rcases hf with h1 | h2
    · exact ihd id h1
    · have h' := ihb id h2
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at h'
      cases hlu : vLCtxLookupFVar _ id with
      | none => rw [hlu] at h'; simp at h'
      | some _ => simp [VLCtx.lookupFVar, hlu]
  | letE _ _ _ _ _ iht ihv ihb =>
    intro id hf; rcases hf with h1 | h2 | h3
    · exact iht id h1
    · exact ihv id h2
    · have h' := ihb id h3
      simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at h'
      exact h'
  | mdata _ ih => exact ih
  | proj _ _ hp => exact False.elim (UnivV2IndObsStage13SemProps.v2Obs_not_trProj_of_noStructProj
      hNoStruct hp)

private theorem pl_lookupFVar_in_plan {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64} {Δ : VLCtx}
    {plan fvSt : SfFVarStore} {id : LkName}
    (hLeP : SfFVarStore.Le plan fvSt) (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hIn : Δ.lookupFVar id ≠ none) : fvSt id ≠ none := by
  have go : ∀ {es : List (Option LkName × VLocalDecl)},
      vLCtxLookupFVar es id ≠ none → ∃ pfx A tl, es = pfx ++ (some id, A) :: tl := by
    intro es; induction es with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      rcases hd with ⟨nm?, ld⟩
      cases nm? with
      | none =>
        cases ld with
        | vlam B =>
          intro h; simp only [vLCtxLookupFVar] at h
          have hne : vLCtxLookupFVar tl id ≠ none := fun h0 => by rw [h0] at h; exact h rfl
          obtain ⟨pfx, A, t, heq⟩ := ih hne; exact ⟨(none, .vlam B) :: pfx, A, t, by simp [heq]⟩
        | vlet B val =>
          intro h; obtain ⟨pfx, A, t, heq⟩ := ih h
          exact ⟨(none, .vlet B val) :: pfx, A, t, by simp [heq]⟩
      | some f =>
        by_cases hEq : f = id
        · subst hEq; intro _; exact ⟨[], ld, tl, rfl⟩
        · have hbf : (f == id) = false := beq_eq_false_iff_ne.mpr hEq
          cases ld with
          | vlam B =>
            intro h; simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
            have hne : vLCtxLookupFVar tl id ≠ none := fun h0 => by rw [h0] at h; exact h rfl
            obtain ⟨pfx, A, t, heq⟩ := ih hne
            exact ⟨(some f, .vlam B) :: pfx, A, t, by simp [heq]⟩
          | vlet B val =>
            intro h; simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨pfx, A, t, heq⟩ := ih h
            exact ⟨(some f, .vlet B val) :: pfx, A, t, by simp [heq]⟩
  obtain ⟨pfx, ld, tl, hEq⟩ := go hIn
  cases ld with
  | vlam A =>
    obtain ⟨tyE, hTy, _⟩ := hLctxOk.1.2.2.2.1 pfx id A tl hEq
    rw [hLeP id _ (hMatchP id tyE hTy)]; simp
  | vlet B val =>
    have hLam := hLctxOk.1.2.2.1 (some id, .vlet B val) (by rw [hEq]; simp)
    exact False.elim hLam

public section

/-- **Wrapper 1 (`0` TC hyps, arbitrary open `Δpar`!):**
compiled `lk_v2_ind_tc_check` on `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
preserving `v2IndFull0TcS3CacheReady plan` even when `lctxN` holds the `nparams` parameter fvars! -/
theorem v2IndFull0Tc_s3_tcCheck_of_engine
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
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx} {origTyE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (hOrigL : LiveExprIn H origTy origTyE)
    (hOrigB8 : tcBound8Expr origTyE = true)
    (hOrigR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams)
    (hOrigLc : lkExprLC origTyE)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps (fun i => us.getD i 0) origTyE) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td' ∧
            (∃ tyE, LiveExprIn H' r tyE) ∧
            ∃ origTyV, TrExprS envInd lkenvTmp lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                ∃ tyV, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length (fun i => us.getD i 0) [] origTyV tyV)) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hChkSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  refine ⟨_, hChkSound (st, origTy, lparams, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcCheckSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hLeP0, hFvWf0, hFv7_0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := pl_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 := pl_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy1 =>
    hMatchP id tyE (pl_lctxFvarTy_back hLctx0 hInv1.1.1 hLhR0 hle01 hTy1)
  obtain ⟨hMatches1, hCompat1, hCompatB1⟩ :=
    v2IndFull0Tc_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hLeP0 hMatchP1 hLctxOk1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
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
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, hLpsSub, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf0 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches0 hMatches1 hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have hOrig1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hOrigR hOrigL
  have hOrigR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) origTy hOrigR
  have hLps1 := liveLpsIn_mono_on hle01 (heapClosed_reach H _) hLpsR hLpsL
  have hLpsR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) lparams hLpsR
  have hFn : lk_tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_check hFn rfl rfl rfl (by decide) ?_
  have hNf := pl_tcBound8_noFVar hOrigB8
  have hNo := tc_bound8Expr_noLitProjMData hOrigB8
  have hS6 := v2Sort6Bound_of_tcBound8 (lps := lps) hv3 hOrigB8
  have hOrigRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) origTy :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) origTy (hReachSub origTy hOrigR1)
  refine v2Rank_lkCheck (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_0 hCompatB1 hS6
    (hExprSub origTy origTyE hOrig1 hOrigR1) hOrigRc
    (hLpsSub lparams lps hLps1 hLpsR1) (hReachSub lparams hLpsR1) hOrigLc hNo
    (hLvlB us1 hUs1L hUs1Ok) (fun id hid => False.elim (v2LkExprHasFVar_noFVar_false hNf hid))
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hLeP2 : SfFVarStore.Le plan fvSt' := fun id d hd => hStep.1 id d (hLeP0 id d hd)
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ _ (hLeP2 _ _ hPlanSent)).2
  have hTdOk2 : v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H2 td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    exact ⟨fvSt', hLeP2, hFvWf2, hFv7', hCaches2⟩
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨tyE, htyH', hRel⟩ := hOk hrNe
  have hty3 : LiveExprIn H3 rOut tyE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut tyE htyH')
  have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hLctxOk.2.2.2.1
  obtain ⟨_, hTrEEx, _, hOpen⟩ := hRel.2.2.2.2.2.1 rfl
  obtain ⟨origTyV, hTrS, _⟩ := hTrEEx hNf
  obtain ⟨_, tyV, _, _, _, _, _, hHasTy, _⟩ :=
    hOpen .empty origTyV .nil (fun hf => by rw [hNf] at hf; cases hf) hTrS
  exact ⟨rfl, pl_mkRdyOut hPfxAll3 hP3, ⟨tyE, hty3⟩, origTyV, hTrS, fun us _ hOkUs => by
    have hEq : us = us1 := hOkUs; subst hEq; exact ⟨tyV, hHasTy⟩⟩

/-- **Wrapper 2 (`0` TC hyps):**
compiled `lk_v2_ind_tc_is_def_eq` preserving `v2IndFull0TcS3CacheReady plan`! -/
theorem v2IndFull0Tc_s3_tcIsDefEq_of_engine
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
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx}
    {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (haL : LiveExprIn H a aE) (haNo : tcNoLitProjMData aE = true) (haNl : v2ObsExprNoLet aE = true)
    (haR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a)
    (haLc : lkExprLC aE) (haTr : TrExprS envInd lkenvTmp lps Δ aE aV)
    (hbL : LiveExprIn H b bE) (hbNo : tcNoLitProjMData bE = true) (hbNl : v2ObsExprNoLet bE = true)
    (hbR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b)
    (hbLc : lkExprLC bE) (hbTr : TrExprS envInd lkenvTmp lps Δ bE bV)
    (hSortOk : v2DefEqSortOk lps (fun i => (List.replicate lps.length 1).getD i 0) aE bE)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      ∃ u1 u2, u1.eval v ≤ 8 ∧ u2.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx aV (.sort u1) ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx bV (.sort u2)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
      [i32] (st, a, b, ()) m
      (fun r m' => ∃ te' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 1#32 → te' = 0#32 ∧
          v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
            ed lctxN td' ∧
          ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
            let v := fun i => us.getD i 0
            ∀ u1 u2,
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV (.sort u1) →
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx bV (.sort u2) →
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u1) ∧
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u2)))
      (fun _ _ _ _ => False) := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hSound := pl_canon_has_isDefEq L1Mod L2PlainMod semL2Plain ro
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  refine hSound (st, a, b, ()) m _ _ ?_
  dsimp only [v2IndTcIsDefEqSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) tmpErr 0#32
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
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := P) hAlloc hPre0
    (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
    (fun _ _ _ hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun H1 td1 m1 hPost1 _ => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 _ hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    exact ⟨15#32, H1, ext, td1, pl_post_setErr hPost1 (by fperm hm2), fun h => absurd h (by decide)⟩
  · dsimp only; rw [ite_eq_right htcNe]
    obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
    obtain ⟨fvSt0, hLeP0, hFvWf0, hFv7_0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
    have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd ed.bag rest)))) H H1 :=
      hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLhR0 := pl_lctx_lh_reach hLctx0
      (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q hq => by simp only [bagAdd]; omega)
    have hLctxOk1 := pl_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
    have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy1 =>
      hMatchP id tyE (pl_lctxFvarTy_back hLctx0 hInv1.1.1 hLhR0 hle01 hTy1)
    obtain ⟨hMatches1, hCompat1, hCompatB1⟩ :=
      v2IndFull0Tc_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hLeP0 hMatchP1 hLctxOk1
    have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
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
    have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
      v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
    obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
      hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
      hSem1⟩ :=
      v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
        (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
        (fvSt := fvSt0) (Δ := Δ)
        hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
        hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf0 hLctxOk1.1.2.1
        (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches0 hMatches1 hm1
    obtain ⟨hClean, hUnfoldB, hCut128⟩ :=
      v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
        (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
        (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
        (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
        (pfx0 := lkKernelFreshName) (ng0 := 0)
    have ha1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) haR haL
    have haR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) a haR
    have hb1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hbR hbL
    have hbR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) b hbR
    have haRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
        (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) a :=
      UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) a (hReachSub a haR1)
    have hbRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
        (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) b :=
      UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) b (hReachSub b hbR1)
    have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
      False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
    have haCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct
      haNl haTr
    have hbCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct
      hbNl hbTr
    obtain ⟨u1_0, u2_0, _, _, haTy0, hbTy0⟩ := hTyAll us1 hUs1L hUs1Ok
    have hPreEq : v2DefEqPre budInd envInd lkenvTmp lps v1 Δ aE bE :=
      Or.inr (Or.inl ⟨aV, bV, u1_0, u2_0, haTr, hbTr, haCb, hbCb, haTy0, hbTy0⟩)
    have hFn : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    refine ⟨_, v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2)
      (by decide) lk_tc_is_def_eq hFn rfl rfl rfl (by decide)
      (v2Rank_lkIsDefEq (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
        hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_0 hCompatB1 hSortOk
        (hExprSub a aE ha1 haR1) haRc (hExprSub b bE hb1 hbR1) hbRc
        haLc hbLc haNo hbNo hPreEq
        fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_),
      fun _ _ h => h⟩
    obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
      hImpNg2, hFvWf2, hCaches2, _, hInv2, hFr2, hm2⟩ :=
      v2IndTcEng_tcSem_exit (r_out := 0#64) hrtNe henvNe hstNe htcNe htc8
        hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1 hRawTc hRawRest hExtToRaw hAextSub hFToAext
        hdSlRest hmEF0 hmRest0 (by rw [ite_eq_left rfl]; exact hSem2)
    have hLeP2 : SfFVarStore.Le plan fvSt' := fun id d hd => hStep.1 id d (hLeP0 id d hd)
    have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
      v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ _ (hLeP2 _ _ hPlanSent)).2
    have hTdOk2 : v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H2 td2 := by
      intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
      exact ⟨fvSt', hLeP2, hFvWf2, hFv7', hCaches2⟩
    refine ⟨dyn'.err, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := P) (r := 0#64) hFree htcNe hcap120 htcFit
      hextNone rfl hle01 hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0
      ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩
      (fun H3 hLc2 hWf3 hle23 hPx => hPmono (R1 := bagAdd (v2BagOfOptPtr 0#64) rest)
        hTc2 hLc2 hWf3 hle23 hPx)
      hInv2 hFr2 hm2 (fun H3 m3 _ hPost3 hP3 => ?_), fun _ _ h => h⟩
    by_cases hBad : r = 2#32 ∨ dyn'.err ≠ 0#32
    · rw [ite_eq_left hBad]
      by_cases hte : dyn'.err ≠ 0#32
      · rw [ite_eq_left hte]
        refine ⟨fun a m4 => a.1 = lkSfTcErrToAdErr dyn'.err ∧ m4 = m3,
          hErrMap (dyn'.err, ()) m3 _ _ ⟨rfl, rfl⟩, ?_⟩
        rintro ⟨ae, ⟨⟩⟩ m4 ⟨rfl, hm4Eq⟩; cases hm4Eq
        have hm3 := hPost3.2.2.2.2.2.2.2.2.2
        refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3,
          fun m5 hm5 => ?_⟩
        exact ⟨lkSfTcErrToAdErr dyn'.err, H3, AllocMap.erase ext2 tcRaw, td2,
          pl_post_setErr hPost3 (by fperm hm5), fun h => absurd h (by decide)⟩
      · rw [ite_eq_right hte]
        have hm3 := hPost3.2.2.2.2.2.2.2.2.2
        refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3,
          fun m5 hm5 => ?_⟩
        exact ⟨13#32, H3, AllocMap.erase ext2 tcRaw, td2,
          pl_post_setErr hPost3 (by fperm hm5), fun h => absurd h (by decide)⟩
    · rw [ite_eq_right hBad]
      refine ⟨0#32, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, fun h1 => ?_⟩
      have hRes1 : r = 1#32 := by
        by_cases hr1 : r = 1#32
        · exact hr1
        · rw [ite_eq_right hr1] at h1; exact absurd h1 (by decide)
      have hRel := hOk hRes1
      have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
      have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hLctxOk.2.2.2.1
      refine ⟨rfl, pl_mkRdyOut hPfxAll3 hP3, fun us _ hOkUs u1 u2 hA1 hB2 => ?_⟩
      have hEq : us = us1 := hOkUs; subst hEq
      exact hRel.2 Δ aV bV (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
        haTr hbTr haCb hbCb (.sort u1) (.sort u2) hA1 hB2

/-- **Wrapper 3 (`0` TC hyps, exact `rV` via `v2Tc4_vExprLevelEquiv_isDefEqCastB`!):**
compiled `lk_v2_ind_tc_infer` preserving `v2IndFull0TcS3CacheReady plan` and returning exact `rV`
with `TrExprS`, `TrExprCastB`, `v2Sort7Type`, `HasTypeCastB eV rV`, and
`HasTypeCastB rV (.sort w)`! -/
theorem v2IndFull0Tc_s3_tcInfer_of_engine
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
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx}
    {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (heL : LiveExprIn H e eE) (heNo : tcNoLitProjMData eE = true) (heNl : v2ObsExprNoLet eE = true)
    (heS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (heLc : lkExprLC eE) (heTr : TrExprS envInd lkenvTmp lps Δ eE eV)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      ∃ T, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
        (fun i => us.getD i 0) Δ.toVCtx eV T) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td' ∧
            ∃ (tyE : LkExpr) (rV : VExpr),
              LiveExprIn H' r tyE ∧
              tcNoLitProjMData tyE = true ∧ lkExprLC tyE ∧
              v2Sort7Type lps (fun i => (List.replicate lps.length 1).getD i 0) tyE ∧
              TrExprS envInd lkenvTmp lps Δ tyE rV ∧
              TrExprCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
                (fun i => (List.replicate lps.length 1).getD i 0) Δ tyE rV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                  Δ.toVCtx eV rV ∧
                ∃ w : VLevel, w.eval v ≤ 8 ∧
                  HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps.length v
                    Δ.toVCtx rV (.sort w))) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hInfSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  refine ⟨_, hInfSound (st, e, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcInferSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hLeP0, hFvWf0, hFv7_0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := pl_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 := pl_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy1 =>
    hMatchP id tyE (pl_lctxFvarTy_back hLctx0 hInv1.1.1 hLhR0 hle01 hTy1)
  obtain ⟨hMatches1, hCompat1, hCompatB1⟩ :=
    v2IndFull0Tc_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hLeP0 hMatchP1 hLctxOk1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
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
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf0 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches0 hMatches1 hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have he1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR heL
  have heR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) e heR
  have heRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) e :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) e (hReachSub e heR1)
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have heCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct heNl heTr
  obtain ⟨T0, hTy0⟩ := hTyAll us1 hUs1L hUs1Ok
  have hFn : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_infer hFn rfl rfl rfl (by decide) ?_
  refine v2Rank_lkInfer (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_0 hCompatB1
    (v2Sort7OrBareSort_of_sort6 heS6)
    (hExprSub e eE he1 heR1) heRc heLc heNo (Or.inl ⟨eV, T0, heTr, heCb, hTy0⟩)
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hLeP2 : SfFVarStore.Le plan fvSt' := fun id d hd => hStep.1 id d (hLeP0 id d hd)
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ _ (hLeP2 _ _ hPlanSent)).2
  have hTdOk2 : v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H2 td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    exact ⟨fvSt', hLeP2, hFvWf2, hFv7', hCaches2⟩
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨tyE, htyH', hRel⟩ := hOk hrNe
  have hty3 : LiveExprIn H3 rOut tyE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut tyE htyH')
  have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
  obtain ⟨rV, r2, hTrR, hCbR, hEqvR, hHasR2, hSortR2⟩ :=
    hRel.2.2.2.2.2.2 rfl Δ eV T0 (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
      heTr heCb hTy0
  have hS7R : v2Sort7Type lps v1 tyE := hRel.2.2.1.2 heS6
  have hRwf : rV.LevelWF lps.length :=
    pl_trExprS_levelWF hNoStruct (fun z hz => by
      have hz' := hLctxOk1.1.2.2.1 z hz; cases h2 : z.2 <;> simp [h2] at hz' ⊢) hTrR
  have hExact : HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1
      Δ.toVCtx eV rV ∧
      ∃ w : VLevel, w.eval v1 ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1
          Δ.toVCtx rV (.sort w) := by
    have hInFv : ∀ id, UnivV2Tc4Part2Meta.v2LkExprHasFVar id eE → fvSt' id ≠ none := fun id hid =>
      pl_lookupFVar_in_plan hLeP2 hMatchP1 hLctxOk1
        (pl_trExprS_hasFVar_lookup hNoStruct heTr id hid)
    obtain ⟨w, hwLe, hR2Sort⟩ := v2_sort6_hasTypeCastB_wellSorted hEnv.2.2.2.2.1 hEnv.2.2.1
      hEnv.2.2.2.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hvPos (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok)
      hCompatB'.1 hInFv heLc heNo heS6 heTr hHasR2
    have hDef := v2Tc4_vExprLevelEquiv_isDefEqCastB hEnv.2.2.1 hEnv.2.2.2.2.1 hEnv.2.2.2.1
      (vExprLevelEquiv_symm hEqvR) hRwf hR2Sort
    exact ⟨.defeq hwLe hDef hHasR2, w, hwLe, .trans (.symm hDef) hDef⟩
  have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hLctxOk.2.2.2.1
  exact ⟨rfl, pl_mkRdyOut hPfxAll3 hP3, tyE, rV, hty3, hRel.1, hRel.2.1, hS7R, hTrR, hCbR,
    fun us _ hOkUs => by have hEq : us = us1 := hOkUs; subst hEq; exact hExact⟩

/-- **Wrapper 4 (`0` TC hyps, takes `TrExprCastB` directly — `0` `v2ObsExprNoLet` needed!):**
compiled `lk_v2_ind_tc_ensure_sort` preserving `v2IndFull0TcS3CacheReady plan`! -/
theorem v2IndFull0Tc_s3_tcEnsureSort_of_engine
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
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx}
    {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (hdL : LiveExprIn H dty dtyE) (hdNo : tcNoLitProjMData dtyE = true)
    (hdS7 : v2Sort7OrBareSort lps (fun i => (List.replicate lps.length 1).getD i 0) dtyE)
    (hdR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty)
    (hdLc : lkExprLC dtyE) (hdTr : TrExprS envInd lkenvTmp lps Δ dtyE dtyV)
    (hdCb : TrExprCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
      (fun i => (List.replicate lps.length 1).getD i 0) Δ dtyE dtyV)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx xV dtyV ∧
      ∃ w, w.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx dtyV (.sort w)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td' ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                uF.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx xV (.sort uF))) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hEsSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  refine ⟨_, hEsSound (st, dty, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcEnsureSortSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hLeP0, hFvWf0, hFv7_0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := pl_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 := pl_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy1 =>
    hMatchP id tyE (pl_lctxFvarTy_back hLctx0 hInv1.1.1 hLhR0 hle01 hTy1)
  obtain ⟨hMatches1, hCompat1, hCompatB1⟩ :=
    v2IndFull0Tc_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hLeP0 hMatchP1 hLctxOk1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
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
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf0 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches0 hMatches1 hm1
  obtain ⟨hClean, hUnfoldB, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have hd1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hdR hdL
  have hdR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) dty hdR
  have hdRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) dty :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) dty (hReachSub dty hdR1)
  obtain ⟨hXTy1, w, hwLe, hSortTy1⟩ := hTyAll us1 hUs1L hUs1Ok
  have hFn : lk_tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExtFr : ∀ {H0 R0 A0 m0}, v2IndTcEngExtInv A_ext0 (mSlack.union mRest0) H0 R0 A0 m0 →
      LkExtFramed A0 (Eq m0) := fun ⟨_, hA, hm0, hFr⟩ => by subst hA; subst hm0; exact hFr
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 5) (by decide)
    lk_tc_ensure_sort hFn rfl rfl rfl (by decide) ?_
  refine v2Rank_lkEnsureSort (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hEnv.2.2.2.2.1 hvPos hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv.2.2.2.2.2.2.2.2.2.1
    hClean (fun hHk => absurd rfl hHk) hUnfoldB (fun _ h => h) hExtFr
    hCut128 (Nat.le_refl 128) hSem1 hFv7_0 hCompatB1 hdS7
    (hExprSub dty dtyE hd1 hdR1) hdRc
    (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH (hExprSub dty dtyE hd1 hdR1)) (Or.inr hdRc)
    hdLc hdNo (fun _ => ⟨dtyV, .sort w, hdTr, hdCb, hSortTy1⟩)
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hLeP2 : SfFVarStore.Le plan fvSt' := fun id d hd => hStep.1 id d (hLeP0 id d hd)
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ _ (hLeP2 _ _ hPlanSent)).2
  have hTdOk2 : v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H2 td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    exact ⟨fvSt', hLeP2, hFvWf2, hFv7', hCaches2⟩
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨uE, huH', hRel⟩ := hOk hrNe
  have hu3 : LiveExprIn H3 rOut (.sort uE) :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut (.sort uE) huH')
  have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
  obtain ⟨r', hTrR, _, hDef⟩ :=
    hRel.2.2.2.2.2.2 Δ dtyV (.sort w) (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
      hdTr hdCb hSortTy1
  obtain ⟨uF, huF, rfl⟩ : ∃ uF, lkLevelToVLevel lps uE = some uF ∧ r' = .sort uF := by
    cases hTrR with | sort h => exact ⟨_, h, rfl⟩
  have huWf : uF.WF lps.length := lkLevelToVLevel_wf huF
  have huLe : uF.eval v1 ≤ 8 := by
    have h1 := hEnv.2.2.1.sort_inv (IsDefEqCastB.trans (IsDefEqCastB.symm hDef) hDef); omega
  have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hLctxOk.2.2.2.1
  exact ⟨rfl, pl_mkRdyOut hPfxAll3 hP3, uE, uF, hu3, huF, huWf, fun us _ hOkUs => by
    have hEq : us = us1 := hOkUs; subst hEq; exact ⟨huLe, .defeq hwLe hDef hXTy1⟩⟩

/-- **Wrapper 5 (`0` TC hyps — compiled `v2Rank_lkWhnf` rank 3!):**
compiled `lk_v2_ind_tc_whnf` preserving `v2IndFull0TcS3CacheReady plan` and returning `wE, wV`
with `IsDefEqCastB ... eV wV T`! -/
theorem v2IndFull0Tc_s3_tcWhnf_of_engine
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
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx}
    {eE : LkExpr} {eV T : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (heL : LiveExprIn H e eE) (heNo : tcNoLitProjMData eE = true) (heNl : v2ObsExprNoLet eE = true)
    (heS7 : v2Sort7OrBareSort lps (fun i => (List.replicate lps.length 1).getD i 0) eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (heLc : lkExprLC eE) (heTr : TrExprS envInd lkenvTmp lps Δ eE eV)
    (hTy : HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun i => (List.replicate lps.length 1).getD i 0) Δ.toVCtx eV T) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td' ∧
            ∃ (wE : LkExpr) (wV : VExpr),
              LiveExprIn H' r wE ∧
              tcNoLitProjMData wE = true ∧ lkExprLC wE ∧
              TrExprS envInd lkenvTmp lps Δ wE wV ∧
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                (fun i => (List.replicate lps.length 1).getD i 0) Δ.toVCtx eV wV T)) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hWhnfSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  refine ⟨_, hWhnfSound (st, e, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcWhnfSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hLeP0, hFvWf0, hFv7_0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := pl_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 := pl_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy1 =>
    hMatchP id tyE (pl_lctxFvarTy_back hLctx0 hInv1.1.1 hLhR0 hle01 hTy1)
  obtain ⟨hMatches1, hCompat1, hCompatB1⟩ :=
    v2IndFull0Tc_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hLeP0 hMatchP1 hLctxOk1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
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
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf0 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches0 hMatches1 hm1
  obtain ⟨hClean, hUnfoldB, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have he1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR heL
  have heR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) e heR
  have heRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) e :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) e (hReachSub e heR1)
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have heCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct heNl heTr
  have hFn : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExtFr : ∀ {H0 R0 A0 m0}, v2IndTcEngExtInv A_ext0 (mSlack.union mRest0) H0 R0 A0 m0 →
      LkExtFramed A0 (Eq m0) := fun ⟨_, hA, hm0, hFr⟩ => by subst hA; subst hm0; exact hFr
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 3) (by decide)
    lk_tc_whnf hFn rfl rfl rfl (by decide) ?_
  refine v2Rank_lkWhnf (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hEnv.2.2.2.2.1 hvPos hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv.2.2.2.2.2.2.2.2.2.1
    hClean (fun hHk => absurd rfl hHk) hUnfoldB (fun _ h => h) hExtFr
    hCut128 (Nat.le_refl 128) hSem1 hFv7_0 hCompatB1 heS7
    (hExprSub e eE he1 heR1) heRc heLc heNo (Or.inl ⟨eV, T, heTr, heCb, hTy⟩)
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hLeP2 : SfFVarStore.Le plan fvSt' := fun id d hd => hStep.1 id d (hLeP0 id d hd)
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ _ (hLeP2 _ _ hPlanSent)).2
  have hTdOk2 : v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName H2 td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    exact ⟨fvSt', hLeP2, hFvWf2, hFv7', hCaches2⟩
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨wE, hwH', hRel⟩ := hOk hrNe
  have hw3 : LiveExprIn H3 rOut wE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut wE hwH')
  have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
  obtain ⟨wV, hTrW, _, hDefW⟩ :=
    hRel.2.2.2.2.2.2 Δ eV T (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
      heTr heCb hTy
  have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hLctxOk.2.2.2.1
  exact ⟨rfl, pl_mkRdyOut hPfxAll3 hP3, wE, wV, hw3, hRel.1, hRel.2.1, hTrW, hDefW⟩

end

#assert_std3 v2IndFull0Tc_s3_tcCheck_of_engine
#assert_std3 v2IndFull0Tc_s3_tcIsDefEq_of_engine
#assert_std3 v2IndFull0Tc_s3_tcInfer_of_engine
#assert_std3 v2IndFull0Tc_s3_tcEnsureSort_of_engine
#assert_std3 v2IndFull0Tc_s3_tcWhnf_of_engine

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcWrappers
