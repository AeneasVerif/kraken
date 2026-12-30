/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRuleBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRecBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs LiveCore — Full Compiled 6-Stage + Fin `SfEnvLiveCore` Closure (`0` `hPreInd`!)
  (`SingleFile/UnivV2IndObsLiveCorePipe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Zero-`hPreInd` Compiled Safety & Expose Bridge (`lcp_expose_adAddIndSpec`):**
   instantiates `UnivV2SimpleIndSafeAddInd.lk_sf_v2_ad_add_inductive_wp` on `lcp_exposeEnv`
   (matching real `sfV2IndCanonPreEnv` on Header + Stages 1–5 while exposing raw safe specs at
   Stage 6 `lk_v2_ind_check_rec`, `lk_env_update_clean_induct_block`, and `lk_v2_ind_destroy`)
   directly from `V2IndObsEntryInv` (**ZERO caller `hPreInd`!**).
2. **Stage 6 → `lk_env_update_clean_induct_block` → `lk_v2_ind_destroy(st, 0)` → `v2AdRetErr`
   `SfEnvLiveCore` Closure (`lcp_stage6_fin_of_expose`):**
   takes `hAt5 : V2LiveCoreEnvAt rt st lkenv5 m5` and steps through compiled
   `v2LiveCore_checkRec_of_canon`, `v2LiveCore_cleanInductBlock_of_canon`,
   `v2LiveCore_destroy_noRb_of_canon`, and `v2AdRetErr` on real `sfV2IndCanonPreEnv`, emitting
   `(SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m4`!
3. **Header `st + 16 ↦ envRaw` Preservation Bridge (`lcp_header_lift_envCell`):**
   lifts `lcp_expose_adAddIndSpec` onto `lcp_envHdrEnv` to deliver `loadVal m43 i64 (st + 16#64) =
   some envRaw` into Stage 1. (The public `0`-`hPreInd` 3-regime extraction theorem
   `v2LiveCore_ad_add_inductive_extract_polyProp` — covering Regime A, Regime D, and Regime C
   including `Box.{u}` — lives in `UnivV2IndObsLiveCoreExtract.lean`.)
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCorePipe leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePipe

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildMinor
open UnivV2SimpleIndSafeBuildRuleBase UnivV2SimpleIndSafeBuildRule
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeDeclRec
open UnivV2SimpleIndSafeCheckRecBase UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeAddInd
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_mem_envData_eq
  v2ObsWire_mem_envSlotsMatch_transfer)
open UnivV2IndObsLiveCoreSafe UnivV2IndObsLiveCoreClean
open UnivV2IndObsLiveCoreStage4Qi UnivV2IndObsLiveCorePass5d
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Safe Pre-Env Callees on `sfV2IndCanonPreEnv` & `lcp_exposeEnv` -/

private theorem lcp_roEmpty_codeExtends (ro : RoState) :
    RoState.CodeExtends RoState.empty ro :=
  ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
   fun _ _ h => by simp [RoState.empty] at h⟩

private theorem lcp_canon_has_fn_of_pre {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {p s : List Fn} {f : Fn} {S : Spec f.sig.2.1 f.sig.2.2}
    (hSp : sfV2IndPreFns = p ++ f :: s) (hNotIn : f.name ∉ s.map Fn.name)
    (hWp : ∀ xs m Q X, S xs m Q X →
      Func.wp (foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) p)
        f.body xs m Q (fun _ _ _ _ => False)) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has f.name S := by
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  intro xs m Q X hs
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv
  rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2, foldFnEnv_cons, foldFnEnv_eq_of_not_mem hNotIn]
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, wpRoInd_conseq (lcp_roEmpty_codeExtends ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ h => h) (fun _ _ _ _ h => False.elim h)
    _ m ((wp_iff_wpRoInd_empty _ m).mp (hWp xs m Q X hs))⟩

private theorem lcp_canon_prefix_has {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {p s : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hSp : sfV2IndPreFns = p ++ s) (hNotIn : g ∉ s.map Fn.name)
    (hG : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has g S) :
    (foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) p).Has g S := by
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  intro xs m Q X hs
  have h0 := hG xs m Q X hs
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h0
  rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2, foldFnEnv_eq_of_not_mem hNotIn] at h0
  exact foldFnEnv_xFree ro sfBotCodeSpec Γ2 p g as bs xs m Q _ X h0

private theorem lcp_has_nmIn
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_name_in_list"
      lkV2IndNameInListSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name]) (f := lk_v2_ind_name_in_list) (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, _, _, _⟩
  rcases hRt with ⟨_, _, hSc, _, hGet, _, _, _, _, _, hNEq, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_name_in_list_wp _
    (lcp_canon_prefix_has rfl (by decide) hSc)
    (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hNEq) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_dup
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_dup_lparams"
      lkV2IndCheckDupLparamsSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hNmIn := lcp_has_nmIn deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list]) (f := lk_v2_ind_check_dup_lparams)
    (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, _, _, _⟩
  rcases hRt with ⟨_, _, hSc, _, hGet, _, _, _, _, _, _, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_check_dup_lparams_wp _
    (lcp_canon_prefix_has rfl (by decide) hSc)
    (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hNmIn) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_mkAppN
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_mk_app_n"
      lkV2IndMkAppNSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar]) (f := lk_v2_ind_mk_app_n) (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, hEL, _, _⟩
  rcases hRt with ⟨_, _, _, _, _, hInc, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkApp, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_mk_app_n_wp _
    (lcp_canon_prefix_has rfl (by decide) hInc)
    (lcp_canon_prefix_has rfl (by decide) hMkApp) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_hasOcc
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_has_occ"
      lkV2IndHasOccSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n]) (f := lk_v2_ind_has_occ)
    (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, _, _, _⟩
  rcases hRt with ⟨hMal, hFree, hSc, hTag, hGet, _, _, _, _, _, hNEq, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_has_occ_wp _
    (lcp_canon_prefix_has rfl (by decide) hSc)
    (lcp_canon_prefix_has rfl (by decide) hMal)
    (lcp_canon_prefix_has rfl (by decide) hFree)
    (lcp_canon_prefix_has rfl (by decide) hTag)
    (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hNEq) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_valApp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_valid_app"
      lkV2IndIsValidAppSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hHasOcc := lcp_has_hasOcc deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for]) (f := lk_v2_ind_is_valid_app)
    (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, hEL, _, _⟩
  rcases hRt with ⟨_, _, hSc, hTag, hGet, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqv, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_is_valid_app_wp _
    (lcp_canon_prefix_has rfl (by decide) hSc)
    (lcp_canon_prefix_has rfl (by decide) hTag)
    (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hEqv)
    (lcp_canon_prefix_has rfl (by decide) hHasOcc) xs m Q hs

private theorem lcp_has_isRec
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_rec_arg"
      (lkV2IndIsRecArgSpec rt pool) := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hValApp := lcp_has_valApp deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity]) (f := lk_v2_ind_is_rec_arg) (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, hEL, _, _⟩
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
  rcases hSafe with ⟨_, _, _, _, hWhnf, _, _, _, _, hMkLoc, _, _, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_is_rec_arg_wp _
    (lcp_canon_prefix_has rfl (by decide) hInc)
    (lcp_canon_prefix_has rfl (by decide) hDec)
    (lcp_canon_prefix_has rfl (by decide) hTag)
    (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hWhnf)
    (lcp_canon_prefix_has rfl (by decide) hMkLoc)
    (lcp_canon_prefix_has rfl (by decide) hInst)
    (lcp_canon_prefix_has rfl (by decide) hValApp) xs m Q hs

private theorem lcp_has_destroy
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_destroy"
      lkV2IndDestroySpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg]) (f := lk_v2_ind_destroy)
    (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, hEL, _, hET⟩
  rcases hRt with ⟨_, hFree, _, _, _, _, hDec, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLctxD, _, _, _, _, _, _,
    _, hNgD⟩
  rcases hET with ⟨_, _, _, hErase, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_destroy_wp _
    (lcp_canon_prefix_has rfl (by decide) hErase)
    (lcp_canon_prefix_has rfl (by decide) hSafe.1)
    (lcp_canon_prefix_has rfl (by decide) hDec)
    (lcp_canon_prefix_has rfl (by decide) hLctxD)
    (lcp_canon_prefix_has rfl (by decide) hNgD)
    (lcp_canon_prefix_has rfl (by decide) hFree) xs m Q hs

private theorem lcp_has_addC
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_add_const"
      lkV2IndAddConstSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy])
    (f := lk_v2_ind_add_const) (s := _) rfl (by decide) ?_
  rcases h86 with ⟨_, _, _, hET⟩; rcases hET with ⟨_, _, hAdd, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_add_const_wp _ (lcp_canon_prefix_has rfl (by decide) hAdd) xs m Q hs

private theorem lcp_has_flags
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_flags_and_elim"
      lkV2IndCheckFlagsSpec := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hNmIn := lcp_has_nmIn deps api hL2Sub ro hL1Le hB128
  have hHasOcc := lcp_has_hasOcc deps api hL2Sub ro hL1Le hB128
  refine lcp_canon_has_fn_of_pre (p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy,
    lk_v2_ind_add_const, lk_v2_ind_check_type]) (f := lk_v2_ind_check_flags_and_elim)
    (s := _) rfl (by decide) ?_
  rcases h86 with ⟨hRt, hEL, hDC, _⟩
  rcases hRt with ⟨_, _, hSc, hTag, hGet, hInc, hDec, _, _, _, _, _, _, hAppIdx, _⟩
  rcases hEL with ⟨hLvlZ, hMkPar, _, _, _, hNormZ, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, hImp, hK, hPrj, hEta, hLE, _, hCty, _⟩
  rcases hSafe with ⟨_, _, hMkNm, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_check_flags_and_elim_wp _
    (lcp_canon_prefix_has rfl (by decide) hImp) (lcp_canon_prefix_has rfl (by decide) hK)
    (lcp_canon_prefix_has rfl (by decide) hPrj) (lcp_canon_prefix_has rfl (by decide) hEta)
    (lcp_canon_prefix_has rfl (by decide) hLE) (lcp_canon_prefix_has rfl (by decide) hNormZ)
    (lcp_canon_prefix_has rfl (by decide) hSc) (lcp_canon_prefix_has rfl (by decide) hGet)
    (lcp_canon_prefix_has rfl (by decide) hCty) (lcp_canon_prefix_has rfl (by decide) hTag)
    (lcp_canon_prefix_has rfl (by decide) hHasOcc) (lcp_canon_prefix_has rfl (by decide) hInc)
    (lcp_canon_prefix_has rfl (by decide) hDec) (lcp_canon_prefix_has rfl (by decide) hMkNm)
    (lcp_canon_prefix_has rfl (by decide) hNmIn) (lcp_canon_prefix_has rfl (by decide) hAppIdx)
    (lcp_canon_prefix_has rfl (by decide) hMkPar) (lcp_canon_prefix_has rfl (by decide) hLvlZ)
    xs m Q hs

private theorem lcp_has_declInd
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_declare_ind_ctors"
      lkV2IndDeclareIndCtorsSpecSrc := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hAddC := lcp_has_addC deps api hL2Sub ro hL1Le hB128
  let p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy,
    lk_v2_ind_add_const, lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
    lk_v2_ind_check_ctors]
  let s := [lk_v2_ind_build_minor, lk_v2_ind_build_rule, lk_v2_ind_declare_rec,
    lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p ++ lk_v2_ind_declare_ind_ctors :: s := rfl
  have hSpP : sfV2IndPreFns = p ++ (lk_v2_ind_declare_ind_ctors :: s) := hSp
  refine lcp_canon_has_fn_of_pre (p := p) (f := lk_v2_ind_declare_ind_ctors) (s := s) hSp
    (by decide) ?_
  rcases h86 with ⟨hRt, _, hDC, _⟩
  rcases hRt with ⟨_, _, hSc, hTag, hGet, hInc, hDec, hBox, _, _, _, _, _, _, _, _, hNil, _,
    hConsNm, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, hCval, _, hIndMk,
    hIndFin, hCtorMk, hCtorU, _, _, _, _, hCiInd, hCiCtor, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_declare_ind_ctors_src_wp _
    (lcp_canon_prefix_has hSpP (by decide) hInc) (lcp_canon_prefix_has hSpP (by decide) hDec)
    (lcp_canon_prefix_has hSpP (by decide) hNil) (lcp_canon_prefix_has hSpP (by decide) hConsNm)
    (lcp_canon_prefix_has hSpP (by decide) hCval) (lcp_canon_prefix_has hSpP (by decide) hBox)
    (lcp_canon_prefix_has hSpP (by decide) hIndMk) (lcp_canon_prefix_has hSpP (by decide) hIndFin)
    (lcp_canon_prefix_has hSpP (by decide) hCiInd) (lcp_canon_prefix_has hSpP (by decide) hAddC)
    (lcp_canon_prefix_has hSpP (by decide) hSc) (lcp_canon_prefix_has hSpP (by decide) hGet)
    (lcp_canon_prefix_has hSpP (by decide) hCnm) (lcp_canon_prefix_has hSpP (by decide) hCty)
    (lcp_canon_prefix_has hSpP (by decide) hTag) (lcp_canon_prefix_has hSpP (by decide) hCtorMk)
    (lcp_canon_prefix_has hSpP (by decide) hCtorU) (lcp_canon_prefix_has hSpP (by decide) hCiCtor)
    xs m Q hs

private theorem lcp_has_buildMin
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (lkV2IndBuildMinorSpec rt pool) := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkAppN := lcp_has_mkAppN deps api hL2Sub ro hL1Le hB128
  have hValApp := lcp_has_valApp deps api hL2Sub ro hL1Le hB128
  have hIsRec := lcp_has_isRec deps api hL2Sub ro rt pool hL1Le hB128
  let p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy,
    lk_v2_ind_add_const, lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
    lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors]
  let s := [lk_v2_ind_build_rule, lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p ++ lk_v2_ind_build_minor :: s := rfl
  have hSpP : sfV2IndPreFns = p ++ (lk_v2_ind_build_minor :: s) := hSp
  refine lcp_canon_has_fn_of_pre (p := p) (f := lk_v2_ind_build_minor) (s := s) hSp (by decide) ?_
  rcases h86 with ⟨hRt, hEL, hDC, _⟩
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, hAnon, _, _, hAppAft, _, hRepPfx, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, hFindD, _,
    hMkCd, hMkPi, _, hUserNm, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _⟩
  rcases hSafe with ⟨hDecArr, _, _, _, hWhnf, hInfer, _, _, _, hMkLoc, _, _, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_build_minor_wp
    (lcp_canon_prefix_has hSpP (by decide) hTag) (lcp_canon_prefix_has hSpP (by decide) hDec)
    (lcp_canon_prefix_has hSpP (by decide) hInc) (lcp_canon_prefix_has hSpP (by decide) hDecArr)
    (lcp_canon_prefix_has hSpP (by decide) hValApp) (lcp_canon_prefix_has hSpP (by decide) hIsRec)
    (lcp_canon_prefix_has hSpP (by decide) hMkAppN) (lcp_canon_prefix_has hSpP (by decide) hMkC)
    (lcp_canon_prefix_has hSpP (by decide) hMkApp) (lcp_canon_prefix_has hSpP (by decide) hMkPi)
    (lcp_canon_prefix_has hSpP (by decide) hGet) (lcp_canon_prefix_has hSpP (by decide) hCnm)
    (lcp_canon_prefix_has hSpP (by decide) hCty) (lcp_canon_prefix_has hSpP (by decide) hFindD)
    (lcp_canon_prefix_has hSpP (by decide) hUserNm) (lcp_canon_prefix_has hSpP (by decide) hAppAft)
    (lcp_canon_prefix_has hSpP (by decide) hAnon) (lcp_canon_prefix_has hSpP (by decide) hRepPfx)
    (lcp_canon_prefix_has hSpP (by decide) hMkCd) (lcp_canon_prefix_has hSpP (by decide) hMkLoc)
    (lcp_canon_prefix_has hSpP (by decide) hInst) (lcp_canon_prefix_has hSpP (by decide) hInfer)
    (lcp_canon_prefix_has hSpP (by decide) hWhnf) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_buildRule
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_rule"
      (lkV2IndBuildRuleSpec rt pool) := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkAppN := lcp_has_mkAppN deps api hL2Sub ro hL1Le hB128
  have hValApp := lcp_has_valApp deps api hL2Sub ro hL1Le hB128
  have hIsRec := lcp_has_isRec deps api hL2Sub ro rt pool hL1Le hB128
  let p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy,
    lk_v2_ind_add_const, lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
    lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors, lk_v2_ind_build_minor]
  let s := [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p ++ lk_v2_ind_build_rule :: s := rfl
  have hSpP : sfV2IndPreFns = p ++ (lk_v2_ind_build_rule :: s) := hSp
  refine lcp_canon_has_fn_of_pre (p := p) (f := lk_v2_ind_build_rule) (s := s) hSp (by decide) ?_
  rcases h86 with ⟨hRt, hEL, hDC, _⟩
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, hBox, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, _, _, _,
    _, hMkLam, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, _, _, _, _, _, _,
    hMkRule, _⟩
  rcases hSafe with ⟨hDecArr, _, _, _, hWhnf, hInfer, _, _, _, hMkLoc, _, _, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_build_rule_wp
    (lcp_canon_prefix_has hSpP (by decide) hTag) (lcp_canon_prefix_has hSpP (by decide) hDec)
    (lcp_canon_prefix_has hSpP (by decide) hInc) (lcp_canon_prefix_has hSpP (by decide) hDecArr)
    (lcp_canon_prefix_has hSpP (by decide) hValApp) (lcp_canon_prefix_has hSpP (by decide) hIsRec)
    (lcp_canon_prefix_has hSpP (by decide) hMkAppN) (lcp_canon_prefix_has hSpP (by decide) hMkC)
    (lcp_canon_prefix_has hSpP (by decide) hMkApp) (lcp_canon_prefix_has hSpP (by decide) hMkLam)
    (lcp_canon_prefix_has hSpP (by decide) hGet) (lcp_canon_prefix_has hSpP (by decide) hCnm)
    (lcp_canon_prefix_has hSpP (by decide) hCty) (lcp_canon_prefix_has hSpP (by decide) hMkLoc)
    (lcp_canon_prefix_has hSpP (by decide) hInst) (lcp_canon_prefix_has hSpP (by decide) hInfer)
    (lcp_canon_prefix_has hSpP (by decide) hWhnf) (lcp_canon_prefix_has hSpP (by decide) hBox)
    (lcp_canon_prefix_has hSpP (by decide) hMkRule) xs m Q (fun _ _ _ _ => False) hs

private theorem lcp_has_declRec
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_declare_rec"
      (lkV2IndDeclareRecSpec rt pool) := by
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkAppN := lcp_has_mkAppN deps api hL2Sub ro hL1Le hB128
  have hAddC := lcp_has_addC deps api hL2Sub ro hL1Le hB128
  have hBuildMin := lcp_has_buildMin deps api hL2Sub ro rt pool hL1Le hB128
  have hBuildRule := lcp_has_buildRule deps api hL2Sub ro rt pool hL1Le hB128
  let p := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env,
    lk_sf_v2_alloc_tc, lk_sf_v2_free_tc, lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg, lk_v2_ind_destroy,
    lk_v2_ind_add_const, lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
    lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors, lk_v2_ind_build_minor,
    lk_v2_ind_build_rule]
  let s := [lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p ++ lk_v2_ind_declare_rec :: s := rfl
  have hSpP : sfV2IndPreFns = p ++ (lk_v2_ind_declare_rec :: s) := hSp
  refine lcp_canon_has_fn_of_pre (p := p) (f := lk_v2_ind_declare_rec) (s := s) hSp (by decide) ?_
  rcases h86 with ⟨hRt, hEL, hDC, _⟩
  rcases hRt with ⟨_, _, hSc, hTag, hGet, hInc, hDec, hBox, _, _, _, _, _, _, _, _, hNil, _,
    hConsNm, hConsLvl, hConsRule⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, hInfImp, hMkSort, _, hMkApp,
    _, _, _, _, hMkCd, hMkPi, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCval, _, _, _, _, _, _,
    hRvMk, hRvFin, _, _, _, hCiRec⟩
  rcases hSafe with ⟨hDecArr, hMkStr, hMkNm, _, hWhnf, _, _, _, _, hMkLoc, _, _, _⟩
  intro xs m Q _ hs
  exact lk_v2_ind_declare_rec_wp _
    (lcp_canon_prefix_has hSpP (by decide) hSc) (lcp_canon_prefix_has hSpP (by decide) hTag)
    (lcp_canon_prefix_has hSpP (by decide) hGet) (lcp_canon_prefix_has hSpP (by decide) hInc)
    (lcp_canon_prefix_has hSpP (by decide) hDec) (lcp_canon_prefix_has hSpP (by decide) hDecArr)
    (lcp_canon_prefix_has hSpP (by decide) hMkStr) (lcp_canon_prefix_has hSpP (by decide) hMkNm)
    (lcp_canon_prefix_has hSpP (by decide) hNil) (lcp_canon_prefix_has hSpP (by decide) hConsNm)
    (lcp_canon_prefix_has hSpP (by decide) hConsLvl)
    (lcp_canon_prefix_has hSpP (by decide) hConsRule)
    (lcp_canon_prefix_has hSpP (by decide) hMkAppN) (lcp_canon_prefix_has hSpP (by decide) hMkApp)
    (lcp_canon_prefix_has hSpP (by decide) hMkSort) (lcp_canon_prefix_has hSpP (by decide) hMkPi)
    (lcp_canon_prefix_has hSpP (by decide) hMkCd) (lcp_canon_prefix_has hSpP (by decide) hInfImp)
    (lcp_canon_prefix_has hSpP (by decide) hBuildMin)
    (lcp_canon_prefix_has hSpP (by decide) hBuildRule)
    (lcp_canon_prefix_has hSpP (by decide) hCval) (lcp_canon_prefix_has hSpP (by decide) hBox)
    (lcp_canon_prefix_has hSpP (by decide) hRvMk) (lcp_canon_prefix_has hSpP (by decide) hRvFin)
    (lcp_canon_prefix_has hSpP (by decide) hCiRec) (lcp_canon_prefix_has hSpP (by decide) hAddC)
    (lcp_canon_prefix_has hSpP (by decide) hWhnf) (lcp_canon_prefix_has hSpP (by decide) hMkLoc)
    (lcp_canon_prefix_has hSpP (by decide) hInst) xs m Q hs

public section

theorem lcp_canon_has_extra_safe
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec ∧
    Γc.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec ∧
    Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec ∧
    Γc.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc ∧
    Γc.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool) :=
  ⟨lcp_has_dup deps api hL2Sub ro hL1Le hB128,
   lcp_has_flags deps api hL2Sub ro rt pool hL1Le hB128,
   lcp_has_destroy deps api hL2Sub ro rt pool hL1Le hB128,
   lcp_has_declInd deps api hL2Sub ro hL1Le hB128,
   lcp_has_declRec deps api hL2Sub ro rt pool hL1Le hB128⟩

@[expose] def lcp_roFn (f : Sym) : Bool :=
  f == "lk_is_scalar" || f == "lk_decl_kind" || f == "lk_decl_is_unsafe_induct" ||
  f == "lk_decl_induct_nparams" || f == "lk_decl_induct_types" || f == "lk_ctor_get" ||
  f == "lk_decl_induct_lparams" || f == "lk_v2_ind_check_dup_lparams" ||
  f == "lk_indtype_ctors" || f == "lk_list_len" ||
  f == "lk_indtype_name" || f == "lk_indtype_type"

@[expose] def lcp_envCellFn (f : Sym) : Bool :=
  f == "lk_v2_ind_check_type" || f == "lk_v2_ind_check_ctors" ||
  f == "lk_v2_ind_declare_ind_ctors" || f == "lk_v2_ind_declare_rec"

@[expose] def lcp_exposeEnv (Γc : Env) (rt pool : BitVec 64) : Env :=
  fun f as bs xs m Q X =>
    if h : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32] then
      lkV2IndCheckRecSpec rt pool (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else if h : f = "lk_env_update_clean_induct_block" ∧
        as = [i64, i64, i64, i64, i64] ∧ bs = [i32] then
      v2EnvCleanInductBlkSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else if h : f = "lk_v2_ind_destroy" ∧ as = [i64, i32] ∧ bs = [] then
      lkV2IndDestroySpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else if lcp_roFn f = true then
      Γc f as bs xs m (fun r m' => m' = m ∧ Q r m') X
    else if h : lcp_envCellFn f = true ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      Γc f as bs xs m (fun r m' =>
        loadVal m' i64 (st + 16#64) = loadVal m i64 (st + 16#64) ∧ Q r m') X
    else Γc f as bs xs m Q X

theorem lcp_exposeEnv_eq_of_ne {Γc : Env} {rt pool : BitVec 64} {f : Sym}
    (h1 : f ≠ "lk_v2_ind_check_rec") (h2 : f ≠ "lk_env_update_clean_induct_block")
    (h3 : f ≠ "lk_v2_ind_destroy") (h4 : lcp_roFn f = false) (h5 : lcp_envCellFn f = false) :
    ∀ as bs xs m Q X, lcp_exposeEnv Γc rt pool f as bs xs m Q X = Γc f as bs xs m Q X := by
  intro as bs xs m Q X; unfold lcp_exposeEnv
  rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
    dite_eq_right (fun hc => h3 hc.1), ite_eq_right (by simp [h4]),
    dite_eq_right (fun hc => by simp [h5] at hc)]

private theorem lcp_exposeEnv_xFree {Γc : Env} {rt pool : BitVec 64} (hx : EnvXFree Γc) :
    EnvXFree (lcp_exposeEnv Γc rt pool) := by
  intro f as bs xs m Q X1 X2 h; unfold lcp_exposeEnv at h ⊢
  by_cases h1 : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32]
  · rw [dite_eq_left h1] at h ⊢; exact h
  · rw [dite_eq_right h1] at h ⊢
    by_cases h2 : f = "lk_env_update_clean_induct_block" ∧
        as = [i64, i64, i64, i64, i64] ∧ bs = [i32]
    · rw [dite_eq_left h2] at h ⊢; exact h
    · rw [dite_eq_right h2] at h ⊢
      by_cases h3 : f = "lk_v2_ind_destroy" ∧ as = [i64, i32] ∧ bs = []
      · rw [dite_eq_left h3] at h ⊢; exact h
      · rw [dite_eq_right h3] at h ⊢
        by_cases h4 : lcp_roFn f = true
        · rw [ite_eq_left h4] at h ⊢; exact hx f as bs xs m _ X1 X2 h
        · rw [ite_eq_right h4] at h ⊢
          by_cases h5 : lcp_envCellFn f = true ∧ as = [i64] ∧ bs = [i32]
          · rw [dite_eq_left h5] at h ⊢; exact hx f as bs xs m _ X1 X2 h
          · rw [dite_eq_right h5] at h ⊢; exact hx f as bs xs m Q X1 X2 h

theorem lcp_expose_adAddIndSpec
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool : BitVec 64} {xs m Q}
    (hSafe : lkSfV2AdAddInductiveSpec rt pool xs m Q (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) rt pool)
      xs m Q (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have h86 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hSf := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have ⟨hDup, hFlags, _, hDeclInd, hDeclRec⟩ :=
    lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128
  have hL : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      f ≠ "lk_v2_ind_check_rec" → f ≠ "lk_env_update_clean_induct_block" →
      f ≠ "lk_v2_ind_destroy" → lcp_roFn f = false → lcp_envCellFn f = false →
      Γc.Has f S → Γe.Has f S := fun h1 h2 h3 h4 h5 hG xs' m' Q' X' hs => by
    dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne h1 h2 h3 h4 h5]; exact hG xs' m' Q' X' hs
  have hLro : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      f ≠ "lk_v2_ind_check_rec" → f ≠ "lk_env_update_clean_induct_block" →
      f ≠ "lk_v2_ind_destroy" → lcp_roFn f = true →
      (∀ xs' m' Q' X', S xs' m' Q' X' → S xs' m' (fun r m'' => m'' = m' ∧ Q' r m'') X') →
      Γc.Has f S → Γe.Has f S := fun h1 h2 h3 h4 hRo hG xs' m' Q' X' hs => by
    dsimp only [Γe, lcp_exposeEnv]
    rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
      dite_eq_right (fun hc => h3 hc.1), ite_eq_left h4]
    exact hG xs' m' _ X' (hRo xs' m' Q' X' hs)
  have hLec : ∀ {f : Sym} {S : Spec [i64] [i32]},
      f ≠ "lk_v2_ind_check_rec" → f ≠ "lk_env_update_clean_induct_block" →
      f ≠ "lk_v2_ind_destroy" → lcp_roFn f = false → lcp_envCellFn f = true →
      (∀ st m' Q' X', S (st, ()) m' Q' X' →
        S (st, ()) m' (fun r m'' =>
          loadVal m'' i64 (st + 16#64) = loadVal m' i64 (st + 16#64) ∧ Q' r m'') X') →
      Γc.Has f S → Γe.Has f S := fun h1 h2 h3 h4 h5 hEc hG ⟨st, ()⟩ m' Q' X' hs => by
    dsimp only [Γe, lcp_exposeEnv]
    rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
      dite_eq_right (fun hc => h3 hc.1), ite_eq_right (by simp [h4]),
      dite_eq_left ⟨h5, rfl, rfl⟩]
    exact hG (st, ()) m' _ X' (hEc st m' Q' X' hs)
  rcases h86 with ⟨hRt, hEL, hDC, _⟩
  rcases hRt with ⟨hMal, hFree, hScal, _, hGet, _, _, _, _, _, _, _, _, _, _, _, _, hListLen, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLctxI, hLctxD, _, _, _, _, _,
    _, hNgI, _⟩
  rcases hDC with ⟨hDK, hDU, hDLp, hDNp, hDTy, hINm, hITy, hICt, _⟩
  rcases hSf with ⟨_, _, _, _, _, _, _, _, _, _, _, hChkTy, hChkCt⟩
  have hxΓc : EnvXFree Γc := by
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv
    exact foldFnEnv_xFree ro sfBotCodeSpec _ sfV2IndPreFns
  refine v2AdAddInductiveSpec_of_funcWp (lcp_exposeEnv_xFree hxΓc) ?_
  exact UnivV2SimpleIndSafeAddInd.lk_sf_v2_ad_add_inductive_wp Γe rt pool
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ h => ⟨rfl, h⟩) hScal)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun ⟨p, ()⟩ m' Q' _ h => by
      dsimp only [lkObjTagSpec] at h ⊢
      by_cases hs : isTaggedScalar p = true
      · rw [ite_eq_left hs] at h ⊢; exact ⟨rfl, h⟩
      · rw [ite_eq_right hs] at h ⊢
        rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, rfl, hq⟩) hDK)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun ⟨p, ()⟩ m' Q' _ h => by
      rcases h with ⟨hns, hdr, R, hm, h1⟩; refine ⟨hns, hdr, R, hm, ?_⟩
      by_cases ht : hdr.tag = 6#8
      · rw [ite_eq_left ht] at h1 ⊢
        rcases h1 with ⟨b, Ru, hmU, hq⟩; exact ⟨b, Ru, hmU, rfl, hq⟩
      · rw [ite_eq_right ht] at h1 ⊢; exact ⟨rfl, h1⟩) hDU)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hDNp)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hDTy)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hDLp)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hGet)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨H, r, l, a, b, c, hq⟩ =>
      ⟨H, r, l, a, b, c, rfl, hq⟩) hDup)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hICt)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨α, P, l, a, b, hq⟩ =>
      ⟨α, P, l, a, b, rfl, hq⟩) hListLen)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hINm)
    (hLro (by decide) (by decide) (by decide) (by decide) (fun _ _ _ _ ⟨v, R, hm, hq⟩ =>
      ⟨v, R, hm, rfl, hq⟩) hITy)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hMal)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hFree)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hLctxI)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hLctxD)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hNgI)
    (hLec (by decide) (by decide) (by decide) (by decide) (by decide) (fun st m' Q' _ h => by
      rcases h with ⟨envR, stR, lp, np, inm, oty, npfx, ngi, isNz, te, ps, ta, H0, ext0, ed0, td0,
        lps, inV, pfxV, otyE, rest, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hPre,
        hQ⟩
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      have hLd0 : loadVal m' i64 (st + 16#64) = some envR :=
        loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0)
      exact ⟨envR, stR, lp, np, inm, oty, npfx, ngi, isNz, te, ps, ta, H0, ext0, ed0, td0, lps,
        inV, pfxV, otyE, rest, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hPre,
        fun rc m'' hp => by
          have hp0 := hp
          rcases hp0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc'⟩
          have hm1 := hTc'.2.2.2.2.2.2.2.2.2.2.2
          have hLd1 : loadVal m'' i64 (st + 16#64) = some envR :=
            loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1)
          exact ⟨hLd1.trans hLd0.symm, hQ rc m'' hp⟩⟩) hChkTy)
    (hL (by decide) (by decide) (by decide) (by decide) (by decide) hFlags)
    (hLec (by decide) (by decide) (by decide) (by decide) (by decide) (fun st m' Q' _ h => by
      rcases h with ⟨envR, stR, lh, ln, lp, np, inm, oty, ct, ic, ngp, ngi, ni, rl, rn, isI,
        hasP, hasL, te, ps, ta, sn, H0, ext0, ed0, td0, lctxN, rest, lps, inV, rnV, pfxV, otyE,
        icE, uRes, cL, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
        h17, h18, h19, h20, h21, h22, h23, h24, hPre, hQ⟩
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      have hLd0 : loadVal m' i64 (st + 16#64) = some envR :=
        loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0)
      exact ⟨envR, stR, lh, ln, lp, np, inm, oty, ct, ic, ngp, ngi, ni, rl, rn, isI, hasP,
        hasL, te, ps, ta, sn, H0, ext0, ed0, td0, lctxN, rest, lps, inV, rnV, pfxV, otyE, icE,
        uRes, cL, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19, h20, h21, h22, h23, h24, hPre, fun rc ng' te' ta' sn' H' ext' ed' td' m''
          a1 a2 a3 a4 a5 a6 a7 hPre' => by
          have hm1 := hPre'.2.2.2.2.2.2.2.2.2.2.2
          have hLd1 : loadVal m'' i64 (st + 16#64) = some envR :=
            loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1)
          exact ⟨hLd1.trans hLd0.symm, hQ rc ng' te' ta' sn' H' ext' ed' td' m''
            a1 a2 a3 a4 a5 a6 a7 hPre'⟩⟩) hChkCt)
    (hLec (by decide) (by decide) (by decide) (by decide) (by decide) (fun st m' Q' _ h => by
      rcases h with ⟨rt0, pl0, envR, lp, np, inm, oty, ct, nc, isI, isK, hasP, hasE, hasL, isR,
        ni, nAdd0, added0, sn, H0, ext0, R, Rsrc, ed0, lps, inV, otyE, cL, F,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        h21, h22, h23, h24, hm0, hQ⟩
      have hLd0 : loadVal m' i64 (st + 16#64) = some envR :=
        loadVal_cell64 (by unfold v2DiSliceMem at hm0; fperm hm0)
      exact ⟨rt0, pl0, envR, lp, np, inm, oty, ct, nc, isI, isK, hasP, hasE, hasL, isR, ni, nAdd0,
        added0, sn, H0, ext0, R, Rsrc, ed0, lps, inV, otyE, cL, F, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, hm0,
        fun rc nAdd' added' H' ext' ed' m'' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hm1 => by
          have hLd1 : loadVal m'' i64 (st + 16#64) = some envR :=
            loadVal_cell64 (by unfold v2DiSliceMem at hm1; fperm hm1)
          exact ⟨hLd1.trans hLd0.symm, hQ rc nAdd' added' H' ext' ed' m''
            a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hm1⟩⟩) hDeclInd)
    (hLec (by decide) (by decide) (by decide) (by decide) (by decide) (fun st m' Q' _ h => by
      rcases h with ⟨envR, stR, lh, ln, np, inm, ic, ngp, ngi, ni, lv, rn, tfv, lp, oty, ct, el,
        nAdd0, te, isK, hasL, ps, ta, mins, ti, ui, bu, uv, vv, xs0, idxs, added0, ra, lctxN, H0,
        ext0, ed0, td0, rest, inV, rnV, pfxV, icE, otyE, elU, lps, lvUs, cL, F, hRest⟩
      rcases hRest with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
        h36, h37, h38, h39, h40, h41, h42, hPre, hQ⟩
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      have hLd0 : loadVal m' i64 (st + 16#64) = some envR :=
        loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0)
      exact ⟨envR, stR, lh, ln, np, inm, ic, ngp, ngi, ni, lv, rn, tfv, lp, oty, ct, el, nAdd0,
        te, isK, hasL, ps, ta, mins, ti, ui, bu, uv, vv, xs0, idxs, added0, ra, lctxN, H0, ext0,
        ed0, td0, rest, inV, rnV, pfxV, icE, otyE, elU, lps, lvUs, cL, F,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
        h39, h40, h41, h42, hPre, fun rc te' lh' ln' ng' mC' nM' tfv' niI' mM' nA' ta' mins' ti'
          ui' bu' uv' vv' xs' idxs' added' ra' lctxN' H' ext' ed' td' m'' a1 a2 a3 a4 a5 a6 a7 a8
          a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 hPre' => by
          have hm1 := hPre'.2.2.2.2.2.2.2.2.2.2.2
          have hLd1 : loadVal m'' i64 (st + 16#64) = some envR :=
            loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1)
          exact ⟨hLd1.trans hLd0.symm, hQ rc te' lh' ln' ng' mC' nM' tfv' niI' mM' nA' ta' mins'
            ti' ui' bu' uv' vv' xs' idxs' added' ra' lctxN' H' ext' ed' td' m'' a1 a2 a3 a4 a5 a6 a7
            a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 hPre'⟩⟩) hDeclRec)
    (fun xs' m' Q' X' h => by
      dsimp only [Γe, lcp_exposeEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
    (fun xs' m' Q' X' h => by
      dsimp only [Γe, lcp_exposeEnv]
      rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h)
    (fun xs' m' Q' X' h => by
      dsimp only [Γe, lcp_exposeEnv]
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact h)
    xs m Q hSafe

end

/-! ## 2. Same-Memory `ed` Transfer, `v2AdRetErr` Disjointness, & Stage-6/Fin Closure -/

private theorem lcp_transfer_aligned_meta {rt envRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData} {lkenv : LkEnv}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m)
    (hAl1 : V2IndObsEnvTableAligned m ed1 lkenv)
    (hSlot1 : v2ObsEnvSlotsMatch H1 ed1 lkenv)
    (hMeta1 : v2ObsEnvMetaMatch ed1 lkenv) :
    V2IndObsEnvTableAligned m ed2 lkenv ∧
    v2ObsEnvSlotsMatch H2 ed2 lkenv ∧
    v2ObsEnvMetaMatch ed2 lkenv := by
  have ⟨hEs, hCap, _, hSlots⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hAl2 : V2IndObsEnvTableAligned m ed2 lkenv := by
    unfold V2IndObsEnvTableAligned at hAl1 ⊢; rw [← hEs, ← hCap, ← hSlots]; exact hAl1
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed1.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed1.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hEd1
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed1.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv1.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hCells⟩ := hEdCells
  exact ⟨hAl2, v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh2 hEnv1 hEnv2 hEd1 hEd2 hSlot1,
    v2LiveCore_envMeta_of_cells hEnv2 hEd2 hCells hMeta1.1 hMeta1.2⟩

private theorem lcp_sep_of_subMem {P : Mem 64 → Prop} {m mP : Mem 64}
    (hP : P mP) (hSub : ∀ (p : BitVec 64) (b : UInt8), mP[p]? = some b → m[p]? = some b) :
    (P ⋆ (fun _ => True)) m := by
  let mR : Mem 64 := m.filter (fun p _ => !(p ∈ mP))
  refine sep_iff.mpr ⟨mP, mR, ?_, ?_, hP, trivial⟩
  · apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hp : mP[p]? with
    | some b =>
      have hmemP : p ∈ mP := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hmrNone : mR[p]? = none := ExtHashMap.getElem?_eq_none fun hmemR => by
        dsimp only [mR] at hmemR; rw [ExtHashMap.mem_filter] at hmemR; simp [hmemP] at hmemR
      rw [hmrNone, Option.none_or, hSub p b hp]
    | none =>
      have hnm : p ∉ mP := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      rw [Option.or_none]
      by_cases hmem : p ∈ m
      · have hmEq := ExtHashMap.getElem?_eq_some_getElem hmem
        have hmemR : p ∈ mR := by
          dsimp only [mR]; rw [ExtHashMap.mem_filter]; exact ⟨hmem, by simp [hnm]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hmemR, hmEq]
        dsimp only [mR]; rw [ExtHashMap.getElem_filter]
      · have hnmR : p ∉ mR := fun hr => by
          dsimp only [mR] at hr; exact hmem (ExtHashMap.mem_filter.mp hr).1
        rw [ExtHashMap.getElem?_eq_none hnmR, ExtHashMap.getElem?_eq_none hmem]
  · simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hp1, hp2⟩; dsimp only [mR] at hp2; rw [ExtHashMap.mem_filter] at hp2; simp [hp1] at hp2

private theorem lcp_cell32_dom {a : BitVec 64} {v : BitVec 32} {mC : Mem 64}
    (hc : cell (t := i32) a v mC) (p : BitVec 64) :
    p ∈ mC ↔ ∃ i < 4, p = a + BitVec.ofNat 64 i := by
  have hAt : mC = (Int.toBytes 4 v.toInt).At a := hc.symm
  rw [hAt, mem_At_iff]; simp [Int.toBytes_length]

private theorem lcp_retErr_liveCore {rt envRaw outErr : BitVec 64} {lkenv5 : LkEnv}
    {H8 : LkHeapMap} {ext8 : AllocMap} {ed8 : LkDecodeEnvData} {R8 : Bag}
    {F8 : Mem 64 → Prop} {m8 : Mem 64} {Q_safe : Post [i32]}
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
        sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧
        v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
        (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hEnv8 : sfSafeEnvInv (H8, ext8) envRaw ed8)
    (hInv8 : v2HeapInv H8 (bagAdd ed8.bag R8))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆ ed8.mem (H8, ext8) envRaw ⋆ F8) m8)
    (hAl8 : V2IndObsEnvTableAligned m8 ed8 lkenv5)
    (hSlot8 : v2ObsEnvSlotsMatch H8 ed8 lkenv5)
    (hMeta8 : v2ObsEnvMetaMatch ed8 lkenv5)
    (hRet8 : v2AdRetErr outErr 0#32 Q_safe m8) :
    v2AdRetErr outErr 0#32
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m4)) m8 := by
  unfold v2AdRetErr at hRet8 ⊢
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_left hoe] at hRet8 ⊢
    obtain ⟨old, R_oe, hm8_oe, hk⟩ := hRet8
    obtain ⟨mOld, mR8, hu8, hd8, hmOld, hmR8⟩ := sep_iff.mp hm8_oe
    refine ⟨old, Eq mR8, sep_iff.mpr ⟨mOld, mR8, hu8, hd8, hmOld, rfl⟩, fun m4 hm4_oe => ?_⟩
    obtain ⟨mNew, _, hu4, hd4, hmNew, rfl⟩ := sep_iff.mp hm4_oe
    have hm4_ro : (cell (t := i32) outErr 0#32 ⋆ R_oe) m4 :=
      sep_iff.mpr ⟨mNew, mR8, hu4, hd4, hmNew, hmR8⟩
    refine ⟨hk m4 hm4_ro, fun _ => ?_⟩
    obtain ⟨H_s, ext_s, ed_s, R_s, F_s, hEnvS, hInvS, hm4_s⟩ := hSafeOut m4 (hk m4 hm4_ro)
    rw [ite_eq_right hoe] at hm4_s
    obtain ⟨mZs, mRest4, huS, hdS, hmZs, hmRest4⟩ := sep_iff.mp (by fperm hm4_s :
      ((LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw) ⋆
       (cell (t := i32) outErr 0#32 ⋆ F_s)) m4)
    obtain ⟨mCellS, mFs, huC, _, hmCellS, _⟩ := sep_iff.mp hmRest4
    have hSubZs8 : ∀ (p : BitVec 64) (b : UInt8), mZs[p]? = some b → m8[p]? = some b := by
      intro p b hp
      have hpZs : p ∈ mZs := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hpNotCellS : p ∉ mCellS := fun hpc => by
        have hpr : p ∈ mRest4 := by
          rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hpc
        have hi : p ∈ mZs.inter mRest4 := ExtHashMap.mem_inter_iff.mpr ⟨hpZs, hpr⟩
        rw [hdS] at hi; exact absurd hi (by simp)
      have hpNotNew : p ∉ mNew := fun hpn =>
        hpNotCellS ((lcp_cell32_dom hmCellS p).mpr ((lcp_cell32_dom hmNew p).mp hpn))
      have hpNotOld : p ∉ mOld := fun hpo =>
        hpNotCellS ((lcp_cell32_dom hmCellS p).mpr ((lcp_cell32_dom hmOld p).mp hpo))
      have hm4Eq : m4[p]? = some b := by
        rw [← huS, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none (fun hpr => by
            have hi : p ∈ mZs.inter mRest4 := ExtHashMap.mem_inter_iff.mpr ⟨hpZs, hpr⟩
            rw [hdS] at hi; exact absurd hi (by simp)), Option.none_or, hp]
      have hmR8Eq : mR8[p]? = some b := by
        rw [← hu4, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hpNotNew, Option.or_none] at hm4Eq
        exact hm4Eq
      rw [← hu8, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hpNotOld, Option.or_none]
      exact hmR8Eq
    have hm8_s : (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆
        ed_s.mem (H_s, ext_s) envRaw ⋆ (fun _ => True)) m8 := by
      have h := lcp_sep_of_subMem hmZs hSubZs8; fperm h
    have hLh8 : LkLiveHeapInv rt H8 m8 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm8) hInv8.1.2.2.2.2.2.1
    have hLhS8 : LkLiveHeapInv rt H_s m8 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm8_s) hInvS.1.2.2.2.2.2.1
    have ⟨hAlS8, hSlotS, hMetaS⟩ := lcp_transfer_aligned_meta hLh8 hLhS8 hEnv8 hEnvS
      (by fperm hm8) (by fperm hm8_s) hAl8 hSlot8 hMeta8
    have hAlS4 : V2IndObsEnvTableAligned m4 ed_s lkenv5 :=
      (v2Obs_envTableAligned_iff_mem hEnvS hInvS (by fperm hm4_s)).mpr
        ((v2Obs_envTableAligned_iff_mem hEnvS hInvS hm8_s).mp hAlS8)
    exact ⟨H_s, v2LiveCore_of_twoZone_aligned hEnvS hInvS hAlS4 hSlotS hMetaS.1 hMetaS.2
      (by fperm hm4_s)⟩
  · rw [ite_eq_right hoe] at hRet8 ⊢
    exact ⟨hRet8, fun _ =>
      ⟨H8, v2LiveCore_of_twoZone_aligned hEnv8 hInv8 hAl8 hSlot8 hMeta8.1 hMeta8.2 hm8⟩⟩

private theorem lcp_adRetErr_mono {outErr : BitVec 64} {rc : BitVec 32} {Q1 Q2 : Post [i32]}
    {m : Mem 64} (hQ : ∀ m', Q1 (rc, ()) m' → Q2 (rc, ()) m')
    (h : v2AdRetErr outErr rc Q1 m) : v2AdRetErr outErr rc Q2 m := by
  unfold v2AdRetErr at h ⊢
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_left hoe] at h ⊢
    obtain ⟨old, R, hm, hk⟩ := h
    exact ⟨old, R, hm, fun m' hm' => hQ m' (hk m' hm')⟩
  · rw [ite_eq_right hoe] at h ⊢; exact hQ m h

private theorem lcp_envMem_dom_eq {envRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData} {m1 m2 : Mem 64}
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hEs : ed1.es = ed2.es) (hLen : ed1.slots.length = ed2.slots.length)
    (hm1 : ed1.mem (H1, ext1) envRaw m1) (hm2 : ed2.mem (H2, ext2) envRaw m2) :
    ∀ p, p ∈ m1 ↔ p ∈ m2 := by
  have hCellDom : ∀ {t : Ty} {a : BitVec 64} {v1 v2 : Val t} (ma mb : Mem 64),
      cell (t := t) a v1 ma → cell (t := t) a v2 mb → ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro t a v1 v2 ma mb ha hb p
    have h1 : ma = (scalarToBytes t v1).At a := ha.symm
    have h2 : mb = (scalarToBytes t v2).At a := hb.symm
    have hL1 : (scalarToBytes t v1).length = t.bytes := scalarToBytes_length t v1
    have hL2 : (scalarToBytes t v2).length = t.bytes := scalarToBytes_length t v2
    rw [h1, h2, mem_At_iff, mem_At_iff, hL1, hL2]
  have hCell64Dom : ∀ {a : BitVec 64} {v1 v2 : BitVec 64} (ma mb : Mem 64),
      cell64 a v1 ma → cell64 a v2 mb → ∀ p, p ∈ ma ↔ p ∈ mb :=
    fun ma mb ha hb => hCellDom (t := i64) ma mb ha hb
  have hSepDom : ∀ {A1 A2 B1 B2 : Mem 64 → Prop},
      (∀ (ma mb : Mem 64), A1 ma → A2 mb → ∀ p, p ∈ ma ↔ p ∈ mb) →
      (∀ (ma mb : Mem 64), B1 ma → B2 mb → ∀ p, p ∈ ma ↔ p ∈ mb) →
      ∀ (mA mB : Mem 64), (A1 ⋆ B1) mA → (A2 ⋆ B2) mB → ∀ p, p ∈ mA ↔ p ∈ mB := by
    intro A1 A2 B1 B2 hA hB mA mB hmA hmB p
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hmA
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmB
    rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hA a1 a2 ha1 ha2 p, hB b1 b2 hb1 hb2 p]
  have hFullDom : ∀ {a e1 c1 l1 t1 v1 cl1 g1 e2 c2 l2 t2 v2 cl2 g2 : BitVec 64}
      {q1 tl1 q2 tl2 : BitVec 32} (mA mB : Mem 64),
      lkEnvFullMem a e1 c1 l1 t1 q1 tl1 v1 cl1 g1 mA →
      lkEnvFullMem a e2 c2 l2 t2 q2 tl2 v2 cl2 g2 mB → ∀ p, p ∈ mA ↔ p ∈ mB := by
    intro a e1 c1 l1 t1 v1 cl1 g1 e2 c2 l2 t2 v2 cl2 g2 q1 tl1 q2 tl2 mA mB hmA hmB
    have hA : (cell64 a e1 ⋆ (cell64 (a + 8#64) c1 ⋆ (cell64 (a + 16#64) l1 ⋆
        (cell64 (a + 24#64) t1 ⋆ (cell (t := i32) (a + 32#64) q1 ⋆
        (cell (t := i32) (a + 36#64) tl1 ⋆ (cell64 (a + 40#64) v1 ⋆
        (cell64 (a + 48#64) cl1 ⋆ cell64 (a + 56#64) g1)))))))) mA := by
      unfold lkEnvFullMem lkEnvStructMem at hmA; fperm hmA
    have hB : (cell64 a e2 ⋆ (cell64 (a + 8#64) c2 ⋆ (cell64 (a + 16#64) l2 ⋆
        (cell64 (a + 24#64) t2 ⋆ (cell (t := i32) (a + 32#64) q2 ⋆
        (cell (t := i32) (a + 36#64) tl2 ⋆ (cell64 (a + 40#64) v2 ⋆
        (cell64 (a + 48#64) cl2 ⋆ cell64 (a + 56#64) g2)))))))) mB := by
      unfold lkEnvFullMem lkEnvStructMem at hmB; fperm hmB
    exact hSepDom hCell64Dom (hSepDom hCell64Dom (hSepDom hCell64Dom (hSepDom hCell64Dom
      (hSepDom hCellDom (hSepDom hCellDom (hSepDom hCell64Dom (hSepDom hCell64Dom hCell64Dom)))))))
      mA mB hA hB
  have hSlotsDom : ∀ (base : BitVec 64) (s1 s2 : List LkEnvSlot), s1.length = s2.length →
      ∀ (mA mB : Mem 64), lkEnvSlots base s1 mA → lkEnvSlots base s2 mB →
        ∀ p, p ∈ mA ↔ p ∈ mB := by
    intro base s1; induction s1 generalizing base with
    | nil =>
      intro s2 hl mA mB hmA hmB p; cases s2 with
      | nil =>
        unfold lkEnvSlots at hmA hmB; rw [emp_iff] at hmA hmB; rw [hmA, hmB]
      | cons _ _ => simp at hl
    | cons a1 t1 ih =>
      intro s2 hl mA mB hmA hmB p; cases s2 with
      | nil => simp at hl
      | cons a2 t2 =>
        have hA : (cell64 base a1.name ⋆ (cell64 (base + 8#64) a1.hash ⋆
            (cell64 (base + 16#64) a1.cinfo ⋆ (cell64 (base + 24#64) a1.state ⋆
            lkEnvSlots (base + 32#64) t1)))) mA := by
          unfold lkEnvSlots LkEnvSlot.atPtr at hmA; fperm hmA
        have hB : (cell64 base a2.name ⋆ (cell64 (base + 8#64) a2.hash ⋆
            (cell64 (base + 16#64) a2.cinfo ⋆ (cell64 (base + 24#64) a2.state ⋆
            lkEnvSlots (base + 32#64) t2)))) mB := by
          unfold lkEnvSlots LkEnvSlot.atPtr at hmB; fperm hmB
        exact hSepDom hCell64Dom (hSepDom hCell64Dom (hSepDom hCell64Dom (hSepDom hCell64Dom
          (ih (base + 32#64) t2 (by simp at hl; exact hl))))) mA mB hA hB p
  unfold LkDecodeEnvData.mem at hm1 hm2
  by_cases hes : ed1.es = 0#64
  · have hes2 : ed2.es = 0#64 := hEs ▸ hes
    rw [ite_eq_left hes] at hm1; rw [ite_eq_left hes2] at hm2
    exact hFullDom m1 m2 hm1.2.2 hm2.2.2
  · have hes2 : ed2.es ≠ 0#64 := hEs ▸ hes
    rw [ite_eq_right hes, (hEnv1.2.2 hes).2.2.2.2.2.1] at hm1
    rw [ite_eq_right hes2, (hEnv2.2.2 hes2).2.2.2.2.2.1] at hm2
    have hCapNat : ed1.cap.toNat = ed2.cap.toNat := hm1.1.symm.trans (hLen.trans hm2.1)
    have hM1 : (lkEnvFullMem envRaw ed1.es ed1.cap ed1.len ed1.tombs ed1.qi ed1.tl ed1.ver
        0#64 ed1.upGen ⋆ (lkEnvSlots ed1.es ed1.slots ⋆
        region (ed1.es + BitVec.ofNat 64 (ed1.cap.toNat * 32))
          (allocCap (ed1.cap.toNat * 32) - ed1.cap.toNat * 32))) m1 := by
      have h := hm1.2.2
      change (lkEnvFullMem _ _ _ _ _ _ _ _ _ _ ⋆ lkEnvSlots _ _ ⋆ region _ _) m1 at h
      fperm h
    have hM2 : (lkEnvFullMem envRaw ed2.es ed2.cap ed2.len ed2.tombs ed2.qi ed2.tl ed2.ver
        0#64 ed2.upGen ⋆ (lkEnvSlots ed2.es ed2.slots ⋆
        region (ed2.es + BitVec.ofNat 64 (ed2.cap.toNat * 32))
          (allocCap (ed2.cap.toNat * 32) - ed2.cap.toNat * 32))) m2 := by
      have h := hm2.2.2
      change (lkEnvFullMem _ _ _ _ _ _ _ _ _ _ ⋆ lkEnvSlots _ _ ⋆ region _ _) m2 at h
      fperm h
    exact hSepDom hFullDom
      (hSepDom (fun ma mb ha hb => hSlotsDom ed1.es ed1.slots ed2.slots hLen ma mb ha (hEs ▸ hb))
        (fun ma mb ha hb => by
          obtain ⟨bs1, hl1, rfl⟩ := ha; obtain ⟨bs2, hl2, rfl⟩ := hb
          rw [hCapNat] at hl1; rw [hEs, hCapNat]; intro p; rw [mem_At_iff, mem_At_iff, hl1, hl2]))
      m1 m2 hM1 hM2

private theorem lcp_bytes_eq_of_sep {a : BitVec 64} {bs1 bs2 : List UInt8}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hl : bs1.length = bs2.length) (hfit : bs1.length ≤ 2 ^ 64)
    (h1 : (bytes a bs1 ⋆ R1) m) (h2 : (bytes a bs2 ⋆ R2) m) : bs1 = bs2 := by
  apply List.ext_getElem hl fun i hi1 hi2 => ?_
  obtain ⟨m1, mR1, hu1, hd1, hm1, _⟩ := sep_iff.mp h1
  obtain ⟨m2, mR2, hu2, hd2, hm2, _⟩ := sep_iff.mp h2
  have hAt1 : m1 = bs1.At a := hm1.symm
  have hAt2 : m2 = bs2.At a := hm2.symm
  have hg1 : m1[a + BitVec.ofNat 64 i]? = some (bs1[i]'hi1) := by
    rw [hAt1, ← ExtHashMap.get?_eq_getElem?, get?_At_idx bs1 a i (by omega) hfit,
      List.getElem?_eq_getElem hi1]
  have hg2 : m2[a + BitVec.ofNat 64 i]? = some (bs2[i]'hi2) := by
    rw [hAt2, ← ExtHashMap.get?_eq_getElem?, get?_At_idx bs2 a i (by omega) (by omega),
      List.getElem?_eq_getElem hi2]
  have hmem1 : a + BitVec.ofNat 64 i ∈ m1 :=
    ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hg1])
  have hmem2 : a + BitVec.ofNat 64 i ∈ m2 :=
    ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hg2])
  have hn1 : a + BitVec.ofNat 64 i ∉ mR1 := fun h => by
    have hi : a + BitVec.ofNat 64 i ∈ m1.inter mR1 := ExtHashMap.mem_inter_iff.mpr ⟨hmem1, h⟩
    rw [hd1] at hi; exact absurd hi (by simp)
  have hn2 : a + BitVec.ofNat 64 i ∉ mR2 := fun h => by
    have hi : a + BitVec.ofNat 64 i ∈ m2.inter mR2 := ExtHashMap.mem_inter_iff.mpr ⟨hmem2, h⟩
    rw [hd2] at hi; exact absurd hi (by simp)
  have hmEq1 : m[a + BitVec.ofNat 64 i]? = some (bs1[i]'hi1) := by
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hn1, Option.none_or, hg1]
  have hmEq2 : m[a + BitVec.ofNat 64 i]? = some (bs2[i]'hi2) := by
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hn2, Option.none_or, hg2]
  exact Option.some.inj (hmEq1.symm.trans hmEq2)

private theorem lcp_pm_toBytes_fields {pm1 pm2 : C0PageMeta} (h : pm1.toBytes = pm2.toBytes) :
    pm1.state = pm2.state ∧ pm1.sc_or_ord = pm2.sc_or_ord ∧ bmTo256 pm1.bm = bmTo256 pm2.bm := by
  have hW : ∀ (pm : C0PageMeta),
      let w0 := pm.bm.get 0; let w1 := pm.bm.get 1
      let w2 := pm.bm.get 2; let w3 := pm.bm.get 3
      (pm.toBytes.take 8 = Int.toBytes 8 w0.toInt) ∧
      ((pm.toBytes.drop 8).take 8 = Int.toBytes 8 w1.toInt) ∧
      ((pm.toBytes.drop 16).take 8 = Int.toBytes 8 w2.toInt) ∧
      ((pm.toBytes.drop 24).take 8 = Int.toBytes 8 w3.toInt) ∧
      (pm.toBytes.drop 46 = Int.toBytes 1 pm.state.toInt ++ Int.toBytes 1 pm.sc_or_ord.toInt) := by
    intro pm; rcases pm with ⟨⟨l, hl⟩, np, pp, rp, fc, st, sc⟩
    rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hl
    unfold C0PageMeta.toBytes c0ArrToBytes c0ScalarToBytes C0Arr.get; dsimp only
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have h8 : ∀ w : BitVec 64, (Int.toBytes 8 w.toInt).length = 8 := fun w => Int.toBytes_length 8 _
    have h4 : ∀ w : BitVec 32, (Int.toBytes 4 w.toInt).length = 4 := fun w => Int.toBytes_length 4 _
    have h2 : ∀ w : BitVec 16, (Int.toBytes 2 w.toInt).length = 2 := fun w => Int.toBytes_length 2 _
    have htk : ∀ (xs ys : List UInt8), xs.length = 8 → (xs ++ ys).take 8 = xs :=
      fun xs ys hx => by rw [List.take_append_of_le_length (by omega), ← hx, List.take_length]
    have hdr : ∀ (xs ys : List UInt8) (n : Nat), xs.length ≤ n →
        (xs ++ ys).drop n = ys.drop (n - xs.length) := fun xs ys n hn => by
      rw [List.drop_append, List.drop_of_length_le hn, List.nil_append]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.append_assoc]; exact htk _ _ (h8 _)
    · simp only [List.append_assoc]; rw [hdr _ _ 8 (by rw [h8]; omega), h8]
      simp only [Nat.sub_self, List.drop_zero]; exact htk _ _ (h8 _)
    · simp only [List.append_assoc]
      rw [hdr _ _ 16 (by rw [h8]; omega), h8, hdr _ _ 8 (by rw [h8]; omega), h8]
      simp only [Nat.sub_self, List.drop_zero]; exact htk _ _ (h8 _)
    · simp only [List.append_assoc]
      rw [hdr _ _ 24 (by rw [h8]; omega), h8, hdr _ _ 16 (by rw [h8]; omega), h8,
        hdr _ _ 8 (by rw [h8]; omega), h8]
      simp only [Nat.sub_self, List.drop_zero]; exact htk _ _ (h8 _)
    · simp only [List.append_assoc]
      rw [hdr _ _ 46 (by rw [h8]; omega), h8, hdr _ _ 38 (by rw [h8]; omega), h8,
        hdr _ _ 30 (by rw [h8]; omega), h8, hdr _ _ 22 (by rw [h8]; omega), h8,
        hdr _ _ 14 (by rw [h4]; omega), h4, hdr _ _ 10 (by rw [h4]; omega), h4,
        hdr _ _ 6 (by rw [h4]; omega), h4, hdr _ _ 2 (by rw [h2]; omega), h2]
      simp only [Nat.sub_self, List.drop_zero]
  have ⟨hw01, hw11, hw21, hw31, hst1⟩ := hW pm1
  have ⟨hw02, hw12, hw22, hw32, hst2⟩ := hW pm2
  have hBv64 : ∀ {a b : BitVec 64}, Int.toBytes 8 a.toInt = Int.toBytes 8 b.toInt → a = b := by
    intro a b hab
    have h1 := congrArg (scalarFromBytes i64) hab
    have h2 : scalarFromBytes i64 (Int.toBytes 8 a.toInt) = a :=
      scalarFromBytes_toBytes i64 rfl a
    have h3 : scalarFromBytes i64 (Int.toBytes 8 b.toInt) = b :=
      scalarFromBytes_toBytes i64 rfl b
    exact h2.symm.trans (h1.trans h3)
  have hBv8 : ∀ {a b : BitVec 8}, Int.toBytes 1 a.toInt = Int.toBytes 1 b.toInt → a = b := by
    intro a b hab
    have h1 := congrArg (scalarFromBytes i8) hab
    have h2 : scalarFromBytes i8 (Int.toBytes 1 a.toInt) = a := scalarFromBytes_toBytes i8 rfl a
    have h3 : scalarFromBytes i8 (Int.toBytes 1 b.toInt) = b := scalarFromBytes_toBytes i8 rfl b
    exact h2.symm.trans (h1.trans h3)
  have hstEq : Int.toBytes 1 pm1.state.toInt ++ Int.toBytes 1 pm1.sc_or_ord.toInt =
      Int.toBytes 1 pm2.state.toInt ++ Int.toBytes 1 pm2.sc_or_ord.toInt := by
    rw [← hst1, ← hst2, h]
  have hStB : Int.toBytes 1 pm1.state.toInt = Int.toBytes 1 pm2.state.toInt := by
    have ht := congrArg (List.take 1) hstEq
    rw [List.take_append_of_le_length (by rw [Int.toBytes_length]; omega),
      List.take_append_of_le_length (by rw [Int.toBytes_length]; omega),
      List.take_of_length_le (by rw [Int.toBytes_length]; omega),
      List.take_of_length_le (by rw [Int.toBytes_length]; omega)] at ht
    exact ht
  have hScB : Int.toBytes 1 pm1.sc_or_ord.toInt = Int.toBytes 1 pm2.sc_or_ord.toInt := by
    have hd := congrArg (List.drop 1) hstEq
    have hl1 : (Int.toBytes 1 pm1.state.toInt).length = 1 := Int.toBytes_length 1 _
    have hl2 : (Int.toBytes 1 pm2.state.toInt).length = 1 := Int.toBytes_length 1 _
    rw [List.drop_append, hl1, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append,
      List.drop_append, hl2, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append] at hd
    exact hd
  refine ⟨hBv8 hStB, hBv8 hScB, ?_⟩
  unfold bmTo256
  rw [hBv64 (hw01.symm.trans ((congrArg (List.take 8) h).trans hw02)),
    hBv64 (hw11.symm.trans ((congrArg (fun l => (l.drop 8).take 8) h).trans hw12)),
    hBv64 (hw21.symm.trans ((congrArg (fun l => (l.drop 16).take 8) h).trans hw22)),
    hBv64 (hw31.symm.trans ((congrArg (fun l => (l.drop 24).take 8) h).trans hw32))]

private theorem lcp_region_dom_eq {a : BitVec 64} {n : Nat} {m1 m2 : Mem 64}
    (h1 : region a n m1) (h2 : region a n m2) : ∀ p, p ∈ m1 ↔ p ∈ m2 := by
  intro p
  obtain ⟨bs1, hl1, hm1⟩ := h1; obtain ⟨bs2, hl2, hm2⟩ := h2
  have hAt1 : m1 = bs1.At a := hm1; have hAt2 : m2 = bs2.At a := hm2
  rw [hAt1, hAt2, mem_At_iff, mem_At_iff, hl1, hl2]

private theorem lcp_mheapInv_dom_eq {rt : BitVec 64} {regs1 regs2 : List RegionEntry}
    {live1 live2 : AllocMap} {m1 m2 m : Mem 64} {R1 R2 : Mem 64 → Prop}
    (h1 : MultiHeapInv rt regs1 live1 m1) (h2 : MultiHeapInv rt regs2 live2 m2)
    (hm1 : (Eq m1 ⋆ R1) m) (hm2 : (Eq m2 ⋆ R2) m) : ∀ p, p ∈ m1 ↔ p ∈ m2 := by
  have hSepDom : ∀ {A1 A2 B1 B2 : Mem 64 → Prop},
      (∀ (ma mb : Mem 64), A1 ma → A2 mb → ∀ p, p ∈ ma ↔ p ∈ mb) →
      (∀ (ma mb : Mem 64), B1 ma → B2 mb → ∀ p, p ∈ ma ↔ p ∈ mb) →
      ∀ (mA mB : Mem 64), (A1 ⋆ B1) mA → (A2 ⋆ B2) mB → ∀ p, p ∈ mA ↔ p ∈ mB := by
    intro A1 A2 B1 B2 hA hB mA mB hmA hmB p
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hmA
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmB
    rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hA a1 a2 ha1 ha2 p, hB b1 b2 hb1 hb2 p]
  have hBytesDom : ∀ {a : BitVec 64} {bs1 bs2 : List UInt8}, bs1.length = bs2.length →
      ∀ (ma mb : Mem 64), bytes a bs1 ma → bytes a bs2 mb → ∀ p, p ∈ ma ↔ p ∈ mb :=
    fun {_ bs1 bs2} hl ma mb ha hb =>
      lcp_region_dom_eq ⟨bs1, rfl, ha.symm⟩ ⟨bs2, hl.symm, hb.symm⟩
  have hCellDom : ∀ {t : Ty} {a : BitVec 64} {v1 v2 : Val t} (ma mb : Mem 64),
      cell (t := t) a v1 ma → cell (t := t) a v2 mb → ∀ p, p ∈ ma ↔ p ∈ mb :=
    fun {_ _ _ _} ma mb ha hb =>
      hBytesDom (by simp [Int.toBytes_length]) ma mb ha hb
  have hCell64Dom : ∀ {a : BitVec 64} {v1 v2 : BitVec 64} (ma mb : Mem 64),
      cell64 a v1 ma → cell64 a v2 mb → ∀ p, p ∈ ma ↔ p ∈ mb :=
    fun ma mb ha hb => hCellDom (t := i64) ma mb ha hb
  have hArrDom : ∀ {t : Ty} (a : BitVec 64) (xs1 xs2 : List (Val t)), xs1.length = xs2.length →
      ∀ (ma mb : Mem 64), array (t := t) a xs1 ma → array (t := t) a xs2 mb →
        ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro t a xs1; induction xs1 generalizing a with
    | nil =>
      intro xs2 hl ma mb ha hb p; cases xs2 with
      | nil => unfold array at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
      | cons _ _ => simp at hl
    | cons x1 t1 ih =>
      intro xs2 hl ma mb ha hb p; cases xs2 with
      | nil => simp at hl
      | cons x2 t2 =>
        exact hSepDom hCellDom (ih _ t2 (by simp at hl; exact hl)) ma mb ha hb p
  have hArr64Dom : ∀ (a : BitVec 64) (xs1 xs2 : List (BitVec 64)), xs1.length = xs2.length →
      ∀ (ma mb : Mem 64), array64 a xs1 ma → array64 a xs2 mb → ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro a xs1; induction xs1 generalizing a with
    | nil =>
      intro xs2 hl ma mb ha hb p; cases xs2 with
      | nil => unfold array64 at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
      | cons _ _ => simp at hl
    | cons x1 t1 ih =>
      intro xs2 hl ma mb ha hb p; cases xs2 with
      | nil => simp at hl
      | cons x2 t2 =>
        exact hSepDom hCell64Dom (ih _ t2 (by simp at hl; exact hl)) ma mb ha hb p
  have hArrEq64 : ∀ (a : BitVec 64) (xs1 xs2 : List (BitVec 64)), xs1.length = xs2.length →
      ∀ {G1 G2 : Mem 64 → Prop}, (array64 a xs1 ⋆ G1) m → (array64 a xs2 ⋆ G2) m → xs1 = xs2 := by
    intro a xs1; induction xs1 generalizing a with
    | nil => intro xs2 hl _ _ _ _; cases xs2; rfl; simp at hl
    | cons x1 t1 ih =>
      intro xs2 hl G1 G2 hmA hmB; cases xs2 with
      | nil => simp at hl
      | cons x2 t2 =>
        have hA : (cell64 a x1 ⋆ array64 (a + 8#64) t1 ⋆ G1) m := by
          unfold array64 at hmA; fperm hmA
        have hB : (cell64 a x2 ⋆ array64 (a + 8#64) t2 ⋆ G2) m := by
          unfold array64 at hmB; fperm hmB
        have hx : x1 = x2 := Option.some.inj ((loadVal_cell64 (by fperm hA)).symm.trans
          (loadVal_cell64 (by fperm hB)))
        have ht : t1 = t2 := ih _ t2 (by simp at hl; exact hl) (by fperm hA) (by fperm hB)
        rw [hx, ht]
  have hPmaEq : ∀ (a : BitVec 64) (ps1 ps2 : List C0PageMeta), ps1.length = ps2.length →
      ∀ {G1 G2 : Mem 64 → Prop}, (pageMetaArray a ps1 ⋆ G1) m → (pageMetaArray a ps2 ⋆ G2) m →
        ∀ i (hi1 : i < ps1.length) (hi2 : i < ps2.length),
          (ps1[i]'hi1).toBytes = (ps2[i]'hi2).toBytes := by
    intro a ps1; induction ps1 generalizing a with
    | nil => intro _ _ _ _ _ _ _ hi1; cases hi1
    | cons p1 t1 ih =>
      intro ps2 hl G1 G2 hmA hmB i hi1 hi2; cases ps2 with
      | nil => simp at hl
      | cons p2 t2 =>
        cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          exact lcp_bytes_eq_of_sep (by rw [C0PageMeta.toBytes_length, C0PageMeta.toBytes_length])
            (by rw [C0PageMeta.toBytes_length]; decide)
            (by unfold pageMetaArray pageMetaCell at hmA; fperm hmA)
            (by unfold pageMetaArray pageMetaCell at hmB; fperm hmB)
        | succ i' =>
          dsimp only [List.getElem_cons_succ]
          exact ih (a + 48#64) t2 (by simp at hl; exact hl)
            (by unfold pageMetaArray at hmA; fperm hmA)
            (by unfold pageMetaArray at hmB; fperm hmB) i'
            (by simp at hi1; omega) (by simp at hi2; omega)
  have hPmaDom : ∀ (a : BitVec 64) (ps1 ps2 : List C0PageMeta), ps1.length = ps2.length →
      ∀ (ma mb : Mem 64), pageMetaArray a ps1 ma → pageMetaArray a ps2 mb →
        ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro a ps1; induction ps1 generalizing a with
    | nil =>
      intro ps2 hl ma mb ha hb p; cases ps2 with
      | nil => unfold pageMetaArray at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
      | cons _ _ => simp at hl
    | cons p1 t1 ih =>
      intro ps2 hl ma mb ha hb p; cases ps2 with
      | nil => simp at hl
      | cons p2 t2 =>
        exact hSepDom (hBytesDom (by rw [C0PageMeta.toBytes_length, C0PageMeta.toBytes_length]))
          (ih (a + 48#64) t2 (by simp at hl; exact hl)) ma mb ha hb p
  have hSlabDom : ∀ (base : BitVec 64) (stride : Nat) (bm : BitVec 256) (n : Nat),
      ∀ (ma mb : Mem 64), slabSlots base stride bm n ma → slabSlots base stride bm n mb →
        ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro base stride bm n; induction n with
    | zero => intro ma mb ha hb p; unfold slabSlots at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
    | succ k ih =>
      intro ma mb ha hb
      refine hSepDom ih (fun x y hx hy p => ?_) ma mb ha hb
      by_cases hb0 : bm.getLsbD k = true
      · rw [ite_eq_left hb0] at hx hy; exact lcp_region_dom_eq hx hy p
      · rw [ite_eq_right hb0] at hx hy; rw [emp_iff] at hx hy; rw [hx, hy]
  have hDataDom : ∀ (db : BitVec 64) (ps1 ps2 : List C0PageMeta) (n : Nat),
      ps1.length = ps2.length → n ≤ ps1.length →
      (∀ i (hi1 : i < ps1.length) (hi2 : i < ps2.length),
        (ps1[i]'hi1).toBytes = (ps2[i]'hi2).toBytes) →
      ∀ (ma mb : Mem 64), dataPagesMem db ps1 n ma → dataPagesMem db ps2 n mb →
        ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro db ps1 ps2 n hl hn hEq; induction n with
    | zero => intro ma mb ha hb p; unfold dataPagesMem at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
    | succ k ih =>
      intro ma mb ha hb
      have hk1 : k < ps1.length := by omega
      have hk2 : k < ps2.length := by omega
      have ⟨hSt, hSc, hBm⟩ := lcp_pm_toBytes_fields (hEq k hk1 hk2)
      refine hSepDom (ih (by omega)) (fun x y hx hy p => ?_) ma mb ha hb
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2] at hy
      dsimp only [Option.getD] at hx hy
      have hPmSame : pageMem db k (ps1[k]'hk1) = pageMem db k (ps2[k]'hk2) := by
        unfold pageMem; simp only [hSt, hSc, hBm]
      rw [hPmSame] at hx; unfold pageMem at hx hy
      by_cases hf : (ps2[k]'hk2).state = pageFree
      · rw [ite_eq_left hf] at hx hy; exact lcp_region_dom_eq hx hy p
      · rw [ite_eq_right hf] at hx hy
        by_cases hs : (ps2[k]'hk2).state = pageSlab
        · rw [ite_eq_left hs] at hx hy
          exact hSepDom (hSlabDom _ _ _ _) (fun _ _ => lcp_region_dom_eq) x y hx hy p
        · rw [ite_eq_right hs] at hx hy; rw [emp_iff] at hx hy; rw [hx, hy]
  rcases h1 with ⟨st1, hWf1, _, _, hM1⟩
  rcases h2 with ⟨st2, hWf2, _, _, hM2⟩
  have hFull1 : (mheapMem rt st1 ⋆ R1) m :=
    sep_mono (fun _ h => h ▸ hM1) hm1
  have hFull2 : (mheapMem rt st2 ⋆ R2) m :=
    sep_mono (fun _ h => h ▸ hM2) hm2
  have hLenBv : BitVec.ofNat 64 st1.regs.length = BitVec.ofNat 64 st2.regs.length :=
    Option.some.inj ((loadVal_cell64 (by unfold mheapMem at hFull1; fperm hFull1)).symm.trans
      (loadVal_cell64 (by unfold mheapMem at hFull2; fperm hFull2)))
  have hLenEq : st1.regs.length = st2.regs.length := by
    have h := congrArg BitVec.toNat hLenBv
    have h1lt : st1.regs.length < 2 ^ 64 := by have := hWf1.1; unfold mheapMaxRegions at this; omega
    have h2lt : st2.regs.length < 2 ^ 64 := by have := hWf2.1; unfold mheapMaxRegions at this; omega
    simpa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] using h
  have hHsEq : st1.heaps = st2.heaps := hArrEq64 _ st1.heaps st2.heaps
    (hWf1.2.1.trans hWf2.2.1.symm) (by unfold mheapMem at hFull1; fperm hFull1)
    (by unfold mheapMem at hFull2; fperm hFull2)
  have hBsEq : st1.bases = st2.bases := hArrEq64 _ st1.bases st2.bases
    (hWf1.2.2.1.trans hWf2.2.2.1.symm) (by unfold mheapMem at hFull1; fperm hFull1)
    (by unfold mheapMem at hFull2; fperm hFull2)
  have hEsEq : st1.ends = st2.ends := hArrEq64 _ st1.ends st2.ends
    (hWf1.2.2.2.1.trans hWf2.2.2.2.1.symm) (by unfold mheapMem at hFull1; fperm hFull1)
    (by unfold mheapMem at hFull2; fperm hFull2)
  have hRegsDom : ∀ (rs1 rs2 : List RegionEntry), rs1.length = rs2.length →
      (∀ i (hi1 : i < rs1.length) (hi2 : i < rs2.length),
        (rs1[i]'hi1).h = (rs2[i]'hi2).h ∧ (rs1[i]'hi1).base = (rs2[i]'hi2).base ∧
        (rs1[i]'hi1).cap = (rs2[i]'hi2).cap) →
      ∀ (ma mb : Mem 64) {G1 G2 : Mem 64 → Prop},
        regionsMem rs1 ma → regionsMem rs2 mb →
        (Eq ma ⋆ G1) m → (Eq mb ⋆ G2) m → ∀ p, p ∈ ma ↔ p ∈ mb := by
    intro rs1; induction rs1 with
    | nil =>
      intro rs2 hl _ ma mb _ _ ha hb _ _ p; cases rs2 with
      | nil => unfold regionsMem at ha hb; rw [emp_iff] at ha hb; rw [ha, hb]
      | cons _ _ => simp at hl
    | cons r1 t1 ih =>
      intro rs2 hl hAll ma mb G1 G2 ha hb hmA hmB; cases rs2 with
      | nil => simp at hl
      | cons r2 t2 =>
        obtain ⟨hHeq, hBeq, hCeq⟩ := hAll 0 (by simp) (by simp)
        dsimp only [List.getElem_cons_zero] at hHeq hBeq hCeq
        obtain ⟨a1, b1, hu1, hd1, ha1, hb1⟩ := sep_iff.mp ha
        obtain ⟨a2, b2, hu2, hd2, ha2, hb2⟩ := sep_iff.mp hb
        have hma : (Eq a1 ⋆ (Eq b1 ⋆ G1)) m := by
          obtain ⟨x, y, hux, hdx, rfl, hy⟩ := sep_iff.mp hmA
          have h' := sep_iff.mpr ⟨a1.union b1, y, hu1.symm ▸ hux, hu1.symm ▸ hdx,
            sep_iff.mpr ⟨a1, b1, rfl, hd1, rfl, rfl⟩, hy⟩
          fperm h'
        have hmb : (Eq a2 ⋆ (Eq b2 ⋆ G2)) m := by
          obtain ⟨x, y, hux, hdx, rfl, hy⟩ := sep_iff.mp hmB
          have h' := sep_iff.mpr ⟨a2.union b2, y, hu2.symm ▸ hux, hu2.symm ▸ hdx,
            sep_iff.mpr ⟨a2, b2, rfl, hd2, rfl, rfl⟩, hy⟩
          fperm h'
        have hAdom : ∀ p, p ∈ a1 ↔ p ∈ a2 := by
          rcases ha1 with ⟨hs1, hAwf1, _, hHm1⟩
          rcases ha2 with ⟨hs2, hAwf2, _, hHm2⟩
          rcases hAwf1.1.1 with ⟨hPb1, hPc1, _, _, _, _, _, hNp1, _, _, hMt1, hDb1, hDe1, hPl1,
            hBh1, hSh1⟩
          rcases hAwf2.1.1 with ⟨hPb2, hPc2, _, _, _, _, _, hNp2, _, _, hMt2, hDb2, hDe2, hPl2,
            hBh2, hSh2⟩
          have hPb : hs1.poolBase = hs2.poolBase := hPb1.trans (hBeq.trans hPb2.symm)
          have hPc : hs1.poolCap = hs2.poolCap := hPc1.trans (hCeq.trans hPc2.symm)
          have hHd : hs1.hdrAddr = hs2.hdrAddr := by
            unfold HeapState.hdrAddr HeapState.prefixPad; rw [hPb]
          have hNp : hs1.numPages = hs2.numPages := by rw [hNp1, hNp2, hBeq, hCeq]
          have hMt : hs1.metaAddr = hs2.metaAddr := by
            change hs1.hdr.meta_ptr = hs2.hdr.meta_ptr; rw [hMt1, hMt2, hHeq]
          have hDb : hs1.dataBase = hs2.dataBase := by
            change hs1.hdr.data_base = hs2.hdr.data_base; rw [hDb1, hDb2, hHeq, hNp]
          have hDe : hs1.dataEnd = hs2.dataEnd := by
            change hs1.hdr.data_end = hs2.hdr.data_end; rw [hDe1, hDe2, hHeq, hNp]
          have hPl : hs1.pages.length = hs2.pages.length := hPl1.trans (hNp.trans hPl2.symm)
          have hPmEq : ∀ i (hi1 : i < hs1.pages.length) (hi2 : i < hs2.pages.length),
              (hs1.pages[i]'hi1).toBytes = (hs2.pages[i]'hi2).toBytes :=
            hPmaEq hs1.metaAddr hs1.pages hs2.pages hPl
              (by have h := sep_mono (fun _ hx => hx ▸ hHm1) hma; unfold heapMem at h; fperm h)
              (by have h := sep_mono (fun _ hx => hx ▸ hHm2) hmb; unfold heapMem at h
                  rw [← hMt] at h; fperm h)
          unfold heapMem at hHm1 hHm2
          rw [hPb, show hs1.prefixPad = hs2.prefixPad from by unfold HeapState.prefixPad; rw [hPb],
            hHd, hMt, hDb, hDe,
            show hs1.tailSlack = hs2.tailSlack from by
              unfold HeapState.tailSlack HeapState.prefixPad; rw [hPb, hPc, hNp], hPl] at hHm1
          have hH1R : (region hs2.poolBase hs2.prefixPad ⋆ (bytes hs2.hdrAddr hs1.hdr.toBytes ⋆
              (array (t := i32) (hs2.hdrAddr + 80#64) hs1.buddyHeads ⋆
              (array (t := i32) (hs2.hdrAddr + 176#64) hs1.slabHeads ⋆
              (cell (t := i32) (hs2.hdrAddr + 268#64) hs1.flags ⋆
              (pageMetaArray hs2.metaAddr hs1.pages ⋆
              (dataPagesMem hs2.dataBase hs1.pages hs2.pages.length ⋆
              region hs2.dataEnd hs2.tailSlack))))))) a1 := by fperm hHm1
          have hH2R : (region hs2.poolBase hs2.prefixPad ⋆ (bytes hs2.hdrAddr hs2.hdr.toBytes ⋆
              (array (t := i32) (hs2.hdrAddr + 80#64) hs2.buddyHeads ⋆
              (array (t := i32) (hs2.hdrAddr + 176#64) hs2.slabHeads ⋆
              (cell (t := i32) (hs2.hdrAddr + 268#64) hs2.flags ⋆
              (pageMetaArray hs2.metaAddr hs2.pages ⋆
              (dataPagesMem hs2.dataBase hs2.pages hs2.pages.length ⋆
              region hs2.dataEnd hs2.tailSlack))))))) a2 := by fperm hHm2
          exact hSepDom (fun _ _ => lcp_region_dom_eq)
            (hSepDom (hBytesDom (bs1 := hs1.hdr.toBytes) (bs2 := hs2.hdr.toBytes)
                (by rw [C0HeapHdr.toBytes_length, C0HeapHdr.toBytes_length]))
              (hSepDom (hArrDom _ _ _ (hBh1.trans hBh2.symm))
                (hSepDom (hArrDom _ _ _ (hSh1.trans hSh2.symm))
                  (hSepDom hCellDom
                    (hSepDom (hPmaDom _ _ _ hPl)
                      (hSepDom (hDataDom _ _ _ hs2.pages.length hPl (Nat.le_of_eq hPl.symm) hPmEq)
                        (fun _ _ => lcp_region_dom_eq))))))) a1 a2 hH1R hH2R
        have hBdom := ih t2 (by simp at hl; exact hl)
          (fun i hi1 hi2 => hAll (i + 1) (by simp; omega) (by simp; omega)) b1 b2 hb1 hb2
          (by fperm hma) (by fperm hmb)
        intro p
        rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
          ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hAdom p, hBdom p]
  have hRegEq : ∀ i (hi1 : i < st1.regs.length) (hi2 : i < st2.regs.length),
      (st1.regs[i]'hi1).h = (st2.regs[i]'hi2).h ∧
      (st1.regs[i]'hi1).base = (st2.regs[i]'hi2).base ∧
      (st1.regs[i]'hi1).cap = (st2.regs[i]'hi2).cap := by
    intro i hi1 hi2
    have h1i := hWf1.2.2.2.2.2.2.2 i hi1; have h2i := hWf2.2.2.2.2.2.2.2 i hi2
    have hH : (st1.regs[i]'hi1).h = (st2.regs[i]'hi2).h :=
      h1i.2.1.symm.trans ((congrArg (fun l => l.getD i 0#64) hHsEq).trans h2i.2.1)
    have hB : (st1.regs[i]'hi1).base = (st2.regs[i]'hi2).base :=
      h1i.2.2.1.symm.trans ((congrArg (fun l => l.getD i 0#64) hBsEq).trans h2i.2.2.1)
    have hEnd : (st1.regs[i]'hi1).base + BitVec.ofNat 64 (st1.regs[i]'hi1).cap =
        (st2.regs[i]'hi2).base + BitVec.ofNat 64 (st2.regs[i]'hi2).cap :=
      h1i.2.2.2.symm.trans ((congrArg (fun l => l.getD i 0#64) hEsEq).trans h2i.2.2.2)
    have hCap : (st1.regs[i]'hi1).cap = (st2.regs[i]'hi2).cap := by
      rw [hB] at hEnd
      have hBv : BitVec.ofNat 64 (st1.regs[i]'hi1).cap = BitVec.ofNat 64 (st2.regs[i]'hi2).cap := by
        bv_omega
      have hFit1 : (st1.regs[i]'hi1).cap < 2 ^ 64 := by have := h1i.1.2.2.2.1; omega
      have hFit2 : (st2.regs[i]'hi2).cap < 2 ^ 64 := by have := h2i.1.2.2.2.1; omega
      have hN := congrArg BitVec.toNat hBv
      simpa [Nat.mod_eq_of_lt hFit1, Nat.mod_eq_of_lt hFit2] using hN
    exact ⟨hH, hB, hCap⟩
  unfold mheapMem at hM1 hM2
  obtain ⟨mHdr1, mRg1, hu1, hd1, hmHdr1, hmRg1⟩ := sep_iff.mp (by fperm hM1 :
    ((cell64 rt (BitVec.ofNat 64 st1.regs.length) ⋆
      (cell64 (rt + 8#64) (BitVec.ofNat 64 st1.active) ⋆
      (array64 (rt + 16#64) st1.heaps ⋆ (array64 (rt + 528#64) st1.bases ⋆
      array64 (rt + 1040#64) st1.ends)))) ⋆ regionsMem st1.regs) m1)
  obtain ⟨mHdr2, mRg2, hu2, hd2, hmHdr2, hmRg2⟩ := sep_iff.mp (by fperm hM2 :
    ((cell64 rt (BitVec.ofNat 64 st2.regs.length) ⋆
      (cell64 (rt + 8#64) (BitVec.ofNat 64 st2.active) ⋆
      (array64 (rt + 16#64) st2.heaps ⋆ (array64 (rt + 528#64) st2.bases ⋆
      array64 (rt + 1040#64) st2.ends)))) ⋆ regionsMem st2.regs) m2)
  have hHdrDom : ∀ p, p ∈ mHdr1 ↔ p ∈ mHdr2 :=
    hSepDom hCell64Dom (hSepDom hCell64Dom
      (hSepDom (hArr64Dom _ _ _ (hWf1.2.1.trans hWf2.2.1.symm))
        (hSepDom (hArr64Dom _ _ _ (hWf1.2.2.1.trans hWf2.2.2.1.symm))
          (hArr64Dom _ _ _ (hWf1.2.2.2.1.trans hWf2.2.2.2.1.symm))))) mHdr1 mHdr2 hmHdr1 hmHdr2
  have hRgDom : ∀ p, p ∈ mRg1 ↔ p ∈ mRg2 :=
    hRegsDom st1.regs st2.regs hLenEq hRegEq mRg1 mRg2 hmRg1 hmRg2
      (by obtain ⟨_, y, hux, hdx, rfl, hy⟩ := sep_iff.mp hm1
          have h := sep_iff.mpr ⟨mHdr1.union mRg1, y, hu1.symm ▸ hux, hu1.symm ▸ hdx,
            sep_iff.mpr ⟨mHdr1, mRg1, rfl, hd1, rfl, rfl⟩, hy⟩; fperm h)
      (by obtain ⟨_, y, hux, hdx, rfl, hy⟩ := sep_iff.mp hm2
          have h := sep_iff.mpr ⟨mHdr2.union mRg2, y, hu2.symm ▸ hux, hu2.symm ▸ hdx,
            sep_iff.mpr ⟨mHdr2, mRg2, rfl, hd2, rfl, rfl⟩, hy⟩; fperm h)
  intro p
  rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
    ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hHdrDom p, hRgDom p]

private theorem lcp_clean_preserves_cell64 {rt envRaw a v : BitVec 64}
    {H6 H6c : LkHeapMap} {ext6 ext6c : AllocMap} {ed5 ed6c : LkDecodeEnvData}
    {slotsF : List LkEnvSlot} {regs0 regs1 : List RegionEntry} {live0 : AllocMap}
    {R6 : Mem 64 → Prop} {m6 m7 mRest0 : Mem 64}
    (hEnv5 : sfSafeEnvInv (H6, ext6) envRaw ed5)
    (hEnv6c : sfSafeEnvInv (H6c, ext6c) envRaw ed6c)
    (hm6_5 : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext6 ⋆ ed5.mem (H6, ext6) envRaw ⋆
      cell64 a v ⋆ R6) m6)
    (hPin0 : (MultiHeapInv rt regs0 live0 ⋆ ed6c.mem (H6c, ext6c) envRaw ⋆ Eq mRest0) m6)
    (hPin1 : (MultiHeapInv rt regs1 live0 ⋆
      ({ ed6c with slots := slotsF } : LkDecodeEnvData).mem (H6c, ext6c) envRaw ⋆ Eq mRest0) m7) :
    loadVal m7 i64 a = some v := by
  have ⟨hEs, _, _, hSlots⟩ := v2ObsWire_mem_envData_eq hEnv5 hEnv6c
    (by fperm hm6_5) (by fperm hPin0)
  obtain ⟨mTz6, mRest6x, hu6x, hd6x, hmTz6, hmRest6x⟩ := sep_iff.mp (by fperm hm6_5 :
    (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext6 ⋆
      (ed5.mem (H6, ext6) envRaw ⋆ cell64 a v ⋆ R6)) m6)
  obtain ⟨_, hmTz6Core⟩ := hmTz6
  obtain ⟨mZc6, mPer6, huZc, hdZc, hmZc6, hmPer6⟩ := sep_iff.mp hmTz6Core
  rcases hmZc6 with ⟨regs6, live6, rm6, addrs6, dsRest6, dsCap6, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hmZcMem⟩
  have hmW6 : (MultiHeapInv rt regs6 live6 ⋆
      (ed5.mem (H6, ext6) envRaw ⋆ (cell64 a v ⋆
        (R6 ⋆ LkPersistMem LkPersistMap.empty ⋆ lkRtMetaMem rt rm6 ⋆
         lkDelStackMem rm6 [] dsRest6 dsCap6 ⋆ lkHeapObjsMem H6 addrs6 ⋆
         lkHeapObjsMem LkHeapMap.empty [])))) m6 := by
    have h0 := sep_iff.mpr ⟨mZc6, mPer6, huZc, hdZc, hmZcMem, hmPer6⟩
    have h1 := sep_iff.mpr ⟨mTz6, mRest6x, hu6x, hd6x, h0, hmRest6x⟩
    fperm h1
  obtain ⟨mMh6, mRest6, hu6, hd6, hmMh6, hmRest6⟩ := sep_iff.mp hmW6
  obtain ⟨mE5, mRest6b, hu6b, hd6b, hmE5, hmRest6b⟩ := sep_iff.mp hmRest6
  obtain ⟨mCell, mRest6c, huC, hdC, hmCell, _⟩ := sep_iff.mp hmRest6b
  obtain ⟨mMh0, mE0Rest, hu0, hd0, hmMh0, hmE0Rest⟩ := sep_iff.mp (by fperm hPin0 :
    (MultiHeapInv rt regs0 live0 ⋆ (ed6c.mem (H6c, ext6c) envRaw ⋆ Eq mRest0)) m6)
  obtain ⟨mE0, mR0, huE0, hdE0, hmE0, rfl⟩ := sep_iff.mp hmE0Rest
  have hMhDom : ∀ p, p ∈ mMh0 ↔ p ∈ mMh6 :=
    lcp_mheapInv_dom_eq hmMh0 hmMh6
      (sep_iff.mpr ⟨mMh0, mE0Rest, hu0, hd0, rfl, rfl⟩)
      (sep_iff.mpr ⟨mMh6, mRest6, hu6, hd6, rfl, rfl⟩)
  have hEDom : ∀ p, p ∈ mE0 ↔ p ∈ mE5 :=
    lcp_envMem_dom_eq hEnv6c hEnv5 hEs.symm (congrArg List.length hSlots.symm) hmE0 hmE5
  have hCellInR0 : ∀ (p : BitVec 64) (b : UInt8), mCell[p]? = some b → mRest0[p]? = some b := by
    intro p b hp
    have hpC : p ∈ mCell := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
    have hpRb : p ∈ mRest6b := by
      rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hpC
    have hpR6 : p ∈ mRest6 := by
      rw [← hu6b, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hpRb
    have hNotMh6 : p ∉ mMh6 := fun hm => by
      have hi : p ∈ mMh6.inter mRest6 := ExtHashMap.mem_inter_iff.mpr ⟨hm, hpR6⟩
      rw [hd6] at hi; exact absurd hi (by simp)
    have hNotE5 : p ∉ mE5 := fun hm => by
      have hi : p ∈ mE5.inter mRest6b := ExtHashMap.mem_inter_iff.mpr ⟨hm, hpRb⟩
      rw [hd6b] at hi; exact absurd hi (by simp)
    have hNotC : p ∉ mRest6c := fun hm => by
      have hi : p ∈ mCell.inter mRest6c := ExtHashMap.mem_inter_iff.mpr ⟨hpC, hm⟩
      rw [hdC] at hi; exact absurd hi (by simp)
    have hNotMh0 : p ∉ mMh0 := fun hm => hNotMh6 ((hMhDom p).mp hm)
    have hNotE0 : p ∉ mE0 := fun hm => hNotE5 ((hEDom p).mp hm)
    have hm6Eq : m6[p]? = some b := by
      have h1 : mRest6b[p]? = some b := by
        rw [← huC, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hNotC, Option.none_or, hp]
      have h2 : mRest6[p]? = some b := by
        rw [← hu6b, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hNotE5, Option.or_none, h1]
      rw [← hu6, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotMh6, Option.or_none, h2]
    rw [← hu0, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hNotMh0, Option.or_none,
      ← huE0, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hNotE0, Option.or_none] at hm6Eq
    exact hm6Eq
  exact loadVal_cell64 (by
    obtain ⟨mMh1, mE1R, hu1, hd1, _, hmE1R⟩ := sep_iff.mp (by fperm hPin1 :
      (MultiHeapInv rt regs1 live0 ⋆
        (({ ed6c with slots := slotsF } : LkDecodeEnvData).mem (H6c, ext6c) envRaw ⋆
          Eq mRest0)) m7)
    obtain ⟨mE1, mR1, huE1, hdE1, _, rfl⟩ := sep_iff.mp hmE1R
    have hSub7 : ∀ (p : BitVec 64) (b : UInt8), mCell[p]? = some b → m7[p]? = some b := by
      intro p b hp
      have hr0 := hCellInR0 p b hp
      have hpR0 : p ∈ mRest0 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hr0])
      have hNotE1 : p ∉ mE1 := fun hm => by
        have hi : p ∈ mE1.inter mRest0 := ExtHashMap.mem_inter_iff.mpr ⟨hm, hpR0⟩
        rw [hdE1] at hi; exact absurd hi (by simp)
      have hpE1R : p ∈ mE1R := by
        rw [← huE1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hpR0
      have hNotMh1 : p ∉ mMh1 := fun hm => by
        have hi : p ∈ mMh1.inter mE1R := ExtHashMap.mem_inter_iff.mpr ⟨hm, hpE1R⟩
        rw [hd1] at hi; exact absurd hi (by simp)
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotMh1, Option.or_none,
        ← huE1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotE1, Option.or_none, hr0]
    exact lcp_sep_of_subMem hmCell hSub7)

public section

theorem lcp_stage6_fin_of_expose
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {st rt pool envRaw outErr : BitVec 64} {lkenv5 : LkEnv}
    {Q_safe : Post [i32]} {m5 : Mem 64}
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
        sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧
        v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
        (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDestSafe : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_destroy"
      lkV2IndDestroySpec)
    (hConj : v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hEnvAt5 : loadVal m5 i64 (st + 16#64) = some envRaw)
    (hAt5 : V2LiveCoreEnvAt rt st lkenv5 m5)
    (hExp6 : v2AdStage6
      (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) rt pool)
      st rt envRaw outErr Q_safe 0#32 m5) :
    v2AdStage6 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m4)) 0#32 m5 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  unfold v2AdStage6 at hExp6 ⊢
  rw [ite_eq_left rfl] at hExp6 ⊢
  obtain ⟨Q_cr, hCR_e, hkCR⟩ := hExp6
  dsimp only [Γe, lcp_exposeEnv] at hCR_e
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hCR_e
  rcases hCR_e with ⟨envRaw5, stRaw5, lh5, ln5, nparams5, indName5, indConst5, ngPfx5, ngIdx5,
    nindices5, levels5, recNm5, mC5, nMin5, tmpFv5, lparams5, origTy5, ctors5, elimLvl5,
    nIdxInit5, mMaj5, nAdd5, tmpErr5, isK5, hasLE5, params5, ta5, minors5, ti5, ui5, bu5, uv5,
    vv5, xs5, indices5, added5, rulesArr5, lctxN5, H5, ext5, ed5, td5, rest5, indNm5, recNmV5,
    pfxNm5, mCFid5, indConstE5, lvlUs5, ctorList5, F5, hCR⟩
  rcases hCR with ⟨hst192, hst2352, hnpLe, hniLe, hnMinLe, hctLe, hparL, htaL, hminL, htiL, huiL,
    hbuL, huvL, hvvL, hxsL, hidxL, haddL, hrulL, hngB, hArOk, hIndNm5, hIndNmR5, hCtors5,
    hCtorsR5, hIc5, hIcR5, hPfx5, hRn5, hRnR5, hLv5, hLvDb5, hLvR5, hMc5, hMcR5, hPar5, hMin5,
    hPre5, hQCR⟩
  have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
  have hEnvEq5 : envRaw5 = envRaw := Option.some.inj
    ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5)).symm.trans
      hEnvAt5)
  subst envRaw5
  have hLh5 : LkLiveHeapInv rt H5 m5 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨hAl5, hSlot5, hMeta5⟩ := hAt5 envRaw H5 ext5 ed5 _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5) hLh5 hPre5.2.2.2.1
    (by unfold v2IndTcSliceMem at hm5; fperm hm5)
  refine ⟨_, v2LiveCore_checkRec_of_canon deps api hL2Sub ro hL1Le hB128 hst192 hst2352 hnpLe hniLe
    hnMinLe hctLe hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL haddL hrulL hngB hArOk
    hIndNm5 hIndNmR5 hCtors5 hCtorsR5 hIc5 hIcR5 hPfx5 hRn5 hRnR5 hLv5 hLvDb5 hLvR5 hMc5 hMcR5
    hPar5 hMin5 hPre5 hAl5 hSlot5, fun ⟨rc6, ()⟩ m6 ⟨te6, ng6, ta6, ti6, bu6, H6, ext6, td6,
    hta6, hti6, hbu6, hng6, hLe56, hKeep56, hPre6, hAl6, hSlot6⟩ => ?_⟩
  have hFin6_e : v2AdFin Γe st rt envRaw outErr Q_safe rc6 m6 :=
    hkCR (rc6, ()) m6 (hQCR rc6 te6 ng6 ta6 ti6 bu6 H6 ext6 td6 m6 hta6 hti6 hbu6 hng6
      hLe56 hKeep56 hPre6)
  unfold v2AdFin at hFin6_e ⊢; dsimp only at hFin6_e ⊢
  by_cases hrc6 : rc6 = 0#32
  · rw [ite_eq_left hrc6] at hFin6_e ⊢
    obtain ⟨p1, Fp1, hmp1, nadd, Fna, hmna, Q_cl, hCL_e, hkCL⟩ := hFin6_e
    dsimp only [Γe, lcp_exposeEnv] at hCL_e
    rw [dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hCL_e
    rcases hCL_e with ⟨H6c, ext6c, R6c, ed6c, nms6, F6c, hEnv6c, hAr6c, hInv6c, hnumLe, hfit,
      hNmsOk, _, hm6c, hQCL⟩
    have hm6 := hPre6.2.2.2.2.2.2.2.2.2.2.2
    have hLh6 : LkLiveHeapInv rt H6 m6 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm6) hPre6.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hLh6c : LkLiveHeapInv rt H6c m6 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm6c) hInv6c.1.2.2.2.2.2.1
    have ⟨hAl6c, hSlot6c, hMeta6c⟩ := lcp_transfer_aligned_meta hLh6 hLh6c hPre6.2.2.2.1 hEnv6c
      (by unfold v2IndTcSliceMem at hm6; fperm hm6) (by fperm hm6c) hAl6 hSlot6 hMeta5
    refine ⟨p1, Fp1, hmp1, nadd, Fna, hmna, _,
      v2LiveCore_cleanInductBlock_of_canon deps api hL2Sub ro hL1Le hB128 hEnv6c hAr6c hInv6c
        hnumLe hfit hNmsOk hm6c hAl6c hSlot6c,
      fun r7 m7 ⟨slotsF, _, hBag7, hEs7, hEnv7, hAr7, hm7_c, hAl7, hSlot7,
        regs0, regs1, live0, mRest0, hPin0, hPin1⟩ => ?_⟩
    have hDest_e : v2Call0 Γe "lk_v2_ind_destroy" [i64, i32] (st, 0#32, ())
        (v2AdRetErr outErr 0#32 Q_safe) m7 :=
      hkCL r7 m7 (hQCL r7.1 { ed6c with slots := slotsF } m7 hBag7 hEs7 hEnv7 hAr7 hm7_c)
    obtain ⟨Q_d, hD_e, hkD⟩ := hDest_e
    dsimp only [Γe, lcp_exposeEnv] at hD_e
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hD_e
    rcases hD_e with ⟨rt7, pool7, envRaw7, tcSt7, hooks7, lparams7, nparams7, indType7, indName7,
      origTy7, ctors7, nctors7, levels7, indConst7, resLvl7, elimLvl7, recNm7, isNz7, isImp7,
      isK7, hasPrj7, hasEta7, hasLE7, isRec7, tmpErr7, lh7, ln7, ngPfx7, ngIdx7, nPInit7, nIdx7,
      nIdxInit7, mMaj7, mC7, nMin7, nAdd7, tmpFv7, params7, indices7, minors7, added7, seen7, ta7,
      ti7, ui7, bu7, uv7, vv7, xs7, rulesArr7, stCap7, H7, ext7, R7, ed7', F7, hD⟩
    rcases hD with ⟨hstNe7, hcap4952, hstFit7, hextSt7, hpL7, hiL7, hmL7, haL7, hsL7, htaL7,
      htiL7, huiL7, hbL7, huL7, hvL7, hxL7, hrL7, hnMin7, hnIdx7, hnP7, hnAdd7, hRb7, hEnv7',
      hAr7', hInv7', hFr7', hFrEr7', hm7', hQD⟩
    have hRtAt7 : loadVal m7 i64 st = some rt :=
      lcp_clean_preserves_cell64 hPre6.2.2.2.1 hEnv6c
        (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6) hPin0 hPin1
    have hEnvAt7 : loadVal m7 i64 (st + 16#64) = some envRaw :=
      lcp_clean_preserves_cell64 hPre6.2.2.2.1 hEnv6c
        (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6) hPin0 hPin1
    have hRtEq : rt7 = rt := Option.some.inj ((loadVal_cell64 (by
      unfold v2IndStHdrMem at hm7'; fperm hm7')).symm.trans hRtAt7)
    have hEnvEq7 : envRaw7 = envRaw := Option.some.inj ((loadVal_cell64 (by
      unfold v2IndStHdrMem at hm7'; fperm hm7')).symm.trans hEnvAt7)
    subst rt7; subst envRaw7
    have hLh7c : LkLiveHeapInv rt H6c m7 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm7_c) hInv6c.1.2.2.2.2.2.1
    have hLh7 : LkLiveHeapInv rt H7 m7 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm7') hInv7'.1.2.2.2.2.2.1
    have ⟨hAl7', hSlot7', hMeta7'⟩ := lcp_transfer_aligned_meta hLh7c hLh7 hEnv7 hEnv7'
      (by fperm hm7_c) (by fperm hm7') hAl7 hSlot7 hMeta6c
    have hD_safe : Γc "lk_v2_ind_destroy" [i64, i32] [] (st, 0#32, ()) m7 Q_d
        (fun _ _ _ _ => False) :=
      hDestSafe (st, 0#32, ()) m7 Q_d (fun _ _ _ _ => False)
        ⟨rt, pool7, envRaw, tcSt7, hooks7, lparams7, nparams7, indType7, indName7, origTy7,
          ctors7, nctors7, levels7, indConst7, resLvl7, elimLvl7, recNm7, isNz7, isImp7, isK7,
          hasPrj7, hasEta7, hasLE7, isRec7, tmpErr7, lh7, ln7, ngPfx7, ngIdx7, nPInit7, nIdx7,
          nIdxInit7, mMaj7, mC7, nMin7, nAdd7, tmpFv7, params7, indices7, minors7, added7, seen7,
          ta7, ti7, ui7, bu7, uv7, vv7, xs7, rulesArr7, stCap7, H7, ext7, R7, ed7', F7,
          hstNe7, hcap4952, hstFit7, hextSt7, hpL7, hiL7, hmL7, haL7, hsL7, htaL7, htiL7, huiL7,
          hbL7, huL7, hvL7, hxL7, hrL7, hnMin7, hnIdx7, hnP7, hnAdd7, hRb7, hEnv7', hAr7', hInv7',
          hFr7', hFrEr7', hm7', hQD⟩
    have hD_live := v2LiveCore_destroy_noRb_of_canon deps api hL2Sub ro hL1Le hB128 hstNe7
      hcap4952 hstFit7 hextSt7 hpL7 hiL7 hmL7 haL7 hsL7 htaL7 htiL7 huiL7 hbL7 huL7 hvL7 hxL7 hrL7
      hnMin7 hnIdx7 hnP7 hEnv7' hInv7' hFr7' hFrEr7' hm7' hAl7' hSlot7' hMeta7'.1 hMeta7'.2
    refine ⟨_, hConj hD_safe hD_live, fun () m8 ⟨hqD, H8, hLe78, hEnv8, hInv8, hm8, _⟩ => ?_⟩
    have hLeEd78 : LkHeapLeOn (HeapReach H7 (rcSupp ed7'.bag)) H7 H8 :=
      hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hAl8 : V2IndObsEnvTableAligned m8 ed7' lkenv5 :=
      v2Obs_envTableAligned_of_leOn hEnv7' hLeEd78 hInv7' hInv8 (by fperm hm7') hm8 hAl7'
    have hSlot8 : v2ObsEnvSlotsMatch H8 ed7' lkenv5 :=
      v2Obs_envSlotsMatch_mono (R := R7) hEnv7' hInv8.1.1 hLe78 hSlot7'
    exact lcp_retErr_liveCore hSafeOut hEnv8 hInv8 hm8 hAl8 hSlot8 hMeta7' (hkD () m8 hqD)
  · rw [ite_eq_right hrc6] at hFin6_e ⊢
    obtain ⟨Q_d, hD_e, hkD⟩ := hFin6_e
    dsimp only [Γe, lcp_exposeEnv] at hD_e
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hD_e
    refine ⟨Q_d, hDestSafe (st, 1#32, ()) m6 Q_d (fun _ _ _ _ => False) hD_e,
      fun _ m7 hq => lcp_adRetErr_mono (fun m4 h => ⟨h, fun h0 => absurd h0 hrc6⟩) (hkD () m7 hq)⟩

end

/-! ## 3. Header `st + 16 ↦ envRaw` Tracking -/

private theorem lcp_wr_keep_eq {t : Ty}
    {a : BitVec 64} {v : Val t} {mKeep mx : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (hw : ∃ (old : Val t) (R : Mem 64 → Prop),
      (cell (t := t) a old ⋆ R) mx ∧ ∀ m', (cell (t := t) a v ⋆ R) m' → k1 m')
    (hk : ∀ m', (∀ p, p ∈ m' ↔ p ∈ mx) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), ((scalarToBytes t v).At a)[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') :
    ∃ (old : Val t) (R : Mem 64 → Prop),
      (cell (t := t) a old ⋆ R) mx ∧ ∀ m', (cell (t := t) a v ⋆ R) m' → k2 m' := by
  obtain ⟨old, R, hm0, hk1⟩ := hw
  obtain ⟨mO, mR, hu0, hd0, hmO, hmR⟩ := sep_iff.mp hm0
  refine ⟨old, Eq mR, sep_iff.mpr ⟨mO, mR, hu0, hd0, hmO, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mV, mR', hu1, hd1, hmV, rfl⟩ := sep_iff.mp hm'
  have hDomO : ∀ p, p ∈ mO ↔ ∃ i < t.bytes, p = a + BitVec.ofNat 64 i := fun p => by
    rw [← hmO, mem_At_iff, Int.toBytes_length]
  have hDomV : ∀ p, p ∈ mV ↔ ∃ i < t.bytes, p = a + BitVec.ofNat 64 i := fun p => by
    rw [← hmV, mem_At_iff, Int.toBytes_length]
  refine hk m' (fun p => by
    rw [← hu1, ← hu0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDomV p, hDomO p])
    (fun p b hp => by
      have hpK : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hNotO : p ∉ mO := fun h => let ⟨i, hi, heq⟩ := (hDomO p).mp h; hDisj p hpK i hi heq
      have hNotV : p ∉ mV := fun h => let ⟨i, hi, heq⟩ := (hDomV p).mp h; hDisj p hpK i hi heq
      have hmx := hSub p b hp
      rw [← hu0, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotO, Option.or_none] at hmx
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotV, Option.or_none, hmx])
    (fun p b hp => by
      have hmv : mV[p]? = some b := by rw [← hmV]; exact hp
      have hpV : p ∈ mV := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hmv])
      have hNotR : p ∉ mR := fun hr => by
        have hi : p ∈ mV.inter mR := ExtHashMap.mem_inter_iff.mpr ⟨hpV, hr⟩
        rw [hd1] at hi; exact absurd hi (by simp)
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hNotR, Option.none_or, hmv])
    (hk1 m' (sep_iff.mpr ⟨mV, mR, hu1, hd1, hmV, hmR⟩))

private theorem lcp_wr64_k2 {a v : BitVec 64} {m16 mKeep mE mx : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hD : ∀ p, p ∈ mx ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
    (hE : ∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → mx[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (hDE : ∀ p, p ∈ mE → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (hw : v2Wr64 a v k1 mx)
    (hk : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') : v2Wr64 a v k2 mx := by
  refine lcp_wr_keep_eq (t := i64) (mKeep := mKeep.union mE)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases he : mE[p]? with
      | some b' => rw [he, Option.some_or] at hp; cases hp; exact hE p b he
      | none => rw [he, Option.none_or] at hp; exact hS p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      rcases hp with h1 | h2
      · exact hDK p h1 i hi
      · exact hDE p h2 i hi) hw fun m' hDm hU _ hk1 =>
    hk m' (fun p => (hDm p).trans (hD p)) (fun p b hp => by
      by_cases hme : p ∈ mE
      · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hme)
        have hEq : b' = b := Option.some.inj ((hE p b' hb').symm.trans (hS p b hp))
        exact hU p b (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hb', hEq, Option.some_or])
      · exact hU p b (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hme,
            Option.none_or, hp]))
      (fun p b hp => hU p b (by
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])) hk1

private theorem lcp_wr32_k2 {a : BitVec 64} {v : BitVec 32} {m16 mKeep mE mx : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hD : ∀ p, p ∈ mx ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b)
    (hE : ∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → mx[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (hDE : ∀ p, p ∈ mE → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (hw : v2Wr32 a v k1 mx)
    (hk : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mE[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') : v2Wr32 a v k2 mx :=
  lcp_wr_keep_eq (t := i32) (mKeep := mKeep.union mE)
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases he : mE[p]? with
      | some b' => rw [he, Option.some_or] at hp; cases hp; exact hE p b he
      | none => rw [he, Option.none_or] at hp; exact hS p b hp)
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      rcases hp with h1 | h2
      · exact hDK p h1 i hi
      · exact hDE p h2 i hi) hw fun m' hDm hU _ hk1 =>
    hk m' (fun p => (hDm p).trans (hD p)) (fun p b hp => by
      by_cases hme : p ∈ mE
      · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hme)
        have hEq : b' = b := Option.some.inj ((hE p b' hb').symm.trans (hS p b hp))
        exact hU p b (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hb', hEq, Option.some_or])
      · exact hU p b (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hme,
            Option.none_or, hp]))
      (fun p b hp => hU p b (by
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])) hk1

public section

@[expose] def lcp_envHdrEnv (Γe : Env) (envRaw : BitVec 64) : Env :=
  fun f as bs xs m Q X =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      loadVal m i64 (st + 16#64) = some envRaw ∧ Γe f as bs xs m Q X
    else Γe f as bs xs m Q X

private theorem lcp_pipeLift_envHdr {Γe : Env} {st rt envRaw outErr : BitVec 64}
    {Qx : Post [i32]} {mx : Mem 64}
    (hLd : loadVal mx i64 (st + 16#64) = some envRaw)
    (hPipe : v2AdPipeline Γe st rt envRaw outErr Qx mx) :
    v2AdPipeline (lcp_envHdrEnv Γe envRaw) st rt envRaw outErr Qx mx := by
  let Γ' := lcp_envHdrEnv Γe envRaw
  have hNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {my Qy Xy},
      f ≠ "lk_v2_ind_check_type" → Γe f as bs xs my Qy Xy → Γ' f as bs xs my Qy Xy :=
    fun hne h => by dsimp only [Γ', lcp_envHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  obtain ⟨Q0, hQ0, hk0⟩ := hPipe
  have hFin : ∀ rc my, v2AdFin Γe st rt envRaw outErr Qx rc my →
      v2AdFin Γ' st rt envRaw outErr Qx rc my := fun rc my hf => by
    unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        let ⟨Qa, hQa, hka⟩ := h2
        ⟨Qa, hNe (by decide) hQa, fun r m' hq =>
          let ⟨Qb, hQb, hkb⟩ := hka r m' hq; ⟨Qb, hNe (by decide) hQb, hkb⟩⟩
    · rw [ite_eq_right h0] at hf ⊢
      let ⟨Qb, hQb, hkb⟩ := hf; exact ⟨Qb, hNe (by decide) hQb, hkb⟩
  have h6 : ∀ rc my, v2AdStage6 Γe st rt envRaw outErr Qx rc my →
      v2AdStage6 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => hFin r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact hFin rc my hs
  have h5 : ∀ rc my, v2AdStage5 Γe st rt envRaw outErr Qx rc my →
      v2AdStage5 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h6 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h6 rc my hs
  have h4 : ∀ rc my, v2AdStage4 Γe st rt envRaw outErr Qx rc my →
      v2AdStage4 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h5 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h5 rc my hs
  have h3 : ∀ rc my, v2AdStage3 Γe st rt envRaw outErr Qx rc my →
      v2AdStage3 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h4 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h4 rc my hs
  have hS2 : ∀ rc my, v2AdStage2 Γe st rt envRaw outErr Qx rc my →
      v2AdStage2 Γ' st rt envRaw outErr Qx rc my := fun rc my hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢
      let ⟨Qa, hQa, hka⟩ := hs
      exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h3 r.1 m' (hka r m' hq)⟩
    · rw [ite_eq_right h0] at hs ⊢; exact h3 rc my hs
  refine ⟨Q0, ?_, fun r m' hq => hS2 r.1 m' (hk0 r m' hq)⟩
  dsimp only [Γ', lcp_envHdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact ⟨hLd, hQ0⟩

theorem lcp_header_lift_envCell {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsHeaderCallees Γc)
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (lcp_exposeEnv Γc rt pool)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec (lcp_envHdrEnv (lcp_exposeEnv Γc rt pool) envRaw)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False) := by
  let Γe := lcp_exposeEnv Γc rt pool
  let Γ' := lcp_envHdrEnv Γe envRaw
  obtain ⟨hMono, hConj, _, _, _, _, _, _, _, _, _, _, _, _, hMal, hLctx, hNgen⟩ := hCal
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hInv0, _, hFr0, hm0, _, _⟩ := hEntry
  have hNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {mx Qx Xx},
      f ≠ "lk_v2_ind_check_type" → Γe f as bs xs mx Qx Xx → Γ' f as bs xs mx Qx Xx :=
    fun hne h => by dsimp only [Γ', lcp_envHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  have hRo : ∀ {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {mx : Mem 64}
      {k1 k2 : Val b → Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_rec" → f ≠ "lk_env_update_clean_induct_block" →
      f ≠ "lk_v2_ind_destroy" → lcp_roFn f = true → f ≠ "lk_v2_ind_check_type" →
      v2Call1 Γe f as b xs k1 mx → (∀ r, k1 r mx → k2 r mx) → v2Call1 Γ' f as b xs k2 mx := by
    intro f as b xs mx k1 k2 h1 h2 h3 h4 h5 ⟨Q0, hQ0, hk0⟩ hK
    dsimp only [Γe, lcp_exposeEnv] at hQ0
    rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
      dite_eq_right (fun hc => h3 hc.1), ite_eq_left h4] at hQ0
    refine ⟨fun r m' => m' = mx ∧ Q0 r m', hNe h5 (by
      dsimp only [Γe, lcp_exposeEnv]
      rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h2 hc.1),
        dite_eq_right (fun hc => h3 hc.1), ite_eq_left h4]
      exact hMono _ _ _ _ _ _ _ _ (fun _ _ ⟨hm, hq⟩ => ⟨hm, hm, hq⟩) hQ0),
      fun r m' ⟨hmEq, hq⟩ => by cases hmEq; exact hK r.1 (hk0 r mx hq)⟩
  have hPipeLift : ∀ {st mx Qx}, loadVal mx i64 (st + 16#64) = some envRaw →
      v2AdPipeline Γe st rt envRaw outErr Qx mx →
      v2AdPipeline Γ' st rt envRaw outErr Qx mx :=
    fun hLd hPipe => lcp_pipeLift_envHdr hLd hPipe
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  by_cases hnn : tcCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hnn] at hPre ⊢; exact hPre
  rw [ite_eq_right hnn] at hPre ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) hPre fun scD h1 => ?_
  by_cases hsc : scD ≠ 0#32; · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h1 fun dk h2 => ?_
  by_cases hdk : dk ≠ 6#32; · rw [ite_eq_left hdk] at h2 ⊢; exact h2
  rw [ite_eq_right hdk] at h2 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h2 fun iu h3 => ?_
  by_cases hiu : iu ≠ 0#32; · rw [ite_eq_left hiu] at h3 ⊢; exact h3
  rw [ite_eq_right hiu] at h3 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h3 fun npb h4 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h4 fun scN h5 => ?_
  by_cases hscN : scN = 0#32; · rw [ite_eq_left hscN] at h5 ⊢; exact h5
  rw [ite_eq_right hscN] at h5 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h5 fun tys h6 => ?_
  by_cases hnpU : (16#64 : BitVec 64).ult (npb >>> 1) = true
  · rw [ite_eq_left hnpU] at h6 ⊢; exact h6
  rw [ite_eq_right hnpU] at h6 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h6 fun scT h7 => ?_
  by_cases hscT : scT ≠ 0#32; · rw [ite_eq_left hscT] at h7 ⊢; exact h7
  rw [ite_eq_right hscT] at h7 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h7 fun tl h8 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h8 fun scTl h9 => ?_
  by_cases hscTl : scTl = 0#32; · rw [ite_eq_left hscTl] at h9 ⊢; exact h9
  rw [ite_eq_right hscTl] at h9 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h9 fun lpsP h10 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h10 fun drc h11 => ?_
  by_cases hdrc : drc ≠ 0#32; · rw [ite_eq_left hdrc] at h11 ⊢; exact h11
  rw [ite_eq_right hdrc] at h11 ⊢
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h11 fun itP h12 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h12 fun ctP h13 => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h13 fun ncP h14 => ?_
  by_cases hncU : (64#64 : BitVec 64).ult ncP = true
  · rw [ite_eq_left hncU] at h14 ⊢; exact h14
  rw [ite_eq_right hncU] at h14 ⊢
  obtain ⟨pst, Fpst, hmPst, h15⟩ := h14; refine ⟨pst, Fpst, hmPst, ?_⟩
  by_cases hpst : pst = 0#64; · rw [ite_eq_left hpst] at h15 ⊢; exact h15
  rw [ite_eq_right hpst] at h15 ⊢
  obtain ⟨Qmal, hQmal, hkMal⟩ := h15
  have hQmalC : Γc "c0_mheap_malloc" [i64, i64] [i64] (rt, 4952#64, ()) m Qmal
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
      (by decide)] at hQmal
  have hMalRun : Γc "c0_mheap_malloc" [i64, i64] [i64] (rt, 4952#64, ()) m
      (fun r m16 => r.1 = 0#64 ∨
        ∃ stCap, r.1 ≠ 0#64 ∧ 4952 ≤ stCap ∧ r.1.toNat + stCap < 2 ^ 64 ∧
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert r.1 stCap) ⋆
           region r.1 stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
           (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
            sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
            (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m16)
      (fun _ _ _ _ => False) :=
    hMal _ _ _ _ (lkTwoZoneExt_malloc_buf (by fperm hm0) fun st mx hres => by
      rcases hres with ⟨rfl, _⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, _, _, hmx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨cap, hne, hsz, hfit, by fperm hmx⟩)
  refine ⟨fun r m16 => Qmal r m16 ∧ (r.1 = 0#64 ∨
      ∃ stCap, r.1 ≠ 0#64 ∧ 4952 ≤ stCap ∧ r.1.toNat + stCap < 2 ^ 64 ∧
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert r.1 stCap) ⋆
         region r.1 stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
         (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m16),
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQmalC hMalRun), fun r16 m16 ⟨hqm, hmal⟩ => ?_⟩
  rcases r16 with ⟨st, ⟨⟩⟩
  have h16 := hkMal (st, ()) m16 hqm
  dsimp only at h16 hmal ⊢
  by_cases hst0 : st = 0#64; · rw [ite_eq_left hst0] at h16 ⊢; exact h16
  rw [ite_eq_right hst0] at h16 ⊢
  rcases hmal with rfl | ⟨stCap, _, hcap4952, hstFit, hm16⟩; · exact absurd rfl hst0
  rw [region_split_at (p := st) (a := 168) (b := stCap) (by omega) (by omega),
    region_split_at (p := st + 168#64) (a := 24) (b := stCap - 168) (by omega) (by omega),
    region_split_at (p := st + 168#64 + 24#64) (a := 16) (b := stCap - 168 - 24)
      (by omega) (by omega)] at hm16
  have h192 : st + 168#64 + 24#64 = st + 192#64 :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
  have h208 : st + 192#64 + 16#64 = st + 208#64 :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
  have hsub : stCap - 168 - 24 - 16 = stCap - 208 := by omega
  rw [h192, h208, hsub] at hm16
  obtain ⟨mKeep, mWr, huK, hdK, hmKeep, hmWr⟩ := sep_iff.mp (by fperm hm16 :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
     (region st 168 ⋆ region (st + 208#64) (stCap - 208))) m16)
  obtain ⟨mLo, mHi, huW, _, hmLo, hmHi⟩ := sep_iff.mp hmWr
  have hInReg : ∀ {a : BitVec 64} {n : Nat} {mR : Mem 64} (_hn : n < 2 ^ 64), region a n mR →
      ∀ j < n, a + BitVec.ofNat 64 j ∈ mR := by
    intro a n mR hn ⟨bs, hlen, hmR⟩ j hj
    rw [hmR, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
    have ha := a.isLt
    have hsubA : (a + BitVec.ofNat 64 j - a).toNat = j := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [hsubA]; simp [hlen, hj]
  have hLoD : ∀ (off w : Nat), off + w ≤ 168 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hle p hp i hi heq
    have hIn : p ∈ mLo := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i = st + BitVec.ofNat 64 (off + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmLo (off + i) (by omega)
    have hInR : p ∈ mWr := by
      rw [← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hIn
    have h0 := congrArg (fun mp => p ∈ mp) hdK
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hInR] at h0
  have hHiD : ∀ (off w : Nat), 208 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq
    have hIn : p ∈ mHi := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          st + 208#64 + BitVec.ofNat 64 (off - 208 + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmHi (off - 208 + i) (by omega)
    have hInR : p ∈ mWr := by
      rw [← huW, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hIn
    have h0 := congrArg (fun mp => p ∈ mp) hdK
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hInR] at h0
  let mEnvCell : Mem 64 := (scalarToBytes i64 envRaw).At (st + 16#64)
  have hEnvDisj : ∀ (off w : Nat), 24 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mEnvCell → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq; dsimp only [mEnvCell] at hp
    rw [mem_At_iff, scalarToBytes_length] at hp
    obtain ⟨j, hj, rfl⟩ := hp; change j < 8 at hj
    have h2 : ((st + 16#64 + BitVec.ofNat 64 j) - (st + 16#64)).toNat = j := by
      have : st + 16#64 + BitVec.ofNat 64 j - (st + 16#64) = BitVec.ofNat 64 j := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 : ((st + BitVec.ofNat 64 off + BitVec.ofNat 64 i) - (st + 16#64)).toNat =
        off + i - 16 := by
      have hSub : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (st + 16#64) =
          BitVec.ofNat 64 (off + i - 16) := by
        have h1 : BitVec.ofNat 64 off + BitVec.ofNat 64 i =
            16#64 + BitVec.ofNat 64 (off + i - 16) :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
        bv_omega
      rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at h2; omega
  have hSub16 : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m16[p]? = some b := by
    intro p b hp
    have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
    have hnr : p ∉ mWr := fun hpr => by
      have hi : p ∈ mKeep.inter mWr := ExtHashMap.mem_inter_iff.mpr ⟨hpm, hpr⟩
      rw [hdK] at hi; exact absurd hi (by simp)
    rw [← huK, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hnr, Option.none_or, hp]
  have hRd : ∀ {a : BitVec 64} {mx : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, Fr, hm, hk⟩ hK => ⟨v, Fr, hm, hK v hk⟩
  have hStep64 : ∀ {off : Nat} {v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      24 ≤ off → (off + 8 ≤ 168 ∨ (208 ≤ off ∧ off + 8 ≤ 4952)) →
      (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr64 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 (st + BitVec.ofNat 64 off) v k2 mx := by
    intro off v mx k1 k2 hlo hRng hD hS hE hw hk
    exact lcp_wr64_k2 hD hS hE
      (hRng.elim (hLoD off 8) fun ⟨a, b⟩ => hHiD off 8 a b)
      (hEnvDisj off 8 hlo (by omega)) hw hk
  have hStep32 : ∀ {off : Nat} {v : BitVec 32} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      24 ≤ off → (off + 4 ≤ 168 ∨ (208 ≤ off ∧ off + 4 ≤ 4952)) →
      (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr32 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr32 (st + BitVec.ofNat 64 off) v k2 mx := by
    intro off v mx k1 k2 hlo hRng hD hS hE hw hk
    exact lcp_wr32_k2 hD hS hE
      (hRng.elim (hLoD off 4) fun ⟨a, b⟩ => hHiD off 4 a b)
      (hEnvDisj off 4 hlo (by omega)) hw hk
  unfold v2AdInitFields at h16 ⊢
  refine lcp_wr_keep_eq (t := i64) hSub16
    (fun p hp i hi h => hLoD 0 8 (by omega) p hp i hi (by simpa using h)) h16
    fun _ hD1 hS _ h => ?_
  refine lcp_wr_keep_eq (t := i64) hS (hLoD 8 8 (by omega)) h fun _ hD2 hS _ h => ?_
  refine lcp_wr_keep_eq (t := i64) hS (hLoD 16 8 (by omega)) h fun _ hD3 hS hE h => ?_
  have hD : ∀ p, p ∈ _ ↔ p ∈ m16 := fun p => (hD3 p).trans ((hD2 p).trans (hD1 p))
  refine hRd h fun _ h =>
    hStep64 (off := 24) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRd h fun _ h =>
    hStep64 (off := 32) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 40) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 48) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 56) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ h => ?_
  refine hStep64 (off := 64) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hRo (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ h => ?_
  refine hStep64 (off := 72) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 80) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 88) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 96) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 104) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 112) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 120) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep64 (off := 128) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 136) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 140) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 144) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 148) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 152) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 156) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 160) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  refine hStep32 (off := 164) (by omega) (Or.inl (by omega)) hD hS hE h fun _ hD hS hE h => ?_
  unfold v2AdInitTail at h ⊢
  have hHi64 : ∀ {off : Nat} {v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      208 ≤ off → off + 8 ≤ 4952 → (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr64 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun h1 h2 => hStep64 (by omega) (Or.inr ⟨h1, h2⟩)
  have hHi32 : ∀ {off : Nat} {v : BitVec 32} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      208 ≤ off → off + 4 ≤ 4952 → (∀ p, p ∈ mx ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → mx[p]? = some b) →
      v2Wr32 (st + BitVec.ofNat 64 off) v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
        (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
        (∀ (p : BitVec 64) (b : UInt8), mEnvCell[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr32 (st + BitVec.ofNat 64 off) v k2 mx :=
    fun h1 h2 => hStep32 (by omega) (Or.inr ⟨h1, h2⟩)
  refine hHi64 (off := 208) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 216) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 224) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 232) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 240) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 248) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 256) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 264) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hRd h fun _ h => ?_
  refine hHi64 (off := 4912) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 4920) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 4928) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi64 (off := 4936) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi32 (off := 4944) (by omega) (by omega) hD hS hE h fun _ hD hS hE h => ?_
  refine hHi32 (off := 4948) (by omega) (by omega) hD hS hE h fun m41 hD41 hS41 hE41 h41 => ?_
  have hDisjKE : mKeep.inter mEnvCell = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hpK, hpE⟩
    dsimp only [mEnvCell] at hpE
    rw [mem_At_iff, scalarToBytes_length] at hpE
    obtain ⟨i, hi, rfl⟩ := hpE
    exact hLoD 16 8 (by omega) _ hpK i hi rfl
  have hStIn41 : st ∈ m41 := (hD41 st).mpr (by
    rw [← huK, ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ← huW, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inr (Or.inl (by simpa using hInReg (by omega) hmLo 0 (by omega))))
  have hStNotK : st ∉ mKeep := fun h => hLoD 0 8 (by omega) st h 0 (by omega) (by simp)
  have hStNotE : st ∉ mEnvCell := fun h => by
    dsimp only [mEnvCell] at h
    rw [mem_At_iff, scalarToBytes_length] at h
    obtain ⟨i, hi, heq⟩ := h; change i < 8 at hi
    have hSub : st + 16#64 + BitVec.ofNat 64 i - st = BitVec.ofNat 64 (16 + i) := by
      have h1 : 16#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
      bv_omega
    have h0 := congrArg (fun x => (x - st).toNat) heq
    rw [hSub, BitVec.sub_self, BitVec.toNat_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h0
    omega
  have hKE := lcp_sep_of_subMem (m := m41) (P := Eq (mKeep.union mEnvCell))
    (mP := mKeep.union mEnvCell) rfl
    (fun p b hp => by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
      cases he : mEnvCell[p]? with
      | some b' => rw [he, Option.some_or] at hp; cases hp; exact hE41 p b he
      | none => rw [he, Option.none_or] at hp; exact hS41 p b hp)
  obtain ⟨_, mT, huU, hdU, rfl, _⟩ := sep_iff.mp hKE
  have hStInT : st ∈ mT := by
    rw [← huU, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hStIn41
    rcases hStIn41 with (h | h) | h
    · exact absurd h hStNotK
    · exact absurd h hStNotE
    · exact h
  have hm41Split : ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
      (cell64 (st + 16#64) envRaw ⋆ Eq mT)) m41 := by
    have h2 : (Eq mKeep ⋆ (Eq mEnvCell ⋆ Eq mT)) m41 := by
      have hA := sep_iff.mpr ⟨mKeep, mEnvCell, rfl, hDisjKE, rfl, rfl⟩
      have hB := sep_iff.mpr ⟨mKeep.union mEnvCell, mT, huU, hdU, hA, rfl⟩; fperm hB
    exact sep_mono (fun _ hx => hx ▸ hmKeep)
      (sep_mono_r (fun _ => sep_mono (fun _ hx => hx ▸ rfl)) h2)
  obtain ⟨mLctxBase, mRest41, hu41, hd41, hmLctxBase, hmRest41⟩ := sep_iff.mp (by fperm hm41Split :
    (region (st + 168#64) 24 ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      region (st + 192#64) 16 ⋆ cell64 (st + 16#64) envRaw ⋆ Eq mT)) m41)
  have hmLctxCells : ∃ h0 n0 p0 : BitVec 64,
      (sfLocalCtxMem (st + 168#64) h0 n0 p0 ⋆ Eq mRest41) m41 := by
    rw [region_split_at (p := st + 168#64) (a := 8) (b := 24) (by omega) (by omega),
      region_split_at (p := st + 168#64 + 8#64) (a := 8) (b := 24 - 8) (by omega) (by omega)]
      at hmLctxBase
    obtain ⟨m0, m12, hu0, hd0, hm0, hm12⟩ := sep_iff.mp hmLctxBase
    obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hm12
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hm0
    obtain ⟨v1, hv1⟩ := region_to_cell_bits (b := 8) hm1
    obtain ⟨v2, hv2⟩ := region_to_cell_bits (b := 8) hm2
    have h184 : st + 168#64 + 8#64 + 8#64 = st + 168#64 + 16#64 :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
    rw [h184] at hv2
    change cell64 (st + 168#64) v0 m0 at hv0
    change cell64 (st + 168#64 + 8#64) v1 m1 at hv1
    change cell64 (st + 168#64 + 16#64) v2 m2 at hv2
    refine ⟨v0, v1, v2, sep_iff.mpr ⟨mLctxBase, mRest41, hu41, hd41, ?_, rfl⟩⟩
    unfold sfLocalCtxMem
    have h12 := sep_iff.mpr ⟨m1, m2, hu1, hd1, hv1, hv2⟩
    have h012 := sep_iff.mpr ⟨m0, m12, hu0, hd0, hv0, h12⟩
    fperm h012
  obtain ⟨h0L, n0L, p0L, hmLctx41⟩ := hmLctxCells
  obtain ⟨Ql, hQl, hkL⟩ := h41
  have hQlC : Γc "lk_lctx_init" [i64, i64] [] (st + 168#64, pool, ()) m41 Ql
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)] at hQl
  have hLctxRun : Γc "lk_lctx_init" [i64, i64] [] (st + 168#64, pool, ()) m41
      (fun _ m42 => (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mRest41) m42)
      (fun _ _ _ _ => False) :=
    hLctx _ _ _ _ ⟨h0L, n0L, p0L, Eq mRest41, hmLctx41, fun _ hm => hm⟩
  refine ⟨fun r m42 => Ql r m42 ∧ (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mRest41) m42,
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQlC hLctxRun), fun r42 m42 ⟨hql, hm42⟩ => ?_⟩
  have h42 := hkL r42 m42 hql
  have hm42Full : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      region (st + 192#64) 16 ⋆
      (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ ed0.mem (H0, ext0) envRaw ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
       cell64 (st + 16#64) envRaw ⋆ Eq mT)) m42 := by
    have h0 := sep_mono_r (fun _ hx => hx ▸ hmRest41) hm42; fperm h0
  obtain ⟨mNgBase, mNgRest, hu42, hd42, hmNgBase, hmNgRest⟩ := sep_iff.mp (by fperm hm42Full :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region (st + 192#64) 16) ⋆
     (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ ed0.mem (H0, ext0) envRaw ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆
      cell64 (st + 16#64) envRaw ⋆ Eq mT)) m42)
  have hFr42 : LkExtFramed (ext0.insert st stCap) (region (st + 192#64) 16 ⋆ Eq mNgRest) := by
    intro q c hq mx hmx
    obtain ⟨_, mR, huR, _, _, rfl⟩ := sep_iff.mp hmx
    rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
    by_cases hqs : q = st
    · subst hqs
      obtain ⟨_, mRestT, huT, _, rfl, _⟩ := sep_iff.mp (by fperm hmNgRest :
        (Eq mT ⋆ _) mNgRest)
      rw [← huT, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hStInT
    · rw [AllocMap.insert_ne _ hqs] at hq
      obtain ⟨m0F, mRestF, huF, _, hm0F, _⟩ := sep_iff.mp (by fperm hmNgRest :
        ((td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) ⋆ _) mNgRest)
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (hFr0 q c hq m0F (by fperm hm0F))
  obtain ⟨Qn, hQn, hkN⟩ := h42
  have hQnC : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Qn
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)] at hQn
  have hNgRun : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => r.1 ≠ 0#32 → loadVal m43 i64 (st + 16#64) = some envRaw)
      (fun _ _ _ _ => False) :=
    hNgen _ _ _ _ ⟨H0, ext0.insert st stCap, bagAdd td0.bag (bagAdd ed0.bag R0), Eq mNgRest,
      hInv0, hFr42,
      sep_iff.mpr ⟨mNgBase, mNgRest, hu42, hd42, hmNgBase, rfl⟩ |> fun hx => by fperm hx,
      fun _ _ _ _ _ hne => absurd rfl hne,
      fun pfx _ H' m43 _ _ _ hm43 _ =>
        have h0 := sep_mono_r (fun _ hx => hx ▸ hmNgRest) (by fperm hm43 :
          ((LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
            sfNameGenMem (st + 192#64) pfx 0#64) ⋆ Eq mNgRest) m43)
        loadVal_cell64 (R := LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert st stCap) ⋆
          sfNameGenMem (st + 192#64) pfx 0#64 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
          ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F ⋆ Eq mT) (by fperm h0)⟩
  refine ⟨fun r m43 => Qn r m43 ∧ (r.1 ≠ 0#32 → loadVal m43 i64 (st + 16#64) = some envRaw),
    hNe (by decide) (by
      dsimp only [Γe]; rw [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hConj hQnC hNgRun), fun ⟨ok, ()⟩ m43 ⟨hqn, hld43⟩ => ?_⟩
  have h43 := hkN (ok, ()) m43 hqn; dsimp only at h43 ⊢
  by_cases hok0 : ok = 0#32
  · rw [ite_eq_left hok0] at h43 ⊢
    obtain ⟨Qa, hQa, hka⟩ := h43
    exact ⟨Qa, hNe (by decide) hQa, fun r44 m44 hqa =>
      let ⟨Qb, hQb, hkb⟩ := hka r44 m44 hqa; ⟨Qb, hNe (by decide) hQb, hkb⟩⟩
  · rw [ite_eq_right hok0] at h43 ⊢; exact hPipeLift (hld43 hok0) h43

end

#assert_std3 lcp_canon_has_extra_safe
#assert_std3 lcp_roFn
#assert_std3 lcp_envCellFn
#assert_std3 lcp_exposeEnv
#assert_std3 lcp_exposeEnv_eq_of_ne
#assert_std3 lcp_expose_adAddIndSpec
#assert_std3 lcp_stage6_fin_of_expose
#assert_std3 lcp_envHdrEnv
#assert_std3 lcp_header_lift_envCell

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePipe
