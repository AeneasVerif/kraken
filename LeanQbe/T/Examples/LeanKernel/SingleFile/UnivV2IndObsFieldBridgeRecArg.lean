/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Pos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtorsBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Compiled `lk_v2_ind_is_rec_arg` Discharge
  (`SingleFile/UnivV2IndObsFieldBridgeRecArg`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Compiled `lk_v2_ind_is_rec_arg` Soundness Lift (`v2Obs_canon_has_isRecArg_sound`):**
   lifts `lk_v2_ind_is_rec_arg_wp` (`v2IndIsRecArgSpec`) directly into
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (`0` extra hyps!).
2. **Fresh-Push Preservation Helper (`v2Obs_lctx_push_allCdecl_ready`):**
   preserves `v2ObsLctxAllCdecl` and `v2ObsTcCachesReadyAt` across a fresh `cdecl` push.
3. **Compiled `lk_v2_ind_is_rec_arg` Discharge (`v2ObsIsRecArgInertSpec`,
   `v2Obs_isRecArgInert_of_canon`):**
   constructively walks compiled `lk_v2_ind_is_rec_arg` directly on `sfV2IndCanonPreEnv`,
   proving exact agreement with `vd.hasIndOcc ∧ (vd.parseRecField k f).isSome` AND preserving
   `v2ObsLctxAllCdecl` and `v2ObsTcCachesReadyAt`, with **ZERO `hFieldBr` and ZERO semantic TC
   hypotheses**!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeRecArg leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (lkExprAppDecomp)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeRecArg
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Pos
open UnivV2IndObsStage4
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorStage UnivV2IndObsFinalCloseBuildMinorTail
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnf2a UnivV2IndObsFieldBridgeWhnf2
open UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv


/-! ## 4. Compiled `lk_v2_ind_is_rec_arg` Soundness Lift & Observation Discharge -/

private def ra_isRecArgCallees : List Sym :=
  ["lk_inc", "lk_dec", "lk_obj_tag", "lk_ctor_get", "lk_v2_ind_tc_whnf",
   "lk_v2_ind_mk_local_for", "lk_expr_instantiate1", "lk_v2_ind_is_valid_app"]

private theorem ra_isRecTail_restrict {Γ₁ Γ₂ : Env}
    (hAg : ∀ g ∈ ra_isRecArgCallees, ∀ as bs xs m Q X,
      Γ₁ g as bs xs m Q X → Γ₂ g as bs xs m Q X)
    {st rt sh sn : BitVec 64} {Q : Post [i32]} {cur steps : BitVec 64} {m : Mem 64}
    (h : v2IndIsRecTail Γ₁ st rt sh sn Q cur steps m) :
    v2IndIsRecTail Γ₂ st rt sh sn Q cur steps m := by
  have hD : ∀ {xs my P}, v2Call Γ₁ "lk_dec" [i64, i64] [i32] xs P my →
      v2Call Γ₂ "lk_dec" [i64, i64] [i32] xs P my := fun ⟨R, h1, h2⟩ =>
    ⟨R, hAg "lk_dec" (by decide) _ _ _ _ _ _ h1, h2⟩
  have hFin : ∀ {ret my},
      (if cur ≠ 0#64 then v2Call Γ₁ "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m2 =>
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γ₁ "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m2) my
        else v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γ₁ "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) my) →
      (if cur ≠ 0#64 then v2Call Γ₂ "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m2 =>
          v2Rd64 (st + 168#64) (fun oldH =>
            v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
              (v2Call Γ₂ "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m2) my
        else v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γ₂ "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) my) := by
    intro ret my hf
    by_cases hc : cur ≠ 0#64
    · rw [ite_eq_left hc] at hf ⊢
      exact hD (v2Call_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Wr64_mono h2 fun _ h3 => v2Wr64_mono h3 fun _ h4 => hD h4)
    · rw [ite_eq_right hc] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h2 => v2Wr64_mono h2 fun _ h3 => v2Wr64_mono h3 fun _ h4 => hD h4
  dsimp only [v2IndIsRecTail] at h ⊢
  refine v2Rd32_mono h fun te m1 h1 => ?_
  by_cases hC : te = 0#32 ∧ cur ≠ 0#64 ∧ steps.ult 256#64 = true
  · rw [ite_eq_left hC] at h1 ⊢
    obtain ⟨R, hc, hk⟩ := h1
    refine ⟨R, hAg "lk_v2_ind_is_valid_app" (by decide) _ _ _ _ _ _ hc, fun r m2 hr => ?_⟩
    have h2 := hk r m2 hr
    dsimp only at h2 ⊢
    by_cases hv : r.1 = 2#32
    · rw [ite_eq_left hv] at h2 ⊢; exact v2Wr32_mono h2 fun _ h3 => hFin h3
    · rw [ite_eq_right hv] at h2 ⊢; exact hFin h2
  · rw [ite_eq_right hC] at h1 ⊢; exact hFin h1

private theorem ra_isRecLoop_restrict {Γ₁ Γ₂ : Env}
    (hAg : ∀ g ∈ ra_isRecArgCallees, ∀ as bs xs m Q X,
      Γ₁ g as bs xs m Q X → Γ₂ g as bs xs m Q X)
    {st rt : BitVec 64} {on1 on2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hOn : ∀ a b my, on1 a b my → on2 a b my) :
    ∀ k cur steps m, v2IndIsRecLoop Γ₁ st rt on1 k cur steps m →
      v2IndIsRecLoop Γ₂ st rt on2 k cur steps m := by
  intro k; induction k with
  | zero =>
    intro cur steps m ⟨R, hc, hk⟩
    exact ⟨R, hAg "lk_obj_tag" (by decide) _ _ _ _ _ _ hc,
      fun r m1 hr => let ⟨h1, h2⟩ := hk r m1 hr; ⟨h1, hOn _ _ _ h2⟩⟩
  | succ k ih =>
    intro cur steps m ⟨R, hc, hk⟩
    refine ⟨R, hAg "lk_obj_tag" (by decide) _ _ _ _ _ _ hc, fun r m1 hr => ?_⟩
    have h1 := hk r m1 hr
    dsimp only at h1 ⊢
    by_cases hC : r.1 = 7#32 ∧ steps.ult 256#64 = true
    · rw [ite_eq_left hC] at h1 ⊢
      obtain ⟨R2, hc2, hk2⟩ := h1
      refine ⟨R2, hAg "lk_v2_ind_mk_local_for" (by decide) _ _ _ _ _ _ hc2, fun r2 m2 hr2 => ?_⟩
      have h2 := hk2 r2 m2 hr2
      dsimp only at h2 ⊢
      by_cases hloc : r2.1 = 0#64
      · rw [ite_eq_left hloc] at h2 ⊢; exact v2Wr32_mono h2 fun _ h3 => hOn _ _ _ h3
      · rw [ite_eq_right hloc] at h2 ⊢
        obtain ⟨R3, hc3, hk3⟩ := h2
        refine ⟨R3, hAg "lk_ctor_get" (by decide) _ _ _ _ _ _ hc3, fun r3 m3 hr3 => ?_⟩
        obtain ⟨R4, hc4, hk4⟩ := hk3 r3 m3 hr3
        refine ⟨R4, hAg "lk_expr_instantiate1" (by decide) _ _ _ _ _ _ hc4, fun r4 m4 hr4 => ?_⟩
        obtain ⟨R5, hc5, hk5⟩ := hk4 r4 m4 hr4
        refine ⟨R5, hAg "lk_dec" (by decide) _ _ _ _ _ _ hc5, fun r5 m5 hr5 => ?_⟩
        obtain ⟨R6, hc6, hk6⟩ := hk5 r5 m5 hr5
        refine ⟨R6, hAg "lk_dec" (by decide) _ _ _ _ _ _ hc6, fun r6 m6 hr6 => ?_⟩
        have h6 := hk6 r6 m6 hr6
        dsimp only at h6 ⊢
        by_cases hinst : r4.1 = 0#64
        · rw [ite_eq_left hinst] at h6 ⊢; exact v2Wr32_mono h6 fun _ h7 => hOn _ _ _ h7
        · rw [ite_eq_right hinst] at h6 ⊢
          obtain ⟨R7, hc7, hk7⟩ := h6
          refine ⟨R7, hAg "lk_v2_ind_tc_whnf" (by decide) _ _ _ _ _ _ hc7, fun r7 m7 hr7 => ?_⟩
          obtain ⟨R8, hc8, hk8⟩ := hk7 r7 m7 hr7
          refine ⟨R8, hAg "lk_dec" (by decide) _ _ _ _ _ _ hc8, fun r8 m8 hr8 => ?_⟩
          have h8 := hk8 r8 m8 hr8
          dsimp only at h8 ⊢
          by_cases hnxt : r7.1 = 0#64
          · rw [ite_eq_left hnxt] at h8 ⊢; exact hOn _ _ _ h8
          · rw [ite_eq_right hnxt] at h8 ⊢; exact ih _ _ _ h8
    · rw [ite_eq_right hC] at h1 ⊢; exact hOn _ _ _ h1

public section

/-- **Compiled `lk_v2_ind_is_rec_arg` Soundness CPS Spec Lift (`v2Obs_canon_has_isRecArg_sound`):**
discharges `(sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_rec_arg"
(v2IndIsRecArgSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))`! -/
theorem v2Obs_canon_has_isRecArg_sound (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_rec_arg"
      (v2IndIsRecArgSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  let pre20 := sfV2IndPreFns.take 20
  let suf20 := sfV2IndPreFns.drop 21
  have hsp : sfV2IndPreFns = pre20 ++ lk_v2_ind_is_rec_arg :: suf20 := by
    dsimp only [pre20, suf20, sfV2IndPreFns]; rfl
  have hPreEq : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro =
      foldFnEnv ro sfBotCodeSpec Γ2 (pre20 ++ lk_v2_ind_is_rec_arg :: suf20) := by
    unfold sfV2IndCanonPreEnv sfV2IndPreEnv; rw [← hsp]
  rw [hPreEq]
  intro xs m Q X hs
  rw [foldFnEnv_append _ _ hx2]
  have hNotSuf : "lk_v2_ind_is_rec_arg" ∉ suf20.map Fn.name := by decide
  rw [show foldFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre20)
      (lk_v2_ind_is_rec_arg :: suf20) =
      foldFnEnv ro sfBotCodeSpec
        (extendFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre20) lk_v2_ind_is_rec_arg)
        suf20 from rfl]
  rw [foldFnEnv_eq_of_not_mem hNotSuf]
  dsimp only [extendFnEnv]; rw [show lk_v2_ind_is_rec_arg.name = "lk_v2_ind_is_rec_arg" from rfl,
    ite_eq_left rfl]
  refine ⟨rfl, rfl, ?_⟩
  have hAg : ∀ g ∈ ra_isRecArgCallees, ∀ as bs ys my P E,
      foldFnEnv ro sfBotCodeSpec Γ2 (pre20 ++ lk_v2_ind_is_rec_arg :: suf20) g as bs ys my P E →
      foldFnEnv ro sfBotCodeSpec Γ2 pre20 g as bs ys my P E := by
    intro g hg as bs ys my P E h
    have hall : ra_isRecArgCallees.all
        (fun nm => !((lk_v2_ind_is_rec_arg :: suf20).map Fn.name).contains nm) = true := by decide
    have hnot : ((lk_v2_ind_is_rec_arg :: suf20).map Fn.name).contains g = false := by
      have h1 := List.all_eq_true.mp hall g hg; simpa using h1
    have hnin : g ∉ (lk_v2_ind_is_rec_arg :: suf20).map Fn.name := fun hm => by
      have ht := List.contains_iff_mem.mpr hm; rw [ht] at hnot; cases hnot
    rw [foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
    exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
  have hs' : v2IndIsRecArgSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre20) xs m Q (fun _ _ _ _ =>
    False) := by
    rcases xs with ⟨st, t, ⟨⟩⟩
    dsimp only [v2IndIsRecArgSpec] at hs ⊢
    refine v2Rd64_mono hs fun rt _ h0 => v2Wr32_mono h0 fun _ h1 =>
      v2Rd64_mono h1 fun sh _ h2 => v2Rd64_mono h2 fun sn _ h3 => ?_
    obtain ⟨R1, hc1, hk1⟩ := h3
    refine ⟨R1, hAg "lk_inc" (by decide) _ _ _ _ _ _ hc1, fun r1 m1 hr1 => ?_⟩
    obtain ⟨R2, hc2, hk2⟩ := hk1 r1 m1 hr1
    refine ⟨R2, hAg "lk_v2_ind_tc_whnf" (by decide) _ _ _ _ _ _ hc2, fun r2 m2 hr2 => ?_⟩
    have h2 := hk2 r2 m2 hr2
    dsimp only at h2 ⊢
    by_cases h0c : r2.1 = 0#64
    · rw [ite_eq_left h0c] at h2 ⊢
      refine v2Rd64_mono h2 fun oldH _ h4 => v2Wr64_mono h4 fun _ h5 => v2Wr64_mono h5 fun _ h6 =>
        ?_
      obtain ⟨Rd, hcd, hkd⟩ := h6
      exact ⟨Rd, hAg "lk_dec" (by decide) _ _ _ _ _ _ hcd, hkd⟩
    · rw [ite_eq_right h0c] at h2 ⊢
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, ra_isRecLoop_restrict hAg (fun _ _ _ => ra_isRecTail_restrict hAg) k _ _ _ hk⟩
  exact func_wp_to_wpRoInd (UnivV2SimpleIndSoundHelpers.lk_v2_ind_is_rec_arg_wp
    (v2EnvSub_refl _) xs m Q _ hs')

/-- Field-closed `lk_v2_ind_is_rec_arg` spec on WHNF-inert clean constructor fields:
proves exact agreement with `vd.hasIndOcc ∧ (vd.parseRecField k f).isSome` AND preserves
`v2ObsLctxAllCdecl`, `v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, `v2ObsTcCachesReadyAt`, and
`ng.toNat ≤ ng'.toNat`! -/
@[expose] def v2ObsIsRecArgInertSpec (env : Spec.VEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) (rt pool : BitVec 64) :
    Spec [i64, i64] [i32] :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  fun (st, dom, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (te : BitVec 32)
      (nparams indName indConst ngPfx ng nindices : BitVec 64)
      (par ta lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (rest : Bag)
      (pfxNm : LkName) (domE : LkExpr) (lkenv4 : LkEnv) (lpsRec : List LkName)
      (allFids parFids : List LkName) (allTys : List VExpr) (j k : Nat) (vC : VInductCtor)
      (hk : k < vC.fields.length) (F : Mem 64 → Prop),
      let Rkeep := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      v2IndPosPre st rt pool envRaw stRaw lh ln te nparams indName indConst ngPfx ng nindices
        par ta H ext ed td lctxN rest pfxNm lkIt.name (.const lkIt.name (lps.map LkLevel.param))
        F m ∧
      nparams.toNat = params.length ∧ nindices.toNat = indices.length ∧
      ng.toNat + 256 < 0xFFFFFFFF ∧
      lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList ∧
      lps.Nodup ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      allFids.length = allTys.length ∧ allFids.Nodup ∧
      parFids.length = params.length ∧
      allFids.length = params.length + 1 + j + k ∧
      allFids.take params.length = parFids ∧
      (∀ p (_hp : p < nparams.toNat) (hpl : p < par.length) (hpf : p < parFids.length),
        LiveExprIn H (par[p]'hpl) (.fvar (parFids[p]'hpf)) ∧
        HeapReach H (rcSupp Rkeep) (par[p]'hpl)) ∧
      (∀ f ∈ allFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
      v2ObsEnvSlotsMatch H ed lkenv4 ∧ v2ObsLctxAllCdecl H lctxN ∧
      v2ObsLctxFreshAt pfxNm ng H lctxN ∧ v2ObsLctxNoDup H lctxN ∧
      v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td ∧
      LiveExprIn H dom domE ∧ HeapReach H (rcSupp Rkeep) dom ∧
      domE.structLooseBVarRange = 0 ∧
      v2ObsPiSpineInert lkenv4 domE = true ∧ v2ObsExprClean domE = true ∧
      v2ForallArity domE < 256 ∧
      vd.IsPosField k (vC.fields[k]'hk) ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) domE
        (((vd.shiftRec (vC.fields[k]'hk)).liftN 1 k).liftN j k) ∧
      ∀ (ret te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → ng.toNat ≤ ng'.toNat →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN → v2ObsLctxNoDup H' lctxN →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN td' →
        (te' = 0#32 → (ret ≠ 0#32 ↔
          (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) →
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ng ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m' →
        Q (ret, ()) m'

end

private theorem ra_parseRecField_idxs_noOcc {U : Nat} {params : List VExpr} {vIt : VInductType}
    {resLvl : VLevel} {hasLEB isKB : Bool} {fi : Nat} {f : VExpr}
    {recArgs recIdxs : List VExpr} {targetJ : Nat}
    (h : (v2Obs_singleVd U params vIt resLvl hasLEB isKB).parseRecField fi f =
      some (recArgs, targetJ, recIdxs)) :
    ∀ idx ∈ recIdxs, (v2Obs_singleVd U params vIt resLvl hasLEB isKB).hasIndOcc idx = false := by
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  have hVal : ∀ (t : VExpr) (d : Nat),
      vd.parseValidIndApp d t = some (targetJ, recIdxs) →
      ∀ idx ∈ recIdxs, vd.hasIndOcc idx = false := by
    intro t d hv; unfold VInductDecl.parseValidIndApp at hv
    cases hfn : t.getAppFn with
    | const nm ls =>
      rw [hfn] at hv
      by_cases hls : ls == vd.indLvls
      · simp only [hls, ↓reduceIte] at hv
        cases hfi : vd.findIndIdx nm with
        | none => rw [hfi] at hv; cases hv
        | some j0 =>
          rw [hfi] at hv; dsimp only at hv
          cases hty : vd.types[j0]? with
          | none => rw [hty] at hv; cases hv
          | some ty0 =>
            rw [hty] at hv
            by_cases hc :
                (t.getAppArgs.length == vd.numParams + ty0.indices.length &&
                  t.getAppArgs.take vd.numParams == VExpr.bvars vd.numParams d &&
                  (t.getAppArgs.drop vd.numParams).all fun idx => !vd.hasIndOcc idx) = true
            · simp only [hc, ↓reduceIte] at hv; cases hv
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
              exact hc.2
            · simp [hc] at hv
      · simp [hls] at hv
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hfn] at hv; cases hv
  have go : ∀ (acc : List VExpr) (e : VExpr),
      vd.parseRecFieldAux fi acc e = some (recArgs, targetJ, recIdxs) →
      ∀ idx ∈ recIdxs, vd.hasIndOcc idx = false := by
    intro acc e; induction e generalizing acc with
    | forallE d b _ ihb =>
      intro hp; unfold VInductDecl.parseRecFieldAux at hp
      by_cases hd : vd.hasIndOcc d = true
      · simp [hd] at hp
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp; exact ihb (acc ++ [d]) hp
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      intro hp; unfold VInductDecl.parseRecFieldAux at hp
      cases hv : vd.parseValidIndApp (fi + acc.length) _ with
      | none => rw [hv] at hp; cases hp
      | some p =>
        rw [hv] at hp; rcases p with ⟨tj, rI⟩; cases hp
        exact hVal _ _ hv
  exact go [] f h

private theorem ra_clean_hasOcc_mkAppN_self (indNm : LkName) (us : List LkLevel)
    (args : List LkExpr) :
    v2Obs_lkExprHasOcc indNm (v2Obs_lkMkAppN (.const indNm us) args) = true := by
  have go : ∀ (f : LkExpr) (xs : List LkExpr),
      v2Obs_lkExprHasOcc indNm f = true →
      v2Obs_lkExprHasOcc indNm (v2Obs_lkMkAppN f xs) = true := by
    intro f xs; induction xs generalizing f with
    | nil => exact id
    | cons a as ih =>
      intro hf; exact ih (.app f a) (by simp [v2Obs_lkExprHasOcc, hf])
  exact go (.const indNm us) args (by simp [v2Obs_lkExprHasOcc])

private theorem ra_trLit_ne_forallE (l : LkLiteral) (d b : VExpr) : trLit l ≠ .forallE d b := by
  cases l with
  | natVal n =>
    cases n with
    | zero => simp [trLit, trNatLit, vNatZero]
    | succ k => simp [trLit, trNatLit, vNatSucc]
  | strVal s => simp [trLit, trStrLit]

private theorem ra_vLCtxLookupFVar_allLam_bvar {es : List (Option LkName × VLocalDecl)}
    {fid : LkName} {v : VExpr}
    (hA : ∀ entry ∈ es, ∃ fv? t, entry = (fv?, .vlam t))
    (hLu : vLCtxLookupFVar es fid = some v) : ∃ k, v = .bvar k := by
  induction es generalizing v with
  | nil => cases hLu
  | cons e es ih =>
    obtain ⟨fv?, t, rfl⟩ := hA e List.mem_cons_self
    cases fv? with
    | none =>
      simp only [vLCtxLookupFVar] at hLu
      cases hR : vLCtxLookupFVar es fid with
      | none => rw [hR] at hLu; cases hLu
      | some ev =>
        rw [hR] at hLu; simp only [Option.map_some, Option.some.injEq] at hLu
        obtain ⟨k, rfl⟩ := ih (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
        exact ⟨k + 1, by simpa [VExpr.liftN] using hLu.symm⟩
    | some f =>
      simp only [vLCtxLookupFVar] at hLu
      by_cases hEq : (f == fid) = true
      · rw [ite_eq_left hEq] at hLu; cases hLu; exact ⟨0, rfl⟩
      · rw [ite_eq_right hEq] at hLu
        cases hR : vLCtxLookupFVar es fid with
        | none => rw [hR] at hLu; cases hLu
        | some ev =>
          rw [hR] at hLu; simp only [Option.map_some, Option.some.injEq] at hLu
          obtain ⟨k, rfl⟩ := ih (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
          exact ⟨k + 1, by simpa [VExpr.liftN] using hLu.symm⟩

private theorem ra_vLCtxLookupBVar_allLam_bvar {es : List (Option LkName × VLocalDecl)}
    {i : Nat} {v : VExpr}
    (hA : ∀ entry ∈ es, ∃ fv? t, entry = (fv?, .vlam t))
    (hLu : vLCtxLookupBVar es i = some v) : ∃ k, v = .bvar k := by
  induction es generalizing i v with
  | nil => cases hLu
  | cons e es ih =>
    obtain ⟨fv?, t, rfl⟩ := hA e List.mem_cons_self
    cases i with
    | zero => simp only [vLCtxLookupBVar, Option.some.injEq] at hLu; exact ⟨0, hLu.symm⟩
    | succ i' =>
      simp only [vLCtxLookupBVar] at hLu
      cases hR : vLCtxLookupBVar es i' with
      | none => rw [hR] at hLu; cases hLu
      | some ev =>
        rw [hR] at hLu; simp only [Option.map_some, Option.some.injEq] at hLu
        obtain ⟨k, rfl⟩ := ih (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
        exact ⟨k + 1, by simpa [VExpr.liftN] using hLu.symm⟩

private theorem ra_isRecTail_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec allFids parFids : List LkName}
    {allTys params indices : List VExpr} {lkIt : LkInductiveType} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {lkenv4 : LkEnv}
    {vC : VInductCtor} {k : Nat} {hk : k < vC.fields.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices : BitVec 64}
    {par lctx0 : List (BitVec 64)} {H0 : LkHeapMap} {ext0 : AllocMap} {ed : LkDecodeEnvData}
    {rest : Bag} {pfxNm : LkName} {F : Mem 64 → Prop} {Q : Post [i32]}
    {cur steps lh ln ng : BitVec 64} {te : BitVec 32}
    {ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    {m : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧ lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hNdLps : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hAllLen : allFids.length = allTys.length)
    (hParLen : parFids.length = params.length)
    (hParLe : params.length ≤ allFids.length) (hParPfx : allFids.take params.length = parFids)
    (hngLe0 : ng0.toNat ≤ ng.toNat) (hngBd : ng.toNat ≤ ng0.toNat + 256)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSubLctx : ∀ p ∈ lctx0, p ∈ lctxN)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hPar0 : ∀ p (hp : p < nparams.toNat) (hpl : p < par.length),
      LiveExprIn H0 (par[p]'hpl) (.fvar (parFids[p]'(by omega))) ∧
      HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[p]'hpl))
    (hPres0 : LkDecodePreservesReach (H0, ext0) (H, ext)
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) mX →
          q ∈ mX))
    (hSlotM : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td)
    (hOkCond : te = 0#32 → cur ≠ 0#64 ∧ steps.ult 256#64 = true)
    (hCurSpec :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      te = 0#32 → cur ≠ 0#64 → steps.ult 256#64 = true →
      ∃ curE : LkExpr, LiveExprIn H cur curE ∧ v2ObsExprClean curE = true ∧
        curE.structLooseBVarRange = 0 ∧
        ((vd.hasIndOcc (vC.fields[k]'hk) = false ∧
          ∃ curV, vd.hasIndOcc curV = false ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) curE
              curV) ∨
         (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
          ∃ shiftedRecIdxs : List VExpr, shiftedRecIdxs.length = indices.length ∧
            (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) curE
              (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                (VExpr.bvars params.length (allFids.length - params.length) ++ shiftedRecIdxs)))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m)
    (hQ :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ (ret te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → ng0.toNat ≤ ng'.toNat →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctx0 →
        v2ObsLctxFreshAt pfxNm ng' H' lctx0 → v2ObsLctxNoDup H' lctx0 →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctx0 td' →
        (te' = 0#32 → (ret ≠ 0#32 ↔
          (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) →
        v2IndPosPost st rt pool envRaw stRaw lh0 ln0 te' nparams indName indConst ngPfx ng0 ng'
          nindices par ta' H0 H' ext0 ext' ed td' lctx0 rest F m' →
        Q (ret, ()) m') :
    v2IndIsRecTail Γc st rt lh0 ln0 Q cur steps m := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  have hFinStep : ∀ (ret teF : BitVec 32) (taF : List (BitVec 64)) (mF : Mem 64),
      taF.length = 32 → (ret = 0#32 ∨ ret = 1#32) →
      (teF = 0#32 → (ret ≠ 0#32 ↔
        (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
         (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teF H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par taF F) mF →
      UnivV2SimpleIndSoundBuild.v2IndDecOpt Γc rt cur (v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) lh0 (v2Wr64 (st + 176#64) ln0
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ())))))) mF := by
    intro ret teF taF mF htaFL hret hIff hPreF
    have hAfterCur : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest))))))) H H1 →
        v2IndTcPre st rt pool envRaw stRaw lh ln teF H1 ext ed td lctxN
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par taF F) m1 →
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) lh0 (v2Wr64 (st + 176#64) ln0
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q (ret, ()))))) m1 := by
      intro H1 m1 hle1 hPre1
      have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp Rkeep0) lh0 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hLctx0 hne)
      have hLctx0_1 : LiveLctxChainMemSafe H1 lctx0 lh0 := by
        cases hLctx0 with
        | nil => exact .nil
        | cons h1 hc hent htl =>
          have h01 := LkHeapLeOn.trans hPres0.2 (hle1.anti fun q hq =>
            heapReach_mono_roots (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hPres0.2 (fun _ hx =>
                TwoZoneReach.root hx) q hq))
          exact liveLctxChainMemSafe_mono_on h01 (heapClosed_reach H0 _)
            (hLh0R0 (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
      refine v2Obs_bm_restore_lctx_step hDec hLctx0_1 hPre1 fun H2 m2 hle12 hPre2 => ?_
      have hleR2 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag Rkeep0))) H H2 :=
        LkHeapLeOn.trans
          (hle1.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
          (hle12.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hle1.anti fun q' hq' => heapReach_mono_roots
                (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq')
              (fun _ hx => TwoZoneReach.root hx) q hq))
      have hSlot2 : v2ObsEnvSlotsMatch H2 ed lkenv4 :=
        v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPreF.2.2.2.1 hPre2.2.2.2.2.2.2.2.2.1.1.1
          (hleR2.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlotM
      have hLctx0_H : LiveLctxChainMemSafe H lctx0 lh0 := by
        cases hLctx0 with
        | nil => exact .nil
        | cons h1 hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hPres0.2 (heapClosed_reach H0 _)
            (hLh0R0 (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
      have hLh0R_H : lh0 ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag Rkeep0)) lh0 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hLctx0_H hne)
      have hAllCd2 : v2ObsLctxAllCdecl H2 lctx0 :=
        v2Obs_lctxAllCdecl_mono hleR2 hLctx0_H hLh0R_H (fun p hp => hAllCd p (hSubLctx p hp))
      have hFrL2 : v2ObsLctxFreshAt pfxNm ng H2 lctx0 :=
        v2ObsLctxFreshAt_mono hleR2 hPre2.2.2.2.2.2.2.2.2.1.1.1 hLctx0_H hLh0R_H (Nat.le_refl _)
          (fun p hp => hFrL p (hSubLctx p hp))
      have hNdL2 : v2ObsLctxNoDup H2 lctx0 :=
        v2ObsLctxNoDup_mono hleR2 hPre2.2.2.2.2.2.2.2.2.1.1.1 hLctx0_H hLh0R_H
          (fun p1 hp1 p2 hp2 => hNdL p1 (hSubLctx p1 hp1) p2 (hSubLctx p2 hp2))
      have hRdy2 : v2ObsTcCachesReadyAt pfxNm ng H2 envRaw ed lctx0 td :=
        v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPreF.2.2.2.2.1
          hLctx0_H hPre2.2.2.2.2.2.2.2.2.1.1.1
          (hleR2.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (Nat.le_refl _)
          (v2Obs_tcCachesReadyAt_sub hSubLctx (Nat.le_refl _) hRdy)
      have hPres2 : LkDecodePreservesReach (H0, ext0) (H2, ext) Rkeep0
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 teF
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par taF F) mX →
              q ∈ mX) := by
        have hUpd := v2_pos_pres_upd (lh2 := lh0) (ln2 := ln0) (e2 := teF) (ng2 := ng) (ta2 := taF)
          (by rw [htaFL, htaL]) hPres0
        have hleK : LkHeapLeOn (HeapReach H (rcSupp Rkeep0)) H H2 :=
          hleR2.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq
        exact v2_pos_pres_trans hUpd ⟨lkDecodePreservesOn_of_heapLeOn hleK (fun _ _ _ h => h), hleK⟩
      exact hQ ret teF ng taF H2 ext td m2 hret hngLe0 hSlot2 hAllCd2 hFrL2 hNdL2 hRdy2 hIff
        ⟨htaFL, hngBd, hPres2, hPre2⟩
    exact v2Obs_bm_decOpt_step hDec hPreF hAfterCur
  dsimp only [v2IndIsRecTail]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  dsimp only
  by_cases hC : te = 0#32 ∧ cur ≠ 0#64 ∧ steps.ult 256#64 = true
  · rw [ite_eq_left hC]
    obtain ⟨rfl, hcurNe, hstepsLt⟩ := hC
    obtain ⟨curE, hcurL, hcurCl, hcurLc, hCase⟩ := hCurSpec rfl hcurNe hstepsLt
    let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
        rest)))))
    have hcurR : HeapReach H (rcSupp Rall) cur := TwoZoneReach.root (by
      simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr, hcurNe, ↓reduceIte, bagSingle]; omega)
    have hLift0 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H (rcSupp Rall) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hPres0.2 (fun _ hx =>
          TwoZoneReach.root hx) p hp)
    have hIndNm := liveNameIn_mono_on hPres0.2 (heapClosed_reach H0 _) hIndNmR0 hIndNm0
    have hIc := liveExprIn_mono_on hPres0.2 (heapClosed_reach H0 _) hIcR0 hIc0
    have hParL : ∀ p (hp : p < nparams.toNat) (hpl : p < par.length),
        LiveExprIn H (par[p]'hpl) (.fvar (parFids[p]'(by omega))) ∧
        HeapReach H (rcSupp Rall) (par[p]'hpl) := fun p hp hpl =>
      ⟨liveExprIn_mono_on hPres0.2 (heapClosed_reach H0 _) (hPar0 p hp hpl).2 (hPar0 p hp hpl).1,
       hLift0 _ (hPar0 p hp hpl).2⟩
    let Fva : Mem 64 → Prop :=
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F
    have hSpUpd : ∀ ta' : List (BitVec 64), ta'.length = 32 →
        v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta' F)) :=
      fun ta' hta'L => v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h1 =>
        v2_extFramed_array64_len (ext := AllocMap.insert AllocMap.empty q 1)
          (arr := st + 2096#64) (xs := ta) (ys := ta')
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ F) (by omega)
          (fun q' _ hq' m1 hm1 => by
            simp only [AllocMap.insert] at hq'; split at hq'
            · subst ‹q' = q›; exact h1 m1 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm1)
            · simp [AllocMap.empty] at hq')
          q 1 (by simp [AllocMap.insert]) mx
          (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
    have hFrVa : ∀ ta' : List (BitVec 64), ta'.length = 32 →
        LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta' ⋆ Fva) := fun ta' hta'L q c hq mx hmx =>
      v2_extFramed_array64_len (arr := st + 2096#64) (xs := ta) (ys := ta')
        (F := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ Fva) (by omega)
        (fun q' c' hq' m1 hm1 => hPre.2.2.2.2.2.2.2.2.2.2.1 q' c' hq' m1 (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; unfold Fva at hm1; fperm hm1))
        q c hq mx (by fperm hmx)
    have hmVa : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ Fva) m := by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; unfold Fva; fperm hm0
    rcases hCase with ⟨hNoF, curV, hNoV, hCurTr⟩ | ⟨hYesF, hRecS, shiftedRecIdxs, hShL, hShNo,
      hCurTr⟩
    · refine v2Call1_mono (v2Obs_validApp_walk hPosHelp hEqvH hnpLe hniLe hparL htaL
        (by omega) hPre.2.2.2.2.2.2.2.2.1 hcurL hcurR hIc (hLift0 _ hIcR0) hIndNm (hLift0 _
          hIndNmR0)
        hParL hFrVa hmVa) fun vid m2 ⟨⟨ta2, hta2L, hm2⟩, hvid3, hvid1⟩ => ?_
      have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2 F) m2 :=
        ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
         hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1,
         hSpUpd ta2 hta2L,
         fun q c hq mx hmx => hFrVa ta2 hta2L q c hq mx (by
           unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx; unfold Fva; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; unfold Fva at hm2; fperm hm2⟩
      have hNe1 : vid ≠ 1#32 := fun h1 => by
        obtain ⟨idxEs, _, hCurEq, _⟩ := hvid1 h1
        have hT := ra_clean_hasOcc_mkAppN_self lkIt.name (lps.map LkLevel.param)
          (parFids.map LkExpr.fvar ++ idxEs)
        have hF : v2Obs_lkExprHasOcc lkIt.name curE = false :=
          v2Obs_trExprS_clean_noIndOcc (indNm := lkIt.name) (indices := indices) (vCtors := vCtors)
            (params := params) (resLvl := resLvl) (hasLEB := hasLEB) (isKB := isKB)
            hcurCl hCurTr hNoV
        rw [← hCurEq, hF] at hT; cases hT
      rcases hvid3 with rfl | rfl | rfl
      · rw [ite_eq_right (by decide)]
        exact hFinStep 0#32 0#32 ta2 m2 hta2L (Or.inl rfl)
          (fun _ => ⟨fun h => absurd rfl h, fun ⟨hT, _⟩ => by rw [hNoF] at hT; cases hT⟩) hPre2
      · exact absurd rfl hNe1
      · rw [ite_eq_left rfl]
        exact v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre2 fun m3 hPre3 =>
          hFinStep 0#32 15#32 ta2 m3 hta2L (Or.inl rfl) (fun h => absurd h (by decide)) hPre3
    · obtain ⟨idxEs, hIdxL, hCurEq, hIdxNo⟩ := v2Obs_trExprS_clean_indApp hcurCl hcurLc hNonLit
        hNdLps hElim hAllLen hParLen hParLe hParPfx hShNo hCurTr
      rw [hCurEq] at hcurL
      refine v2Call1_mono (v2Obs_validApp_of_valid_ne0 hPosHelp hEqvH hnpLe hniLe hparL htaL
        (by omega) (by omega) hIdxNo hPre.2.2.2.2.2.2.2.2.1 hcurL hcurR hIc (hLift0 _ hIcR0)
        hIndNm (hLift0 _ hIndNmR0) hParL hFrVa hmVa) fun vid m2 ⟨⟨ta2, hta2L, hm2⟩, hvid2⟩ => ?_
      have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta2 F) m2 :=
        ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
         hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1,
         hSpUpd ta2 hta2L,
         fun q c hq mx hmx => hFrVa ta2 hta2L q c hq mx (by
           unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx; unfold Fva; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; unfold Fva at hm2; fperm hm2⟩
      rcases hvid2 with rfl | rfl
      · rw [ite_eq_right (by decide)]
        exact hFinStep 1#32 0#32 ta2 m2 hta2L (Or.inr rfl)
          (fun _ => ⟨fun _ => ⟨hYesF, hRecS⟩, fun _ => by decide⟩) hPre2
      · rw [ite_eq_left rfl]
        exact v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre2 fun m3 hPre3 =>
          hFinStep 0#32 15#32 ta2 m3 hta2L (Or.inl rfl) (fun h => absurd h (by decide)) hPre3
  · rw [ite_eq_right hC]
    have hTeNe : te ≠ 0#32 := fun h0 => hC ⟨h0, hOkCond h0⟩
    exact hFinStep 0#32 te ta m htaL (Or.inl rfl) (fun h => absurd h hTeNe) hPre

public section

/-- Reusable fresh-push preservation helper: pushing a fresh `cdecl` with id
`LkName.num pfxNm ng.toNat` onto `lctxN` preserves both `v2ObsLctxAllCdecl` and
`v2ObsTcCachesReadyAt`! -/
theorem v2Obs_lctx_push_allCdecl_ready {pfxNm : LkName} {stRaw envRaw lh lh1 ng ng1 : BitVec 64}
    {H H1 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN lctxN1 : List (BitVec 64)} {R : Bag} {domE : LkExpr}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hWf1 : LkHeapWf H1)
    (hle1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H H1)
    (hngLe : ng.toNat ≤ ng1.toNat) (hPush : lctxN1 = lh1 :: lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ng H lctxN)
    (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td)
    (hLocTy1 : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ng.toNat) domE) :
    v2ObsLctxAllCdecl H1 lctxN1 ∧ v2ObsTcCachesReadyAt pfxNm ng1 H1 envRaw ed lctxN1 td := by
  let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  have hNotOld : ∀ ty', ¬ v2ObsLctxFvarTy H1 lctxN (.num pfxNm ng.toNat) ty' := by
    intro ty' hOld
    obtain ⟨p, dp, np, ip, fp, up, tp, _, _, _, hp, hcP, hcD, _, hFp, _, _⟩ := hOld
    have hP0 : HeapReach H (rcSupp Rall) p := by
      have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64}, LiveLctxChainMemSafe H ns q →
          (q ≠ 1#64 → HeapReach H (rcSupp Rall) q) → p ∈ ns → HeapReach H (rcSupp Rall) p := by
        intro ns; induction ns with
        | nil => intro _ _ _ hm; cases hm
        | cons nd tl iht =>
          intro q hch hqR hm; cases hch with
          | cons _ hc _ htl =>
            have hndR := hqR (fun h => by subst h; exact absurd hc.2.1 (by decide))
            rcases List.mem_cons.mp hm with rfl | hmem
            · exact hndR
            · exact iht htl (fun _ => TwoZoneReach.step hndR (Or.inl ⟨0, [_, _], _, hc, by simp⟩))
                hmem
      exact go hLctx (fun hne => heapReach_mono_roots
        (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hLctx hne)) hp
    have hEnt0 : ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
        LiveLctxEntryMemSafe H dp0 fid0 := by
      have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64}, LiveLctxChainMemSafe H ns q →
          p ∈ ns → ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
            LiveLctxEntryMemSafe H dp0 fid0 := by
        intro ns; induction ns with
        | nil => intro _ _ hm; cases hm
        | cons nd tl iht =>
          intro q hch hm; cases hch with
          | cons _ hc hent htl =>
            rcases List.mem_cons.mp hm with rfl | hmem
            · exact ⟨_, _, _, _, hc, hent⟩
            · exact iht htl hmem
      exact go hLctx hp
    obtain ⟨dp0, np0, sc0, fid0, hcP0, hEnt0⟩ := hEnt0
    have hcP0_1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn hP0 hcP0
    have hdpEq : dp0 = dp := by
      rcases hcP0_1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
      · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
        · cases hpe
      · cases hpe
    subst hdpEq
    have hRdp0 : HeapReach H (rcSupp Rall) dp0 :=
      TwoZoneReach.step hP0 (Or.inl ⟨0, [dp0, np0], _, hcP0, by simp⟩)
    have hFidEq : fid0 = .num pfxNm ng.toNat := by
      rcases hEnt0 with ⟨ip0, fp0, up0, tp0, _, _, _, _, hcD0, _, hFp0, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, hcD0, _⟩
      · have hcD0_1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn hRdp0 hcD0
        have hfpEq : fp0 = fp := by
          rcases hcD0_1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
          · rcases hcD.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
            · rw [ho1] at ho2; cases ho2
              have hobs : [ip0, fp0, up0, tp0] = [ip, fp, up, tp] := by
                have h := hp1.symm.trans hp2; injection h
              cases hobs; rfl
            · cases hpe
          · cases hpe
        exact liveNameIn_func hWf1 (liveNameIn_mono_on hle1 (heapClosed_reach H _)
          (TwoZoneReach.step hRdp0 (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)) hFp0)
          (hfpEq ▸ hFp)
      · have hcD0_1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn hRdp0 hcD0
        rcases hcD0_1.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩
        · rcases hcD.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hpe
        · cases hpe
    exact Nat.lt_irrefl _ (hFrL p hp dp0 np0 sc0 fid0 hcP0 hEnt0 ng.toNat hFidEq)
  have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN1 := by
    rw [hPush]
    exact v2Obs_lctxAllCdecl_of_fvarTy (hPush ▸ hLocTy1) hNotOld
      (v2Obs_lctxAllCdecl_mono hle1 hLctx
        (fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hLctx hne)) hAllCd)
  have hRdy1 : v2ObsTcCachesReadyAt pfxNm ng1 H1 envRaw ed lctxN1 td := by
    rw [hPush]
    refine v2Obs_tcCachesReadyAt_push_fresh hngLe (fun fid' tyE' hHead => ?_)
      (v2Obs_tcCachesReadyAt_mono (R := R) hTc hLctx hWf1 hle1 (Nat.le_refl _) hRdy)
    obtain ⟨p, dp, np, ip, fp, up, tp, _, _, _, hp, hcP, hcD, _, hFp, _, _⟩ := hHead
    have hpEq : p = lh1 := List.mem_singleton.mp hp
    subst hpEq
    obtain ⟨p', dp', np', ip', fp', up', tp', idx', un', sc', hp', hcP', hcD', hIdx', hFp', hUn',
      hTp'⟩ :=
      (hPush ▸ hLocTy1)
    rcases List.mem_cons.mp hp' with rfl | htl'
    · have hdpE : dp = dp' := by
        rcases hcP.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
        · rcases hcP'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2
            have hobs : [dp, np] = [dp', np'] := by
              have h := hp1.symm.trans hp2; injection h
            cases hobs; rfl
          · cases hpe
        · cases hpe
      subst hdpE
      have hfpE : fp = fp' := by
        rcases hcD.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
        · rcases hcD'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2
            have hobs : [ip, fp, up, tp] = [ip', fp', up', tp'] := by
              have h := hp1.symm.trans hp2; injection h
            cases hobs; rfl
          · cases hpe
        · cases hpe
      exact liveNameIn_func hWf1 hFp (hfpE ▸ hFp')
    · exact False.elim (hNotOld domE ⟨p', dp', np', ip', fp', up', tp', idx', un', sc', htl',
        hcP', hcD', hIdx', hFp', hUn', hTp'⟩)
  exact ⟨hAllCd1, hRdy1⟩

end

private theorem ra_semNext_of_inst
    {env : Spec.VEnv} {lps lpsRec allFids : List LkName}
    {params indices allTys : List VExpr} {lkIt : LkInductiveType} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {lkenv4 : LkEnv}
    {vC : VInductCtor} {j k : Nat} {hk : k < vC.fields.length}
    {steps : BitVec 64} {fidNew un : LkName} {domE bdE nxtE : LkExpr} {bi : LkBinderInfo}
    (hAllLen : allFids.length = allTys.length)
    (hArNxt : v2ForallArity nxtE = v2ForallArity bdE)
    (hSteps1 : (steps + 1#64).toNat = steps.toNat + 1)
    (hBdLc : bdE.structLooseBVarRange - 1 = 0)
    (hΔFresh : vLCtxFreshFVar (v2ObsPushLams .empty allFids allTys) fidNew)
    (hEqvNxt : (bdE.instantiatePure 0 [.fvar fidNew] false).eqv nxtE = true)
    (hSem :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.hasIndOcc (vC.fields[k]'hk) = false ∧
        ∃ curV, vd.hasIndOcc curV = false ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys)
            (.forallE un domE bdE bi) curV) ∨
      (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
        (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
        ∃ (remArgs shiftedRecIdxs : List VExpr),
          remArgs.length = 1 + v2ForallArity bdE ∧ shiftedRecIdxs.length = indices.length ∧
          allFids.length + remArgs.length =
            params.length + 1 + j + k + (steps.toNat + remArgs.length) ∧
          (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys)
            (.forallE un domE bdE bi)
            (VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length
                (allFids.length + remArgs.length - params.length) ++ shiftedRecIdxs))))) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    ∃ dV : VExpr,
      (vd.hasIndOcc (vC.fields[k]'hk) = false ∧
        ∃ curV', vd.hasIndOcc curV' = false ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams .empty (allFids ++ [fidNew]) (allTys ++ [dV])) nxtE curV') ∨
      (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
        (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
        ∃ (remArgs' shiftedRecIdxs : List VExpr),
          remArgs'.length = v2ForallArity nxtE ∧ shiftedRecIdxs.length = indices.length ∧
          (allFids ++ [fidNew]).length + remArgs'.length =
            params.length + 1 + j + k + ((steps + 1#64).toNat + remArgs'.length) ∧
          (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams .empty (allFids ++ [fidNew]) (allTys ++ [dV])) nxtE
            (VExpr.foralls remArgs' (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length
                ((allFids ++ [fidNew]).length + remArgs'.length - params.length) ++
                shiftedRecIdxs)))) := by
  have hPushEq : ∀ (dV : VExpr),
      (v2ObsPushLams .empty allFids allTys).pushLam (some fidNew) dV =
        v2ObsPushLams .empty (allFids ++ [fidNew]) (allTys ++ [dV]) := fun dV => by
    rw [v2ObsPushLams_append .empty hAllLen]; rfl
  rcases hSem with ⟨hNoF, curV, hNoV, hTr⟩ | ⟨hYesF, hRecS, remA, shI, hRL, hIL, hTot, hNo, hTr⟩
  · cases hTr with
    | @forallE _ _ _ _ _ dV bV _ hBdTr =>
      simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff] at hNoV
      refine ⟨dV, Or.inl ⟨hNoF, bV, hNoV.2,
        v2Obs_eqv_trExprS hEqvNxt (by
          rw [← hPushEq dV]; exact trExprS_open_fvar hΔFresh (by omega) hBdTr)⟩⟩
  · cases remA with
    | nil => simp at hRL; omega
    | cons dV remA' =>
      simp only [VExpr.foralls] at hTr
      cases hTr with
      | forallE _ hBdTr =>
        refine ⟨dV, Or.inr ⟨hYesF, hRecS, remA', shI, by simp at hRL; omega, hIL,
          by simp [hSteps1] at hTot ⊢; omega, hNo,
          v2Obs_eqv_trExprS hEqvNxt (by
            rw [← hPushEq dV]
            have hEqB : (allFids ++ [fidNew]).length + remA'.length - params.length =
                allFids.length + (dV :: remA').length - params.length := by simp; omega
            rw [hEqB]; exact trExprS_open_fvar hΔFresh (by omega) hBdTr)⟩⟩

private theorem ra_isRecLoop_inst_step {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec parFids allFids : List LkName}
    {params indices allTys : List VExpr} {lkIt : LkInductiveType} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {lkenv4 : LkEnv}
    {vC : VInductCtor} {j k rem : Nat} {hk : k < vC.fields.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices : BitVec 64}
    {cur steps lh ng lh1 ln1 ng1 loc unP domP bdP : BitVec 64}
    {par ta lctx0 lctxN lctxN1 : List (BitVec 64)}
    {H0 H H1 : LkHeapMap} {ext0 ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {pfxNm un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {sc : List UInt8} {F : Mem 64 → Prop} {Q : Post [i32]} {m2 : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧ lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hNdLps : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParLen : parFids.length = params.length)
    (hAllLen : allFids.length = allTys.length) (hAllNd : allFids.Nodup)
    (hParLe : params.length ≤ allFids.length) (hParPfx : allFids.take params.length = parFids)
    (hrem : rem = v2ForallArity bdE) (hArBd : steps.toNat + (1 + v2ForallArity bdE) < 256)
    (hng0 : ng0.toNat ≤ ng.toNat) (hng1Le : ng.toNat ≤ ng1.toNat)
    (hng1Bd : ng1.toNat ≤ ng0.toNat + (steps.toNat + 1))
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hLctxH : LiveLctxChainMemSafe H lctxN lh)
    (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1) (hSubL : ∀ p ∈ lctx0, p ∈ lctxN)
    (hLctx1Eq : lctxN1 = lh1 :: lctxN)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hPar0 : ∀ p (hp : p < nparams.toNat) (hpl : p < par.length),
      LiveExprIn H0 (par[p]'hpl) (.fvar (parFids[p]'(by omega))) ∧
      HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[p]'hpl))
    (hAllIn : ∀ f ∈ allFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hle1All : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H1)
    (hPres01 : LkDecodePreservesReach (H0, ext0) (H1, ext)
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 0#32
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mX →
          q ∈ mX))
    (hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenv4) (hAllCd1 : v2ObsLctxAllCdecl H1 lctxN1)
    (hFr1 : v2ObsLctxFreshAt pfxNm ng1 H1 lctxN1) (hNd1 : v2ObsLctxNoDup H1 lctxN1)
    (hRdy1 : v2ObsTcCachesReadyAt pfxNm ng1 H1 envRaw ed lctxN1 td)
    (hCurNe : cur ≠ 0#64) (hloc0 : loc ≠ 0#64)
    (hcPi : LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL : LiveExprIn H bdP bdE)
    (hBdLc : bdE.structLooseBVarRange - 1 = 0)
    (hCurIn : v2ObsPiSpineInert lkenv4 bdE = true)
    (hBdCl : v2ObsExprClean bdE = true)
    (hLocL1 : LiveExprIn H1 loc (.fvar (.num pfxNm ng.toNat)))
    (hLocTy1 : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ng.toNat) domE)
    (hNotOld1 : ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)
    (hSem :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.hasIndOcc (vC.fields[k]'hk) = false ∧
        ∃ curV, vd.hasIndOcc curV = false ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys)
            (.forallE un domE bdE bi) curV) ∨
      (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
        (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
        ∃ (remArgs shiftedRecIdxs : List VExpr),
          remArgs.length = 1 + v2ForallArity bdE ∧ shiftedRecIdxs.length = indices.length ∧
          allFids.length + remArgs.length =
            params.length + 1 + j + k + (steps.toNat + remArgs.length) ∧
          (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys)
            (.forallE un domE bdE bi)
            (VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length
                (allFids.length + remArgs.length - params.length) ++ shiftedRecIdxs)))))
    (hPre1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 0#32 H1 ext ed td lctxN1
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) m2)
    (hQ :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ (ret te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → ng0.toNat ≤ ng'.toNat →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctx0 →
        v2ObsLctxFreshAt pfxNm ng' H' lctx0 → v2ObsLctxNoDup H' lctx0 →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctx0 td' →
        (te' = 0#32 → (ret ≠ 0#32 ↔
          (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) →
        v2IndPosPost st rt pool envRaw stRaw lh0 ln0 te' nparams indName indConst ngPfx ng0 ng'
          nindices par ta' H0 H' ext0 ext' ed td' lctx0 rest F m' →
        Q (ret, ()) m')
    (ih :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ (cur' steps' lh' ln' ng' : BitVec 64) (ta' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (curE' : LkExpr) (allFids' : List LkName) (allTys' : List VExpr) (m' : Mem 64),
        rem = v2ForallArity curE' →
        steps'.toNat + v2ForallArity curE' < 256 →
        ng0.toNat ≤ ng'.toNat → ng'.toNat ≤ ng0.toNat + steps'.toNat →
        ta'.length = 32 →
        allFids'.length = allTys'.length → allFids'.Nodup →
        params.length ≤ allFids'.length → allFids'.take params.length = parFids →
        (∀ f ∈ allFids', ∃ tyE, v2ObsLctxFvarTy H' lctxN' f tyE) →
        (∀ p ∈ lctx0, p ∈ lctxN') →
        LkDecodePreservesReach (H0, ext0) (H', ext')
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' 0#32
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F) mX →
              q ∈ mX) →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td' →
        cur' ≠ 0#64 → LiveExprIn H' cur' curE' → curE'.structLooseBVarRange = 0 →
        v2ObsPiSpineInert lkenv4 curE' = true → v2ObsExprClean curE' = true →
        ((vd.hasIndOcc (vC.fields[k]'hk) = false ∧
          ∃ curV, vd.hasIndOcc curV = false ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids' allTys')
              curE' curV) ∨
         (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
          ∃ (remArgs shiftedRecIdxs : List VExpr),
            remArgs.length = v2ForallArity curE' ∧ shiftedRecIdxs.length = indices.length ∧
            allFids'.length + remArgs.length =
              params.length + 1 + j + k + (steps'.toNat + remArgs.length) ∧
            (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids' allTys') curE'
              (VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                (VExpr.bvars params.length
                  (allFids'.length + remArgs.length - params.length) ++ shiftedRecIdxs))))) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' 0#32 H' ext' ed td' lctxN'
          (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F) m' →
        v2IndIsRecLoop Γc st rt (v2IndIsRecTail Γc st rt lh0 ln0 Q) rem cur' steps' m') :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) (fun inst m4 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m5 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m6 =>
            if inst = 0#64 then v2Wr32 (st + 164#64) 15#32
              (v2IndIsRecTail Γc st rt lh0 ln0 Q 0#64 steps) m6
            else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun nxt m7 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8 =>
                if nxt = 0#64 then v2IndIsRecTail Γc st rt lh0 ln0 Q 0#64 steps m8
                else v2IndIsRecLoop Γc st rt (v2IndIsRecTail Γc st rt lh0 ln0 Q) rem nxt
                  (steps + 1#64) m8) m7) m6) m5) m4) m3) m2 := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  let fidNew : LkName := .num pfxNm ng.toNat
  have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
    hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcPi1 := lkTwoZoneCtor_monoOn hle1All.to_lkHeapMonoOn
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) hcPi
  have ⟨eBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m2) hGet
    (hGetBd1 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hb, hmx⟩ => ?_
  cases hb; cases hmx
  have hBdL1 : LiveExprIn H1 bdP bdE :=
    liveExprIn_mono_on hle1All (heapClosed_reach H _)
      (TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega))
        (v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)).1) hBdL
  have hBdR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)) eBd1
  have hLocR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) loc :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hloc0, ↓reduceIte, bagSingle]; omega)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun inst m4 => ∃ H2, H1 ⊆_heap H2 ∧
      v2HeapInv H2 (if inst = 0#64 then bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        else rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) inst) ∧
      (inst ≠ 0#64 → LiveExprIn H2 inst (bdE.instantiatePure 0 [.fvar fidNew] false)) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 0#32 H1 ext ed td
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F)) m4)
    hInst
    ⟨H1, ext, bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))),
     bdE, .fvar fidNew,
     v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 0#32 H1 ext ed td
       (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F),
     hPre1.2.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.2.2.1,
     hBdL1, hBdR1, hLocL1, hLocR1, hPre1.2.2.2.2.2.2.2.2.2.2.2,
     fun inst H2 m4 hle12 hInv2 hInstL hm4 => ⟨H2, hle12, hInv2, hInstL, hm4⟩⟩)
    fun inst m4 ⟨H2, hle12H, hInv2, hInstL, hm4⟩ => ?_
  have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) H1 H2 :=
    fun p o _ h => hle12H p o trivial h
  have hBagInst : (if inst = 0#64 then
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      else rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) inst) =
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) := by
    funext q; by_cases hi0 : inst = 0#64
    · subst hi0; simp only [↓reduceIte, bagAdd, v2BagOfOptPtr, bagEmpty]; omega
    · rw [ite_eq_right hi0]; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hi0, ↓reduceIte, bagSingle]
      split <;> omega
  have hPre2 := v2_cc_tcPre_of_baseStep hPre1 hle12 (hBagInst ▸ hInv2) hm4
  refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre2 fun _ H3 m5 hle23 hPre3 => ?_, fun _ _ h => h⟩
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre3 fun _ H4 m6 hle34 hPre4 => ?_, fun _ _ h => h⟩
  have hle14 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H1 H4 := by
    have h13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H1 H3 :=
      LkHeapLeOn.trans (hle12.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
        (hle23.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H1 _) (hle12.anti fun q' hq' =>
            heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq')
            (fun _ hx => TwoZoneReach.root hx) q hq))
    exact LkHeapLeOn.trans (h13.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
      (hle34.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H1 _) (h13.anti fun q' hq' =>
          heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq')
          (fun _ hx => TwoZoneReach.root hx) q hq))
  have hPres04 : LkDecodePreservesReach (H0, ext0) (H4, ext) Rkeep0
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 0#32
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mX →
          q ∈ mX) :=
    v2_pos_pres_trans hPres01
      ⟨lkDecodePreservesOn_of_heapLeOn (hle14.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h),
       hle14.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq⟩
  have hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lh1 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctx1 hne)
  have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) hPre1.2.2.2.1
    hPre4.2.2.2.2.2.2.2.2.1.1.1 (hle14.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot1
  have hAllCd4 := v2Obs_lctxAllCdecl_mono hle14 hLctx1 hLh1R hAllCd1
  have hFr4 :=
    v2ObsLctxFreshAt_mono hle14 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLctx1 hLh1R (Nat.le_refl _) hFr1
  have hNd4 := v2ObsLctxNoDup_mono hle14 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLctx1 hLh1R hNd1
  have hRdy4 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr lh0)
    (bagAdd (v2BagOfOptPtr ngPfx) rest)) hPre1.2.2.2.2.1 hLctx1 hPre4.2.2.2.2.2.2.2.2.1.1.1
    hle14 (Nat.le_refl _) hRdy1
  have hSubL1 : ∀ p ∈ lctx0, p ∈ lctxN1 := fun p hp => by
    rw [hLctx1Eq]; exact List.mem_cons_of_mem _ (hSubL p hp)
  by_cases hinst0 : inst = 0#64
  · subst hinst0; rw [ite_eq_left rfl]
    exact v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre4 fun m7 hPre7 =>
      ra_isRecTail_walk (env :=
        env) hPosHelp hEqvH hDec hnpLe hniLe hParEq hIdxEq hparL htaL hNonLit hNdLps
        hElim hAllLen hParLen hParLe hParPfx (by omega) (by omega) hLctx0 hSubL1
        hIndNm0 hIndNmR0 hIc0 hIcR0 hPar0
        (v2_pos_pres_upd (e2 := 15#32) rfl hPres04)
        hSlot4 hAllCd4 hFr4 hNd4 hRdy4 (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) hPre7 hQ
  · rw [ite_eq_right hinst0]
    let instE := bdE.instantiatePure 0 [.fvar fidNew] false
    have hInstL2 : LiveExprIn H2 inst instE := hInstL hinst0
    have hInstL4 : LiveExprIn H4 inst instE := by
      have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr inst)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H2 H4 :=
        LkHeapLeOn.trans (hle23.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (hle34.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) (hle23.anti fun q' hq' =>
              heapReach_mono_roots
              (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq')
              (fun _ hx => TwoZoneReach.root hx) q hq))
      exact liveExprIn_mono_on hle24 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hinst0, ↓reduceIte, bagSingle]; omega))
        hInstL2
    have hInstLc : instE.structLooseBVarRange = 0 :=
      Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange fidNew bdE 0 (by omega))
    have hInstInOn : v2ObsPiSpineInert lkenv4 instE = true :=
      v2Obs_piSpineInert_inst1_fvar fidNew 0 hCurIn
    have hInstCl : v2ObsExprClean instE = true :=
      v2Obs_exprClean_inst1_fvar fidNew bdE 0 hBdCl
    have hInstIn : v2ObsWhnfInert H4 ed instE :=
      v2Obs_piSpineInert_to_whnfInert hSlot4 hInstInOn hInstLc
    have hInstR4 : HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) inst :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hinst0, ↓reduceIte, bagSingle]; omega)
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun nxt m7 => ∃ te5 H5 ext5 td5,
        v2IndTcPost st rt pool envRaw stRaw lh1 ln1 nxt te5 H4 H5 ext ext5 ed td5 lctxN1
          (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) m7 ∧
        v2ObsTcCachesReadyAt pfxNm ng1 H5 envRaw ed lctxN1 td5 ∧
        (nxt = 0#64 → te5 ≠ 0#32) ∧
        (nxt ≠ 0#64 → te5 = 0#32 ∧ ∃ rE, LiveExprIn H5 nxt rE ∧ instE.eqv rE = true)) (hWhnf ng1)
      ⟨envRaw, stRaw, lh1, ln1, 0#32, H4, ext, ed, td, lctxN1,
       bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)),
       instE, v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F,
       hPre4, hInstL4, hInstIn, hAllCd4, hRdy4, hInstR4,
       fun nxt te5 H5 ext5 td5 m7 hPost5 hRdy5 h0w hnew =>
         ⟨te5, H5, ext5, td5, hPost5, hRdy5, h0w, hnew⟩⟩)
      fun nxt m7 ⟨te5, H5, ext5, td5, hPost5, hRdy5, h0w, hnew⟩ => ?_
    have hPre5 := v2Obs_tcPost_to_tcPre hPre4.1 hPre4.2.1 hPre4.2.2.1 hPost5
    have hPre5' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te5 H5 ext5 ed td5 lctxN1
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr nxt)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) m7 :=
      v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega) hPre5
    refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre5' fun _ H6 m8 hle56 hPre6 => ?_, fun _ _ h =>
      h⟩
    have hPres05 : LkDecodePreservesReach (H0, ext0) (H5, ext5) Rkeep0
        (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te5
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mX →
            q ∈ mX) :=
      v2_pos_pres_trans (v2_pos_pres_upd (e2 := te5) rfl hPres04)
        ⟨hPost5.1.1.mono (fun q hq => by simp only [Rkeep0, bagAdd] at hq ⊢; omega) (fun _ h => h),
         hPost5.1.2.anti fun q hq => heapReach_mono_roots
           (fun x hx => by simp only [Rkeep0, bagAdd] at hx ⊢; omega) hq⟩
    have hle46 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H4 H6 :=
      LkHeapLeOn.trans (hPost5.1.2.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
        (hle56.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H4 _) (hPost5.1.2.anti fun q' hq' =>
            heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq')
            (fun _ hx => TwoZoneReach.root hx) q hq))
    have hPres06 : LkDecodePreservesReach (H0, ext0) (H6, ext5) Rkeep0
        (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te5
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mX →
            q ∈ mX) :=
      v2_pos_pres_trans hPres05
        ⟨lkDecodePreservesOn_of_heapLeOn (hle56.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h),
         hle56.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq⟩
    have hLh1R4 : lh1 ≠ 1#64 → HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh1 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre4.2.2.2.2.2.2.2.1 hne)
    have hSlot6 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre4.2.2.2.1
      hPre6.2.2.2.2.2.2.2.2.1.1.1 hle46 hSlot4
    have hAllCd6 := v2Obs_lctxAllCdecl_mono hle46 hPre4.2.2.2.2.2.2.2.1 hLh1R4 hAllCd4
    have hFr6 :=
      v2ObsLctxFreshAt_mono hle46 hPre6.2.2.2.2.2.2.2.2.1.1.1 hPre4.2.2.2.2.2.2.2.1 hLh1R4
        (Nat.le_refl _) hFr4
    have hNd6 :=
      v2ObsLctxNoDup_mono hle46 hPre6.2.2.2.2.2.2.2.2.1.1.1 hPre4.2.2.2.2.2.2.2.1 hLh1R4 hNd4
    have hRdy6 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr nxt)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPost5.2.2.1
      hPost5.2.2.2.2.2.1 hPre6.2.2.2.2.2.2.2.2.1.1.1 hle56 (Nat.le_refl _) hRdy5
    by_cases hnxt0 : nxt = 0#64
    · subst hnxt0; rw [ite_eq_left rfl]
      exact ra_isRecTail_walk (env :=
        env) hPosHelp hEqvH hDec hnpLe hniLe hParEq hIdxEq hparL htaL hNonLit
        hNdLps hElim hAllLen hParLen hParLe hParPfx (by omega) (by omega) hLctx0 hSubL1
        hIndNm0 hIndNmR0 hIc0 hIcR0 hPar0 hPres06 hSlot6 hAllCd6 hFr6 hNd6 hRdy6
        (fun h => absurd h (h0w rfl)) (fun h => absurd h (h0w rfl)) hPre6 hQ
    · rw [ite_eq_right hnxt0]
      obtain ⟨rfl, nxtE, hNxtL5, hEqvNxt⟩ := hnew hnxt0
      have hNxtL6 : LiveExprIn H6 nxt nxtE :=
        liveExprIn_mono_on hle56 (heapClosed_reach H5 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega))
          hNxtL5
      have hArNxt : v2ForallArity nxtE = rem := by
        rw [← v2Obs_eqv_forallArity hEqvNxt, v2Obs_bm_forallArity_inst1]; omega
      have hNxtLc : nxtE.structLooseBVarRange = 0 := by
        rw [← v2Obs_eqv_bvarRange hEqvNxt]; exact hInstLc
      have hNxtIn : v2ObsPiSpineInert lkenv4 nxtE = true :=
        v2Obs_eqv_piSpineInert hEqvNxt hInstInOn
      have hNxtCl : v2ObsExprClean nxtE = true :=
        v2Obs_eqv_exprClean hEqvNxt hInstCl
      have hFidFresh : fidNew ∉ allFids := fun hmem => by
        obtain ⟨ty0, hTy0⟩ := hAllIn fidNew hmem
        exact hNotOld1 fidNew ty0 hTy0 rfl
      have hΔFresh : vLCtxFreshFVar (v2ObsPushLams .empty allFids allTys) fidNew :=
        v2Obs_bm_pushLams_fresh_of_notin (fun _ h => nomatch h) hFidFresh
      have hSteps1 : (steps + 1#64).toNat = steps.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hAllIn6 : ∀ f ∈ allFids ++ [fidNew], ∃ tyE, v2ObsLctxFvarTy H6 lctxN1 f tyE := by
        intro f hf; rcases List.mem_append.mp hf with h1 | h2
        · obtain ⟨ty0, hTy0⟩ := hAllIn f h1
          have hTy1 : v2ObsLctxFvarTy H1 lctxN1 f ty0 := by
            have hTy1' := v2ObsLctxFvarTy_mono hle1All hLctxH
              (fun hne => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (v2Obs_bm_lctx_lh_reach hLctxH hne)) hTy0
            obtain ⟨p, dp, np, ip, fp, up, tp, idx, un', bi', hp, r⟩ := hTy1'
            exact ⟨p, dp, np, ip, fp, up, tp, idx, un', bi',
              by rw [hLctx1Eq]; exact List.mem_cons_of_mem _ hp, r⟩
          have hTy4 := v2ObsLctxFvarTy_mono hle14 hLctx1 hLh1R hTy1
          exact ⟨ty0, v2ObsLctxFvarTy_mono hle46 hPre4.2.2.2.2.2.2.2.1 hLh1R4 hTy4⟩
        · rw [List.mem_singleton.mp h2]
          have hTy4 := v2ObsLctxFvarTy_mono hle14 hLctx1 hLh1R hLocTy1
          exact ⟨domE, v2ObsLctxFvarTy_mono hle46 hPre4.2.2.2.2.2.2.2.1 hLh1R4 hTy4⟩
      obtain ⟨dV, hSemN⟩ := ra_semNext_of_inst hAllLen (hArNxt.trans hrem) hSteps1 hBdLc hΔFresh
        hEqvNxt hSem
      exact ih nxt (steps + 1#64) lh1 ln1 ng1 ta lctxN1 H6 ext5 td5 nxtE
        (allFids ++ [fidNew]) (allTys ++ [dV]) m8 hArNxt.symm (by omega) (by omega)
        (by omega) htaL (by simp [hAllLen]) (List.nodup_append.mpr
          ⟨hAllNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun x hx y hy heq => hFidFresh ((List.mem_singleton.mp hy ▸ heq) ▸ hx)⟩)
        (by simp; omega) (by rw [List.take_append_of_le_length hParLe, hParPfx])
        hAllIn6 hSubL1 hPres06 hSlot6 hAllCd6 hFr6 hNd6 hRdy6 hnxt0 hNxtL6 hNxtLc hNxtIn
        hNxtCl hSemN hPre6

private theorem ra_isRecLoop_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec parFids : List LkName}
    {params indices : List VExpr} {lkIt : LkInductiveType} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {lkenv4 : LkEnv}
    {vC : VInductCtor} {j k : Nat} {hk : k < vC.fields.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices : BitVec 64}
    {par lctx0 : List (BitVec 64)} {H0 : LkHeapMap} {ext0 : AllocMap} {ed : LkDecodeEnvData}
    {rest : Bag} {pfxNm : LkName} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hNg0Bd : ng0.toNat + 256 < 0xFFFFFFFF)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧ lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hNdLps : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParLen : parFids.length = params.length)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hPar0 : ∀ p (hp : p < nparams.toNat) (hpl : p < par.length),
      LiveExprIn H0 (par[p]'hpl) (.fvar (parFids[p]'(by omega))) ∧
      HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[p]'hpl))
    (hQ :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ (ret te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → ng0.toNat ≤ ng'.toNat →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctx0 →
        v2ObsLctxFreshAt pfxNm ng' H' lctx0 → v2ObsLctxNoDup H' lctx0 →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctx0 td' →
        (te' = 0#32 → (ret ≠ 0#32 ↔
          (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
           (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) →
        v2IndPosPost st rt pool envRaw stRaw lh0 ln0 te' nparams indName indConst ngPfx ng0 ng'
          nindices par ta' H0 H' ext0 ext' ed td' lctx0 rest F m' →
        Q (ret, ()) m') :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    ∀ (rem : Nat) (cur steps lh ln ng : BitVec 64) (ta lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (curE : LkExpr) (allFids : List LkName) (allTys : List VExpr) (m : Mem 64),
      rem = v2ForallArity curE →
      steps.toNat + v2ForallArity curE < 256 →
      ng0.toNat ≤ ng.toNat → ng.toNat ≤ ng0.toNat + steps.toNat →
      ta.length = 32 →
      allFids.length = allTys.length → allFids.Nodup →
      params.length ≤ allFids.length → allFids.take params.length = parFids →
      (∀ f ∈ allFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
      (∀ p ∈ lctx0, p ∈ lctxN) →
      LkDecodePreservesReach (H0, ext0) (H, ext)
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) mX →
            q ∈ mX) →
      v2ObsEnvSlotsMatch H ed lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td →
      cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
      v2ObsPiSpineInert lkenv4 curE = true → v2ObsExprClean curE = true →
      ((vd.hasIndOcc (vC.fields[k]'hk) = false ∧
        ∃ curV, vd.hasIndOcc curV = false ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) curE
            curV) ∨
       (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
         (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
        ∃ (remArgs shiftedRecIdxs : List VExpr),
          remArgs.length = v2ForallArity curE ∧ shiftedRecIdxs.length = indices.length ∧
          allFids.length + remArgs.length = params.length + 1 + j + k + (steps.toNat +
            remArgs.length) ∧
          (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) curE
            (VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length
                (allFids.length + remArgs.length - params.length) ++ shiftedRecIdxs))))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m →
      v2IndIsRecLoop Γc st rt (v2IndIsRecTail Γc st rt lh0 ln0 Q) rem cur steps m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  intro rem; induction rem with
  | zero =>
    intro cur steps lh ln ng ta lctxN H ext td curE allFids allTys m
      hrem hArBd hng0 hngS htaL hAllLen hAllNd hParLe hParPfx hAllIn hSubL hPres0
      hSlotM hAllCd hFrL hNdL hRdy hCurNe hCurL hCurLc hCurIn hCurCl hSem hPre
    dsimp only [v2IndIsRecLoop]
    have hNotPi : ∀ un d b bi, curE ≠ .forallE un d b bi := by
      intro un d b bi hEq; rw [hEq] at hrem; simp [v2ForallArity] at hrem; omega
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh hCurL hNotPi
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m1 => r = tg ∧ m1 = m) hTag hTagS)
      fun r m1 ⟨hr, hm1⟩ => ?_
    subst hr; subst hm1
    refine ⟨Or.inl htgNe7,
      ra_isRecTail_walk hPosHelp hEqvH hDec hnpLe hniLe hParEq hIdxEq hparL htaL
      hNonLit hNdLps hElim hAllLen hParLen hParLe hParPfx hng0 (by omega)
      hLctx0 hSubL hIndNm0 hIndNmR0 hIc0 hIcR0 hPar0 hPres0 hSlotM hAllCd hFrL hNdL hRdy
      (fun _ => ⟨hCurNe, by simp [BitVec.ult]; omega⟩)
      (fun _ _ _ => ⟨curE, hCurL, hCurCl, hCurLc, hSem.imp id fun ⟨h1, h2, remA, shI, hRL, hIL, _,
        hNo, hTr⟩ => by
        have hNil : remA = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hNil; exact ⟨h1, h2, shI, hIL, hNo, by simpa [VExpr.foralls] using hTr⟩⟩)
      hPre hQ⟩
  | succ rem ih =>
    intro cur steps lh ln ng ta lctxN H ext td curE allFids allTys m
      hrem hArBd hng0 hngS htaL hAllLen hAllNd hParLe hParPfx hAllIn hSubL hPres0
      hSlotM hAllCd hFrL hNdL hRdy hCurNe hCurL hCurLc hCurIn hCurCl hSem hPre
    dsimp only [v2IndIsRecLoop]
    cases hCurDef : curE with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      rw [hCurDef] at hrem; simp [v2ForallArity] at hrem
    | forallE un domE bdE bi =>
      rw [hCurDef] at hrem hArBd hCurL hCurLc hCurIn hCurCl hSem
      simp only [v2ForallArity] at hrem hArBd
      simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc
      simp only [v2ObsExprClean, Bool.and_eq_true] at hCurCl
      rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
      have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m1 => t = 7#32 ∧ m1 = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
            refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
        fun tg m1 ⟨htg, hm1⟩ => ?_
      cases htg; cases hm1
      have hStepsLt : steps.ult 256#64 = true := by simp [BitVec.ult]; omega
      rw [ite_eq_left ⟨rfl, hStepsLt⟩]
      have hPfxH : LiveNameIn H ngPfx pfxNm := liveNameIn_mono_on hPres0.2 (heapClosed_reach H0 _)
        (TwoZoneReach.root (by
          have hne : ngPfx ≠ 0#64 := by
            cases pfxNm with
            | anonymous => rw [show ngPfx = 1#64 from hPfx0]; decide
            | str _ _ | num _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
          simp only [bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx0
      let Rmk := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh0) rest)))
      have hInvMk : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
        have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
            bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
          funext q; simp only [Rmk, bagAdd]; omega
        exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
      have hCurRMk : HeapReach H (rcSupp Rmk) cur := TwoZoneReach.root (by
        simp only [Rmk, rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)
      have hFrMk : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ng ⋆
          (cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
           array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
           td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F)) :=
        fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx)
      have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
          (cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
           array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
           td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F)) m := by
        have h0 := hPre.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at h0; fperm h0
      let Fmk : Mem 64 → Prop :=
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun fv m2 => ∃ lh1 ln1 ng1 H1 lctxN1,
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H H1 ∧
          (ng1 = ng ∨ ng1 = ng + 1#64) ∧ LiveLctxChainMemSafe H1 lctxN1 lh1 ∧
          v2ObsLctxFreshAt pfxNm ng1 H1 lctxN1 ∧ v2ObsLctxNoDup H1 lctxN1 ∧
          v2HeapInv H1 (bagAdd (v2BagOfOptPtr fv)
            (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
          (fv = 0#64 → lh1 = lh ∧ lctxN1 = lctxN) ∧
          (fv ≠ 0#64 → ng1 = ng + 1#64 ∧
            LiveExprIn H1 fv (.fvar (.num pfxNm ng.toNat)) ∧ lctxN1 = lh1 :: lctxN ∧
            v2FvarInLctx H1 lctxN1 (.num pfxNm ng.toNat) ∧
            v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ng.toNat) domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) ∧
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
            Fmk) m2) hMkLoc
        ⟨rt, lh, ln, pool, ngPfx, ng, H, ext, Rmk, lctxN, pfxNm, un, domE, bdE, bi, Fmk,
         hPre.2.2.1, hst192,
         by omega, hPre.2.2.2.2.2.2.2.1, hPfxH, hFrL, hNdL,
         ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩, hCurRMk, hInvMk, hFrMk, hmMk,
         fun fv lh1 ln1 ng1 H1 lctxN1 m2 hle1 hng1 hLctx1 hFr1 hNd1 hInv1 h0f hne1 hm2 =>
           ⟨lh1, ln1, ng1, H1, lctxN1, hle1, hng1, hLctx1, hFr1, hNd1, hInv1, h0f, hne1, hm2⟩⟩)
        fun loc m2 ⟨lh1, ln1, ng1, H1, lctxN1, hle1, hng1, hLctx1, hFr1, hNd1, hInv1, h0f, hne1,
          hm2⟩ => ?_
      have hng1Le : ng.toNat ≤ ng1.toNat := by
        rcases hng1 with rfl | rfl
        · exact Nat.le_refl _
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hng1Bd : ng1.toNat ≤ ng0.toNat + (steps.toNat + 1) := by
        rcases hng1 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hle1All : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H1 :=
        hle1.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rmk, rcSupp, bagAdd] at hx ⊢; omega) hq
      have hPres01 : LkDecodePreservesReach (H0, ext0) (H1, ext) Rkeep0
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 0#32
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mX →
              q ∈ mX) :=
        v2_pos_pres_trans (v2_pos_pres_upd (lh2 := lh1) (ln2 := ln1) (e2 := 0#32) (ng2 := ng1)
          (ta2 := ta) rfl hPres0)
          ⟨lkDecodePreservesOn_of_heapLeOn (hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by
              simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h),
           hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq⟩
      have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenv4 :=
        v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
            rest)))))
          hPre.2.2.2.1 hInv1.1.1 (hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlotM
      have hPre1_of : ∀ (R1 : Bag),
          v2HeapInv H1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) R1))) →
          v2IndTcPre st rt pool envRaw stRaw lh1 ln1 0#32 H1 ext ed td lctxN1 R1
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) m2 := by
        intro R1 hI1
        have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
          (lkDecodePreservesOn_of_heapLeOn (hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by
              simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h)) hI1.1.1
        have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
          (lkDecodePreservesOn_of_heapLeOn (hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
        have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hI1.1.1
          (hle1All.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd, bagEmpty] at hx ⊢; omega) hq)
        have hSpl1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
            (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 0#32
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F)) :=
          v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
            v2Obs_cell64_dom_eq (st + 168#64) lh lh1
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                cell64 (st + 176#64) ln1 ⋆ cell64 (st + 184#64) pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mx
              (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                  rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                    show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                    show (168#64 : BitVec 64) + 16#64 = 184#64 by
                      decide] at hmx; fperm hmx) fun mA hmA =>
            v2Obs_cell64_dom_eq (st + 176#64) ln ln1
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta F) mA
              (by fperm hmA) fun mB hmB =>
            v2Obs_cell64_dom_eq (st + 200#64) ng ng1
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                  cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
                cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
                  array64 (st + 2096#64) ta ⋆ F) mB
              (by unfold v2IndPosExtraMem sfNameGenMem at hmB
                  unfold sfLocalCtxMem
                  rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                    show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                    show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
                  rw [BitVec.add_assoc st 192#64 8#64,
                    show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB
                  fperm hmB)
              fun mC hmC => h0 mC (by
                unfold v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem
                rw [BitVec.add_assoc st 192#64 8#64,
                  show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
                fperm hmC)
        exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1, hI1,
          hSpl1, fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
            hSpl1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
               (ed.mem (H, ext) envRaw ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                 sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
                 cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                   cell64 (st + 64#64) indName ⋆
                 cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
                 array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F))) m2 := by
               unfold Fmk at hm2; fperm hm2
             have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB :=
               H1) (fun _ _ _ _ hp => hp)) h0
             have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB :=
               H1) (fun _ _ hp => hp))
               (by fperm h1 : (ed.mem (H, ext) envRaw ⋆
                 (td.mem (H1, ext) stRaw rt pool envRaw ⋆
                  LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                  sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
                  cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                  cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                    cell64 (st + 64#64) indName ⋆
                  cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
                  array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F)) m2)
             unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2⟩
      by_cases hloc0 : loc = 0#64
      · subst hloc0; rw [ite_eq_left rfl]
        obtain ⟨hlh1Eq, hlctx1Eq⟩ := h0f rfl
        have hBag0 : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr
          ngPfx) Rmk)) =
            bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
                rest))))) := by
          funext q; simp only [Rmk, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        have hPre1 := hPre1_of _ (hBag0 ▸ hInv1)
        have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN1 := hlctx1Eq ▸
          v2Obs_lctxAllCdecl_mono hle1All hPre.2.2.2.2.2.2.2.1
            (fun hne => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)) hAllCd
        have hRdy1 : v2ObsTcCachesReadyAt pfxNm ng1 H1 envRaw ed lctxN1 td := hlctx1Eq ▸
          v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1 hInv1.1.1
            hle1All hng1Le hRdy
        have hSubL0' : ∀ p ∈ lctx0, p ∈ lctxN1 := hlctx1Eq ▸ hSubL
        exact v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre1 fun m3 hPre3 =>
          ra_isRecTail_walk (env :=
            env) hPosHelp hEqvH hDec hnpLe hniLe hParEq hIdxEq hparL htaL hNonLit hNdLps
            hElim hAllLen hParLen hParLe hParPfx (by omega) (by omega) hLctx0 hSubL0'
            hIndNm0 hIndNmR0 hIc0 hIcR0 hPar0
            (v2_pos_pres_upd (e2 := 15#32) rfl hPres01)
            hSlot1 hAllCd1 hFr1 hNd1 hRdy1 (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) hPre3 hQ
      · rw [ite_eq_right hloc0]
        obtain ⟨_, hLocL1, hLctx1Eq, _, hLocTy1, hNotOld1⟩ := hne1 hloc0
        have hBag1 : bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr
          ngPfx) Rmk)) =
            bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
          funext q; simp only [Rmk, bagAdd]; omega
        have hPre1 := hPre1_of _ (hBag1 ▸ hInv1)
        obtain ⟨hAllCd1, hRdy1⟩ := v2Obs_lctx_push_allCdecl_ready hPre.2.2.2.2.1
          hPre.2.2.2.2.2.2.2.1 hLctx1 hInv1.1.1 hle1All hng1Le hLctx1Eq hFrL hAllCd hRdy hLocTy1
        exact ra_isRecLoop_inst_step hPosHelp hEqvH hGet hDec hInst hWhnf hnpLe hniLe hParEq hIdxEq
          hparL htaL hNonLit hNdLps hElim hParLen hAllLen hAllNd hParLe hParPfx (by omega) hArBd
          hng0 hng1Le hng1Bd hLctx0 hPre.2.2.2.2.2.2.2.1 hLctx1 hSubL hLctx1Eq hIndNm0 hIndNmR0
          hIc0 hIcR0 hPar0 hAllIn hle1All hPres01 hSlot1 hAllCd1 hFr1 hNd1 hRdy1 hCurNe hloc0 hcPi
          hBdL hCurLc.2 hCurIn hCurCl.2 hLocL1 hLocTy1 hNotOld1 hSem hPre1 hQ ih

public section

/-- Direct compiled `lk_expr_eqv` (`lkExprEqvHeapSpec`) lift into `sfV2IndCanonPreEnv`. -/
theorem v2Obs_canon_has_exprEqv
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_expr_eqv" lkExprEqvHeapSpec := by
  have hSig : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvHeapSpec :=
      fun xs m Q X hs => UnivV2Layer1bGlue.sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
        (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf
        ((UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
          (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hExprEqvHeap)
          xs m Q X hs)
    intro xs m Q X hs
    have h0 := hL1 xs m Q X hs
    have hBoth : "lk_expr_eqv" ∈ lkSfRtLiveMod.fns.map Fn.name ∧
        sfCanonΓL1 lkSfRtLiveMod ro "lk_expr_eqv" [i64, i64, i64, i64] [i32] xs m Q
          (fun _ _ _ _ => False) := by
      unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
      have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns _ _ _ xs m Q X
        (fun _ _ _ _ => False) h0
      have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
          (fns.map Fn.name) := by
        simpa only [List.append_nil] using
          envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
      exact ⟨hDom _ _ _ xs m Q _ h1, h1⟩
    exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
      (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (Or.inl hBoth))

/-- **Compiled `lk_v2_ind_is_rec_arg` Discharge (`v2Obs_isRecArgInert_of_canon`):**
unconditionally discharges `v2ObsIsRecArgInertSpec` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY WHNF-inert clean constructor field
with **ZERO `hFieldBr` and ZERO semantic TC hypotheses**! -/
theorem v2Obs_isRecArgInert_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64} :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_rec_arg"
      (v2ObsIsRecArgInertSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := v2Obs_canon_has_isRecArg_sound L1Mod L2PlainMod semL2Plain ro
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hEqvH := v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  rintro ⟨st, dom, ⟨⟩⟩ m0 Q X
    ⟨envRaw, stRaw, lh0, ln0, te0, nparams, indName, indConst, ngPfx, ng0, nindices,
     par, ta0, lctx0, H0, ext0, ed, td0, rest, pfxNm, domE, lkenv4, lpsRec, allFids, parFids,
     allTys, j, k, vC, hk, F,
     hPos0, hParEq, hIdxEq, hNg0Bd, hNonZ, hNonS, hNonStr, hNdLps, hElim, hAllLen, hAllNd,
     hParLen, hAllEq, hParPfx, hPar0, hAllIn, hSlot0, hAllCd0, hFr0, hNd0, hRdy0,
     hDomL0, hDomR0, hDomLc0, hDomIn0, hDomCl0, hDomAr0, hPosField, hDomTr0, hQ⟩
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  obtain ⟨hst192, _, hnpLe, hniLe, hparL, hta0L, hPfx0, hIndNm0, hIndNmR0, hIc0, hIcR0, _, hTc0⟩ :=
    hPos0
  refine hSound (st, dom, ()) m0 Q X ?_
  dsimp only [v2IndIsRecArgSpec]
  have hm0 := hTc0.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  refine v2Obs_bm_wr_te_tcPre (te' := 0#32) hTc0 fun m1 hTc1 => ?_
  have hm1 := hTc1.2.2.2.2.2.2.2.2.2.2.2
  have hm1L : ∃ Rl, (cell64 (st + 168#64) lh0 ⋆ cell64 (st + 176#64) ln0 ⋆ Rl) m1 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
    exact ⟨_, by fperm hm1⟩
  obtain ⟨_, hm1L'⟩ := hm1L
  refine ⟨lh0, _, by fperm hm1L', ⟨ln0, _, by fperm hm1L', ?_⟩⟩
  have hLh0Info := v2_pos_lctx_live_info hTc1.2.2.2.2.2.2.2.1
  have hLh0R : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hLh0Info.1, ↓reduceIte, bagSingle]; omega)
  refine v2Obs_bm_inc_opt_step hInc hLh0Info.1 hLh0Info.2.1 hLh0R hTc1 fun H1 m2 hle01 hTc2 => ?_
  have hle01K : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep0)) H0 H1 :=
    hle01.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq
  have hSlot1 := v2Obs_envSlotsMatch_mono (R := bagAdd td0.bag (bagAdd (v2BagOfOptPtr lh0)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hTc1.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1.1.1
    (hle01.anti fun q hq => heapReach_mono_roots (fun x hx => by
      simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
    hSlot0
  have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp (bagAdd td0.bag Rkeep0)) lh0 := fun _ =>
    heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hLh0R
  have hAllCd1 := v2Obs_lctxAllCdecl_mono hle01 hTc1.2.2.2.2.2.2.2.1 hLh0R0 hAllCd0
  have hRdy1 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hTc1.2.2.2.2.1
    hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1.1.1 hle01 (Nat.le_refl _) hRdy0
  have hDomL1 : LiveExprIn H1 dom domE :=
    liveExprIn_mono_on hle01K (heapClosed_reach H0 _) hDomR0 hDomL0
  have hDomR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) dom :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hle01K (fun _ hx =>
        TwoZoneReach.root hx) dom hDomR0)
  have hDomIn1 : v2ObsWhnfInert H1 ed domE := v2Obs_piSpineInert_to_whnfInert hSlot1 hDomIn0 hDomLc0
  have hWhnf0 := v2Obs_whnfInertAt_of_canon deps api hL2Sub ro pfxNm ng0 rt pool hL1Le hB128
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur0 mW => ∃ teW HW extW tdW,
      v2IndTcPost st rt pool envRaw stRaw lh0 ln0 cur0 teW H1 HW ext0 extW ed tdW lctx0
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0 F) mW ∧
      v2ObsTcCachesReadyAt pfxNm ng0 HW envRaw ed lctx0 tdW ∧
      (cur0 = 0#64 → teW ≠ 0#32) ∧
      (cur0 ≠ 0#64 → teW = 0#32 ∧ ∃ rE, LiveExprIn HW cur0 rE ∧ domE.eqv rE = true)) hWhnf0
    ⟨envRaw, stRaw, lh0, ln0, 0#32, H1, ext0, ed, td0, lctx0,
     bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest), domE,
     v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0 F,
     hTc2, hDomL1, hDomIn1, hAllCd1, hRdy1, hDomR1,
     fun cur0 teW HW extW tdW mW hPostW hRdyW h0w hnew =>
       ⟨teW, HW, extW, tdW, hPostW, hRdyW, h0w, hnew⟩⟩)
    fun cur0 mW ⟨teW, HW, extW, tdW, hPostW, hRdyW, h0w, hnew⟩ => ?_
  have hTcW := v2Obs_tcPost_to_tcPre hTc2.1 hTc2.2.1 hTc2.2.2.1 hPostW
  have hPres01 : LkDecodePreservesReach (H0, ext0) (H1, ext0) Rkeep0
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 0#32
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0 F) mX →
          q ∈ mX) :=
    ⟨lkDecodePreservesOn_of_heapLeOn hle01K (fun _ _ _ h => h), hle01K⟩
  have hPres0W : LkDecodePreservesReach (H0, ext0) (HW, extW) Rkeep0
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 teW
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0 F) mX →
          q ∈ mX) :=
    v2_pos_pres_trans (v2_pos_pres_upd (e2 := teW) rfl hPres01)
      ⟨hPostW.1.1.mono (fun q hq => by simp only [Rkeep0, bagAdd] at hq ⊢; omega) (fun _ h => h),
       hPostW.1.2.anti fun q hq => heapReach_mono_roots
         (fun x hx => by simp only [Rkeep0, bagAdd] at hx ⊢; omega) hq⟩
  have hSlotW := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh0)
    (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) hTc2.2.2.2.1
    hTcW.2.2.2.2.2.2.2.2.1.1.1 hPostW.1.2 hSlot1
  have hLh0RW : lh0 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hTc2.2.2.2.2.2.2.2.1 hne)
  have hAllCdW := v2Obs_lctxAllCdecl_mono hPostW.1.2 hTc2.2.2.2.2.2.2.2.1 hLh0RW hAllCd1
  have hFrW := v2ObsLctxFreshAt_mono hPres0W.2 hTcW.2.2.2.2.2.2.2.2.1.1.1 hTc0.2.2.2.2.2.2.2.1
    (fun hne => heapReach_mono_roots (fun q hq => by
      simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hTc0.2.2.2.2.2.2.2.1 hne)) (Nat.le_refl _) hFr0
  have hNdW := v2ObsLctxNoDup_mono hPres0W.2 hTcW.2.2.2.2.2.2.2.2.1.1.1 hTc0.2.2.2.2.2.2.2.1
    (fun hne => heapReach_mono_roots (fun q hq => by
      simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hTc0.2.2.2.2.2.2.2.1 hne)) hNd0
  by_cases hcur0 : cur0 = 0#64
  · subst hcur0; rw [ite_eq_left rfl]
    have hTcW' : v2IndTcPre st rt pool envRaw stRaw lh0 ln0 teW HW extW ed tdW lctx0
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0 F) mW :=
      v2_pos_tcPre_rebag (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcW
    refine v2Obs_bm_restore_lctx_step hDec hTcW'.2.2.2.2.2.2.2.1 hTcW' fun HF mF hleWF hTcF => ?_
    have hPres0F := v2_pos_pres_trans hPres0W
      ⟨lkDecodePreservesOn_of_heapLeOn (hleWF.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h),
       hleWF.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq⟩
    have hLh0RWF : lh0 ≠ 1#64 → HeapReach HW (rcSupp (bagAdd tdW.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hTcW'.2.2.2.2.2.2.2.1 hne)
    exact hQ 0#32 teW ng0 ta0 HF extW tdW mF (Or.inl rfl) (Nat.le_refl _)
      (v2Obs_envSlotsMatch_mono (R := bagAdd tdW.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) hTcW'.2.2.2.1 hTcF.2.2.2.2.2.2.2.2.1.1.1
        (hleWF.anti fun q hq => heapReach_mono_roots (fun x hx => by
          simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
        hSlotW)
      (v2Obs_lctxAllCdecl_mono hleWF hTcW'.2.2.2.2.2.2.2.1 hLh0RWF hAllCdW)
      (v2ObsLctxFreshAt_mono hleWF hTcF.2.2.2.2.2.2.2.2.1.1.1 hTcW'.2.2.2.2.2.2.2.1 hLh0RWF
        (Nat.le_refl _) hFrW)
      (v2ObsLctxNoDup_mono hleWF hTcF.2.2.2.2.2.2.2.2.1.1.1 hTcW'.2.2.2.2.2.2.2.1 hLh0RWF hNdW)
      (v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hTcW'.2.2.2.2.1
        hTcW'.2.2.2.2.2.2.2.1 hTcF.2.2.2.2.2.2.2.2.1.1.1 hleWF (Nat.le_refl _) hRdyW)
      (fun h => absurd h (h0w rfl))
      ⟨hta0L, by omega, hPres0F, hTcF⟩
  · rw [ite_eq_right hcur0]
    obtain ⟨rfl, cur0E, hCur0L, hEqv0⟩ := hnew hcur0
    have hCur0Lc : cur0E.structLooseBVarRange = 0 := by
      rw [← v2Obs_eqv_bvarRange hEqv0]; exact hDomLc0
    have hCur0In : v2ObsPiSpineInert lkenv4 cur0E = true := v2Obs_eqv_piSpineInert hEqv0 hDomIn0
    have hCur0Cl : v2ObsExprClean cur0E = true := v2Obs_eqv_exprClean hEqv0 hDomCl0
    have hCur0Ar : v2ForallArity cur0E = v2ForallArity domE := (v2Obs_eqv_forallArity hEqv0).symm
    have hCur0Tr := v2Obs_eqv_trExprS hEqv0 hDomTr0
    have hSem0 :
        (vd.hasIndOcc (vC.fields[k]'hk) = false ∧
          ∃ curV, vd.hasIndOcc curV = false ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) cur0E
              curV) ∨
        (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
          (vd.parseRecField k (vC.fields[k]'hk)).isSome = true ∧
          ∃ (remArgs shiftedRecIdxs : List VExpr),
            remArgs.length = v2ForallArity cur0E ∧ shiftedRecIdxs.length = indices.length ∧
            allFids.length + remArgs.length = params.length + 1 + j + k + (0 + remArgs.length) ∧
            (∀ idx ∈ shiftedRecIdxs, vd.hasIndOcc idx = false) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) cur0E
              (VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                (VExpr.bvars params.length
                  (allFids.length + remArgs.length - params.length) ++ shiftedRecIdxs)))) := by
      rcases hPosField with hNoF | hRecS
      · left; refine ⟨hNoF, _, ?_, hCur0Tr⟩
        rw [v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_shiftRec]; exact hNoF
      · by_cases hOcc : vd.hasIndOcc (vC.fields[k]'hk) = true
        · right
          obtain ⟨⟨recArgs, targetJ, recIdxs⟩, hParse⟩ := Option.isSome_iff_exists.mp hRecS
          obtain ⟨rfl, hIdxsL, hFieldEq⟩ := v2Obs_bm_parseRecField_spec hParse
          have hIdxNo := ra_parseRecField_idxs_noOcc hParse
          let remArgs := recArgs.mapIdx (fun i a =>
            ((vd.shiftRec a).liftN 1 (k + i)).liftN j (k + i))
          let shIdxs := recIdxs.map (fun idx =>
            ((vd.shiftRec idx).liftN 1 (k + recArgs.length)).liftN j (k + recArgs.length))
          have hShEq : ((vd.shiftRec (vC.fields[k]'hk)).liftN 1 k).liftN j k =
              VExpr.foralls remArgs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                (VExpr.bvars params.length (allFids.length + remArgs.length - params.length) ++
                  shIdxs)) := by
            rw [hFieldEq, v2Obs_bm_foralls_shiftRec, v2Obs_liftN_foralls, v2Obs_liftN_foralls]
            have hRA : ((recArgs.map vd.shiftRec).mapIdx fun i x => x.liftN 1 (k + i)).mapIdx
                (fun i x => x.liftN j (k + i)) = remArgs := by
              apply List.ext_getElem (by simp [remArgs])
              intro i h1 h2; simp [remArgs]
            rw [hRA]; congr 1
            rw [v2Obs_bm_apps_shiftRec, v2Obs_bm_liftN_apps, v2Obs_bm_liftN_apps,
              v2Obs_bm_ctor_const_shiftRec, List.map_append, List.map_append, List.map_append,
              List.length_mapIdx, List.length_map, v2Obs_bm_bvars_shiftRec,
              v2Obs_bm_bvars_liftN_ge params.length (k + recArgs.length) 1 (k + recArgs.length)
                (Nat.le_refl _),
              v2Obs_bm_bvars_liftN_ge params.length (k + recArgs.length + 1) j (k + recArgs.length)
                (by omega)]
            simp only [VExpr.liftN]; congr 1; congr 1
            · congr 1; simp [remArgs]; omega
            · simp [shIdxs, List.map_map, Function.comp_def]
          rw [hShEq] at hCur0Tr
          have hArEq : remArgs.length = v2ForallArity cur0E := by
            have go : ∀ (xs : List VExpr) (e : LkExpr) (Δ : VLCtx),
                (∀ entry ∈ Δ.entries, ∃ fv? t, entry = (fv?, .vlam t)) →
                v2ObsExprClean e = true →
                TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δ e
                  (VExpr.foralls xs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                    (VExpr.bvars params.length (allFids.length + remArgs.length - params.length) ++
                      shIdxs))) →
                xs.length = v2ForallArity e := by
              intro xs; induction xs with
              | nil =>
                intro e Δ _ _ ht
                cases e with
                | forallE _ _ _ _ =>
                  exfalso
                  generalize hTgt : VExpr.apps (.const vIt.name vd.indLvlsInRec)
                    (VExpr.bvars params.length (allFids.length + remArgs.length - params.length) ++
                      shIdxs) = tgt at ht
                  cases ht
                  have hNe : ∀ ys d b,
                    VExpr.apps (.const vIt.name vd.indLvlsInRec) ys ≠ .forallE d b := by
                    intro ys d b; cases hR : ys.reverse with
                    | nil =>
                      have hN := List.reverse_eq_nil_iff.mp hR; subst hN; simp [VExpr.apps]
                    | cons y ytl =>
                      have hS : ys = ytl.reverse ++ [y] := by
                        rw [← List.reverse_reverse ys, hR, List.reverse_cons]
                      rw [hS, VExpr.apps_append]; simp [VExpr.apps]
                  exact hNe _ _ _ hTgt
                | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
                  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
              | cons a as iha =>
                intro e Δ hAllLam hcl ht
                cases e with
                | forallE _ d b _ =>
                  simp only [v2ObsExprClean, Bool.and_eq_true] at hcl
                  cases ht with
                  | forallE _ hb =>
                    simp only [List.length_cons, v2ForallArity]
                    have hPushA : ∀ entry ∈ (Δ.pushLam none a).entries,
                        ∃ fv? t, entry = (fv?, .vlam t) := fun entry hent => by
                      rcases List.mem_cons.mp hent with rfl | htl
                      · exact ⟨none, a, rfl⟩
                      · exact hAllLam entry htl
                    have hIH := iha b _ hPushA hcl.2 hb; omega
                | bvar i =>
                  cases ht with
                  | bvar hLu =>
                    obtain ⟨m, hm⟩ := ra_vLCtxLookupBVar_allLam_bvar hAllLam hLu; cases hm
                | fvar fid =>
                  cases ht with
                  | fvar hLu =>
                    obtain ⟨m, hm⟩ := ra_vLCtxLookupFVar_allLam_bvar hAllLam hLu; cases hm
                | lit l =>
                  exfalso
                  have hEqL : trLit l = .forallE a (VExpr.foralls as
                      (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                        (VExpr.bvars params.length (allFids.length + remArgs.length - params.length)
                          ++ shIdxs))) :=
                    ((show ∀ {v}, TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δ (.lit l) v →
                        v = trLit l from fun h => by cases h; rfl) ht).symm
                  exact ra_trLit_ne_forallE l _ _ hEqL
                | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ => cases ht
                | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hcl
            exact go remArgs cur0E _ (fun entry hent => by
              rw [v2ObsPushLams_entries] at hent
              simp only [VLCtx.empty, List.append_nil, List.mem_map] at hent
              obtain ⟨p, _, rfl⟩ := hent; exact ⟨some p.1, p.2, rfl⟩) hCur0Cl hCur0Tr
          refine ⟨hOcc, hRecS, remArgs, shIdxs, hArEq, by simp [shIdxs, hIdxsL], by omega,
            fun idx hidx => ?_, hCur0Tr⟩
          obtain ⟨i0, hi0, rfl⟩ := List.mem_map.mp hidx
          rw [v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_shiftRec]
          exact hIdxNo i0 hi0
        · left; have hNoF := Bool.eq_false_iff.mpr hOcc
          refine ⟨hNoF, _, ?_, hCur0Tr⟩
          rw [v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_liftN, v2Obs_hasIndOcc_shiftRec]; exact hNoF
    have hAllInW : ∀ f ∈ allFids, ∃ tyE, v2ObsLctxFvarTy HW lctx0 f tyE := fun f hf => by
      obtain ⟨ty0, hTy0⟩ := hAllIn f hf
      exact ⟨ty0, v2ObsLctxFvarTy_mono hPres0W.2 hTc0.2.2.2.2.2.2.2.1
        (fun hne => heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hTc0.2.2.2.2.2.2.2.1 hne)) hTy0⟩
    exact ⟨v2ForallArity cur0E, ra_isRecLoop_walk hPosHelp hEqvH hTag hGet hDec hInst hMkLoc
      (fun ngC => v2Obs_whnfInertAt_of_canon deps api hL2Sub ro pfxNm ngC rt pool hL1Le hB128)
      hst192 hnpLe hniLe hParEq hIdxEq hparL hNg0Bd ⟨hNonZ, hNonS, hNonStr⟩ hNdLps hElim hParLen
      hTc0.2.2.2.2.2.2.2.1 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0
      (fun p hp hpl => hPar0 p hp hpl (by omega)) hQ
      (v2ForallArity cur0E) cur0 0#64 lh0 ln0 ng0 ta0 lctx0 HW extW tdW cur0E allFids allTys mW
      rfl (by simp; omega) (Nat.le_refl _) (by simp) hta0L hAllLen hAllNd (by omega) hParPfx
      hAllInW (fun _ h => h) hPres0W hSlotW hAllCdW hFrW hNdW hRdyW hcur0 hCur0L hCur0Lc hCur0In
      hCur0Cl hSem0 hTcW⟩

end

#assert_std3 v2Obs_canon_has_isRecArg_sound
#assert_std3 v2Obs_lctx_push_allCdecl_ready
#assert_std3 v2ObsIsRecArgInertSpec
#assert_std3 v2Obs_canon_has_exprEqv
#assert_std3 v2Obs_isRecArgInert_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg
