/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — `v2HeapInv` Quot Builders Part 2
(`SingleFile/UnivV2LoopAlignPostLeavesQuotBuild2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Lifts the remaining `8` `lkQuotBuild_fns` (`lk_quot_mk_{expected_eq_type,expected_eq_refl_type,
type,mk_type,lift_sanity,lift_type,ind_type,cinfo}`) onto `LkTwoZoneExtInv + v2HeapInv` directly
in `sfCanonΓL1 lkSfRtLiveMod ro` (with ZERO `mpAlloc < 2^31` bound required on `env`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Spec Env.ProofsDecl
open Kernel Wp FullWpCanon FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeDec
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_inc)
open UnivV2SimpleIndSafeSpecs (v2LevelMkParamSpec v2CvalMkSpec)
open UnivV2CapstoneWireInd2Ctors (sfCanonΓL1_has_v2_cval_mk)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt)
open UnivLeafQuotSafeBuild (LkQuotNameSpecOk sfCanonΓL1_has_box)
open UnivV2LoopAlignPostLeavesQuotBuild1
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2 leaked arch imports: {arch.toList}"

public section

theorem sfCanonΓL1_has_v2_quot_mk_expected_eq_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_type" v2QuotMkExpEqTySpec := by
  have hSub := qb_sub_q [lk_inc, lk_level_mk_param, lk_expr_mk_sort] []
    [lk_quot_mk_forall, lk_quot_mk_rel_ty] lk_quot_mk_expected_eq_type
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_level_mk_param") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_expected_eq_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_param, lk_expr_mk_sort, lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_expected_eq_type) hSub (by t_kernel_rfl) lk_quot_mk_expected_eq_type_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_expected_eq_type]; rintro ⟨rt, uNm, ⟨⟩⟩ m Q
    ⟨H, ext, R, uV, F, hInv, hFr, hu, hRu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_expected_eq_type_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRu) (Or.inr (Or.inr hRu)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN uNm 1
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_param ro hnd
  dsimp only [vals, Arg.val, v2LevelMkParamSpec]
  refine ⟨H1, ext, R, uV, F, hInv1, hFr, liveNameIn_mono hle1 hu, hm1,
    fun u H2 m2 hle2 hInv2 hu2 hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases hu0 : u = 0#64
  · subst hu0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
  · rw [ite_eq_right hu0] at hInv2
    c0_hsteps
    refine qb_sort_owned_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv2 hFr (hu2 hu0)
      (by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide) hm2
      fun sortU H3 m3 hle3 hInv3 hsu hm3 => ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty ro hnd
    dsimp only [vals, Arg.val, v2QuotMkRelTySpec]
    refine ⟨H3, ext, v2OptAdd R sortU, F, hInv3, hFr, hm3, fun rel H4 m4 hle4 hInv4 hrel hm4 => ?_⟩
    have hsu4 := qb_optExpr_mono hle4 (fun hne => by
      rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hsu
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_forall ro hnd
    dsimp only [vals, Arg.val, v2QuotMkForallSpec]
    exact ⟨H4, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv4, hFr, hsu4,
      hrel, hm4, fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5
        (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
          (hle4.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle5))) hInv5 hr hm5⟩

theorem sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_expected_eq_refl_type"
      v2QuotMkExpEqReflTySpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1] lk_quot_mk_expected_eq_refl_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_level_mk_param") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app3" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_expected_eq_refl_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_level_mk_param, lk_expr_mk_bvar, lk_expr_mk_sort,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_expected_eq_refl_type) hSub (by t_kernel_rfl)
    lk_quot_mk_expected_eq_refl_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_expected_eq_refl_type]; rintro ⟨rt, nmEq, uNm, ⟨⟩⟩ m Q
    ⟨H, ext, R, eqV, uV, F, hInv, hFr, heq, hu, hReq, hRu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_expected_eq_refl_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_inc ro hnd; dsimp only [vals, Arg.val]
  refine v2HeapInv_inc hInv (qb_live_of_reach hInv hRu) (Or.inr (Or.inr hRu)) hm
    fun m1 hle1 hInv1 hm1 => ?_
  let H1 := H.incAtN uNm 1
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_param ro hnd
  dsimp only [vals, Arg.val, v2LevelMkParamSpec]
  refine ⟨H1, ext, R, uV, F, hInv1, hFr, liveNameIn_mono hle1 hu, hm1,
    fun u H2 m2 hle2 hInv2 hu2 hm2 => ?_⟩
  have hle02 := lkHeapLeOn_reach_trans hle1.to_on hle2
  by_cases hu0 : u = 0#64
  · subst hu0; rw [ite_eq_left rfl] at hInv2
    c0_hsteps; exact hQ 0#64 H2 m2 hle02 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm2
  · rw [ite_eq_right hu0] at hInv2; c0_hsteps
    let Ru := rcAdd1 R u
    have hdbU : (LkLevel.param uV).DepthBounded := by
      unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
    have hReq2 : HeapReach H2 (rcSupp Ru) nmEq := qb_reach_mono_rcAdd1 (qb_reach_le hle02 hReq)
    have hRu2 : HeapReach H2 (rcSupp Ru) u := TwoZoneReach.root (by unfold Ru rcSupp rcAdd1; simp)
    have heq2 := liveNameIn_mono_on hle02 (heapClosed_reach _ _) hReq heq
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1 ro hnd
    dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
    refine ⟨H2, ext, Ru, eqV, .param uV, F, hInv2, hFr, heq2, hu2 hu0, hdbU, hReq2, hRu2, hm2,
      fun eqU H3 m3 hle3 hInv3 heqU hm3 => ?_⟩
    refine qb_bvar_step hBox hBVar 1 (by decide) hInv3 hFr hm3 fun b1 H4 m4 hle4 hInv4 hb1 hm4 => ?_
    refine qb_bvar_step hBox hBVar 0 (by decide) hInv4 hFr hm4 fun b0a H5 m5 hle5 hInv5 hb0a hm5 =>
      ?_
    refine qb_bvar_step hBox hBVar 0 (by decide) hInv5 hFr hm5 fun b0b H6 m6 hle6 hInv6 hb0b hm6 =>
      ?_
    have heqU6 := qb_optExpr_mono (lkHeapLeOn_reach_trans (hle4.anti fun _ hr => hr)
      (lkHeapLeOn_reach_trans (hle5.anti fun _ hr => qb_reach_mono_optAdd hr)
        (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))))
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqU
    have hb16 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle5
      (hle6.anti fun _ hr => qb_reach_mono_optAdd hr))
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1
    have hb0a6 := qb_optExpr_mono hle6
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb0a
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3 ro hnd
    dsimp only [vals, Arg.val, v2QuotMkApp3Spec]
    refine ⟨H6, ext, Ru, F, hInv6, hFr, heqU6, hb16, hb0a6, hb0b, hm6,
      fun bd H7 m7 hle7 hInv7 hbd hm7 => ?_⟩
    refine qb_bvar_step hBox hBVar 0 (by decide) hInv7 hFr hm7 fun aty H8 m8 hle8 hInv8 haty hm8 =>
      ?_
    have hInv8' : v2HeapInv H8 (v2OptAdd (v2OptAdd Ru aty) bd) :=
      v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv8
    have hbd8 := qb_optExpr_mono hle8
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
    apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
    refine ⟨H8, ext, Ru, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv8', hFr, haty,
      hbd8, hm8, fun piA H9 m9 hle9 hInv9 hpiA hm9 => ?_⟩
    have hle29 : LkHeapLeOn (HeapReach H2 (rcSupp Ru)) H2 H9 :=
      lkHeapLeOn_reach_trans hle3 (lkHeapLeOn_reach_trans
        (hle4.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
        (lkHeapLeOn_reach_trans
          (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd
            (qb_reach_mono_optAdd hr)))
          (lkHeapLeOn_reach_trans hle7 (lkHeapLeOn_reach_trans
            (hle8.anti fun _ hr => qb_reach_mono_optAdd hr) hle9)))))
    have hInv9' : v2HeapInv H9 (rcAdd1 (v2OptAdd R piA) u) :=
      v2HeapInv_weaken (fun q => by
        dsimp only [Ru]
        simp only [qb_optAdd_eq, qb_rcAdd1_eq]
        omega) hInv9
    refine qb_sort_owned_step (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv9' hFr
      (liveLevelIn_mono_on hle29 (heapClosed_reach _ _) hRu2 (hu2 hu0)) hdbU hm9
      fun sortU H10 m10 hle10 hInv10 hsu hm10 => ?_
    have hInv10' : v2HeapInv H10 (v2OptAdd (v2OptAdd R sortU) piA) :=
      v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv10
    have hpiA10 := qb_optExpr_mono hle10
      (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiA
    apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
    exact ⟨H10, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv10', hFr, hsu,
      hpiA10, hm10, fun r H11 m11 hle11 hInv11 hr hm11 => hQ r H11 m11
        (lkHeapLeOn_reach_trans hle02 (lkHeapLeOn_reach_trans
          (hle29.anti fun _ hr0 => qb_reach_mono_rcAdd1 hr0) (lkHeapLeOn_reach_trans
          (hle10.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle11))) hInv11 hr hm11⟩

theorem sfCanonΓL1_has_v2_quot_mk_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_type" v2QuotMkTypeSpec := by
  have hSub := qb_sub_q [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort] []
    [lk_quot_mk_forall, lk_quot_mk_rel_ty] lk_quot_mk_type
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_level_mk_one" ||
        f.name == "lk_level_mk_max_raw") rfl)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_level_mk_one, lk_level_mk_max_raw, lk_expr_mk_sort,
      lk_quot_mk_forall, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_type]; rintro ⟨rt, lvlU, ⟨⟩⟩ m Q
    ⟨H, ext, R, lvU, F, hInv, hFr, hlu, hdbU, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_type_body
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_one ro hnd
  dsimp only [vals, Arg.val, v2LevelMkOneSpec]
  refine ⟨H, ext, R, F, hInv, hFr, hm, fun one H1 m1 hle1 hInv1 hone hm1 => ?_⟩
  by_cases ho0 : one = 0#64
  · subst ho0; rw [qb_optAdd_0] at hInv1
    c0_hsteps; exact hQ 0#64 H1 m1 hle1 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm1
  · rw [qb_optAdd_ne ho0] at hInv1; c0_hsteps
    have ⟨honeL, honeDb⟩ := hone ho0
    have hRlu1 : HeapReach H1 (rcSupp (rcAdd1 R one)) lvlU :=
      qb_reach_mono_rcAdd1 (qb_reach_le hle1 hRlu)
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv1 (qb_live_of_reach hInv1 hRlu1) (Or.inr (Or.inr hRlu1)) hm1
      fun m2 hle2 hInv2 hm2 => ?_
    let H2 := H1.incAtN lvlU 1
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_max_raw ro
    dsimp only [vals, Arg.val, v2LevelMkMaxRawSpec]
    have hlu2 := liveLevelIn_mono hle2 (liveLevelIn_mono_on hle1 (heapClosed_reach _ _) hRlu hlu)
    refine ⟨H2, ext, R, .succ .zero, lvU, F, hInv2, hFr, liveLevelIn_mono hle2 honeL, hlu2,
      honeDb, hdbU, hm2, fun max1u H3 m3 hle3 hInv3 hmax hm3 => ?_⟩
    have hle03 := lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans hle2.to_on hle3)
    by_cases hm0 : max1u = 0#64
    · subst hm0; rw [qb_optAdd_0] at hInv3
      c0_hsteps; exact hQ 0#64 H3 m3 hle03 (by rwa [qb_optAdd_0]) (Or.inl rfl) hm3
    · rw [qb_optAdd_ne hm0] at hInv3; c0_hsteps
      have ⟨hmaxL, hmaxDb⟩ := hmax hm0
      refine qb_sort_owned_step hSort hInv3 hFr hmaxL hmaxDb hm3
        fun bd H4 m4 hle4 hInv4 hbd hm4 => ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty ro hnd
      dsimp only [vals, Arg.val, v2QuotMkRelTySpec]
      refine ⟨H4, ext, v2OptAdd R bd, F, hInv4, hFr, hm4, fun rel H5 m5 hle5 hInv5 hrel hm5 => ?_⟩
      have hInv5' : v2HeapInv H5 (v2OptAdd (v2OptAdd R rel) bd) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv5
      have hbd5 := qb_optExpr_mono hle5
        (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
      apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
      refine ⟨H5, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5', hFr, hrel,
        hbd5, hm5, fun piR H6 m6 hle6 hInv6 hpiR hm6 => ?_⟩
      have hle06 := lkHeapLeOn_reach_trans hle03 (lkHeapLeOn_reach_trans hle4
        (lkHeapLeOn_reach_trans (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) hle6))
      refine qb_inc_sort_step hInc hSort hInv6 hFr
        (liveLevelIn_mono_on hle06 (heapClosed_reach _ _) hRlu hlu) hdbU
        (qb_reach_mono_optAdd (qb_reach_le hle06 hRlu)) hm6
        fun sortU H7 m7 hle7 hInv7 hsu hm7 => ?_
      have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R sortU) piR) :=
        v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
      have hpiR7 := qb_optExpr_mono hle7
        (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
      apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
      exact ⟨H7, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hsu,
        hpiR7, hm7, fun r H8 m8 hle8 hInv8 hr hm8 => hQ r H8 m8
          (lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans
            (hle7.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle8)) hInv8 hr hm8⟩

theorem sfCanonΓL1_has_v2_quot_mk_mk_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_mk_type" v2QuotMkConst1Spec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty] lk_quot_mk_mk_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app2" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_mk_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_mk_type) hSub (by t_kernel_rfl) lk_quot_mk_mk_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_mk_type]; rintro ⟨rt, nmQ, lvlU, ⟨⟩⟩ m Q
    ⟨H, ext, R, qV, lvU, F, hInv, hFr, hq, hlu, hdbU, hRq, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_mk_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H, ext, R, qV, lvU, F, hInv, hFr, hq, hlu, hdbU, hRq, hRlu, hm,
    fun qU H1 m1 hle1 hInv1 hqU hm1 => ?_⟩
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv1 hFr hm1 fun b2 H2 m2 hle2 hInv2 hb2 hm2 => ?_
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv2 hFr hm2 fun b1 H3 m3 hle3 hInv3 hb1 hm3 => ?_
  have hqU3 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle2
    (hle3.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU
  have hb23 := qb_optExpr_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H3, ext, R, F, hInv3, hFr, hqU3, hb23, hb1, hm3, fun bd H4 m4 hle4 hInv4 hbd hm4 => ?_⟩
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv4 hFr hm4 fun aty H5 m5 hle5 hInv5 haty hm5 => ?_
  have hInv5' : v2HeapInv H5 (v2OptAdd (v2OptAdd R aty) bd) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv5
  have hbd5 := qb_optExpr_mono hle5
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbd
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H5, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5', hFr, haty, hbd5,
    hm5, fun piA H6 m6 hle6 hInv6 hpiA hm6 => ?_⟩
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTySpec]
  refine ⟨H6, ext, v2OptAdd R piA, F, hInv6, hFr, hm6, fun rel H7 m7 hle7 hInv7 hrel hm7 => ?_⟩
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R rel) piA) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  have hpiA7 := qb_optExpr_mono hle7
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiA
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H7, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hrel,
    hpiA7, hm7, fun piR H8 m8 hle8 hInv8 hpiR hm8 => ?_⟩
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle3.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle6
        (lkHeapLeOn_reach_trans (hle7.anti fun _ hr => qb_reach_mono_optAdd hr) hle8))))))
  refine qb_inc_sort_step (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_v2_expr_mk_sort ro) hInv8 hFr
    (liveLevelIn_mono_on hle08 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle08 hRlu)) hm8
    fun sortU H9 m9 hle9 hInv9 hsu hm9 => ?_
  have hInv9' : v2HeapInv H9 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv9
  have hpiR9 := qb_optExpr_mono hle9
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  exact ⟨H9, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv9', hFr, hsu, hpiR9,
    hm9, fun r H10 m10 hle10 hInv10 hr hm10 => hQ r H10 m10
      (lkHeapLeOn_reach_trans hle08 (lkHeapLeOn_reach_trans
        (hle9.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle10)) hInv10 hr hm10⟩

theorem sfCanonΓL1_has_v2_quot_mk_lift_sanity (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_sanity" v2QuotMkConst1Spec := by
  have hSub := qb_sub_q [lk_box, lk_expr_mk_bvar] []
    [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1]
    lk_quot_mk_lift_sanity
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box") rfl)
      (List.nil_sublist _)
      (List.nil_sublist _) (list_sublist_of_filter_eq_lt (fun f : Fn =>
        f.name == "lk_expr_mk_bvar") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_lift_sanity") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_expr_mk_bvar, lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3,
      lk_quot_mk_forall, lk_quot_mk_const1])
    (f := lk_quot_mk_lift_sanity) hSub (by t_kernel_rfl) lk_quot_mk_lift_sanity_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_lift_sanity]; rintro ⟨rt, nmEq, lvlV, ⟨⟩⟩ m Q
    ⟨H, ext, R, eqV, lvV, F, hInv, hFr, heq, hlv, hdbV, hReq, hRlv, hm, hQ⟩
  unfold Func.wp lk_quot_mk_lift_sanity_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hApp := sfCanonΓL1_has_v2_quot_mk_app ro hnd
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H, ext, R, eqV, lvV, F, hInv, hFr, heq, hlv, hdbV, hReq, hRlv, hm,
    fun eqV0 H1 m1 hle1 hInv1 heqV0 hm1 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv1 hFr hm1 fun b3a H2 m2 hle2 hInv2 hb3a hm2 => ?_
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv2 hFr hm2 fun b2a H3 m3 hle3 hInv3 hb2a hm3 => ?_
  have hb3a3 := qb_optExpr_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3a
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  refine ⟨H3, ext, v2OptAdd R eqV0, F, hInv3, hFr, hb3a3, hb2a, hm3,
    fun fa H4 m4 hle4 hInv4 hfa hm4 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4 fun b3b H5 m5 hle5 hInv5 hb3b hm5 => ?_
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv5 hFr hm5 fun b1b H6 m6 hle6 hInv6 hb1b hm6 => ?_
  have hb3b6 := qb_optExpr_mono hle6
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3b
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  refine ⟨H6, ext, v2OptAdd (v2OptAdd R eqV0) fa, F, hInv6, hFr, hb3b6, hb1b, hm6,
    fun fb H7 m7 hle7 hInv7 hfb hm7 => ?_⟩
  refine qb_bvar_step hBox hBVar 4 (by decide) hInv7 hFr hm7 fun b4a H8 m8 hle8 hInv8 hb4a hm8 => ?_
  have hle1_8 : LkHeapLeOn (HeapReach H1 (rcSupp (v2OptAdd R eqV0))) H1 H8 :=
    lkHeapLeOn_reach_trans hle2 (lkHeapLeOn_reach_trans (hle3.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans (hle5.anti fun _ hr =>
        qb_reach_mono_optAdd hr)
        (lkHeapLeOn_reach_trans (hle6.anti fun _ hr => qb_reach_mono_optAdd
          (qb_reach_mono_optAdd hr))
          (lkHeapLeOn_reach_trans (hle7.anti fun _ hr => qb_reach_mono_optAdd hr)
            (hle8.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr)))))))
  have hle48 : LkHeapLeOn (HeapReach H4 (rcSupp (v2OptAdd (v2OptAdd R eqV0) fa))) H4 H8 :=
    lkHeapLeOn_reach_trans hle5 (lkHeapLeOn_reach_trans (hle6.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans hle7 (hle8.anti fun _ hr => qb_reach_mono_optAdd hr)))
  have heqV8 := qb_optExpr_mono hle1_8
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqV0
  have hfa8 := qb_optExpr_mono hle48
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hfa
  have hfb8 := qb_optExpr_mono hle8
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hfb
  have hInv8' : v2HeapInv H8 (v2OptAdd (v2OptAdd (v2OptAdd (v2OptAdd R eqV0) b4a) fa) fb) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv8
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp3Spec]
  refine ⟨H8, ext, R, F, hInv8', hFr, heqV8, hb4a, hfa8, hfb8, hm8,
    fun eqApp H9 m9 hle9 hInv9 heqApp hm9 => ?_⟩
  refine qb_bvar_step hBox hBVar 4 (by decide) hInv9 hFr hm9
    fun b4b H10 m10 hle10 hInv10 hb4b hm10 => ?_
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv10 hFr hm10
    fun b1c H11 m11 hle11 hInv11 hb1c hm11 => ?_
  refine qb_bvar_step hBox hBVar 0 (by decide) hInv11 hFr hm11
    fun b0c H12 m12 hle12 hInv12 hb0c hm12 => ?_
  have hb4b12 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle11 (hle12.anti fun _ hr =>
    qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb4b
  have hb1c12 := qb_optExpr_mono hle12
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1c
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H12, ext, v2OptAdd R eqApp, F, hInv12, hFr, hb4b12, hb1c12, hb0c, hm12,
    fun rAb H13 m13 hle13 hInv13 hrAb hm13 => ?_⟩
  have hle913 : LkHeapLeOn (HeapReach H9 (rcSupp (v2OptAdd R eqApp))) H9 H13 :=
    lkHeapLeOn_reach_trans hle10 (lkHeapLeOn_reach_trans (hle11.anti fun _ hr =>
      qb_reach_mono_optAdd hr)
      (lkHeapLeOn_reach_trans (hle12.anti fun _ hr => qb_reach_mono_optAdd
        (qb_reach_mono_optAdd hr)) hle13))
  have heqApp13 := qb_optExpr_mono hle913
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) heqApp
  have hInv13' : v2HeapInv H13 (v2OptAdd (v2OptAdd R rAb) eqApp) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv13
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H13, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv13', hFr, hrAb,
    heqApp13, hm13, fun arr H14 m14 hle14 hInv14 harr hm14 => ?_⟩
  refine qb_bvar_step hBox hBVar 4 (by decide) hInv14 hFr hm14
    fun b4d H15 m15 hle15 hInv15 hb4d hm15 => ?_
  have hInv15' : v2HeapInv H15 (v2OptAdd (v2OptAdd R b4d) arr) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv15
  have harr15 := qb_optExpr_mono hle15
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harr
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H15, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv15', hFr, hb4d,
    harr15, hm15, fun piB H16 m16 hle16 hInv16 hpiB hm16 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv16 hFr hm16
    fun b3d H17 m17 hle17 hInv17 hb3d hm17 => ?_
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R b3d) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  have hpiB17 := qb_optExpr_mono hle17
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  exact ⟨H17, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr, hb3d,
    hpiB17, hm17, fun r H18 m18 hle18 hInv18 hr hm18 => hQ r H18 m18
      (lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
        (hle1_8.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
        (lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
          (hle913.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
          (lkHeapLeOn_reach_trans hle14 (lkHeapLeOn_reach_trans
            (hle15.anti fun _ hr0 => qb_reach_mono_optAdd hr0)
            (lkHeapLeOn_reach_trans hle16 (lkHeapLeOn_reach_trans
              (hle17.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle18))))))))
      hInv18 hr hm18⟩

theorem sfCanonΓL1_has_v2_quot_mk_lift_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_lift_type" v2QuotMkLiftTypeSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app2, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty,
      lk_quot_mk_lift_sanity] lk_quot_mk_lift_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app2" ||
      f.name == "lk_quot_mk_forall" || f.name == "lk_quot_mk_const1" ||
      f.name == "lk_quot_mk_rel_ty" || f.name == "lk_quot_mk_lift_sanity" ||
      f.name == "lk_quot_mk_lift_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app2,
      lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty, lk_quot_mk_lift_sanity])
    (f := lk_quot_mk_lift_type) hSub (by t_kernel_rfl) lk_quot_mk_lift_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_lift_type]; rintro ⟨rt, nmEq, nmQ, lvlU, lvlV, ⟨⟩⟩ m Q
    ⟨H, ext, R, eqV, qV, luV, lvV, F, hInv, hFr, heq, hq, hlu, hlv, hdbU, hdbV,
      hReq, hRq, hRlu, hRlv, hm, hQ⟩
  unfold Func.wp lk_quot_mk_lift_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hInc := sfCanonΓL1_has_inc ro hnd; have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_const1 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H, ext, R, qV, luV, F, hInv, hFr, hq, hlu, hdbU, hRq, hRlu, hm,
    fun qU H1 m1 hle1 hInv1 hqU hm1 => ?_⟩
  refine qb_bvar_step hBox hBVar 4 (by decide) hInv1 hFr hm1 fun b4 H2 m2 hle2 hInv2 hb4 hm2 => ?_
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv2 hFr hm2 fun b3a H3 m3 hle3 hInv3 hb3a hm3 => ?_
  have hqU3 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle2
    (hle3.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU
  have hb43 := qb_optExpr_mono hle3
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb4
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app2 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H3, ext, R, F, hInv3, hFr, hqU3, hb43, hb3a, hm3,
    fun qR5 H4 m4 hle4 hInv4 hqR5 hm4 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4 fun b3b H5 m5 hle5 hInv5 hb3b hm5 => ?_
  have hqR55 := qb_optExpr_mono hle5
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqR5
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H5, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv5, hFr, hqR55, hb3b,
    hm5, fun arrQ H6 m6 hle6 hInv6 harrQ hm6 => ?_⟩
  have hle06 : LkHeapLeOn (HeapReach H (rcSupp R)) H H6 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle3.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
        (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) hle6))))
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_lift_sanity ro hnd
  dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H6, ext, v2OptAdd R arrQ, eqV, lvV, F, hInv6, hFr,
    liveNameIn_mono_on hle06 (heapClosed_reach _ _) hReq heq,
    liveLevelIn_mono_on hle06 (heapClosed_reach _ _) hRlv hlv, hdbV,
    qb_reach_mono_optAdd (qb_reach_le hle06 hReq), qb_reach_mono_optAdd (qb_reach_le hle06 hRlv),
    hm6, fun san H7 m7 hle7 hInv7 hsan hm7 => ?_⟩
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R san) arrQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  have harrQ7 := qb_optExpr_mono hle7
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harrQ
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H7, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hsan,
    harrQ7,
    hm7, fun arrS H8 m8 hle8 hInv8 harrS hm8 => ?_⟩
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv8 hFr hm8 fun b2 H9 m9 hle9 hInv9 hb2 hm9 => ?_
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv9 hFr hm9
    fun b1 H10 m10 hle10 hInv10 hb1 hm10 => ?_
  have hb210 := qb_optExpr_mono hle10
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H10, ext, v2OptAdd R arrS, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv10,
    hFr, hb210, hb1, hm10, fun fTy H11 m11 hle11 hInv11 hfTy hm11 => ?_⟩
  have hle811 : LkHeapLeOn (HeapReach H8 (rcSupp (v2OptAdd R arrS))) H8 H11 :=
    lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
      (hle10.anti fun _ hr => qb_reach_mono_optAdd hr) hle11)
  have harrS11 := qb_optExpr_mono hle811
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) harrS
  have hInv11' : v2HeapInv H11 (v2OptAdd (v2OptAdd R fTy) arrS) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv11
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H11, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv11', hFr, hfTy,
    harrS11, hm11, fun piF H12 m12 hle12 hInv12 hpiF hm12 => ?_⟩
  have hle012 : LkHeapLeOn (HeapReach H (rcSupp R)) H H12 :=
    lkHeapLeOn_reach_trans hle06 (lkHeapLeOn_reach_trans
      (hle7.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle8
      (lkHeapLeOn_reach_trans (hle811.anti fun _ hr => qb_reach_mono_optAdd hr) hle12)))
  refine qb_inc_sort_step hInc hSort hInv12 hFr
    (liveLevelIn_mono_on hle012 (heapClosed_reach _ _) hRlv hlv) hdbV
    (qb_reach_mono_optAdd (qb_reach_le hle012 hRlv)) hm12
    fun sortV H13 m13 hle13 hInv13 hsv hm13 => ?_
  have hInv13' : v2HeapInv H13 (v2OptAdd (v2OptAdd R sortV) piF) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv13
  have hpiF13 := qb_optExpr_mono hle13
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiF
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H13, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv13', hFr, hsv,
    hpiF13, hm13, fun piB H14 m14 hle14 hInv14 hpiB hm14 => ?_⟩
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTySpec]
  refine ⟨H14, ext, v2OptAdd R piB, F, hInv14, hFr, hm14, fun rel H15 m15 hle15 hInv15 hrel hm15 =>
    ?_⟩
  have hInv15' : v2HeapInv H15 (v2OptAdd (v2OptAdd R rel) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv15
  have hpiB15 := qb_optExpr_mono hle15
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H15, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv15', hFr, hrel,
    hpiB15, hm15, fun piR H16 m16 hle16 hInv16 hpiR hm16 => ?_⟩
  have hle016 : LkHeapLeOn (HeapReach H (rcSupp R)) H H16 :=
    lkHeapLeOn_reach_trans hle012 (lkHeapLeOn_reach_trans
      (hle13.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle14
      (lkHeapLeOn_reach_trans (hle15.anti fun _ hr => qb_reach_mono_optAdd hr) hle16)))
  refine qb_inc_sort_step hInc hSort hInv16 hFr
    (liveLevelIn_mono_on hle016 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle016 hRlu)) hm16
    fun sortU H17 m17 hle17 hInv17 hsu hm17 => ?_
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  have hpiR17 := qb_optExpr_mono hle17
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  exact ⟨H17, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr, hsu,
    hpiR17, hm17, fun r H18 m18 hle18 hInv18 hr hm18 => hQ r H18 m18
      (lkHeapLeOn_reach_trans hle016 (lkHeapLeOn_reach_trans
        (hle17.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle18)) hInv18 hr hm18⟩

theorem sfCanonΓL1_has_v2_quot_mk_ind_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_ind_type" v2QuotMkIndTypeSpec := by
  have hSub := qb_sub_q [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort] []
    [lk_quot_mk_app, lk_quot_mk_app2, lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1,
      lk_quot_mk_rel_ty] lk_quot_mk_ind_type
    (qb_sub_core
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_box" || f.name == "lk_inc") rfl)
      (List.nil_sublist _) (List.nil_sublist _)
      (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_expr_mk_bvar" ||
        f.name == "lk_expr_mk_sort") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_app" ||
      f.name == "lk_quot_mk_app2" || f.name == "lk_quot_mk_app3" || f.name == "lk_quot_mk_forall" ||
      f.name == "lk_quot_mk_const1" || f.name == "lk_quot_mk_rel_ty" ||
      f.name == "lk_quot_mk_ind_type") rfl)
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_expr_mk_bvar, lk_expr_mk_sort, lk_quot_mk_app, lk_quot_mk_app2,
      lk_quot_mk_app3, lk_quot_mk_forall, lk_quot_mk_const1, lk_quot_mk_rel_ty])
    (f := lk_quot_mk_ind_type) hSub (by t_kernel_rfl) lk_quot_mk_ind_type_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_ind_type]; rintro ⟨rt, nmQ, nmMk, lvlU, ⟨⟩⟩ m Q
    ⟨H, ext, R, qV, mkV, luV, F, hInv, hFr, hq, hmk, hlu, hdbU, hRq, hRmk, hRlu, hm, hQ⟩
  unfold Func.wp lk_quot_mk_ind_type_body
  have hBox := sfCanonΓL1_has_box ro hnd; have hBVar := sfCanonΓL1_has_v2_expr_mk_bvar ro
  have hInc := sfCanonΓL1_has_inc ro hnd; have hSort := sfCanonΓL1_has_v2_expr_mk_sort ro
  have hApp := sfCanonΓL1_has_v2_quot_mk_app ro hnd
  have hApp2 := sfCanonΓL1_has_v2_quot_mk_app2 ro hnd
  have hFor := sfCanonΓL1_has_v2_quot_mk_forall ro hnd
  have hC1 := sfCanonΓL1_has_v2_quot_mk_const1 ro hnd
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv hFr hm fun b2a H1 m1 hle1 hInv1 hb2a hm1 => ?_
  refine qb_bvar_step hBox hBVar 0 (by decide) hInv1 hFr hm1 fun b0a H2 m2 hle2 hInv2 hb0a hm2 => ?_
  have hb2a2 := qb_optExpr_mono hle2
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2a
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  refine ⟨H2, ext, R, F, hInv2, hFr, hb2a2, hb0a, hm2, fun betaQ H3 m3 hle3 hInv3 hbetaQ hm3 => ?_⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans
      (hle2.anti fun _ hr => qb_reach_mono_optAdd hr) hle3)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H3, ext, v2OptAdd R betaQ, qV, luV, F, hInv3, hFr,
    liveNameIn_mono_on hle03 (heapClosed_reach _ _) hRq hq,
    liveLevelIn_mono_on hle03 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle03 hRq), qb_reach_mono_optAdd (qb_reach_le hle03 hRlu),
    hm3, fun qU4 H4 m4 hle4 hInv4 hqU4 hm4 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv4 hFr hm4 fun b3a H5 m5 hle5 hInv5 hb3a hm5 => ?_
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv5 hFr hm5 fun b2b H6 m6 hle6 hInv6 hb2b hm6 => ?_
  have hqU46 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle5
    (hle6.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU4
  have hb3a6 := qb_optExpr_mono hle6
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3a
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H6, ext, v2OptAdd R betaQ, F, hInv6, hFr, hqU46, hb3a6, hb2b, hm6,
    fun qR4 H7 m7 hle7 hInv7 hqR4 hm7 => ?_⟩
  have hle37 : LkHeapLeOn (HeapReach H3 (rcSupp (v2OptAdd R betaQ))) H3 H7 :=
    lkHeapLeOn_reach_trans hle4 (lkHeapLeOn_reach_trans
      (hle5.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle6.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr)) hle7))
  have hbetaQ7 := qb_optExpr_mono hle37
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbetaQ
  have hInv7' : v2HeapInv H7 (v2OptAdd (v2OptAdd R qR4) betaQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv7
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H7, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv7', hFr, hqR4,
    hbetaQ7, hm7, fun piQ H8 m8 hle8 hInv8 hpiQ hm8 => ?_⟩
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
    lkHeapLeOn_reach_trans hle03 (lkHeapLeOn_reach_trans
      (hle37.anti fun _ hr => qb_reach_mono_optAdd hr) hle8)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H8, ext, v2OptAdd R piQ, mkV, luV, F, hInv8, hFr,
    liveNameIn_mono_on hle08 (heapClosed_reach _ _) hRmk hmk,
    liveLevelIn_mono_on hle08 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle08 hRmk), qb_reach_mono_optAdd (qb_reach_le hle08 hRlu),
    hm8, fun mkU H9 m9 hle9 hInv9 hmkU hm9 => ?_⟩
  refine qb_bvar_step hBox hBVar 3 (by decide) hInv9 hFr hm9
    fun b3b H10 m10 hle10 hInv10 hb3b hm10 => ?_
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv10 hFr hm10
    fun b2c H11 m11 hle11 hInv11 hb2c hm11 => ?_
  refine qb_bvar_step hBox hBVar 0 (by decide) hInv11 hFr hm11
    fun b0b H12 m12 hle12 hInv12 hb0b hm12 => ?_
  have hmkU12 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle10
    (lkHeapLeOn_reach_trans (hle11.anti fun _ hr => qb_reach_mono_optAdd hr)
      (hle12.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hmkU
  have hb3b12 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle11
    (hle12.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb3b
  have hb2c12 := qb_optExpr_mono hle12
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb2c
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_app3 ro hnd
  dsimp only [vals, Arg.val, v2QuotMkApp3Spec]
  refine ⟨H12, ext, v2OptAdd R piQ, F, hInv12, hFr, hmkU12, hb3b12, hb2c12, hb0b, hm12,
    fun mkA H13 m13 hle13 hInv13 hmkA hm13 => ?_⟩
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv13 hFr hm13
    fun b1a H14 m14 hle14 hInv14 hb1a hm14 => ?_
  have hInv14' : v2HeapInv H14 (v2OptAdd (v2OptAdd (v2OptAdd R piQ) b1a) mkA) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv14
  have hmkA14 := qb_optExpr_mono hle14
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hmkA
  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val, v2QuotMkAppSpec]
  refine ⟨H14, ext, v2OptAdd R piQ, F, hInv14', hFr, hb1a, hmkA14, hm14,
    fun bMk H15 m15 hle15 hInv15 hbMk hm15 => ?_⟩
  refine qb_bvar_step hBox hBVar 2 (by decide) hInv15 hFr hm15
    fun b2d H16 m16 hle16 hInv16 hb2d hm16 => ?_
  have hInv16' : v2HeapInv H16 (v2OptAdd (v2OptAdd (v2OptAdd R piQ) b2d) bMk) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv16
  have hbMk16 := qb_optExpr_mono hle16
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hbMk
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H16, ext, v2OptAdd R piQ, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv16',
    hFr, hb2d, hbMk16, hm16, fun allQ H17 m17 hle17 hInv17 hallQ hm17 => ?_⟩
  have hle817 : LkHeapLeOn (HeapReach H8 (rcSupp (v2OptAdd R piQ))) H8 H17 :=
    lkHeapLeOn_reach_trans hle9 (lkHeapLeOn_reach_trans
      (hle10.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle11.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans
        (hle12.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd
          (qb_reach_mono_optAdd hr)))
        (lkHeapLeOn_reach_trans hle13 (lkHeapLeOn_reach_trans
          (hle14.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle15
          (lkHeapLeOn_reach_trans (hle16.anti fun _ hr => qb_reach_mono_optAdd hr) hle17)))))))
  have hpiQ17 := qb_optExpr_mono hle817
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiQ
  have hInv17' : v2HeapInv H17 (v2OptAdd (v2OptAdd R allQ) piQ) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv17
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H17, ext, R, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv17', hFr, hallQ,
    hpiQ17, hm17, fun piMk H18 m18 hle18 hInv18 hpiMk hm18 => ?_⟩
  have hle018 : LkHeapLeOn (HeapReach H (rcSupp R)) H H18 :=
    lkHeapLeOn_reach_trans hle08 (lkHeapLeOn_reach_trans
      (hle817.anti fun _ hr => qb_reach_mono_optAdd hr) hle18)
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, v2QuotMkConst1Spec]
  refine ⟨H18, ext, v2OptAdd R piMk, qV, luV, F, hInv18, hFr,
    liveNameIn_mono_on hle018 (heapClosed_reach _ _) hRq hq,
    liveLevelIn_mono_on hle018 (heapClosed_reach _ _) hRlu hlu, hdbU,
    qb_reach_mono_optAdd (qb_reach_le hle018 hRq), qb_reach_mono_optAdd (qb_reach_le hle018 hRlu),
    hm18, fun qU2 H19 m19 hle19 hInv19 hqU2 hm19 => ?_⟩
  refine qb_bvar_step hBox hBVar 1 (by decide) hInv19 hFr hm19
    fun b1b H20 m20 hle20 hInv20 hb1b hm20 => ?_
  refine qb_bvar_step hBox hBVar 0 (by decide) hInv20 hFr hm20
    fun b0c H21 m21 hle21 hInv21 hb0c hm21 => ?_
  have hqU221 := qb_optExpr_mono (lkHeapLeOn_reach_trans hle20
    (hle21.anti fun _ hr => qb_reach_mono_optAdd hr))
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqU2
  have hb1b21 := qb_optExpr_mono hle21
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hb1b
  apply wp_call_of_spec; apply hApp2; dsimp only [vals, Arg.val, v2QuotMkApp2Spec]
  refine ⟨H21, ext, v2OptAdd R piMk, F, hInv21, hFr, hqU221, hb1b21, hb0c, hm21,
    fun qR2 H22 m22 hle22 hInv22 hqR2 hm22 => ?_⟩
  refine qb_sort0_step hSort hInv22 hFr hm22 fun prop H23 m23 hle23 hInv23 hprop hm23 => ?_
  have hqR223 := qb_optExpr_mono hle23
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hqR2
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H23, ext, v2OptAdd R piMk, .default, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv23,
    hFr, hqR223, hprop, hm23, fun bTy H24 m24 hle24 hInv24 hbTy hm24 => ?_⟩
  have hle1824 : LkHeapLeOn (HeapReach H18 (rcSupp (v2OptAdd R piMk))) H18 H24 :=
    lkHeapLeOn_reach_trans hle19 (lkHeapLeOn_reach_trans
      (hle20.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans
      (hle21.anti fun _ hr => qb_reach_mono_optAdd (qb_reach_mono_optAdd hr))
      (lkHeapLeOn_reach_trans hle22 (lkHeapLeOn_reach_trans
        (hle23.anti fun _ hr => qb_reach_mono_optAdd hr) hle24))))
  have hpiMk24 := qb_optExpr_mono hle1824
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiMk
  have hInv24' : v2HeapInv H24 (v2OptAdd (v2OptAdd R bTy) piMk) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv24
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H24, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv24', hFr, hbTy,
    hpiMk24, hm24, fun piB H25 m25 hle25 hInv25 hpiB hm25 => ?_⟩
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_rel_ty ro hnd
  dsimp only [vals, Arg.val, v2QuotMkRelTySpec]
  refine ⟨H25, ext, v2OptAdd R piB, F, hInv25, hFr, hm25, fun rel H26 m26 hle26 hInv26 hrel hm26 =>
    ?_⟩
  have hInv26' : v2HeapInv H26 (v2OptAdd (v2OptAdd R rel) piB) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv26
  have hpiB26 := qb_optExpr_mono hle26
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiB
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  refine ⟨H26, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv26', hFr, hrel,
    hpiB26, hm26, fun piR H27 m27 hle27 hInv27 hpiR hm27 => ?_⟩
  have hle027 : LkHeapLeOn (HeapReach H (rcSupp R)) H H27 :=
    lkHeapLeOn_reach_trans hle018 (lkHeapLeOn_reach_trans
      (hle1824.anti fun _ hr => qb_reach_mono_optAdd hr) (lkHeapLeOn_reach_trans hle25
      (lkHeapLeOn_reach_trans (hle26.anti fun _ hr => qb_reach_mono_optAdd hr) hle27)))
  refine qb_inc_sort_step hInc hSort hInv27 hFr
    (liveLevelIn_mono_on hle027 (heapClosed_reach _ _) hRlu hlu) hdbU
    (qb_reach_mono_optAdd (qb_reach_le hle027 hRlu)) hm27
    fun sortU H28 m28 hle28 hInv28 hsu hm28 => ?_
  have hInv28' : v2HeapInv H28 (v2OptAdd (v2OptAdd R sortU) piR) :=
    v2HeapInv_weaken (fun q => by simp only [qb_optAdd_eq]; omega) hInv28
  have hpiR28 := qb_optExpr_mono hle28
    (fun hne => by rw [qb_optAdd_ne hne]; unfold rcSupp rcAdd1; simp) hpiR
  apply wp_call_of_spec; apply hFor; dsimp only [vals, Arg.val, v2QuotMkForallSpec]
  exact ⟨H28, ext, R, .implicit, F, by unfold LkQuotNameSpecOk; decide, rfl, hInv28', hFr, hsu,
    hpiR28, hm28, fun r H29 m29 hle29 hInv29 hr hm29 => hQ r H29 m29
      (lkHeapLeOn_reach_trans hle027 (lkHeapLeOn_reach_trans
        (hle28.anti fun _ hr0 => qb_reach_mono_optAdd hr0) hle29)) hInv29 hr hm29⟩

theorem sfCanonΓL1_has_v2_quot_mk_cinfo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_mk_cinfo" v2QuotMkCinfoSpec := by
  have hSub := qb_sub_q [lk_inc] [lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_quot] [] lk_quot_mk_cinfo
    (qb_sub_core (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_inc") rfl)
      (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _))
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_cval_mk" ||
      f.name == "lk_quot_val_mk" || f.name == "lk_cinfo_mk_quot") rfl)
    (list_sublist_of_filter_eq_lt (fun f : Fn => f.name == "lk_quot_mk_cinfo") rfl)
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_cval_mk, lk_quot_val_mk,
    lk_cinfo_mk_quot])
    (f := lk_quot_mk_cinfo) hSub (by t_kernel_rfl) lk_quot_mk_cinfo_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_quot_mk_cinfo]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, lpsV, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm, hQ⟩
  unfold Func.wp lk_quot_mk_cinfo_body
  by_cases hty0 : ty = 0#64
  · subst hty0; rw [qb_optAdd_0] at hInv
    c0_hsteps; exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rwa [qb_optAdd_0])
      (fun h => absurd rfl h) hm
  · rcases hty with h1 | ⟨tyE, htyE⟩; · exact absurd h1 hty0
    rw [qb_optAdd_ne hty0] at hInv; c0_hsteps
    have hInc := sfCanonΓL1_has_inc ro hnd
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv (qb_live_of_reach hInv (qb_reach_mono_rcAdd1 hRnm))
      (Or.inr (Or.inr (qb_reach_mono_rcAdd1 hRnm))) hm
      fun m1 hle1 hInv1 hm1 => ?_
    let H1 := H.incAtN nm 1
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    have hRlps1 : HeapReach H1 (rcSupp (rcAdd1 (rcAdd1 R ty) nm)) lps :=
      qb_reach_mono_rcAdd1 (qb_reach_mono_rcAdd1 (qb_reach_le hle1.to_on hRlps))
    refine v2HeapInv_inc hInv1 (qb_live_of_reach hInv1 hRlps1) (Or.inr (Or.inr hRlps1)) hm1
      fun m2 hle2 hInv2 hm2 => ?_
    let H2 := H1.incAtN lps 1
    have hle02 := hle1.trans hle2
    have hInv2' : v2HeapInv H2 (rcAdd1 (rcAdd1 (rcAdd1 R nm) lps) ty) :=
      v2HeapInv_weaken (fun q => by dsimp only [rcAdd1]; split <;> split <;> split <;> omega) hInv2
    apply wp_call_of_spec; apply sfCanonΓL1_has_v2_cval_mk ro hnd
    dsimp only [vals, Arg.val, v2CvalMkSpec]
    refine ⟨H2, ext, R, nmV, lpsV, tyE, F, hInv2', hFr, liveNameIn_mono hle02 hnm,
      liveLpsIn_mono hle02 hlps, liveExprIn_mono hle02 htyE, hm2,
      fun cv H3 m3 hle3 hInv3 hcv hm3 => ?_⟩
    have hle03 := lkHeapLeOn_reach_trans hle02.to_on hle3
    by_cases hcv0 : cv = 0#64
    · subst hcv0; rw [ite_eq_left rfl] at hInv3
      c0_hsteps; exact hQ 0#64 H3 m3 hle03 (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm3
    · rw [ite_eq_right hcv0] at hInv3; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_val_mk ro hnd
      dsimp only [vals, Arg.val, v2QuotValMkSpec]
      refine ⟨H3, ext, R, ⟨nmV, lpsV, tyE⟩, F, hInv3, hFr, hcv hcv0, hm3,
        fun qv H4 m4 hle4 hInv4 hqv hm4 => ?_⟩
      have hle04 := lkHeapLeOn_reach_trans hle03 hle4
      by_cases hqv0 : qv = 0#64
      · subst hqv0; rw [qb_optAdd_0] at hInv4
        c0_hsteps; exact hQ 0#64 H4 m4 hle04 (by rwa [qb_optAdd_0]) (fun h => absurd rfl h) hm4
      · rw [qb_optAdd_ne hqv0] at hInv4; c0_hsteps
        obtain ⟨qk, hqvR⟩ := hqv hqv0
        apply wp_call_of_spec; apply sfCanonΓL1_has_v2_cinfo_mk_quot ro hnd
        dsimp only [vals, Arg.val, v2CinfoMkQuotSpec]
        exact ⟨H4, ext, R, ⟨⟨nmV, lpsV, tyE⟩, qk⟩, F, hInv4, hFr, hqvR, hm4,
          fun r H5 m5 hle5 hInv5 hr hm5 => hQ r H5 m5 (lkHeapLeOn_reach_trans hle04 hle5) hInv5
            (fun hr0 => ⟨⟨⟨nmV, lpsV, tyE⟩, qk⟩, hr hr0⟩) hm5⟩

end

#assert_std3 sfCanonΓL1_has_v2_quot_mk_expected_eq_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_mk_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_lift_sanity
#assert_std3 sfCanonΓL1_has_v2_quot_mk_lift_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_ind_type
#assert_std3 sfCanonΓL1_has_v2_quot_mk_cinfo

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotBuild2
