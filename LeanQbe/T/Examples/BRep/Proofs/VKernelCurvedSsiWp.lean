/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiBigIntWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2MulWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiProjWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiProj2Wp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiJetDerivWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiJetWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelSortWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelCycleWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelRayWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcel2Wp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage V3 `NativeBRepVKernelCurvedSsi`
  (`BRep/Proofs/VKernelCurvedSsiWp.lean`)

Composes all `30` (`8` exported + `22` internal) pure-GPR FrameCalc V2.10 WP proofs
across Layers 1–4 (`VkBigInt`/`VkPoly2`, 25-pair analytic SSI UV projection & 2nd-order
curvature-jet evaluation, critical-slab monotone arc decomposition, and exact 2D algebraic
DCEL arrangement production with vertical-ray hole binding & Euler-Poincaré verification) into:
* `brepVKernelCurvedSsiMod_ok : ModuleOk brepVKernelCurvedSsiEnv brepVKernelCurvedSsiMod`
  (`30` functions, `0` externs, `0` exits, acyclic, `<= std3`)
* `brepVKernelCurvedSsiUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelCurvedSsiEnv : Env :=
  Env.ofTable brepVKernelCurvedSsiSpecs

public theorem brepVKernelCurvedSsiMod_checkAcyclicTrie :
    brepVKernelCurvedSsiMod.checkAcyclicTrie = true := by
  decide

public theorem brepVKernelCurvedSsi_allFns_wf :
    AllFns Fn.Wf brepVKernelCurvedSsiMod.fns := by
  simp only [AllFns, brepVKernelCurvedSsiMod, brepVKernelCurvedSsi_fns]
  exact ⟨brep_vkssi_bi_from_i64_wf, brep_vkssi_bi_cmp_mag_wf, brep_vkssi_bi_add_sub_wf,
    brep_vkssi_bi_mul_wf, brep_vkssi_poly2_zero_wf, brep_vkssi_poly2_trim_wf,
    brep_vkssi_poly2_add_scale_wf, brep_vkssi_poly2_mul_wf, brep_vkssi_check_surf_wf,
    brep_vkssi_build_local_chart_wf, brep_vkssi_build_chart_polys_wf,
    brep_vkssi_eval_local_lin_wf, brep_vkssi_eval_implicit_poly_wf,
    brep_vkssi_project_pair_to_chart_wf, brep_vkssi_eval_deriv_hom_wf,
    brep_vkssi_eval_poly2_jet_wf, brep_vkssi_rat_lt_i64_wf, brep_vkssi_emit_one_arc_wf,
    brep_vkssi_decompose_monotone_arcs_wf, brep_vkssi_angle_lt_wf,
    brep_vkssi_right_angle_lt_wf, brep_vkssi_uf_find_wf, brep_vkssi_dcel_init_twins_wf,
    brep_vkssi_dcel_build_twins_stars_wf, brep_vkssi_dcel_sort_wire_stars_wf,
    brep_vkssi_dcel_cycle_is_ccw_wf, brep_vkssi_dcel_extract_cycles_wf,
    brep_vkssi_dcel_ray_climb_cw_wf, brep_vkssi_dcel_bind_holes_wf,
    brep_vkssi_arrange_uv_dcel_wf, trivial⟩

public theorem brepVKernelCurvedSsiSpecs_sigs :
    brepVKernelCurvedSsiSpecs.map SpecEntry.sig =
      brepVKernelCurvedSsiMod.fns.map Fn.sig := rfl

public theorem brepVKernelCurvedSsiSegCert :
    SegCert [] brepVKernelCurvedSsiMod.fns brepVKernelCurvedSsiSpecs := by
  intro Γ _ hAll
  have hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec :=
    hAll.has (e := ⟨"brep_vkssi_bi_from_i64", [i64, i64, i64], [i64],
      brepVkSsiBiFromI64Spec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hCmpMag : Γ.Has "brep_vkssi_bi_cmp_mag" brepVkSsiBiCmpMagSpec :=
    hAll.has (e := ⟨"brep_vkssi_bi_cmp_mag", [i64, i64, i64, i64, i64], [i64],
      brepVkSsiBiCmpMagSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec :=
    hAll.has (e := ⟨"brep_vkssi_bi_add_sub", [i64, i64, i64, i64, i64], [i64],
      brepVkSsiBiAddSubSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hBiMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec :=
    hAll.has (e := ⟨"brep_vkssi_bi_mul", [i64, i64, i64, i64], [i64],
      brepVkSsiBiMulSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec :=
    hAll.has (e := ⟨"brep_vkssi_poly2_zero", [i64, i64], [i64],
      brepVkSsiPoly2ZeroSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec :=
    hAll.has (e := ⟨"brep_vkssi_poly2_trim", [i64], [i64],
      brepVkSsiPoly2TrimSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hAddScale : Γ.Has "brep_vkssi_poly2_add_scale" brepVkSsiPoly2AddScaleSpec :=
    hAll.has (e := ⟨"brep_vkssi_poly2_add_scale", [i64, i64, i64, i64, i64], [i64],
      brepVkSsiPoly2AddScaleSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hPolyMul : Γ.Has "brep_vkssi_poly2_mul" brepVkSsiPoly2MulSpec :=
    hAll.has (e := ⟨"brep_vkssi_poly2_mul", [i64, i64, i64, i64], [i64],
      brepVkSsiPoly2MulSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hCheck : Γ.Has "brep_vkssi_check_surf" brepVkSsiCheckSurfSpec :=
    hAll.has (e := ⟨"brep_vkssi_check_surf", [i64], [i64],
      brepVkSsiCheckSurfSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hLocal : Γ.Has "brep_vkssi_build_local_chart" brepVkSsiBuildLocalChartSpec :=
    hAll.has (e := ⟨"brep_vkssi_build_local_chart", [i64, i64, i64], [i64],
      brepVkSsiBuildLocalChartSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hChart : Γ.Has "brep_vkssi_build_chart_polys" brepVkSsiBuildChartPolysSpec :=
    hAll.has (e := ⟨"brep_vkssi_build_chart_polys", [i64, i64, i64], [i64],
      brepVkSsiBuildChartPolysSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hLin : Γ.Has "brep_vkssi_eval_local_lin" brepVkSsiEvalLocalLinSpec :=
    hAll.has (e := ⟨"brep_vkssi_eval_local_lin", [i64, i64, i64], [i64],
      brepVkSsiEvalLocalLinSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hImpl : Γ.Has "brep_vkssi_eval_implicit_poly" brepVkSsiEvalImplicitPolySpec :=
    hAll.has (e := ⟨"brep_vkssi_eval_implicit_poly", [i64, i64, i64, i64], [i64],
      brepVkSsiEvalImplicitPolySpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hEvalDeriv : Γ.Has "brep_vkssi_eval_deriv_hom" brepVkSsiEvalDerivHomSpec :=
    hAll.has (e := ⟨"brep_vkssi_eval_deriv_hom", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiEvalDerivHomSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hRatLt : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec :=
    hAll.has (e := ⟨"brep_vkssi_rat_lt_i64", [i64, i64, i64, i64], [i64],
      brepVkSsiRatLtI64Spec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hEmit : Γ.Has "brep_vkssi_emit_one_arc" brepVkSsiEmitOneArcSpec :=
    hAll.has (e := ⟨"brep_vkssi_emit_one_arc", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiEmitOneArcSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec :=
    hAll.has (e := ⟨"brep_vkssi_angle_lt", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiAngleLtSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hRAng : Γ.Has "brep_vkssi_right_angle_lt" brepVkSsiRightAngleLtSpec :=
    hAll.has (e := ⟨"brep_vkssi_right_angle_lt", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiRightAngleLtSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec :=
    hAll.has (e := ⟨"brep_vkssi_uf_find", [i64, i64, i64], [i64],
      brepVkSsiUfFindSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hInit : Γ.Has "brep_vkssi_dcel_init_twins" brepVkSsiDcelInitTwinsSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_init_twins", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelInitTwinsSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hBuild : Γ.Has "brep_vkssi_dcel_build_twins_stars" brepVkSsiDcelBuildTwinsStarsSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_build_twins_stars", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelBuildTwinsStarsSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hSort : Γ.Has "brep_vkssi_dcel_sort_wire_stars" brepVkSsiDcelSortWireStarsSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_sort_wire_stars", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelSortWireStarsSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hCcw : Γ.Has "brep_vkssi_dcel_cycle_is_ccw" brepVkSsiDcelCycleIsCcwSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_cycle_is_ccw", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelCycleIsCcwSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hExt : Γ.Has "brep_vkssi_dcel_extract_cycles" brepVkSsiDcelExtractCyclesSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_extract_cycles", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelExtractCyclesSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hClimb : Γ.Has "brep_vkssi_dcel_ray_climb_cw" brepVkSsiDcelRayClimbCwSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_ray_climb_cw", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelRayClimbCwSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  have hBind : Γ.Has "brep_vkssi_dcel_bind_holes" brepVkSsiDcelBindHolesSpec :=
    hAll.has (e := ⟨"brep_vkssi_dcel_bind_holes", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkSsiDcelBindHolesSpec, false⟩) (by simp [brepVKernelCurvedSsiSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_vkssi_bi_from_i64_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_bi_cmp_mag_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_bi_add_sub_wp Γ hCmpMag⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_bi_mul_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_poly2_zero_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_poly2_trim_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_poly2_add_scale_wp Γ hFromI64 hBiMul hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_poly2_mul_wp Γ hZero hTrim hBiMul hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_check_surf_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_build_local_chart_wp Γ hZero hFromI64⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_build_chart_polys_wp Γ hLocal hZero hAddScale hTrim⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_eval_local_lin_wp Γ hZero hAddScale hTrim⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkssi_eval_implicit_poly_wp Γ hLin hZero hAddScale hPolyMul hTrim⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_project_pair_to_chart_wp Γ hCheck hChart hImpl⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_eval_deriv_hom_wp Γ hFromI64 hAddSub hBiMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_eval_poly2_jet_wp Γ hEvalDeriv hAddSub hBiMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_rat_lt_i64_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_emit_one_arc_wp Γ hRatLt⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_decompose_monotone_arcs_wp Γ hRatLt hEmit⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_angle_lt_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_right_angle_lt_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_uf_find_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_init_twins_wp Γ hRatLt hUf⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_build_twins_stars_wp Γ hInit hUf⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_sort_wire_stars_wp Γ hAng⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_cycle_is_ccw_wp Γ hRAng⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_extract_cycles_wp Γ hRatLt hCcw⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_ray_climb_cw_wp Γ hRatLt⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_dcel_bind_holes_wp Γ hClimb⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkssi_arrange_uv_dcel_wp Γ hBuild hSort hExt hBind⟩,
         trivial⟩

/-- Unconditional closed **30-function** `ModuleOk` for Stage V3 Curved Analytic SSI &
2D Algebraic DCEL Producer (`0` externs, `0` exits, acyclic, `<= std3`). -/
public theorem brepVKernelCurvedSsiMod_ok :
    ModuleOk brepVKernelCurvedSsiEnv brepVKernelCurvedSsiMod :=
  ModuleOk.ofCanonicalTrie brepVKernelCurvedSsiMod_checkAcyclicTrie brepVKernelCurvedSsi_allFns_wf
    (names_eq_of_sigs_eq brepVKernelCurvedSsiSpecs_sigs)
    fun Γ hSat => brepVKernelCurvedSsiSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed **30-function** Stage V3 Curved Analytic SSI & 2D DCEL Producer `QbeUnit` ready for
Strategy-A dual-arch `Amd64` + `Arm64` `Realization byteSem` (`NativeBRepVKernelCurvedSsi`). -/
@[expose] public def brepVKernelCurvedSsiUnit : QbeUnit :=
  ⟨brepVKernelCurvedSsiMod, brepVKernelCurvedSsiEnv, brepVKernelCurvedSsiMod_ok⟩

#assert_std3 brepVKernelCurvedSsiEnv
#assert_std3 brepVKernelCurvedSsiMod_checkAcyclicTrie
#assert_std3 brepVKernelCurvedSsi_allFns_wf
#assert_std3 brepVKernelCurvedSsiSpecs_sigs
#assert_std3 brepVKernelCurvedSsiSegCert
#assert_std3 brepVKernelCurvedSsiMod_ok
#assert_std3 brepVKernelCurvedSsiUnit

end LeanQbe.T.Examples.BRep.Proofs
