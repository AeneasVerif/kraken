/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgDivWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPoly1CoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPoly1RemWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPoly1SturmWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPoly1SturmCountWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivBaseWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivResCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivResWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivVsfSampleWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivVsfCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivVsfWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCertCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCertDisjWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCertWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloTopWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloMinpolyWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage V2 `NativeBRepVKernelAlg`
  (`BRep/Proofs/VKernelAlgWp.lean`)

Composes all `51` (`24` exported + `27` internal) pure-GPR FrameCalc V2.10 WP proofs
across Layers 1-4 (`VkBigInt`/`VkDyadicBall`, `VkPoly1`/Sturm/`VkAlgReal`,
`VkPoly2`/Bareiss Sylvester resultant/curve certification, and exact cyclotomic
`Q(cos 2pi/n)` minimal polynomial & isolating brackets) into:
* `brepVKernelAlgMod_ok : ModuleOk brepVKernelAlgEnv brepVKernelAlgMod`
  (`51` functions, `0` externs, `0` exits, acyclic, `<= std3`)
* `brepVKernelAlgUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelAlgEnv : Env :=
  Env.ofTable brepVKernelAlgSpecs

public theorem brepVKernelAlgMod_checkAcyclicTrie :
    brepVKernelAlgMod.checkAcyclicTrie = true := by
  decide

public theorem brepVKernelAlg_allFns_wf : AllFns Fn.Wf brepVKernelAlgMod.fns := by
  simp only [AllFns, brepVKernelAlgMod, brepVKernelAlg_fns]
  exact ⟨brep_vkalg_copy_num_wf, brep_vkalg_copy_rat_wf, brep_vkalg_bi_cmp_mag_wf,
    brep_vkalg_bi_cmp_wf, brep_vkalg_mag_add_wf, brep_vkalg_mag_sub_wf,
    brep_vkalg_bi_add_sub_wf, brep_vkalg_bi_mul_wf, brep_vkalg_bi_gcd_u64_wf,
    brep_vkalg_divrem_shl1_wf, brep_vkalg_divrem_sub_trim_wf, brep_vkalg_divrem_core_loop_wf,
    brep_vkalg_bi_divrem_mag_wf, brep_vkalg_bi_div_exact_wf, brep_vkalg_bi_gcd_wf,
    brep_vkalg_ball_norm_k_wf, brep_vkalg_ball_add_m_wf, brep_vkalg_ball_add_r_wf,
    brep_vkalg_ball_add_e_wf, brep_vkalg_ball_eval_poly1_wf, brep_vkalg_rat_cmp_wf,
    brep_vkalg_poly1_eval_rat_sgn_wf, brep_vkalg_poly1_deriv_wf,
    brep_vkalg_poly1_prim_part_wf, brep_vkalg_poly1_pseudo_rem_wf,
    brep_vkalg_poly1_div_exact_wf, brep_vkalg_poly1_gcd_prs_wf,
    brep_vkalg_poly1_squarefree_wf, brep_vkalg_poly1_sturm_count_wf,
    brep_vkalg_bisect_rat_step_wf, brep_vkalg_algreal_refine_wf,
    brep_vkalg_algreal_cmp_wf, brep_vkalg_poly2_lc_v_wf, brep_vkalg_poly2_deriv_uv_wf,
    brep_vkalg_poly2_eval_u_rat_wf, brep_vkalg_mat_det_bareiss_wf,
    brep_vkalg_newton_interp_wf, brep_vkalg_poly2_resultant_v_wf,
    brep_vkalg_poly2_vsf_sample_wf, brep_vkalg_poly2_vsf_interp_wf,
    brep_vkalg_poly2_vsf_ucontent_wf, brep_vkalg_poly2_v_squarefree_wf,
    brep_vkalg_poly2_disc_v_wf, brep_vkalg_check_fiber_side_wf,
    brep_vkalg_cert_curve_fibers_wf, brep_vkalg_cert_curve_in_halfspace_wf,
    brep_vkalg_check_alg_curves_disjoint_wf, brep_vkalg_build_cyclo_raw_wf,
    brep_vkalg_bisect_sqrt_bound_wf, brep_vkalg_cyclo_bracket_frame_wf,
    brep_vkalg_cyclotomic_cos_minpoly_wf, trivial⟩

public theorem brepVKernelAlgSpecs_sigs :
    brepVKernelAlgSpecs.map SpecEntry.sig = brepVKernelAlgMod.fns.map Fn.sig := rfl

public theorem brepVKernelAlgSegCert :
    SegCert [] brepVKernelAlgMod.fns brepVKernelAlgSpecs := by
  intro Γ _ hAll
  have hCopyNum : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec :=
    hAll.has (e := ⟨"brep_vkalg_copy_num", [i64, i64], [i64], brepVkAlgCopyNumSpec, false⟩)
      (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec :=
    hAll.has (e := ⟨"brep_vkalg_copy_rat", [i64, i64], [i64], brepVkAlgCopyRatSpec, false⟩)
      (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hCmpMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_cmp_mag", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgBiCmpMagSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_cmp", [i64, i64, i64], [i64], brepVkAlgBiCmpSpec, false⟩)
      (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hMagAdd : Γ.Has "brep_vkalg_mag_add" brepVkAlgMagAddSpec :=
    hAll.has (e := ⟨"brep_vkalg_mag_add", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgMagAddSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hMagSub : Γ.Has "brep_vkalg_mag_sub" brepVkAlgMagSubSpec :=
    hAll.has (e := ⟨"brep_vkalg_mag_sub", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgMagSubSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hAddSub : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_add_sub", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgBiAddSubSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_mul", [i64, i64, i64, i64], [i64],
      brepVkAlgBiMulSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hGcdU64 : Γ.Has "brep_vkalg_bi_gcd_u64" brepVkAlgBiGcdU64Spec :=
    hAll.has (e := ⟨"brep_vkalg_bi_gcd_u64", [i64, i64], [i64],
      brepVkAlgBiGcdU64Spec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hShl1 : Γ.Has "brep_vkalg_divrem_shl1" brepVkAlgDivremShl1Spec :=
    hAll.has (e := ⟨"brep_vkalg_divrem_shl1", [i64, i64, i64, i64], [i64],
      brepVkAlgDivremShl1Spec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hSubTrim : Γ.Has "brep_vkalg_divrem_sub_trim" brepVkAlgDivremSubTrimSpec :=
    hAll.has (e := ⟨"brep_vkalg_divrem_sub_trim", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgDivremSubTrimSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hCoreLoop : Γ.Has "brep_vkalg_divrem_core_loop" brepVkAlgDivremCoreLoopSpec :=
    hAll.has (e := ⟨"brep_vkalg_divrem_core_loop", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgDivremCoreLoopSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hDivrem : Γ.Has "brep_vkalg_bi_divrem_mag" brepVkAlgBiDivremMagSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_divrem_mag", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgBiDivremMagSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBiDivEx : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_div_exact", [i64, i64, i64, i64], [i64],
      brepVkAlgBiDivExactSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBiGcd : Γ.Has "brep_vkalg_bi_gcd" brepVkAlgBiGcdSpec :=
    hAll.has (e := ⟨"brep_vkalg_bi_gcd", [i64, i64, i64, i64], [i64],
      brepVkAlgBiGcdSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBallNormK : Γ.Has "brep_vkalg_ball_norm_k" brepVkAlgBallNormKSpec :=
    hAll.has (e := ⟨"brep_vkalg_ball_norm_k", [i64, i64], [i64],
      brepVkAlgBallNormKSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBallAddM : Γ.Has "brep_vkalg_ball_add_m" brepVkAlgBallAddMSpec :=
    hAll.has (e := ⟨"brep_vkalg_ball_add_m", [i64, i64, i64], [i64],
      brepVkAlgBallAddMSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBallAddR : Γ.Has "brep_vkalg_ball_add_r" brepVkAlgBallAddRSpec :=
    hAll.has (e := ⟨"brep_vkalg_ball_add_r", [i64, i64], [i64],
      brepVkAlgBallAddRSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBallAddE : Γ.Has "brep_vkalg_ball_add_e" brepVkAlgBallAddESpec :=
    hAll.has (e := ⟨"brep_vkalg_ball_add_e", [i64], [i64],
      brepVkAlgBallAddESpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec :=
    hAll.has (e := ⟨"brep_vkalg_rat_cmp", [i64, i64, i64, i64], [i64],
      brepVkAlgRatCmpSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hEvalRat : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_eval_rat_sgn", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly1EvalRatSgnSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hDeriv1 : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_deriv", [i64, i64, i64], [i64],
      brepVkAlgPoly1DerivSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hPrimPart : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_prim_part", [i64, i64, i64], [i64],
      brepVkAlgPoly1PrimPartSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hPseudoRem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_pseudo_rem", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1PseudoRemSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hP1DivEx : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_div_exact", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1DivExactSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hGcdPrs : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_gcd_prs", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1GcdPrsSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hSqFree : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_squarefree", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly1SquarefreeSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly1_sturm_count", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly1SturmCountSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBisectStep : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec :=
    hAll.has (e := ⟨"brep_vkalg_bisect_rat_step", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgBisectRatStepSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hLcV : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_lc_v", [i64, i64], [i64],
      brepVkAlgPoly2LcVSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hDerivUv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_deriv_uv", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2DerivUvSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_eval_u_rat", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2EvalURatSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBareiss : Γ.Has "brep_vkalg_mat_det_bareiss" brepVkAlgMatDetBareissSpec :=
    hAll.has (e := ⟨"brep_vkalg_mat_det_bareiss", [i64, i64, i64, i64], [i64],
      brepVkAlgMatDetBareissSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hNewton : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec :=
    hAll.has (e := ⟨"brep_vkalg_newton_interp", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgNewtonInterpSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_resultant_v", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2ResultantVSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hVsfSample : Γ.Has "brep_vkalg_poly2_vsf_sample" brepVkAlgPoly2VsfSampleSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_vsf_sample", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VsfSampleSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hVsfInterp : Γ.Has "brep_vkalg_poly2_vsf_interp" brepVkAlgPoly2VsfInterpSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_vsf_interp", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VsfInterpSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hVsfUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_vsf_ucontent", [i64, i64, i64], [i64],
      brepVkAlgPoly2VsfUcontentSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hVsf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec :=
    hAll.has (e := ⟨"brep_vkalg_poly2_v_squarefree", [i64, i64, i64, i64], [i64],
      brepVkAlgPoly2VSquarefreeSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hFiberSide : Γ.Has "brep_vkalg_check_fiber_side" brepVkAlgCheckFiberSideSpec :=
    hAll.has (e := ⟨"brep_vkalg_check_fiber_side", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgCheckFiberSideSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hCertFibers : Γ.Has "brep_vkalg_cert_curve_fibers" brepVkAlgCertCurveFibersSpec :=
    hAll.has (e := ⟨"brep_vkalg_cert_curve_fibers", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkAlgCertCurveFibersSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBuildRaw : Γ.Has "brep_vkalg_build_cyclo_raw" brepVkAlgBuildCycloRawSpec :=
    hAll.has (e := ⟨"brep_vkalg_build_cyclo_raw", [i64, i64, i64, i64], [i64],
      brepVkAlgBuildCycloRawSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBisectSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec :=
    hAll.has (e := ⟨"brep_vkalg_bisect_sqrt_bound", [i64, i64, i64, i64, i64], [i64],
      brepVkAlgBisectSqrtBoundSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  have hBrkFrame : Γ.Has "brep_vkalg_cyclo_bracket_frame" brepVkAlgCycloBracketFrameSpec :=
    hAll.has (e := ⟨"brep_vkalg_cyclo_bracket_frame", [i64, i64, i64], [i64],
      brepVkAlgCycloBracketFrameSpec, false⟩) (by simp [brepVKernelAlgSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_vkalg_copy_num_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_copy_rat_wp Γ hCopyNum⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_cmp_mag_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_cmp_wp Γ hCmpMag⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_mag_add_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_mag_sub_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_add_sub_wp Γ hCmpMag hMagAdd hMagSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_mul_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_gcd_u64_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_divrem_shl1_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_divrem_sub_trim_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_divrem_core_loop_wp Γ hCmpMag hShl1 hSubTrim⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_divrem_mag_wp Γ hCmpMag hCoreLoop⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_div_exact_wp Γ hDivrem⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_bi_gcd_wp Γ hGcdU64 hDivrem⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_ball_norm_k_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_ball_add_m_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_ball_add_r_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_ball_add_e_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_ball_eval_poly1_wp Γ hBallNormK hBallAddM hBallAddR hBallAddE⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_rat_cmp_wp Γ hMul hCmp⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_eval_rat_sgn_wp Γ hCopyNum hMul hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_deriv_wp Γ hMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_prim_part_wp Γ hCopyNum hBiGcd hBiDivEx⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_pseudo_rem_wp Γ hCopyNum hMul hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_div_exact_wp Γ hCopyNum hMul hAddSub hBiDivEx⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly1_gcd_prs_wp Γ hCopyNum hPrimPart hPseudoRem⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_poly1_squarefree_wp Γ hCopyNum hDeriv1 hPrimPart hP1DivEx hGcdPrs⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_poly1_sturm_count_wp Γ hCopyNum hRatCmp hEvalRat hDeriv1 hPrimPart
             hPseudoRem hSqFree⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_bisect_rat_step_wp Γ hCopyNum hCopyRat hCmp hAddSub hMul hEvalRat⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_algreal_refine_wp Γ hCopyRat hRatCmp hEvalRat hBisectStep⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_algreal_cmp_wp Γ hCopyRat hRatCmp hEvalRat hGcdPrs hSturm hBisectStep⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_lc_v_wp Γ hCopyNum⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_deriv_uv_wp Γ hMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_eval_u_rat_wp Γ hCopyNum hMul hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_mat_det_bareiss_wp Γ hCopyNum hMul hAddSub hBiDivEx⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_newton_interp_wp Γ hCopyNum hAddSub hMul hBiDivEx⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_resultant_v_wp Γ hCopyNum hEvalU hBareiss hNewton⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_poly2_vsf_sample_wp Γ hEvalRat hEvalU hSqFree hBiDivEx hMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_vsf_interp_wp Γ hCopyNum hNewton⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_poly2_vsf_ucontent_wp Γ hCopyNum hPrimPart hGcdPrs hP1DivEx⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_poly2_v_squarefree_wp Γ hCopyNum hDerivUv hResV hLcV hVsfSample
             hVsfInterp hVsfUcont⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_poly2_disc_v_wp Γ hVsf hDerivUv hResV⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_check_fiber_side_wp Γ hCmpMag hAddSub hEvalRat hSturm⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_cert_curve_fibers_wp Γ hAddSub hMul hEvalU hFiberSide⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_cert_curve_in_halfspace_wp Γ hCopyNum hAddSub hMul hRatCmp hEvalRat
             hSturm hLcV hDerivUv hResV hVsf hCertFibers⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_check_alg_curves_disjoint_wp Γ hCopyNum hRatCmp hEvalRat hPrimPart
             hGcdPrs hSturm hResV hVsf⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_vkalg_build_cyclo_raw_wp Γ hCopyNum hAddSub⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_bisect_sqrt_bound_wp Γ hCopyNum hCopyRat hCmp hAddSub hMul⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_cyclo_bracket_frame_wp Γ hCopyNum hCopyRat hCmp hAddSub hMul hEvalRat
             hSturm hBisectSqrt⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_vkalg_cyclotomic_cos_minpoly_wp Γ hCopyNum hP1DivEx hBuildRaw hBrkFrame⟩,
         trivial⟩

/-- Unconditional closed **51-function** `ModuleOk` for the Stage V2 Unified Arena-Backed
Exact Algebraic Runtime Engine (`0` externs, `0` exits, acyclic, `<= std3`). -/
public theorem brepVKernelAlgMod_ok :
    ModuleOk brepVKernelAlgEnv brepVKernelAlgMod :=
  ModuleOk.ofCanonicalTrie brepVKernelAlgMod_checkAcyclicTrie brepVKernelAlg_allFns_wf
    (names_eq_of_sigs_eq brepVKernelAlgSpecs_sigs)
    fun Γ hSat => brepVKernelAlgSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed **51-function** Stage V2 Exact Algebraic Engine `QbeUnit` ready for Strategy-A
dual-arch `Amd64` + `Arm64` `Realization byteSem` (`NativeBRepVKernelAlg`). -/
@[expose] public def brepVKernelAlgUnit : QbeUnit :=
  ⟨brepVKernelAlgMod, brepVKernelAlgEnv, brepVKernelAlgMod_ok⟩

#assert_std3 brepVKernelAlgEnv
#assert_std3 brepVKernelAlgMod_checkAcyclicTrie
#assert_std3 brepVKernelAlg_allFns_wf
#assert_std3 brepVKernelAlgSpecs_sigs
#assert_std3 brepVKernelAlgSegCert
#assert_std3 brepVKernelAlgMod_ok
#assert_std3 brepVKernelAlgUnit

end LeanQbe.T.Examples.BRep.Proofs
