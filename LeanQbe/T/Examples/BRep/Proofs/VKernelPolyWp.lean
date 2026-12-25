/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyConvWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyXformWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyEarWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyEarClipWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyBspWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyBspBuildWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyBspFinWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMatWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMatShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyStepWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyStepFinWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyU128Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyRadialWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyPbtWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyPbtFinWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `ModuleOk` & `QbeUnit` Assembly for `NativeBRepVKernelPoly` (`VKernelPolyWp.lean`)

Wires all `54` `Γ`-parametric FrameCalc V2.10 WP proofs (`20` public API exports + `34` internal
helpers) across `VKernelPoly{Core,Wf,Conv,Xform,Ear,EarClip,Bsp,BspBuild,BspFin,Mat,MatShell,
Step,StepFin,U128,Radial,Pbt,PbtFin}Wp` into:
* `brepVKernelPolyEnv : Env`
* `brepVKernelPolySegCert : SegCert [] brepVKernelPoly_fns brepVKernelPolySpecs`
* `brepVKernelPolyMod_checkAcyclic : brepVKernelPolyMod.checkAcyclic = true`
* `brepVKernelPoly_allFns_wf : AllFns Fn.Wf brepVKernelPolyMod.fns`
* `brepVKernelPolySpecs_sigs`
* `brepVKernelPolyMod_ok : ModuleOk brepVKernelPolyEnv brepVKernelPolyMod`
* `brepVKernelPolyUnit : QbeUnit`

Zero `sorry`, `<= std3` (`100%` `#assert_std3`), `0` ISA imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

@[expose] public def brepVKernelPolyEnv : Env := Env.ofTable brepVKernelPolySpecs

public theorem brepVKernelPolySegCert :
    SegCert [] brepVKernelPoly_fns brepVKernelPolySpecs := by
  intro Γ _ hOwn
  have hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec :=
    hOwn.has (e := ⟨"brep_vk_gcd_u64", [i64, i64], [i64], brepVkGcdU64Spec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hUmul : Γ.Has "brep_vk_umul64_hi" brepVkUmul64HiSpec :=
    hOwn.has (e := ⟨"brep_vk_umul64_hi", [i64, i64], [i64], brepVkUmul64HiSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec :=
    hOwn.has (e := ⟨"brep_vk_mul128_hi", [i64, i64], [i64], brepVkMul128HiSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hMulU : Γ.Has "brep_vk_mul_u64_i64_hi" brepVkMulU64I64HiSpec :=
    hOwn.has (e := ⟨"brep_vk_mul_u64_i64_hi", [i64, i64], [i64], brepVkMulU64I64HiSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hEq : Γ.Has "brep_vk_hom_pt_eq" brepVkHomPtEqSpec :=
    hOwn.has (e := ⟨"brep_vk_hom_pt_eq", [i64, i64], [i64], brepVkHomPtEqSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hOri : Γ.Has "brep_vk_orient2d" brepVkOrient2dSpec :=
    hOwn.has (e := ⟨"brep_vk_orient2d", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkOrient2dSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hProj : Γ.Has "brep_vk_proj_uv" brepVkProjUvSpec :=
    hOwn.has (e := ⟨"brep_vk_proj_uv", [i64, i64, i64], [i64], brepVkProjUvSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPair : Γ.Has "brep_vk_pair_twins" brepVkPairTwinsSpec :=
    hOwn.has (e := ⟨"brep_vk_pair_twins", [i64, i64], [i64], brepVkPairTwinsSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hHv : Γ.Has "brep_vk_check_shell_hv" brepVkCheckShellHvSpec :=
    hOwn.has (e := ⟨"brep_vk_check_shell_hv", [i64, i64], [i64], brepVkCheckShellHvSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hSu : Γ.Has "brep_vk_check_shell_surfs" brepVkCheckShellSurfsSpec :=
    hOwn.has (e := ⟨"brep_vk_check_shell_surfs", [i64, i64], [i64],
      brepVkCheckShellSurfsSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hFl : Γ.Has "brep_vk_check_shell_fl" brepVkCheckShellFlSpec :=
    hOwn.has (e := ⟨"brep_vk_check_shell_fl", [i64, i64], [i64], brepVkCheckShellFlSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hHe : Γ.Has "brep_vk_check_shell_he" brepVkCheckShellHeSpec :=
    hOwn.has (e := ⟨"brep_vk_check_shell_he", [i64, i64], [i64], brepVkCheckShellHeSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec :=
    hOwn.has (e := ⟨"brep_vk_check_shell_wf", [i64, i64], [i64], brepVkCheckShellWfSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hProfCopy : Γ.Has "brep_vk_prof_copy_vs" brepVkProfCopyVsSpec :=
    hOwn.has (e := ⟨"brep_vk_prof_copy_vs", [i64, i64, i64, i64], [i64],
      brepVkProfCopyVsSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hProfFill : Γ.Has "brep_vk_prof_fill_topo" brepVkProfFillTopoSpec :=
    hOwn.has (e := ⟨"brep_vk_prof_fill_topo", [i64, i64, i64, i64], [i64],
      brepVkProfFillTopoSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hXfVp : Γ.Has "brep_vk_xform_copy_vp" brepVkXformCopyVpSpec :=
    hOwn.has (e := ⟨"brep_vk_xform_copy_vp", [i64, i64, i64, i64, i64], [i64],
      brepVkXformCopyVpSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hXfTopo : Γ.Has "brep_vk_xform_copy_topo" brepVkXformCopyTopoSpec :=
    hOwn.has (e := ⟨"brep_vk_xform_copy_topo", [i64, i64, i64, i64, i64], [i64],
      brepVkXformCopyTopoSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hDup : Γ.Has "brep_vk_eberly_pick_dup" brepVkEberlyPickDupSpec :=
    hOwn.has (e := ⟨"brep_vk_eberly_pick_dup", [i64, i64, i64, i64, i64], [i64],
      brepVkEberlyPickDupSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hBridge : Γ.Has "brep_vk_find_eberly_bridge" brepVkFindEberlyBridgeSpec :=
    hOwn.has (e := ⟨"brep_vk_find_eberly_bridge", [i64, i64, i64, i64], [i64],
      brepVkFindEberlyBridgeSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPrep : Γ.Has "brep_vk_ear_prep_holes" brepVkEarPrepHolesSpec :=
    hOwn.has (e := ⟨"brep_vk_ear_prep_holes", [i64, i64, i64, i64, i64], [i64],
      brepVkEarPrepHolesSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hBridgeAll : Γ.Has "brep_vk_ear_bridge_all" brepVkEarBridgeAllSpec :=
    hOwn.has (e := ⟨"brep_vk_ear_bridge_all", [i64, i64, i64, i64], [i64],
      brepVkEarBridgeAllSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hEar : Γ.Has "brep_vk_bridge_and_earclip_face" brepVkBridgeAndEarclipFaceSpec :=
    hOwn.has (e := ⟨"brep_vk_bridge_and_earclip_face", [i64, i64, i64, i64, i64], [i64],
      brepVkBridgeAndEarclipFaceSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hVol : Γ.Has "brep_vk_shell_signed_vol6" brepVkShellSignedVol6Spec :=
    hOwn.has (e := ⟨"brep_vk_shell_signed_vol6", [i64, i64, i64], [i64],
      brepVkShellSignedVol6Spec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hInf : Γ.Has "brep_vk_bsp_eval_inf" brepVkBspEvalInfSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_eval_inf", [i64, i64], [i64], brepVkBspEvalInfSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hFs : Γ.Has "brep_vk_bsp_eval_face_side" brepVkBspEvalFaceSideSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_eval_face_side", [i64, i64, i64], [i64],
      brepVkBspEvalFaceSideSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hMask : Γ.Has "brep_vk_face_side_mask" brepVkFaceSideMaskSpec :=
    hOwn.has (e := ⟨"brep_vk_face_side_mask", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkFaceSideMaskSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPick : Γ.Has "brep_vk_bsp_pick_split" brepVkBspPickSplitSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_pick_split", [i64, i64, i64, i64], [i64],
      brepVkBspPickSplitSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hNc : Γ.Has "brep_vk_bsp_build_nonconvex" brepVkBspBuildNonconvexSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_build_nonconvex", [i64, i64, i64, i64], [i64],
      brepVkBspBuildNonconvexSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hChkPl : Γ.Has "brep_vk_bsp_check_planar" brepVkBspCheckPlanarSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_check_planar", [i64, i64], [i64],
      brepVkBspCheckPlanarSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hVf : Γ.Has "brep_vk_bsp_verify_faces" brepVkBspVerifyFacesSpec :=
    hOwn.has (e := ⟨"brep_vk_bsp_verify_faces", [i64, i64, i64, i64], [i64],
      brepVkBspVerifyFacesSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hCram : Γ.Has "brep_vk_cramer_triple" brepVkCramerTripleSpec :=
    hOwn.has (e := ⟨"brep_vk_cramer_triple", [i64, i64, i64, i64, i64], [i64],
      brepVkCramerTripleSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hChkHs : Γ.Has "brep_vk_check_pt_in_hspaces" brepVkCheckPtInHspacesSpec :=
    hOwn.has (e := ⟨"brep_vk_check_pt_in_hspaces", [i64, i64, i64], [i64],
      brepVkCheckPtInHspacesSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hRed : Γ.Has "brep_vk_reduce_cramer_vert" brepVkReduceCramerVertSpec :=
    hOwn.has (e := ⟨"brep_vk_reduce_cramer_vert", [i64, i64], [i64],
      brepVkReduceCramerVertSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hMatColl : Γ.Has "brep_vk_mat_collect_verts" brepVkMatCollectVertsSpec :=
    hOwn.has (e := ⟨"brep_vk_mat_collect_verts", [i64, i64, i64, i64, i64], [i64],
      brepVkMatCollectVertsSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hMatSort : Γ.Has "brep_vk_mat_sort_face" brepVkMatSortFaceSpec :=
    hOwn.has (e := ⟨"brep_vk_mat_sort_face", [i64, i64, i64, i64], [i64],
      brepVkMatSortFaceSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hVe : Γ.Has "brep_vk_step_pack_ve" brepVkStepPackVeSpec :=
    hOwn.has (e := ⟨"brep_vk_step_pack_ve", [i64, i64, i64], [i64], brepVkStepPackVeSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hHl : Γ.Has "brep_vk_step_pack_hl" brepVkStepPackHlSpec :=
    hOwn.has (e := ⟨"brep_vk_step_pack_hl", [i64, i64, i64], [i64], brepVkStepPackHlSpec, false⟩)
      (by simp [brepVKernelPolySpecs]) (by xfree)
  have hFac : Γ.Has "brep_vk_step_pack_faces" brepVkStepPackFacesSpec :=
    hOwn.has (e := ⟨"brep_vk_step_pack_faces", [i64, i64, i64], [i64],
      brepVkStepPackFacesSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hGcd128 : Γ.Has "brep_vk_gcd_u128" brepVkGcdU128Spec :=
    hOwn.has (e := ⟨"brep_vk_gcd_u128", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkGcdU128Spec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hDiv128 : Γ.Has "brep_vk_div_u128_bounded" brepVkDivU128BoundedSpec :=
    hOwn.has (e := ⟨"brep_vk_div_u128_bounded", [i64, i64, i64, i64, i64], [i64],
      brepVkDivU128BoundedSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hDec4 : Γ.Has "brep_vk_decode_pbt_hom4" brepVkDecodePbtHom4Spec :=
    hOwn.has (e := ⟨"brep_vk_decode_pbt_hom4", [i64, i64, i64, i64, i64], [i64],
      brepVkDecodePbtHom4Spec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPbtColl : Γ.Has "brep_vk_pbt_collect_verts" brepVkPbtCollectVertsSpec :=
    hOwn.has (e := ⟨"brep_vk_pbt_collect_verts", [i64, i64, i64, i64], [i64],
      brepVkPbtCollectVertsSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPbtSplit : Γ.Has "brep_vk_pbt_split_edge" brepVkPbtSplitEdgeSpec :=
    hOwn.has (e := ⟨"brep_vk_pbt_split_edge", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkPbtSplitEdgeSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hRadCmp : Γ.Has "brep_vk_radial_cmp" brepVkRadialCmpSpec :=
    hOwn.has (e := ⟨"brep_vk_radial_cmp", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkRadialCmpSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPinch : Γ.Has "brep_vk_pair_pinch_edge" brepVkPairPinchEdgeSpec :=
    hOwn.has (e := ⟨"brep_vk_pair_pinch_edge", [i64, i64, i64, i64, i64], [i64],
      brepVkPairPinchEdgeSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  have hPairRad : Γ.Has "brep_vk_pair_twins_radial" brepVkPairTwinsRadialSpec :=
    hOwn.has (e := ⟨"brep_vk_pair_twins_radial", [i64, i64, i64, i64, i64], [i64],
      brepVkPairTwinsRadialSpec, false⟩) (by simp [brepVKernelPolySpecs]) (by xfree)
  simp only [TableImpl, brepVKernelPoly_fns, brepVKernelPolySpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_gcd_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_mul128_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_mul_u64_i64_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_hom_pt_eq_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_orient2d_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_proj_uv_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pair_twins_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_shell_hv_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_shell_surfs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_shell_fl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_shell_he_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_shell_wf_wp Γ hHv hSu hFl hHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_prof_copy_vs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_prof_fill_topo_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_from_profile_prod_wp Γ hProfCopy hProfFill hWf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_to_xform_in_wp Γ hWf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_xform_copy_vp_wp Γ hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_xform_copy_topo_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_from_xform_out_wp Γ hWf hXfVp hXfTopo⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_eberly_pick_dup_wp Γ hOri⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_find_eberly_bridge_wp Γ hOri hDup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_ear_prep_holes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_ear_bridge_all_wp Γ hBridge⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bridge_and_earclip_face_wp Γ hPrep hBridgeAll hOri⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_shell_signed_vol6_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_eval_inf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_eval_face_side_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_face_side_mask_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_pick_split_wp Γ hMask⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_build_nonconvex_wp Γ hPick hMask⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_check_planar_wp Γ hMask⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_bsp_verify_faces_wp Γ hInf hProj hEar hFs⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_shell_to_bsp_wp Γ hWf hChkPl hVol hNc hVf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_cramer_triple_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_check_pt_in_hspaces_wp Γ hMulU hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_reduce_cramer_vert_wp Γ hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_mat_collect_verts_wp Γ hCram hChkHs hRed hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_mat_sort_face_wp Γ hProj hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_materialize_hspaces_wp Γ hMulHi hPair hWf hMatColl hMatSort⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_step_pack_ve_wp Γ hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_step_pack_hl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_step_pack_faces_wp Γ hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pack_step_export_v2_wp Γ hWf hVe hHl hFac⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_decode_pbt_num_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_gcd_u128_wp Γ hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_div_u128_bounded_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_decode_pbt_hom4_wp Γ hGcd128 hDiv128⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pbt_collect_verts_wp Γ hDec4 hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pbt_split_edge_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_radial_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pair_pinch_edge_wp Γ hRadCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pair_twins_radial_wp Γ hPinch⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_vk_pbt_polys_to_shell_wp Γ hEq hPairRad hWf hDec4 hPbtColl hPbtSplit⟩,
    trivial⟩

public theorem brepVKernelPolyMod_checkAcyclic : brepVKernelPolyMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelPoly_allFns_wf : AllFns Fn.Wf brepVKernelPolyMod.fns := by
  simp only [AllFns, brepVKernelPolyMod, brepVKernelPoly_fns]
  exact ⟨brep_vk_gcd_u64_wf, brep_vk_umul64_hi_wf, brep_vk_mul128_hi_wf,
    brep_vk_mul_u64_i64_hi_wf, brep_vk_hom_pt_eq_wf, brep_vk_orient2d_wf, brep_vk_proj_uv_wf,
    brep_vk_pair_twins_wf, brep_vk_check_shell_hv_wf, brep_vk_check_shell_surfs_wf,
    brep_vk_check_shell_fl_wf, brep_vk_check_shell_he_wf, brep_vk_check_shell_wf_wf,
    brep_vk_prof_copy_vs_wf, brep_vk_prof_fill_topo_wf, brep_vk_from_profile_prod_wf,
    brep_vk_to_xform_in_wf, brep_vk_xform_copy_vp_wf, brep_vk_xform_copy_topo_wf,
    brep_vk_from_xform_out_wf, brep_vk_eberly_pick_dup_wf, brep_vk_find_eberly_bridge_wf,
    brep_vk_ear_prep_holes_wf, brep_vk_ear_bridge_all_wf, brep_vk_bridge_and_earclip_face_wf,
    brep_vk_shell_signed_vol6_wf, brep_vk_bsp_eval_inf_wf, brep_vk_bsp_eval_face_side_wf,
    brep_vk_face_side_mask_wf, brep_vk_bsp_pick_split_wf, brep_vk_bsp_build_nonconvex_wf,
    brep_vk_bsp_check_planar_wf, brep_vk_bsp_verify_faces_wf, brep_vk_shell_to_bsp_wf,
    brep_vk_cramer_triple_wf, brep_vk_check_pt_in_hspaces_wf, brep_vk_reduce_cramer_vert_wf,
    brep_vk_mat_collect_verts_wf, brep_vk_mat_sort_face_wf, brep_vk_materialize_hspaces_wf,
    brep_vk_step_pack_ve_wf, brep_vk_step_pack_hl_wf, brep_vk_step_pack_faces_wf,
    brep_vk_pack_step_export_v2_wf, brep_vk_decode_pbt_num_wf, brep_vk_gcd_u128_wf,
    brep_vk_div_u128_bounded_wf, brep_vk_decode_pbt_hom4_wf, brep_vk_pbt_collect_verts_wf,
    brep_vk_pbt_split_edge_wf, brep_vk_radial_cmp_wf, brep_vk_pair_pinch_edge_wf,
    brep_vk_pair_twins_radial_wf, brep_vk_pbt_polys_to_shell_wf, trivial⟩

public theorem brepVKernelPolySpecs_sigs :
    brepVKernelPolySpecs.map SpecEntry.sig = brepVKernelPolyMod.fns.map Fn.sig := by
  rfl

public theorem brepVKernelPolyMod_ok :
    ModuleOk brepVKernelPolyEnv brepVKernelPolyMod :=
  ModuleOk.ofCanonicalSigs brepVKernelPolyMod_checkAcyclic brepVKernelPoly_allFns_wf
    brepVKernelPolySpecs_sigs fun Γ hSat => brepVKernelPolySegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepVKernelPolyUnit : QbeUnit :=
  ⟨brepVKernelPolyMod, brepVKernelPolyEnv, brepVKernelPolyMod_ok⟩

#assert_std3 brepVKernelPolyEnv
#assert_std3 brepVKernelPolySegCert
#assert_std3 brepVKernelPolyMod_checkAcyclic
#assert_std3 brepVKernelPoly_allFns_wf
#assert_std3 brepVKernelPolySpecs_sigs
#assert_std3 brepVKernelPolyMod_ok
#assert_std3 brepVKernelPolyUnit

end LeanQbe.T.Examples.BRep.Proofs
