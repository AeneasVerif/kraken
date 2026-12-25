/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCsgWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DProjWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCollectSortWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DBaseWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DLiftOneWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAdjRegWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DRegWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DPinchWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DRingsWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DStarsWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DPipelineWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DGlueWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DContWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DPromoteBspWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DPromoteWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DLoopWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DLoopCheckWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCollectYWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousFiberWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCollectZWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousZStackWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousPipelineWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `SegCert`, `ModuleOk`, & `QbeUnit` for `NativeBRepVKernelCad3D`
  (`BRep/Proofs/VKernelCad3DUnit.lean`)

Packages all `37` pure-GPR dual-arch (`Amd64` + `Arm64`) verified constructive 3D Collins CAD
constructor & Gap-4a host-glue replacement functions from `BRep/Src/VKernelCad3D.lean`
(`22` public `[EXPORT]` APIs + `15` internal helpers, `0` externs, `0` exits, `0` rodata,
acyclic, `<= std3`, `0 sorry`, `100%` `#assert_std3`):
* `brepVKernelCad3DSegCert : SegCert [] brepVKernelCad3D_fns vkCad3dSpecs`
* `brepVKernelCad3DMod_ok : ModuleOk brepVKernelCad3DEnv brepVKernelCad3DMod`
* `brepVKernelCad3DUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec

private theorem has_of_own_vkCad3d {Γ : Env} (hOwn : Env.Sat Γ vkCad3dSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ vkCad3dSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `37`-function `SegCert` for `NativeBRepVKernelCad3D`
(`22` exported + `15` internal helpers, `0` externs/exits/rodata, `<= std3`, `0 sorry`). -/
public theorem brepVKernelCad3DSegCert :
    SegCert [] brepVKernelCad3D_fns vkCad3dSpecs := by
  intro Γ _ hOwn
  have hUmul : Γ.Has "brep_vkcad3d_umul64_hi" vkCad3dUmul64HiSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hMulHi : Γ.Has "brep_vkcad3d_mul128_hi" vkCad3dMul128HiSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hCmp : Γ.Has "brep_vkcad3d_cmp_mul128" vkCad3dCmpMul128Spec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hChk : Γ.Has "brep_vkcad3d_check_surf" vkCad3dCheckSurfSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hEval : Γ.Has "brep_vkcad3d_eval_surf_sign_q" vkCad3dEvalSurfSignQSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hCls : Γ.Has "brep_vkcad3d_classify_csg_q" vkCad3dClassifyCsgQSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hProj : Γ.Has "brep_vkcad3d_project_z_pair" vkCad3dProjectZPairSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hCol : Γ.Has "brep_vkcad3d_collect_x_events" vkCad3dCollectXEventsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hSrt : Γ.Has "brep_vkcad3d_sort_dedup_events" vkCad3dSortDedupEventsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hBas : Γ.Has "brep_vkcad3d_build_base_2d" vkCad3dBuildBase2DSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hLif : Γ.Has "brep_vkcad3d_lift_one_stack" vkCad3dLiftOneStackSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hValAdj : Γ.Has "brep_vkcad3d_validate_adjs_sheets" vkCad3dValidateAdjsSheetsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hAdj : Γ.Has "brep_vkcad3d_build_adjs_and_sheets" vkCad3dBuildAdjsAndSheetsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hReg : Γ.Has "brep_vkcad3d_regularize_and_extract" vkCad3dRegularizeAndExtractSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hJet : Γ.Has "brep_vkcad3d_jet_lt" vkCad3dJetLtSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hRings : Γ.Has "brep_vkcad3d_check_branch_rings" vkCad3dCheckBranchRingsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hStars : Γ.Has "brep_vkcad3d_check_vert_stars" vkCad3dCheckVertStarsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hPin : Γ.Has "brep_vkcad3d_verify_pinch_and_stars" vkCad3dVerifyPinchAndStarsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hPtIn : Γ.Has "brep_vkcad3d_pt_in_convex_prim" vkCad3dPtInConvexPrimSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hCoords : Γ.Has "brep_vkcad3d_check_prim_coords" vkCad3dCheckPrimCoordsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hBnds : Γ.Has "brep_vkcad3d_check_prim_bounds" vkCad3dCheckPrimBoundsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hPush : Γ.Has "brep_vkcad3d_pbt_push_i64" vkCad3dPbtPushI64Spec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hNodes : Γ.Has "brep_vkcad3d_promote_bsp_nodes" vkCad3dPromoteBspNodesSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hLoop : Γ.Has "brep_vkcad3d_promote_loop_verts" vkCad3dPromoteLoopVertsSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hPair : Γ.Has "brep_vkcad3d_seg2d_pair_ok" vkCad3dSeg2dPairOkSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hSortI64 : Γ.Has "brep_vkcad3d_sort_dedup_i64" vkCad3dSortDedupI64Spec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hColY : Γ.Has "brep_vkcad3d_collect_fiber_y" vkCad3dCollectFiberYSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hFibAuto : Γ.Has "brep_vkcad3d_build_autonomous_fibers" vkCad3dBuildAutonomousFibersSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hColZ : Γ.Has "brep_vkcad3d_collect_cell_z" vkCad3dCollectCellZSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  have hZStackAuto : Γ.Has "brep_vkcad3d_solve_z_stack_autonomous" vkCad3dSolveZStackAutoSpec :=
    has_of_own_vkCad3d hOwn (by simp [vkCad3dSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepVKernelCad3D_fns, vkCad3dSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_mul128_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_cmp_mul128_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_eval_surf_sign_q_wp Γ hChk hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_classify_csg_q_wp Γ hEval⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_project_z_pair_wp Γ hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_collect_x_events_wp Γ hProj⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_sort_dedup_events_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_build_base_2d_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_lift_one_stack_wp Γ hCls⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_validate_adjs_sheets_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_build_adjs_and_sheets_wp Γ hValAdj⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_regularize_and_extract_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_jet_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_branch_rings_wp Γ hJet⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_vert_stars_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_verify_pinch_and_stars_wp Γ hRings hStars⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_build_and_regularize_wp Γ hCol hSrt hBas hLif hAdj hReg hPin⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_pt_in_convex_prim_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_prim_coords_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_prim_bounds_wp Γ hCoords⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_convex_containment_wp Γ hPtIn hBnds⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_pbt_push_i64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_promote_bsp_nodes_wp Γ hPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_promote_loop_verts_wp Γ hPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_promote_poly_to_pbt_wp Γ hPush hNodes hLoop⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_seg2d_pair_ok_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_check_2d_loop_simple_wp Γ hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_isqrt64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_floor_div_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_sort_dedup_i64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_collect_fiber_y_wp Γ hSqrt hFdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_build_autonomous_fibers_wp Γ hFdiv hSortI64 hColY⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_collect_cell_z_wp Γ hSqrt hFdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkCad3d_solve_z_stack_autonomous_wp Γ hColZ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      vkCad3d_build_autonomous_wp Γ hCol hSrt hFibAuto hBas hZStackAuto hLif hAdj hReg hPin⟩,
    trivial⟩

@[expose] public def brepVKernelCad3DEnv : Env :=
  Env.ofTable vkCad3dSpecs

public theorem brepVKernelCad3DMod_checkAcyclic :
    brepVKernelCad3DMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelCad3D_allFns_wf :
    AllFns Fn.Wf brepVKernelCad3DMod.fns := by
  simp only [AllFns, brepVKernelCad3DMod, brepVKernelCad3D_fns]
  exact ⟨
    brep_vkcad3d_umul64_hi_wf, brep_vkcad3d_mul128_hi_wf, brep_vkcad3d_cmp_mul128_wf,
    brep_vkcad3d_check_surf_wf, brep_vkcad3d_eval_surf_sign_q_wf,
    brep_vkcad3d_classify_csg_q_wf, brep_vkcad3d_project_z_pair_wf,
    brep_vkcad3d_collect_x_events_wf, brep_vkcad3d_sort_dedup_events_wf,
    brep_vkcad3d_build_base_2d_wf, brep_vkcad3d_lift_one_stack_wf,
    brep_vkcad3d_validate_adjs_sheets_wf, brep_vkcad3d_build_adjs_and_sheets_wf,
    brep_vkcad3d_regularize_and_extract_wf, brep_vkcad3d_jet_lt_wf,
    brep_vkcad3d_check_branch_rings_wf, brep_vkcad3d_check_vert_stars_wf,
    brep_vkcad3d_verify_pinch_and_stars_wf, brep_vkcad3d_build_and_regularize_wf,
    brep_vkcad3d_pt_in_convex_prim_wf, brep_vkcad3d_check_prim_coords_wf,
    brep_vkcad3d_check_prim_bounds_wf, brep_vkcad3d_check_convex_containment_wf,
    brep_vkcad3d_pbt_push_i64_wf, brep_vkcad3d_promote_bsp_nodes_wf,
    brep_vkcad3d_promote_loop_verts_wf, brep_vkcad3d_promote_poly_to_pbt_wf,
    brep_vkcad3d_seg2d_pair_ok_wf, brep_vkcad3d_check_2d_loop_simple_wf,
    brep_vkcad3d_isqrt64_wf, brep_vkcad3d_floor_div_wf, brep_vkcad3d_sort_dedup_i64_wf,
    brep_vkcad3d_collect_fiber_y_wf, brep_vkcad3d_build_autonomous_fibers_wf,
    brep_vkcad3d_collect_cell_z_wf, brep_vkcad3d_solve_z_stack_autonomous_wf,
    brep_vkcad3d_build_autonomous_wf, trivial⟩

public theorem brepVKernelCad3DSpecs_sigs :
    vkCad3dSpecs.map SpecEntry.sig = brepVKernelCad3DMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `37`-function `ModuleOk` for `NativeBRepVKernelCad3D`
(`<= std3`, `0 sorry`). -/
public theorem brepVKernelCad3DMod_ok :
    ModuleOk brepVKernelCad3DEnv brepVKernelCad3DMod :=
  ModuleOk.ofCanonicalSigs brepVKernelCad3DMod_checkAcyclic
    brepVKernelCad3D_allFns_wf brepVKernelCad3DSpecs_sigs
    fun Γ hSat => brepVKernelCad3DSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelCad3DUnit : QbeUnit :=
  ⟨brepVKernelCad3DMod, brepVKernelCad3DEnv, brepVKernelCad3DMod_ok⟩

#assert_std3 brepVKernelCad3DSegCert
#assert_std3 brepVKernelCad3DEnv
#assert_std3 brepVKernelCad3DMod_checkAcyclic
#assert_std3 brepVKernelCad3D_allFns_wf
#assert_std3 brepVKernelCad3DSpecs_sigs
#assert_std3 brepVKernelCad3DMod_ok
#assert_std3 brepVKernelCad3DUnit

end LeanQbe.T.Examples.BRep.Proofs
