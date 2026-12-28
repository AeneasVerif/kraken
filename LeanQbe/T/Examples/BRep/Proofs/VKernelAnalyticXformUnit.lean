/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellMirrorWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellMainWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteCsgMainWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteShellWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteShellMainWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `SegCert`, `ModuleOk`, & `QbeUnit` for `NativeBRepVKernelAnalyticXform`
  (`BRep/Proofs/VKernelAnalyticXformUnit.lean`)

Packages all `40` pure-GPR dual-arch (`Amd64` + `Arm64`) verified total-correctness analytic
rigid/mirror transform and polyhedral-to-analytic promotion functions from
`BRep/Src/VKernelAnalyticXform.lean` (`6` exported + `34` internal helpers, `0` externs, `0` exits,
`0` rodata, acyclic, `<= std3`, `0 sorry`, 100% Tier-1 total-correctness `rc = 1#64 ↔ ...`):
* `brepVKernelAnalyticXformSegCert : SegCert [] brepVKernelAnalyticXform_fns vkaxSpecs`
* `brepVKernelAnalyticXformMod_ok : ModuleOk brepVKernelAnalyticXformEnv
  brepVKernelAnalyticXformMod`
* `brepVKernelAnalyticXformUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec

private theorem has_of_own_vkax {Γ : Env} (hOwn : Env.Sat Γ vkaxSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ vkaxSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `40`-function `SegCert` for `NativeBRepVKernelAnalyticXform`
(`6` exported + `34` internal helpers, `0` externs/exits/rodata, `<= std3`, `0 sorry`). -/
public theorem brepVKernelAnalyticXformSegCert :
    SegCert [] brepVKernelAnalyticXform_fns vkaxSpecs := by
  intro Γ _ hOwn
  have h1 : Γ.Has "brep_vkax_gcd_u64" vkaxGcdU64Spec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h2 : Γ.Has "brep_vkax_gcd_abs" vkaxGcdAbsSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h3 : Γ.Has "brep_vkax_isqrt_u64" vkaxIsqrtU64Spec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h4 : Γ.Has "brep_vkax_mat_det_sign" vkaxMatDetSignSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h6 : Γ.Has "brep_vkax_check_surf" vkaxCheckSurfSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h7 : Γ.Has "brep_vkax_sdiv_pos" vkaxSDivPosSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h8 : Γ.Has "brep_vkax_xform_step_pt" vkaxXformStepPtSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h9 : Γ.Has "brep_vkax_xform_dir3" vkaxXformDir3Spec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h9a : Γ.Has "brep_vkax_mat_mul_axis" vkaxMatMulAxisSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h9b : Γ.Has "brep_vkax_xform_surf_frame" vkaxXformSurfFrameSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h10 : Γ.Has "brep_vkax_xform_surf" vkaxXformSurfSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h11b : Γ.Has "brep_vkax_pcurve_pt_kind" vkaxPcurvePtKindSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h11c : Γ.Has "brep_vkax_mirror_he_idx" vkaxMirrorHeIdxSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h12a : Γ.Has "brep_vkax_xform_shell_geom1" vkaxXformShellGeom1Spec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h12b0 : Γ.Has "brep_vkax_xform_edge_frame" vkaxXformEdgeFrameSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h12b : Γ.Has "brep_vkax_xform_shell_edges" vkaxXformShellEdgesSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h12 : Γ.Has "brep_vkax_xform_shell_geom" vkaxXformShellGeomSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h13a : Γ.Has "brep_vkax_xform_shell_hes" vkaxXformShellHesSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h13b : Γ.Has "brep_vkax_xform_shell_tail" vkaxXformShellTailSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h13c : Γ.Has "brep_vkax_check_shell_in_bufs" vkaxCheckShellInBufsSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h13d : Γ.Has "brep_vkax_check_shell_out_bufs" vkaxCheckShellOutBufsSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h14 : Γ.Has "brep_vkax_build_plane_frame" vkaxBuildPlaneFrameSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h15 : Γ.Has "brep_vkax_find_orig_axis" vkaxFindOrigAxisSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h16 : Γ.Has "brep_vkax_find_plane_orig" vkaxFindPlaneOrigSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h17a : Γ.Has "brep_vkax_promote_csg_check_bsp" vkaxPromoteCsgCheckBspSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h17b0 : Γ.Has "brep_vkax_store_csg_node" vkaxStoreCsgNodeSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h17b : Γ.Has "brep_vkax_promote_csg_init" vkaxPromoteCsgInitSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h17c : Γ.Has "brep_vkax_promote_csg_leaf5" vkaxPromoteCsgLeaf5Spec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h18a : Γ.Has "brep_vkax_promote_check_hes" vkaxPromoteCheckHesSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h18b : Γ.Has "brep_vkax_promote_emit_hes" vkaxPromoteEmitHesSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h18c : Γ.Has "brep_vkax_store_line_edge" vkaxStoreLineEdgeSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h18 : Γ.Has "brep_vkax_promote_poly_edges" vkaxPromotePolyEdgesSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h19a : Γ.Has "brep_vkax_promote_shell_topo" vkaxPromoteShellTopoSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h19b : Γ.Has "brep_vkax_promote_shell_epilogue" vkaxPromoteShellEpilogueSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  have h19c : Γ.Has "brep_vkax_promote_shell_vs" vkaxPromoteShellVsSpec :=
    has_of_own_vkax hOwn (by simp [vkaxSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepVKernelAnalyticXform_fns, vkaxSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkax_gcd_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_gcd_abs_wp Γ h1⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_isqrt_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_mat_det_sign_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_check_rigid_mat_wp Γ h4⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_sdiv_pos_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_step_pt_wp Γ h7⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_dir3_wp Γ h2 h7⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_mat_mul_axis_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_surf_frame_wp Γ h9a h2 h7⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_surf_wp Γ h4 h6 h7 h9b⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_csg_wp Γ h4 h10 h7⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_pcurve_pt_kind_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_mirror_he_idx_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_geom1_wp Γ h8 h10⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_edge_frame_wp Γ h8 h9⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_edges_wp Γ h11c h12b0⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_geom_wp Γ h12a h11b h12b⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_hes_wp Γ h11c⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_tail_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_check_shell_in_bufs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_check_shell_out_bufs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_xform_shell_wp Γ h4 h13c h13d h12 h13a h13b⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_build_plane_frame_wp Γ h2 h7 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_find_orig_axis_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_find_plane_orig_wp Γ h15⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_csg_check_bsp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_store_csg_node_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_csg_init_wp Γ h17b0⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_csg_leaf5_wp Γ h17b0⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_poly_to_csg_wp Γ h17a h17b h17c h14 h16 h17b0⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_check_hes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_emit_hes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_store_line_edge_wp Γ h2 h7⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_poly_edges_wp Γ h18a h18c h18b⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_shell_topo_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_shell_epilogue_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_shell_vs_wp Γ h14 h15⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkax_promote_poly_shell_wp Γ h19c h18 h19a h19b⟩,
    trivial⟩

@[expose] public def brepVKernelAnalyticXformEnv : Env :=
  Env.ofTable vkaxSpecs

public theorem brepVKernelAnalyticXformMod_checkAcyclic :
    brepVKernelAnalyticXformMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelAnalyticXform_allFns_wf :
    AllFns Fn.Wf brepVKernelAnalyticXformMod.fns := by
  simp only [AllFns, brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  exact ⟨
    brep_vkax_gcd_u64_wf, brep_vkax_gcd_abs_wf, brep_vkax_isqrt_u64_wf,
    brep_vkax_mat_det_sign_wf, brep_vkax_check_rigid_mat_wf, brep_vkax_check_surf_wf,
    brep_vkax_sdiv_pos_wf, brep_vkax_xform_step_pt_wf, brep_vkax_xform_dir3_wf,
    brep_vkax_mat_mul_axis_wf, brep_vkax_xform_surf_frame_wf,
    brep_vkax_xform_surf_wf, brep_vkax_xform_csg_wf,
    brep_vkax_pcurve_pt_kind_wf, brep_vkax_mirror_he_idx_wf,
    brep_vkax_xform_shell_geom1_wf, brep_vkax_xform_edge_frame_wf,
    brep_vkax_xform_shell_edges_wf, brep_vkax_xform_shell_geom_wf,
    brep_vkax_xform_shell_hes_wf, brep_vkax_xform_shell_tail_wf,
    brep_vkax_check_shell_in_bufs_wf, brep_vkax_check_shell_out_bufs_wf,
    brep_vkax_xform_shell_wf, brep_vkax_build_plane_frame_wf, brep_vkax_find_orig_axis_wf,
    brep_vkax_find_plane_orig_wf, brep_vkax_promote_csg_check_bsp_wf,
    brep_vkax_store_csg_node_wf, brep_vkax_promote_csg_init_wf,
    brep_vkax_promote_csg_leaf5_wf, brep_vkax_promote_poly_to_csg_wf,
    brep_vkax_promote_check_hes_wf, brep_vkax_promote_emit_hes_wf,
    brep_vkax_store_line_edge_wf, brep_vkax_promote_poly_edges_wf,
    brep_vkax_promote_shell_topo_wf, brep_vkax_promote_shell_epilogue_wf,
    brep_vkax_promote_shell_vs_wf, brep_vkax_promote_poly_shell_wf, trivial⟩

public theorem brepVKernelAnalyticXformSpecs_sigs :
    vkaxSpecs.map SpecEntry.sig = brepVKernelAnalyticXformMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `40`-function `ModuleOk` for Stage P2 `NativeBRepVKernelAnalyticXform`
(`<= std3`, `0 sorry`, 100% Tier-1 total-correctness). -/
public theorem brepVKernelAnalyticXformMod_ok :
    ModuleOk brepVKernelAnalyticXformEnv brepVKernelAnalyticXformMod :=
  ModuleOk.ofCanonicalSigs brepVKernelAnalyticXformMod_checkAcyclic
    brepVKernelAnalyticXform_allFns_wf brepVKernelAnalyticXformSpecs_sigs
    fun Γ hSat => brepVKernelAnalyticXformSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelAnalyticXformUnit : QbeUnit :=
  ⟨brepVKernelAnalyticXformMod, brepVKernelAnalyticXformEnv, brepVKernelAnalyticXformMod_ok⟩

#assert_std3 brepVKernelAnalyticXformSegCert
#assert_std3 brepVKernelAnalyticXformEnv
#assert_std3 brepVKernelAnalyticXformMod_checkAcyclic
#assert_std3 brepVKernelAnalyticXform_allFns_wf
#assert_std3 brepVKernelAnalyticXformSpecs_sigs
#assert_std3 brepVKernelAnalyticXformMod_ok
#assert_std3 brepVKernelAnalyticXformUnit

end LeanQbe.T.Examples.BRep.Proofs
