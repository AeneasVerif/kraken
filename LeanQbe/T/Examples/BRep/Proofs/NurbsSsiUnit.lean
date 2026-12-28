/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiArithValWp
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiValidatorsWp
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiCurveWp
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchRevolveWp
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPrunePairWp
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiKrawczykWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `SegCert`, `ModuleOk`, & `QbeUnit` for `NativeBRepNurbsSsi`
  (`BRep/Proofs/NurbsSsiUnit.lean`)

Packages all `37` pure-GPR dual-arch (`Amd64` + `Arm64`) verified total-correctness B-spline,
NURBS, subdivision, revolution, analytic/NURBS pruning, and Krawczyk ray-certification
functions from `BRep/Src/NurbsSsi.lean` (`7` exported + `30` internal helpers, `0` externs,
`0` exits, `0` floats, `0` rodata, acyclic, `<= std3`, `0 sorry`, 100% Tier-1 total-correctness):
* `brepNurbsSsiSegCert : SegCert [] brepNurbsSsi_fns nurbsSsiSpecs`
* `brepNurbsSsiMod_ok : ModuleOk brepNurbsSsiEnv brepNurbsSsiMod`
* `brepNurbsSsiUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem has_of_own_ns {Γ : Env} (hOwn : Env.Sat Γ nurbsSsiSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ nurbsSsiSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `37`-function `SegCert` for `NativeBRepNurbsSsi`. -/
public theorem brepNurbsSsiSegCert :
    SegCert [] brepNurbsSsi_fns nurbsSsiSpecs := by
  intro Γ _ hOwn
  have h1 : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h2 : Γ.Has "brep_nurbs_ceil_div" nurbsSsiCeilDivSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h3 : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h4 : Γ.Has "brep_nurbs_min_sq" nurbsSsiMinSqSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h5 : Γ.Has "brep_nurbs_max_sq" nurbsSsiMaxSqSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h6 : Γ.Has "brep_nurbs_check_curve" nurbsSsiCheckCurveSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h7 : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h8 : Γ.Has "brep_nurbs_check_frame" nurbsSsiCheckFrameSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h9 : Γ.Has "brep_nurbs_find_span" nurbsSsiFindSpanSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h10 : Γ.Has "brep_nurbs_eval_deg1" nurbsSsiEvalDeg1Spec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h11 : Γ.Has "brep_nurbs_eval_deg2" nurbsSsiEvalDeg2Spec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h12 : Γ.Has "brep_nurbs_deg3_q_comp" nurbsSsiDeg3QCompSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h13 : Γ.Has "brep_nurbs_eval_deg3" nurbsSsiEvalDeg3Spec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h15 : Γ.Has "brep_nurbs_insert_knots" nurbsSsiInsertKnotsSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h16 : Γ.Has "brep_nurbs_insert_ctrl" nurbsSsiInsertCtrlSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h18 : Γ.Has "brep_nurbs_patch_axis_bound" nurbsSsiPatchAxisBoundSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h19 : Γ.Has "brep_nurbs_patch_write_aabb" nurbsSsiPatchWriteAabbSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h20 : Γ.Has "brep_nurbs_subdiv_line" nurbsSsiSubdivLineSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h22 : Γ.Has "brep_nurbs_revolve_quad" nurbsSsiRevolveQuadSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h24 : Γ.Has "brep_nurbs_local_hl" nurbsSsiLocalHlSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h26 : Γ.Has "brep_nurbs_patch_tan_bound" nurbsSsiPatchTanBoundSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h27 : Γ.Has "brep_nurbs_patch_norm_bound" nurbsSsiPatchNormBoundSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h28 : Γ.Has "brep_nurbs_cones_transverse_axis" nurbsSsiConesTransverseAxisSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h30 : Γ.Has "brep_nurbs_bern_bound" nurbsSsiBernBoundSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h31 : Γ.Has "brep_nurbs_patch_val_iv" nurbsSsiPatchValIvSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h32 : Γ.Has "brep_nurbs_ray_f_iv" nurbsSsiRayFIvSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h33 : Γ.Has "brep_nurbs_krawczyk_m_entry" nurbsSsiKrawczykMEntrySpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h34 : Γ.Has "brep_nurbs_krawczyk_yf_entry" nurbsSsiKrawczykYfEntrySpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h35 : Γ.Has "brep_nurbs_ray_misses_aabb" nurbsSsiRayMissesAabbSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  have h36 : Γ.Has "brep_nurbs_check_ray_inputs" nurbsSsiCheckRayInputsSpec :=
    has_of_own_ns hOwn (by simp [nurbsSsiSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepNurbsSsi_fns, nurbsSsiSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_floor_div_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_ceil_div_wp Γ h1⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_iv_mul_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_min_sq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_max_sq_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_check_curve_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_check_patch_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_check_frame_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_find_span_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_eval_deg1_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_eval_deg2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_deg3_q_comp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_eval_deg3_wp Γ h12⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_eval_rat_curve_wp Γ h6 h9 h10 h11 h13⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_insert_knots_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_insert_ctrl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_knot_insert_curve_wp Γ h6 h9 h15 h16⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_axis_bound_wp Γ h1 h2⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_write_aabb_wp Γ h18⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_subdiv_line_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_subdivide_patch_uv_wp Γ h7 h20 h19⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_revolve_quad_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_revolve_curve_patch_wp Γ h8 h22⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_local_hl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_analytic_hull_prune_wp Γ h8 h7 h24 h1 h2 h4 h5⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_tan_bound_wp Γ h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_norm_bound_wp Γ h26 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_cones_transverse_axis_wp Γ h27 h1 h2 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_pair_prune_and_cone_wp Γ h7 h18 h28⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_bern_bound_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_patch_val_iv_wp Γ h30⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_ray_f_iv_wp Γ h1 h2 h31 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_krawczyk_m_entry_wp Γ h32 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_krawczyk_yf_entry_wp Γ h32 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_ray_misses_aabb_wp Γ h18⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_check_ray_inputs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nurbsSsi_ray_patch_krawczyk_cert_wp Γ h7 h36 h35 h1 h33 h34⟩,
    trivial⟩

@[expose] public def brepNurbsSsiEnv : Env :=
  Env.ofTable nurbsSsiSpecs

public theorem brepNurbsSsiMod_checkAcyclic :
    brepNurbsSsiMod.checkAcyclic = true := by
  decide +kernel

public theorem brepNurbsSsi_allFns_wf :
    AllFns Fn.Wf brepNurbsSsiMod.fns := by
  simp only [AllFns, brepNurbsSsiMod, brepNurbsSsi_fns]
  exact ⟨
    brep_nurbs_floor_div_wf, brep_nurbs_ceil_div_wf, brep_nurbs_iv_mul_wf,
    brep_nurbs_min_sq_wf, brep_nurbs_max_sq_wf, brep_nurbs_check_curve_wf,
    brep_nurbs_check_patch_wf, brep_nurbs_check_frame_wf, brep_nurbs_find_span_wf,
    brep_nurbs_eval_deg1_wf, brep_nurbs_eval_deg2_wf, brep_nurbs_deg3_q_comp_wf,
    brep_nurbs_eval_deg3_wf, brep_nurbs_eval_rat_curve_wf, brep_nurbs_insert_knots_wf,
    brep_nurbs_insert_ctrl_wf, brep_nurbs_knot_insert_curve_wf,
    brep_nurbs_patch_axis_bound_wf, brep_nurbs_patch_write_aabb_wf,
    brep_nurbs_subdiv_line_wf, brep_nurbs_subdivide_patch_uv_wf,
    brep_nurbs_revolve_quad_wf, brep_nurbs_revolve_curve_patch_wf,
    brep_nurbs_local_hl_wf, brep_nurbs_analytic_hull_prune_wf,
    brep_nurbs_patch_tan_bound_wf, brep_nurbs_patch_norm_bound_wf,
    brep_nurbs_cones_transverse_axis_wf, brep_nurbs_patch_pair_prune_and_cone_wf,
    brep_nurbs_bern_bound_wf, brep_nurbs_patch_val_iv_wf, brep_nurbs_ray_f_iv_wf,
    brep_nurbs_krawczyk_m_entry_wf, brep_nurbs_krawczyk_yf_entry_wf,
    brep_nurbs_ray_misses_aabb_wf, brep_nurbs_check_ray_inputs_wf,
    brep_nurbs_ray_patch_krawczyk_cert_wf, trivial⟩

public theorem brepNurbsSsiSpecs_sigs :
    nurbsSsiSpecs.map SpecEntry.sig = brepNurbsSsiMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `37`-function `ModuleOk` for `NativeBRepNurbsSsi`
(`<= std3`, `0 sorry`, 100% Tier-1 total-correctness). -/
public theorem brepNurbsSsiMod_ok :
    ModuleOk brepNurbsSsiEnv brepNurbsSsiMod :=
  ModuleOk.ofCanonicalSigs brepNurbsSsiMod_checkAcyclic
    brepNurbsSsi_allFns_wf brepNurbsSsiSpecs_sigs
    fun Γ hSat => brepNurbsSsiSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepNurbsSsiUnit : QbeUnit :=
  ⟨brepNurbsSsiMod, brepNurbsSsiEnv, brepNurbsSsiMod_ok⟩

#assert_std3 brepNurbsSsiSegCert
#assert_std3 brepNurbsSsiEnv
#assert_std3 brepNurbsSsiMod_checkAcyclic
#assert_std3 brepNurbsSsi_allFns_wf
#assert_std3 brepNurbsSsiSpecs_sigs
#assert_std3 brepNurbsSsiMod_ok
#assert_std3 brepNurbsSsiUnit

end LeanQbe.T.Examples.BRep.Proofs
