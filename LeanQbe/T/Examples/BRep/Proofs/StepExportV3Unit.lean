/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Wp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage V4b `NativeBRepStepExportV3`
  (`BRep/Proofs/StepExportV3Unit.lean`)

Packages all `33` pure-GPR dual-arch (`Amd64` + `Arm64`) canonical AP214 Ed.3 / AP242 STEP
Exporter v3 functions from `BRep/Src/StepExportV3.lean` into:
* `brepStepExportV3Mod_ok : ModuleOk brepStepExportV3Env brepStepExportV3Mod`
  (`33` functions, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`)
* `brepStepExportV3Unit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepStepExportV3Env : Env :=
  Env.ofTable brepStepExportV3Specs

public theorem brepStepExportV3Mod_checkAcyclic :
    brepStepExportV3Mod.checkAcyclic = true := by
  decide +kernel

public theorem brepStepExportV3_allFns_wf : AllFns Fn.Wf brepStepExportV3Mod.fns := by
  simp only [AllFns, brepStepExportV3Mod, brepStepExportV3_fns]
  exact ⟨
    brep_stepv3_put_chunk_wf, brep_stepv3_put_str16_wf, brep_stepv3_dec_len_wf,
    brep_stepv3_put_u64_wf, brep_stepv3_put_u64_zpad_wf, brep_stepv3_put_u64_fixed_wf,
    brep_stepv3_put_fixed_wf, brep_stepv3_put_ref_wf, brep_stepv3_put_bool_wf,
    brep_stepv3_put_vec3_wf, brep_stepv3_emit_ax2_wf, brep_stepv3_emit_roots_a_wf,
    brep_stepv3_emit_roots_b_wf, brep_stepv3_emit_header_wf,
    brep_stepv3_check_ax2_wf, brep_stepv3_validate_bspline_wf,
    brep_stepv3_validate_counts_verts_wf, brep_stepv3_validate_edges_pcurves_wf,
    brep_stepv3_validate_faces_wf, brep_stepv3_validate_shells_solids_wf,
    brep_stepv3_validate_loops_wf, brep_stepv3_validate_twins_wf,
    brep_stepv3_emit_verts_pts_wf, brep_stepv3_emit_pcurves_wf,
    brep_stepv3_emit_edge_bspline_wf, brep_stepv3_emit_edge_rat_bspline_wf,
    brep_stepv3_emit_edge_one_wf, brep_stepv3_emit_edges_hes_loops_wf,
    brep_stepv3_emit_face_surf_wf, brep_stepv3_emit_face_one_wf,
    brep_stepv3_emit_faces_shells_wf, brep_stepv3_emit_solids_absr_wf,
    brep_stepv3_export_wf, trivial⟩

public theorem brepStepExportV3Specs_sigs :
    brepStepExportV3Specs.map SpecEntry.sig = brepStepExportV3Mod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `33`-function `ModuleOk` for Stage V4b `NativeBRepStepExportV3`
(`<= std3`, `0 sorry`). -/
public theorem brepStepExportV3Mod_ok :
    ModuleOk brepStepExportV3Env brepStepExportV3Mod :=
  ModuleOk.ofCanonicalSigs brepStepExportV3Mod_checkAcyclic brepStepExportV3_allFns_wf
    brepStepExportV3Specs_sigs fun Γ hSat => brepStepExportV3SegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepStepExportV3Unit : QbeUnit :=
  ⟨brepStepExportV3Mod, brepStepExportV3Env, brepStepExportV3Mod_ok⟩

#assert_std3 brepStepExportV3Env
#assert_std3 brepStepExportV3Mod_checkAcyclic
#assert_std3 brepStepExportV3_allFns_wf
#assert_std3 brepStepExportV3Specs_sigs
#assert_std3 brepStepExportV3Mod_ok
#assert_std3 brepStepExportV3Unit

end LeanQbe.T.Examples.BRep.Proofs
