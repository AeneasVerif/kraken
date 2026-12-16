/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExport
public import LeanQbe.T.Examples.BRep.Spec.StepExport
import LeanQbe.T.Examples.BRep.Proofs.StepExportWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Verified STEP AP214 Ed.3 / AP242 Serializer
  (`BRep/Proofs/StepExportUnit.lean`)

Packages all `33` pure-GPR dual-arch (`Amd64` + `Arm64`) canonical `GeomVert`-ID STEP AP214 Ed.3
/ AP242 serializer functions from `BRep/Src/StepExport.lean` into:
* `brepStepExportMod_ok : ModuleOk brepStepExportEnv brepStepExportMod`
  (`33` functions, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`)
* `brepStepExportUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.StepExport
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepStepExportEnv : Env :=
  Env.ofTable brepStepExportSpecs

public theorem brepStepExportMod_checkAcyclic : brepStepExportMod.checkAcyclic = true := by
  decide +kernel

public theorem brepStepExport_allFns_wf : AllFns Fn.Wf brepStepExportMod.fns := by
  simp only [AllFns, brepStepExportMod, brepStepExport_fns]
  exact ⟨
    brep_step_put_chunk_wf, brep_step_put_str16_wf, brep_step_dec_len_wf,
    brep_step_put_u64_wf, brep_step_put_u64_zpad6_wf, brep_step_put_u64_fixed6_wf,
    brep_step_put_fixed6_wf, brep_step_put_ref_wf, brep_step_put_fixed6_sep_wf,
    brep_step_put_bool_wf, brep_step_emit_root_prod_wf, brep_step_emit_root_units_wf,
    brep_step_emit_root_origin_wf, brep_step_emit_header_wf, brep_step_emit_header_ap242_wf,
    brep_step_emit_footer_wf,
    brep_step_validate_verts_edges_wf, brep_step_validate_topo_wf, brep_step_validate_loops_wf,
    brep_step_emit_vert_one_wf, brep_step_emit_verts_wf, brep_step_emit_edge_one_wf,
    brep_step_emit_edges_wf, brep_step_emit_hes_wf, brep_step_emit_loop_one_wf,
    brep_step_emit_loops_wf, brep_step_emit_face_frame_wf, brep_step_emit_face_surf_wf,
    brep_step_emit_face_one_wf, brep_step_emit_faces_wf, brep_step_emit_shell_one_wf,
    brep_step_emit_shells_wf, brep_step_export_canonical_wf, trivial⟩

public theorem brepStepExportSpecs_sigs :
    brepStepExportSpecs.map SpecEntry.sig = brepStepExportMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `33`-function `ModuleOk` for the verified canonical `GeomVert`-ID
STEP AP214 Ed.3 / AP242 serializer (`<= std3`, `0 sorry`). -/
public theorem brepStepExportMod_ok :
    ModuleOk brepStepExportEnv brepStepExportMod :=
  ModuleOk.ofCanonicalSigs brepStepExportMod_checkAcyclic brepStepExport_allFns_wf
    brepStepExportSpecs_sigs fun Γ hSat => brepStepExportSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepStepExportUnit : QbeUnit :=
  ⟨brepStepExportMod, brepStepExportEnv, brepStepExportMod_ok⟩

#assert_std3 brepStepExportMod_checkAcyclic
#assert_std3 brepStepExport_allFns_wf
#assert_std3 brepStepExportSpecs_sigs
#assert_std3 brepStepExportMod_ok
#assert_std3 brepStepExportUnit

end LeanQbe.T.Examples.BRep.Proofs
