/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneTopWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Verified ISO 10303-21 STEP Importer
  (`BRep/Proofs/StepImportUnit.lean`)

Packages all `35` pure-GPR dual-arch (`Amd64` + `Arm64`) ISO 10303-21 STEP parser & scene
importer functions (`7` public exports, `0` externs, `0` exits, `0` rodata, `0` relocations)
from `BRep/Src/StepImport.lean` into:
* `brepStepImportMod_ok : ModuleOk brepStepImportEnv brepStepImportMod`
  (`35` functions, acyclic, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
* `brepStepImportUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepStepImportEnv : Env :=
  Env.ofTable brepStepImportSpecs

public theorem brepStepImportMod_checkAcyclic : brepStepImportMod.checkAcyclic = true := by
  decide +kernel

public theorem brepStepImport_allFns_wf : AllFns Fn.Wf brepStepImportMod.fns := by
  simp only [AllFns, brepStepImportMod, brepStepImport_fns]
  exact ⟨
    brep_stepimp_skip_ws_wf, brep_stepimp_skip_str_wf, brep_stepimp_skip_parens_wf,
    brep_stepimp_match_chunk_wf, brep_stepimp_u64_end_wf, brep_stepimp_u64_val_wf,
    brep_stepimp_scan_exp_wf, brep_stepimp_scale_s6_wf, brep_stepimp_parse_fixed_s6_into_wf,
    brep_stepimp_parse_fixed_s6_wf, brep_stepimp_pack_kw_wf, brep_stepimp_kw_end_wf,
    brep_stepimp_classify_geom_kw_wf, brep_stepimp_classify_kw_wf,
    brep_stepimp_classify_complex_wf, brep_stepimp_check_framing_wf,
    brep_stepimp_find_entity_wf, brep_stepimp_insert_ent_wf, brep_stepimp_index_entities_wf,
    brep_stepimp_skip_open_name_wf, brep_stepimp_parse_ref_wf, brep_stepimp_parse_bool_wf,
    brep_stepimp_find_complex_bspline_wf, brep_stepimp_parse_point3_wf,
    brep_stepimp_parse_ax2_wf, brep_stepimp_parse_surface_wf,
    brep_stepimp_parse_edge_geom_wf, brep_stepimp_parse_edge_curve_wf,
    brep_stepimp_extract_loop_edges_wf, brep_stepimp_extract_face_wf,
    brep_stepimp_extract_shell_wf, brep_stepimp_extract_vert_wf,
    brep_stepimp_extract_solid_wf, brep_stepimp_extract_xform_wf,
    brep_stepimp_extract_scene_wf, trivial⟩

public theorem brepStepImportSpecs_sigs :
    brepStepImportSpecs.map SpecEntry.sig = brepStepImportMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `35`-function `ModuleOk` for the verified pure-GPR ISO 10303-21
STEP parser & scene importer (`<= std3`, `0 sorry`). -/
public theorem brepStepImportMod_ok :
    ModuleOk brepStepImportEnv brepStepImportMod :=
  ModuleOk.ofCanonicalSigs brepStepImportMod_checkAcyclic brepStepImport_allFns_wf
    brepStepImportSpecs_sigs fun Γ hSat => brepStepImportSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepStepImportUnit : QbeUnit :=
  ⟨brepStepImportMod, brepStepImportEnv, brepStepImportMod_ok⟩

#assert_std3 brepStepImportMod_checkAcyclic
#assert_std3 brepStepImport_allFns_wf
#assert_std3 brepStepImportSpecs_sigs
#assert_std3 brepStepImportMod_ok
#assert_std3 brepStepImportUnit

end LeanQbe.T.Examples.BRep.Proofs
