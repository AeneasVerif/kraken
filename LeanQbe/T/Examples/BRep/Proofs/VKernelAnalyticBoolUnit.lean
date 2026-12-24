/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage V4a `NativeBRepVKernelAnalyticBool`
  (`BRep/Proofs/VKernelAnalyticBoolUnit.lean`)

Packages all `26` pure-GPR dual-arch (`Amd64` + `Arm64`) verified total 3D curved analytic Boolean
engine functions from `BRep/Src/VKernelAnalyticBool.lean` into:
* `brepVKernelAnalyticBoolMod_ok : ModuleOk brepVKernelAnalyticBoolEnv brepVKernelAnalyticBoolMod`
  (`26` functions: `18` exported + `8` internal helpers, `0` externs, `0` exits, `0` rodata,
  acyclic, `<= std3`, `0 sorry`)
* `brepVKernelAnalyticBoolUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelAnalyticBoolEnv : Env :=
  Env.ofTable vkabSpecs

public theorem brepVKernelAnalyticBoolMod_checkAcyclic :
    brepVKernelAnalyticBoolMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelAnalyticBool_allFns_wf :
    AllFns Fn.Wf brepVKernelAnalyticBoolMod.fns := by
  simp only [AllFns, brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  exact ⟨
    brep_vkab_umul64_hi_wf, brep_vkab_mul128_hi_wf, brep_vkab_mul_u64_i64_hi_wf,
    brep_vkab_cmp_mul128_wf, brep_vkab_i128_add_mul64_wf, brep_vkab_check_surf_wf,
    brep_vkab_eval_surf_sign_wf, brep_vkab_eval_surf_grad_wf,
    brep_vkab_classify_point_csg_wf, brep_vkab_ray_classify_point_wf,
    brep_vkab_check_trim_dcel2d_wf, brep_vkab_detect_escalation_wf,
    brep_vkab_jet8_lt_wf, brep_vkab_jet8_valid_wf, brep_vkab_sort_jet8_sectors_wf,
    brep_vkab_fast_build_cells_and_walls_wf, brep_vkab_decompose_branch_pinches_wf,
    brep_vkab_cad_escalate_regularize_wf, brep_vkab_check_vertex_stars_wf,
    brep_vkab_emit_toponames_wf, brep_vkab_check_shell_he_loops_wf,
    brep_vkab_check_shell_loops_wf, brep_vkab_check_shell_watertight_wf,
    brep_vkab_pack_step_v3_geom_wf, brep_vkab_pack_step_v3_desc_wf,
    brep_vkab_run_analytic_bool_wf, trivial⟩

public theorem brepVKernelAnalyticBoolSpecs_sigs :
    vkabSpecs.map SpecEntry.sig = brepVKernelAnalyticBoolMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `26`-function `ModuleOk` for Stage V4a `NativeBRepVKernelAnalyticBool`
(`<= std3`, `0 sorry`). -/
public theorem brepVKernelAnalyticBoolMod_ok :
    ModuleOk brepVKernelAnalyticBoolEnv brepVKernelAnalyticBoolMod :=
  ModuleOk.ofCanonicalSigs brepVKernelAnalyticBoolMod_checkAcyclic
    brepVKernelAnalyticBool_allFns_wf brepVKernelAnalyticBoolSpecs_sigs
    fun Γ hSat => brepVKernelAnalyticBoolSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelAnalyticBoolUnit : QbeUnit :=
  ⟨brepVKernelAnalyticBoolMod, brepVKernelAnalyticBoolEnv, brepVKernelAnalyticBoolMod_ok⟩

#assert_std3 brepVKernelAnalyticBoolEnv
#assert_std3 brepVKernelAnalyticBoolMod_checkAcyclic
#assert_std3 brepVKernelAnalyticBool_allFns_wf
#assert_std3 brepVKernelAnalyticBoolSpecs_sigs
#assert_std3 brepVKernelAnalyticBoolMod_ok
#assert_std3 brepVKernelAnalyticBoolUnit

end LeanQbe.T.Examples.BRep.Proofs
