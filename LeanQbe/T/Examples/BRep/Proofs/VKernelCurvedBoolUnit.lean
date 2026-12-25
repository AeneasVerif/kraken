/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCurveWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCsgWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCellWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolStitchWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage P3a `NativeBRepVKernelCurvedBool`
  (`BRep/Proofs/VKernelCurvedBoolUnit.lean`)

Packages all `16` pure-GPR dual-arch (`Amd64` + `Arm64`) verified general face-level curved
analytic Boolean kernel functions from `BRep/Src/VKernelCurvedBool.lean` into:
* `brepVKernelCurvedBoolSegCert`: whole-module `Env.SegCert`
* `brepVKernelCurvedBoolMod_ok : ModuleOk brepVKernelCurvedBoolEnv brepVKernelCurvedBoolMod`
  (`16` functions: `9` exported + `7` internal helpers, `0` externs, `0` exits, `0` rodata,
  acyclic, `<= std3`, `0 sorry`)
* `brepVKernelCurvedBoolUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelCurvedBoolEnv : Env :=
  Env.ofTable vkcbSpecs

public theorem brepVKernelCurvedBoolMod_checkAcyclic :
    brepVKernelCurvedBoolMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelCurvedBool_allFns_wf :
    AllFns Fn.Wf brepVKernelCurvedBoolMod.fns := by
  simp only [AllFns, brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  exact ⟨
    brep_vkcb_umul64_hi_wf, brep_vkcb_mul128_hi_wf, brep_vkcb_cmp_mul128_wf,
    brep_vkcb_store_sub_mul128_wf, brep_vkcb_check_surf_wf, brep_vkcb_plane_quadric_conic_wf,
    brep_vkcb_eval_surf_val_q_wf, brep_vkcb_eval_surf_sign_q_wf, brep_vkcb_surf_tol_ok_q_wf,
    brep_vkcb_certify_curve_on_pair_wf, brep_vkcb_classify_csg_q_wf,
    brep_vkcb_lift_uv_and_classify_cells_wf, brep_vkcb_select_bool_faces_wf,
    brep_vkcb_check_stitch_hes_wf, brep_vkcb_bfs_expand_shell_wf,
    brep_vkcb_verify_curved_stitch_wf, trivial⟩

public theorem brepVKernelCurvedBoolSpecs_sigs :
    vkcbSpecs.map SpecEntry.sig = brepVKernelCurvedBoolMod.fns.map Fn.sig := by
  rfl

private theorem has_of_own_vkcb {Γ : Env} (hOwn : Env.Sat Γ vkcbSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ vkcbSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

public theorem brepVKernelCurvedBoolSegCert :
    SegCert [] brepVKernelCurvedBool_fns vkcbSpecs := by
  intro Γ _ hOwn
  have hUmul : Γ.Has "brep_vkcb_umul64_hi" vkcbUmul64HiSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hMulHi : Γ.Has "brep_vkcb_mul128_hi" vkcbMul128HiSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hCmp : Γ.Has "brep_vkcb_cmp_mul128" vkcbCmpMul128Spec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hEvalSign : Γ.Has "brep_vkcb_eval_surf_sign_q" vkcbEvalSurfSignQSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hTol : Γ.Has "brep_vkcb_surf_tol_ok_q" vkcbSurfTolOkQSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hCsg : Γ.Has "brep_vkcb_classify_csg_q" vkcbClassifyCsgQSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hChkSt : Γ.Has "brep_vkcb_check_stitch_hes" vkcbCheckStitchHesSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  have hBfs : Γ.Has "brep_vkcb_bfs_expand_shell" vkcbBfsExpandShellSpec :=
    has_of_own_vkcb hOwn (by simp [vkcbSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepVKernelCurvedBool_fns, vkcbSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkcb_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_mul128_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_cmp_mul128_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_store_sub_mul128_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_plane_quadric_conic_wp Γ hChk hSub hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_eval_surf_val_q_wp Γ hChk hSub hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_eval_surf_sign_q_wp Γ hChk hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_surf_tol_ok_q_wp Γ hUmul hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_certify_curve_on_pair_wp Γ hChk hTol⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_classify_csg_q_wp Γ hEvalSign⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_lift_uv_and_classify_cells_wp Γ hChk hCsg⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_select_bool_faces_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_check_stitch_hes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_bfs_expand_shell_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkcb_verify_curved_stitch_wp Γ hChkSt hBfs⟩,
    trivial⟩

/-- Unconditional closed `16`-function `ModuleOk` for Stage P3a `NativeBRepVKernelCurvedBool`
(`<= std3`, `0 sorry`). -/
public theorem brepVKernelCurvedBoolMod_ok :
    ModuleOk brepVKernelCurvedBoolEnv brepVKernelCurvedBoolMod :=
  ModuleOk.ofCanonicalSigs brepVKernelCurvedBoolMod_checkAcyclic
    brepVKernelCurvedBool_allFns_wf brepVKernelCurvedBoolSpecs_sigs
    fun Γ hSat => brepVKernelCurvedBoolSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelCurvedBoolUnit : QbeUnit :=
  ⟨brepVKernelCurvedBoolMod, brepVKernelCurvedBoolEnv, brepVKernelCurvedBoolMod_ok⟩

#assert_std3 brepVKernelCurvedBoolEnv
#assert_std3 brepVKernelCurvedBoolMod_checkAcyclic
#assert_std3 brepVKernelCurvedBool_allFns_wf
#assert_std3 brepVKernelCurvedBoolSpecs_sigs
#assert_std3 brepVKernelCurvedBoolSegCert
#assert_std3 brepVKernelCurvedBoolMod_ok
#assert_std3 brepVKernelCurvedBoolUnit

end LeanQbe.T.Examples.BRep.Proofs
