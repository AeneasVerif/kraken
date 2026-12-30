/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSegsWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrLinkWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalUvCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSsiWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSsiChainWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalVolWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMergeWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Track C `NativeBRepVKernelCurvedEval`
  (`BRep/Proofs/VKernelCurvedEvalUnit.lean`)

Packages all `17` pure-GPR dual-arch (`Amd64` + `Arm64`) verified curved Boolean evaluation,
2D periodic-UV arrangement, winding, 5-surface SSI chain certification, and Gauss-divergence
volume/area quadrature functions from `BRep/Src/VKernelCurvedEval.lean` into:
* `brepVKernelCurvedEvalSegCert`: whole-module `Env.SegCert`
* `brepVKernelCurvedEvalMod_ok : ModuleOk brepVKernelCurvedEvalEnv brepVKernelCurvedEvalMod`
  (`17` functions: `6` exported + `11` internal helpers, `0` externs, `0` exits, `0` rodata,
  acyclic, `<= std3`, `0 sorry`)
* `brepVKernelCurvedEvalUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64`
  `Realization byteSem`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepVKernelCurvedEvalEnv : Env :=
  Env.ofTable vkceSpecs

public theorem brepVKernelCurvedEvalMod_checkAcyclic :
    brepVKernelCurvedEvalMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelCurvedEval_allFns_wf :
    AllFns Fn.Wf brepVKernelCurvedEvalMod.fns := by
  simp only [AllFns, brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  exact ⟨
    brep_vkce_umul64_hi_wf, brep_vkce_mul128_hi_wf, brep_vkce_cmp_mul128_wf,
    brep_vkce_add_i128_wf, brep_vkce_sub_i128_wf, brep_vkce_isqrt64_wf,
    brep_vkce_floor_div_wf, brep_vkce_cmp_angle_wf, brep_vkce_segs_noncrossing_wf,
    brep_vkce_arrange_link_verts_wf, brep_vkce_arrange_uv_2d_wf,
    brep_vkce_uv_point_winding_wf, brep_vkce_check_surf_wf,
    brep_vkce_surf_tol_ok_q_wf, brep_vkce_certify_ssi_monotone_chain_wf,
    brep_vkce_accumulate_poly_vol_area_wf, brep_vkce_merge_shell_vol_bounds_wf,
    trivial⟩

public theorem brepVKernelCurvedEvalSpecs_sigs :
    vkceSpecs.map SpecEntry.sig = brepVKernelCurvedEvalMod.fns.map Fn.sig := by
  rfl

private theorem has_of_own_vkce {Γ : Env} (hOwn : Env.Sat Γ vkceSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ vkceSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

public theorem brepVKernelCurvedEvalSegCert :
    SegCert [] brepVKernelCurvedEval_fns vkceSpecs := by
  intro Γ _ hOwn
  have hUmul : Γ.Has "brep_vkce_umul64_hi" vkceUmul64HiSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hCmp : Γ.Has "brep_vkce_cmp_mul128" vkceCmpMul128Spec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hAdd128 : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hSub128 : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hIsqrt : Γ.Has "brep_vkce_isqrt64" vkceIsqrt64Spec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hFloor : Γ.Has "brep_vkce_floor_div" vkceFloorDivSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hCmpAng : Γ.Has "brep_vkce_cmp_angle" vkceCmpAngleSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hNonCross : Γ.Has "brep_vkce_segs_noncrossing" vkceSegsNoncrossingSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hLinkVerts : Γ.Has "brep_vkce_arrange_link_verts" vkceArrangeLinkVertsSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hChkSurf : Γ.Has "brep_vkce_check_surf" vkceCheckSurfSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  have hSurfTol : Γ.Has "brep_vkce_surf_tol_ok_q" vkceSurfTolOkQSpec :=
    has_of_own_vkce hOwn (by simp [vkceSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepVKernelCurvedEval_fns, vkceSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkce_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_mul128_hi_wp Γ hUmul⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_cmp_mul128_wp Γ hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_add_i128_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_sub_i128_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_isqrt64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_floor_div_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_cmp_angle_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_segs_noncrossing_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_arrange_link_verts_wp Γ hCmpAng⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_arrange_uv_2d_wp Γ hMulHi hAdd128 hNonCross hLinkVerts⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_uv_point_winding_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_surf_tol_ok_q_wp Γ hUmul hMulHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_certify_ssi_monotone_chain_wp Γ hChkSurf hSurfTol hFloor⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_accumulate_poly_vol_area_wp Γ hAdd128 hSub128 hIsqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkce_merge_shell_vol_bounds_wp Γ hAdd128 hSub128⟩,
    trivial⟩

/-- Unconditional closed `17`-function `ModuleOk` for Track C `NativeBRepVKernelCurvedEval`
(`<= std3`, `0 sorry`). -/
public theorem brepVKernelCurvedEvalMod_ok :
    ModuleOk brepVKernelCurvedEvalEnv brepVKernelCurvedEvalMod :=
  ModuleOk.ofCanonicalSigs brepVKernelCurvedEvalMod_checkAcyclic
    brepVKernelCurvedEval_allFns_wf brepVKernelCurvedEvalSpecs_sigs
    fun Γ hSat => brepVKernelCurvedEvalSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepVKernelCurvedEvalUnit : QbeUnit :=
  ⟨brepVKernelCurvedEvalMod, brepVKernelCurvedEvalEnv, brepVKernelCurvedEvalMod_ok⟩

#assert_std3 brepVKernelCurvedEvalEnv
#assert_std3 brepVKernelCurvedEvalMod_checkAcyclic
#assert_std3 brepVKernelCurvedEval_allFns_wf
#assert_std3 brepVKernelCurvedEvalSpecs_sigs
#assert_std3 brepVKernelCurvedEvalSegCert
#assert_std3 brepVKernelCurvedEvalMod_ok
#assert_std3 brepVKernelCurvedEvalUnit

end LeanQbe.T.Examples.BRep.Proofs
