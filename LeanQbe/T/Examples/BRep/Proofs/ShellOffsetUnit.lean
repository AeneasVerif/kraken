/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetSurfCsgWp
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCsgWp
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetWireWp
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetBoxShellWp
import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetDraftWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `SegCert`, `ModuleOk`, & `QbeUnit` for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetUnit.lean`)

Packages all `19` pure-GPR dual-arch (`Amd64` + `Arm64`) verified total-correctness thin-wall
shelling, 3D analytic surface/CSG offsetting, 2D wire miter offsetting, and parting-plane face
drafting functions from `BRep/Src/ShellOffset.lean` (`6` exported + `13` internal helpers,
`0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`, 100% Tier-1 total-correctness):
* `brepShellOffsetSegCert : SegCert [] brepShellOffset_fns shoffSpecs`
* `brepShellOffsetMod_ok : ModuleOk brepShellOffsetEnv brepShellOffsetMod`
* `brepShellOffsetUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec

private theorem has_of_own_shoff {Γ : Env} (hOwn : Env.Sat Γ shoffSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ shoffSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `19`-function `SegCert` for `NativeBRepShellOffset`
(`6` exported + `13` internal helpers, `0` externs/exits/rodata, `<= std3`, `0 sorry`). -/
public theorem brepShellOffsetSegCert :
    SegCert [] brepShellOffset_fns shoffSpecs := by
  intro Γ _ hOwn
  have h1 : Γ.Has "brep_shoff_gcd_u64" shoffGcdU64Spec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h2 : Γ.Has "brep_shoff_gcd_abs" shoffGcdAbsSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h3 : Γ.Has "brep_shoff_isqrt_u64" shoffIsqrtU64Spec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h4 : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h5 : Γ.Has "brep_shoff_umul64_hi" shoffUmul64HiSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h6 : Γ.Has "brep_shoff_mul128_hi" shoffMul128HiSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h7 : Γ.Has "brep_shoff_check_surf" shoffCheckSurfSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h8 : Γ.Has "brep_shoff_check_draft_spec" shoffCheckDraftSpecSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h9 : Γ.Has "brep_shoff_offset_analytic_surf" shoffOffsetSurfSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h10 : Γ.Has "brep_shoff_offset_csg_nodes" shoffOffsetCsgNodesSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h12 : Γ.Has "brep_shoff_wire_check_in" shoffWireCheckInSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h13 : Γ.Has "brep_shoff_wire_pass1" shoffWirePass1Spec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h14 : Γ.Has "brep_shoff_wire_pass2" shoffWirePass2Spec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  have h17 : Γ.Has "brep_shoff_draft_plane_frame" shoffDraftPlaneFrameSpec :=
    has_of_own_shoff hOwn (by simp [shoffSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepShellOffset_fns, shoffSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, shoff_gcd_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_gcd_abs_wp Γ h1⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_isqrt_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_sdiv_pos_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_umul64_hi_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_mul128_hi_wp Γ h5⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_check_draft_spec_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_offset_analytic_surf_wp Γ h7 h4 h3⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_offset_csg_nodes_wp Γ h4⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_offset_csg_solid_wp Γ h9 h10⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_wire_check_in_wp Γ h4⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_wire_pass1_wp Γ h1 h2 h4⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_wire_pass2_wp Γ h6⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_offset_2d_wire_miter_wp Γ h12 h13 h14⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_shell_box_wall_cavities_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_draft_plane_frame_wp Γ h2 h4⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_draft_plane_face_wp Γ h7 h8 h3 h4 h17⟩,
    ⟨⟨rfl, rfl, rfl⟩, shoff_draft_cyl_to_cone_wp Γ h7 h8 h4⟩,
    trivial⟩

@[expose] public def brepShellOffsetEnv : Env :=
  Env.ofTable shoffSpecs

public theorem brepShellOffsetMod_checkAcyclic :
    brepShellOffsetMod.checkAcyclic = true := by
  decide +kernel

public theorem brepShellOffset_allFns_wf :
    AllFns Fn.Wf brepShellOffsetMod.fns := by
  simp only [AllFns, brepShellOffsetMod, brepShellOffset_fns]
  exact ⟨
    brep_shoff_gcd_u64_wf, brep_shoff_gcd_abs_wf, brep_shoff_isqrt_u64_wf,
    brep_shoff_sdiv_pos_wf, brep_shoff_umul64_hi_wf, brep_shoff_mul128_hi_wf,
    brep_shoff_check_surf_wf, brep_shoff_check_draft_spec_wf,
    brep_shoff_offset_analytic_surf_wf, brep_shoff_offset_csg_nodes_wf,
    brep_shoff_offset_csg_solid_wf, brep_shoff_wire_check_in_wf,
    brep_shoff_wire_pass1_wf, brep_shoff_wire_pass2_wf,
    brep_shoff_offset_2d_wire_miter_wf, brep_shoff_shell_box_wall_cavities_wf,
    brep_shoff_draft_plane_frame_wf, brep_shoff_draft_plane_face_wf,
    brep_shoff_draft_cyl_to_cone_wf, trivial⟩

public theorem brepShellOffsetSpecs_sigs :
    shoffSpecs.map SpecEntry.sig = brepShellOffsetMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `19`-function `ModuleOk` for `NativeBRepShellOffset`
(`<= std3`, `0 sorry`, 100% Tier-1 total-correctness). -/
public theorem brepShellOffsetMod_ok :
    ModuleOk brepShellOffsetEnv brepShellOffsetMod :=
  ModuleOk.ofCanonicalSigs brepShellOffsetMod_checkAcyclic
    brepShellOffset_allFns_wf brepShellOffsetSpecs_sigs
    fun Γ hSat => brepShellOffsetSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepShellOffsetUnit : QbeUnit :=
  ⟨brepShellOffsetMod, brepShellOffsetEnv, brepShellOffsetMod_ok⟩

#assert_std3 brepShellOffsetSegCert
#assert_std3 brepShellOffsetEnv
#assert_std3 brepShellOffsetMod_checkAcyclic
#assert_std3 brepShellOffset_allFns_wf
#assert_std3 brepShellOffsetSpecs_sigs
#assert_std3 brepShellOffsetMod_ok
#assert_std3 brepShellOffsetUnit

end LeanQbe.T.Examples.BRep.Proofs
