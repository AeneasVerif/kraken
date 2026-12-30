/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.HelixSweep
public import LeanQbe.T.Examples.BRep.Spec.HelixSweep
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.HelixSweepCoreWp
import LeanQbe.T.Examples.BRep.Proofs.HelixSweepWp
import LeanQbe.T.Examples.BRep.Proofs.HelixSweepMainWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `SegCert`, `ModuleOk`, & `QbeUnit` for `NativeBRepHelixSweep`
  (`BRep/Proofs/HelixSweepUnit.lean`)

Packages all `16` pure-GPR dual-arch (`Amd64` + `Arm64`) verified total-correctness helical rail,
ISO thread/coil-spring sweep, rational `SO(2)` helical gear twist-extrusion, and multi-turn
assembly seam/AABB certifier functions from `BRep/Src/HelixSweep.lean` (`5` exported + `11`
internal helpers, `0` externs, `0` exits, `0` rodata, acyclic, `<= std3`, `0 sorry`, 100% Tier-1
total-correctness `rc = 1#64 ↔ ...`):
* `brepHelixSweepSegCert : SegCert [] brepHelixSweep_fns hxsSpecs`
* `brepHelixSweepMod_ok : ModuleOk brepHelixSweepEnv brepHelixSweepMod`
* `brepHelixSweepUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Spec

private theorem has_of_own_hxs {Γ : Env} (hOwn : Env.Sat Γ hxsSpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ hxsSpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Complete unconditional `16`-function `SegCert` for `NativeBRepHelixSweep`
(`5` exported + `11` internal helpers, `0` externs/exits/rodata, `<= std3`, `0 sorry`). -/
public theorem brepHelixSweepSegCert :
    SegCert [] brepHelixSweep_fns hxsSpecs := by
  intro Γ _ hOwn
  have h1 : Γ.Has "brep_hxs_check_frame" hxsCheckFrameSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h2 : Γ.Has "brep_hxs_spec_valid" hxsSpecValidSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h4 : Γ.Has "brep_hxs_helix_pt" hxsHelixPtSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h5 : Γ.Has "brep_hxs_aabb_update" hxsAabbUpdateSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h6 : Γ.Has "brep_hxs_basis_mul12" hxsBasisMul12Spec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h8 : Γ.Has "brep_hxs_check_prof_pt" hxsCheckProfPtSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h9 : Γ.Has "brep_hxs_wp_mul12" hxsWpMul12Spec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h10 : Γ.Has "brep_hxs_sweep_col" hxsSweepColSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h12 : Γ.Has "brep_hxs_twist_pt" hxsTwistPtSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h14 : Γ.Has "brep_hxs_check_patch_aabb" hxsCheckPatchAabbSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  have h15 : Γ.Has "brep_hxs_check_seam" hxsCheckSeamSpec :=
    has_of_own_hxs hOwn (by simp [hxsSpecs]) (fun _ _ _ _ _ h => h)
  simp only [TableImpl, brepHelixSweep_fns, hxsSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, hxs_check_frame_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_spec_valid_wp Γ h1⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_check_helix_params_wp Γ h2⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_helix_pt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_aabb_update_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_basis_mul12_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_gen_helix_quarter_arc_wp Γ h2 h4 h6 h5⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_check_prof_pt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_wp_mul12_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_sweep_col_wp Γ h9 h4 h6 h5⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_sweep_thread_patch_wp Γ h2 h8 h10 h9⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_twist_pt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_twist_extrude_patch_wp Γ h1 h12 h5⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_check_patch_aabb_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_check_seam_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, hxs_eval_helix_aabb_and_seams_wp Γ h14 h15⟩,
    trivial⟩

@[expose] public def brepHelixSweepEnv : Env :=
  Env.ofTable hxsSpecs

public theorem brepHelixSweepMod_checkAcyclic :
    brepHelixSweepMod.checkAcyclic = true := by
  decide +kernel

public theorem brepHelixSweep_allFns_wf :
    AllFns Fn.Wf brepHelixSweepMod.fns := by
  simp only [AllFns, brepHelixSweepMod, brepHelixSweep_fns]
  exact ⟨
    brep_hxs_check_frame_wf, brep_hxs_spec_valid_wf, brep_hxs_check_helix_params_wf,
    brep_hxs_helix_pt_wf, brep_hxs_aabb_update_wf, brep_hxs_basis_mul12_wf,
    brep_hxs_gen_helix_quarter_arc_wf, brep_hxs_check_prof_pt_wf, brep_hxs_wp_mul12_wf,
    brep_hxs_sweep_col_wf, brep_hxs_sweep_thread_patch_wf, brep_hxs_twist_pt_wf,
    brep_hxs_twist_extrude_patch_wf, brep_hxs_check_patch_aabb_wf,
    brep_hxs_check_seam_wf, brep_hxs_eval_helix_aabb_and_seams_wf, trivial⟩

public theorem brepHelixSweepSpecs_sigs :
    hxsSpecs.map SpecEntry.sig = brepHelixSweepMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `16`-function `ModuleOk` for `NativeBRepHelixSweep`
(`<= std3`, `0 sorry`, 100% Tier-1 total-correctness). -/
public theorem brepHelixSweepMod_ok :
    ModuleOk brepHelixSweepEnv brepHelixSweepMod :=
  ModuleOk.ofCanonicalSigs brepHelixSweepMod_checkAcyclic
    brepHelixSweep_allFns_wf brepHelixSweepSpecs_sigs
    fun Γ hSat => brepHelixSweepSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepHelixSweepUnit : QbeUnit :=
  ⟨brepHelixSweepMod, brepHelixSweepEnv, brepHelixSweepMod_ok⟩

#assert_std3 brepHelixSweepSegCert
#assert_std3 brepHelixSweepEnv
#assert_std3 brepHelixSweepMod_checkAcyclic
#assert_std3 brepHelixSweep_allFns_wf
#assert_std3 brepHelixSweepSpecs_sigs
#assert_std3 brepHelixSweepMod_ok
#assert_std3 brepHelixSweepUnit

end LeanQbe.T.Examples.BRep.Proofs
