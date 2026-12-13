/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2Wp
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2MapsWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Stage 2a Proof-Carrying Boolean Verifier
  (`BRep/Proofs/CertCheckV2Unit.lean`)

Packages all `5` pure-GPR dual-arch proof-carrying Boolean verifier functions
(`brep_check_regop_bit`, `brep_check_bvh_cover_tree`, `brep_check_disjoint_sheet_map`,
`brep_check_ray_samples_all`, `brep_check_uv_face_cover`) into:
* `brepCertCheckV2Mod_ok : ModuleOk brepCertCheckV2Env brepCertCheckV2Mod`
  (`5` functions, `0` externs, `0` exits, acyclic, `<= std3`, `0 sorry`)
* `brepCertCheckV2Unit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Spec

@[expose] public def brepCertCheckV2Env : Env :=
  Env.ofTable brepCertCheckV2Specs

public theorem brepCertCheckV2Mod_checkAcyclic : brepCertCheckV2Mod.checkAcyclic = true := by
  decide +kernel

public theorem brepCertCheckV2_allFns_wf : AllFns Fn.Wf brepCertCheckV2Mod.fns := by
  simp only [AllFns, brepCertCheckV2Mod, brepCertCheckV2_fns]
  exact ⟨brep_check_regop_bit_wf, brep_check_bvh_cover_tree_wf,
    brep_check_disjoint_sheet_map_wf, brep_check_ray_samples_all_wf,
    brep_check_uv_face_cover_wf, trivial⟩

public theorem brepCertCheckV2Specs_sigs :
    brepCertCheckV2Specs.map SpecEntry.sig = brepCertCheckV2Mod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `5`-function `ModuleOk` for Stage-2a `CertCheckV2`
(`<= std3`, `0 sorry`). -/
public theorem brepCertCheckV2Mod_ok :
    ModuleOk brepCertCheckV2Env brepCertCheckV2Mod :=
  ModuleOk.ofCanonicalSigs brepCertCheckV2Mod_checkAcyclic brepCertCheckV2_allFns_wf
    brepCertCheckV2Specs_sigs fun Γ hSat => brepCertCheckV2SegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepCertCheckV2Unit : QbeUnit :=
  ⟨brepCertCheckV2Mod, brepCertCheckV2Env, brepCertCheckV2Mod_ok⟩

#assert_std3 brepCertCheckV2Mod_checkAcyclic
#assert_std3 brepCertCheckV2_allFns_wf
#assert_std3 brepCertCheckV2Specs_sigs
#assert_std3 brepCertCheckV2Mod_ok
#assert_std3 brepCertCheckV2Unit

end LeanQbe.T.Examples.BRep.Proofs
