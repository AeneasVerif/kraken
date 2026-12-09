/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_check_miter_root
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_eval_miter_with_retry
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_fill_miter_olit
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_solve_bytes_arisca

/-!
# Segment Certificate Hub for `Bitblast.Src.ArtSolver` (`Proofs.ArtSolver`)

Upward-only hub establishing `specs_sigs` and
`SegCert deps Src.ArtSolver.artSolverFns Spec.ArtSolver.specs` from the `4` per-function leaf
FrameCalc WP proofs under `Proofs/ArtSolver/*.lean` (`0` `public section`, `0` legacy `Proof.*`
imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Arisca.Spec.Module

/-- Extern dependency specification table (`5` rows) matching `Src.ArtSolver.artSolverFns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩
  , ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩
  , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool], bvInitWorkspaceSpec, true⟩
  , ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramSpec, true⟩
  , ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩ ]

/-- Signature list of `Spec.ArtSolver.specs` matches `Src.ArtSolver.artSolverFns` 1-to-1. -/
public theorem specs_sigs :
    Spec.ArtSolver.specs.map SpecEntry.sig = Src.ArtSolver.artSolverFns.map Fn.sig := rfl

private theorem dep_has (nm : Sym) {Γ : Env} (hDeps : Γ.Sat deps)
    {as bs : List Ty} {sp : Spec as bs}
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ deps) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hDeps hmem hx

/-- Canonical segment certificate for `Bitblast.Src.ArtSolver` (`4` functions, `5` externs). -/
public theorem cert :
    SegCert deps Src.ArtSolver.artSolverFns Spec.ArtSolver.specs := fun Γ hDeps hOwn => by
  have hRead := dep_has "bv_read_u32" hDeps (List.mem_of_getElem? (i := 0) rfl) bvReadU32Spec_xfree
  have hValidate := dep_has "bv_validate" hDeps (List.mem_of_getElem? (i := 1) rfl)
    bvValidateSpec_xfree
  have hInit := dep_has "bv_init_workspace" hDeps (List.mem_of_getElem? (i := 2) rfl)
    bvInitWorkspaceSpec_xfree
  have hEval := dep_has "bv_eval_program" hDeps (List.mem_of_getElem? (i := 3) rfl)
    bvEvalProgramSpec_xfree
  have hArisca := dep_has "arisca_full_solve_and_check_aig" hDeps
    (List.mem_of_getElem? (i := 4) rfl) ariscaFullSolveAndCheckAigSpec_xfree
  have hCheck := Spec.ArtSolver.has_bv_check_miter_root hOwn
  have hRetry := Spec.ArtSolver.has_bv_eval_miter_with_retry hOwn
  have hFill := Spec.ArtSolver.has_bv_fill_miter_olit hOwn
  simp only [Src.ArtSolver.artSolverFns, Spec.ArtSolver.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_check_miter_root_wp Γ hRead⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_eval_miter_with_retry_wp Γ hInit hEval⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_fill_miter_olit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_solve_bytes_arisca_wp Γ hValidate hCheck hRetry hRead hFill hArisca⟩,
    trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
