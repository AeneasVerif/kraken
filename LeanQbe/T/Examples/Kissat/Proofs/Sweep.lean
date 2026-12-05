/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_apply_core
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_imported_clause
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_cone
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_signatures
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_randomize_phases
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_solve
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_flip_round
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_simulate
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition_stack
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_backbone_units
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_arena
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_literal
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_equivalence_classes
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variable
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_candidate_sift
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_inner
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_outer
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_next_scheduled
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_collect_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variables
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep

/-!
# Canonical Upward-Only Certificate Hub for `Sweep` (`Proofs.Sweep`)

Assembles `SegCert deps Src.Sweep.fns Spec.Sweep.specs` from the `21` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Sweep.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-- Small-footprint upstream specification table covering all `15` `extern` callees of
`Src.Sweep`. -/
@[expose] public def deps : List SpecEntry := sweepDeps

public theorem specs_sigs :
    Spec.Sweep.specs.map SpecEntry.sig = Src.Sweep.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Sweep.fns Spec.Sweep.specs := by
  intro Γ hDeps hOwn
  have hMaxV := has_kitten_max_vars hDeps
  have hInit := has_kitten_init hDeps
  have hAddCl := has_kitten_add_clause hDeps
  have hSaveCore := has_kitten_save_core_to_top hDeps
  have hKitSolve := has_kitten_solve hDeps
  have hFlip := has_kitten_flip_literal hDeps
  have hUnit := has_kissat_assign_unit hDeps
  have hAddBin := has_kissat_new_binary_clause_raw hDeps
  have hFind := has_kissat_congruence_find hDeps
  have hPush := has_kissat_push_watch hDeps
  have hOcc := has_kissat_count_occurrences hDeps
  have hDenseProp := has_kissat_dense_propagate hDeps
  have hMarkAdd := has_kissat_mark_added_literal hDeps
  have hFwdMark := has_kissat_forward_mark_removed_clause hDeps
  have hArenaNext := has_kissat_arena_next hDeps
  have hApplyCore := Spec.Sweep.has_kissat_sweep_apply_core hOwn
  have hAddImp := Spec.Sweep.has_kissat_sweep_add_imported_clause hOwn
  have hCone := Spec.Sweep.has_kissat_sweep_add_cone hOwn
  have hSig := Spec.Sweep.has_kissat_sweep_refine_signatures hOwn
  have hRand := Spec.Sweep.has_kissat_sweep_randomize_phases hOwn
  have hSolve := Spec.Sweep.has_kissat_sweep_solve hOwn
  have hFlipRd := Spec.Sweep.has_kissat_sweep_flip_round hOwn
  have hSim := Spec.Sweep.has_kissat_sweep_simulate hOwn
  have hRefStack := Spec.Sweep.has_kissat_sweep_refine_partition_stack hOwn
  have hUnits := Spec.Sweep.has_kissat_sweep_backbone_units hOwn
  have hElsAr := Spec.Sweep.has_kissat_sweep_substitute_arena hOwn
  have hElsLit := Spec.Sweep.has_kissat_sweep_substitute_literal hOwn
  have hClasses := Spec.Sweep.has_kissat_sweep_equivalence_classes hOwn
  have hVar := Spec.Sweep.has_kissat_sweep_variable hOwn
  have hSIn := Spec.Sweep.has_kissat_sweep_schedule_inner hOwn
  have hSOut := Spec.Sweep.has_kissat_sweep_schedule_outer hOwn
  have hSNext := Spec.Sweep.has_kissat_sweep_next_scheduled hOwn
  have hCands := Spec.Sweep.has_kissat_sweep_collect_candidates hOwn
  have hVars := Spec.Sweep.has_kissat_sweep_variables hOwn
  simp only [Src.Sweep.fns, Spec.Sweep.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_apply_core_wp Γ hMaxV hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_add_imported_clause_wp Γ hMaxV hAddCl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_add_cone_wp Γ hMaxV hInit hAddImp hFwdMark hArenaNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_refine_signatures_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_randomize_phases_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_solve_wp Γ hRand hKitSolve⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_flip_round_wp Γ hMaxV hFlip⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_simulate_wp Γ hMaxV hSolve hSig hFlipRd⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_refine_partition_stack_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_backbone_units_wp Γ hMaxV hFlip hSolve hRefStack hSaveCore hApplyCore hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_substitute_arena_wp Γ hFwdMark hUnit hPush hMarkAdd⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_substitute_literal_wp Γ hMaxV hUnit hPush hElsAr⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_equivalence_classes_wp Γ hMaxV hFlip hSolve hRefStack hSaveCore hApplyCore
        hAddBin hElsLit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_variable_wp Γ hMaxV hFind hCone hSim hSaveCore hApplyCore hUnits hClasses
        hDenseProp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_candidate_sift_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_inner_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_outer_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_next_scheduled_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_collect_candidates_wp Γ hOcc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_variables_wp Γ hMaxV hDenseProp hOcc hSIn hSOut hSNext hCands hVar hFind⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_wp Γ hMaxV hVars⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
