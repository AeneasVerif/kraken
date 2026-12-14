/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_apply_core
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_imported_clause
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_cone
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_signatures
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_randomize_phases
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_solve
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_simulate
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition_stack
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_backbone_units
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_arena
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_literal
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_equivalence_classes
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variable
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_inner
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_outer
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_next_scheduled
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_collect_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variables
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep

/-!
# Canonical Upward-Only Certificate Hub for `Sweep` (`Proofs.Sweep`)

Assembles `SegCert deps Src.Sweep.fns Spec.Sweep.specs` from the `19` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Sweep.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-- Small-footprint upstream specification table covering all `15` `extern` callees of
`Src.Sweep`. -/
@[expose] public def deps : List SpecEntry := sweepDeps

public theorem specs_sigs :
    Spec.Sweep.specs.map SpecEntry.sig = Src.Sweep.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Sweep.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Sweep.specs.all SpecEntry.noExit = true := rfl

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
  have hApplyCore : Γ.Has "kissat_sweep_apply_core" Spec.Sweep.sweepApplyCoreSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hAddImp : Γ.Has "kissat_sweep_add_imported_clause" Spec.Sweep.sweepAddImportedSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hCone : Γ.Has "kissat_sweep_add_cone" Spec.Sweep.sweepConeSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hSig : Γ.Has "kissat_sweep_refine_signatures" Spec.Sweep.sweepRefineSigSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hRand : Γ.Has "kissat_sweep_randomize_phases" Spec.Sweep.sweepRandPhasesSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hSolve : Γ.Has "kissat_sweep_solve" Spec.Sweep.sweepSolveSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hSim : Γ.Has "kissat_sweep_simulate" Spec.Sweep.sweepSimSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  have hRefStack :
      Γ.Has "kissat_sweep_refine_partition_stack" Spec.Sweep.sweepRefinePartStackSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hUnits : Γ.Has "kissat_sweep_backbone_units" Spec.Sweep.sweepUnitsSpec :=
    SpecTable.has_at hOwn 8 rfl (by xfree)
  have hElsAr : Γ.Has "kissat_sweep_substitute_arena" Spec.Sweep.sweepElsArSpec :=
    SpecTable.has_at hOwn 9 rfl (by xfree)
  have hElsLit : Γ.Has "kissat_sweep_substitute_literal" Spec.Sweep.sweepElsLitSpec :=
    SpecTable.has_at hOwn 10 rfl (by xfree)
  have hClasses : Γ.Has "kissat_sweep_equivalence_classes" Spec.Sweep.sweepClassesSpec :=
    SpecTable.has_at hOwn 11 rfl (by xfree)
  have hVar : Γ.Has "kissat_sweep_variable" Spec.Sweep.sweepVarSpec :=
    SpecTable.has_at hOwn 12 rfl (by xfree)
  have hSIn : Γ.Has "kissat_sweep_schedule_inner" Spec.Sweep.sweepScheduleInnerSpec :=
    SpecTable.has_at hOwn 13 rfl (by xfree)
  have hSOut : Γ.Has "kissat_sweep_schedule_outer" Spec.Sweep.sweepScheduleOuterSpec :=
    SpecTable.has_at hOwn 14 rfl (by xfree)
  have hSNext : Γ.Has "kissat_sweep_next_scheduled" Spec.Sweep.sweepNextScheduledSpec :=
    SpecTable.has_at hOwn 15 rfl (by xfree)
  have hCands : Γ.Has "kissat_sweep_collect_candidates" Spec.Sweep.sweepCollectCandsSpec :=
    SpecTable.has_at hOwn 16 rfl (by xfree)
  have hVars : Γ.Has "kissat_sweep_variables" Spec.Sweep.sweepVarsSpec :=
    SpecTable.has_at hOwn 17 rfl (by xfree)
  simp only [Src.Sweep.fns, Spec.Sweep.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_apply_core_wp Γ hMaxV hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_add_imported_clause_wp Γ hMaxV hAddCl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_add_cone_wp Γ hMaxV hInit hAddImp hFwdMark hArenaNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_refine_signatures_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_randomize_phases_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_solve_wp Γ hRand hKitSolve⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_simulate_wp Γ hMaxV hSolve hSig⟩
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
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_inner_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_outer_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_next_scheduled_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_collect_candidates_wp Γ hOcc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_variables_wp Γ hMaxV hDenseProp hOcc hSIn hSOut hSNext hCands hVar hFind⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_wp Γ hMaxV hVars⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Sweep.fns, Spec.Sweep.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
