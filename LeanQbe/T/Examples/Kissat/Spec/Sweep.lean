/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_imported_clause
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_randomize_phases
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_flip_round
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_simulate
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition_stack
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_backbone_units
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_arena
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_literal
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variable
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_candidate_sift
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_inner
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_outer
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_next_scheduled
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_collect_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variables
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical FrameCalc Specifications for `Kissat.Src.Sweep` (`Spec.Sweep`)

Pure `ArrSet`-based specifications for all `21` C0 functions in `Src.Sweep.fns` (`0` `FullMem`,
`0` `Proof.*`, `0` `@[expose]` on theorems/lemmas/sections).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-- Canonical `SpecEntry` table matching `Src.Sweep.fns` `1:1` (`21` rows). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"kissat_sweep_apply_core", [i64, i32, i32], [.bool], sweepApplyCoreSpec, true⟩
  , ⟨"kissat_sweep_add_imported_clause", [i64, i64, i32], [.bool], sweepAddImportedSpec, true⟩
  , ⟨"kissat_sweep_add_cone", [i64, i32], [i64], sweepConeSpec, true⟩
  , ⟨"kissat_sweep_refine_signatures", [i64, i32, i32], [], sweepRefineSigSpec, true⟩
  , ⟨"kissat_sweep_randomize_phases", [i64, i32], [], sweepRandPhasesSpec, true⟩
  , ⟨"kissat_sweep_solve", [i64, i32, i64], [i64], sweepSolveSpec, true⟩
  , ⟨"kissat_sweep_flip_round", [i64, i32], [i32], sweepFlipRoundSpec, true⟩
  , ⟨"kissat_sweep_simulate", [i64, i32, i64], [i32], sweepSimSpec, true⟩
  , ⟨"kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32],
      sweepRefinePartStackSpec, true⟩
  , ⟨"kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64], sweepUnitsSpec, true⟩
  , ⟨"kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64], sweepElsArSpec, true⟩
  , ⟨"kissat_sweep_substitute_literal", [i64, i32, i32], [.bool], sweepElsLitSpec, true⟩
  , ⟨"kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64], sweepClassesSpec, true⟩
  , ⟨"kissat_sweep_variable", [i64, i32, i64], [i64], sweepVarSpec, true⟩
  , ⟨"kissat_sweep_candidate_sift", [i64, i64, i32, i32], [], sweepCandSiftSpec, true⟩
  , ⟨"kissat_sweep_schedule_inner", [i64, i32], [], sweepScheduleInnerSpec, true⟩
  , ⟨"kissat_sweep_schedule_outer", [i64, i32], [], sweepScheduleOuterSpec, true⟩
  , ⟨"kissat_sweep_next_scheduled", [i64], [i32], sweepNextScheduledSpec, true⟩
  , ⟨"kissat_sweep_collect_candidates", [i64], [i32], sweepCollectCandsSpec, true⟩
  , ⟨"kissat_sweep_variables", [i64, i64, i64], [i64], sweepVarsSpec, true⟩
  , ⟨"kissat_sweep", [i64, i64, i64], [i64], sweepDenseSpec, true⟩ ]

public theorem specs_sigs : specs.map SpecEntry.sig = Src.Sweep.fns.map Fn.sig := rfl

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sweepApplyCoreSpec_xfree
  · exact sweepAddImportedSpec_xfree
  · exact sweepConeSpec_xfree
  · exact sweepRefineSigSpec_xfree
  · exact sweepRandPhasesSpec_xfree
  · exact sweepSolveSpec_xfree
  · exact sweepFlipRoundSpec_xfree
  · exact sweepSimSpec_xfree
  · exact sweepRefinePartStackSpec_xfree
  · exact sweepUnitsSpec_xfree
  · exact sweepElsArSpec_xfree
  · exact sweepElsLitSpec_xfree
  · exact sweepClassesSpec_xfree
  · exact sweepVarSpec_xfree
  · exact sweepCandSiftSpec_xfree
  · exact sweepScheduleInnerSpec_xfree
  · exact sweepScheduleOuterSpec_xfree
  · exact sweepNextScheduledSpec_xfree
  · exact sweepCollectCandsSpec_xfree
  · exact sweepVarsSpec_xfree
  · exact sweepDenseSpec_xfree

public theorem mem_kissat_sweep_apply_core :
    ⟨"kissat_sweep_apply_core", [i64, i32, i32], [.bool], sweepApplyCoreSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 0) (by decide)

public theorem mem_kissat_sweep_add_imported_clause :
    ⟨"kissat_sweep_add_imported_clause", [i64, i64, i32], [.bool], sweepAddImportedSpec,
      true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 1) (by decide)

public theorem mem_kissat_sweep_add_cone :
    ⟨"kissat_sweep_add_cone", [i64, i32], [i64], sweepConeSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 2) (by decide)

public theorem mem_kissat_sweep_refine_signatures :
    ⟨"kissat_sweep_refine_signatures", [i64, i32, i32], [], sweepRefineSigSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 3) (by decide)

public theorem mem_kissat_sweep_randomize_phases :
    ⟨"kissat_sweep_randomize_phases", [i64, i32], [], sweepRandPhasesSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 4) (by decide)

public theorem mem_kissat_sweep_solve :
    ⟨"kissat_sweep_solve", [i64, i32, i64], [i64], sweepSolveSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 5) (by decide)

public theorem mem_kissat_sweep_flip_round :
    ⟨"kissat_sweep_flip_round", [i64, i32], [i32], sweepFlipRoundSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 6) (by decide)

public theorem mem_kissat_sweep_simulate :
    ⟨"kissat_sweep_simulate", [i64, i32, i64], [i32], sweepSimSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 7) (by decide)

public theorem mem_kissat_sweep_refine_partition_stack :
    ⟨"kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32],
      sweepRefinePartStackSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 8) (by decide)

public theorem mem_kissat_sweep_backbone_units :
    ⟨"kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64], sweepUnitsSpec, true⟩ ∈
      specs :=
  List.getElem_mem (l := specs) (n := 9) (by decide)

public theorem mem_kissat_sweep_substitute_arena :
    ⟨"kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64], sweepElsArSpec, true⟩ ∈
      specs :=
  List.getElem_mem (l := specs) (n := 10) (by decide)

public theorem mem_kissat_sweep_substitute_literal :
    ⟨"kissat_sweep_substitute_literal", [i64, i32, i32], [.bool], sweepElsLitSpec, true⟩ ∈
      specs :=
  List.getElem_mem (l := specs) (n := 11) (by decide)

public theorem mem_kissat_sweep_equivalence_classes :
    ⟨"kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64], sweepClassesSpec,
      true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 12) (by decide)

public theorem mem_kissat_sweep_variable :
    ⟨"kissat_sweep_variable", [i64, i32, i64], [i64], sweepVarSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 13) (by decide)

public theorem mem_kissat_sweep_candidate_sift :
    ⟨"kissat_sweep_candidate_sift", [i64, i64, i32, i32], [], sweepCandSiftSpec, true⟩ ∈
      specs :=
  List.getElem_mem (l := specs) (n := 14) (by decide)

public theorem mem_kissat_sweep_schedule_inner :
    ⟨"kissat_sweep_schedule_inner", [i64, i32], [], sweepScheduleInnerSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 15) (by decide)

public theorem mem_kissat_sweep_schedule_outer :
    ⟨"kissat_sweep_schedule_outer", [i64, i32], [], sweepScheduleOuterSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 16) (by decide)

public theorem mem_kissat_sweep_next_scheduled :
    ⟨"kissat_sweep_next_scheduled", [i64], [i32], sweepNextScheduledSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 17) (by decide)

public theorem mem_kissat_sweep_collect_candidates :
    ⟨"kissat_sweep_collect_candidates", [i64], [i32], sweepCollectCandsSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 18) (by decide)

public theorem mem_kissat_sweep_variables :
    ⟨"kissat_sweep_variables", [i64, i64, i64], [i64], sweepVarsSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 19) (by decide)

public theorem mem_kissat_sweep :
    ⟨"kissat_sweep", [i64, i64, i64], [i64], sweepDenseSpec, true⟩ ∈ specs :=
  List.getElem_mem (l := specs) (n := 20) (by decide)

public theorem has_kissat_sweep_apply_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec :=
  Env.Sat.has h mem_kissat_sweep_apply_core sweepApplyCoreSpec_xfree

public theorem has_kissat_sweep_add_imported_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec :=
  Env.Sat.has h mem_kissat_sweep_add_imported_clause sweepAddImportedSpec_xfree

public theorem has_kissat_sweep_add_cone {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_add_cone" sweepConeSpec :=
  Env.Sat.has h mem_kissat_sweep_add_cone sweepConeSpec_xfree

public theorem has_kissat_sweep_refine_signatures {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec :=
  Env.Sat.has h mem_kissat_sweep_refine_signatures sweepRefineSigSpec_xfree

public theorem has_kissat_sweep_randomize_phases {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_randomize_phases" sweepRandPhasesSpec :=
  Env.Sat.has h mem_kissat_sweep_randomize_phases sweepRandPhasesSpec_xfree

public theorem has_kissat_sweep_solve {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_solve" sweepSolveSpec :=
  Env.Sat.has h mem_kissat_sweep_solve sweepSolveSpec_xfree

public theorem has_kissat_sweep_flip_round {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_flip_round" sweepFlipRoundSpec :=
  Env.Sat.has h mem_kissat_sweep_flip_round sweepFlipRoundSpec_xfree

public theorem has_kissat_sweep_simulate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_simulate" sweepSimSpec :=
  Env.Sat.has h mem_kissat_sweep_simulate sweepSimSpec_xfree

public theorem has_kissat_sweep_refine_partition_stack {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec :=
  Env.Sat.has h mem_kissat_sweep_refine_partition_stack sweepRefinePartStackSpec_xfree

public theorem has_kissat_sweep_backbone_units {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec :=
  Env.Sat.has h mem_kissat_sweep_backbone_units sweepUnitsSpec_xfree

public theorem has_kissat_sweep_equivalence_classes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec :=
  Env.Sat.has h mem_kissat_sweep_equivalence_classes sweepClassesSpec_xfree

public theorem has_kissat_sweep_substitute_arena {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec :=
  Env.Sat.has h mem_kissat_sweep_substitute_arena sweepElsArSpec_xfree

public theorem has_kissat_sweep_substitute_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec :=
  Env.Sat.has h mem_kissat_sweep_substitute_literal sweepElsLitSpec_xfree

public theorem has_kissat_sweep_variable {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_variable" sweepVarSpec :=
  Env.Sat.has h mem_kissat_sweep_variable sweepVarSpec_xfree

public theorem has_kissat_sweep_candidate_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_candidate_sift" sweepCandSiftSpec :=
  Env.Sat.has h mem_kissat_sweep_candidate_sift sweepCandSiftSpec_xfree

public theorem has_kissat_sweep_schedule_inner {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec :=
  Env.Sat.has h mem_kissat_sweep_schedule_inner sweepScheduleInnerSpec_xfree

public theorem has_kissat_sweep_schedule_outer {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec :=
  Env.Sat.has h mem_kissat_sweep_schedule_outer sweepScheduleOuterSpec_xfree

public theorem has_kissat_sweep_next_scheduled {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec :=
  Env.Sat.has h mem_kissat_sweep_next_scheduled sweepNextScheduledSpec_xfree

public theorem has_kissat_sweep_collect_candidates {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec :=
  Env.Sat.has h mem_kissat_sweep_collect_candidates sweepCollectCandsSpec_xfree

public theorem has_kissat_sweep_variables {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep_variables" sweepVarsSpec :=
  Env.Sat.has h mem_kissat_sweep_variables sweepVarsSpec_xfree

public theorem has_kissat_sweep {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sweep" sweepDenseSpec :=
  Env.Sat.has h mem_kissat_sweep sweepDenseSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
