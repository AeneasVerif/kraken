/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_certify_unit
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_watch
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_mtf
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_core
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_pick_random
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_shrink_and_shuffle
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_extract_and_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition_dir
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates_dir

/-!
# Canonical Upward-Only Certificate Hub for `Definition` (`Proofs.Definition`)

Assembles `SegCert deps Src.Definition.fns Spec.Definition.specs` from the `17` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Definition.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint upstream specification table covering all `8` external callees of
`Src.Definition`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevel0Spec, true⟩
  , ⟨"kitten_init", [i64, i32], [], kittenInitUnitSpec, true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseUnitSpec, true⟩
  , ⟨"kitten_solve", [i64, i64], [i64], kittenSolveUnitSpec, true⟩
  , ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
      findEquivGateDirM8SpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateM8BveSpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideM8SpecWith defGatesEmpFrame, true⟩ ]

public theorem specs_sigs :
    Spec.Definition.specs.map SpecEntry.sig = Src.Definition.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Definition.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Definition.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Definition` (`17` functions, `8` deps). -/
public theorem cert : SegCert deps Src.Definition.fns Spec.Definition.specs := by
  intro Γ hDeps hOwn
  have hKMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    SpecTable.has_at hDeps 0 rfl (by unfold kittenMaxVarsSpec; xfree)
  have hAssignLvl0 : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec :=
    SpecTable.has_at hDeps 1 rfl (by unfold assignAtLevel0Spec; xfree)
  have hKInit : Γ.Has "kitten_init" kittenInitUnitSpec :=
    SpecTable.has_at hDeps 2 rfl (by unfold kittenInitUnitSpec; xfree)
  have hKAdd : Γ.Has "kitten_add_clause" kittenAddClauseUnitSpec :=
    SpecTable.has_at hDeps 3 rfl (by unfold kittenAddClauseUnitSpec; xfree)
  have hKSolve : Γ.Has "kitten_solve" kittenSolveUnitSpec :=
    SpecTable.has_at hDeps 4 rfl (by unfold kittenSolveUnitSpec; xfree)
  have hEqDir : Γ.Has "kissat_find_equivalence_gate_dir"
      (findEquivGateDirM8SpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 5 rfl (findEquivGateDirM8SpecWith_xfree _)
  have hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 6 rfl (findAndGateM8BveSpecWith_xfree _)
  have hIte : Γ.Has "kissat_find_ite_gate_side"
      (findIteGateSideM8SpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 7 rfl (findIteGateSideM8SpecWith_xfree _)
  have hDefMaxV : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec :=
    SpecTable.has_at hOwn 1 rfl (by unfold defKittenMaxVarsSpec; xfree)
  have hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec :=
    SpecTable.has_at hOwn 2 rfl (by unfold defKittenAddTicksSpec; xfree)
  have hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec :=
    SpecTable.has_at hOwn 3 rfl (by unfold defKittenWatchSpec; xfree)
  have hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec :=
    SpecTable.has_at hOwn 4 rfl (by unfold defKittenAssignSpec; xfree)
  have hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec :=
    SpecTable.has_at hOwn 5 rfl (by unfold defKittenMtfSpec; xfree)
  have hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec :=
    SpecTable.has_at hOwn 6 rfl (by unfold defKittenBacktrackSpec; xfree)
  have hProp : Γ.Has "kissat_def_kitten_propagate" defKittenPropagateSpec :=
    SpecTable.has_at hOwn 7 rfl (by unfold defKittenPropagateSpec; xfree)
  have hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec :=
    SpecTable.has_at hOwn 8 rfl (by unfold defKittenAnalyzeClauseSpec; xfree)
  have hAna : Γ.Has "kissat_def_kitten_analyze" defKittenAnalyzeSpec :=
    SpecTable.has_at hOwn 9 rfl (by unfold defKittenAnalyzeSpec; xfree)
  have hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec :=
    SpecTable.has_at hOwn 10 rfl (by unfold defKittenSolveSpec; xfree)
  have hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec :=
    SpecTable.has_at hOwn 11 rfl (by unfold defKittenCoreSpec; xfree)
  have hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec :=
    SpecTable.has_at hOwn 12 rfl (by unfold defPickRandomSpec; xfree)
  have hShrink : Γ.Has "kissat_def_kitten_shrink_and_shuffle" defKittenShrinkAndShuffleSpec :=
    SpecTable.has_at hOwn 13 rfl (by unfold defKittenShrinkAndShuffleSpec; xfree)
  have hExtract :
      Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec :=
    SpecTable.has_at hOwn 14 rfl (by unfold defKittenExtractAndSolveSpec; xfree)
  have hFindDefDir : Γ.Has "kissat_find_definition_dir" findDefinitionDirSpec :=
    SpecTable.has_at hOwn 15 rfl (by unfold findDefinitionDirSpec; xfree)
  simp only [Src.Definition.fns, Spec.Definition.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_certify_unit_wp Γ hKMaxV hKInit hKAdd hKSolve hAssignLvl0⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_max_vars_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_add_ticks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_assign_wp Γ hTicks⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_mtf_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_backtrack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_propagate_wp Γ hTicks hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_analyze_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_analyze_wp Γ hTicks hAnaCl hBt hMtf hWatch hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_solve_wp Γ hBt hAssign hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_core_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_pick_random_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_shrink_and_shuffle_wp Γ hWatch hRand hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_extract_and_solve_wp Γ hDefMaxV hWatch hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_find_definition_dir_wp Γ hDefMaxV hExtract hShrink hAssignLvl0⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_gates_dir_wp Γ hEqDir hAnd hIte hFindDefDir⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Definition.fns, Spec.Definition.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
