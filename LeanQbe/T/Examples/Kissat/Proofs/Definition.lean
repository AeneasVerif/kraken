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
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_watch_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_assign_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_mtf_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_backtrack_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_propagate_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_clause_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_solve_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_core_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_certify_unit
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates_fallback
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
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates_dir
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates

/-!
# Canonical Upward-Only Certificate Hub for `Definition` (`Proofs.Definition`)

Assembles `SegCert deps Src.Definition.fns Spec.Definition.specs` from the `30` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Definition.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint upstream specification table covering all `12` external callees of
`Src.Definition`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_find_equivalence_gate_fallback", [i64, i32, i32], [.bool],
      findEquivGateM7SpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_and_gate_fallback", [i64, i32, i32, i32], [.bool],
      findAndGateM7SpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_if_then_else_gate_fallback", [i64, i32, i32, i32], [.bool],
      findIteGateM7SpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_xor_gate", [i64, i32, i32, i32], [.bool],
      findXorGateM7SpecWith defGatesEmpFrame, true⟩
  , ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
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

/-- Top-level segmented soundness certificate for `Src.Definition` (`30` functions, `12` deps). -/
public theorem cert : SegCert deps Src.Definition.fns Spec.Definition.specs := by
  intro Γ hDeps hOwn
  have hEqFb : Γ.Has "kissat_find_equivalence_gate_fallback"
      (findEquivGateM7SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_equivalence_gate_fallback", [i64, i32, i32], [.bool],
        findEquivGateM7SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (by xfree)
  have hAndFb : Γ.Has "kissat_find_and_gate_fallback"
      (findAndGateM7SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_and_gate_fallback", [i64, i32, i32, i32], [.bool],
        findAndGateM7SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (by xfree)
  have hIteFb : Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_if_then_else_gate_fallback", [i64, i32, i32, i32], [.bool],
        findIteGateM7SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (by xfree)
  have hXorFb : Γ.Has "kissat_find_xor_gate"
      (findXorGateM7SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_xor_gate", [i64, i32, i32, i32], [.bool],
        findXorGateM7SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (by xfree)
  have hKMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    hDeps.has (e := ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩)
      (by simp [deps]) (by unfold kittenMaxVarsSpec; xfree)
  have hAssignLvl0 : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec :=
    hDeps.has (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
        assignAtLevel0Spec, true⟩)
      (by simp [deps]) (by unfold assignAtLevel0Spec; xfree)
  have hKInit : Γ.Has "kitten_init" kittenInitUnitSpec :=
    hDeps.has (e := ⟨"kitten_init", [i64, i32], [], kittenInitUnitSpec, true⟩)
      (by simp [deps]) (by unfold kittenInitUnitSpec; xfree)
  have hKAdd : Γ.Has "kitten_add_clause" kittenAddClauseUnitSpec :=
    hDeps.has (e := ⟨"kitten_add_clause", [i64, i64, i32], [.bool],
        kittenAddClauseUnitSpec, true⟩)
      (by simp [deps]) (by unfold kittenAddClauseUnitSpec; xfree)
  have hKSolve : Γ.Has "kitten_solve" kittenSolveUnitSpec :=
    hDeps.has (e := ⟨"kitten_solve", [i64, i64], [i64], kittenSolveUnitSpec, true⟩)
      (by simp [deps]) (by unfold kittenSolveUnitSpec; xfree)
  have hEqDir : Γ.Has "kissat_find_equivalence_gate_dir"
      (findEquivGateDirM8SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
        findEquivGateDirM8SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (findEquivGateDirM8SpecWith_xfree _)
  have hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
        findAndGateM8BveSpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (findAndGateM8BveSpecWith_xfree _)
  have hIte : Γ.Has "kissat_find_ite_gate_side"
      (findIteGateSideM8SpecWith defGatesEmpFrame) :=
    hDeps.has (e := ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
        findIteGateSideM8SpecWith defGatesEmpFrame, true⟩)
      (by simp [deps]) (findIteGateSideM8SpecWith_xfree _)
  have hWatchFb : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_watch_fallback", [i64, i32, i32, i32, i32], [],
        defKittenWatchFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenWatchFallbackSpec; xfree)
  have hAssignFb : Γ.Has "kissat_def_kitten_assign_fallback" defKittenAssignFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_assign_fallback", [i64, i32, i32], [],
        defKittenAssignFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAssignFallbackSpec; xfree)
  have hMtfFb : Γ.Has "kissat_def_kitten_mtf_fallback" defKittenMtfFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_mtf_fallback", [i64, i32], [],
        defKittenMtfFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenMtfFallbackSpec; xfree)
  have hBtFb : Γ.Has "kissat_def_kitten_backtrack_fallback" defKittenBacktrackFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_backtrack_fallback", [i64, i32], [],
        defKittenBacktrackFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenBacktrackFallbackSpec; xfree)
  have hPropFb : Γ.Has "kissat_def_kitten_propagate_fallback" defKittenPropagateFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_propagate_fallback", [i64], [i32],
        defKittenPropagateFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenPropagateFallbackSpec; xfree)
  have hAnaClFb :
      Γ.Has "kissat_def_kitten_analyze_clause_fallback" defKittenAnalyzeClauseFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_analyze_clause_fallback", [i64, i32, i32], [],
        defKittenAnalyzeClauseFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAnalyzeClauseFallbackSpec; xfree)
  have hAnaFb : Γ.Has "kissat_def_kitten_analyze_fallback" defKittenAnalyzeFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_analyze_fallback", [i64, i32], [.bool],
        defKittenAnalyzeFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAnalyzeFallbackSpec; xfree)
  have hSolveFb : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_solve_fallback", [i64, i64, i32], [i64],
        defKittenSolveFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenSolveFallbackSpec; xfree)
  have hCoreFb : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_core_fallback", [i64], [],
        defKittenCoreFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenCoreFallbackSpec; xfree)
  have hCert : Γ.Has "kissat_def_certify_unit" defCertifyUnitSpec :=
    hOwn.has (e := ⟨"kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool],
        defCertifyUnitSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defCertifyUnitSpec; xfree)
  have hFindDefFb : Γ.Has "kissat_find_definition_fallback" findDefinitionFallbackSpec :=
    hOwn.has (e := ⟨"kissat_find_definition_fallback", [i64, i32, i32, i32], [],
        findDefinitionFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold findDefinitionFallbackSpec; xfree)
  have hDefMaxV : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_max_vars", [i64], [i64],
        defKittenMaxVarsSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenMaxVarsSpec; xfree)
  have hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_add_ticks", [i64, i64], [],
        defKittenAddTicksSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAddTicksSpec; xfree)
  have hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_watch", [i64, i32, i32, i32, i32], [],
        defKittenWatchSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenWatchSpec; xfree)
  have hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_assign", [i64, i32, i32], [],
        defKittenAssignSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAssignSpec; xfree)
  have hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_mtf", [i64, i32], [], defKittenMtfSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenMtfSpec; xfree)
  have hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_backtrack", [i64, i32], [],
        defKittenBacktrackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenBacktrackSpec; xfree)
  have hProp : Γ.Has "kissat_def_kitten_propagate" defKittenPropagateSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_propagate", [i64], [i32],
        defKittenPropagateSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenPropagateSpec; xfree)
  have hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_analyze_clause", [i64, i32, i32], [],
        defKittenAnalyzeClauseSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAnalyzeClauseSpec; xfree)
  have hAna : Γ.Has "kissat_def_kitten_analyze" defKittenAnalyzeSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_analyze", [i64, i32], [.bool],
        defKittenAnalyzeSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenAnalyzeSpec; xfree)
  have hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_solve", [i64, i32], [i64],
        defKittenSolveSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenSolveSpec; xfree)
  have hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_core", [i64], [], defKittenCoreSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenCoreSpec; xfree)
  have hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec :=
    hOwn.has (e := ⟨"kissat_def_pick_random", [i64, i32], [i32], defPickRandomSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defPickRandomSpec; xfree)
  have hShrink : Γ.Has "kissat_def_kitten_shrink_and_shuffle" defKittenShrinkAndShuffleSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool],
        defKittenShrinkAndShuffleSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenShrinkAndShuffleSpec; xfree)
  have hExtract :
      Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec :=
    hOwn.has (e := ⟨"kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32],
        [i64], defKittenExtractAndSolveSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold defKittenExtractAndSolveSpec; xfree)
  have hFindDefDir : Γ.Has "kissat_find_definition_dir" findDefinitionDirSpec :=
    hOwn.has (e := ⟨"kissat_find_definition_dir", [i64, i32, i32, i32, .bool], [],
        findDefinitionDirSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold findDefinitionDirSpec; xfree)
  have hFindGatesDir : Γ.Has "kissat_find_gates_dir" findGatesDirSpec :=
    hOwn.has (e := ⟨"kissat_find_gates_dir", [i64, i32, i32, i32, .bool], [],
        findGatesDirSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by unfold findGatesDirSpec; xfree)
  simp only [Src.Definition.fns, Spec.Definition.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_watch_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_assign_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_mtf_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_backtrack_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_propagate_fallback_wp Γ hAssignFb⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_analyze_clause_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_analyze_fallback_wp Γ hAnaClFb hBtFb hMtfFb hWatchFb hAssignFb⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_solve_fallback_wp Γ hBtFb hAssignFb hPropFb hAnaFb⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_core_fallback_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_certify_unit_wp Γ hKMaxV hKInit hKAdd hKSolve hAssignLvl0⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_find_definition_fallback_wp Γ hWatchFb hSolveFb hCoreFb hCert⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_find_gates_fallback_wp Γ hEqFb hAndFb hIteFb hXorFb hFindDefFb⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_max_vars_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_add_ticks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_assign_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_mtf_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_backtrack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_propagate_wp Γ hTicks hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_analyze_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_analyze_wp Γ hAnaCl hBt hMtf hWatch hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_solve_wp Γ hBt hAssign hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_core_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_pick_random_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_shrink_and_shuffle_wp Γ hWatch hRand hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_extract_and_solve_wp Γ hDefMaxV hWatch hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_definition_dir_wp Γ hDefMaxV hExtract hShrink hCert⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_definition_wp Γ hFindDefDir⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_gates_dir_wp Γ hEqDir hAnd hIte hFindDefDir⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_gates_wp Γ hFindGatesDir⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
