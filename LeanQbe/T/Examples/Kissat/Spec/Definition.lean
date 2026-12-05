/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_pick_random
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_shrink_and_shuffle
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_extract_and_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Definition` (`Spec.Definition`)

Re-exports all `30` per-function `Definition` contracts and defines `specs` in exact 1-to-1 row
order matching `Src.Definition.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `30`-row `SpecEntry` table matching `Src.Definition.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_def_kitten_watch_fallback", [i64, i32, i32, i32, i32], [],
      defKittenWatchFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_assign_fallback", [i64, i32, i32], [],
      defKittenAssignFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_mtf_fallback", [i64, i32], [],
      defKittenMtfFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_backtrack_fallback", [i64, i32], [],
      defKittenBacktrackFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_propagate_fallback", [i64], [i32],
      defKittenPropagateFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_analyze_clause_fallback", [i64, i32, i32], [],
      defKittenAnalyzeClauseFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_analyze_fallback", [i64, i32], [.bool],
      defKittenAnalyzeFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_solve_fallback", [i64, i64, i32], [i64],
      defKittenSolveFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_core_fallback", [i64], [],
      defKittenCoreFallbackSpec, true⟩
  , ⟨"kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool],
      defCertifyUnitSpec, true⟩
  , ⟨"kissat_find_definition_fallback", [i64, i32, i32, i32], [],
      findDefinitionFallbackSpec, true⟩
  , ⟨"kissat_find_gates_fallback", [i64, i32, i32, i32], [],
      findGatesFallbackSpec, true⟩
  , ⟨"kissat_def_kitten_max_vars", [i64], [i64],
      defKittenMaxVarsSpec, true⟩
  , ⟨"kissat_def_kitten_add_ticks", [i64, i64], [],
      defKittenAddTicksSpec, true⟩
  , ⟨"kissat_def_kitten_watch", [i64, i32, i32, i32, i32], [],
      defKittenWatchSpec, true⟩
  , ⟨"kissat_def_kitten_assign", [i64, i32, i32], [],
      defKittenAssignSpec, true⟩
  , ⟨"kissat_def_kitten_mtf", [i64, i32], [],
      defKittenMtfSpec, true⟩
  , ⟨"kissat_def_kitten_backtrack", [i64, i32], [],
      defKittenBacktrackSpec, true⟩
  , ⟨"kissat_def_kitten_propagate", [i64], [i32],
      defKittenPropagateSpec, true⟩
  , ⟨"kissat_def_kitten_analyze_clause", [i64, i32, i32], [],
      defKittenAnalyzeClauseSpec, true⟩
  , ⟨"kissat_def_kitten_analyze", [i64, i32], [.bool],
      defKittenAnalyzeSpec, true⟩
  , ⟨"kissat_def_kitten_solve", [i64, i32], [i64],
      defKittenSolveSpec, true⟩
  , ⟨"kissat_def_kitten_core", [i64], [],
      defKittenCoreSpec, true⟩
  , ⟨"kissat_def_pick_random", [i64, i32], [i32],
      defPickRandomSpec, true⟩
  , ⟨"kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool],
      defKittenShrinkAndShuffleSpec, true⟩
  , ⟨"kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64],
      defKittenExtractAndSolveSpec, true⟩
  , ⟨"kissat_find_definition_dir", [i64, i32, i32, i32, .bool], [],
      findDefinitionDirSpec, true⟩
  , ⟨"kissat_find_definition", [i64, i32, i32, i32], [],
      findDefinitionSpec, true⟩
  , ⟨"kissat_find_gates_dir", [i64, i32, i32, i32, .bool], [],
      findGatesDirSpec, true⟩
  , ⟨"kissat_find_gates", [i64, i32, i32, i32], [],
      findGatesSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Definition