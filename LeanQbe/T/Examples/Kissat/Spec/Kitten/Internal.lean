/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_record_inconsistent_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_compute_failing_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shrink_to_clausal_core
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shuffle_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Internal Kitten Specification Tables (`Spec.Kitten.Internal`)

Re-exports all `16` pure `FullMem`-free Kitten contracts and provides both `k1Specs` (`9` rows)
and `allSpecs` (full `16`-row table aligned 1:1 with `Src.Kitten.fns`) without modifying the
`4`-row CEC public table `Spec.Kitten.specs` (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T

/-- Internal `9`-row `SpecEntry` table for the K1 Kitten functions. -/
@[expose] def k1Specs : List SpecEntry :=
  [ ⟨"kitten_max_vars",       [i64],                [i64],   kittenMaxVarsSpec,       true⟩
  , ⟨"kitten_add_ticks",      [i64, i64],           [],      kittenAddTicksSpec,      true⟩
  , ⟨"kitten_watch_clause",   [i64, i32, i32, i32], [],      kittenWatchClauseSpec,   true⟩
  , ⟨"kitten_assign",         [i64, i32, i32],      [],      kittenAssignSpec,        true⟩
  , ⟨"kitten_move_to_front",  [i64, i32],           [],      kittenMoveToFrontSpec,   true⟩
  , ⟨"kitten_backtrack",      [i64, i32],           [],      kittenBacktrackSpec,     true⟩
  , ⟨"kitten_propagate",      [i64],                [i32],   kittenPropagateSpec,     true⟩
  , ⟨"kitten_analyze_clause", [i64, i32, i32],      [],      kittenAnalyzeClauseSpec, true⟩
  , ⟨"kitten_flip_literal",   [i64, i32],           [.bool], kittenFlipLiteralSpec,   true⟩ ]

/-- Full `16`-row canonical `SpecEntry` table aligned 1:1 with `Src.Kitten.fns`. -/
@[expose] def allSpecs : List SpecEntry :=
  [ ⟨"kitten_max_vars",                [i64],                [i64],   kittenMaxVarsSpec,
    true⟩
  , ⟨"kitten_add_ticks",               [i64, i64],           [],      kittenAddTicksSpec,
    true⟩
  , ⟨"kitten_init",                    [i64, i32],           [],      kittenInitFullSpec,
    true⟩
  , ⟨"kitten_watch_clause",            [i64, i32, i32, i32], [],      kittenWatchClauseSpec,
    true⟩
  , ⟨"kitten_assign",                  [i64, i32, i32],      [],      kittenAssignSpec,
    true⟩
  , ⟨"kitten_add_clause",              [i64, i64, i32],      [.bool], kittenAddClauseFullSpec,
    true⟩
  , ⟨"kitten_move_to_front",           [i64, i32],           [],      kittenMoveToFrontSpec,
    true⟩
  , ⟨"kitten_backtrack",               [i64, i32],           [],      kittenBacktrackSpec,
    true⟩
  , ⟨"kitten_propagate",               [i64],                [i32],   kittenPropagateSpec,
    true⟩
  , ⟨"kitten_analyze_clause",          [i64, i32, i32],      [],      kittenAnalyzeClauseSpec,
    true⟩
  , ⟨"kitten_analyze",                 [i64, i32],           [.bool], kittenAnalyzeSpec,
    true⟩
  , ⟨"kitten_record_inconsistent_cid", [i64, i32],           [i32],
    kittenRecordInconsistentCidSpec, true⟩
  , ⟨"kitten_compute_failing_cid",     [i64, i32],           [i32],   kittenComputeFailingCidSpec,
    true⟩
  , ⟨"kitten_save_core_to_top",        [i64, i32],           [i32],   kittenSaveCoreToTopSpec,
    true⟩
  , ⟨"kitten_solve",                   [i64, i64],           [i64],   kittenSolveFullSpec,
    true⟩
  , ⟨"kitten_flip_literal",            [i64, i32],           [.bool], kittenFlipLiteralFullSpec,
    true⟩ ]

/-- Canonical `2`-row `SpecEntry` table for the K3 shrink/shuffle extensions
(`Src.Kitten.k3_fns`). -/
@[expose] def k3Specs : List SpecEntry :=
  [ ⟨"kitten_shrink_to_clausal_core", [i64, i32, i32, i32], [i32],
      kittenShrinkToClausalCoreSpec, true⟩
  , ⟨"kitten_shuffle_clauses",        [i64, i64],           [],
      kittenShuffleClausesSpec,      true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Kitten
