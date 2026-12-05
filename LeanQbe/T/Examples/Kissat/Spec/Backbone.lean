/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_count_watches
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Backbone` (`Spec.Backbone`)

Re-exports all `8` per-function `Backbone` contracts and defines `specs` in exact 1-to-1 row
order matching `Src.Backbone.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T

/-- Canonical `8`-row `SpecEntry` table matching `Src.Backbone.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_schedule_backbone_candidates", [i64],           [i64],
      scheduleBackboneCandidatesSpec, true⟩
  , ⟨"kissat_keep_backbone_candidates",     [i64, i64],      [],
      keepBackboneCandidatesSpec, true⟩
  , ⟨"kissat_backbone_backtrack",           [i64, i64, i64], [],
      backboneBacktrackSpec, true⟩
  , ⟨"kissat_backbone_propagate",           [i64, i64, .bool], [.bool],
      backbonePropagateSpec, true⟩
  , ⟨"kissat_backbone_analyze",             [i64, i32, i32, i64], [i32],
      backboneAnalyzeSpec, true⟩
  , ⟨"kissat_backbone_round",               [i64, i64, .bool], [i64],
      backboneRoundSpec, true⟩
  , ⟨"kissat_binary_clauses_backbone",      [i64, i64],      [i64],
      binaryClausesBackboneSpec, true⟩
  , ⟨"kissat_count_watches",                [i64, i32],      [i64],
      countWatchesSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Backbone
