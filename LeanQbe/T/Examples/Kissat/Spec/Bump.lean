/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores_impl
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_variable
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_score_increment
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_reassign_queue_stamps
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_queue_sift
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_sort_bump_queue
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed

/-!
# Canonical Upward-Only Specification Hub for `Bump` (`Spec.Bump`)

Re-exports all `9` per-function `Bump` contracts and defines `specs : List SpecEntry` matching
`Src.Bump.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open LeanQbe.T

/-- Canonical `9`-row `SpecEntry` table aligned 1-to-1 with `Src.Bump.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_rescale_scores_impl", [i64], [], rescaleScoresImplSpec, true⟩
  , ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩
  , ⟨"kissat_bump_variable", [i64, i32], [], bumpVariableSpec, true⟩
  , ⟨"kissat_bump_score_increment", [i64], [], bumpScoreIncrementSpec, true⟩
  , ⟨"kissat_reassign_queue_stamps", [i64], [], reassignQueueStampsSpec, true⟩
  , ⟨"kissat_move_to_front", [i64, i32], [], moveToFrontSpec, true⟩
  , ⟨"kissat_bump_queue_sift", [i64, i64, i64, i64, i64], [], bumpQueueSiftSpec, true⟩
  , ⟨"kissat_sort_bump_queue", [i64, i64], [], sortBumpQueueSpec, true⟩
  , ⟨"kissat_bump_analyzed", [i64, .bool], [], bumpAnalyzedSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Bump
