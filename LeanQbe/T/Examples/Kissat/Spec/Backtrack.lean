/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_after_conflict

/-!
# Canonical Upward-Only Specification Hub for `Backtrack` (`Spec.Backtrack`)

Re-exports all `7` per-function canonical small-footprint specifications and defines `specs`
matching `Src.Backtrack.fns` 1-to-1 (`0` theorems, `0` `Src.*` imports, `0` `Proof.*` imports,
`0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T

/-- Canonical `7`-row `SpecEntry` table matching `Src.Backtrack.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
  , ⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩
  , ⟨"kissat_update_target_and_best_phases", [i64], [], updateTargetAndBestPhasesSpec, true⟩
  , ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
      backtrackWithoutUpdatingPhasesSpec, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
  , ⟨"kissat_backtrack_after_conflict", [i64, i64], [], backtrackAfterConflictSpec, true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
