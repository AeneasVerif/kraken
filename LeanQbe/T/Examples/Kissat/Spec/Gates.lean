/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Gates` (`Spec.Gates`)

Re-exports all `10` per-function gate-extraction & BVE-heap contracts and
defines `specs` in exact 1-to-1 row order matching `Src.Gates.fns` (`0` `Src.*` imports,
`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T

/-- Canonical `10`-row `SpecEntry` table matching `Src.Gates.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
      findEquivalenceGateDirSpec, true⟩
  , ⟨"kissat_eliminate_variable_score", [i64, i32], [i64],
      eliminateVariableScoreSpec, true⟩
  , ⟨"kissat_elim_heap_up", [i64, i64, i32], [],
      elimHeapUpSpec, true⟩
  , ⟨"kissat_elim_heap_down", [i64, i64, i32], [],
      elimHeapDownSpec, true⟩
  , ⟨"kissat_elim_heap_push", [i64, i64, i32], [i64],
      elimHeapPushSpec, true⟩
  , ⟨"kissat_bve_elim_clause", [i64, i32, i32], [],
      bveElimClauseSpec, true⟩
  , ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateSpec, true⟩
  , ⟨"kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool],
      bveGetTernaryClauseSpec, true⟩
  , ⟨"kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseSpec, true⟩
  , ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Gates