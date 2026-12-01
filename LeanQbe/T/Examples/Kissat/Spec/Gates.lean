/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_xor_gate_pattern
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_xor_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Gates` (`Spec.Gates`)

Re-exports all `13` per-function gate-extraction contracts (`8` M7 + `5` M8) and defines `specs`
in exact 1-to-1 row order matching `Src.Gates.fns` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T

/-- Canonical `13`-row `SpecEntry` table matching `Src.Gates.fns` 1-to-1 (`8` M7 + `5` M8). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_find_equivalence_gate_fallback", [i64, i32, i32], [.bool],
      findEquivGateFallbackSpec, true⟩
  , ⟨"kissat_find_and_gate_fallback", [i64, i32, i32, i32], [.bool],
      findAndGateFallbackSpec, true⟩
  , ⟨"kissat_get_ternary_clause", [i64, i32, i32, i32], [.bool],
      getTernaryClauseSpec, true⟩
  , ⟨"kissat_match_ternary_clause_fallback", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseFallbackSpec, true⟩
  , ⟨"kissat_find_ite_gate_side_fallback", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideFallbackSpec, true⟩
  , ⟨"kissat_find_if_then_else_gate_fallback", [i64, i32, i32, i32], [.bool],
      findIfThenElseGateFallbackSpec, true⟩
  , ⟨"kissat_xor_gate_pattern", [i64, i32, i32, i32], [i32],
      xorGatePatternSpec, true⟩
  , ⟨"kissat_find_xor_gate", [i64, i32, i32, i32], [.bool],
      findXorGateSpec, true⟩
  , ⟨"kissat_find_equivalence_gate", [i64, i32, i32], [.bool],
      findEquivalenceGateSpec, true⟩
  , ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateSpec, true⟩
  , ⟨"kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32],
      matchTernaryClauseSpec, true⟩
  , ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideSpec, true⟩
  , ⟨"kissat_find_if_then_else_gate", [i64, i32, i32, i32], [.bool],
      findIfThenElseGateSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Gates
