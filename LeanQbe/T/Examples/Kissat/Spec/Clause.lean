/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Clause` (`Spec.Clause`)

Re-exports all `5` per-function `Clause` contracts and defines `specs` matching `Src.Clause.fns`
1-to-1 (`0` theorems, `0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Clause.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩
  , ⟨"kissat_new_binary_clause_impl", [i64, i32, i32], [i64], addBinSpec, true⟩
  , ⟨"kissat_new_binary_clause_raw", [i64, i32, i32], [i64], addBinRawSpec, true⟩
  , ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64], addBinTopSpec, true⟩
  , ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Clause
