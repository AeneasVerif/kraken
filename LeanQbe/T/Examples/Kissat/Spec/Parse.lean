/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_activate_literal
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_clause
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_tumble_finish
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body_impl
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Parse` (`Spec.Parse`)

Re-exports all `5` per-function `Parse` contracts and defines `specs : List SpecEntry` matching
`Src.Parse.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Parse.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_activate_literal", [i64, i32], [], activateLiteralSpec, true⟩
  , ⟨"kissat_parse_clause", [i64, i64], [i64], parseClauseSpec, true⟩
  , ⟨"kissat_tumble_finish", [i64], [], tumbleFinishSpec, true⟩
  , ⟨"kissat_parse_dimacs_body_impl", [i64, i64], [i64], parseDimacsBodyImplSpec, true⟩
  , ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], parseDimacsBodySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Parse
