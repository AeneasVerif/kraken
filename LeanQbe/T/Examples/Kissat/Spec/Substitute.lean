/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_tarjan_pop_scc
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_determine_representatives
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_eliminate_vars
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute

/-!
# Canonical Upward-Only Specification Hub for `Substitute` (`Spec.Substitute`)

Re-exports all `6` per-function `Substitute` contracts and defines `specs : List SpecEntry`
matching `Src.Substitute.fns` 1-to-1 (`0` theorems, `0` `Src.*` imports, `0` `Proof.*` imports,
`0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open LeanQbe.T

/-- Canonical `6`-row `SpecEntry` table aligned 1-to-1 with `Src.Substitute.fns`. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"kissat_tarjan_pop_scc", [i64, i32, i32, i32], [.bool], tarjanPopSccSpec, true⟩
  , ⟨"kissat_determine_representatives", [i64], [i64], tarjanSccSpec, true⟩
  , ⟨"kissat_substitute_eliminate_vars", [i64, i64], [.bool], substElimVarsSpec, true⟩
  , ⟨"kissat_substitute_binaries", [i64], [.bool], substBinsSpec, true⟩
  , ⟨"kissat_substitute_clauses", [i64], [.bool], substClausesSpec, true⟩
  , ⟨"kissat_substitute", [i64], [i64], substituteSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Substitute
