/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PlainMode.Base
public import LeanQbe.T.Examples.Kissat.Spec.PlainMode.kissat_solve_bytes_cfg

/-!
# Specification Hub for `Kissat.Src.PlainMode` (`Spec.PlainMode`)

Upward-only pure specification hub re-exporting `PlainOptions13Ok`, `SolveBytesCfgPostDual`,
`solveBytesCfgDualSpec`, and the public entry rows `entrySpecs` (`0` `: Spec` defs in hub,
`0` `theorem` decls, `0` `Src.*` or `Proofs.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.PlainMode

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Solver

/-- Public top-level plain-mode and preset-configured entry rows. -/
@[expose] def entrySpecs : List SpecEntry :=
  [ ⟨"kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64], solveBytesDualSpec, true⟩
  , ⟨"kissat_solve_bytes_cfg", [i64, i64, i64, i64, i64, i64], [i64], solveBytesCfgDualSpec, true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.PlainMode
