/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base

/-!
# Specification of `kissat_solve_bytes` (`Spec.Search.kissat_solve_bytes`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-- Canonical UNSAT-only + deterministic `UnitUnsatTrace` non-vacuity specification of
`kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_cap, fuel)`, re-exporting
`Spec.Solver.solveBytesSpec` (`Spec.UnsatPkg`). -/
abbrev solveBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  Solver.solveBytesSpec

theorem solveBytesSpec_xfree : Spec.XFree solveBytesSpec := by
  unfold solveBytesSpec Solver.solveBytesSpec FnContract.toSpec
  xfree

end LeanQbe.T.Examples.Kissat.Spec.Search
