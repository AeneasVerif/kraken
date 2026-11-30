/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base

/-!
# Specification of `kissat_solve_bytes_seeded` (`Spec.Search.kissat_solve_bytes_seeded`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-- Seeded end-to-end UNSAT-only + deterministic `UnitUnsatTrace` non-vacuity specification of
`kissat_solve_bytes_seeded(cnf_ptr, cnf_len, work_ptr, work_cap, fuel, seed)` over read-only input
`bytes` and caller-owned mutable workspace `region` (via `Spec.UnsatPkg`). -/
@[expose] def solveBytesSeededSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, _seed, ()) (cnfBytes, wlen) =>
      Solver.SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) =>
      Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, _, ()) (cnfBytes, wlen) (r, ()) () =>
      Solver.SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) _ () =>
      Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

theorem solveBytesSeededSpec_xfree : Spec.XFree solveBytesSeededSpec := by
  unfold solveBytesSeededSpec FnContract.toSpec
  xfree

end LeanQbe.T.Examples.Kissat.Spec.Search
