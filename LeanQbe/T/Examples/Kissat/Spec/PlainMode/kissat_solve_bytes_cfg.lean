/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PlainMode.Base

/-!
# Specification of `kissat_solve_bytes_cfg` (`Spec.PlainMode.kissat_solve_bytes_cfg`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.PlainMode

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Solver

/-- End-to-end dual SAT+UNSAT contract for `kissat_solve_bytes_cfg(cnf_ptr, cnf_len, work_ptr,
work_len, fuel, cfg_id)` covering both `cfgIdDefault` (`0#64`) and `cfgIdPlain` (`1#64`). -/
@[expose] def solveBytesCfgDualSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, _cfg_id, ()) (cnfBytes, wlen) =>
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, cfg_id, ()) (cnfBytes, wlen) (r, ()) () =>
      SolveBytesCfgPostDual cnfBytes cnf_ptr work_ptr fuel cfg_id wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) _ () =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

end LeanQbe.T.Examples.Kissat.Spec.PlainMode
