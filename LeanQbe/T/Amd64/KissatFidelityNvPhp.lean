/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.KissatFidelity
public import LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp

/-!
# SysV x64 `PHP(3,2)` & SAT Non-Vacuity Certificate (`Amd64.KissatFidelityNvPhp`)

Lifts the kernel-verified `PHP(3,2)` (`p cnf 6 9`, `0` unit clauses, `¬ UnitUnsatTrace`,
refuted by `kissat_lucky` with `conflicts = 0`) and concrete SAT (`"p cnf 1 1\n1 0\n"`) witnesses
from `Proofs.FullNvPhp` onto `Build.Amd64.Full.fullCert.host` via
`fullCert.eventually_ret1_sep_i64_inlinePlan` and `php_moduleOk`, proving `run_unsat_php`
(`%rax = 20#64`, `phpCnf.Unsat`) and `run_sat` (`%rax = 10#64`, `¬ satCnf.Unsat ∧ ∃ α, Sat`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityNvPhp

open Std Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.KissatFidelity
open LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp

/-- Closed concrete-host SysV x86-64 `PHP(3,2)` UNSAT non-vacuity run on `fullCert.host`
(`%rax = 20#64`, `phpCnf.Unsat`, `6,144 B` workspace, `¬ UnitUnsatTrace`, solved by
`kissat_lucky` with `conflicts = 0`). -/
theorem run_unsat_php :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => phpCnf.Unsat ∧
            (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload phpBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
          phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  fullCert.eventually_ret1_sep_i64_inlinePlan x64Init phpEnv php_moduleOk
    fullSolveBytesFn_mem rfl (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).1
    (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).2
    phpEnv_noExit (m6NvPayload phpBytes)
    (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
      phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ())
    20#64
    (fun m' => phpCnf.Unsat ∧
      (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m')
    (by rw [m6NvPayload_length, m6NvWorkLen_eq, phpBytes_length]; decide)
    (by decide)
    phpEnv_witness
    (fun _ _ h => h)

/-- Closed concrete-host SysV x86-64 SAT non-vacuity run on `fullCert.host`
(`%rax = 10#64`, `¬ satCnf.Unsat ∧ ∃ α, satCnf.Sat α`, `6,144 B` workspace). -/
theorem run_sat :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
            (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload satBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
          satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  fullCert.eventually_ret1_sep_i64_inlinePlan x64Init phpEnv php_moduleOk
    fullSolveBytesFn_mem rfl (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).1
    (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).2
    phpEnv_noExit (m6NvPayload satBytes)
    (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
      satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ())
    10#64
    (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
      (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m')
    (by rw [m6NvPayload_length, m6NvWorkLen_eq, satBytes_length]; decide)
    (by decide)
    satEnv_witness
    (fun _ _ h => h)

end LeanQbe.T.Amd64.KissatFidelityNvPhp
