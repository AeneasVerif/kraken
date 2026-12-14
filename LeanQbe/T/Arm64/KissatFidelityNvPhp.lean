/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon
public import LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp

/-!
# AAPCS64 Arm64 `PHP(3,2)` & SAT Non-Vacuity Certificate (`Arm64.KissatFidelityNvPhp`)

Lifts the kernel-verified `PHP(3,2)` (`p cnf 6 9`, `0` unit clauses, `¬ UnitUnsatTrace`,
refuted by `kissat_lucky` with `conflicts = 0`) and concrete SAT (`"p cnf 1 1\n1 0\n"`) witnesses
onto `Build.Arm64.Full.fullCert.host` via `Build.Common.FidelityNvCommon`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityNvPhp

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.KissatFidelity
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp

/-- Closed concrete-host AAPCS64 Arm64 `PHP(3,2)` UNSAT non-vacuity run on `fullCert.host`
(`X0 = 20#64`, `phpCnf.Unsat`, `6,144 B` workspace, `¬ UnitUnsatTrace`, solved by
`kissat_lucky` with `conflicts = 0`). -/
theorem run_unsat_php :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => phpCnf.Unsat ∧
            (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload phpBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
          phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_php_of_cert fullCert armInit (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem)
    (by decide)

/-- Closed concrete-host AAPCS64 Arm64 SAT non-vacuity run on `fullCert.host`
(`X0 = 10#64`, `¬ satCnf.Unsat ∧ ∃ α, satCnf.Sat α`, `6,144 B` workspace). -/
theorem run_sat :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 10#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
            (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload satBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
          satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_sat_of_cert fullCert armInit (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem) (by decide)

end LeanQbe.T.Arm64.KissatFidelityNvPhp
