/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Examples.Kissat.Proof.FullNvPhp

/-!
# AAPCS64 Arm64 `PHP(3,2)` Non-Vacuity Certificate (`Arm64.KissatFidelityNvPhp`)

Lifts the kernel-verified `PHP(3,2)` (`p cnf 6 9`, `0` unit clauses, `¬ UnitUnsatTrace`,
refuted by `kissat_lucky` with `conflicts = 0`) witness from `Proof.FullNvPhp` onto
`Build.Arm64.Full.fullCert.host` via `fullCert.eventually_ret1_sep_i64_inlinePlan` and
`php_moduleOk`, proving `run_unsat_php` (`X0 = 20#64`, `phpCnf.Unsat`, and preserved
`bytes ⋆ region` heap).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityNvPhp

open Std Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.KissatFidelity
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Proof.FullNvPhp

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
  fullCert.eventually_ret1_sep_i64_inlinePlan armInit phpEnv php_moduleOk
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

end LeanQbe.T.Arm64.KissatFidelityNvPhp
