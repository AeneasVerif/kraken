/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon
public import LeanQbe.T.Examples.Kissat.NvCdcl.FullNvCdcl

/-!
# AAPCS64 Arm64 `3v8c` Genuine-CDCL Non-Vacuity Certificate (`Arm64.KissatFidelityNvCdcl`)

Lifts the sharded kernel-verified `3v8c` (`p cnf 3 8`, `0` unit/binary clauses, `¬ UnitUnsatTrace`,
genuine CDCL search with `conflicts = 5 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`,
`inconsistent = 1`) witness onto `Build.Arm64.Full.fullCert.host` via
`Build.Common.FidelityNvCommon.run_unsat_cdcl_of_cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityNvCdcl

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Arm64 LeanQbe.T.Arm64.KissatFidelity
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.NvCdcl

/-- Closed concrete-host AAPCS64 Arm64 `3v8c` genuine-CDCL UNSAT non-vacuity run on `fullCert.host`
(`X0 = 20#64`, `cdclCnf.Unsat`, `6,144 B` workspace, `¬ UnitUnsatTrace`, `conflicts = 5 ≥ 1`,
`decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`, `inconsistent = 1`). -/
theorem run_unsat_cdcl :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64) ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_cdcl_of_cert fullCert armInit (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem)
    (by decide)

end LeanQbe.T.Arm64.KissatFidelityNvCdcl
