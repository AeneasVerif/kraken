/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon
import LeanQbe.T.Arm64.Examples.BenchWindow

/-!
# Concrete AAPCS64 Non-Vacuity CDCL Run for `kbCert` (`Arm64.BitblastKbNvCdcl`)

Zero-recompilation Arm64 machine-code CDCL non-vacuity run on `bv2XorTwice` (`20#64`,
`confl = 4, decs = 3, learned = 4, incons = 1`) delegated to `KbNvCommon.kb_nv_cdcl_run_of_cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.BitblastKbNvCdcl

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.BitblastPlanFidelity
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon

/-- Concrete Arm64 CDCL non-vacuity run on `KLinked.kbCert.host` returning `x0 = 20#64`
with full `bvCdclPostMem` counter, DIMACS output, and stack exit frame guarantees. -/
theorem kb_arm64_nv_cdcl_run :
    Eventually (armTarget.mach.step kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (bvCdclPostMem ⋆ armTarget.Exit armInit.sp0 (kbCert.bound "bv_solve_bytes") ⋆ emp)
          (armTarget.mach.mem (armTarget.mach.data st)))
      (armTarget.mach.mkState
        (armInit.initState (kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (armTarget.mach.labelAddr kbCert.host "bv_solve_bytes")) :=
  kb_nv_cdcl_run_of_cert kbCert armInit16K kb_arm64_legalSigAll kb_arm64_bound_le
    (by rw [bvCdclSlabBytes_length]; decide) (by decide)

end LeanQbe.T.Arm64.BitblastKbNvCdcl
