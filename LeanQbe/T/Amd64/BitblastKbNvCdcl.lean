/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon
import LeanQbe.T.Amd64.Examples.BenchWindow

/-!
# Concrete x86-64 Non-Vacuity CDCL Run for `kbCert` (`Amd64.BitblastKbNvCdcl`)

Zero-recompilation x64 machine-code CDCL non-vacuity run on `bv2XorTwice` (`20#64`,
`confl = 3, decs = 3, learned = 4, incons = 0`) delegated to `KbNvCommon.kb_nv_cdcl_run_of_cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastKbNvCdcl

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.BitblastPlanFidelity
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon

/-- Concrete x86-64 CDCL non-vacuity run on `KLinked.kbCert.host` returning `%rax = 20#64`
with full `bvCdclPostMem` counter, DIMACS output, and stack exit frame guarantees. -/
theorem kb_x64_nv_cdcl_run :
    Eventually (x64Target.mach.step kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (bvCdclPostMem ⋆ x64Target.Exit x64Init.sp0 (kbCert.bound "bv_solve_bytes") ⋆ emp)
          (x64Target.mach.mem (x64Target.mach.data st)))
      (x64Target.mach.mkState
        (x64Init.initState (kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (x64Target.mach.labelAddr kbCert.host "bv_solve_bytes")) :=
  kb_nv_cdcl_run_of_cert kbCert x64Init16K kb_x64_legalSigAll kb_x64_bound_le
    (by rw [bvCdclSlabBytes_length]; decide) (by decide)

end LeanQbe.T.Amd64.BitblastKbNvCdcl
