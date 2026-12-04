/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon
import LeanQbe.T.Arm64.Examples.BenchWindow

/-!
# Concrete AAPCS64 Non-Vacuity Run for Plan-Inlined `kbCert` (`Arm64.BitblastKbNv`)

Executes `KLinked.kbCert.host` on concrete `nvAbsorp` (`bv1Absorp`) returning `20#64`
via `KbNvCommon.kb_nv_absorp_run_of_cert` and `arm64BenchAbiWindow 2048 16384`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.BitblastKbNv

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.BitblastPlanFidelity
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon

/-- Concrete Arm64 non-vacuity run on `KLinked.kbCert.host` proving `bv_solve_bytes` halts
at `armInit.ra0` with `x0 = 20#64` (`nvAbsorpBytes` UNSAT). -/
theorem kb_arm64_nv_absorp_run :
    have args :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (armTarget.mach.step kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64, i64, i64])
          (kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (armTarget.mach.labelAddr kbCert.host "bv_solve_bytes")) :=
  kb_nv_absorp_run_of_cert (arm64ArchTargetWindow 2048 16384) kbCert
    kb_arm64_legalSigAll kb_arm64_bound_le (by rw [nvAbsorpSlabBytes_length]; decide)

end LeanQbe.T.Arm64.BitblastKbNv
