/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon
import LeanQbe.T.Amd64.Examples.BenchWindow

/-!
# Concrete x86-64 Non-Vacuity Run for Plan-Inlined `kbCert` (`Amd64.BitblastKbNv`)

Executes `KLinked.kbCert.host` on concrete `nvAbsorp` (`bv1Absorp`) returning `20#64`
via `KbNvCommon.kb_nv_absorp_run_of_cert` and `x64BenchAbiWindow 2048 16384`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastKbNv

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.BitblastPlanFidelity
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
open LeanQbe.T.Examples.Bitblast.Build.Common.KbNvCommon

/-- Concrete x86-64 non-vacuity run on `KLinked.kbCert.host` proving `bv_solve_bytes` halts
at `x64Init.ra0` with `%rax = 20#64` (`nvAbsorpBytes` UNSAT). -/
theorem kb_x64_nv_absorp_run :
    have args :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (x64Target.mach.step kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64, i64, i64])
          (kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (x64Target.mach.labelAddr kbCert.host "bv_solve_bytes")) :=
  kb_nv_absorp_run_of_cert (x64ArchTargetWindow 2048 16384) kbCert
    kb_x64_legalSigAll kb_x64_bound_le (by rw [nvAbsorpSlabBytes_length]; decide)

end LeanQbe.T.Amd64.BitblastKbNv
