/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Amd64.Examples.BenchWindow

/-!
# Concrete x86-64 Tier-1 Kitten Non-Vacuity Run for `cecCert` (`Amd64.CecCertKitten`)

Delegates `cec_x64_nv_kitten_run` (`532,524 B` slab, zero Kissat calls) to
`CecCertCommon.cec_nv_kitten_run_of_target` over `x64ArchTargetWindow 4096 1048576`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecCertKitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecCert
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.Build.Amd64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- Concrete x86-64 Tier-1 Kitten non-vacuity run on `Linked.cecCert.host` returning `20#64`,
`MiterEquiv`, and `nvKittenEvidence` with intact exit frame. -/
theorem cec_x64_nv_kitten_run :
    have args := (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (x64Target.mach.step cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', nvKittenEvidence m' ∧
          (Eq m' ⋆
            region (4088#64 - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes" + 8) ⋆ emp) st.data.dmem)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (x64Target.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_kitten_run_of_target (x64ArchTargetWindow 4096 1048576) cecCert
    cec_x64_legalSigAll cec_x64_bound_le (by rw [nvKSlabBytes_length]; decide)

end LeanQbe.T.Amd64.CecCertKitten
