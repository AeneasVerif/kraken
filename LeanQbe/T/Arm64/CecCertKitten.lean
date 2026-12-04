/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecCert
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Arm64.Examples.BenchWindow

/-!
# Concrete AAPCS64 Tier-1 Kitten Non-Vacuity Run for `cecCert` (`Arm64.CecCertKitten`)

Delegates `cec_arm64_nv_kitten_run` (`532,524 B` slab, zero Kissat calls) to
`CecCertCommon.cec_nv_kitten_run_of_target` over `arm64ArchTargetWindow 4096 1048576`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecCertKitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecCert
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.Build.Arm64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- Concrete Arm64 Tier-1 Kitten non-vacuity run on `Linked.cecCert.host` returning `20#64`,
`MiterEquiv`, and `nvKittenEvidence` with intact exit frame. -/
theorem cec_arm64_nv_kitten_run :
    have args := (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (armTarget.mach.step cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', nvKittenEvidence m' ∧
          (Eq m' ⋆
            region (4096#64 - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes") ⋆ emp) st.data.dmem)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (armTarget.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_kitten_run_of_target (arm64ArchTargetWindow 4096 1048576) cecCert
    cec_arm64_legalSigAll cec_arm64_bound_le (by rw [nvKSlabBytes_length]; decide)

end LeanQbe.T.Arm64.CecCertKitten
