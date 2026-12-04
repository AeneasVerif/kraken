/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecCert
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Arm64.Examples.BenchWindow

/-!
# Concrete AAPCS64 Tier-2 Kissat Fallback Non-Vacuity Run (`Arm64.CecNvTier2`)

Delegates `cec_arm64_nv_tier2_kissat_run` (`xor6`, `560,160 B` slab) to
`CecCertCommon.cec_nv_tier2_run_of_cert` with `armInit1M`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecNvTier2

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecCert
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Arm64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- Concrete Arm64 Tier-2 Kissat fallback non-vacuity run on `Linked.cecCert.host` returning
`20#64`, `MiterEquiv`, and `cecTier2PostMem` with intact exit frame. -/
theorem cec_arm64_nv_tier2_kissat_run :
    Eventually (armTarget.mach.step cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', cecTier2PostMem m' ∧
          (Eq m' ⋆ armTarget.Exit armInit.sp0 (cecCert.bound "cec_check_bytes") ⋆ emp)
            (armTarget.mach.mem (armTarget.mach.data st)))
      (armTarget.mach.mkState
        (armInit.initState (cecCert.bound "cec_check_bytes") cecTier2SlabBytes cecTier2Args)
        (armTarget.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_tier2_run_of_cert cecCert armInit1M cec_arm64_legalSigAll cec_arm64_bound_le
    (by rw [cecTier2SlabBytes_length]; decide) (by decide)

end LeanQbe.T.Arm64.CecNvTier2
