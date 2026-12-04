/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Amd64.Examples.BenchWindow

/-!
# Concrete x86-64 Tier-2 Kissat Fallback Non-Vacuity Run (`Amd64.CecNvTier2`)

Delegates `cec_x64_nv_tier2_kissat_run` (`xor6`, `560,160 B` slab) to
`CecCertCommon.cec_nv_tier2_run_of_cert` with `x64Init1M`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecNvTier2

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecCert
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Amd64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- Concrete x86-64 Tier-2 Kissat fallback non-vacuity run on `Linked.cecCert.host` returning
`20#64`, `MiterEquiv`, and `cecTier2PostMem` with intact exit frame. -/
theorem cec_x64_nv_tier2_kissat_run :
    Eventually (x64Target.mach.step cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m', cecTier2PostMem m' ∧
          (Eq m' ⋆ x64Target.Exit x64Init.sp0 (cecCert.bound "cec_check_bytes") ⋆ emp)
            (x64Target.mach.mem (x64Target.mach.data st)))
      (x64Target.mach.mkState
        (x64Init.initState (cecCert.bound "cec_check_bytes") cecTier2SlabBytes cecTier2Args)
        (x64Target.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_tier2_run_of_cert cecCert x64Init1M cec_x64_legalSigAll cec_x64_bound_le
    (by rw [cecTier2SlabBytes_length]; decide) (by decide)

end LeanQbe.T.Amd64.CecNvTier2
