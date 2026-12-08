/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Arm64.CecCert
import LeanQbe.Claims.Arm64.Cec
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Smoke & Axiom Checks for AAPCS64 Arm64 SAT-Only CEC v2 Certificate (`CecCertArm64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecCertArm64Test

open LeanQbe.T.Arm64.CecCert
open LeanQbe.T.Examples.Cec.Build.Arm64

example : EmitData.fns.length = 556 := by t_kernel_rfl
example : EmitData.hints.length = 556 := by t_kernel_rfl
example : EmitData.fns.length = EmitData.hints.length := by t_kernel_rfl
example : Linked.cecMod.externs = [] := rfl

#check @cec_arm64_legalSigAll
#check @cec_arm64_bound_le
#check @cec_arm64_bound_eq
#check @cec_arm64_bound_le_2048
#check @cec_arm64_bounds_le
#check @cec_arm64_emit_eq
#check @cec_arm64_fnSpec
#check @cec_arm64_sound_of_host
#check @cec_arm64_accept_sound
#check @cec_arm64_cex_sound
#check @cec_arm64_nv_accept_run
#check @cec_arm64_nv_cex_run


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``cec_arm64_legalSigAll, ``cec_arm64_bound_le, ``cec_arm64_bound_eq, ``cec_arm64_emit_eq,
  ``cec_arm64_fnSpec, ``cec_arm64_sound_of_host, ``cec_arm64_accept_sound, ``cec_arm64_cex_sound,
  ``cec_arm64_nv_accept_run, ``cec_arm64_nv_cex_run]
end LeanQbeTest.T.CecCertArm64Test
