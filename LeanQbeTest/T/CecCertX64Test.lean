/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Amd64.CecCert
import LeanQbe.Claims.X64.Cec

/-!
# Smoke & Axiom Checks for SysV x64 SAT-Only CEC v2 Certificate (`CecCertX64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecCertX64Test

open LeanQbe.T.Amd64.CecCert
open LeanQbe.T.Examples.Cec.Build.Amd64

example : EmitData.fns.length = 519 := by t_kernel_rfl
example : EmitData.hints.length = 519 := by t_kernel_rfl
example : EmitData.fns.length = EmitData.hints.length := by t_kernel_rfl
example : Linked.cecMod.externs = [] := rfl

#check @cec_x64_legalSigAll
#check @cec_x64_bound_le
#check @cec_x64_bound_eq
#check @cec_x64_bound_le_2048
#check @cec_x64_bounds_le
#check @cec_x64_emit_eq
#check @cec_x64_fnSpec
#check @cec_x64_sound_of_host
#check @cec_x64_accept_sound
#check @cec_x64_cex_sound
#check @cec_x64_nv_accept_run
#check @cec_x64_nv_cex_run

#print axioms cec_x64_legalSigAll
#print axioms cec_x64_bound_le
#print axioms cec_x64_bound_eq
#print axioms cec_x64_emit_eq
#print axioms cec_x64_fnSpec
#print axioms cec_x64_sound_of_host
#print axioms cec_x64_accept_sound
#print axioms cec_x64_cex_sound
#print axioms cec_x64_nv_accept_run
#print axioms cec_x64_nv_cex_run

end LeanQbeTest.T.CecCertX64Test
