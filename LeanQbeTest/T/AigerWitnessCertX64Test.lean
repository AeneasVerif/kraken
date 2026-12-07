/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.AigerWitnessCert
import LeanQbe.Claims.X64.AigerWitness

/-!
# Smoke & Axiom Checks for SysV x64 AigerWitness Certificate (`AigerWitnessCertX64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AigerWitnessCertX64Test

open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Build.Amd64.Witness

example : aigWitnessModule.fns.length = 23 := rfl
example : aigWitnessModule.externs = [] := rfl
example : witCert.bounds.length = 23 := by t_kernel_rfl

#assert_std3 LeanQbe.Claims.X64.AigerWitness.x64Target_Defined_def
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_legalSigAll
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_bound_le
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_bound_eq
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_bounds_le
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_emit_eq
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_obj_sound
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_fnSpec
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_sound_of_host
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_valid_run
#assert_std3 LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_reject_run

end LeanQbeTest.T.AigerWitnessCertX64Test
