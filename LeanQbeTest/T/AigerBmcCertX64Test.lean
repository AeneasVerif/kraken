/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.AigerBmcCert
import LeanQbe.Claims.X64.AigerBmc

/-!
# Smoke & Axiom Checks for SysV x64 AigerBmc Certificate (`AigerBmcCertX64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AigerBmcCertX64Test

open LeanQbe.T.Examples.Cec.Build.Amd64.BmcEmitData
open LeanQbe.T.Examples.Cec.Build.Amd64.BmcLinked

example : fns.length = 580 := by t_kernel_rfl
example : hints.length = 580 := by t_kernel_rfl
example : bmcMod.externs = [] := rfl
example : bmcCert.bounds.length = 580 := by t_kernel_rfl

#assert_std3 LeanQbe.Claims.X64.AigerBmc.x64Target_Defined_def
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_legalSigAll
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_bound_le
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_bound_eq
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_bounds_le
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_emit_eq
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_obj_sound
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_fnSpec
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_sound_of_host
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_safe_kIndBase
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_safe_run
#assert_std3 LeanQbe.Claims.X64.AigerBmc.bmc_x64_nv_cex_run

end LeanQbeTest.T.AigerBmcCertX64Test
