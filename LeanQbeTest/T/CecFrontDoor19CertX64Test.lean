/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.CecFrontDoor19Cert
import LeanQbe.Claims.X64.CecFrontDoor19

/-!
# Smoke & Axiom Checks for SysV x64 CecFrontDoor19 Certificate (`CecFrontDoor19CertX64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecFrontDoor19CertX64Test

open LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19EmitData
open LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor19Linked

example : fns.length = 584 := by t_kernel_rfl
example : hints.length = 584 := by t_kernel_rfl
example : cecFd19Mod.externs = [] := rfl
example : cecFd19Cert.bounds.length = 584 := by t_kernel_rfl

#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.x64Target_Defined_def
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_legalSigAll
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_bound_le
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_bound_eq
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_bounds_le
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_emit_eq
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_obj_sound
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_fnSpec
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_sound_of_host
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_accept_sound
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_comb_sound
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_cex_sound
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_hdr9_run
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_bjf_run
#assert_std3 LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_rst_run

end LeanQbeTest.T.CecFrontDoor19CertX64Test
