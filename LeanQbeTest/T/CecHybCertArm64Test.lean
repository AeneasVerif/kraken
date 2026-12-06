/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Arm64.CecHybCert
import LeanQbe.Claims.Arm64.CecHybrid

/-!
# Smoke & Axiom Checks for AAPCS64 Arm64 Hybrid CEC v2 Certificate (`CecHybCertArm64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecHybCertArm64Test

open LeanQbe.T.Arm64.CecHybCert
open LeanQbe.T.Examples.Cec.Build.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Arm64

example : HybEmitData.fns.length = 620 := by t_kernel_rfl
example : HybEmitData.hints.length = 620 := by t_kernel_rfl
example : HybEmitData.fns.length = HybEmitData.hints.length := by t_kernel_rfl
example : HybLinked.cecHybMod.externs = [LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern] := rfl
example : ALinked.baExt = [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)] := rfl

#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.armTarget_Defined_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.armTarget_FnSpec_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.MiterEquiv_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.MiterNonEquiv_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecWasmMem_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHybDescMem_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecCheckBytesHybridSpec_def
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_legalSigAll
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_le
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_eq
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bounds_le
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_emit_eq
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_fnSpec
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_accept_sound
#assert_std3 LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_cex_sound
#assert_std3 LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_sound_of_host

end LeanQbeTest.T.CecHybCertArm64Test
