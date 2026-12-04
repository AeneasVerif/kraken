/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Build.CertElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.CecHybCert
import LeanQbe.Claims.X64.CecHybrid

/-!
# Smoke & Axiom Checks for SysV x64 Hybrid CEC v2 Certificate (`CecHybCertX64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecHybCertX64Test

open LeanQbe.T.Amd64.CecHybCert
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Bitblast.Build.Amd64

example : HybEmitData.fns.length = 583 := by t_kernel_rfl
example : HybEmitData.hints.length = 583 := by t_kernel_rfl
example : HybEmitData.fns.length = HybEmitData.hints.length := by t_kernel_rfl
example : HybLinked.cecHybMod.externs = [LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern] := rfl
example : ALinked.baExt = [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)] := rfl

#assert_std3 LeanQbe.Claims.X64.CecHybrid.x64Target_Defined_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.x64Target_FnSpec_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.MiterEquiv_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.MiterNonEquiv_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecWasmMem_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHybDescMem_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecCheckBytesHybridSpec_def
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_legalSigAll
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_le
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_eq
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bounds_le
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_emit_eq
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_fnSpec
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_accept_sound
#assert_std3 LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_cex_sound
#assert_std3 LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_sound_of_host

end LeanQbeTest.T.CecHybCertX64Test
