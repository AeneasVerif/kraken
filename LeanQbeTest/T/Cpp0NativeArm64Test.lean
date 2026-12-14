/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Cpp0NativeDualCommon
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Cpp0NativeDualCommon
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AArch64 `byteSem` Native Realization of a C++0 Program (`Cpp0NativeArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, all private imports per M6,
`<= std3`, `0` `@[extern]`) instantiating `Cpp0NativeDualCommon` onto `Arm64.Native.byteSem`:
1. Certifies AAPCS64 AArch64 machine code for `native_cpp0_module` via `linked_seg_cert!`
   (`hints := live`, `compile := true`) and builds a closed host-free
   `Realization Arm64.Native.byteSem` with `abiClean` and `noLitAddr`.
2. Proves end-to-end `eval_arm64_end_to_end`, `eval_arm64_consistent`, `eval_arm64_exists_run`,
   and `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpp0NativeArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbeTest.T.Cpp0NativeDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "Cpp0NativeArm64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! cpp0Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean native_cpp0_module
  (hints := live) (chunkSize := 1) (compile := true)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check cpp0Arm64Img := (LeanQbe.T.LinkedCert.code cpp0Arm64Cert)
  exports ["cpp0_native_eval"]

theorem cpp0Arm64Cert_abiClean : abiClean cpp0Arm64Cert.code = true := by t_kernel_rfl

theorem cpp0Arm64Cert_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + cpp0Arm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf cpp0Arm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AArch64 `byteSem` realization (zero `hbuild` hypothesis!). -/
noncomputable def cpp0Arm64Real : Realization byteSem cpp0Unit :=
  realizeLinked cpp0Unit cpp0Arm64Cert (by decide) cpp0Arm64Img.image cpp0Exports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat cpp0Arm64Img.core))
    (AsmV2.ImageCheck.imageHostOf cpp0Arm64Img.core)
    cpp0Arm64Img.hosts cpp0Arm64Cert_abiClean cpp0Arm64Cert_noLitAddr

/-- End to end on AArch64 `byteSem`: every machine run of the C++0 function returns `evalSpec x`. -/
theorem eval_arm64_end_to_end (x : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : evalDom x ins = true)
    (r : cpp0Arm64Img.image.Returns byteSem "cpp0_native_eval" (evalAbi x) ins obs) :
    obs.rc = evalSpec x.toBitVec :=
  eval_end_to_end_of cpp0Arm64Real List.mem_cons_self x hdom r

/-- Consistency: no contract of `cpp0_native_eval` is vacuous on AArch64 `byteSem`. -/
theorem eval_arm64_consistent (x : UInt64) :
    ¬ QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (fun _ _ => False) :=
  eval_consistent_of cpp0Arm64Real List.mem_cons_self x

/-- Totality: AArch64 `byteSem` has a real machine run returning `evalSpec x`. -/
theorem eval_arm64_exists_run (x : UInt64) :
    ∃ obs, cpp0Arm64Img.image.Returns byteSem "cpp0_native_eval" (evalAbi x) #[] obs ∧
      obs.rc = evalSpec x.toBitVec :=
  eval_exists_run_of cpp0Arm64Real List.mem_cons_self x

#assert_std3 eval_wp
#assert_std3 eval_callSpec
#assert_std3 cpp0Arm64Cert_abiClean
#assert_std3 cpp0Arm64Cert_noLitAddr
#assert_std3 eval_arm64_end_to_end
#assert_std3 eval_arm64_consistent
#assert_std3 eval_arm64_exists_run

end LeanQbeTest.T.Cpp0NativeArm64Test
