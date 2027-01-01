/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Cpp0NativeDualCommon
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Cpp0NativeDualCommon
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End x86-64 `byteSem` Native Realization of a C++0 Program (`Cpp0NativeX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, all private imports per M6,
`<= std3`, `0` `@[extern]`) instantiating `Cpp0NativeDualCommon` onto `Amd64.Native.byteSem`:
1. Certifies SysV x86-64 machine code for `native_cpp0_module` via `linked_seg_cert!`
   (`hints := live`, `compile := true`) and builds a closed host-free
   `Realization Amd64.Native.byteSem` with `abiClean` and `noBareRelLabel`.
2. Proves end-to-end `eval_x64_end_to_end`, `eval_x64_consistent`, `eval_x64_exists_run`,
   assembler buildability (`#guard buildX64Ok`), and `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpp0NativeX64Test

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Cpp0NativeDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "Cpp0NativeX64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! cpp0X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean native_cpp0_module
  (hints := live) (chunkSize := 1) (compile := true)

theorem cpp0X64Cert_abiClean : abiClean cpp0X64Cert.code = true := by t_kernel_rfl
theorem cpp0X64Cert_noBareRelLabel : noBareRelLabelProg cpp0X64Cert.code = true := by t_kernel_rfl

noncomputable def cpp0X64Real (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img) :
    Realization byteSem cpp0Unit :=
  realizeLinked cpp0Unit cpp0X64Cert (by decide) img cpp0Exports
    (ImageOk.of_build hbuild) _ (hostsImage_of_build _ _ _ _ hbuild)
    cpp0X64Cert_abiClean (noBareRelLabel_of_build _ _ _ _ hbuild cpp0X64Cert_noBareRelLabel)

/-- End to end on x86-64 `byteSem`: every machine run of the C++0 function returns `evalSpec x`. -/
theorem eval_x64_end_to_end (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) {ins : NativeInputs} {obs : NativeObs}
    (hdom : evalDom x ins = true)
    (r : img.Returns byteSem "cpp0_native_eval" (evalAbi x) ins obs) :
    obs.rc = evalSpec x.toBitVec :=
  eval_end_to_end_of (cpp0X64Real img hbuild) List.mem_cons_self x hdom r

/-- Consistency: no contract of `cpp0_native_eval` is vacuous on x86-64 `byteSem`. -/
theorem eval_x64_consistent (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) :
    ¬ QbeCallSpec cpp0Unit "cpp0_native_eval" (evalAbi x) (evalDom x) (fun _ _ => False) :=
  eval_consistent_of (cpp0X64Real img hbuild) List.mem_cons_self x

/-- Totality: x86-64 `byteSem` has a real machine run returning `evalSpec x` (`x = 0` & `x ≠ 0`). -/
theorem eval_x64_exists_run (img : CodeImage)
    (hbuild : assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Cert.code = .ok img)
    (x : UInt64) :
    ∃ obs, img.Returns byteSem "cpp0_native_eval" (evalAbi x) #[] obs ∧
      obs.rc = evalSpec x.toBitVec :=
  eval_exists_run_of (cpp0X64Real img hbuild) List.mem_cons_self x

/-- The x86-64 assembler accepts the certified code and exports `cpp0_native_eval` in bounds. -/
def cpp0X64Code : Kraken.X64.Program := chunksCode cpp0X64Cert.chunks

def buildX64Ok : Bool :=
  match assembleX64CodeImage .allRel32 cpp0Exports cpp0X64Code with
  | .ok img => img.hasValidEntry "cpp0_native_eval" &&
      img.arch == .x86_64 && decide (0 < img.text.size)
  | .error _ => false

#guard buildX64Ok

#assert_std3 eval_wp
#assert_std3 eval_callSpec
#assert_std3 cpp0X64Cert_abiClean
#assert_std3 cpp0X64Cert_noBareRelLabel
#assert_std3 eval_x64_end_to_end
#assert_std3 eval_x64_consistent
#assert_std3 eval_x64_exists_run

end LeanQbeTest.T.Cpp0NativeX64Test
