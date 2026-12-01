module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Asm.CodeBlob
import LeanQbe.T.Arm64.AsmV2.NativeBridge
import LeanQbe.T.Examples.LratBytes
import LeanQbe.Claims.Arm64.AsmV2
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Asm.CodeBlob
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.NativeBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 `Arm64/AsmV2` Native Bridge Tests (`AsmV2NativeBridgeArm64Test`)

Regression tests for the external-ISA AArch64 `Arm64/AsmV2` (`148` official Arm `ISA_A64_xml`
rows) -> `LeanQbe.T.Native.Spec` bridge and `LeanQbe.Claims.Arm64.AsmV2` (`<= std3`, `0` legacy
`Arm64/Asm/*`, `0` x86-64 leakage, `0` `@[extern]`/`unsafe`):
1. Propositional `CodeImage.hasValidEntry` / `CodeBlob` non-emptiness & digest verification for
   `lratBuildArm64V2`.
2. Operational `Arm64Steps` accepting (`1#64` -> `cnf.Unsat`) & rejecting (`0#64`) `Returns`
   witnesses, `NonVacuous`, and `domOk` consistency / totality for `lratArm64V2Proc`.
3. Live `MetaM` checks (`assembleArm64CodeImage` on `lratBytesModule.fns`, `CodeImage.checkValid`,
   non-empty `CodeBlob`, FNV-1a-64 `verifyDigest`, `checkAllowedAxioms`, and
   `checkNoForbiddenMods` rejecting x86-64 and legacy `Arm64.Asm.*`) plus `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmV2NativeBridgeArm64Test

open Lean Lean.Meta Std.Sat
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LratBytes
open LeanQbeTest.T.Common.AxiomAudit

/-- Every successful `lratBuildArm64V2` build yields a non-empty digest-verified `CodeBlob` and
a valid entry for `"lrat_check_bytes"` in `CodeImage`. -/
theorem lratArm64V2_codeBlob_and_entry (img : CodeImage)
    (hbuild : lratBuildArm64V2 = .ok img) :
    0 < (CodeBlob.mkChecked .aarch64 img.text).bytes.size ∧
    (CodeBlob.mkChecked .aarch64 img.text).verifyDigest = true ∧
    img.hasValidEntry "lrat_check_bytes" = true := by
  obtain ⟨_, _, _, _, hsz, _, _, hcov⟩ :=
    assembleArm64CodeImage_spec {} ["lrat_check_bytes"]
      LeanQbe.T.Arm64.LratBytes.lratCert.code img hbuild
  refine ⟨by simpa [CodeBlob.mkChecked] using hsz,
    CodeBlob.verifyDigest_mkChecked .aarch64 img.text,
    (CodeImage.hasValidEntry_iff img "lrat_check_bytes").mpr (hcov "lrat_check_bytes" (by simp))⟩

/-- Operational accepting witness (`X0 = 1#64`) certifies DIMACS UNSAT via `VerifiedProc`. -/
theorem lratArm64V2_unsat_from_returns (img : CodeImage)
    (hbuild : lratBuildArm64V2 = .ok img) :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    (lratArm64V2Proc img hbuild).post_of_returns lratDom_nvAccept
      (lratArm64V2_returns_accept img hbuild)
  exact hpost.2 rfl (by simp)

/-- Operational rejecting witness (`X0 = 0#64`) satisfies `lratPost`. -/
theorem lratArm64V2_reject_post (img : CodeImage) (hbuild : lratBuildArm64V2 = .ok img) :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  (lratArm64V2Proc img hbuild).post_of_returns lratDom_nvReject
    (lratArm64V2_returns_reject img hbuild)

/-- Non-vacuity, `False`-impossibility, per-input consistency, and totality for
`lratArm64V2Proc`. -/
theorem lratArm64V2_nonVacuous_and_consistent (img : CodeImage)
    (hbuild : lratBuildArm64V2 = .ok img) :
    (lratArm64V2Proc img hbuild).NonVacuous ∧
    ¬ (lratArm64V2Proc img hbuild).image.Spec (lratArm64V2Proc img hbuild).sem
        (lratArm64V2Proc img hbuild).domOk (lratArm64V2Proc img hbuild).entry
        (lratArm64V2Proc img hbuild).abi (fun _ _ => False) ∧
    ¬ (lratArm64V2Proc img hbuild).image.Spec (lratArm64V2Proc img hbuild).sem
        (lratArm64V2Proc img hbuild).domOk (lratArm64V2Proc img hbuild).entry
        (lratArm64V2Proc img hbuild).abi
        (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes]) ∧
    ∃ rc, (lratArm64V2Proc img hbuild).image.Returns (lratArm64V2Proc img hbuild).sem
        "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] rc ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] rc :=
  ⟨lratArm64V2Proc_nonVacuous img hbuild,
   VerifiedProc.not_vacuous_of_nonVacuous (lratArm64V2Proc_nonVacuous img hbuild),
   (lratArm64V2Proc img hbuild).domOk_consistent lratDom_nvAccept,
   (lratArm64V2Proc img hbuild).exists_returns_of_domOk lratDom_nvAccept⟩

run_meta do
  let lratDirs ← match Driver.compileFns LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget
      lratBytesModule.fns with
    | .ok ds => pure ds
    | .error e => throwError "lratBytes arm64 compileFns failed: {e}"
  let img ← match assembleArm64CodeImage {} ["lrat_check_bytes"] lratDirs with
    | .ok i => pure i
    | .error e => throwError "assembleArm64CodeImage failed: {e}"
  if img.arch != .aarch64 then
    throwError "expected .aarch64 arch"
  if (img.checkValid ["lrat_check_bytes"]).isOk != true then
    throwError "assembleArm64CodeImage checkValid failed"
  let blob := CodeBlob.mkChecked .aarch64 img.text
  if blob.bytes.size == 0 || !blob.verifyDigest then
    throwError "assembleArm64CodeImage CodeBlob non-emptiness/digest check failed"
  checkAllowedAxioms
    [ ``LeanQbe.T.Arm64.AsmV2.NativeBridge.assembleArm64CodeImage_spec
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild_loaded
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2_hostSpec_of_fnSpec
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2_linkedCert_native_spec
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2_linkedCertScc_native_spec
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.lratBuildArm64V2_sound
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.lratArm64V2_returns_accept
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.lratArm64V2_returns_reject
    , ``LeanQbe.T.Arm64.AsmV2.NativeBridge.lratArm64V2Proc_nonVacuous
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64V2_codeBlob_and_entry
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64V2_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64V2_reject_post
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64V2_nonVacuous_and_consistent
    ]
  let env ← getEnv
  checkNoForbiddenMods "AsmV2NativeBridgeArm64Test" env.header.moduleNames
    (fun m => isForbiddenX64Mod m || isForbiddenVecMod m || isForbiddenVllMod m ||
      modContains m "Arm64.Asm.")
  IO.println ("OK (AsmV2NativeBridgeArm64Test): assembleArm64CodeImage checkValid, " ++
    s!"CodeBlob size={blob.bytes.size}, accept/reject Returns, axioms PASS")

#print axioms lratArm64V2_codeBlob_and_entry
#print axioms lratArm64V2_unsat_from_returns
#print axioms lratArm64V2_reject_post
#print axioms lratArm64V2_nonVacuous_and_consistent

end LeanQbeTest.T.AsmV2NativeBridgeArm64Test
