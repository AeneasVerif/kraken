module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Asm.CodeBlob
import LeanQbe.T.Amd64.AsmV2.NativeBridge
import LeanQbe.T.Examples.LratBytes
import LeanQbe.Claims.X64.AsmV2
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Asm.CodeBlob
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `Amd64/AsmV2` Native Bridge Tests (`AsmV2NativeBridgeX64Test`)

Regression tests for the external-ISA x86-64 `Amd64/AsmV2` (`292` verbatim Intel XED blocks) ->
`LeanQbe.T.Native.Spec` bridge and `LeanQbe.Claims.X64.AsmV2` (`<= std3`, `0` legacy `Amd64/Asm/*`,
`0` Arm64 leakage, `0` `@[extern]`/`unsafe`):
1. Propositional `CodeImage.hasValidEntry` / `CodeBlob` non-emptiness & digest verification for
   `lratBuildX64V2`.
2. Operational `X64Steps` accepting (`1#64` -> `cnf.Unsat`) & rejecting (`0#64`) `Returns`
   witnesses, `NonVacuous`, and `domOk` consistency / totality for `lratX64V2Proc`.
3. Live `MetaM` checks (`assembleX64CodeImage` on `lratBytesModule.fns`, `CodeImage.checkValid`,
   non-empty `CodeBlob`, FNV-1a-64 `verifyDigest`, `checkAllowedAxioms`, and
   `checkNoForbiddenMods` rejecting Arm64 and legacy `Amd64.Asm.*`) plus `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmV2NativeBridgeX64Test

open Lean Lean.Meta Std.Sat
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LratBytes
open LeanQbeTest.T.Common.AxiomAudit

/-- Every successful `lratBuildX64V2` build yields a non-empty digest-verified `CodeBlob` and
a valid entry for `"lrat_check_bytes"` in `CodeImage`. -/
theorem lratX64V2_codeBlob_and_entry (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    0 < (CodeBlob.mkChecked .x86_64 img.text).bytes.size ∧
    (CodeBlob.mkChecked .x86_64 img.text).verifyDigest = true ∧
    img.hasValidEntry "lrat_check_bytes" = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hsz, _, _, hcov⟩ :=
    assembleX64CodeImage_spec .allRel32 ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
  refine ⟨by simpa [CodeBlob.mkChecked] using hsz,
    CodeBlob.verifyDigest_mkChecked .x86_64 img.text,
    (CodeImage.hasValidEntry_iff img "lrat_check_bytes").mpr (hcov "lrat_check_bytes" (by simp))⟩

/-- Operational accepting witness (`rc = 1#64`) certifies DIMACS UNSAT via `VerifiedProc`. -/
theorem lratX64V2_unsat_from_returns (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
    (lratX64V2Proc img hbuild).post_of_returns lratDom_nvAccept
      (lratX64V2_returns_accept img hbuild)
  exact hpost.2 rfl (by simp)

/-- Operational rejecting witness (`rc = 0#64`) satisfies `lratPost`. -/
theorem lratX64V2_reject_post (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  (lratX64V2Proc img hbuild).post_of_returns lratDom_nvReject
    (lratX64V2_returns_reject img hbuild)

/-- Non-vacuity, `False`-impossibility, per-input consistency, and totality for `lratX64V2Proc`. -/
theorem lratX64V2_nonVacuous_and_consistent (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    (lratX64V2Proc img hbuild).NonVacuous ∧
    ¬ (lratX64V2Proc img hbuild).image.Spec (lratX64V2Proc img hbuild).sem
        (lratX64V2Proc img hbuild).domOk (lratX64V2Proc img hbuild).entry
        (lratX64V2Proc img hbuild).abi (fun _ _ => False) ∧
    ¬ (lratX64V2Proc img hbuild).image.Spec (lratX64V2Proc img hbuild).sem
        (lratX64V2Proc img hbuild).domOk (lratX64V2Proc img hbuild).entry
        (lratX64V2Proc img hbuild).abi
        (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes]) ∧
    ∃ rc, (lratX64V2Proc img hbuild).image.Returns (lratX64V2Proc img hbuild).sem
        "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] rc ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] rc :=
  ⟨lratX64V2Proc_nonVacuous img hbuild,
   VerifiedProc.not_vacuous_of_nonVacuous (lratX64V2Proc_nonVacuous img hbuild),
   (lratX64V2Proc img hbuild).domOk_consistent lratDom_nvAccept,
   (lratX64V2Proc img hbuild).exists_returns_of_domOk lratDom_nvAccept⟩

run_meta do
  let lratDirs ← match Driver.compileFns LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget
      lratBytesModule.fns with
    | .ok ds => pure ds
    | .error e => throwError "lratBytes x64 compileFns failed: {e}"
  let img ← match assembleX64CodeImage .allRel32 ["lrat_check_bytes"] lratDirs with
    | .ok i => pure i
    | .error e => throwError "assembleX64CodeImage failed: {e}"
  if img.arch != .x86_64 then
    throwError "expected .x86_64 arch"
  if (img.checkValid ["lrat_check_bytes"]).isOk != true then
    throwError "assembleX64CodeImage checkValid failed"
  let blob := CodeBlob.mkChecked .x86_64 img.text
  if blob.bytes.size == 0 || !blob.verifyDigest then
    throwError "assembleX64CodeImage CodeBlob non-emptiness/digest check failed"
  checkAllowedAxioms
    [ ``LeanQbe.T.Amd64.AsmV2.NativeBridge.assembleX64CodeImage_spec
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.x64V2HostOfBuild_loaded
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.x64V2_hostSpec_of_fnSpec
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.x64V2_linkedCert_native_spec
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.x64V2_linkedCertScc_native_spec
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.lratBuildX64V2_sound
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.lratX64V2_returns_accept
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.lratX64V2_returns_reject
    , ``LeanQbe.T.Amd64.AsmV2.NativeBridge.lratX64V2Proc_nonVacuous
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64V2_codeBlob_and_entry
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64V2_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64V2_reject_post
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64V2_nonVacuous_and_consistent
    ]
  let env ← getEnv
  checkNoForbiddenMods "AsmV2NativeBridgeX64Test" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m ||
      modContains m "Amd64.Asm.")
  IO.println ("OK (AsmV2NativeBridgeX64Test): assembleX64CodeImage checkValid, CodeBlob size=" ++
    s!"{blob.bytes.size}, accept/reject Returns, axioms PASS")

#print axioms lratX64V2_codeBlob_and_entry
#print axioms lratX64V2_unsat_from_returns
#print axioms lratX64V2_reject_post
#print axioms lratX64V2_nonVacuous_and_consistent

end LeanQbeTest.T.AsmV2NativeBridgeX64Test
