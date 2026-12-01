module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Asm.CodeBlob
import LeanQbe.T.Amd64.AsmV2.NativeBridge
import LeanQbe.T.Amd64.Examples.NativeLratBytes
import LeanQbe.T.Examples.LratBytes
import LeanQbe.Claims.X64.AsmV2
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Asm.CodeBlob
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Amd64.Examples.NativeLratBytes
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `Amd64/AsmV2` Native Bridge Tests (`AsmV2NativeBridgeX64Test`)

Regression tests for the external-ISA x86-64 `Amd64/AsmV2` (`292` verbatim Intel XED blocks) ->
`LeanQbe.T.Native.Spec` bridge, closed `NativeLratBytes`, and `LeanQbe.Claims.X64.AsmV2` (`<= std3`,
`0` legacy `Amd64/Asm/*`, `0` Arm64 leakage, `0` `@[extern]`/`unsafe`):
1. Propositional `CodeImage.hasValidEntry` / `CodeBlob` non-emptiness & digest verification for
   `NativeLratBytes.lratImg`.
2. Closed operational `X64Steps` RUP+del (`1#64`), non-RUP RAT (`1#64`), & rejecting (`0#64`)
   `Returns` witnesses, `domOk` consistency / totality for `lratReal` / `lratProc`.
3. Live `MetaM` checks (`assembleX64CodeImage` on `lratBytesModule.fns`, `CodeImage.checkValid`,
   non-empty `CodeBlob`, FNV-1a-64 `verifyDigest`, `checkAllowedAxioms`, and
   `checkNoForbiddenMods` rejecting Arm64 and legacy `Amd64.Asm.*`) plus `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmV2NativeBridgeX64Test

open Lean Lean.Meta Std.Sat
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Examples.NativeLratBytes LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbeTest.T.Common.AxiomAudit

/-- Closed `NativeLratBytes.lratImg` yields a non-empty digest-verified `CodeBlob` and a valid
entry for `"lrat_check_bytes"`. -/
theorem lratX64_codeBlob_and_entry :
    0 < (CodeBlob.mkChecked .x86_64 lratImg.text).bytes.size ∧
    (CodeBlob.mkChecked .x86_64 lratImg.text).verifyDigest = true ∧
    lratImg.hasValidEntry "lrat_check_bytes" = true := by
  have himgOk : ImageOk lratImg ["lrat_check_bytes"] := ImageOk.of_checkValidNat lratImg.valid
  have hpos : 0 < lratImg.text.size := by
    obtain ⟨_, _, hlt⟩ := himgOk.entry_ok "lrat_check_bytes" List.mem_cons_self
    omega
  refine ⟨by simpa [CodeBlob.mkChecked] using hpos,
    CodeBlob.verifyDigest_mkChecked .x86_64 lratImg.text,
    (CodeImage.hasValidEntry_iff lratImg "lrat_check_bytes").mpr
      (himgOk.entry_ok "lrat_check_bytes" List.mem_cons_self)⟩

/-- Closed operational RUP+del accepting witness (`rc = 1#64`) certifies DIMACS UNSAT. -/
theorem lratX64_unsat_from_returns :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
    CodeImage.post_of_returns (lratX64_spec 512) lratDom_nvAccept lratX64_returns_accept
  exact hpost.2 rfl (by simp)

/-- Closed operational non-RUP RAT accepting witness (`rc = 1#64`) certifies DIMACS UNSAT. -/
theorem lratX64_rat_unsat_from_returns :
    ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
    NativeProc.post_of_returns lratProc_x64_returns_rat_accept
  exact hpost.2 rfl (by rw [nvRatDimacsBytes_eq]; simp)

/-- Closed operational rejecting witness (`rc = 0#64`) satisfies `lratPost`. -/
theorem lratX64_reject_post :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  CodeImage.post_of_returns (lratX64_spec 512) lratDom_nvReject lratX64_returns_reject

/-- Closed consistency, `False`-impossibility, per-input consistency, and totality for
`lratReal`. -/
theorem lratX64_consistent_and_total :
    (¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False)) ∧
    (¬ lratImg.Spec (pinnedSem lratReal.host) (lratDom 512) "lrat_check_bytes"
        (lratAbi 512) (fun _ _ => False)) ∧
    (¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512)
        (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes])) ∧
    ∃ obs, lratImg.Returns (pinnedSem lratReal.host) "lrat_check_bytes"
        (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] obs ∧
      (lratProc 512).Returns #[nvDimacsBytes, nvLratAcceptBytes] obs ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] obs :=
  ⟨lratX64_consistent,
   CodeImage.not_spec_false_of_returns lratDom_nvAccept lratX64_returns_accept,
   lratReal.consistent_input (P := lratProc 512) List.mem_cons_self lratDom_nvAccept,
   lratReal.exists_returns (P := lratProc 512) List.mem_cons_self lratDom_nvAccept⟩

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
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_spec
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_accept
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_rat_accept
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_reject
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_consistent
    , ``LeanQbe.T.Amd64.Examples.NativeLratBytes.lratProc_x64_returns_rat_accept
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64_codeBlob_and_entry
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64_rat_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64_reject_post
    , ``LeanQbeTest.T.AsmV2NativeBridgeX64Test.lratX64_consistent_and_total
    ]
  let env ← getEnv
  checkNoForbiddenMods "AsmV2NativeBridgeX64Test" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m ||
      modContains m "Amd64.Asm.")
  IO.println ("OK (AsmV2NativeBridgeX64Test): assembleX64CodeImage checkValid, CodeBlob size=" ++
    s!"{blob.bytes.size}, closed RUP+RAT accept/reject Returns, axioms PASS")

#print axioms lratX64_codeBlob_and_entry
#print axioms lratX64_unsat_from_returns
#print axioms lratX64_rat_unsat_from_returns
#print axioms lratX64_reject_post
#print axioms lratX64_consistent_and_total

end LeanQbeTest.T.AsmV2NativeBridgeX64Test
