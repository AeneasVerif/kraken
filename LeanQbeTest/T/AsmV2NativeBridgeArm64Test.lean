module

import LeanQbe.T.Native.Spec
import LeanQbe.T.Asm.CodeBlob
import LeanQbe.T.Arm64.AsmV2.NativeBridge
import LeanQbe.T.Arm64.Examples.NativeLratBytes
import LeanQbe.T.Examples.LratBytes
import LeanQbe.Claims.Arm64.AsmV2
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Asm.CodeBlob
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.NativeBridge
meta import LeanQbe.T.Arm64.Examples.NativeLratBytes
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# AAPCS64 AArch64 `Arm64/AsmV2` Native Bridge Tests (`AsmV2NativeBridgeArm64Test`)

Regression tests for the external-ISA AArch64 `Arm64/AsmV2` (`148` official Arm `ISA_A64_xml`
rows) -> `LeanQbe.T.Native.Spec` bridge, closed `NativeLratBytes`, and `LeanQbe.Claims.Arm64.AsmV2`
(`<= std3`, `0` legacy `Arm64/Asm/*`, `0` x86-64 leakage, `0` `@[extern]`/`unsafe`):
1. Propositional `CodeImage.hasValidEntry` / `CodeBlob` non-emptiness & digest verification for
   `NativeLratBytes.lratImg.image`.
2. Closed operational `Arm64Steps` RUP+del (`1#64`), non-RUP RAT (`1#64`), & rejecting (`0#64`)
   `Returns` witnesses, `domOk` consistency / totality for `lratReal` / `lratProc`.
3. Live `MetaM` checks (`assembleArm64CodeImage` on `lratBytesModule.fns`, `CodeImage.checkValid`,
   non-empty `CodeBlob`, FNV-1a-64 `verifyDigest`, `checkAllowedAxioms`, and
   `checkNoForbiddenMods` rejecting x86-64 and legacy `Arm64.Asm.*`) plus `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmV2NativeBridgeArm64Test

open Lean Lean.Meta Std.Internal.Sat
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Examples.NativeLratBytes LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbeTest.T.Common.AxiomAudit

/-- Closed `NativeLratBytes.lratImg.image` yields a non-empty digest-verified `CodeBlob` and a
valid entry for `"lrat_check_bytes"`. -/
theorem lratArm64_codeBlob_and_entry :
    0 < (CodeBlob.mkChecked .aarch64 lratImg.image.text).bytes.size ∧
    (CodeBlob.mkChecked .aarch64 lratImg.image.text).verifyDigest = true ∧
    lratImg.image.hasValidEntry "lrat_check_bytes" = true := by
  have himgOk : ImageOk lratImg.image ["lrat_check_bytes"] :=
    ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)
  have hpos : 0 < lratImg.image.text.size := by
    obtain ⟨_, _, hlt⟩ := himgOk.entry_ok "lrat_check_bytes" List.mem_cons_self
    omega
  refine ⟨by simpa [CodeBlob.mkChecked] using hpos,
    CodeBlob.verifyDigest_mkChecked .aarch64 lratImg.image.text,
    (CodeImage.hasValidEntry_iff lratImg.image "lrat_check_bytes").mpr
      (himgOk.entry_ok "lrat_check_bytes" List.mem_cons_self)⟩

/-- Closed operational RUP+del accepting witness (`X0 = 1#64`) certifies DIMACS UNSAT. -/
theorem lratArm64_unsat_from_returns :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
    CodeImage.post_of_returns (lratArm64_spec 512) lratDom_nvAccept lratArm64_returns_accept
  exact hpost.2 rfl (by simp)

/-- Closed operational non-RUP RAT accepting witness (`X0 = 1#64`) certifies DIMACS UNSAT. -/
theorem lratArm64_rat_unsat_from_returns :
    ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
  have hpost : lratPost #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
    NativeProc.post_of_returns lratProc_arm64_returns_rat_accept
  exact hpost.2 rfl (by rw [nvRatDimacsBytes_eq]; simp)

/-- Closed operational rejecting witness (`X0 = 0#64`) satisfies `lratPost`. -/
theorem lratArm64_reject_post :
    lratPost #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  CodeImage.post_of_returns (lratArm64_spec 512) lratDom_nvReject lratArm64_returns_reject

/-- Closed consistency, `False`-impossibility, per-input consistency, and totality for
`lratReal`. -/
theorem lratArm64_consistent_and_total :
    (¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False)) ∧
    (¬ lratImg.image.Spec byteSem (lratDom 512) "lrat_check_bytes"
        (lratAbi 512) (fun _ _ => False)) ∧
    (¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512)
        (fun ins' _ => ins' ≠ #[nvDimacsBytes, nvLratAcceptBytes])) ∧
    ∃ obs, lratImg.image.Returns byteSem "lrat_check_bytes"
        (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] obs ∧
      (lratProc 512).Returns #[nvDimacsBytes, nvLratAcceptBytes] obs ∧
      lratPost #[nvDimacsBytes, nvLratAcceptBytes] obs :=
  ⟨lratArm64_consistent,
   CodeImage.not_spec_false_of_returns lratDom_nvAccept lratArm64_returns_accept,
   lratReal.consistent_input (P := lratProc 512) List.mem_cons_self lratDom_nvAccept,
   lratReal.exists_returns (P := lratProc 512) List.mem_cons_self lratDom_nvAccept⟩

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
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_spec
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_accept
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_rat_accept
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_reject
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_consistent
    , ``LeanQbe.T.Arm64.Examples.NativeLratBytes.lratProc_arm64_returns_rat_accept
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64_codeBlob_and_entry
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64_rat_unsat_from_returns
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64_reject_post
    , ``LeanQbeTest.T.AsmV2NativeBridgeArm64Test.lratArm64_consistent_and_total
    ]
  let env ← getEnv
  checkNoForbiddenMods "AsmV2NativeBridgeArm64Test" env.header.moduleNames
    (fun m => isForbiddenX64Mod m || isForbiddenVecMod m || isForbiddenVllMod m ||
      modContains m "Arm64.Asm.")
  -- Cross-check `native/Test/VerifiedKernelTest.lean` embedded `lratArm64Hex` & entry offset
  -- byte-for-byte against `NativeLratBytes.lratImg.image`.
  let vkSrc ← IO.FS.readFile "native/Test/VerifiedKernelTest.lean"
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  let wantHex : String := Id.run do
    let bs := lratImg.image.text
    let mut out : Array Char := Array.mkEmpty (bs.size * 2)
    for i in [:bs.size] do
      let b := (bs.get! i).toNat
      out := out.push (hexDigit (b / 16))
      out := out.push (hexDigit (b % 16))
    return String.ofList out.toList
  let extractHex (marker : String) : String := Id.run do
    let parts := vkSrc.splitOn marker
    if parts.length < 2 then return ""
    let rest := parts[1]!
    let block := (rest.splitOn "\n  ]").headD ""
    let mut acc := ""
    for ln in block.splitOn "\n" do
      let qs := ln.splitOn "\""
      if qs.length >= 3 then acc := acc ++ qs[1]!
    return acc
  let gotHex := extractHex "private def lratArm64Hex : String := String.join"
  if gotHex != wantHex then
    throwError ("VerifiedKernelTest.lean lratArm64Hex drift: " ++
      s!"embedded len={gotHex.length / 2} vs live {lratImg.image.text.size}")
  let some wantEntry := lratImg.image.entry? "lrat_check_bytes"
    | throwError "NativeLratBytes.lratImg.image missing lrat_check_bytes entry"
  let entryNeedle :=
    s!"| .aarch64 => do return (← hexDecodeIO \"lratArm64Hex\" lratArm64Hex, {wantEntry})"
  if (vkSrc.splitOn entryNeedle).length < 2 then
    throwError s!"VerifiedKernelTest.lean arm64 entry offset drift (expected {wantEntry})"
  IO.println ("OK (AsmV2NativeBridgeArm64Test): assembleArm64CodeImage checkValid, " ++
    s!"CodeBlob size={blob.bytes.size}, VerifiedKernelTest hex parity " ++
    s!"({lratImg.image.text.size} B, entry {wantEntry}), closed RUP+RAT Returns, axioms PASS")

#assert_std3 lratArm64_codeBlob_and_entry
#assert_std3 lratArm64_unsat_from_returns
#assert_std3 lratArm64_rat_unsat_from_returns
#assert_std3 lratArm64_reject_post
#assert_std3 lratArm64_consistent_and_total

end LeanQbeTest.T.AsmV2NativeBridgeArm64Test
