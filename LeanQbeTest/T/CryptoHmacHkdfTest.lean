/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.Native.Interp
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.CryptoHmacHkdfTest.X64Cert
import LeanQbeTest.T.CryptoHmacHkdfTest.Arm64Cert
meta import Lean
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.CryptoHmacHkdfTest.X64Cert
meta import LeanQbeTest.T.CryptoHmacHkdfTest.Arm64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End Dual-Arch Verification & Test Suite for HMAC-SHA256 & HKDF-SHA256

M6 private-import leaf test (`0` `public import`, `0` `sorry`, `0` warnings, `<= std3`):
1. **Closed Host-Free Dual-Arch (`x86-64` + `AArch64`) `Realization byteSem`**:
   `hmacHkdfDualReal`, simultaneous `CodeImage.Spec` on x86-64 & AArch64 `byteSem` across all 5
   exported procedures, cross-ISA `HKDF-Extract -> HKDF-Expand` and `HMAC -> Verify` theorems,
   tamper-rejection, non-vacuity (`consistent`), totality (`exists_returns`), and CT
   noninterference.
2. **Official NIST FIPS 180-4, RFC 4231 (`TC1..TC7`), & RFC 5869 (`Case 1..3`) Vectors** across:
   - `FlatInterp` (`interpFlatCallBA` + `interpModule` negative/overflow checks),
   - `FastInterp` (fuel-free `hmacHkdfFi_verified6` across modes `0, 1, 2, 3`),
   - `PrintC` C99 compiled and executed under `clang -std=c99 -O2 -fsanitize=address,undefined`
     (ASan + UBSan, `-fno-sanitize-recover=all`), including workspace zeroization assertions.
3. **`#assert_std3` Kernel Axiom Audit** across all headline `Spec`, `Program`, `Proofs`, `Cert`,
   `X64Cert`, `Arm64Cert`, and `CryptoHmacHkdfTest` declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CryptoHmacHkdfTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbeTest.T.CryptoHmacHkdfTest.X64Cert
open LeanQbeTest.T.CryptoHmacHkdfTest.Arm64Cert

/-! ## 1. Closed Dual-Arch (`x86-64` + `AArch64`) `byteSem` Realization & Cross-ISA Theorems -/

noncomputable def hmacHkdfDualReal : DualArchRealization hmacHkdfUnit where
  x64Sem := x64ByteSem
  arm64Sem := arm64ByteSem
  x64 := hmacHkdfX64Real
  arm64 := hmacHkdfArm64Real
  x64_arch := hmacHkdfX64Real_arch
  arm64_arch := hmacHkdfArm64Real_arch
  x64_exports := by intro e he; rwa [hmacHkdfX64Real_exports]
  arm64_exports := by intro e he; rwa [hmacHkdfArm64Real_exports]

theorem dual_sha256Hash_specs :
    hmacHkdfX64Real.image.Spec x64ByteSem sha256HashDom "sha256_hash"
      sha256HashAbi sha256HashPost ∧
    hmacHkdfArm64Real.image.Spec arm64ByteSem sha256HashDom "sha256_hash"
      sha256HashAbi sha256HashPost :=
  hmacHkdfDualReal.sha256Hash_specs

theorem dual_hmacSha256_specs :
    hmacHkdfX64Real.image.Spec x64ByteSem hmacSha256Dom "hmac_sha256"
      hmacSha256Abi hmacSha256Post ∧
    hmacHkdfArm64Real.image.Spec arm64ByteSem hmacSha256Dom "hmac_sha256"
      hmacSha256Abi hmacSha256Post :=
  hmacHkdfDualReal.hmacSha256_specs

theorem dual_hmacSha256Verify_specs :
    hmacHkdfX64Real.image.Spec x64ByteSem hmacSha256VerifyDom "hmac_sha256_verify"
      hmacSha256VerifyAbi hmacSha256VerifyPost ∧
    hmacHkdfArm64Real.image.Spec arm64ByteSem hmacSha256VerifyDom "hmac_sha256_verify"
      hmacSha256VerifyAbi hmacSha256VerifyPost :=
  hmacHkdfDualReal.hmacSha256Verify_specs

theorem dual_hkdfExtract_specs :
    hmacHkdfX64Real.image.Spec x64ByteSem hmacSha256Dom "hkdf_extract_sha256"
      hmacSha256Abi hkdfExtractPost ∧
    hmacHkdfArm64Real.image.Spec arm64ByteSem hmacSha256Dom "hkdf_extract_sha256"
      hmacSha256Abi hkdfExtractPost :=
  hmacHkdfDualReal.hkdfExtract_specs

theorem dual_hkdfExpand_specs (okmLen : Nat) :
    hmacHkdfX64Real.image.Spec x64ByteSem (hkdfExpandDom okmLen) "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) (hkdfExpandPost okmLen) ∧
    hmacHkdfArm64Real.image.Spec arm64ByteSem (hkdfExpandDom okmLen) "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) (hkdfExpandPost okmLen) :=
  hmacHkdfDualReal.hkdfExpand_specs okmLen

theorem dualArch_x64_extract_to_arm64_expand
    {salt ikm info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha256Dom #[salt, ikm] = true)
    (hrunExt : hmacHkdfX64Real.image.Returns x64ByteSem "hkdf_extract_sha256"
      hmacSha256Abi #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandDom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : hmacHkdfArm64Real.image.Returns arm64ByteSem "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtract salt ikm ∧
    obsExp.outs[0]! = hkdfSha256 salt ikm info okmLen :=
  realization_hkdf_extract_expand hmacHkdfX64Real hmacHkdfArm64Real
    (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports])
    (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports])
    hdomExt hrunExt hdomExp hrunExp

theorem dualArch_arm64_extract_to_x64_expand
    {salt ikm info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha256Dom #[salt, ikm] = true)
    (hrunExt : hmacHkdfArm64Real.image.Returns arm64ByteSem "hkdf_extract_sha256"
      hmacSha256Abi #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandDom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : hmacHkdfX64Real.image.Returns x64ByteSem "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtract salt ikm ∧
    obsExp.outs[0]! = hkdfSha256 salt ikm info okmLen :=
  realization_hkdf_extract_expand hmacHkdfArm64Real hmacHkdfX64Real
    (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports])
    (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports])
    hdomExt hrunExt hdomExp hrunExp

theorem dualArch_x64_to_arm64_hmac_verify
    {key msg : List UInt8} {obsMac obsVer : NativeObs}
    (hdomMac : hmacSha256Dom #[key, msg] = true)
    (hrunMac : hmacHkdfX64Real.image.Returns x64ByteSem "hmac_sha256"
      hmacSha256Abi #[key, msg] obsMac)
    (hdomVer : hmacSha256VerifyDom #[obsMac.outs[0]!, key, msg] = true)
    (hrunVer : hmacHkdfArm64Real.image.Returns arm64ByteSem "hmac_sha256_verify"
      hmacSha256VerifyAbi #[obsMac.outs[0]!, key, msg] obsVer) :
    obsMac.rc = 1#64 ∧ obsVer.rc = 1#64 :=
  realization_hmac_verify_roundtrip hmacHkdfX64Real hmacHkdfArm64Real
    (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports])
    (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports])
    hdomMac hrunMac hdomVer hrunVer

theorem dualArch_arm64_to_x64_hmac_verify
    {key msg : List UInt8} {obsMac obsVer : NativeObs}
    (hdomMac : hmacSha256Dom #[key, msg] = true)
    (hrunMac : hmacHkdfArm64Real.image.Returns arm64ByteSem "hmac_sha256"
      hmacSha256Abi #[key, msg] obsMac)
    (hdomVer : hmacSha256VerifyDom #[obsMac.outs[0]!, key, msg] = true)
    (hrunVer : hmacHkdfX64Real.image.Returns x64ByteSem "hmac_sha256_verify"
      hmacSha256VerifyAbi #[obsMac.outs[0]!, key, msg] obsVer) :
    obsMac.rc = 1#64 ∧ obsVer.rc = 1#64 :=
  realization_hmac_verify_roundtrip hmacHkdfArm64Real hmacHkdfX64Real
    (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports])
    (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports])
    hdomMac hrunMac hdomVer hrunVer

theorem dualArch_x64_hmac_tamper_reject
    {tag key msg : List UInt8} {obsVer : NativeObs}
    (hdomVer : hmacSha256VerifyDom #[tag, key, msg] = true)
    (htamper : tag ≠ hmacSha256 key msg)
    (hrunVer : hmacHkdfX64Real.image.Returns x64ByteSem "hmac_sha256_verify"
      hmacSha256VerifyAbi #[tag, key, msg] obsVer) :
    obsVer.rc = 0#64 :=
  realization_hmac_verify_tamper_reject hmacHkdfX64Real
    (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports])
    hdomVer htamper hrunVer

theorem dualArch_arm64_hmac_tamper_reject
    {tag key msg : List UInt8} {obsVer : NativeObs}
    (hdomVer : hmacSha256VerifyDom #[tag, key, msg] = true)
    (htamper : tag ≠ hmacSha256 key msg)
    (hrunVer : hmacHkdfArm64Real.image.Returns arm64ByteSem "hmac_sha256_verify"
      hmacSha256VerifyAbi #[tag, key, msg] obsVer) :
    obsVer.rc = 0#64 :=
  realization_hmac_verify_tamper_reject hmacHkdfArm64Real
    (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports])
    hdomVer htamper hrunVer

theorem rfc5869_tc1_extract_dom_ok :
    hmacSha256Dom #[rfc5869Tc1Salt, rfc5869Tc1Ikm] = true := by decide

theorem rfc5869_tc1_expand_dom_ok :
    hkdfExpandDom rfc5869Tc1Len #[rfc5869Tc1PrkExpected, rfc5869Tc1Info] = true := by decide

theorem dualArch_x64_consistent :
    ¬ QbeCallSpec hmacHkdfUnit "hkdf_expand_sha256"
      (hkdfExpandAbi rfc5869Tc1Len) (hkdfExpandDom rfc5869Tc1Len) (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false rfc5869_tc1_expand_dom_ok
    (hmacHkdfX64Real.lift (by rw [hmacHkdfX64Real_exports]; simp [hmacHkdfExports]) h)

theorem dualArch_arm64_consistent :
    ¬ QbeCallSpec hmacHkdfUnit "hkdf_expand_sha256"
      (hkdfExpandAbi rfc5869Tc1Len) (hkdfExpandDom rfc5869Tc1Len) (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false rfc5869_tc1_expand_dom_ok
    (hmacHkdfArm64Real.lift (by rw [hmacHkdfArm64Real_exports]; simp [hmacHkdfExports]) h)

theorem dualArch_x64_exists_returns :
    let ins := #[rfc5869Tc1PrkExpected, rfc5869Tc1Info]
    ∃ obs, hmacHkdfX64Real.image.Returns x64ByteSem "hkdf_expand_sha256"
        (hkdfExpandAbi rfc5869Tc1Len) ins obs ∧
      (hkdfExpandProc rfc5869Tc1Len).Returns ins obs ∧
      hkdfExpandPost rfc5869Tc1Len ins obs :=
  hmacHkdfX64Real.exists_returns (P := hkdfExpandProc rfc5869Tc1Len)
    (by rw [hmacHkdfX64Real_exports]; simp [hkdfExpandProc, hmacHkdfExports])
    rfc5869_tc1_expand_dom_ok

theorem dualArch_arm64_exists_returns :
    let ins := #[rfc5869Tc1PrkExpected, rfc5869Tc1Info]
    ∃ obs, hmacHkdfArm64Real.image.Returns arm64ByteSem "hkdf_expand_sha256"
        (hkdfExpandAbi rfc5869Tc1Len) ins obs ∧
      (hkdfExpandProc rfc5869Tc1Len).Returns ins obs ∧
      hkdfExpandPost rfc5869Tc1Len ins obs :=
  hmacHkdfArm64Real.exists_returns (P := hkdfExpandProc rfc5869Tc1Len)
    (by rw [hmacHkdfArm64Real_exports]; simp [hkdfExpandProc, hmacHkdfExports])
    rfc5869_tc1_expand_dom_ok

#guard hmacHkdfX64Image.arch == .x86_64 &&
  hmacHkdfX64Image.text.size > 0 &&
  hmacHkdfExports.all hmacHkdfX64Image.hasValidEntry

#guard hmacHkdfArm64Image.arch == .aarch64 &&
  hmacHkdfArm64Image.text.size > 0 &&
  hmacHkdfExports.all hmacHkdfArm64Image.hasValidEntry

/-! ## 2. `FlatInterp` (`interpFlatCallBA`) NIST + RFC 4231 (`TC1..TC7`) + RFC 5869 (`Case 1..3`) -/

private def flatMod : FlatModule := FlatModule.ofModule hmacHkdfMod

private def runCall (fn : Sym) (abi : NativeAbi) (ins : Array (List UInt8))
    (fuel : Nat := 1000000) : Option NativeObs :=
  match (interpFlatCallBA flatMod fn abi (inputsToByteArrays ins) fuel).toCallResult with
  | .ok obs => some obs
  | _ => none

-- 2a. NIST FIPS 180-4 SHA-256 vectors ("", "abc", 448-bit 2-block)
#guard runCall "sha256_hash" sha256HashAbi #[[]] ==
  some { rc := 1#64, outs := #[nistEmptyExpected] }
#guard runCall "sha256_hash" sha256HashAbi #[nistAbcMsg] ==
  some { rc := 1#64, outs := #[nistAbcExpected] }
#guard runCall "sha256_hash" sha256HashAbi #[nist448Msg] ==
  some { rc := 1#64, outs := #[nist448Expected] }

-- 2b. Official RFC 4231 HMAC-SHA256 Test Cases 1..7 (including >64B hashed key TC6 & TC7)
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc1Key, rfc4231Tc1Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc1Expected] }
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc2Key, rfc4231Tc2Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc2Expected] }
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc3Key, rfc4231Tc3Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc3Expected] }
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc4Key, rfc4231Tc4Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc4Expected] }
#guard
  match runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc5Key, rfc4231Tc5Msg] with
  | some obs =>
    obs.rc == 1#64 && obs.outs[0]! == rfc4231Tc5FullExpected &&
    obs.outs[0]!.take 16 == rfc4231Tc5Trunc16Expected
  | none => false
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc6Key, rfc4231Tc6Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc6Expected] }
#guard runCall "hmac_sha256" hmacSha256Abi #[rfc4231Tc7Key, rfc4231Tc7Msg] ==
  some { rc := 1#64, outs := #[rfc4231Tc7Expected] }

-- 2c. Constant-time `hmac_sha256_verify`: authentic tags accept (`1`), tampered inputs reject (`0`)
#guard runCall "hmac_sha256_verify" hmacSha256VerifyAbi
  #[rfc4231Tc1Expected, rfc4231Tc1Key, rfc4231Tc1Msg] == some { rc := 1#64, outs := #[] }
#guard runCall "hmac_sha256_verify" hmacSha256VerifyAbi
  #[rfc4231Tc7Expected, rfc4231Tc7Key, rfc4231Tc7Msg] == some { rc := 1#64, outs := #[] }
#guard
  let badTag := rfc4231Tc7Expected.set 31 (rfc4231Tc7Expected[31]! ^^^ 0x01)
  runCall "hmac_sha256_verify" hmacSha256VerifyAbi
    #[badTag, rfc4231Tc7Key, rfc4231Tc7Msg] == some { rc := 0#64, outs := #[] }
#guard
  let badMsg := rfc4231Tc7Msg.set 10 (rfc4231Tc7Msg[10]! ^^^ 0x80)
  runCall "hmac_sha256_verify" hmacSha256VerifyAbi
    #[rfc4231Tc7Expected, rfc4231Tc7Key, badMsg] == some { rc := 0#64, outs := #[] }
#guard
  let badKey := rfc4231Tc7Key.set 0 (rfc4231Tc7Key[0]! ^^^ 0x01)
  runCall "hmac_sha256_verify" hmacSha256VerifyAbi
    #[rfc4231Tc7Expected, badKey, rfc4231Tc7Msg] == some { rc := 0#64, outs := #[] }

-- 2d. Official RFC 5869 HKDF-SHA256 Case 1, Case 2 (80B -> 82B), & Case 3 (empty salt/info)
private def checkHkdfFlat (salt ikm info expPrk expOkm : List UInt8) (okmLen : Nat) : Bool :=
  match runCall "hkdf_extract_sha256" hmacSha256Abi #[salt, ikm] with
  | some obsExt =>
    obsExt.rc == 1#64 && obsExt.outs[0]! == expPrk &&
    runCall "hkdf_expand_sha256" (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] ==
      some { rc := 1#64, outs := #[expOkm] }
  | none => false

#guard checkHkdfFlat rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1Info
  rfc5869Tc1PrkExpected rfc5869Tc1OkmExpected rfc5869Tc1Len
#guard checkHkdfFlat rfc5869Tc2Salt rfc5869Tc2Ikm rfc5869Tc2Info
  rfc5869Tc2PrkExpected rfc5869Tc2OkmExpected rfc5869Tc2Len
#guard checkHkdfFlat rfc5869Tc3Salt rfc5869Tc3Ikm rfc5869Tc3Info
  rfc5869Tc3PrkExpected rfc5869Tc3OkmExpected rfc5869Tc3Len

-- 2e. HKDF-Expand boundary (`L = 0`) and invalid-parameter rejections (`prk_len < 32`, `L > 8160`)
#guard runCall "hkdf_expand_sha256" (hkdfExpandAbi 0) #[rfc5869Tc1PrkExpected, rfc5869Tc1Info] ==
  some { rc := 1#64, outs := #[[]] }

#guard
  let shortPrkAbi := NativeAbi.ofArgs
    #[.scratchPtr 0, .imm 32, .ptr 0, .len 0, .ptr 1, .len 1] #[32 + hkdfExpandWorkBytes] #[]
  runCall "hkdf_expand_sha256" shortPrkAbi #[List.replicate 31 0xaa, []] ==
    some { rc := 0#64, outs := #[] }

#guard
  let m0 : Mem 64 := (∅ : Mem 64).insert 0x1000#64 0x77
  match interpModule hmacHkdfMod 30 "hkdf_expand_sha256"
      [i64, i64, i64, i64, i64, i64] [i64]
      (0x1000#64, 8161#64, 0x2000#64, 32#64, 0x3000#64, 0#64, ()) m0 with
  | .ok (rc, ()) m' => rc == 0#64 && m'[0x1000#64]? == some 0x77 && m'.size == 1
  | _ => false

/-! ## 3. Live Fuel-Free `FastInterp` Execution (`hmacHkdfFi_verified6`) Across Modes `0..3` -/

private def checkFiDigest {P : Prog} (hc : FastInterp.compile hmacHkdfMod = .ok P)
    (mode : BitVec 64) (in1 in2 exp : List UInt8)
    (hmode : mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64) : Bool :=
  let V := hmacHkdfFi_verified6 hc
  let hdr := (⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode
  let bs1 : ByteArray := ⟨(hdr ++ in1).toArray⟩
  let bs2 : ByteArray := ⟨in2.toArray⟩
  if h1 : in1.length < maxMsgBytes then
    if h2 : bs2.data.toList.length < maxMsgBytes then
      if hFit : bs1.size + bs2.size + fiDigestMinOutBytes < USize.size then
        have hVal : fiModeValid mode 0#64 in1.length bs2.data.toList.length fiDigestMinOutBytes :=
          ⟨h1, h2, match hmode with
            | .inl h0 => .inl ⟨h0, Nat.le_refl _⟩
            | .inr (.inl h1m) => .inr (.inl ⟨h1m, Nat.le_refl _⟩)
            | .inr (.inr h2m) => .inr (.inr (.inl ⟨h2m, Nat.le_refl _⟩))⟩
        have hPre : hmacHkdfFiPre bs1.data.toList bs2.data.toList fiDigestMinOutBytes :=
          ⟨mode, 0#64, in1, by simp [bs1, hdr], hVal⟩
        runFastInterpWith V bs1 bs2 fiDigestMinOutBytes hPre hFit fun rc mem' =>
          rc == 1#64 &&
            mem'.extract (bs1.size + bs2.size) (bs1.size + bs2.size + 32) == ⟨exp.toArray⟩
      else false
    else false
  else false

private def checkFiExpand {P : Prog} (hc : FastInterp.compile hmacHkdfMod = .ok P)
    (okmLen : Nat) (prk info exp : List UInt8) : Bool :=
  let V := hmacHkdfFi_verified6 hc
  let param := BitVec.ofNat 64 okmLen
  let cap := okmLen + hkdfExpandWorkBytes
  let hdr := (⟨UInt64.ofBitVec 3#64, UInt64.ofBitVec param⟩ : FiHdr).encode
  let bs1 : ByteArray := ⟨(hdr ++ prk).toArray⟩
  let bs2 : ByteArray := ⟨info.toArray⟩
  if h1 : prk.length < maxMsgBytes then
    if h2 : bs2.data.toList.length < maxMsgBytes then
      if hMax : param.toNat ≤ hkdfMaxOkmBytes then
        if hMin : 32 ≤ prk.length then
          if hCap : param.toNat + hkdfExpandWorkBytes ≤ cap then
            if hFit : bs1.size + bs2.size + cap < USize.size then
              have hVal : fiModeValid 3#64 param prk.length bs2.data.toList.length cap :=
                ⟨h1, h2, .inr (.inr (.inr ⟨rfl, hMax, hMin, hCap⟩))⟩
              have hPre : hmacHkdfFiPre bs1.data.toList bs2.data.toList cap :=
                ⟨3#64, param, prk, by simp [bs1, hdr], hVal⟩
              runFastInterpWith V bs1 bs2 cap hPre hFit fun rc mem' =>
                rc == 1#64 &&
                  mem'.extract (bs1.size + bs2.size) (bs1.size + bs2.size + okmLen) ==
                    ⟨exp.toArray⟩
            else false
          else false
        else false
      else false
    else false
  else false

#guard
  match hc : FastInterp.compile hmacHkdfMod with
  | .error _ => false
  | .ok _ =>
    checkFiDigest hc 0#64 [] [] nistEmptyExpected (.inl rfl) &&
    checkFiDigest hc 0#64 nistAbcMsg [] nistAbcExpected (.inl rfl) &&
    checkFiDigest hc 0#64 nist448Msg [] nist448Expected (.inl rfl) &&
    checkFiDigest hc 1#64 rfc4231Tc1Key rfc4231Tc1Msg rfc4231Tc1Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc2Key rfc4231Tc2Msg rfc4231Tc2Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc3Key rfc4231Tc3Msg rfc4231Tc3Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc4Key rfc4231Tc4Msg rfc4231Tc4Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc5Key rfc4231Tc5Msg rfc4231Tc5FullExpected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc6Key rfc4231Tc6Msg rfc4231Tc6Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 1#64 rfc4231Tc7Key rfc4231Tc7Msg rfc4231Tc7Expected (.inr (.inl rfl)) &&
    checkFiDigest hc 2#64 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1PrkExpected
      (.inr (.inr rfl)) &&
    checkFiDigest hc 2#64 rfc5869Tc2Salt rfc5869Tc2Ikm rfc5869Tc2PrkExpected
      (.inr (.inr rfl)) &&
    checkFiDigest hc 2#64 rfc5869Tc3Salt rfc5869Tc3Ikm rfc5869Tc3PrkExpected
      (.inr (.inr rfl)) &&
    checkFiExpand hc rfc5869Tc1Len rfc5869Tc1PrkExpected rfc5869Tc1Info rfc5869Tc1OkmExpected &&
    checkFiExpand hc rfc5869Tc2Len rfc5869Tc2PrkExpected rfc5869Tc2Info rfc5869Tc2OkmExpected &&
    checkFiExpand hc rfc5869Tc3Len rfc5869Tc3PrkExpected rfc5869Tc3Info rfc5869Tc3OkmExpected &&
    checkFiExpand hc 0 rfc5869Tc1PrkExpected rfc5869Tc1Info []

/-! ## 4. `PrintC` C99 Compilation & Execution Under `clang` ASan + UBSan -/

private def cByteArr (nm : String) (bs : List UInt8) : String :=
  if bs.isEmpty then
    s!"static const uint8_t {nm}[1] = \{0};\n"
  else
    let body := String.intercalate ", " (bs.map fun b => toString b.toNat)
    s!"static const uint8_t {nm}[{bs.length}] = \{{body}};\n"

private def cVectorsHeader : String :=
  cByteArr "V_NIST_EMPTY_EXP" nistEmptyExpected ++
  cByteArr "V_NIST_ABC_MSG" nistAbcMsg ++
  cByteArr "V_NIST_ABC_EXP" nistAbcExpected ++
  cByteArr "V_NIST_448_MSG" nist448Msg ++
  cByteArr "V_NIST_448_EXP" nist448Expected ++
  cByteArr "V_TC1_K" rfc4231Tc1Key ++ cByteArr "V_TC1_M" rfc4231Tc1Msg ++
  cByteArr "V_TC1_E" rfc4231Tc1Expected ++
  cByteArr "V_TC2_K" rfc4231Tc2Key ++ cByteArr "V_TC2_M" rfc4231Tc2Msg ++
  cByteArr "V_TC2_E" rfc4231Tc2Expected ++
  cByteArr "V_TC3_K" rfc4231Tc3Key ++ cByteArr "V_TC3_M" rfc4231Tc3Msg ++
  cByteArr "V_TC3_E" rfc4231Tc3Expected ++
  cByteArr "V_TC4_K" rfc4231Tc4Key ++ cByteArr "V_TC4_M" rfc4231Tc4Msg ++
  cByteArr "V_TC4_E" rfc4231Tc4Expected ++
  cByteArr "V_TC5_K" rfc4231Tc5Key ++ cByteArr "V_TC5_M" rfc4231Tc5Msg ++
  cByteArr "V_TC5_E" rfc4231Tc5FullExpected ++
  cByteArr "V_TC6_K" rfc4231Tc6Key ++ cByteArr "V_TC6_M" rfc4231Tc6Msg ++
  cByteArr "V_TC6_E" rfc4231Tc6Expected ++
  cByteArr "V_TC7_K" rfc4231Tc7Key ++ cByteArr "V_TC7_M" rfc4231Tc7Msg ++
  cByteArr "V_TC7_E" rfc4231Tc7Expected ++
  cByteArr "V_HK1_S" rfc5869Tc1Salt ++ cByteArr "V_HK1_I" rfc5869Tc1Ikm ++
  cByteArr "V_HK1_F" rfc5869Tc1Info ++ cByteArr "V_HK1_P" rfc5869Tc1PrkExpected ++
  cByteArr "V_HK1_O" rfc5869Tc1OkmExpected ++
  cByteArr "V_HK2_S" rfc5869Tc2Salt ++ cByteArr "V_HK2_I" rfc5869Tc2Ikm ++
  cByteArr "V_HK2_F" rfc5869Tc2Info ++ cByteArr "V_HK2_P" rfc5869Tc2PrkExpected ++
  cByteArr "V_HK2_O" rfc5869Tc2OkmExpected ++
  cByteArr "V_HK3_I" rfc5869Tc3Ikm ++
  cByteArr "V_HK3_P" rfc5869Tc3PrkExpected ++
  cByteArr "V_HK3_O" rfc5869Tc3OkmExpected

private def cDriverMain : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"hmac_hkdf.h\"\n\n" ++
  cVectorsHeader ++
  "\nstatic int all_zero(const uint8_t *p, size_t n) {\n" ++
  "  for (size_t i = 0; i < n; ++i) if (p[i] != 0) return 0;\n" ++
  "  return 1;\n}\n\n" ++
  "static void chk_sha(const uint8_t *m, size_t ml, const uint8_t *exp, int id) {\n" ++
  "  uint8_t out[32]; uint8_t wk[416]; memset(out, 0xA5, 32); memset(wk, 0x5A, 416);\n" ++
  "  uint64_t rc = sha256_hash((uintptr_t)out, (uintptr_t)m, (uint64_t)ml, (uintptr_t)wk);\n" ++
  "  if (rc != 1 || memcmp(out, exp, 32) != 0 || !all_zero(wk, 416)) {\n" ++
  "    fprintf(stderr, \"SHA FAIL %d\\n\", id); exit(1);\n  }\n}\n\n" ++
  "static void chk_hmac(const uint8_t *k, size_t kl, const uint8_t *m, size_t ml,\n" ++
  "    const uint8_t *exp, int id) {\n" ++
  "  uint8_t out[32]; uint8_t wk[576]; uint8_t vwk[608]; uint8_t bad[32];\n" ++
  "  memset(out, 0xA5, 32); memset(wk, 0x5A, 576);\n" ++
  "  uint64_t rc = hmac_sha256((uintptr_t)out, (uintptr_t)k, (uint64_t)kl,\n" ++
  "    (uintptr_t)m, (uint64_t)ml, (uintptr_t)wk);\n" ++
  "  if (rc != 1 || memcmp(out, exp, 32) != 0 || !all_zero(wk, 576)) {\n" ++
  "    fprintf(stderr, \"HMAC FAIL %d\\n\", id); exit(2);\n  }\n" ++
  "  memset(vwk, 0x5A, 608);\n" ++
  "  uint64_t v1 = hmac_sha256_verify((uintptr_t)exp, (uintptr_t)k, (uint64_t)kl,\n" ++
  "    (uintptr_t)m, (uint64_t)ml, (uintptr_t)vwk);\n" ++
  "  if (v1 != 1 || !all_zero(vwk, 608)) {\n" ++
  "    fprintf(stderr, \"VER1 FAIL %d\\n\", id); exit(3);\n  }\n" ++
  "  memcpy(bad, exp, 32); bad[id % 32] ^= 0x01u; memset(vwk, 0x5A, 608);\n" ++
  "  uint64_t v0 = hmac_sha256_verify((uintptr_t)bad, (uintptr_t)k, (uint64_t)kl,\n" ++
  "    (uintptr_t)m, (uint64_t)ml, (uintptr_t)vwk);\n" ++
  "  if (v0 != 0 || !all_zero(vwk, 608)) {\n" ++
  "    fprintf(stderr, \"VER0 FAIL %d\\n\", id); exit(4);\n  }\n" ++
  "}\n\n" ++
  "static void chk_hkdf(const uint8_t *s, size_t sl, const uint8_t *ikm, size_t il,\n" ++
  "    const uint8_t *info, size_t fl, const uint8_t *exp_prk,\n" ++
  "    const uint8_t *exp_okm, size_t ol, int id) {\n" ++
  "  uint8_t prk[32]; uint8_t wk[576]; memset(prk, 0xA5, 32); memset(wk, 0x5A, 576);\n" ++
  "  uint64_t r1 = hkdf_extract_sha256((uintptr_t)prk, (uintptr_t)s, (uint64_t)sl,\n" ++
  "    (uintptr_t)ikm, (uint64_t)il, (uintptr_t)wk);\n" ++
  "  if (r1 != 1 || memcmp(prk, exp_prk, 32) != 0 || !all_zero(wk, 576)) {\n" ++
  "    fprintf(stderr, \"HKDF_EXT FAIL %d\\n\", id); exit(5);\n  }\n" ++
  "  uint8_t *ows = (uint8_t *)malloc(ol + 680);\n" ++
  "  if (!ows) exit(6);\n" ++
  "  memset(ows, 0x5A, ol + 680);\n" ++
  "  uint64_t r2 = hkdf_expand_sha256((uintptr_t)ows, (uint64_t)ol,\n" ++
  "    (uintptr_t)prk, 32ULL, (uintptr_t)info, (uint64_t)fl);\n" ++
  "  if (r2 != 1 || (ol > 0 && memcmp(ows, exp_okm, ol) != 0) || !all_zero(ows + ol, 680)) {\n" ++
  "    fprintf(stderr, \"HKDF_EXP FAIL %d\\n\", id); free(ows); exit(7);\n  }\n" ++
  "  free(ows);\n}\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t dummy = 0;\n" ++
  "  chk_sha(&dummy, 0, V_NIST_EMPTY_EXP, 0);\n" ++
  "  chk_sha(V_NIST_ABC_MSG, sizeof(V_NIST_ABC_MSG), V_NIST_ABC_EXP, 1);\n" ++
  "  chk_sha(V_NIST_448_MSG, sizeof(V_NIST_448_MSG), V_NIST_448_EXP, 2);\n" ++
  "  chk_hmac(V_TC1_K, sizeof(V_TC1_K), V_TC1_M, sizeof(V_TC1_M), V_TC1_E, 1);\n" ++
  "  chk_hmac(V_TC2_K, sizeof(V_TC2_K), V_TC2_M, sizeof(V_TC2_M), V_TC2_E, 2);\n" ++
  "  chk_hmac(V_TC3_K, sizeof(V_TC3_K), V_TC3_M, sizeof(V_TC3_M), V_TC3_E, 3);\n" ++
  "  chk_hmac(V_TC4_K, sizeof(V_TC4_K), V_TC4_M, sizeof(V_TC4_M), V_TC4_E, 4);\n" ++
  "  chk_hmac(V_TC5_K, sizeof(V_TC5_K), V_TC5_M, sizeof(V_TC5_M), V_TC5_E, 5);\n" ++
  "  chk_hmac(V_TC6_K, sizeof(V_TC6_K), V_TC6_M, sizeof(V_TC6_M), V_TC6_E, 6);\n" ++
  "  chk_hmac(V_TC7_K, sizeof(V_TC7_K), V_TC7_M, sizeof(V_TC7_M), V_TC7_E, 7);\n" ++
  "  chk_hkdf(V_HK1_S, sizeof(V_HK1_S), V_HK1_I, sizeof(V_HK1_I),\n" ++
  "    V_HK1_F, sizeof(V_HK1_F), V_HK1_P, V_HK1_O, sizeof(V_HK1_O), 1);\n" ++
  "  chk_hkdf(V_HK2_S, sizeof(V_HK2_S), V_HK2_I, sizeof(V_HK2_I),\n" ++
  "    V_HK2_F, sizeof(V_HK2_F), V_HK2_P, V_HK2_O, sizeof(V_HK2_O), 2);\n" ++
  "  chk_hkdf(&dummy, 0, V_HK3_I, sizeof(V_HK3_I),\n" ++
  "    &dummy, 0, V_HK3_P, V_HK3_O, sizeof(V_HK3_O), 3);\n" ++
  "  uint8_t zws[680]; memset(zws, 0x5A, 680);\n" ++
  "  if (hkdf_expand_sha256((uintptr_t)zws, 0ULL, (uintptr_t)V_HK1_P, 32ULL,\n" ++
  "        (uintptr_t)V_HK1_F, sizeof(V_HK1_F)) != 1 || !all_zero(zws, 680)) exit(8);\n" ++
  "  if (hkdf_expand_sha256((uintptr_t)zws, 8161ULL, (uintptr_t)V_HK1_P, 32ULL,\n" ++
  "        (uintptr_t)V_HK1_F, sizeof(V_HK1_F)) != 0) exit(9);\n" ++
  "  if (hkdf_expand_sha256((uintptr_t)zws, 32ULL, (uintptr_t)V_HK1_P, 31ULL,\n" ++
  "        (uintptr_t)V_HK1_F, sizeof(V_HK1_F)) != 0) exit(10);\n" ++
  "  puts(\"ALL_PRINTC_ASAN_UBSAN_PASS\");\n" ++
  "  return 0;\n}\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  unless res.exitCode == 0 do
    throw <| IO.userError
      s!"{cmd} failed (exit {res.exitCode}):\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
  return res.stdout

private def pickSanClang : IO String := do
  let appClang := ((← IO.appDir) / "clang").toString
  for cc in ["/usr/bin/clang", "clang", appClang] do
    try
      let r ← IO.Process.output
        { cmd := cc
          args := #["-x", "c", "-std=c99", "-Wall", "-Wextra", "-Werror",
            "-fsyntax-only", "/dev/null"] }
      if r.exitCode == 0 then return cc
    catch _ => pure ()
  throw <| IO.userError "CryptoHmacHkdfTest: no working clang found"

def runPrintCAsanUbsanTest : IO Unit := do
  let hdrStr ← match ppTHeader hmacHkdfMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTHeader failed: {e}"
  let tuStr ← match ppTModule hmacHkdfMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModule failed: {e}"
  let clangCmd ← pickSanClang
  let gccInc := (← runCmdChecked "cc" #["--print-file-name=include"]).trimAscii.toString
  let pid ← IO.Process.getPID
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_hmac_hkdf_test_{pid}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "hmac_hkdf.h"
    let cPath := tmpDir / "hmac_hkdf.c"
    let dPath := tmpDir / "test_driver.c"
    let cObj := tmpDir / "hmac_hkdf_san.o"
    let dObj := tmpDir / "test_driver_san.o"
    let bin := tmpDir / "test_san_bin"
    IO.FS.writeFile hPath hdrStr
    IO.FS.writeFile cPath tuStr
    IO.FS.writeFile dPath cDriverMain
    let sanFlags : Array String := #[
      "-isystem", gccInc, "-O2", "-g", "-std=c99", "-Wall", "-Wextra", "-Werror",
      "-fsanitize=undefined,address,signed-integer-overflow,shift",
      "-fno-sanitize-recover=all", "-ILeanQbe/T/Runtime", s!"-I{tmpDir}"
    ]
    let _ ← runCmdChecked clangCmd (sanFlags ++ #["-c", cPath.toString, "-o", cObj.toString])
    let _ ← runCmdChecked clangCmd (sanFlags ++ #["-c", dPath.toString, "-o", dObj.toString])
    let _ ← runCmdChecked "cc" #[
      "-O2", "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
      "-o", bin.toString, cObj.toString, dObj.toString
    ]
    let out ← runCmdChecked bin.toString #[]
    unless !(out.splitOn "ALL_PRINTC_ASAN_UBSAN_PASS").tail.isEmpty do
      throw <| IO.userError s!"unexpected PrintC ASan+UBSan output: {out}"
  finally
    IO.FS.removeDirAll tmpDir |>.catchExceptions fun _ => pure ()

#eval runPrintCAsanUbsanTest

/-! ## 5. Full End-to-End Kernel Axiom Audit (`<= std3`) -/

#assert_std3 sha256_eq_stream_final
#assert_std3 hkdfExtract_eq_hmacSha256
#assert_std3 hkdfExpandLoopState_eq_hkdfExpand
#assert_std3 hmacHkdfMod_ok
#assert_std3 hmacHkdfMod_ct_ok
#assert_std3 hmacHkdf_all_doitSafe
#assert_std3 ctEq32_isCT
#assert_std3 ctEq32_noninterference
#assert_std3 hmacSha256_isCT
#assert_std3 hmacSha256_noninterference
#assert_std3 hmacSha256_wp_and_ct
#assert_std3 hmacSha256Verify_isCT
#assert_std3 hmacSha256Verify_noninterference
#assert_std3 hmacSha256Verify_wp_and_ct
#assert_std3 hkdfExpand_isCT
#assert_std3 hkdfExpand_noninterference
#assert_std3 hkdfExpand_wp_and_ct
#assert_std3 hmacHkdfFi_spec6At
#assert_std3 hmacHkdfUnit
#assert_std3 sha256HashProc
#assert_std3 hmacSha256Proc
#assert_std3 hmacSha256VerifyProc
#assert_std3 hkdfExtractProc
#assert_std3 hkdfExpandProc
#assert_std3 DualArchRealization.sha256Hash_specs
#assert_std3 DualArchRealization.hmacSha256_specs
#assert_std3 DualArchRealization.hmacSha256Verify_specs
#assert_std3 DualArchRealization.hkdfExtract_specs
#assert_std3 DualArchRealization.hkdfExpand_specs
#assert_std3 realization_hkdf_extract_expand
#assert_std3 realization_hmac_verify_roundtrip
#assert_std3 realization_hmac_verify_tamper_reject
#assert_std3 rfc5869_tc1_extract_dom_ok
#assert_std3 rfc5869_tc1_expand_dom_ok

run_meta do
  let env ← Lean.getEnv
  for nm in
      [ ``hmacHkdfX64Real
      , ``hmacHkdfArm64Real
      , ``hmacHkdfDualReal
      , ``dual_sha256Hash_specs
      , ``dual_hmacSha256_specs
      , ``dual_hmacSha256Verify_specs
      , ``dual_hkdfExtract_specs
      , ``dual_hkdfExpand_specs
      , ``dualArch_x64_extract_to_arm64_expand
      , ``dualArch_arm64_extract_to_x64_expand
      , ``dualArch_x64_to_arm64_hmac_verify
      , ``dualArch_arm64_to_x64_hmac_verify
      , ``dualArch_x64_hmac_tamper_reject
      , ``dualArch_arm64_hmac_tamper_reject
      , ``dualArch_x64_consistent
      , ``dualArch_arm64_consistent
      , ``dualArch_x64_exists_returns
      , ``dualArch_arm64_exists_returns ] do
    let axs := (← Lean.collectAxiomsCore nm).axioms
    let badAx := axs.filter fun a => !LeanQbeTest.T.Common.AxiomAudit.allowedStdAxioms.contains a
    if !badAx.isEmpty then
      throwError "Declaration {nm} depends on disallowed axioms: {badAx.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then
      throwError "{nm} is unsafe"

end LeanQbeTest.T.CryptoHmacHkdfTest
