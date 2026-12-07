/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.Sha512.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.PrintC
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.Crypto.Sha512.Cert
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.PrintC

/-!
# End-to-End Verification & Native Vector Tests for SHA-512 / HMAC-SHA512 / HKDF-Extract

1. Closed host-free x86-64 `Realization Amd64.Native.byteSem sha512Unit` (`sha512Real`) exporting
   `["sha512_hash", "hmac_sha512", "hkdf_extract_sha512"]` in one image, with `abiClean`,
   `ImageOk.of_checkValidNat`, `CodeImage.Spec`, consistency, totality, and `#assert_std3`.
2. Live `FastInterp` verification via fuel-free `sha512Fi_verified6` against official NIST
   FIPS 180-4 SHA-512 (`""`, `"abc"`, 2-block 112B), RFC 4231 HMAC-SHA512 (`TC1..TC4`, `TC6`,
   `TC7`), and RFC 5869 HKDF-Extract (`TC1`) test vectors.
3. `PrintC.ppTModule` / `PrintC.ppTHeader` C99 emission checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Sha512HmacTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 Native Realization (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! sha512Cert x64Target x64Layout x64LegalTarget x64LabelClean
  sha512Mod (hints := live) (chunkSize := 1)

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image sha512Img := sha512Cert.code
  exports ["sha512_hash", "hmac_sha512", "hkdf_extract_sha512"]

theorem sha512_abiClean : abiClean sha512Cert.code = true := by t_kernel_rfl

theorem sha512_noBareRelLabelCode : noBareRelLabelProg sha512Cert.code = true := by t_kernel_rfl

theorem sha512_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + sha512Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (sha512Img.hostOf base).prog = true := by
  intro base hfit
  have hp : (sha512Img.hostOf base).prog = sha512Cert.code :=
    (checkImage_loaded sha512Img.check base hfit).1
  rw [hp]
  exact sha512_noBareRelLabelCode

@[native_realization] noncomputable def sha512Real : Realization byteSem sha512Unit :=
  realizeLinked sha512Unit sha512Cert (by decide) sha512Img
    ["sha512_hash", "hmac_sha512", "hkdf_extract_sha512"]
    (ImageOk.of_checkValidNat sha512Img.valid) sha512Img.hostOf sha512Img.loaded
    sha512_abiClean sha512_noBareRelLabel

theorem sha512_entries_len : sha512Img.entries.length = 3 := by decide

theorem sha512_img_valid :
    ImageOk sha512Img ["sha512_hash", "hmac_sha512", "hkdf_extract_sha512"] :=
  ImageOk.of_checkValidNat sha512Img.valid

theorem sha512_img_entry_hash :
    ∃ off, sha512Img.entry? "sha512_hash" = some off ∧ off < sha512Img.text.size :=
  sha512_img_valid.entry_ok "sha512_hash" (by decide)

theorem sha512_img_entry_hmac :
    ∃ off, sha512Img.entry? "hmac_sha512" = some off ∧ off < sha512Img.text.size :=
  sha512_img_valid.entry_ok "hmac_sha512" (by decide)

theorem sha512_img_entry_hkdf :
    ∃ off, sha512Img.entry? "hkdf_extract_sha512" = some off ∧ off < sha512Img.text.size :=
  sha512_img_valid.entry_ok "hkdf_extract_sha512" (by decide)

theorem sha512Hash_x64_spec :
    sha512Img.Spec byteSem sha512HashDom "sha512_hash" sha512HashAbi sha512HashPost :=
  sha512Real.lift (by decide) sha512Hash_callSpec

theorem hmacSha512_x64_spec :
    sha512Img.Spec byteSem hmacSha512Dom "hmac_sha512" hmacSha512Abi hmacSha512Post :=
  sha512Real.lift (by decide) hmacSha512_callSpec

theorem hkdfExtractSha512_x64_spec :
    sha512Img.Spec byteSem hmacSha512Dom "hkdf_extract_sha512" hmacSha512Abi
      hkdfExtractSha512Post :=
  sha512Real.lift (by decide) hkdfExtractSha512_callSpec

theorem sha512Hash_x64_consistent (bs : List UInt8) (h : bs.length ≤ 2 ^ 30) :
    ¬ QbeCallSpec sha512Unit "sha512_hash" sha512HashAbi sha512HashDom (fun _ _ => False) :=
  sha512Real.consistent (P := sha512HashProc) (ins := #[bs]) (by decide)
    (sha512HashDom_of_bytes bs h)

theorem hmacSha512_x64_consistent (kbs mbs : List UInt8) (hk : kbs.length ≤ 2 ^ 30)
    (hm : mbs.length ≤ 2 ^ 30) :
    ¬ QbeCallSpec sha512Unit "hmac_sha512" hmacSha512Abi hmacSha512Dom (fun _ _ => False) :=
  sha512Real.consistent (P := hmacSha512Proc) (ins := #[kbs, mbs]) (by decide)
    (hmacSha512Dom_of_bytes kbs mbs hk hm)

theorem hkdfExtractSha512_x64_consistent (salt ikm : List UInt8) (hs : salt.length ≤ 2 ^ 30)
    (hi : ikm.length ≤ 2 ^ 30) :
    ¬ QbeCallSpec sha512Unit "hkdf_extract_sha512" hmacSha512Abi hmacSha512Dom
        (fun _ _ => False) :=
  sha512Real.consistent (P := hkdfExtractSha512Proc) (ins := #[salt, ikm]) (by decide)
    (hmacSha512Dom_of_bytes salt ikm hs hi)

theorem sha512Hash_x64_exists_returns (bs : List UInt8) (h : bs.length ≤ 2 ^ 30) :
    let ins := #[bs]
    ∃ obs, sha512Img.Returns byteSem "sha512_hash" sha512HashAbi ins obs ∧
      sha512HashProc.Returns ins obs ∧ sha512HashPost ins obs :=
  sha512Real.exists_returns (P := sha512HashProc) (by decide) (sha512HashDom_of_bytes bs h)

theorem hmacSha512_x64_exists_returns (kbs mbs : List UInt8) (hk : kbs.length ≤ 2 ^ 30)
    (hm : mbs.length ≤ 2 ^ 30) :
    let ins := #[kbs, mbs]
    ∃ obs, sha512Img.Returns byteSem "hmac_sha512" hmacSha512Abi ins obs ∧
      hmacSha512Proc.Returns ins obs ∧ hmacSha512Post ins obs :=
  sha512Real.exists_returns (P := hmacSha512Proc) (by decide)
    (hmacSha512Dom_of_bytes kbs mbs hk hm)

theorem hkdfExtractSha512_x64_exists_returns (salt ikm : List UInt8)
    (hs : salt.length ≤ 2 ^ 30) (hi : ikm.length ≤ 2 ^ 30) :
    let ins := #[salt, ikm]
    ∃ obs, sha512Img.Returns byteSem "hkdf_extract_sha512" hmacSha512Abi ins obs ∧
      hkdfExtractSha512Proc.Returns ins obs ∧ hkdfExtractSha512Post ins obs :=
  sha512Real.exists_returns (P := hkdfExtractSha512Proc) (by decide)
    (hmacSha512Dom_of_bytes salt ikm hs hi)

#assert_std3 sha512Real
#assert_std3 sha512Cert
#assert_std3 sha512_abiClean
#assert_std3 sha512_noBareRelLabel
#assert_std3 sha512_img_entry_hash
#assert_std3 sha512_img_entry_hmac
#assert_std3 sha512_img_entry_hkdf
#assert_std3 sha512Hash_x64_spec
#assert_std3 hmacSha512_x64_spec
#assert_std3 hkdfExtractSha512_x64_spec
#assert_std3 sha512Hash_x64_exists_returns
#assert_std3 hmacSha512_x64_exists_returns
#assert_std3 hkdfExtractSha512_x64_exists_returns
#assert_std3 hmacSha512_noninterference

/-! ## 2. Live `FastInterp` Execution via `sha512Fi_verified6` -/

private def checkFiVec {P : Prog} (hc : FastInterp.compile sha512Mod = .ok P)
    (mode : BitVec 64) (in1 in2 exp : List UInt8)
    (hmode : mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64) : Bool :=
  let V := sha512Fi_verified6 hc
  let hdr := (⟨UInt64.ofBitVec mode, 0⟩ : FiHdr).encode
  let bs1 : ByteArray := ⟨(hdr ++ in1).toArray⟩
  let bs2 : ByteArray := ⟨in2.toArray⟩
  if h1 : in1.length < maxMsgBytes then
    if h2 : bs2.data.toList.length < maxMsgBytes then
      if hFit : bs1.size + bs2.size + fiMinOutBytes < USize.size then
        have hPre : sha512FiPre bs1.data.toList bs2.data.toList fiMinOutBytes :=
          ⟨mode, in1, by simp [bs1, hdr], h1, h2, Nat.le_refl _, hmode⟩
        runFastInterpWith V bs1 bs2 fiMinOutBytes hPre hFit fun rc mem' =>
          rc == 1#64 &&
            mem'.extract (bs1.size + bs2.size) (bs1.size + bs2.size + 64) == ⟨exp.toArray⟩
      else false
    else false
  else false

#guard
  match hc : FastInterp.compile sha512Mod with
  | .error _ => false
  | .ok _ =>
    checkFiVec hc 0#64 [] [] nistSha512EmptyExpected (Or.inl rfl) &&
    checkFiVec hc 0#64 nistSha512AbcMsg [] nistSha512AbcExpected (Or.inl rfl) &&
    checkFiVec hc 0#64 nistSha512TwoBlockMsg [] nistSha512TwoBlockExpected (Or.inl rfl) &&
    checkFiVec hc 1#64 rfc4231Tc1Key rfc4231Tc1Msg rfc4231Tc1Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 1#64 rfc4231Tc2Key rfc4231Tc2Msg rfc4231Tc2Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 1#64 rfc4231Tc3Key rfc4231Tc3Msg rfc4231Tc3Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 1#64 rfc4231Tc4Key rfc4231Tc4Msg rfc4231Tc4Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 1#64 rfc4231Tc6Key rfc4231Tc6Msg rfc4231Tc6Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 1#64 rfc4231Tc7Key rfc4231Tc7Msg rfc4231Tc7Expected (Or.inr (Or.inl rfl)) &&
    checkFiVec hc 2#64 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1PrkExpected (Or.inr (Or.inr rfl))

/-! ## 3. `PrintC` C99 & Header Code-Generation Smoke Checks -/

#guard
  match ppTModule sha512Mod, ppTHeader sha512Mod with
  | .ok cSrc, .ok hSrc =>
    !(cSrc.splitOn "sha512_hash").tail.isEmpty &&
    !(cSrc.splitOn "hmac_sha512").tail.isEmpty &&
    !(cSrc.splitOn "hkdf_extract_sha512").tail.isEmpty &&
    !(hSrc.splitOn "sha512_hash(").tail.isEmpty &&
    !(hSrc.splitOn "hmac_sha512(").tail.isEmpty &&
    !(hSrc.splitOn "hkdf_extract_sha512(").tail.isEmpty
  | _, _ => false

end LeanQbeTest.T.Sha512HmacTest
