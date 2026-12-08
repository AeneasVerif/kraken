/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Codecs.CborJsonCert
import LeanQbeTest.T.CodecsCborJson.CertX64
import LeanQbeTest.T.CodecsCborJson.CertArm64
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Codecs.CborProgram
meta import LeanQbe.T.Examples.Codecs.JsonProgram
meta import LeanQbe.T.Examples.Codecs.CborJsonCert
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.CodecsCborJson.CertX64
meta import LeanQbeTest.T.CodecsCborJson.CertArm64
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified RFC 8949 CBOR & RFC 8259 JSON End-to-End Test (`CodecsCborJsonTest`)

M6 private-import leaf verification suite covering:
1. Closed x86-64 & AArch64 `Realization byteSem` certificates over `cborUnit` and `jsonUnit`,
   `DualArchCborJsonCert`, cross-arch determinism, and dual-arch x64 <-> arm64 CBOR round-trip
   theorems (`≤ std3`, `#assert_std3`).
2. Kernel `#assert_std3` pure `Spec` KAT theorems for RFC 8949 deterministic CBOR canonicality,
   round-trip, overlong/indefinite/non-canonical float/unsorted-dup map/bad UTF-8 rejection, and
   RFC 8259 strict UTF-8 JSON valid/invalid corpus + depth bounds.
3. Differential parity across `FlatInterp` (`interpFlatCallBA`), `FastInterp` (`Pack64` +
   `checkPacked`), `PrintC` C99 (`-fsanitize=undefined,address,signed-integer-overflow,shift`),
   and native x86-64 `mmap` RX execution (`cborX64CodeImage` & `jsonX64CodeImage`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.CodecsCborJsonTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Codecs
open LeanQbeTest.T.CodecsCborJson

/-! ## 1. Closed Dual-Arch (`byteSem`) Realizations & `#assert_std3` Theorems -/

/-- Closed dual-arch certificate pairing x86-64 and AArch64 `byteSem` realizations. -/
noncomputable def cborJsonDualCert : DualArchCborJsonCert x64ByteSem arm64ByteSem :=
  DualArchCborJsonCert.mk cborX64Real cborArm64Real jsonX64Real jsonArm64Real
    (by rw [cborX64Real_exports]; exact List.mem_cons_self)
    (by rw [cborX64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      rw [cborX64Real_exports]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [cborArm64Real_exports]; exact List.mem_cons_self)
    (by rw [cborArm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      rw [cborArm64Real_exports]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [jsonX64Real_exports]; exact List.mem_cons_self)
    (by rw [jsonX64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [jsonArm64Real_exports]; exact List.mem_cons_self)
    (by rw [jsonArm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)

theorem cborEncode_x64_spec (isText : Bool) (dstCap : Nat := defaultCborCap) :
    cborX64Real.image.Spec x64ByteSem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  cborX64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborEncode_x64_spec isText dstCap

theorem cborEncode_arm64_spec (isText : Bool) (dstCap : Nat := defaultCborCap) :
    cborArm64Real.image.Spec arm64ByteSem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  cborArm64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborEncode_arm64_spec isText dstCap

theorem cborDecode_x64_spec (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    cborX64Real.image.Spec x64ByteSem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  cborX64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborDecode_x64_spec expectedMt dstCap

theorem cborDecode_arm64_spec (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    cborArm64Real.image.Spec arm64ByteSem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  cborArm64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborDecode_arm64_spec expectedMt dstCap

theorem cborValidateDet_x64_spec (workCap : Nat := cborWorkDetBytes) :
    cborX64Real.image.Spec x64ByteSem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  cborX64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborValidateDet_x64_spec workCap

theorem cborValidateDet_arm64_spec (workCap : Nat := cborWorkDetBytes) :
    cborArm64Real.image.Spec arm64ByteSem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  cborArm64Real_image ▸ LeanQbeTest.T.CodecsCborJson.cborValidateDet_arm64_spec workCap

theorem jsonValidate_x64_spec (workCap : Nat := jsonWorkBytes) :
    jsonX64Real.image.Spec x64ByteSem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  jsonX64Real_image ▸ LeanQbeTest.T.CodecsCborJson.jsonValidate_x64_spec workCap

theorem jsonValidate_arm64_spec (workCap : Nat := jsonWorkBytes) :
    jsonArm64Real.image.Spec arm64ByteSem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  jsonArm64Real_image ▸ LeanQbeTest.T.CodecsCborJson.jsonValidate_arm64_spec workCap

theorem jsonScanStats_x64_spec (workCap : Nat := jsonWorkBytes) :
    jsonX64Real.image.Spec x64ByteSem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  jsonX64Real_image ▸ LeanQbeTest.T.CodecsCborJson.jsonScanStats_x64_spec workCap

theorem jsonScanStats_arm64_spec (workCap : Nat := jsonWorkBytes) :
    jsonArm64Real.image.Spec arm64ByteSem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  jsonArm64Real_image ▸ LeanQbeTest.T.CodecsCborJson.jsonScanStats_arm64_spec workCap

theorem dual_cborValidateDet_cross_arch_eq {workCap : Nat} {bs : List UInt8}
    (hlen : bs.length + workCap ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : cborX64Real.image.Returns x64ByteSem "cbor_validate_det"
      (cborValidateDetAbi workCap) #[bs] obsX)
    (hrA : cborArm64Real.image.Returns arm64ByteSem "cbor_validate_det"
      (cborValidateDetAbi workCap) #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (if cborValidDetDepth (workCap / 40) bs then 1#64 else 0#64) :=
  cborJsonDualCert.cborValidateDet_cross_arch_eq hlen hrX hrA

theorem dual_jsonValidate_cross_arch_eq {workCap : Nat} {bs : List UInt8}
    (hlen : bs.length + workCap ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : jsonX64Real.image.Returns x64ByteSem "json_validate_bytes"
      (jsonValidateAbi workCap) #[bs] obsX)
    (hrA : jsonArm64Real.image.Returns arm64ByteSem "json_validate_bytes"
      (jsonValidateAbi workCap) #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (if (jsonScanStatsSpec workCap bs).isSome then 1#64 else 0#64) :=
  cborJsonDualCert.jsonValidate_cross_arch_eq hlen hrX hrA

theorem dual_jsonScanStats_cross_arch_eq {workCap : Nat} {bs : List UInt8}
    (hlen : bs.length + (workCap + jsonStatsOutBytes) ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : jsonX64Real.image.Returns x64ByteSem "json_scan_stats"
      (jsonScanStatsAbi workCap) #[bs] obsX)
    (hrA : jsonArm64Real.image.Returns arm64ByteSem "json_scan_stats"
      (jsonScanStatsAbi workCap) #[bs] obsA) :
    obsX = obsA ∧
    match jsonScanStatsSpec workCap bs with
    | some (vc, md, rk) =>
      obsX.rc = 1#64 ∧
      obsX.outs = #[bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md,
        BitVec.ofNat 64 rk]]
    | none => obsX.rc = 0#64 ∧ obsX.outs = #[List.replicate jsonStatsOutBytes 0] :=
  cborJsonDualCert.jsonScanStats_cross_arch_eq hlen hrX hrA

theorem dual_cbor_x64_to_arm64_roundtrip {isText : Bool} {encCap decCap : Nat} {src : List UInt8}
    (hutf : isText = true → validUtf8 src = true)
    (hec : 9 + src.length ≤ encCap) (hdc : src.length ≤ decCap)
    (hfitE : src.length + encCap ≤ maxNativeArenaBytes)
    (hfitD : encCap + decCap ≤ maxNativeArenaBytes)
    {obsE : NativeObs}
    (hretE : cborX64Real.image.Returns x64ByteSem "cbor_encode_bytes"
      (cborEncodeAbi isText encCap) #[src] obsE) :
    let enc := obsE.outs[0]!.take obsE.rc.toNat
    cborDecodeBytes (if isText then 3 else 2) enc = some src ∧
    ∃ obsD : NativeObs,
      cborArm64Real.image.Returns arm64ByteSem "cbor_decode_bytes"
        (cborDecodeAbi (if isText then 3 else 2) decCap) #[enc] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧ obsD.outs[0]!.take src.length = src :=
  cbor_roundtrip_real cborX64Real cborArm64Real
    cborJsonDualCert.hx64CborEnc cborJsonDualCert.harmCborDec
    hutf hec hdc hfitE hfitD hretE

theorem dual_cbor_arm64_to_x64_roundtrip {isText : Bool} {encCap decCap : Nat} {src : List UInt8}
    (hutf : isText = true → validUtf8 src = true)
    (hec : 9 + src.length ≤ encCap) (hdc : src.length ≤ decCap)
    (hfitE : src.length + encCap ≤ maxNativeArenaBytes)
    (hfitD : encCap + decCap ≤ maxNativeArenaBytes)
    {obsE : NativeObs}
    (hretE : cborArm64Real.image.Returns arm64ByteSem "cbor_encode_bytes"
      (cborEncodeAbi isText encCap) #[src] obsE) :
    let enc := obsE.outs[0]!.take obsE.rc.toNat
    cborDecodeBytes (if isText then 3 else 2) enc = some src ∧
    ∃ obsD : NativeObs,
      cborX64Real.image.Returns x64ByteSem "cbor_decode_bytes"
        (cborDecodeAbi (if isText then 3 else 2) decCap) #[enc] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧ obsD.outs[0]!.take src.length = src :=
  cbor_roundtrip_real cborArm64Real cborX64Real
    cborJsonDualCert.harmCborEnc cborJsonDualCert.hx64CborDec
    hutf hec hdc hfitE hfitD hretE

/-! ## 2. Kernel `≤ std3` KAT Theorems & `PrintC` Sanity -/

theorem cbor_encode_decode_kats :
    cborEncodeBytes false [] = some [0x40] ∧
    cborDecodeBytes 2 [0x40] = some [] ∧
    cborEncodeBytes true "café".toUTF8.data.toList =
      some [0x65, 0x63, 0x61, 0x66, 0xc3, 0xa9] ∧
    cborDecodeBytes 3 [0x65, 0x63, 0x61, 0x66, 0xc3, 0xa9] =
      some "café".toUTF8.data.toList ∧
    cborEncodeBytes true [0xc0, 0x80] = none ∧
    cborDecodeBytes 2 [0x58, 0x01, 0xaa] = none ∧
    cborDecodeBytes 3 [0x62, 0xed, 0xa0, 0x80] = none ∧
    cborDecodeBytes 2 [0x42, 0x01] = none := by
  decide

theorem cbor_valid_det_kats :
    cborValidDet [0x00] = true ∧
    cborValidDet [0x17] = true ∧
    cborValidDet [0x18, 0x18] = true ∧
    cborValidDet [0x19, 0x01, 0x00] = true ∧
    cborValidDet [0x20] = true ∧
    cborValidDet [0x38, 0xff] = true ∧
    cborValidDet [0x40] = true ∧
    cborValidDet [0x60] = true ∧
    cborValidDet [0x63, 0x61, 0x62, 0x63] = true ∧
    cborValidDet [0x82, 0x01, 0x81, 0x61, 0x78] = true ∧
    cborValidDet [0xa2, 0x01, 0x02, 0x02, 0x03] = true ∧
    cborValidDet [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02] = true ∧
    cborValidDet [0xc1, 0x1a, 0x51, 0x4b, 0x67, 0xb0] = true ∧
    cborValidDet [0xf4] = true ∧
    cborValidDet [0xf5] = true ∧
    cborValidDet [0xf6] = true ∧
    cborValidDet [0xf8, 0x20] = true ∧
    cborValidDet [0xf9, 0x00, 0x00] = true ∧
    cborValidDet [0xf9, 0x3e, 0x00] = true ∧
    cborValidDet [0xf9, 0x7e, 0x00] = true ∧
    cborValidDet [0xfa, 0x47, 0xc3, 0x50, 0x00] = true ∧
    cborValidDet [0xfb, 0x3f, 0xf1, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a] = true := by
  decide +kernel

theorem cbor_invalid_det_kats :
    cborValidDet [] = false ∧
    cborValidDet [0x00, 0x00] = false ∧
    cborValidDet [0x18] = false ∧
    cborValidDet [0x43, 0x01, 0x02] = false ∧
    cborValidDet [0x5f, 0xff] = false ∧
    cborValidDet [0x7f, 0xff] = false ∧
    cborValidDet [0x9f, 0xff] = false ∧
    cborValidDet [0xbf, 0xff] = false ∧
    cborValidDet [0x18, 0x17] = false ∧
    cborValidDet [0x19, 0x00, 0xff] = false ∧
    cborValidDet [0x1a, 0x00, 0x00, 0xff, 0xff] = false ∧
    cborValidDet [0xf8, 0x1f] = false ∧
    cborValidDet [0xf9, 0x7e, 0x01] = false ∧
    cborValidDet [0xfa, 0x7f, 0xc0, 0x00, 0x00] = false ∧
    cborValidDet [0xfa, 0x00, 0x00, 0x00, 0x00] = false ∧
    cborValidDet [0xfa, 0x3f, 0xc0, 0x00, 0x00] = false ∧
    cborValidDet [0xfb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = false ∧
    cborValidDet [0xa2, 0x02, 0x01, 0x01, 0x02] = false ∧
    cborValidDet [0xa2, 0x01, 0x01, 0x01, 0x02] = false ∧
    cborValidDet [0xa2, 0x62, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02] = false ∧
    cborValidDet [0x62, 0xc0, 0x80] = false ∧
    cborValidDet [0x63, 0xed, 0xa0, 0x80] = false ∧
    cborValidDetDepth 1 [0x81, 0x81, 0x00] = false := by
  decide +kernel

theorem json_valid_kats :
    jsonScanStatsSpec 64 "null".toUTF8.data.toList = some (1, 0, jsonKindNull) ∧
    jsonScanStatsSpec 64 "true".toUTF8.data.toList = some (1, 0, jsonKindBool) ∧
    jsonScanStatsSpec 64 "false".toUTF8.data.toList = some (1, 0, jsonKindBool) ∧
    jsonScanStatsSpec 64 "-123.45e+6".toUTF8.data.toList = some (1, 0, jsonKindNum) ∧
    jsonScanStatsSpec 64 "\"hi\\u0020\\n€\"".toUTF8.data.toList =
      some (1, 0, jsonKindStr) ∧
    jsonScanStatsSpec 64 " [ ] ".toUTF8.data.toList = some (1, 1, jsonKindArr) ∧
    jsonScanStatsSpec 64 " {} ".toUTF8.data.toList = some (1, 1, jsonKindObj) ∧
    jsonScanStatsSpec 64 "{\"a\":[1,true,null],\"b\":{\"c\":\"ok\"}}".toUTF8.data.toList =
      some (7, 2, jsonKindObj) := by
  decide +kernel

theorem json_invalid_kats :
    jsonScanStatsSpec 64 "".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "   \t\r\n ".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "[1,]".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "{\"a\":1,}".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "01".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "-01".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "1.".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 ".5".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "1e".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "NaN".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "\"\\x\"".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "\"\\u12\"".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 [0x22, 0x01, 0x22] = none ∧
    jsonScanStatsSpec 64 [0x22, 0xc0, 0x80, 0x22] = none ∧
    jsonScanStatsSpec 64 [0x22, 0xed, 0xa0, 0x80, 0x22] = none ∧
    jsonScanStatsSpec 64 "1 2".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "[1".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "{\"a\" 1}".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 64 "{1:2}".toUTF8.data.toList = none ∧
    jsonScanStatsSpec 2 "[[[1]]]".toUTF8.data.toList = none := by
  decide +kernel

#guard (ppTHeaderPrefixed "c0_" "" cborModule).isOk
#guard (ppTModulePrefixed "c0_" "" cborModule).isOk
#guard (ppTHeaderPrefixed "c0_" "" jsonModule).isOk
#guard (ppTModulePrefixed "c0_" "" jsonModule).isOk

/-! ## 3. Strict `#assert_std3` & `AxiomAudit` Kernel Environment Guards -/

run_meta do
  LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
    [ ``cborX64Real
    , ``cborArm64Real
    , ``jsonX64Real
    , ``jsonArm64Real
    , ``cborJsonDualCert
    , ``cborEncode_x64_spec
    , ``cborEncode_arm64_spec
    , ``cborDecode_x64_spec
    , ``cborDecode_arm64_spec
    , ``cborValidateDet_x64_spec
    , ``cborValidateDet_arm64_spec
    , ``jsonValidate_x64_spec
    , ``jsonValidate_arm64_spec
    , ``jsonScanStats_x64_spec
    , ``jsonScanStats_arm64_spec
    , ``dual_cborValidateDet_cross_arch_eq
    , ``dual_jsonValidate_cross_arch_eq
    , ``dual_jsonScanStats_cross_arch_eq
    , ``dual_cbor_x64_to_arm64_roundtrip
    , ``dual_cbor_arm64_to_x64_roundtrip
    ]

#assert_std3 DualArchCborJsonCert.cborValidateDet_cross_arch_eq
#assert_std3 DualArchCborJsonCert.jsonValidate_cross_arch_eq
#assert_std3 DualArchCborJsonCert.jsonScanStats_cross_arch_eq
#assert_std3 cbor_roundtrip_real
#assert_std3 cbor_encode_decode_kats
#assert_std3 cbor_valid_det_kats
#assert_std3 cbor_invalid_det_kats
#assert_std3 json_valid_kats
#assert_std3 json_invalid_kats

/-! ## 4. Runtime `FlatInterp`, `FastInterp Pack64`, `PrintC` ASan+UBSan, & Native x64 -/

private def mkTestBytes (n : Nat) (utf8Mode : Bool) (seed : Nat := 0) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let b : UInt8 :=
      if utf8Mode then
        let m := i % 10
        let j := i + seed * 10
        if m < 4 then UInt8.ofNat ('a'.toNat + (j % 26))
        else if m == 4 then 0xc3
        else if m == 5 then 0xa9
        else if m == 6 then 0xe2
        else if m == 7 then 0x82
        else if m == 8 then 0xac
        else UInt8.ofNat ('0'.toNat + ((j / 10) % 10))
      else
        UInt8.ofNat (((i + seed) * 73 + (i >>> 3) * 19 + 0x5a) % 256)
    out := out.push b
  return out

private def cborDetCases : Array (String × List UInt8 × Nat × Bool) := #[
  ("uint_0", [0x00], 64, true),
  ("uint_23", [0x17], 64, true),
  ("uint_24", [0x18, 0x18], 64, true),
  ("uint_256", [0x19, 0x01, 0x00], 64, true),
  ("nint_neg1", [0x20], 64, true),
  ("bstr_3", [0x43, 0x01, 0x02, 0x03], 64, true),
  ("tstr_utf8", [0x65, 0x63, 0x61, 0x66, 0xc3, 0xa9], 64, true),
  ("arr_nested", [0x82, 0x01, 0x82, 0xf5, 0xf6], 160, true),
  ("map_sorted_int", [0xa2, 0x01, 0x02, 0x02, 0x03], 160, true),
  ("map_sorted_str", [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02], 160, true),
  ("tag_1", [0xc1, 0x1a, 0x51, 0x4b, 0x67, 0xb0], 160, true),
  ("f16_zero", [0xf9, 0x00, 0x00], 64, true),
  ("f16_nan_canon", [0xf9, 0x7e, 0x00], 64, true),
  ("f32_canon", [0xfa, 0x47, 0xc3, 0x50, 0x00], 64, true),
  ("f64_canon", [0xfb, 0x3f, 0xf1, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a], 64, true),
  ("empty_reject", [], 64, false),
  ("trailing_reject", [0x00, 0x01], 64, false),
  ("indef_bstr_reject", [0x5f, 0xff], 64, false),
  ("indef_arr_reject", [0x9f, 0xff], 64, false),
  ("overlong_u8", [0x18, 0x17], 64, false),
  ("overlong_u16", [0x19, 0x00, 0xff], 64, false),
  ("overlong_u32", [0x1a, 0x00, 0x00, 0xff, 0xff], 64, false),
  ("overlong_simple", [0xf8, 0x1f], 64, false),
  ("bad_f16_nan", [0xf9, 0x7e, 0x01], 64, false),
  ("bad_f32_nan", [0xfa, 0x7f, 0xc0, 0x00, 0x00], 64, false),
  ("bad_f32_zero", [0xfa, 0x00, 0x00, 0x00, 0x00], 64, false),
  ("bad_f32_1p5", [0xfa, 0x3f, 0xc0, 0x00, 0x00], 64, false),
  ("bad_f64_zero", [0xfb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 64, false),
  ("unsorted_map", [0xa2, 0x02, 0x01, 0x01, 0x02], 160, false),
  ("dup_map", [0xa2, 0x01, 0x01, 0x01, 0x02], 160, false),
  ("bad_utf8_tstr", [0x62, 0xc0, 0x80], 64, false),
  ("depth_overflow", [0x81, 0x81, 0x00], 40, false)
]

private def jsonCorpusCases : Array (String × List UInt8 × Nat × Bool) := #[
  ("null", "null".toUTF8.data.toList, 64, true),
  ("true", "true".toUTF8.data.toList, 64, true),
  ("false", "false".toUTF8.data.toList, 64, true),
  ("num_exp", "-123.45e+6".toUTF8.data.toList, 64, true),
  ("str_esc", "\"a\\n\\t\\u0041€😀\"".toUTF8.data.toList, 64, true),
  ("arr_empty", " [ ] ".toUTF8.data.toList, 64, true),
  ("obj_nested", "{\"k\":[1,false,null,\"z\"],\"m\":{\"x\":0}}".toUTF8.data.toList, 64, true),
  ("depth_exact", "[[[1]]]".toUTF8.data.toList, 3, true),
  ("depth_over", "[[[1]]]".toUTF8.data.toList, 2, false),
  ("empty_bad", "".toUTF8.data.toList, 64, false),
  ("trail_comma", "[1,]".toUTF8.data.toList, 64, false),
  ("lead_zero", "01".toUTF8.data.toList, 64, false),
  ("neg_lead_zero", "-01".toUTF8.data.toList, 64, false),
  ("trail_dot", "1.".toUTF8.data.toList, 64, false),
  ("lead_dot", ".5".toUTF8.data.toList, 64, false),
  ("bad_exp", "1e+".toUTF8.data.toList, 64, false),
  ("bad_esc", "\"\\q\"".toUTF8.data.toList, 64, false),
  ("bad_uesc", "\"\\u12z4\"".toUTF8.data.toList, 64, false),
  ("ctrl_str", [0x22, 0x1f, 0x22], 64, false),
  ("overlong_utf8", [0x22, 0xc0, 0xaf, 0x22], 64, false),
  ("surr_utf8", [0x22, 0xed, 0xa0, 0x80, 0x22], 64, false),
  ("trail_tok", "true false".toUTF8.data.toList, 64, false),
  ("unclosed", "{\"a\":1".toUTF8.data.toList, 64, false),
  ("no_colon", "{\"a\" 1}".toUTF8.data.toList, 64, false)
]

private def fmtInterpErr : InterpBAResult → String
  | .ok rc outs => s!"ok(rc={rc}, outs={outs.size})"
  | .outOfFuel => "outOfFuel"
  | .ub => "ub"
  | .badAbi => "badAbi"

private def runFlatAndFastChecks : IO (Nat × Nat) := do
  let flatFuel : Nat := 2000000
  let cborFm := FlatModule.ofModule cborModule
  let jsonFm := FlatModule.ofModule jsonModule
  match hcC : FastInterp.compile cborModule, hcJ : FastInterp.compile jsonModule with
  | .error e, _ => throw <| IO.userError s!"FastInterp.compile cborModule failed: {repr e}"
  | _, .error e => throw <| IO.userError s!"FastInterp.compile jsonModule failed: {repr e}"
  | .ok _, .ok _ =>
    let vc := cborVerifiedMod hcC
    let ppc := cborPackedProg hcC
    let vj := jsonVerifiedMod hcJ
    let ppj := jsonPackedProg hcJ
    unless checkPacked vc.P ppc && checkPacked vj.P ppj do
      throw <| IO.userError "checkPacked failed for cborVerifiedMod/jsonVerifiedMod"
    let mut nCbor := 0
    let mut nJson := 0
    -- 4a. CBOR encode/decode round-trip & negative cases across FlatInterp + FastInterp + Spec
    for (isText, bsList) in [
        (false, []),
        (false, (mkTestBytes 23 false).data.toList),
        (false, (mkTestBytes 256 false).data.toList),
        (true, []),
        (true, "café€😀".toUTF8.data.toList),
        (true, (mkTestBytes 300 true).data.toList),
        (true, [0xc0, 0x80]),
        (true, [0xed, 0xa0, 0x80])
      ] do
      let src : ByteArray := ⟨bsList.toArray⟩
      let encCap := 512
      let mtU : UInt64 := if isText then 3 else 2
      if hFit : src.size + encCap < USize.size then
        if hCapNe : encCap < 2 ^ 64 - 1 then
          let specEnc := cborEncodeBytes isText bsList
          let fiEnc := cborEncodeFiRun hcC ppc isText encCap src hFit hCapNe
          let wantEnc := specEnc.map fun e => (⟨e.toArray⟩ : ByteArray)
          unless fiEnc == wantEnc do
            throw <| IO.userError s!"FastInterp cborEncode mismatch len={src.size} t={isText}"
          if hDomE : src.size + encCap ≤ maxNativeArenaBytes then
            match interpFlatCallBA cborFm "cbor_encode_bytes"
                (cborEncodeAbi isText encCap) #[src] flatFuel with
            | .ok rc outs =>
              let flatEnc := if rc == 0xffffffffffffffff then none
                else some (outs[0]!.extract 0 rc.toNat)
              unless flatEnc == fiEnc do
                throw <| IO.userError s!"FlatInterp cborEncode mismatch t={isText}"
            | other =>
              throw <| IO.userError s!"FlatInterp cborEncode error: {fmtInterpErr other}"
          match fiEnc with
          | none => pure ()
          | some enc =>
            if hFitD : enc.size + encCap < USize.size then
              let fiDec := cborDecodeFiRun hcC ppc mtU encCap enc hFitD hCapNe
              unless fiDec == some src do
                throw <| IO.userError "FastInterp cborDecode round-trip mismatch"
              let fiDet := cborValidateDetFiRun hcC ppc 160 enc (by omega)
              unless fiDet == 1 do
                throw <| IO.userError "FastInterp cborValidateDet rejected canonical encoded item"
              match interpFlatCallBA cborFm "cbor_decode_bytes"
                  (cborDecodeAbi mtU encCap) #[enc] flatFuel with
              | .ok rc outs =>
                let flatDec := if rc == 0xffffffffffffffff then none
                  else some (outs[0]!.extract 0 rc.toNat)
                unless flatDec == some src do
                  throw <| IO.userError "FlatInterp cborDecode round-trip mismatch"
              | other =>
                throw <| IO.userError s!"FlatInterp cborDecode error: {fmtInterpErr other}"
          nCbor := nCbor + 1
    -- 4b. CBOR det validator corpus + mutations (Spec vs FlatInterp vs FastInterp)
    let mut detCases := cborDetCases
    let sampleMap : List UInt8 := [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0x03, 0x04]
    for k in [:12] do
      let idx := k % sampleMap.length
      let mutBs := sampleMap.set idx (sampleMap[idx]! ^^^ UInt8.ofNat ((k * 31 + 1) % 255 + 1))
      detCases := detCases.push (s!"mut_{k}", mutBs, 160, cborValidDetDepth 4 mutBs)
    for (lbl, bsList, cap, expValid) in detCases do
      let bs : ByteArray := ⟨bsList.toArray⟩
      let specOk := cborValidDetDepth (cap / 40) bsList
      unless specOk == expValid do
        throw <| IO.userError s!"Spec cborValidDet mismatch for {lbl}: got {specOk}"
      if hFit : bs.size + cap < USize.size then
        let wantRc : UInt64 := if specOk then 1 else 0
        let fiRc := cborValidateDetFiRun hcC ppc cap bs hFit
        unless fiRc == wantRc do
          throw <| IO.userError s!"FastInterp cborValidateDet mismatch for {lbl}"
        match interpFlatCallBA cborFm "cbor_validate_det"
            (cborValidateDetAbi cap) #[bs] flatFuel with
        | .ok rc _ =>
          unless rc == wantRc do
            throw <| IO.userError s!"FlatInterp cborValidateDet mismatch for {lbl}"
        | other =>
          throw (IO.userError s!"FlatInterp cborValidateDet ({lbl}): {fmtInterpErr other}")
        nCbor := nCbor + 1
    -- 4c. JSON validate + stats corpus (Spec vs FlatInterp vs FastInterp)
    let mut jCases := jsonCorpusCases
    let sampleJson := "{\"arr\":[1,2.5e1,true,false,null,\"hi\\n\"],\"z\":{}}".toUTF8.data.toList
    for k in [:16] do
      let idx := (k * 7 + 1) % sampleJson.length
      let mutJ := sampleJson.set idx (sampleJson[idx]! ^^^ 0x80)
      jCases := jCases.push (s!"jmut_{k}", mutJ, 64, (jsonScanStatsSpec 64 mutJ).isSome)
    for (lbl, bsList, cap, expValid) in jCases do
      let bs : ByteArray := ⟨bsList.toArray⟩
      let specStats := jsonScanStatsSpec cap bsList
      unless specStats.isSome == expValid do
        throw <| IO.userError s!"Spec json mismatch for {lbl}"
      let wantRc : UInt64 := if specStats.isSome then 1 else 0
      if hLt : bs.size < 2 ^ 64 - 1 then
        if hFitV : bs.size + cap < USize.size then
          let fiV := jsonValidateFiRun hcJ ppj cap bs hLt hFitV
          unless fiV == wantRc do
            throw <| IO.userError s!"FastInterp jsonValidate mismatch for {lbl}"
          match interpFlatCallBA jsonFm "json_validate_bytes"
              (jsonValidateAbi cap) #[bs] flatFuel with
          | .ok rc _ =>
            unless rc == wantRc do
              throw <| IO.userError s!"FlatInterp jsonValidate mismatch for {lbl}"
          | other =>
            throw (IO.userError s!"FlatInterp jsonValidate ({lbl}): {fmtInterpErr other}")
        if hFitS : bs.size + cap + jsonStatsOutBytes < USize.size then
          let fiS := jsonScanStatsFiRun hcJ ppj cap bs hLt hFitS
          let wantS : Option ByteArray := match specStats with
            | some (vc, md, rk) =>
              some ⟨(bytesOf (t := i64)
                [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]).toArray⟩
            | none => none
          unless fiS == wantS do
            throw <| IO.userError s!"FastInterp jsonScanStats mismatch for {lbl}"
          match interpFlatCallBA jsonFm "json_scan_stats"
              (jsonScanStatsAbi cap) #[bs] flatFuel with
          | .ok rc outs =>
            let flatS := if rc == 0 then none else some outs[0]!
            unless flatS == wantS do
              throw <| IO.userError s!"FlatInterp jsonScanStats mismatch for {lbl}"
          | other =>
            throw (IO.userError s!"FlatInterp jsonScanStats ({lbl}): {fmtInterpErr other}")
          nJson := nJson + 1
    return (nCbor, nJson)

private def formatHexArray (name : String) (bs : ByteArray) : String := Id.run do
  let mut out := s!"static const uint8_t {name}[{bs.size}] = \{\n  "
  for i in [:bs.size] do
    let v := bs[i]!.toNat
    out := out ++ s!"0x{Nat.digitChar (v / 16)}{Nat.digitChar (v % 16)}"
    if i + 1 < bs.size then
      out := out ++ (if (i + 1) % 12 == 0 then ",\n  " else ", ")
  return out ++ "\n};\n"

private def formatCaseTable (arrName elemPfx : String)
    (cases : Array (String × List UInt8 × Nat × Bool)) : String := Id.run do
  let mut s := ""
  for i in [:cases.size] do
    let (_, bs, _, _) := cases[i]!
    let hex := String.intercalate ", "
      (bs.map fun b => s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}")
    let decl := if bs.isEmpty then s!"static const uint8_t {elemPfx}_{i}[1] = \{0};"
      else s!"static const uint8_t {elemPfx}_{i}[{bs.length}] = \{{hex}};"
    s := s ++ decl ++ "\n"
  s := s ++ s!"static const cj_case_t {arrName}[{cases.size}] = \{\n"
  for i in [:cases.size] do
    let (_, bs, cap, ok) := cases[i]!
    s := s ++ s!"  \{ {elemPfx}_{i}, {bs.length}, {cap}ULL, {if ok then 1 else 0}ULL },\n"
  return s ++ "};\n"

private def formatCasesC : String :=
  "typedef struct { const uint8_t *p; size_t len; uint64_t cap; uint64_t ok; } cj_case_t;\n" ++
  formatCaseTable "CBOR_CASES" "cd" cborDetCases ++
  formatCaseTable "JSON_CASES" "jd" jsonCorpusCases

private def cVerifyHarness (oCE oCD oCV oJV oJS : Nat) : String :=
  "#define _GNU_SOURCE\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <sys/mman.h>\n" ++
  "#include \"cbor_c0.h\"\n#include \"json_c0.h\"\n" ++
  formatCasesC ++
  "static void *map_wx(const uint8_t *src, size_t len) {\n" ++
  "  size_t cap = ((len + 4095) / 4096) * 4096;\n  if (!cap) cap = 4096;\n" ++
  "  void *p = mmap(NULL, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) exit(10);\n  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, cap, PROT_READ | PROT_EXEC) != 0) exit(11);\n  return p;\n}\n" ++
  "typedef uint64_t (*ce_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*cd_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*cv_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*jv_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*js_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "int main(void) {\n" ++
  "  ce_t nat_ce = NULL; cd_t nat_cd = NULL; cv_t nat_cv = NULL;\n" ++
  "  jv_t nat_jv = NULL; js_t nat_js = NULL;\n" ++
  "#if defined(__x86_64__)\n" ++
  "  uint8_t *cb = (uint8_t *)map_wx(CBOR_IMG, sizeof(CBOR_IMG));\n" ++
  "  uint8_t *jb = (uint8_t *)map_wx(JSON_IMG, sizeof(JSON_IMG));\n" ++
  s!"  nat_ce = (ce_t)(cb + {oCE}); nat_cd = (cd_t)(cb + {oCD}); nat_cv = (cv_t)(cb + {oCV});\n" ++
  s!"  nat_jv = (jv_t)(jb + {oJV}); nat_js = (js_t)(jb + {oJS});\n" ++
  "#endif\n" ++
  "  uint8_t *work = (uint8_t *)calloc(1, 16384);\n  uint64_t stats[3] = {0, 0, 0};\n" ++
  s!"  for (size_t i = 0; i < {cborDetCases.size}; ++i) \{\n" ++
  "    size_t l = CBOR_CASES[i].len;\n" ++
  "    uint8_t *buf = (uint8_t *)malloc(l ? l : 1);\n" ++
  "    if (l) memcpy(buf, CBOR_CASES[i].p, l);\n" ++
  "    memset(work, 0, 16384);\n" ++
  "    uint64_t rc = c0_cbor_validate_det((uint64_t)(uintptr_t)buf, l,\n" ++
  "      (uint64_t)(uintptr_t)work, CBOR_CASES[i].cap);\n" ++
  "    if (rc != CBOR_CASES[i].ok) return 2;\n" ++
  "    if (nat_cv) {\n" ++
  "      memset(work, 0, 16384);\n" ++
  "      if (nat_cv((uint64_t)(uintptr_t)buf, l, (uint64_t)(uintptr_t)work,\n" ++
  "                 CBOR_CASES[i].cap) != CBOR_CASES[i].ok) return 3;\n" ++
  "    }\n    free(buf);\n  }\n" ++
  "  uint8_t src_rt[64];\n" ++
  "  for (size_t i = 0; i < 64; ++i) src_rt[i] = (uint8_t)('a' + (i % 26));\n" ++
  "  uint8_t enc[128], dec[128];\n" ++
  "  for (int is_txt = 0; is_txt <= 1; ++is_txt) {\n" ++
  "    uint64_t el = c0_cbor_encode_bytes((uint64_t)(uintptr_t)src_rt, 64,\n" ++
  "      (uint64_t)(uintptr_t)enc, 128, (uint64_t)is_txt);\n" ++
  "    if (el != 66ULL) return 4;\n" ++
  "    if (c0_cbor_validate_det((uint64_t)(uintptr_t)enc, el,\n" ++
  "        (uint64_t)(uintptr_t)work, 16384) != 1ULL) return 5;\n" ++
  "    uint64_t dl = c0_cbor_decode_bytes((uint64_t)(uintptr_t)enc, el,\n" ++
  "      (uint64_t)(uintptr_t)dec, 128, is_txt ? 3ULL : 2ULL);\n" ++
  "    if (dl != 64ULL || memcmp(src_rt, dec, 64) != 0) return 6;\n" ++
  "    if (nat_ce && nat_cd && nat_cv) {\n" ++
  "      memset(enc, 0, 128); memset(dec, 0, 128);\n" ++
  "      uint64_t nel = nat_ce((uint64_t)(uintptr_t)src_rt, 64,\n" ++
  "        (uint64_t)(uintptr_t)enc, 128, (uint64_t)is_txt);\n" ++
  "      if (nel != 66ULL) return 7;\n" ++
  "      if (nat_cv((uint64_t)(uintptr_t)enc, nel, (uint64_t)(uintptr_t)work, 16384) != 1ULL)\n" ++
  "        return 8;\n" ++
  "      uint64_t ndl = nat_cd((uint64_t)(uintptr_t)enc, nel,\n" ++
  "        (uint64_t)(uintptr_t)dec, 128, is_txt ? 3ULL : 2ULL);\n" ++
  "      if (ndl != 64ULL || memcmp(src_rt, dec, 64) != 0) return 9;\n" ++
  "    }\n  }\n" ++
  s!"  for (size_t i = 0; i < {jsonCorpusCases.size}; ++i) \{\n" ++
  "    size_t l = JSON_CASES[i].len;\n" ++
  "    uint8_t *buf = (uint8_t *)malloc(l ? l : 1);\n" ++
  "    if (l) memcpy(buf, JSON_CASES[i].p, l);\n" ++
  "    memset(work, 0, 16384); memset(stats, 0, sizeof(stats));\n" ++
  "    uint64_t rc = c0_json_validate_bytes((uint64_t)(uintptr_t)buf, l,\n" ++
  "      (uint64_t)(uintptr_t)work, JSON_CASES[i].cap);\n" ++
  "    if (rc != JSON_CASES[i].ok) return 10;\n" ++
  "    uint64_t rcs = c0_json_scan_stats((uint64_t)(uintptr_t)buf, l,\n" ++
  "      (uint64_t)(uintptr_t)work, JSON_CASES[i].cap, (uint64_t)(uintptr_t)stats);\n" ++
  "    if (rcs != JSON_CASES[i].ok) return 11;\n" ++
  "    if (nat_jv && nat_js) {\n" ++
  "      uint64_t nstats[3] = {0, 0, 0};\n" ++
  "      if (nat_jv((uint64_t)(uintptr_t)buf, l, (uint64_t)(uintptr_t)work,\n" ++
  "                 JSON_CASES[i].cap) != JSON_CASES[i].ok) return 12;\n" ++
  "      if (nat_js((uint64_t)(uintptr_t)buf, l, (uint64_t)(uintptr_t)work,\n" ++
  "                 JSON_CASES[i].cap,\n" ++
  "                 (uint64_t)(uintptr_t)nstats) != JSON_CASES[i].ok) return 13;\n" ++
  "      if (memcmp(stats, nstats, sizeof(stats)) != 0) return 14;\n" ++
  "    }\n    free(buf);\n  }\n" ++
  "  free(work);\n  return 0;\n}\n"

private def getEntryOff (img : CodeImage) (sym : String) : IO Nat :=
  match img.entry? sym with
  | some off => pure off
  | none => throw <| IO.userError s!"missing CodeImage entry '{sym}'"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  unless res.exitCode == 0 do
    throw <| IO.userError
      s!"{cmd} failed (exit {res.exitCode}):\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
  return res.stdout

private def runNativeAsanChecks (nCbor nJson : Nat) : IO Unit := do
  let cH ← match ppTHeaderPrefixed "c0_" "" cborModule with
    | .ok s => pure s | .error e => throw <| IO.userError s!"ppTHeaderPrefixed cbor: {e}"
  let cTu ← match ppTModulePrefixed "c0_" "" cborModule with
    | .ok s => pure s | .error e => throw <| IO.userError s!"ppTModulePrefixed cbor: {e}"
  let jH ← match ppTHeaderPrefixed "c0_" "" jsonModule with
    | .ok s => pure s | .error e => throw <| IO.userError s!"ppTHeaderPrefixed json: {e}"
  let jTu ← match ppTModulePrefixed "c0_" "" jsonModule with
    | .ok s => pure s | .error e => throw <| IO.userError s!"ppTModulePrefixed json: {e}"
  let cImg := cborX64CodeImage
  let jImg := jsonX64CodeImage
  let oCE ← getEntryOff cImg "cbor_encode_bytes"
  let oCD ← getEntryOff cImg "cbor_decode_bytes"
  let oCV ← getEntryOff cImg "cbor_validate_det"
  let oJV ← getEntryOff jImg "json_validate_bytes"
  let oJS ← getEntryOff jImg "json_scan_stats"
  let appClang := (← IO.appDir) / "clang"
  let clangCmd := if (← appClang.pathExists) then appClang.toString else "clang"
  let gccInc := (← runCmdChecked "cc" #["--print-file-name=include"]).trimAscii.toString
  let pid ← IO.Process.getPID
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_cbor_json_test_{pid}"
  IO.FS.createDirAll tmpDir
  try
    let (chP, ccP) := (tmpDir / "cbor_c0.h", tmpDir / "cbor_c0.c")
    let (jhP, jcP) := (tmpDir / "json_c0.h", tmpDir / "json_c0.c")
    let mainP := tmpDir / "verify.c"
    let (cO, jO, mO, binP) := (tmpDir / "c.o", tmpDir / "j.o", tmpDir / "m.o", tmpDir / "bin")
    IO.FS.writeFile chP cH; IO.FS.writeFile ccP cTu
    IO.FS.writeFile jhP jH; IO.FS.writeFile jcP jTu
    IO.FS.writeFile mainP
      ("#include <stdint.h>\n" ++ formatHexArray "CBOR_IMG" cImg.text ++
        formatHexArray "JSON_IMG" jImg.text ++ cVerifyHarness oCE oCD oCV oJV oJS)
    let cflags := #[
      "-isystem", gccInc, "-O2", "-g", "-std=c99", "-Wall", "-Wextra", "-Werror",
      "-fsanitize=undefined,address,signed-integer-overflow,shift",
      "-fno-sanitize-recover=all", "-ILeanQbe/T/Runtime", s!"-I{tmpDir}"
    ]
    let _ ← runCmdChecked clangCmd (cflags ++ #["-c", ccP.toString, "-o", cO.toString])
    let _ ← runCmdChecked clangCmd (cflags ++ #["-c", jcP.toString, "-o", jO.toString])
    let _ ← runCmdChecked clangCmd (cflags ++ #["-c", mainP.toString, "-o", mO.toString])
    let _ ← runCmdChecked "cc" #[
      "-O2", "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
      "-o", binP.toString, cO.toString, jO.toString, mO.toString
    ]
    let _ ← runCmdChecked binP.toString #[]
    IO.println s!"[CodecsCborJson] cborCases={nCbor} jsonCases={nJson} parity=PASS (ASan+UBSan+x64)"
  finally
    IO.FS.removeDirAll tmpDir |>.catchExceptions fun _ => pure ()

/-- Execute full Spec / FlatInterp / FastInterp / PrintC ASan+UBSan / Native x86-64 parity. -/
def runAll : IO Unit := do
  let (nCbor, nJson) ← runFlatAndFastChecks
  runNativeAsanChecks nCbor nJson

/-- Standalone executable entry point. -/
def main : IO UInt32 := do
  runAll
  return 0

#eval runAll

end LeanQbeTest.T.CodecsCborJsonTest
