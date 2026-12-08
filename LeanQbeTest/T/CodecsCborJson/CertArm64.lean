/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.CborJsonCert
public import LeanQbe.T.Native.ExecConfig
import LeanQbeTest.T.CodecsCborJson.StageArm64
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Codecs.CborJsonCert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 `byteSem` Realizations for CBOR & JSON (`CodecsCborJson.CertArm64`)

Constructs closed host-free AArch64 realizations
(`cborArm64Real : Realization arm64ByteSem cborUnit`,
`jsonArm64Real : Realization arm64ByteSem jsonUnit`, `≤ std3`), keeping all `Kraken.AArch64`
imports module-private.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.CodecsCborJson

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Codecs
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.AsmV2.ImageCheck

/-- Closed AArch64 machine semantics exported without leaking `Kraken.AArch64` syntax. -/
public noncomputable def arm64ByteSem : NativeSem :=
  LeanQbe.T.Arm64.Native.byteSem

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check cborArm64Img := cborArm64Cert.code
  exports ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check jsonArm64Img := jsonArm64Cert.code
  exports ["json_validate_bytes", "json_scan_stats"]

private theorem cbor_arm64_abiClean : abiClean cborArm64Cert.code = true := by
  t_kernel_rfl

private theorem json_arm64_abiClean : abiClean jsonArm64Cert.code = true := by
  t_kernel_rfl

private theorem cbor_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cborArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cborArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private theorem json_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + jsonArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf jsonArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def cborArm64RealRaw : Realization arm64ByteSem cborUnit :=
  realizeLinked cborUnit cborArm64Cert (by decide)
    cborArm64Img.image
    ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat cborArm64Img.core))
    (imageHostOf cborArm64Img.core) cborArm64Img.hosts
    cbor_arm64_abiClean cbor_arm64_noLitAddr

private noncomputable def jsonArm64RealRaw : Realization arm64ByteSem jsonUnit :=
  realizeLinked jsonUnit jsonArm64Cert (by decide)
    jsonArm64Img.image
    ["json_validate_bytes", "json_scan_stats"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat jsonArm64Img.core))
    (imageHostOf jsonArm64Img.core) jsonArm64Img.hosts
    json_arm64_abiClean json_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `cborUnit`. -/
public def cborArm64CodeImage : CodeImage := cborArm64Img.image

/-- Verified AArch64 `CodeImage` for `jsonUnit`. -/
public def jsonArm64CodeImage : CodeImage := jsonArm64Img.image

public theorem cborArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"] : List Sym) →
      QbeCallSpec cborUnit fn abi dom post →
      cborArm64CodeImage.Spec arm64ByteSem dom fn abi post :=
  cborArm64RealRaw.lift

public theorem jsonArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["json_validate_bytes", "json_scan_stats"] : List Sym) →
      QbeCallSpec jsonUnit fn abi dom post →
      jsonArm64CodeImage.Spec arm64ByteSem dom fn abi post :=
  jsonArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `cborUnit` (`≤ std3`). -/
@[expose, native_realization] public def cborArm64Real :
    Realization arm64ByteSem cborUnit :=
  Realization.mk cborArm64CodeImage
    ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"]
    cborArm64Real_lift

/-- Closed host-free AArch64 `byteSem` realization of `jsonUnit` (`≤ std3`). -/
@[expose, native_realization] public def jsonArm64Real :
    Realization arm64ByteSem jsonUnit :=
  Realization.mk jsonArm64CodeImage
    ["json_validate_bytes", "json_scan_stats"]
    jsonArm64Real_lift

public theorem cborArm64Real_exports :
    cborArm64Real.exports = ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"] :=
  rfl

public theorem cborArm64Real_image :
    cborArm64Real.image = cborArm64CodeImage := rfl

public theorem jsonArm64Real_exports :
    jsonArm64Real.exports = ["json_validate_bytes", "json_scan_stats"] := rfl

public theorem jsonArm64Real_image :
    jsonArm64Real.image = jsonArm64CodeImage := rfl

public theorem cborEncode_arm64_spec (isText : Bool) (dstCap : Nat := defaultCborCap) :
    cborArm64CodeImage.Spec arm64ByteSem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  cborArm64Real.lift List.mem_cons_self (cborEncode_callSpec isText dstCap)

public theorem cborDecode_arm64_spec (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    cborArm64CodeImage.Spec arm64ByteSem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  cborArm64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (cborDecode_callSpec expectedMt dstCap)

public theorem cborValidateDet_arm64_spec (workCap : Nat := cborWorkDetBytes) :
    cborArm64CodeImage.Spec arm64ByteSem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  cborArm64Real.lift (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (cborValidateDet_callSpec workCap)

public theorem jsonValidate_arm64_spec (workCap : Nat := jsonWorkBytes) :
    jsonArm64CodeImage.Spec arm64ByteSem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  jsonArm64Real.lift List.mem_cons_self (jsonValidate_callSpec workCap)

public theorem jsonScanStats_arm64_spec (workCap : Nat := jsonWorkBytes) :
    jsonArm64CodeImage.Spec arm64ByteSem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  jsonArm64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (jsonScanStats_callSpec workCap)

#assert_std3 cborArm64Real
#assert_std3 jsonArm64Real
#assert_std3 cborEncode_arm64_spec
#assert_std3 cborDecode_arm64_spec
#assert_std3 cborValidateDet_arm64_spec
#assert_std3 jsonValidate_arm64_spec
#assert_std3 jsonScanStats_arm64_spec

end LeanQbeTest.T.CodecsCborJson
