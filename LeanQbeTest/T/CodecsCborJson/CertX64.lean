/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.CodecsCborJson.DualCommon
public import LeanQbe.T.Native.ExecConfig
import LeanQbeTest.T.CodecsCborJson.StageX64
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Codecs.CborJsonCert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.CodecsCborJson.DualCommon

/-!
# Closed x86-64 `byteSem` Realizations for CBOR & JSON (`CodecsCborJson.CertX64`)

Closed host-free x86-64 realizations (`cborX64Real`, `jsonX64Real`, `≤ std3`), keeping all
`Kraken.X64` imports module-private.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.CodecsCborJson

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Codecs
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2.ImageCheck

public noncomputable def x64ByteSem : NativeSem := LeanQbe.T.Amd64.Native.byteSem

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image cborX64Img := cborX64Cert.code
  exports ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"]

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image jsonX64Img := jsonX64Cert.code
  exports ["json_validate_bytes", "json_scan_stats"]

private theorem cbor_x64_abiClean : abiClean cborX64Cert.code = true := by t_kernel_rfl
private theorem json_x64_abiClean : abiClean jsonX64Cert.code = true := by t_kernel_rfl

private theorem cbor_x64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + cborX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (cborX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck cborX64Img.check base).prog = true
  rw [(checkImage_loaded cborX64Img.check base hfit).1]; t_kernel_rfl

private theorem json_x64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + jsonX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (jsonX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck jsonX64Img.check base).prog = true
  rw [(checkImage_loaded jsonX64Img.check base hfit).1]; t_kernel_rfl

private noncomputable def cborX64RealRaw : Realization x64ByteSem cborUnit :=
  realizeLinked cborUnit cborX64Cert (by decide) cborX64Img cborExports
    (ImageOk.of_checkValidNat cborX64Img.valid)
    cborX64Img.hostOf cborX64Img.loaded cbor_x64_abiClean cbor_x64_noBareRelLabel

private noncomputable def jsonX64RealRaw : Realization x64ByteSem jsonUnit :=
  realizeLinked jsonUnit jsonX64Cert (by decide) jsonX64Img jsonExports
    (ImageOk.of_checkValidNat jsonX64Img.valid)
    jsonX64Img.hostOf jsonX64Img.loaded json_x64_abiClean json_x64_noBareRelLabel

public def cborX64CodeImage : CodeImage := cborX64Img
public def jsonX64CodeImage : CodeImage := jsonX64Img

public theorem cborX64Real_lift : ∀ {fn abi dom post}, fn ∈ cborExports →
    QbeCallSpec cborUnit fn abi dom post → cborX64CodeImage.Spec x64ByteSem dom fn abi post :=
  cborX64RealRaw.lift

public theorem jsonX64Real_lift : ∀ {fn abi dom post}, fn ∈ jsonExports →
    QbeCallSpec jsonUnit fn abi dom post → jsonX64CodeImage.Spec x64ByteSem dom fn abi post :=
  jsonX64RealRaw.lift

@[expose, native_realization] public def cborX64Real : Realization x64ByteSem cborUnit :=
  Realization.mk cborX64CodeImage cborExports cborX64Real_lift

@[expose, native_realization] public def jsonX64Real : Realization x64ByteSem jsonUnit :=
  Realization.mk jsonX64CodeImage jsonExports jsonX64Real_lift

public theorem cborX64Real_exports : cborX64Real.exports = cborExports := rfl
public theorem cborX64Real_image : cborX64Real.image = cborX64CodeImage := rfl
public theorem jsonX64Real_exports : jsonX64Real.exports = jsonExports := rfl
public theorem jsonX64Real_image : jsonX64Real.image = jsonX64CodeImage := rfl

public theorem cborEncode_x64_spec (isText : Bool) (dstCap : Nat := defaultCborCap) :
    cborX64CodeImage.Spec x64ByteSem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  cborEncode_spec_of cborX64Real rfl isText dstCap

public theorem cborDecode_x64_spec (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    cborX64CodeImage.Spec x64ByteSem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  cborDecode_spec_of cborX64Real rfl expectedMt dstCap

public theorem cborValidateDet_x64_spec (workCap : Nat := cborWorkDetBytes) :
    cborX64CodeImage.Spec x64ByteSem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  cborValidateDet_spec_of cborX64Real rfl workCap

public theorem jsonValidate_x64_spec (workCap : Nat := jsonWorkBytes) :
    jsonX64CodeImage.Spec x64ByteSem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  jsonValidate_spec_of jsonX64Real rfl workCap

public theorem jsonScanStats_x64_spec (workCap : Nat := jsonWorkBytes) :
    jsonX64CodeImage.Spec x64ByteSem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  jsonScanStats_spec_of jsonX64Real rfl workCap

#assert_std3 cborX64Real
#assert_std3 jsonX64Real
#assert_std3 cborEncode_x64_spec
#assert_std3 cborDecode_x64_spec
#assert_std3 cborValidateDet_x64_spec
#assert_std3 jsonValidate_x64_spec
#assert_std3 jsonScanStats_x64_spec

end LeanQbeTest.T.CodecsCborJson
