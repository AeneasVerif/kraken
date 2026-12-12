/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.CborJsonCert
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free Realization & Spec Helpers for CBOR & JSON (`CodecsCborJson.DualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `≤ std3`) export tables, exposed
`Realization` wrappers, generic `CodeImage.Spec` projection lemmas, and `DualArchCborJsonCert`
constructor shared by `StageX64`, `StageArm64`, `CertX64`, `CertArm64`, and `CodecsCborJsonTest`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.CodecsCborJson

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Codecs

public abbrev cborStageMod : Module := cborUnit.mod
public abbrev jsonStageMod : Module := jsonUnit.mod

@[expose] public def cborExports : List Sym :=
  ["cbor_encode_bytes", "cbor_decode_bytes", "cbor_validate_det"]

@[expose] public def jsonExports : List Sym :=
  ["json_validate_bytes", "json_scan_stats"]

public theorem cborExports_mem_encode : "cbor_encode_bytes" ∈ cborExports :=
  List.mem_cons_self

public theorem cborExports_mem_decode : "cbor_decode_bytes" ∈ cborExports :=
  List.mem_cons_of_mem _ List.mem_cons_self

public theorem cborExports_mem_validateDet : "cbor_validate_det" ∈ cborExports :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

public theorem jsonExports_mem_validate : "json_validate_bytes" ∈ jsonExports :=
  List.mem_cons_self

public theorem jsonExports_mem_scanStats : "json_scan_stats" ∈ jsonExports :=
  List.mem_cons_of_mem _ List.mem_cons_self

public theorem cborEncode_spec_of {sem : NativeSem} (R : Realization sem cborUnit)
    (hExp : R.exports = cborExports) (isText : Bool) (dstCap : Nat := defaultCborCap) :
    R.image.Spec sem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  R.lift (hExp ▸ cborExports_mem_encode) (cborEncode_callSpec isText dstCap)

public theorem cborDecode_spec_of {sem : NativeSem} (R : Realization sem cborUnit)
    (hExp : R.exports = cborExports) (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    R.image.Spec sem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  R.lift (hExp ▸ cborExports_mem_decode) (cborDecode_callSpec expectedMt dstCap)

public theorem cborValidateDet_spec_of {sem : NativeSem} (R : Realization sem cborUnit)
    (hExp : R.exports = cborExports) (workCap : Nat := cborWorkDetBytes) :
    R.image.Spec sem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  R.lift (hExp ▸ cborExports_mem_validateDet) (cborValidateDet_callSpec workCap)

public theorem jsonValidate_spec_of {sem : NativeSem} (R : Realization sem jsonUnit)
    (hExp : R.exports = jsonExports) (workCap : Nat := jsonWorkBytes) :
    R.image.Spec sem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  R.lift (hExp ▸ jsonExports_mem_validate) (jsonValidate_callSpec workCap)

public theorem jsonScanStats_spec_of {sem : NativeSem} (R : Realization sem jsonUnit)
    (hExp : R.exports = jsonExports) (workCap : Nat := jsonWorkBytes) :
    R.image.Spec sem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  R.lift (hExp ▸ jsonExports_mem_scanStats) (jsonScanStats_callSpec workCap)

public noncomputable def mkDualArchCborJsonCert {semX semA : NativeSem}
    (cX : Realization semX cborUnit) (cA : Realization semA cborUnit)
    (jX : Realization semX jsonUnit) (jA : Realization semA jsonUnit)
    (hcX : cX.exports = cborExports := by rfl) (hcA : cA.exports = cborExports := by rfl)
    (hjX : jX.exports = jsonExports := by rfl) (hjA : jA.exports = jsonExports := by rfl) :
    DualArchCborJsonCert semX semA :=
  DualArchCborJsonCert.mk cX cA jX jA
    (hcX ▸ cborExports_mem_encode) (hcX ▸ cborExports_mem_decode)
    (hcX ▸ cborExports_mem_validateDet)
    (hcA ▸ cborExports_mem_encode) (hcA ▸ cborExports_mem_decode)
    (hcA ▸ cborExports_mem_validateDet)
    (hjX ▸ jsonExports_mem_validate) (hjX ▸ jsonExports_mem_scanStats)
    (hjA ▸ jsonExports_mem_validate) (hjA ▸ jsonExports_mem_scanStats)

#assert_std3 cborEncode_spec_of
#assert_std3 cborDecode_spec_of
#assert_std3 cborValidateDet_spec_of
#assert_std3 jsonValidate_spec_of
#assert_std3 jsonScanStats_spec_of

end LeanQbeTest.T.CodecsCborJson
