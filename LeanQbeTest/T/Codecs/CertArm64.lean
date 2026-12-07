/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbeTest.T.Codecs.StageArm64
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Codecs.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 `byteSem` Realization for `Codecs` (`Codecs.CertArm64`)

Constructs the closed host-free AArch64 `NativeSem` (`arm64ByteSem`), verified `CodeImage`
(`codecsArm64CodeImage`), and `Realization arm64ByteSem codecsUnit` (`codecsArm64Real`, `≤ std3`),
keeping all `Kraken.AArch64` imports module-private so `CodecsKernelsTest` can pair it with
`CertX64` into `DualArchCodecsCert`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.Codecs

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
arm64_image_check codecsArm64Img := codecsArm64Cert.code
  exports ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]

private theorem codecs_arm64_abiClean : abiClean codecsArm64Cert.code = true := by
  t_kernel_rfl

private theorem codecs_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + codecsArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf codecsArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def codecsArm64RealRaw : Realization arm64ByteSem codecsUnit :=
  realizeLinked codecsUnit codecsArm64Cert (by decide)
    codecsArm64Img.image
    ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat codecsArm64Img.core))
    (imageHostOf codecsArm64Img.core) codecsArm64Img.hosts
    codecs_arm64_abiClean codecs_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `codecsUnit`. -/
public def codecsArm64CodeImage : CodeImage := codecsArm64Img.image

public theorem codecsArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block",
        "utf8_validate_bytes"] : List Sym) →
      QbeCallSpec codecsUnit fn abi dom post →
      codecsArm64CodeImage.Spec arm64ByteSem dom fn abi post :=
  codecsArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `codecsUnit` (`≤ std3`). -/
@[expose, native_realization] public def codecsArm64Real :
    Realization arm64ByteSem codecsUnit :=
  Realization.mk codecsArm64CodeImage
    ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]
    codecsArm64Real_lift

public theorem codecsArm64Real_exports :
    codecsArm64Real.exports =
      ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"] := by
  unfold codecsArm64Real
  rfl

public theorem codecsArm64Real_image :
    codecsArm64Real.image = codecsArm64CodeImage := by
  unfold codecsArm64Real
  rfl

public theorem crc32c_arm64_spec :
    codecsArm64CodeImage.Spec arm64ByteSem crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  codecsArm64Real.lift List.mem_cons_self crc32c_callSpec

public theorem lz4Compress_arm64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsArm64CodeImage.Spec arm64ByteSem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  codecsArm64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self) (lz4Compress_callSpec dstCap)

public theorem lz4Decompress_arm64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsArm64CodeImage.Spec arm64ByteSem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  codecsArm64Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (lz4Decompress_callSpec dstCap)

public theorem utf8_arm64_spec :
    codecsArm64CodeImage.Spec arm64ByteSem utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  codecsArm64Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    utf8_callSpec

#assert_std3 arm64ByteSem
#assert_std3 codecsArm64Real
#assert_std3 crc32c_arm64_spec
#assert_std3 lz4Compress_arm64_spec
#assert_std3 lz4Decompress_arm64_spec
#assert_std3 utf8_arm64_spec

end LeanQbeTest.T.Codecs
