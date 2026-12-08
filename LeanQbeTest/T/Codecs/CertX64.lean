/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbeTest.T.Codecs.StageX64
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Codecs.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 `byteSem` Realization for `Codecs` (`Codecs.CertX64`)

Constructs the closed host-free x86-64 `NativeSem` (`x64ByteSem`), verified `CodeImage`
(`codecsX64CodeImage`), and `Realization x64ByteSem codecsUnit` (`codecsX64Real`, `≤ std3`),
keeping all `Kraken.X64` imports module-private so `CodecsKernelsTest` can pair it with
`CertArm64` into `DualArchCodecsCert`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.Codecs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Codecs
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2.ImageCheck

/-- Closed x86-64 machine semantics exported without leaking `Kraken.X64` syntax. -/
public noncomputable def x64ByteSem : NativeSem :=
  LeanQbe.T.Amd64.Native.byteSem

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image codecsX64Img := codecsX64Cert.code
  exports ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]

private theorem codecs_x64_abiClean : abiClean codecsX64Cert.code = true := by
  t_kernel_rfl

private theorem codecs_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + codecsX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (codecsX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck codecsX64Img.check base).prog = true
  rw [(checkImage_loaded codecsX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def codecsX64RealRaw : Realization x64ByteSem codecsUnit :=
  realizeLinked codecsUnit codecsX64Cert (by decide)
    codecsX64Img
    ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]
    (ImageOk.of_checkValidNat codecsX64Img.valid)
    codecsX64Img.hostOf codecsX64Img.loaded
    codecs_x64_abiClean codecs_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `codecsUnit`. -/
public def codecsX64CodeImage : CodeImage := codecsX64Img

public theorem codecsX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block",
        "utf8_validate_bytes"] : List Sym) →
      QbeCallSpec codecsUnit fn abi dom post →
      codecsX64CodeImage.Spec x64ByteSem dom fn abi post :=
  codecsX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `codecsUnit` (`≤ std3`). -/
@[expose, native_realization] public def codecsX64Real :
    Realization x64ByteSem codecsUnit :=
  Realization.mk codecsX64CodeImage
    ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"]
    codecsX64Real_lift

public theorem codecsX64Real_exports :
    codecsX64Real.exports =
      ["crc32c_bytes", "lz4_compress_block", "lz4_decompress_block", "utf8_validate_bytes"] := by
  unfold codecsX64Real
  rfl

public theorem codecsX64Real_image :
    codecsX64Real.image = codecsX64CodeImage := by
  unfold codecsX64Real
  rfl

public theorem crc32c_x64_spec :
    codecsX64CodeImage.Spec x64ByteSem crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  codecsX64Real.lift List.mem_cons_self crc32c_callSpec

public theorem lz4Compress_x64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsX64CodeImage.Spec x64ByteSem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  codecsX64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self) (lz4Compress_callSpec dstCap)

public theorem lz4Decompress_x64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsX64CodeImage.Spec x64ByteSem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  codecsX64Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (lz4Decompress_callSpec dstCap)

public theorem utf8_x64_spec :
    codecsX64CodeImage.Spec x64ByteSem utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  codecsX64Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    utf8_callSpec

#assert_std3 x64ByteSem
#assert_std3 codecsX64Real
#assert_std3 crc32c_x64_spec
#assert_std3 lz4Compress_x64_spec
#assert_std3 lz4Decompress_x64_spec
#assert_std3 utf8_x64_spec

end LeanQbeTest.T.Codecs
