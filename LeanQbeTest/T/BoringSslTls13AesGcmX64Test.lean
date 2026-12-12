/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.AesGcm.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert

/-!
# SysV x86-64 `byteSem` Realization: NIST SP 800-38D AES-128-GCM & AES-256-GCM

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 6-shard `x64_chain_image` + `aesGcmX64Real : Realization byteSem aesGcmUnit` exporting
  `["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]`.
- Soundness, roundtrip, and tamper-rejection/zeroization theorems for AES-128-GCM & AES-256-GCM.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13AesGcmX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13AesGcmX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 6-Shard `x64_chain_image` & `aesGcmX64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! aesGcmX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean aesGcmUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def gcmCs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c0_ext, aesGcmX64Cert.aux.c0_fns,
      aesGcmX64Cert.aux.c0_hints, 4096, aesGcmX64Cert.aux.c0_compiled⟩
  , ⟨aesGcmX64Cert.aux.c1_ext, aesGcmX64Cert.aux.c1_fns,
      aesGcmX64Cert.aux.c1_hints, 4096, aesGcmX64Cert.aux.c1_compiled⟩ ]

private noncomputable def gcmCs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c2_ext, aesGcmX64Cert.aux.c2_fns,
      aesGcmX64Cert.aux.c2_hints, 4096, aesGcmX64Cert.aux.c2_compiled⟩
  , ⟨aesGcmX64Cert.aux.c3_ext, aesGcmX64Cert.aux.c3_fns,
      aesGcmX64Cert.aux.c3_hints, 4096, aesGcmX64Cert.aux.c3_compiled⟩
  , ⟨aesGcmX64Cert.aux.c4_ext, aesGcmX64Cert.aux.c4_fns,
      aesGcmX64Cert.aux.c4_hints, 4096, aesGcmX64Cert.aux.c4_compiled⟩ ]

private noncomputable def gcmCs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c5_ext, aesGcmX64Cert.aux.c5_fns,
      aesGcmX64Cert.aux.c5_hints, 4096, aesGcmX64Cert.aux.c5_compiled⟩ ]

private noncomputable def gcmCs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c6_ext, aesGcmX64Cert.aux.c6_fns,
      aesGcmX64Cert.aux.c6_hints, 4096, aesGcmX64Cert.aux.c6_compiled⟩
  , ⟨aesGcmX64Cert.aux.c7_ext, aesGcmX64Cert.aux.c7_fns,
      aesGcmX64Cert.aux.c7_hints, 4096, aesGcmX64Cert.aux.c7_compiled⟩
  , ⟨aesGcmX64Cert.aux.c8_ext, aesGcmX64Cert.aux.c8_fns,
      aesGcmX64Cert.aux.c8_hints, 4096, aesGcmX64Cert.aux.c8_compiled⟩
  , ⟨aesGcmX64Cert.aux.c9_ext, aesGcmX64Cert.aux.c9_fns,
      aesGcmX64Cert.aux.c9_hints, 4096, aesGcmX64Cert.aux.c9_compiled⟩ ]

private noncomputable def gcmCs4 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c10_ext, aesGcmX64Cert.aux.c10_fns,
      aesGcmX64Cert.aux.c10_hints, 4096, aesGcmX64Cert.aux.c10_compiled⟩
  , ⟨aesGcmX64Cert.aux.c11_ext, aesGcmX64Cert.aux.c11_fns,
      aesGcmX64Cert.aux.c11_hints, 4096, aesGcmX64Cert.aux.c11_compiled⟩
  , ⟨aesGcmX64Cert.aux.c12_ext, aesGcmX64Cert.aux.c12_fns,
      aesGcmX64Cert.aux.c12_hints, 4096, aesGcmX64Cert.aux.c12_compiled⟩
  , ⟨aesGcmX64Cert.aux.c13_ext, aesGcmX64Cert.aux.c13_fns,
      aesGcmX64Cert.aux.c13_hints, 4096, aesGcmX64Cert.aux.c13_compiled⟩
  , ⟨aesGcmX64Cert.aux.c14_ext, aesGcmX64Cert.aux.c14_fns,
      aesGcmX64Cert.aux.c14_hints, 4096, aesGcmX64Cert.aux.c14_compiled⟩ ]

private noncomputable def gcmCs5 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨aesGcmX64Cert.aux.c15_ext, aesGcmX64Cert.aux.c15_fns,
      aesGcmX64Cert.aux.c15_hints, 4096, aesGcmX64Cert.aux.c15_compiled⟩
  , ⟨aesGcmX64Cert.aux.c16_ext, aesGcmX64Cert.aux.c16_fns,
      aesGcmX64Cert.aux.c16_hints, 4096, aesGcmX64Cert.aux.c16_compiled⟩
  , ⟨aesGcmX64Cert.aux.c17_ext, aesGcmX64Cert.aux.c17_fns,
      aesGcmX64Cert.aux.c17_hints, 4096, aesGcmX64Cert.aux.c17_compiled⟩
  , ⟨aesGcmX64Cert.aux.c18_ext, aesGcmX64Cert.aux.c18_fns,
      aesGcmX64Cert.aux.c18_hints, 4096, aesGcmX64Cert.aux.c18_compiled⟩
  , ⟨aesGcmX64Cert.aux.c19_ext, aesGcmX64Cert.aux.c19_fns,
      aesGcmX64Cert.aux.c19_hints, 4096, aesGcmX64Cert.aux.c19_compiled⟩ ]

private noncomputable def gcmDs0 : _root_.Program := chunksCode gcmCs0
private noncomputable def gcmDs1 : _root_.Program := chunksCode gcmCs1
private noncomputable def gcmDs2 : _root_.Program := chunksCode gcmCs2
private noncomputable def gcmDs3 : _root_.Program := chunksCode gcmCs3
private noncomputable def gcmDs4 : _root_.Program := chunksCode gcmCs4
private noncomputable def gcmDs5 : _root_.Program := chunksCode gcmCs5

private theorem aesGcmX64Chunks_eq :
    aesGcmX64Cert.chunks =
      gcmCs0 ++ (gcmCs1 ++ (gcmCs2 ++ (gcmCs3 ++ (gcmCs4 ++ gcmCs5)))) := rfl

private theorem aesGcmX64Code_eq_flatten :
    aesGcmX64Cert.code = [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5].flatten := by
  change chunksCode aesGcmX64Cert.chunks =
    gcmDs0 ++ (gcmDs1 ++ (gcmDs2 ++ (gcmDs3 ++ (gcmDs4 ++ (gcmDs5 ++ [])))))
  rw [aesGcmX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5, List.append_nil]

x64_sketch_shard gcmSk0 := gcmDs0
x64_sketch_shard gcmSk1 := gcmDs1
x64_sketch_shard gcmSk2 := gcmDs2
x64_sketch_shard gcmSk3 := gcmDs3
x64_sketch_shard gcmSk4 := gcmDs4
x64_sketch_shard gcmSk5 := gcmDs5

x64_img_meta aesGcmX64Meta := [gcmSk0, gcmSk1, gcmSk2, gcmSk3, gcmSk4, gcmSk5]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]
  (sortSlices := 6)

x64_encode_shard gcmEnc0 := gcmDs0 from aesGcmX64Meta at 0
x64_encode_shard gcmEnc1 := gcmDs1 from aesGcmX64Meta at 1
x64_encode_shard gcmEnc2 := gcmDs2 from aesGcmX64Meta at 2
x64_encode_shard gcmEnc3 := gcmDs3 from aesGcmX64Meta at 3
x64_encode_shard gcmEnc4 := gcmDs4 from aesGcmX64Meta at 4
x64_encode_shard gcmEnc5 := gcmDs5 from aesGcmX64Meta at 5

x64_img_lit aesGcmX64Img := aesGcmX64Meta
  with [gcmEnc0.rawNat, gcmEnc1.rawNat, gcmEnc2.rawNat,
    gcmEnc3.rawNat, gcmEnc4.rawNat, gcmEnc5.rawNat]
  exports ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]

x64_check_shard gcmChk0 := gcmDs0 with gcmEnc0 on aesGcmX64Img using aesGcmX64Meta at 0
x64_check_shard gcmChk1 := gcmDs1 with gcmEnc1 on aesGcmX64Img using aesGcmX64Meta at 1
x64_check_shard gcmChk2 := gcmDs2 with gcmEnc2 on aesGcmX64Img using aesGcmX64Meta at 2
x64_check_shard gcmChk3 := gcmDs3 with gcmEnc3 on aesGcmX64Img using aesGcmX64Meta at 3
x64_check_shard gcmChk4 := gcmDs4 with gcmEnc4 on aesGcmX64Img using aesGcmX64Meta at 4
x64_check_shard gcmChk5 := gcmDs5 with gcmEnc5 on aesGcmX64Img using aesGcmX64Meta at 5

x64_chain_image aesGcmX64Img := aesGcmX64Cert.code
  from [gcmDs0, gcmDs1, gcmDs2, gcmDs3, gcmDs4, gcmDs5]
  with [gcmChk0, gcmChk1, gcmChk2, gcmChk3, gcmChk4, gcmChk5]
  using aesGcmX64Meta
  proof aesGcmX64Code_eq_flatten

theorem aesGcmX64_abiClean : abiClean aesGcmX64Cert.code = true := by t_kernel_rfl

theorem aesGcmX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + aesGcmX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (aesGcmX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg aesGcmX64Cert.code = true
  t_kernel_rfl

noncomputable def aesGcmX64Real : Realization byteSem aesGcmUnit :=
  realizeLinked aesGcmUnit aesGcmX64Cert (by decide) aesGcmX64Img
    ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]
    (ImageOk.of_checkValidNat aesGcmX64Img.valid) aesGcmX64Img.hostOf aesGcmX64Img.loaded
    aesGcmX64_abiClean aesGcmX64_noBareRelLabel

theorem aes128GcmSeal_x64_sound (ptLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes128GcmSealDom ptLen) "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) (aes128GcmSealPost ptLen) :=
  aes128GcmSeal_realized_sound aesGcmX64Real (by decide) ptLen

theorem aes128GcmOpen_x64_sound (ctLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes128GcmOpenDom ctLen) "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) (aes128GcmOpenPost ctLen) :=
  aes128GcmOpen_realized_sound aesGcmX64Real (by decide) ctLen

theorem aes256GcmSeal_x64_sound (ptLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes256GcmSealDom ptLen) "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) (aes256GcmSealPost ptLen) :=
  aes256GcmSeal_realized_sound aesGcmX64Real (by decide) ptLen

theorem aes256GcmOpen_x64_sound (ctLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes256GcmOpenDom ctLen) "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) (aes256GcmOpenPost ctLen) :=
  aes256GcmOpen_realized_sound aesGcmX64Real (by decide) ctLen

theorem aes128Gcm_x64_roundtrip {keyIv28 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes128GcmSealDom pt.length #[keyIv28, aad, pt] = true)
    (hrunSeal : aesGcmX64Real.image.Returns byteSem "aes128_gcm_seal"
      (aes128GcmSealAbi pt.length) #[keyIv28, aad, pt] obsSeal)
    (hdomOpen : aes128GcmOpenDom pt.length #[keyIv28, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi pt.length) #[keyIv28, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes128Gcm_roundtrip aesGcmX64Real aesGcmX64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes128Gcm_x64_tamper_reject {keyIv28 aad ctTag : List UInt8} {ctLen : Nat}
    {obsOpen : NativeObs}
    (hdomOpen : aes128GcmOpenDom ctLen #[keyIv28, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey128 (AesBlock.ofBytes (keyIv28.take 16)))
        (keyIv28.drop 16) aad (ctTag.take ctLen))
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) #[keyIv28, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes128Gcm_tamper_reject aesGcmX64Real
    (by decide) hdomOpen htamper hrunOpen

theorem aes256Gcm_x64_roundtrip {keyIv44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes256GcmSealDom pt.length #[keyIv44, aad, pt] = true)
    (hrunSeal : aesGcmX64Real.image.Returns byteSem "aes256_gcm_seal"
      (aes256GcmSealAbi pt.length) #[keyIv44, aad, pt] obsSeal)
    (hdomOpen : aes256GcmOpenDom pt.length #[keyIv44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi pt.length) #[keyIv44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes256Gcm_roundtrip aesGcmX64Real aesGcmX64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes256Gcm_x64_tamper_reject {keyIv44 aad ctTag : List UInt8} {ctLen : Nat}
    {obsOpen : NativeObs}
    (hdomOpen : aes256GcmOpenDom ctLen #[keyIv44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey256 ⟨AesBlock.ofBytes ((keyIv44.take 32).take 16),
        AesBlock.ofBytes ((keyIv44.take 32).drop 16)⟩)
        (keyIv44.drop 32) aad (ctTag.take ctLen))
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) #[keyIv44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes256Gcm_tamper_reject aesGcmX64Real
    (by decide) hdomOpen htamper hrunOpen

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 aesGcmX64Cert
#assert_std3 aesGcmX64Img.valid
#assert_std3 aesGcmX64Img.chain
#assert_std3 aesGcmX64Img.loaded
#assert_std3 aesGcmX64_abiClean
#assert_std3 aesGcmX64_noBareRelLabel
#assert_std3 aesGcmX64Real
#assert_std3 aes128GcmSeal_x64_sound
#assert_std3 aes128GcmOpen_x64_sound
#assert_std3 aes256GcmSeal_x64_sound
#assert_std3 aes256GcmOpen_x64_sound
#assert_std3 aes128Gcm_x64_roundtrip
#assert_std3 aes128Gcm_x64_tamper_reject
#assert_std3 aes256Gcm_x64_roundtrip
#assert_std3 aes256Gcm_x64_tamper_reject

end LeanQbeTest.T.BoringSslTls13AesGcmX64Test
