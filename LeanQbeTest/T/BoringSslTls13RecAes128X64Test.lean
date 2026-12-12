/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.Tls13.Cert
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
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert

/-!
# SysV x86-64 `byteSem` Realization: TLS 1.3 `AES-128-GCM` Record Layer

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 6-shard `x64_chain_image` + `tls13RecordAesX64Real : Realization byteSem tls13RecordAesUnit`
  exporting `["tls13_record_seal_aes128", "tls13_record_open_aes128"]`, soundness, roundtrip,
  and tamper-rejection/zeroization theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes128X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13RecAes128X64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. 6-Shard `x64_chain_image` & `tls13RecordAesX64Real` -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAesX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13RecordAesUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ra128Cs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c0_ext, tls13RecordAesX64Cert.aux.c0_fns,
      tls13RecordAesX64Cert.aux.c0_hints, 4096, tls13RecordAesX64Cert.aux.c0_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c1_ext, tls13RecordAesX64Cert.aux.c1_fns,
      tls13RecordAesX64Cert.aux.c1_hints, 4096, tls13RecordAesX64Cert.aux.c1_compiled⟩ ]

private noncomputable def ra128Cs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c2_ext, tls13RecordAesX64Cert.aux.c2_fns,
      tls13RecordAesX64Cert.aux.c2_hints, 4096, tls13RecordAesX64Cert.aux.c2_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c3_ext, tls13RecordAesX64Cert.aux.c3_fns,
      tls13RecordAesX64Cert.aux.c3_hints, 4096, tls13RecordAesX64Cert.aux.c3_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c4_ext, tls13RecordAesX64Cert.aux.c4_fns,
      tls13RecordAesX64Cert.aux.c4_hints, 4096, tls13RecordAesX64Cert.aux.c4_compiled⟩ ]

private noncomputable def ra128Cs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c5_ext, tls13RecordAesX64Cert.aux.c5_fns,
      tls13RecordAesX64Cert.aux.c5_hints, 4096, tls13RecordAesX64Cert.aux.c5_compiled⟩ ]

private noncomputable def ra128Cs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c6_ext, tls13RecordAesX64Cert.aux.c6_fns,
      tls13RecordAesX64Cert.aux.c6_hints, 4096, tls13RecordAesX64Cert.aux.c6_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c7_ext, tls13RecordAesX64Cert.aux.c7_fns,
      tls13RecordAesX64Cert.aux.c7_hints, 4096, tls13RecordAesX64Cert.aux.c7_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c8_ext, tls13RecordAesX64Cert.aux.c8_fns,
      tls13RecordAesX64Cert.aux.c8_hints, 4096, tls13RecordAesX64Cert.aux.c8_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c9_ext, tls13RecordAesX64Cert.aux.c9_fns,
      tls13RecordAesX64Cert.aux.c9_hints, 4096, tls13RecordAesX64Cert.aux.c9_compiled⟩ ]

private noncomputable def ra128Cs4 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c10_ext, tls13RecordAesX64Cert.aux.c10_fns,
      tls13RecordAesX64Cert.aux.c10_hints, 4096, tls13RecordAesX64Cert.aux.c10_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c11_ext, tls13RecordAesX64Cert.aux.c11_fns,
      tls13RecordAesX64Cert.aux.c11_hints, 4096, tls13RecordAesX64Cert.aux.c11_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c12_ext, tls13RecordAesX64Cert.aux.c12_fns,
      tls13RecordAesX64Cert.aux.c12_hints, 4096, tls13RecordAesX64Cert.aux.c12_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c13_ext, tls13RecordAesX64Cert.aux.c13_fns,
      tls13RecordAesX64Cert.aux.c13_hints, 4096, tls13RecordAesX64Cert.aux.c13_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c14_ext, tls13RecordAesX64Cert.aux.c14_fns,
      tls13RecordAesX64Cert.aux.c14_hints, 4096, tls13RecordAesX64Cert.aux.c14_compiled⟩ ]

private noncomputable def ra128Cs5 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordAesX64Cert.aux.c15_ext, tls13RecordAesX64Cert.aux.c15_fns,
      tls13RecordAesX64Cert.aux.c15_hints, 4096, tls13RecordAesX64Cert.aux.c15_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c16_ext, tls13RecordAesX64Cert.aux.c16_fns,
      tls13RecordAesX64Cert.aux.c16_hints, 4096, tls13RecordAesX64Cert.aux.c16_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c17_ext, tls13RecordAesX64Cert.aux.c17_fns,
      tls13RecordAesX64Cert.aux.c17_hints, 4096, tls13RecordAesX64Cert.aux.c17_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c18_ext, tls13RecordAesX64Cert.aux.c18_fns,
      tls13RecordAesX64Cert.aux.c18_hints, 4096, tls13RecordAesX64Cert.aux.c18_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c19_ext, tls13RecordAesX64Cert.aux.c19_fns,
      tls13RecordAesX64Cert.aux.c19_hints, 4096, tls13RecordAesX64Cert.aux.c19_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c20_ext, tls13RecordAesX64Cert.aux.c20_fns,
      tls13RecordAesX64Cert.aux.c20_hints, 4096, tls13RecordAesX64Cert.aux.c20_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c21_ext, tls13RecordAesX64Cert.aux.c21_fns,
      tls13RecordAesX64Cert.aux.c21_hints, 4096, tls13RecordAesX64Cert.aux.c21_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c22_ext, tls13RecordAesX64Cert.aux.c22_fns,
      tls13RecordAesX64Cert.aux.c22_hints, 4096, tls13RecordAesX64Cert.aux.c22_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c23_ext, tls13RecordAesX64Cert.aux.c23_fns,
      tls13RecordAesX64Cert.aux.c23_hints, 4096, tls13RecordAesX64Cert.aux.c23_compiled⟩
  , ⟨tls13RecordAesX64Cert.aux.c24_ext, tls13RecordAesX64Cert.aux.c24_fns,
      tls13RecordAesX64Cert.aux.c24_hints, 4096, tls13RecordAesX64Cert.aux.c24_compiled⟩ ]

private noncomputable def ra128Ds0 : _root_.Program := chunksCode ra128Cs0
private noncomputable def ra128Ds1 : _root_.Program := chunksCode ra128Cs1
private noncomputable def ra128Ds2 : _root_.Program := chunksCode ra128Cs2
private noncomputable def ra128Ds3 : _root_.Program := chunksCode ra128Cs3
private noncomputable def ra128Ds4 : _root_.Program := chunksCode ra128Cs4
private noncomputable def ra128Ds5 : _root_.Program := chunksCode ra128Cs5

private theorem tls13RecordAesX64Chunks_eq :
    tls13RecordAesX64Cert.chunks =
      ra128Cs0 ++ (ra128Cs1 ++ (ra128Cs2 ++ (ra128Cs3 ++ (ra128Cs4 ++ ra128Cs5)))) := rfl

private theorem tls13RecordAesX64Code_eq_flatten :
    tls13RecordAesX64Cert.code =
      [ra128Ds0, ra128Ds1, ra128Ds2, ra128Ds3, ra128Ds4, ra128Ds5].flatten := by
  change chunksCode tls13RecordAesX64Cert.chunks =
    ra128Ds0 ++ (ra128Ds1 ++ (ra128Ds2 ++ (ra128Ds3 ++ (ra128Ds4 ++ (ra128Ds5 ++ [])))))
  rw [tls13RecordAesX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [ra128Ds0, ra128Ds1, ra128Ds2, ra128Ds3, ra128Ds4, ra128Ds5, List.append_nil]

x64_sketch_shard ra128Sk0 := ra128Ds0
x64_sketch_shard ra128Sk1 := ra128Ds1
x64_sketch_shard ra128Sk2 := ra128Ds2
x64_sketch_shard ra128Sk3 := ra128Ds3
x64_sketch_shard ra128Sk4 := ra128Ds4
x64_sketch_shard ra128Sk5 := ra128Ds5

x64_img_meta tls13RecordAesX64Meta :=
    [ra128Sk0, ra128Sk1, ra128Sk2, ra128Sk3, ra128Sk4, ra128Sk5]
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]
  (sortSlices := 6)

x64_encode_shard ra128Enc0 := ra128Ds0 from tls13RecordAesX64Meta at 0
x64_encode_shard ra128Enc1 := ra128Ds1 from tls13RecordAesX64Meta at 1
x64_encode_shard ra128Enc2 := ra128Ds2 from tls13RecordAesX64Meta at 2
x64_encode_shard ra128Enc3 := ra128Ds3 from tls13RecordAesX64Meta at 3
x64_encode_shard ra128Enc4 := ra128Ds4 from tls13RecordAesX64Meta at 4
x64_encode_shard ra128Enc5 := ra128Ds5 from tls13RecordAesX64Meta at 5

x64_img_lit tls13RecordAesX64Img := tls13RecordAesX64Meta
  with [ra128Enc0.rawNat, ra128Enc1.rawNat, ra128Enc2.rawNat,
    ra128Enc3.rawNat, ra128Enc4.rawNat, ra128Enc5.rawNat]
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]

x64_check_shard ra128Chk0 := ra128Ds0 with ra128Enc0 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 0
x64_check_shard ra128Chk1 := ra128Ds1 with ra128Enc1 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 1
x64_check_shard ra128Chk2 := ra128Ds2 with ra128Enc2 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 2
x64_check_shard ra128Chk3 := ra128Ds3 with ra128Enc3 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 3
x64_check_shard ra128Chk4 := ra128Ds4 with ra128Enc4 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 4
x64_check_shard ra128Chk5 := ra128Ds5 with ra128Enc5 on tls13RecordAesX64Img
  using tls13RecordAesX64Meta at 5

x64_chain_image tls13RecordAesX64Img := tls13RecordAesX64Cert.code
  from [ra128Ds0, ra128Ds1, ra128Ds2, ra128Ds3, ra128Ds4, ra128Ds5]
  with [ra128Chk0, ra128Chk1, ra128Chk2, ra128Chk3, ra128Chk4, ra128Chk5]
  using tls13RecordAesX64Meta
  proof tls13RecordAesX64Code_eq_flatten

theorem tls13RecordAesX64_abiClean :
    abiClean tls13RecordAesX64Cert.code = true := by t_kernel_rfl

theorem tls13RecordAesX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + tls13RecordAesX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (tls13RecordAesX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg tls13RecordAesX64Cert.code = true
  t_kernel_rfl

noncomputable def tls13RecordAesX64Real : Realization byteSem tls13RecordAesUnit :=
  realizeLinked tls13RecordAesUnit tls13RecordAesX64Cert (by decide)
    tls13RecordAesX64Img ["tls13_record_seal_aes128", "tls13_record_open_aes128"]
    (ImageOk.of_checkValidNat tls13RecordAesX64Img.valid)
    tls13RecordAesX64Img.hostOf tls13RecordAesX64Img.loaded
    tls13RecordAesX64_abiClean tls13RecordAesX64_noBareRelLabel

theorem tls13RecordSealAes128_x64_sound (seqNum : UInt64) (contentLen : Nat) (ctype : UInt8)
    (padZeros : Nat) {ins : NativeInputs}
    (hdom : tls13RecordSealDom .aes128GcmSha256 seqNum contentLen ctype padZeros ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost .aes128GcmSha256 seqNum contentLen ctype padZeros ins obs :=
  tls13RecordSeal_realized_sound .aes128GcmSha256 tls13RecordAesX64Real (by decide)
    seqNum contentLen ctype padZeros hdom hrun

theorem tls13RecordOpenAes128_x64_sound (seqNum : UInt64) (recLen : Nat) {ins : NativeInputs}
    (hdom : tls13RecordOpenDom .aes128GcmSha256 seqNum recLen ins = true) {obs : NativeObs}
    (hrun : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum recLen) ins obs) :
    tls13RecordOpenPost .aes128GcmSha256 seqNum recLen ins obs :=
  tls13RecordOpen_realized_sound .aes128GcmSha256 tls13RecordAesX64Real (by decide)
    seqNum recLen hdom hrun

theorem tls13RecordAes128_x64_roundtrip {keyIv content : List UInt8} {seqNum : UInt64}
    {ctype : UInt8} {padZeros : Nat} {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom .aes128GcmSha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes128GcmSha256 seqNum
      (5 + (content.length + 1 + padZeros + 16)) #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content :=
  realization_tls13Record_roundtrip .aes128GcmSha256
    tls13RecordAesX64Real tls13RecordAesX64Real (by decide) (by decide)
    hdomSeal hrunSeal hdomOpen hrunOpen

theorem tls13RecordAes128_x64_tamper_reject {keyIv content : List UInt8} {seqNum : UInt64}
    {ctype : UInt8} {padZeros tagIdx : Nat} {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom .aes128GcmSha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes128GcmSha256 seqNum
      (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : tls13RecordAesX64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 :=
  realization_tls13Record_tamper_reject .aes128GcmSha256
    tls13RecordAesX64Real tls13RecordAesX64Real (by decide) (by decide)
    htag hmask hdomSeal hrunSeal hdomOpen hrunOpen

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 tls13RecordAesX64Cert
#assert_std3 tls13RecordAesX64Img.valid
#assert_std3 tls13RecordAesX64Img.chain
#assert_std3 tls13RecordAesX64Img.loaded
#assert_std3 tls13RecordAesX64_abiClean
#assert_std3 tls13RecordAesX64_noBareRelLabel
#assert_std3 tls13RecordAesX64Real
#assert_std3 tls13RecordSealAes128_x64_sound
#assert_std3 tls13RecordOpenAes128_x64_sound
#assert_std3 tls13RecordAes128_x64_roundtrip
#assert_std3 tls13RecordAes128_x64_tamper_reject

end LeanQbeTest.T.BoringSslTls13RecAes128X64Test
