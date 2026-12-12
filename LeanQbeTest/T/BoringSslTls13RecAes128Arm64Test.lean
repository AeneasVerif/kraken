/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.Tls13.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `tls13RecordAesUnit` (`AES-128-GCM`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 6-shard `arm64_chain_image` certificate and
   `tls13RecordAesArm64Real : Realization byteSem tls13RecordAesUnit`
   (`"tls13_record_seal_aes128"`, `"tls13_record_open_aes128"`).
2. AArch64 `byteSem` seal/open soundness, roundtrip, and tag tamper rejection + zeroization.
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes128Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Crypto.Tls13

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslTls13RecAes128Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `tls13RecordAesUnit` 6-Shard AAPCS64 Realization, Soundness, & Roundtrip -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAesArm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13RecordAesUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def rec128Cs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c0_ext, tls13RecordAesArm64Cert.aux.c0_fns,
      tls13RecordAesArm64Cert.aux.c0_hints, 4096, tls13RecordAesArm64Cert.aux.c0_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c1_ext, tls13RecordAesArm64Cert.aux.c1_fns,
      tls13RecordAesArm64Cert.aux.c1_hints, 4096, tls13RecordAesArm64Cert.aux.c1_compiled⟩ ]

private noncomputable def rec128Cs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c2_ext, tls13RecordAesArm64Cert.aux.c2_fns,
      tls13RecordAesArm64Cert.aux.c2_hints, 4096, tls13RecordAesArm64Cert.aux.c2_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c3_ext, tls13RecordAesArm64Cert.aux.c3_fns,
      tls13RecordAesArm64Cert.aux.c3_hints, 4096, tls13RecordAesArm64Cert.aux.c3_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c4_ext, tls13RecordAesArm64Cert.aux.c4_fns,
      tls13RecordAesArm64Cert.aux.c4_hints, 4096, tls13RecordAesArm64Cert.aux.c4_compiled⟩ ]

private noncomputable def rec128Cs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c5_ext, tls13RecordAesArm64Cert.aux.c5_fns,
      tls13RecordAesArm64Cert.aux.c5_hints, 4096, tls13RecordAesArm64Cert.aux.c5_compiled⟩ ]

private noncomputable def rec128Cs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c6_ext, tls13RecordAesArm64Cert.aux.c6_fns,
      tls13RecordAesArm64Cert.aux.c6_hints, 4096, tls13RecordAesArm64Cert.aux.c6_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c7_ext, tls13RecordAesArm64Cert.aux.c7_fns,
      tls13RecordAesArm64Cert.aux.c7_hints, 4096, tls13RecordAesArm64Cert.aux.c7_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c8_ext, tls13RecordAesArm64Cert.aux.c8_fns,
      tls13RecordAesArm64Cert.aux.c8_hints, 4096, tls13RecordAesArm64Cert.aux.c8_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c9_ext, tls13RecordAesArm64Cert.aux.c9_fns,
      tls13RecordAesArm64Cert.aux.c9_hints, 4096, tls13RecordAesArm64Cert.aux.c9_compiled⟩ ]

private noncomputable def rec128Cs4 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c10_ext, tls13RecordAesArm64Cert.aux.c10_fns,
      tls13RecordAesArm64Cert.aux.c10_hints, 4096, tls13RecordAesArm64Cert.aux.c10_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c11_ext, tls13RecordAesArm64Cert.aux.c11_fns,
      tls13RecordAesArm64Cert.aux.c11_hints, 4096, tls13RecordAesArm64Cert.aux.c11_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c12_ext, tls13RecordAesArm64Cert.aux.c12_fns,
      tls13RecordAesArm64Cert.aux.c12_hints, 4096, tls13RecordAesArm64Cert.aux.c12_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c13_ext, tls13RecordAesArm64Cert.aux.c13_fns,
      tls13RecordAesArm64Cert.aux.c13_hints, 4096, tls13RecordAesArm64Cert.aux.c13_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c14_ext, tls13RecordAesArm64Cert.aux.c14_fns,
      tls13RecordAesArm64Cert.aux.c14_hints, 4096, tls13RecordAesArm64Cert.aux.c14_compiled⟩ ]

private noncomputable def rec128Cs5 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAesArm64Cert.aux.c15_ext, tls13RecordAesArm64Cert.aux.c15_fns,
      tls13RecordAesArm64Cert.aux.c15_hints, 4096, tls13RecordAesArm64Cert.aux.c15_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c16_ext, tls13RecordAesArm64Cert.aux.c16_fns,
      tls13RecordAesArm64Cert.aux.c16_hints, 4096, tls13RecordAesArm64Cert.aux.c16_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c17_ext, tls13RecordAesArm64Cert.aux.c17_fns,
      tls13RecordAesArm64Cert.aux.c17_hints, 4096, tls13RecordAesArm64Cert.aux.c17_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c18_ext, tls13RecordAesArm64Cert.aux.c18_fns,
      tls13RecordAesArm64Cert.aux.c18_hints, 4096, tls13RecordAesArm64Cert.aux.c18_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c19_ext, tls13RecordAesArm64Cert.aux.c19_fns,
      tls13RecordAesArm64Cert.aux.c19_hints, 4096, tls13RecordAesArm64Cert.aux.c19_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c20_ext, tls13RecordAesArm64Cert.aux.c20_fns,
      tls13RecordAesArm64Cert.aux.c20_hints, 4096, tls13RecordAesArm64Cert.aux.c20_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c21_ext, tls13RecordAesArm64Cert.aux.c21_fns,
      tls13RecordAesArm64Cert.aux.c21_hints, 4096, tls13RecordAesArm64Cert.aux.c21_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c22_ext, tls13RecordAesArm64Cert.aux.c22_fns,
      tls13RecordAesArm64Cert.aux.c22_hints, 4096, tls13RecordAesArm64Cert.aux.c22_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c23_ext, tls13RecordAesArm64Cert.aux.c23_fns,
      tls13RecordAesArm64Cert.aux.c23_hints, 4096, tls13RecordAesArm64Cert.aux.c23_compiled⟩
  , ⟨tls13RecordAesArm64Cert.aux.c24_ext, tls13RecordAesArm64Cert.aux.c24_fns,
      tls13RecordAesArm64Cert.aux.c24_hints, 4096, tls13RecordAesArm64Cert.aux.c24_compiled⟩ ]

private noncomputable def rec128Ds0 : _root_.Program := chunksCode rec128Cs0
private noncomputable def rec128Ds1 : _root_.Program := chunksCode rec128Cs1
private noncomputable def rec128Ds2 : _root_.Program := chunksCode rec128Cs2
private noncomputable def rec128Ds3 : _root_.Program := chunksCode rec128Cs3
private noncomputable def rec128Ds4 : _root_.Program := chunksCode rec128Cs4
private noncomputable def rec128Ds5 : _root_.Program := chunksCode rec128Cs5

private theorem tls13RecordAesArm64Chunks_eq :
    tls13RecordAesArm64Cert.chunks =
      rec128Cs0 ++ (rec128Cs1 ++ (rec128Cs2 ++ (rec128Cs3 ++ (rec128Cs4 ++ rec128Cs5)))) := rfl

private theorem tls13RecordAesArm64Code_eq_flatten :
    tls13RecordAesArm64Cert.code =
      [rec128Ds0, rec128Ds1, rec128Ds2, rec128Ds3, rec128Ds4, rec128Ds5].flatten := by
  change chunksCode tls13RecordAesArm64Cert.chunks =
    rec128Ds0 ++ (rec128Ds1 ++ (rec128Ds2 ++ (rec128Ds3 ++ (rec128Ds4 ++ (rec128Ds5 ++ [])))))
  rw [tls13RecordAesArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [rec128Ds0, rec128Ds1, rec128Ds2, rec128Ds3, rec128Ds4, rec128Ds5, List.append_nil]

private theorem tls13RecordAesArm64Code_unique : ∀ (i j : Nat) (l : String),
    tls13RecordAesArm64Cert.code[i]? = some (.label l) →
    tls13RecordAesArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts tls13RecordAesArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    tls13RecordAesArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard rec128Sk0 := rec128Ds0
arm64_meta_shard rec128Sk1 := rec128Ds1
arm64_meta_shard rec128Sk2 := rec128Ds2
arm64_meta_shard rec128Sk3 := rec128Ds3
arm64_meta_shard rec128Sk4 := rec128Ds4
arm64_meta_shard rec128Sk5 := rec128Ds5

arm64_img_meta tls13RecordAesArm64Meta :=
    [rec128Sk0, rec128Sk1, rec128Sk2, rec128Sk3, rec128Sk4, rec128Sk5]
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]
  allowDup

arm64_encode_shard rec128Enc0 := rec128Ds0 from tls13RecordAesArm64Meta at 0
arm64_encode_shard rec128Enc1 := rec128Ds1 from tls13RecordAesArm64Meta at 1
arm64_encode_shard rec128Enc2 := rec128Ds2 from tls13RecordAesArm64Meta at 2
arm64_encode_shard rec128Enc3 := rec128Ds3 from tls13RecordAesArm64Meta at 3
arm64_encode_shard rec128Enc4 := rec128Ds4 from tls13RecordAesArm64Meta at 4
arm64_encode_shard rec128Enc5 := rec128Ds5 from tls13RecordAesArm64Meta at 5

arm64_img_lit tls13RecordAesArm64Img := tls13RecordAesArm64Meta
  with [rec128Enc0, rec128Enc1, rec128Enc2, rec128Enc3, rec128Enc4, rec128Enc5]
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]

arm64_walk_shard rec128Wk0 := rec128Ds0 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 0
arm64_walk_shard rec128Wk1 := rec128Ds1 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 1
arm64_walk_shard rec128Wk2 := rec128Ds2 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 2
arm64_walk_shard rec128Wk3 := rec128Ds3 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 3
arm64_walk_shard rec128Wk4 := rec128Ds4 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 4
arm64_walk_shard rec128Wk5 := rec128Ds5 on tls13RecordAesArm64Img using tls13RecordAesArm64Meta at 5

arm64_chain_image tls13RecordAesArm64Img := tls13RecordAesArm64Cert.code
  from [rec128Ds0, rec128Ds1, rec128Ds2, rec128Ds3, rec128Ds4, rec128Ds5]
  with [rec128Wk0, rec128Wk1, rec128Wk2, rec128Wk3, rec128Wk4, rec128Wk5]
  unique tls13RecordAesArm64Code_unique
  proof tls13RecordAesArm64Code_eq_flatten

theorem tls13RecordAesArm64_abiClean :
    abiClean tls13RecordAesArm64Cert.code = true := by
  t_kernel_rfl

private theorem tls13RecordAesArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + tls13RecordAesArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf tls13RecordAesArm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def tls13RecordAesArm64RealRaw :
    Realization byteSem tls13RecordAesUnit :=
  realizeLinked tls13RecordAesUnit tls13RecordAesArm64Cert (by decide)
    tls13RecordAesArm64Img.image tls13RecordAesExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat tls13RecordAesArm64Img.core))
    (imageHostOf tls13RecordAesArm64Img.core) tls13RecordAesArm64Img.hosts
    tls13RecordAesArm64_abiClean tls13RecordAesArm64_noLitAddr

private theorem tls13RecordAesArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ tls13RecordAesExports →
      QbeCallSpec tls13RecordAesUnit fn abi dom post →
      tls13RecordAesArm64Img.image.Spec byteSem dom fn abi post :=
  tls13RecordAesArm64RealRaw.lift

/-- Closed host-free AArch64 realization of `tls13RecordAesUnit` (`0` hyps, `<= std3`). -/
@[native_realization] noncomputable def tls13RecordAesArm64Real :
    Realization byteSem tls13RecordAesUnit :=
  Realization.mk tls13RecordAesArm64Img.image tls13RecordAesExports
    tls13RecordAesArm64Real_lift

theorem tls13RecordSealAes128_arm64_sound (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) {ins : NativeInputs}
    (hdom : tls13RecordSealDom .aes128GcmSha256 seqNum contentLen ctype padZeros ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost .aes128GcmSha256 seqNum contentLen ctype padZeros ins obs :=
  tls13RecordSeal_realized_sound .aes128GcmSha256 tls13RecordAesArm64Real (by decide)
    seqNum contentLen ctype padZeros hdom hrun

theorem tls13RecordOpenAes128_arm64_sound (seqNum : UInt64) (recLen : Nat)
    {ins : NativeInputs}
    (hdom : tls13RecordOpenDom .aes128GcmSha256 seqNum recLen ins = true) {obs : NativeObs}
    (hrun : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum recLen) ins obs) :
    tls13RecordOpenPost .aes128GcmSha256 seqNum recLen ins obs :=
  tls13RecordOpen_realized_sound .aes128GcmSha256 tls13RecordAesArm64Real (by decide)
    seqNum recLen hdom hrun

theorem tls13RecordAes128_arm64_roundtrip
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros : Nat}
    {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom .aes128GcmSha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes128GcmSha256 seqNum
      (5 + (content.length + 1 + padZeros + 16)) #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content :=
  realization_tls13Record_roundtrip .aes128GcmSha256
    tls13RecordAesArm64Real tls13RecordAesArm64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem tls13RecordAes128_arm64_tamper_reject
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros tagIdx : Nat}
    {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom .aes128GcmSha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_seal_aes128"
      (tls13RecordSealAbi .aes128GcmSha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes128GcmSha256 seqNum
      (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : tls13RecordAesArm64Real.image.Returns byteSem "tls13_record_open_aes128"
      (tls13RecordOpenAbi .aes128GcmSha256 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 :=
  realization_tls13Record_tamper_reject .aes128GcmSha256
    tls13RecordAesArm64Real tls13RecordAesArm64Real
    (by decide) (by decide) htag hmask hdomSeal hrunSeal hdomOpen hrunOpen

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 tls13RecordAesArm64_abiClean
#assert_std3 tls13RecordAesArm64Real
#assert_std3 tls13RecordSealAes128_arm64_sound
#assert_std3 tls13RecordOpenAes128_arm64_sound
#assert_std3 tls13RecordAes128_arm64_roundtrip
#assert_std3 tls13RecordAes128_arm64_tamper_reject

end LeanQbeTest.T.BoringSslTls13RecAes128Arm64Test
