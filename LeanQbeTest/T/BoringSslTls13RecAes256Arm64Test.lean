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
# Closed AAPCS64 AArch64 `byteSem` Realization for `tls13RecordAes256Unit` (`AES-256-GCM`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. 6-shard `arm64_chain_image` certificate and
   `tls13RecordAes256Arm64Real : Realization byteSem tls13RecordAes256Unit`
   (`"tls13_record_seal_aes256"`, `"tls13_record_open_aes256"`).
2. AArch64 `byteSem` seal/open soundness, roundtrip, and tag tamper rejection + zeroization.
3. `#assert_std3` kernel environment guards across all AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes256Arm64Test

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
    throwError "BoringSslTls13RecAes256Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `tls13RecordAes256Unit` 6-Shard AAPCS64 Realization, Soundness, & Roundtrip -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAes256Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13RecordAes256Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def rec256Cs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c0_ext, tls13RecordAes256Arm64Cert.aux.c0_fns,
      tls13RecordAes256Arm64Cert.aux.c0_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c0_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c1_ext, tls13RecordAes256Arm64Cert.aux.c1_fns,
      tls13RecordAes256Arm64Cert.aux.c1_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c1_compiled⟩ ]

private noncomputable def rec256Cs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c2_ext, tls13RecordAes256Arm64Cert.aux.c2_fns,
      tls13RecordAes256Arm64Cert.aux.c2_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c2_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c3_ext, tls13RecordAes256Arm64Cert.aux.c3_fns,
      tls13RecordAes256Arm64Cert.aux.c3_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c3_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c4_ext, tls13RecordAes256Arm64Cert.aux.c4_fns,
      tls13RecordAes256Arm64Cert.aux.c4_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c4_compiled⟩ ]

private noncomputable def rec256Cs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c5_ext, tls13RecordAes256Arm64Cert.aux.c5_fns,
      tls13RecordAes256Arm64Cert.aux.c5_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c5_compiled⟩ ]

private noncomputable def rec256Cs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c6_ext, tls13RecordAes256Arm64Cert.aux.c6_fns,
      tls13RecordAes256Arm64Cert.aux.c6_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c6_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c7_ext, tls13RecordAes256Arm64Cert.aux.c7_fns,
      tls13RecordAes256Arm64Cert.aux.c7_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c7_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c8_ext, tls13RecordAes256Arm64Cert.aux.c8_fns,
      tls13RecordAes256Arm64Cert.aux.c8_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c8_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c9_ext, tls13RecordAes256Arm64Cert.aux.c9_fns,
      tls13RecordAes256Arm64Cert.aux.c9_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c9_compiled⟩ ]

private noncomputable def rec256Cs4 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c10_ext, tls13RecordAes256Arm64Cert.aux.c10_fns,
      tls13RecordAes256Arm64Cert.aux.c10_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c10_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c11_ext, tls13RecordAes256Arm64Cert.aux.c11_fns,
      tls13RecordAes256Arm64Cert.aux.c11_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c11_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c12_ext, tls13RecordAes256Arm64Cert.aux.c12_fns,
      tls13RecordAes256Arm64Cert.aux.c12_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c12_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c13_ext, tls13RecordAes256Arm64Cert.aux.c13_fns,
      tls13RecordAes256Arm64Cert.aux.c13_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c13_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c14_ext, tls13RecordAes256Arm64Cert.aux.c14_fns,
      tls13RecordAes256Arm64Cert.aux.c14_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c14_compiled⟩ ]

private noncomputable def rec256Cs5 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordAes256Arm64Cert.aux.c15_ext, tls13RecordAes256Arm64Cert.aux.c15_fns,
      tls13RecordAes256Arm64Cert.aux.c15_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c15_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c16_ext, tls13RecordAes256Arm64Cert.aux.c16_fns,
      tls13RecordAes256Arm64Cert.aux.c16_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c16_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c17_ext, tls13RecordAes256Arm64Cert.aux.c17_fns,
      tls13RecordAes256Arm64Cert.aux.c17_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c17_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c18_ext, tls13RecordAes256Arm64Cert.aux.c18_fns,
      tls13RecordAes256Arm64Cert.aux.c18_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c18_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c19_ext, tls13RecordAes256Arm64Cert.aux.c19_fns,
      tls13RecordAes256Arm64Cert.aux.c19_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c19_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c20_ext, tls13RecordAes256Arm64Cert.aux.c20_fns,
      tls13RecordAes256Arm64Cert.aux.c20_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c20_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c21_ext, tls13RecordAes256Arm64Cert.aux.c21_fns,
      tls13RecordAes256Arm64Cert.aux.c21_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c21_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c22_ext, tls13RecordAes256Arm64Cert.aux.c22_fns,
      tls13RecordAes256Arm64Cert.aux.c22_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c22_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c23_ext, tls13RecordAes256Arm64Cert.aux.c23_fns,
      tls13RecordAes256Arm64Cert.aux.c23_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c23_compiled⟩
  , ⟨tls13RecordAes256Arm64Cert.aux.c24_ext, tls13RecordAes256Arm64Cert.aux.c24_fns,
      tls13RecordAes256Arm64Cert.aux.c24_hints, 4096,
      tls13RecordAes256Arm64Cert.aux.c24_compiled⟩ ]

private noncomputable def rec256Ds0 : _root_.Program := chunksCode rec256Cs0
private noncomputable def rec256Ds1 : _root_.Program := chunksCode rec256Cs1
private noncomputable def rec256Ds2 : _root_.Program := chunksCode rec256Cs2
private noncomputable def rec256Ds3 : _root_.Program := chunksCode rec256Cs3
private noncomputable def rec256Ds4 : _root_.Program := chunksCode rec256Cs4
private noncomputable def rec256Ds5 : _root_.Program := chunksCode rec256Cs5

private theorem tls13RecordAes256Arm64Chunks_eq :
    tls13RecordAes256Arm64Cert.chunks =
      rec256Cs0 ++ (rec256Cs1 ++ (rec256Cs2 ++
        (rec256Cs3 ++ (rec256Cs4 ++ rec256Cs5)))) := rfl

private theorem tls13RecordAes256Arm64Code_eq_flatten :
    tls13RecordAes256Arm64Cert.code =
      [rec256Ds0, rec256Ds1, rec256Ds2, rec256Ds3, rec256Ds4, rec256Ds5].flatten := by
  change chunksCode tls13RecordAes256Arm64Cert.chunks =
    rec256Ds0 ++ (rec256Ds1 ++ (rec256Ds2 ++ (rec256Ds3 ++ (rec256Ds4 ++ (rec256Ds5 ++ [])))))
  rw [tls13RecordAes256Arm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
  simp only [rec256Ds0, rec256Ds1, rec256Ds2, rec256Ds3, rec256Ds4, rec256Ds5, List.append_nil]

private theorem tls13RecordAes256Arm64Code_unique : ∀ (i j : Nat) (l : String),
    tls13RecordAes256Arm64Cert.code[i]? = some (.label l) →
    tls13RecordAes256Arm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts tls13RecordAes256Arm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    tls13RecordAes256Arm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard rec256Sk0 := rec256Ds0
arm64_meta_shard rec256Sk1 := rec256Ds1
arm64_meta_shard rec256Sk2 := rec256Ds2
arm64_meta_shard rec256Sk3 := rec256Ds3
arm64_meta_shard rec256Sk4 := rec256Ds4
arm64_meta_shard rec256Sk5 := rec256Ds5

arm64_img_meta tls13RecordAes256Arm64Meta :=
    [rec256Sk0, rec256Sk1, rec256Sk2, rec256Sk3, rec256Sk4, rec256Sk5]
  exports ["tls13_record_seal_aes256", "tls13_record_open_aes256"]
  allowDup

arm64_encode_shard rec256Enc0 := rec256Ds0 from tls13RecordAes256Arm64Meta at 0
arm64_encode_shard rec256Enc1 := rec256Ds1 from tls13RecordAes256Arm64Meta at 1
arm64_encode_shard rec256Enc2 := rec256Ds2 from tls13RecordAes256Arm64Meta at 2
arm64_encode_shard rec256Enc3 := rec256Ds3 from tls13RecordAes256Arm64Meta at 3
arm64_encode_shard rec256Enc4 := rec256Ds4 from tls13RecordAes256Arm64Meta at 4
arm64_encode_shard rec256Enc5 := rec256Ds5 from tls13RecordAes256Arm64Meta at 5

arm64_img_lit tls13RecordAes256Arm64Img := tls13RecordAes256Arm64Meta
  with [rec256Enc0, rec256Enc1, rec256Enc2, rec256Enc3, rec256Enc4, rec256Enc5]
  exports ["tls13_record_seal_aes256", "tls13_record_open_aes256"]

arm64_walk_shard rec256Wk0 :=
  rec256Ds0 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 0
arm64_walk_shard rec256Wk1 :=
  rec256Ds1 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 1
arm64_walk_shard rec256Wk2 :=
  rec256Ds2 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 2
arm64_walk_shard rec256Wk3 :=
  rec256Ds3 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 3
arm64_walk_shard rec256Wk4 :=
  rec256Ds4 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 4
arm64_walk_shard rec256Wk5 :=
  rec256Ds5 on tls13RecordAes256Arm64Img using tls13RecordAes256Arm64Meta at 5

arm64_chain_image tls13RecordAes256Arm64Img := tls13RecordAes256Arm64Cert.code
  from [rec256Ds0, rec256Ds1, rec256Ds2, rec256Ds3, rec256Ds4, rec256Ds5]
  with [rec256Wk0, rec256Wk1, rec256Wk2, rec256Wk3, rec256Wk4, rec256Wk5]
  unique tls13RecordAes256Arm64Code_unique
  proof tls13RecordAes256Arm64Code_eq_flatten

theorem tls13RecordAes256Arm64_abiClean :
    abiClean tls13RecordAes256Arm64Cert.code = true := by
  t_kernel_rfl

private theorem tls13RecordAes256Arm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + tls13RecordAes256Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf tls13RecordAes256Arm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def tls13RecordAes256Arm64RealRaw :
    Realization byteSem tls13RecordAes256Unit :=
  realizeLinked tls13RecordAes256Unit tls13RecordAes256Arm64Cert (by decide)
    tls13RecordAes256Arm64Img.image tls13RecordAes256Exports
    (ImageOk.of_checkValidNat (checkImageCore_validNat tls13RecordAes256Arm64Img.core))
    (imageHostOf tls13RecordAes256Arm64Img.core) tls13RecordAes256Arm64Img.hosts
    tls13RecordAes256Arm64_abiClean tls13RecordAes256Arm64_noLitAddr

private theorem tls13RecordAes256Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ tls13RecordAes256Exports →
      QbeCallSpec tls13RecordAes256Unit fn abi dom post →
      tls13RecordAes256Arm64Img.image.Spec byteSem dom fn abi post :=
  tls13RecordAes256Arm64RealRaw.lift

/-- Closed host-free AArch64 realization of `tls13RecordAes256Unit` (`0` hyps, `<= std3`). -/
@[native_realization] noncomputable def tls13RecordAes256Arm64Real :
    Realization byteSem tls13RecordAes256Unit :=
  Realization.mk tls13RecordAes256Arm64Img.image tls13RecordAes256Exports
    tls13RecordAes256Arm64Real_lift

theorem tls13RecordSealAes256_arm64_sound (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) {ins : NativeInputs}
    (hdom : tls13RecordSealDom .aes256GcmSha384 seqNum contentLen ctype padZeros ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_seal_aes256"
      (tls13RecordSealAbi .aes256GcmSha384 seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost .aes256GcmSha384 seqNum contentLen ctype padZeros ins obs :=
  tls13RecordSeal_realized_sound .aes256GcmSha384 tls13RecordAes256Arm64Real (by decide)
    seqNum contentLen ctype padZeros hdom hrun

theorem tls13RecordOpenAes256_arm64_sound (seqNum : UInt64) (recLen : Nat)
    {ins : NativeInputs}
    (hdom : tls13RecordOpenDom .aes256GcmSha384 seqNum recLen ins = true) {obs : NativeObs}
    (hrun : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_open_aes256"
      (tls13RecordOpenAbi .aes256GcmSha384 seqNum recLen) ins obs) :
    tls13RecordOpenPost .aes256GcmSha384 seqNum recLen ins obs :=
  tls13RecordOpen_realized_sound .aes256GcmSha384 tls13RecordAes256Arm64Real (by decide)
    seqNum recLen hdom hrun

theorem tls13RecordAes256_arm64_roundtrip
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros : Nat}
    {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom .aes256GcmSha384 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_seal_aes256"
      (tls13RecordSealAbi .aes256GcmSha384 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes256GcmSha384 seqNum
      (5 + (content.length + 1 + padZeros + 16)) #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_open_aes256"
      (tls13RecordOpenAbi .aes256GcmSha384 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content :=
  realization_tls13Record_roundtrip .aes256GcmSha384
    tls13RecordAes256Arm64Real tls13RecordAes256Arm64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem tls13RecordAes256_arm64_tamper_reject
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros tagIdx : Nat}
    {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom .aes256GcmSha384 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_seal_aes256"
      (tls13RecordSealAbi .aes256GcmSha384 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .aes256GcmSha384 seqNum
      (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : tls13RecordAes256Arm64Real.image.Returns byteSem "tls13_record_open_aes256"
      (tls13RecordOpenAbi .aes256GcmSha384 seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 :=
  realization_tls13Record_tamper_reject .aes256GcmSha384
    tls13RecordAes256Arm64Real tls13RecordAes256Arm64Real
    (by decide) (by decide) htag hmask hdomSeal hrunSeal hdomOpen hrunOpen

/-! ## 2. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 tls13RecordAes256Arm64_abiClean
#assert_std3 tls13RecordAes256Arm64Real
#assert_std3 tls13RecordSealAes256_arm64_sound
#assert_std3 tls13RecordOpenAes256_arm64_sound
#assert_std3 tls13RecordAes256_arm64_roundtrip
#assert_std3 tls13RecordAes256_arm64_tamper_reject

end LeanQbeTest.T.BoringSslTls13RecAes256Arm64Test
