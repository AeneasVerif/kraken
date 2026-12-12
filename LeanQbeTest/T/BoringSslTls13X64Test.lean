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
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Frame
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Spec
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Examples.Crypto.Sha384.Spec
meta import LeanQbe.T.Examples.Crypto.Sha384.Cert
meta import LeanQbe.T.Examples.Crypto.AesGcm.Spec
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.Crypto.Tls13.ProofsCore
meta import LeanQbe.T.Examples.Crypto.Tls13.Proofs
meta import LeanQbe.T.Examples.Crypto.Tls13.Aes256Record
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert

/-!
# SysV x86-64 `byteSem` (`ChaCha20-Poly1305`) & All-8-Unit Live Native ELF64 Execution

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
1. `tls13RecordChaChaX64Real : Realization byteSem tls13RecordChaChaUnit`
   (`"tls13_record_seal_chacha20"`, `"tls13_record_open_chacha20"`), soundness, roundtrip,
   and tamper-rejection/zeroization.
2. Live SysV x86-64 ELF64 `.o` + `cc` host execution covering all **8** BSSL-M2 units
   (`cbs_cbb`, `sha384`, `aes_gcm` TC4 & TC16, `tls13_ks256`, `tls13_ks384`, `tls13_rec_aes128`,
   `tls13_rec_aes256`, `tls13_rec_chacha`) plus negative tamper and bounds-rejection checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13X64Test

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
    throwError "BoringSslTls13X64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. `ChaCha20-Poly1305` Record Layer (`tls13RecordChaChaX64Real`) -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordChaChaX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13RecordChaChaUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ccCs0 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaX64Cert.aux.c0_ext, tls13RecordChaChaX64Cert.aux.c0_fns,
      tls13RecordChaChaX64Cert.aux.c0_hints, 4096, tls13RecordChaChaX64Cert.aux.c0_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c1_ext, tls13RecordChaChaX64Cert.aux.c1_fns,
      tls13RecordChaChaX64Cert.aux.c1_hints, 4096, tls13RecordChaChaX64Cert.aux.c1_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c2_ext, tls13RecordChaChaX64Cert.aux.c2_fns,
      tls13RecordChaChaX64Cert.aux.c2_hints, 4096, tls13RecordChaChaX64Cert.aux.c2_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c3_ext, tls13RecordChaChaX64Cert.aux.c3_fns,
      tls13RecordChaChaX64Cert.aux.c3_hints, 4096, tls13RecordChaChaX64Cert.aux.c3_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c4_ext, tls13RecordChaChaX64Cert.aux.c4_fns,
      tls13RecordChaChaX64Cert.aux.c4_hints, 4096, tls13RecordChaChaX64Cert.aux.c4_compiled⟩ ]

private noncomputable def ccCs1 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaX64Cert.aux.c5_ext, tls13RecordChaChaX64Cert.aux.c5_fns,
      tls13RecordChaChaX64Cert.aux.c5_hints, 4096, tls13RecordChaChaX64Cert.aux.c5_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c6_ext, tls13RecordChaChaX64Cert.aux.c6_fns,
      tls13RecordChaChaX64Cert.aux.c6_hints, 4096, tls13RecordChaChaX64Cert.aux.c6_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c7_ext, tls13RecordChaChaX64Cert.aux.c7_fns,
      tls13RecordChaChaX64Cert.aux.c7_hints, 4096, tls13RecordChaChaX64Cert.aux.c7_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c8_ext, tls13RecordChaChaX64Cert.aux.c8_fns,
      tls13RecordChaChaX64Cert.aux.c8_hints, 4096, tls13RecordChaChaX64Cert.aux.c8_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c9_ext, tls13RecordChaChaX64Cert.aux.c9_fns,
      tls13RecordChaChaX64Cert.aux.c9_hints, 4096, tls13RecordChaChaX64Cert.aux.c9_compiled⟩ ]

private noncomputable def ccCs2 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaX64Cert.aux.c10_ext, tls13RecordChaChaX64Cert.aux.c10_fns,
      tls13RecordChaChaX64Cert.aux.c10_hints, 4096, tls13RecordChaChaX64Cert.aux.c10_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c11_ext, tls13RecordChaChaX64Cert.aux.c11_fns,
      tls13RecordChaChaX64Cert.aux.c11_hints, 4096, tls13RecordChaChaX64Cert.aux.c11_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c12_ext, tls13RecordChaChaX64Cert.aux.c12_fns,
      tls13RecordChaChaX64Cert.aux.c12_hints, 4096, tls13RecordChaChaX64Cert.aux.c12_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c13_ext, tls13RecordChaChaX64Cert.aux.c13_fns,
      tls13RecordChaChaX64Cert.aux.c13_hints, 4096, tls13RecordChaChaX64Cert.aux.c13_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c14_ext, tls13RecordChaChaX64Cert.aux.c14_fns,
      tls13RecordChaChaX64Cert.aux.c14_hints, 4096, tls13RecordChaChaX64Cert.aux.c14_compiled⟩ ]

private noncomputable def ccCs3 : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaX64Cert.aux.c15_ext, tls13RecordChaChaX64Cert.aux.c15_fns,
      tls13RecordChaChaX64Cert.aux.c15_hints, 4096, tls13RecordChaChaX64Cert.aux.c15_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c16_ext, tls13RecordChaChaX64Cert.aux.c16_fns,
      tls13RecordChaChaX64Cert.aux.c16_hints, 4096, tls13RecordChaChaX64Cert.aux.c16_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c17_ext, tls13RecordChaChaX64Cert.aux.c17_fns,
      tls13RecordChaChaX64Cert.aux.c17_hints, 4096, tls13RecordChaChaX64Cert.aux.c17_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c18_ext, tls13RecordChaChaX64Cert.aux.c18_fns,
      tls13RecordChaChaX64Cert.aux.c18_hints, 4096, tls13RecordChaChaX64Cert.aux.c18_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c19_ext, tls13RecordChaChaX64Cert.aux.c19_fns,
      tls13RecordChaChaX64Cert.aux.c19_hints, 4096, tls13RecordChaChaX64Cert.aux.c19_compiled⟩
  , ⟨tls13RecordChaChaX64Cert.aux.c20_ext, tls13RecordChaChaX64Cert.aux.c20_fns,
      tls13RecordChaChaX64Cert.aux.c20_hints, 4096, tls13RecordChaChaX64Cert.aux.c20_compiled⟩ ]

private noncomputable def ccDs0 : _root_.Program := chunksCode ccCs0
private noncomputable def ccDs1 : _root_.Program := chunksCode ccCs1
private noncomputable def ccDs2 : _root_.Program := chunksCode ccCs2
private noncomputable def ccDs3 : _root_.Program := chunksCode ccCs3

private theorem tls13RecordChaChaX64Chunks_eq :
    tls13RecordChaChaX64Cert.chunks = ccCs0 ++ (ccCs1 ++ (ccCs2 ++ ccCs3)) := rfl

private theorem tls13RecordChaChaX64Code_eq_flatten :
    tls13RecordChaChaX64Cert.code = [ccDs0, ccDs1, ccDs2, ccDs3].flatten := by
  change chunksCode tls13RecordChaChaX64Cert.chunks =
    ccDs0 ++ (ccDs1 ++ (ccDs2 ++ (ccDs3 ++ [])))
  rw [tls13RecordChaChaX64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ccDs0, ccDs1, ccDs2, ccDs3, List.append_nil]

x64_sketch_shard ccSk0 := ccDs0
x64_sketch_shard ccSk1 := ccDs1
x64_sketch_shard ccSk2 := ccDs2
x64_sketch_shard ccSk3 := ccDs3

x64_img_meta tls13RecordChaChaX64Meta := [ccSk0, ccSk1, ccSk2, ccSk3]
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]
  (sortSlices := 4)

x64_encode_shard ccEnc0 := ccDs0 from tls13RecordChaChaX64Meta at 0
x64_encode_shard ccEnc1 := ccDs1 from tls13RecordChaChaX64Meta at 1
x64_encode_shard ccEnc2 := ccDs2 from tls13RecordChaChaX64Meta at 2
x64_encode_shard ccEnc3 := ccDs3 from tls13RecordChaChaX64Meta at 3

x64_img_lit tls13RecordChaChaX64Img := tls13RecordChaChaX64Meta
  with [ccEnc0.rawNat, ccEnc1.rawNat, ccEnc2.rawNat, ccEnc3.rawNat]
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]

x64_check_shard ccChk0 := ccDs0 with ccEnc0 on tls13RecordChaChaX64Img
  using tls13RecordChaChaX64Meta at 0
x64_check_shard ccChk1 := ccDs1 with ccEnc1 on tls13RecordChaChaX64Img
  using tls13RecordChaChaX64Meta at 1
x64_check_shard ccChk2 := ccDs2 with ccEnc2 on tls13RecordChaChaX64Img
  using tls13RecordChaChaX64Meta at 2
x64_check_shard ccChk3 := ccDs3 with ccEnc3 on tls13RecordChaChaX64Img
  using tls13RecordChaChaX64Meta at 3

x64_chain_image tls13RecordChaChaX64Img := tls13RecordChaChaX64Cert.code
  from [ccDs0, ccDs1, ccDs2, ccDs3]
  with [ccChk0, ccChk1, ccChk2, ccChk3]
  using tls13RecordChaChaX64Meta
  proof tls13RecordChaChaX64Code_eq_flatten

theorem tls13RecordChaChaX64_abiClean :
    abiClean tls13RecordChaChaX64Cert.code = true := by t_kernel_rfl

theorem tls13RecordChaChaX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + tls13RecordChaChaX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (tls13RecordChaChaX64Img.hostOf base).prog = true := by
  intro _ _
  change noBareRelLabelProg tls13RecordChaChaX64Cert.code = true
  t_kernel_rfl

noncomputable def tls13RecordChaChaX64Real : Realization byteSem tls13RecordChaChaUnit :=
  realizeLinked tls13RecordChaChaUnit tls13RecordChaChaX64Cert (by decide)
    tls13RecordChaChaX64Img ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]
    (ImageOk.of_checkValidNat tls13RecordChaChaX64Img.valid)
    tls13RecordChaChaX64Img.hostOf tls13RecordChaChaX64Img.loaded
    tls13RecordChaChaX64_abiClean tls13RecordChaChaX64_noBareRelLabel

theorem tls13RecordSealChaCha20_x64_sound (seqNum : UInt64) (contentLen : Nat) (ctype : UInt8)
    (padZeros : Nat) {ins : NativeInputs}
    (hdom : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros
      ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros ins obs :=
  tls13RecordSeal_realized_sound .chacha20Poly1305Sha256 tls13RecordChaChaX64Real (by decide)
    seqNum contentLen ctype padZeros hdom hrun

theorem tls13RecordOpenChaCha20_x64_sound (seqNum : UInt64) (recLen : Nat) {ins : NativeInputs}
    (hdom : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum recLen ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum recLen) ins obs) :
    tls13RecordOpenPost .chacha20Poly1305Sha256 seqNum recLen ins obs :=
  tls13RecordOpen_realized_sound .chacha20Poly1305Sha256 tls13RecordChaChaX64Real (by decide)
    seqNum recLen hdom hrun

theorem tls13RecordChaCha20_x64_roundtrip {keyIv content : List UInt8} {seqNum : UInt64}
    {ctype : UInt8} {padZeros : Nat} {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum
      (5 + (content.length + 1 + padZeros + 16)) #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum
        (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content :=
  realization_tls13Record_roundtrip .chacha20Poly1305Sha256
    tls13RecordChaChaX64Real tls13RecordChaChaX64Real (by decide) (by decide)
    hdomSeal hrunSeal hdomOpen hrunOpen

theorem tls13RecordChaCha20_x64_tamper_reject {keyIv content : List UInt8} {seqNum : UInt64}
    {ctype : UInt8} {padZeros tagIdx : Nat} {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum
      (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : tls13RecordChaChaX64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum
        (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 :=
  realization_tls13Record_tamper_reject .chacha20Poly1305Sha256
    tls13RecordChaChaX64Real tls13RecordChaChaX64Real (by decide) (by decide)
    htag hmask hdomSeal hrunSeal hdomOpen hrunOpen

/-! ## 2. Live Native SysV x86-64 ELF64 `.o` Emission, `cc` Link, & All-8-Unit Execution -/

meta section

open LeanQbe.T.Examples.Crypto in
private def emitUnitElf64 (label : String) (mod : Module) (expSyms : List Sym) :
    Lean.MetaM ByteArray := do
  let fns := mod.fns
  let hints := fns.map (Fn.computeHints x64Isa x64LegalTarget)
  let (code, _) ← match compileModule x64Isa x64LegalTarget x64Frame.raBytes [] [] 0 fns hints with
    | .ok cb => pure cb
    | .error e => throwError "{label}: compileModule failed: {e}"
  let lm ← match lowerDirectives expSyms code true true with
    | .ok m => pure m
    | .error e => throwError "{label}: ElfLower failed: {e}"
  if !lm.relocs.isEmpty then
    throwError "{label}: expected 0 ELF relocs, got {lm.relocs.length}"
  match emitElf64 lm (some expSyms) with
  | .ok bs => pure bs
  | .error e => throwError "{label}: emitElf64 failed: {e}"

private def fmtCBytes (name : String) (bs : List UInt8) : String :=
  let hexBytes := bs.map fun b =>
    let hi := Nat.digitChar (b.toNat / 16)
    let lo := Nat.digitChar (b.toNat % 16)
    s!"0x{hi}{lo}"
  let hdr := s!"static const uint8_t {name}[{bs.length}] = "
  hdr ++ "{" ++ String.intercalate "," hexBytes ++ "};\n"

open LeanQbe.T.Examples.Crypto in
private def mkNativeDriverDecls : String :=
  let cbsLbl := CbsCbb.asciiBytes "key"
  let cbsCtx : List UInt8 := [0xaa, 0xbb]
  let cbsHkdf := CbsCbb.encodeHkdfLabel 32 cbsLbl cbsCtx
  let cbsExp := CbsCbb.encodeU16BE (cbsHkdf.length + 4) ++ cbsHkdf ++ [0x01, 0x02, 0x03, 0x04]
  let gcm128Kiv := AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv
  let gcm128Exp := AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128
  let gcm256Kiv := AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv
  let gcm256Exp := AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag
  let ks256Exp := tls13KeySched256Out rfc8448EcdheShared rfc8448ChShHash rfc8448ChSfHash
  let ks384Exp := tls13KeySched384Out rfc8448EcdheShared tls13Sha384ChShHash tls13Sha384ChSfHash
  let recA128Kiv := rfc8448ExpectedKeySchedule.clientAppKeys.key ++
    rfc8448ExpectedKeySchedule.clientAppKeys.iv
  let recA128Open := tls13UnpadMetaBytes rfc8448ClientAppPt.length 0x17 ++
    tls13PackInnerPlaintext rfc8448ClientAppPt 0x17 0
  let recA256Kiv := tls13Sha384ExpectedClientAppKeys.key ++ tls13Sha384ExpectedClientAppKeys.iv
  let recA256Pt := CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384"
  let recA256Open := tls13UnpadMetaBytes recA256Pt.length 0x17 ++
    tls13PackInnerPlaintext recA256Pt 0x17 2
  let recCcKiv := tls13ChaChaRec7Keys.key ++ tls13ChaChaRec7Keys.iv
  let recCcPt := CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305"
  let recCcOpen := tls13UnpadMetaBytes recCcPt.length 0x17 ++
    tls13PackInnerPlaintext recCcPt 0x17 2
  "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n" ++
  "extern uint64_t cbs_cbb_roundtrip_entry(uint8_t *scr, const uint8_t *lbl, size_t ll," ++
  " const uint8_t *ctx, size_t cl);\n" ++
  "extern uint64_t sha384_hash(uint8_t *out, const uint8_t *m, size_t ml, uint8_t *wk);\n" ++
  "extern uint64_t hmac_sha384(uint8_t *out, const uint8_t *k, size_t kl," ++
  " const uint8_t *m, size_t ml, uint8_t *wk);\n" ++
  "extern uint64_t hkdf_extract_sha384(uint8_t *out, const uint8_t *s, size_t sl," ++
  " const uint8_t *ikm, size_t il, uint8_t *wk);\n" ++
  "extern uint64_t hkdf_expand_sha384(uint8_t *out, size_t okm_len, const uint8_t *prk," ++
  " size_t pl, const uint8_t *info, size_t il);\n" ++
  "extern uint64_t aes128_gcm_seal(uint8_t *ws, const uint8_t *kiv, const uint8_t *aad," ++
  " size_t al, const uint8_t *pt, size_t pl);\n" ++
  "extern uint64_t aes128_gcm_open(uint8_t *ws, const uint8_t *kiv, const uint8_t *aad," ++
  " size_t al, const uint8_t *ct, size_t ctl);\n" ++
  "extern uint64_t aes256_gcm_seal(uint8_t *ws, const uint8_t *kiv, const uint8_t *aad," ++
  " size_t al, const uint8_t *pt, size_t pl);\n" ++
  "extern uint64_t aes256_gcm_open(uint8_t *ws, const uint8_t *kiv, const uint8_t *aad," ++
  " size_t al, const uint8_t *ct, size_t ctl);\n" ++
  "extern uint64_t tls13_key_schedule_sha256(uint8_t *ws, const uint8_t *ec," ++
  " const uint8_t *sh, const uint8_t *sf);\n" ++
  "extern uint64_t tls13_key_schedule_sha384(uint8_t *ws, const uint8_t *ec," ++
  " const uint8_t *sh, const uint8_t *sf);\n" ++
  "extern uint64_t tls13_record_seal_aes128(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *ct, size_t cl, uint64_t cap);\n" ++
  "extern uint64_t tls13_record_open_aes128(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *rec, size_t rl);\n" ++
  "extern uint64_t tls13_record_seal_aes256(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *ct, size_t cl, uint64_t cap);\n" ++
  "extern uint64_t tls13_record_open_aes256(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *rec, size_t rl);\n" ++
  "extern uint64_t tls13_record_seal_chacha20(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *ct, size_t cl, uint64_t cap);\n" ++
  "extern uint64_t tls13_record_open_chacha20(uint8_t *ws, const uint8_t *kiv, uint64_t seq," ++
  " const uint8_t *rec, size_t rl);\n" ++
  fmtCBytes "v_cbs_lbl" cbsLbl ++ fmtCBytes "v_cbs_ctx" cbsCtx ++ fmtCBytes "v_cbs_exp" cbsExp ++
  fmtCBytes "v_sha_msg" Sha384.Spec.nistSha384AbcMsg ++
  fmtCBytes "v_sha_exp" Sha384.Spec.nistSha384AbcExpected ++
  fmtCBytes "v_hmac_k" Sha384.Spec.rfc4231Tc1Key ++
  fmtCBytes "v_hmac_m" Sha384.Spec.rfc4231Tc1Msg ++
  fmtCBytes "v_hmac_exp" Sha384.Spec.rfc4231Tc1Expected ++
  fmtCBytes "v_hkdf_s" Sha384.Spec.rfc5869Tc1Salt ++
  fmtCBytes "v_hkdf_ikm" Sha384.Spec.rfc5869Tc1Ikm ++
  fmtCBytes "v_hkdf_info" Sha384.Spec.rfc5869Tc1Info ++
  fmtCBytes "v_hkdf_prk" Sha384.Spec.rfc5869Tc1PrkExpected ++
  fmtCBytes "v_hkdf_okm" Sha384.Spec.rfc5869Tc1Okm42Expected ++
  fmtCBytes "v_g128_kiv" gcm128Kiv ++ fmtCBytes "v_g_aad" AesGcm.nistGcmTc4Aad ++
  fmtCBytes "v_g_pt" AesGcm.nistGcmTc4Pt ++ fmtCBytes "v_g128_exp" gcm128Exp ++
  fmtCBytes "v_g256_kiv" gcm256Kiv ++ fmtCBytes "v_g256_exp" gcm256Exp ++
  fmtCBytes "v_ks_ec" rfc8448EcdheShared ++
  fmtCBytes "v_ks256_sh" rfc8448ChShHash ++ fmtCBytes "v_ks256_sf" rfc8448ChSfHash ++
  fmtCBytes "v_ks256_exp" ks256Exp ++
  fmtCBytes "v_ks384_sh" tls13Sha384ChShHash ++ fmtCBytes "v_ks384_sf" tls13Sha384ChSfHash ++
  fmtCBytes "v_ks384_exp" ks384Exp ++
  fmtCBytes "v_ra128_kiv" recA128Kiv ++ fmtCBytes "v_ra128_pt" rfc8448ClientAppPt ++
  fmtCBytes "v_ra128_rec" rfc8448ClientAppRec0Expected ++ fmtCBytes "v_ra128_open" recA128Open ++
  fmtCBytes "v_ra256_kiv" recA256Kiv ++ fmtCBytes "v_ra256_pt" recA256Pt ++
  fmtCBytes "v_ra256_rec" tls13Aes256Rec2Expected ++ fmtCBytes "v_ra256_open" recA256Open ++
  fmtCBytes "v_rcc_kiv" recCcKiv ++ fmtCBytes "v_rcc_pt" recCcPt ++
  fmtCBytes "v_rcc_rec" tls13ChaChaRec7Expected ++ fmtCBytes "v_rcc_open" recCcOpen

private def mkNativeDriverMainC : String :=
  "static int is_zero(const uint8_t *p, size_t n) {\n" ++
  "  for (size_t i = 0; i < n; ++i) if (p[i] != 0) return 0;\n  return 1;\n}\n" ++
  "int main(void) {\n" ++
  "  uint8_t ws[4096], out48[48], wk[1400], bad[256];\n" ++
  "  memset(ws, 0, sizeof(ws)); memset(wk, 0, sizeof(wk));\n" ++
  "  if (cbs_cbb_roundtrip_entry(ws, v_cbs_lbl, sizeof(v_cbs_lbl), v_cbs_ctx," ++
  " sizeof(v_cbs_ctx)) != 1 || memcmp(ws, v_cbs_exp, sizeof(v_cbs_exp)) != 0) return 1;\n" ++
  "  uint8_t big[250]; memset(big, 0x41, sizeof(big));\n" ++
  "  if (cbs_cbb_roundtrip_entry(ws, big, sizeof(big), v_cbs_ctx," ++
  " sizeof(v_cbs_ctx)) != 0) return 2;\n" ++
  "  if (sha384_hash(out48, v_sha_msg, sizeof(v_sha_msg), wk) != 1 ||" ++
  " memcmp(out48, v_sha_exp, 48) != 0) return 3;\n" ++
  "  if (hmac_sha384(out48, v_hmac_k, sizeof(v_hmac_k), v_hmac_m, sizeof(v_hmac_m), wk) != 1" ++
  " || memcmp(out48, v_hmac_exp, 48) != 0) return 4;\n" ++
  "  if (hkdf_extract_sha384(out48, v_hkdf_s, sizeof(v_hkdf_s), v_hkdf_ikm," ++
  " sizeof(v_hkdf_ikm), wk) != 1 || memcmp(out48, v_hkdf_prk, 48) != 0) return 5;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (hkdf_expand_sha384(ws, 42, out48, 48, v_hkdf_info, sizeof(v_hkdf_info)) != 1 ||" ++
  " memcmp(ws, v_hkdf_okm, 42) != 0) return 6;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes128_gcm_seal(ws, v_g128_kiv, v_g_aad, sizeof(v_g_aad), v_g_pt," ++
  " sizeof(v_g_pt)) != 1 || memcmp(ws, v_g128_exp, sizeof(v_g128_exp)) != 0) return 7;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes128_gcm_open(ws, v_g128_kiv, v_g_aad, sizeof(v_g_aad), v_g128_exp," ++
  " sizeof(v_g128_exp)) != 1 || memcmp(ws, v_g_pt, sizeof(v_g_pt)) != 0) return 8;\n" ++
  "  memcpy(bad, v_g128_exp, sizeof(v_g128_exp)); bad[sizeof(v_g128_exp) - 1] ^= 1;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes128_gcm_open(ws, v_g128_kiv, v_g_aad, sizeof(v_g_aad), bad," ++
  " sizeof(v_g128_exp)) != 0 || !is_zero(ws, sizeof(v_g_pt))) return 9;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes256_gcm_seal(ws, v_g256_kiv, v_g_aad, sizeof(v_g_aad), v_g_pt," ++
  " sizeof(v_g_pt)) != 1 || memcmp(ws, v_g256_exp, sizeof(v_g256_exp)) != 0) return 10;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes256_gcm_open(ws, v_g256_kiv, v_g_aad, sizeof(v_g_aad), v_g256_exp," ++
  " sizeof(v_g256_exp)) != 1 || memcmp(ws, v_g_pt, sizeof(v_g_pt)) != 0) return 11;\n" ++
  "  memcpy(bad, v_g256_exp, sizeof(v_g256_exp)); bad[sizeof(v_g256_exp) - 1] ^= 1;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (aes256_gcm_open(ws, v_g256_kiv, v_g_aad, sizeof(v_g_aad), bad," ++
  " sizeof(v_g256_exp)) != 0 || !is_zero(ws, sizeof(v_g_pt))) return 12;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_key_schedule_sha256(ws, v_ks_ec, v_ks256_sh, v_ks256_sf) != 1 ||" ++
  " memcmp(ws, v_ks256_exp, sizeof(v_ks256_exp)) != 0) return 13;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_key_schedule_sha384(ws, v_ks_ec, v_ks384_sh, v_ks384_sf) != 1 ||" ++
  " memcmp(ws, v_ks384_exp, sizeof(v_ks384_exp)) != 0) return 14;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_seal_aes128(ws, v_ra128_kiv, 0, v_ra128_pt," ++
  " sizeof(v_ra128_pt), 0x17) != 1 ||" ++
  " memcmp(ws, v_ra128_rec, sizeof(v_ra128_rec)) != 0) return 15;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_aes128(ws, v_ra128_kiv, 0, v_ra128_rec," ++
  " sizeof(v_ra128_rec)) != 1 ||" ++
  " memcmp(ws, v_ra128_open, sizeof(v_ra128_open)) != 0) return 16;\n" ++
  "  memcpy(bad, v_ra128_rec, sizeof(v_ra128_rec)); bad[sizeof(v_ra128_rec) - 1] ^= 1;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_aes128(ws, v_ra128_kiv, 0, bad, sizeof(v_ra128_rec)) != 0 ||" ++
  " !is_zero(ws, sizeof(v_ra128_open))) return 17;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_seal_aes256(ws, v_ra256_kiv, 2, v_ra256_pt," ++
  " sizeof(v_ra256_pt), 0x17 + 256 * 2) != 1 ||" ++
  " memcmp(ws, v_ra256_rec, sizeof(v_ra256_rec)) != 0) return 18;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_aes256(ws, v_ra256_kiv, 2, v_ra256_rec," ++
  " sizeof(v_ra256_rec)) != 1 ||" ++
  " memcmp(ws, v_ra256_open, sizeof(v_ra256_open)) != 0) return 19;\n" ++
  "  memcpy(bad, v_ra256_rec, sizeof(v_ra256_rec)); bad[sizeof(v_ra256_rec) - 1] ^= 1;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_aes256(ws, v_ra256_kiv, 2, bad, sizeof(v_ra256_rec)) != 0 ||" ++
  " !is_zero(ws, sizeof(v_ra256_open))) return 20;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_seal_chacha20(ws, v_rcc_kiv, 7, v_rcc_pt," ++
  " sizeof(v_rcc_pt), 0x17 + 256 * 2) != 1 ||" ++
  " memcmp(ws, v_rcc_rec, sizeof(v_rcc_rec)) != 0) return 21;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_chacha20(ws, v_rcc_kiv, 7, v_rcc_rec," ++
  " sizeof(v_rcc_rec)) != 1 ||" ++
  " memcmp(ws, v_rcc_open, sizeof(v_rcc_open)) != 0) return 22;\n" ++
  "  memcpy(bad, v_rcc_rec, sizeof(v_rcc_rec)); bad[sizeof(v_rcc_rec) - 1] ^= 0x80;\n" ++
  "  memset(ws, 0, sizeof(ws));\n" ++
  "  if (tls13_record_open_chacha20(ws, v_rcc_kiv, 7, bad, sizeof(v_rcc_rec)) != 0 ||" ++
  " !is_zero(ws, sizeof(v_rcc_open))) return 23;\n" ++
  "  return 0;\n" ++
  "}\n"

open LeanQbe.T.Examples.Crypto in
#eval show Lean.MetaM Unit from do
  let specs : List (String × Module × List Sym) :=
    [ ("cbs_cbb", CbsCbb.cbsCbbUnit.mod, CbsCbb.cbsCbbExports)
    , ("sha384", Sha384.sha384Unit.mod, Sha384.sha384Exports)
    , ("aes_gcm", AesGcm.aesGcmUnit.mod, AesGcm.aesGcmExports)
    , ("tls13_ks256", tls13KeySched256Unit.mod, tls13KeySched256Exports)
    , ("tls13_ks384", tls13KeySched384Unit.mod, tls13KeySched384Exports)
    , ("tls13_rec_aes128", tls13RecordAesUnit.mod, tls13RecordAesExports)
    , ("tls13_rec_aes256", tls13RecordAes256Unit.mod, tls13RecordAes256Exports)
    , ("tls13_rec_chacha", tls13RecordChaChaUnit.mod, tls13RecordChaChaExports) ]
  let objs ← specs.mapM fun (nm, mod, exps) => do
    pure (nm, ← emitUnitElf64 nm mod exps)
  IO.FS.withTempDir fun dir => do
    let mut linkArgs : Array String := #["-std=c99", "-O2", "-Wall", "-Werror"]
    let cPath := dir / "bssl_m2_x64_main.c"
    IO.FS.writeFile cPath (mkNativeDriverDecls ++ mkNativeDriverMainC)
    linkArgs := linkArgs.push cPath.toString
    for (nm, bytes) in objs do
      let objPath := dir / s!"{nm}.o"
      IO.FS.writeBinFile objPath bytes
      linkArgs := linkArgs.push objPath.toString
    let binPath := dir / "bssl_m2_x64.bin"
    linkArgs := linkArgs ++ #["-o", binPath.toString]
    let mut linked := false
    for cc in ["cc", "gcc", "clang"] do
      if !linked then
        let comp ← IO.Process.output { cmd := cc, args := linkArgs }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let comp ← IO.Process.output { cmd := "cc", args := linkArgs }
      throwError "native x64 cc link failed:\n{comp.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throwError "native x64 binary execution failed (rc={runOut.exitCode}):\n{runOut.stderr}"

end

/-! ## 3. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 tls13RecordChaChaX64Cert
#assert_std3 tls13RecordChaChaX64_abiClean
#assert_std3 tls13RecordChaChaX64_noBareRelLabel
#assert_std3 tls13RecordChaChaX64Real
#assert_std3 tls13RecordSealChaCha20_x64_sound
#assert_std3 tls13RecordOpenChaCha20_x64_sound
#assert_std3 tls13RecordChaCha20_x64_roundtrip
#assert_std3 tls13RecordChaCha20_x64_tamper_reject

end LeanQbeTest.T.BoringSslTls13X64Test
