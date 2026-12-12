/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
import LeanQbe.T.Examples.Crypto.Sha384.Cert
import LeanQbe.T.Examples.Crypto.AesGcm.Cert
import LeanQbe.T.Examples.Crypto.Tls13.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Examples.Crypto.Sha384.Cert
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AAPCS64 AArch64 `ChaCha20-Poly1305` Realization & 8-Unit Zero-Reloc ELF64 `.o` Audit

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`):
1. `tls13RecordChaChaArm64Real : Realization byteSem tls13RecordChaChaUnit`
   (`.chacha20Poly1305Sha256`), plus seal/open soundness, roundtrip, and tag tamper rejection.
2. Unified zero-relocation AArch64 ELF64 `.o` emission (`lowerDirectives` + `emitElf64`) &
   `readelf` verification across ALL 8 BSSL-M2 units (`cbsCbbUnit`, `sha384Unit`, `aesGcmUnit`,
   `tls13KeySched256Unit`, `tls13KeySched384Unit`, `tls13RecordAesUnit`,
   `tls13RecordAes256Unit`, `tls13RecordChaChaUnit`).
3. `#assert_std3` kernel environment guards across all ChaCha20 AArch64 declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Arm64Test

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
    throwError "BoringSslTls13Arm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. `tls13RecordChaChaUnit` AAPCS64 Realization, Soundness, Roundtrip, & Tamper Reject -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordChaChaArm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13RecordChaChaUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

private noncomputable def ccCs0 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaArm64Cert.aux.c0_ext, tls13RecordChaChaArm64Cert.aux.c0_fns,
      tls13RecordChaChaArm64Cert.aux.c0_hints, 4096, tls13RecordChaChaArm64Cert.aux.c0_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c1_ext, tls13RecordChaChaArm64Cert.aux.c1_fns,
      tls13RecordChaChaArm64Cert.aux.c1_hints, 4096, tls13RecordChaChaArm64Cert.aux.c1_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c2_ext, tls13RecordChaChaArm64Cert.aux.c2_fns,
      tls13RecordChaChaArm64Cert.aux.c2_hints, 4096, tls13RecordChaChaArm64Cert.aux.c2_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c3_ext, tls13RecordChaChaArm64Cert.aux.c3_fns,
      tls13RecordChaChaArm64Cert.aux.c3_hints, 4096, tls13RecordChaChaArm64Cert.aux.c3_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c4_ext, tls13RecordChaChaArm64Cert.aux.c4_fns,
      tls13RecordChaChaArm64Cert.aux.c4_hints, 4096, tls13RecordChaChaArm64Cert.aux.c4_compiled⟩ ]

private noncomputable def ccCs1 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaArm64Cert.aux.c5_ext, tls13RecordChaChaArm64Cert.aux.c5_fns,
      tls13RecordChaChaArm64Cert.aux.c5_hints, 4096, tls13RecordChaChaArm64Cert.aux.c5_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c6_ext, tls13RecordChaChaArm64Cert.aux.c6_fns,
      tls13RecordChaChaArm64Cert.aux.c6_hints, 4096, tls13RecordChaChaArm64Cert.aux.c6_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c7_ext, tls13RecordChaChaArm64Cert.aux.c7_fns,
      tls13RecordChaChaArm64Cert.aux.c7_hints, 4096, tls13RecordChaChaArm64Cert.aux.c7_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c8_ext, tls13RecordChaChaArm64Cert.aux.c8_fns,
      tls13RecordChaChaArm64Cert.aux.c8_hints, 4096, tls13RecordChaChaArm64Cert.aux.c8_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c9_ext, tls13RecordChaChaArm64Cert.aux.c9_fns,
      tls13RecordChaChaArm64Cert.aux.c9_hints, 4096, tls13RecordChaChaArm64Cert.aux.c9_compiled⟩ ]

private noncomputable def ccCs2 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaArm64Cert.aux.c10_ext, tls13RecordChaChaArm64Cert.aux.c10_fns,
      tls13RecordChaChaArm64Cert.aux.c10_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c10_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c11_ext, tls13RecordChaChaArm64Cert.aux.c11_fns,
      tls13RecordChaChaArm64Cert.aux.c11_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c11_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c12_ext, tls13RecordChaChaArm64Cert.aux.c12_fns,
      tls13RecordChaChaArm64Cert.aux.c12_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c12_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c13_ext, tls13RecordChaChaArm64Cert.aux.c13_fns,
      tls13RecordChaChaArm64Cert.aux.c13_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c13_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c14_ext, tls13RecordChaChaArm64Cert.aux.c14_fns,
      tls13RecordChaChaArm64Cert.aux.c14_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c14_compiled⟩ ]

private noncomputable def ccCs3 : List (CompiledChunk armTarget armLegalTarget [] 0) :=
  [ ⟨tls13RecordChaChaArm64Cert.aux.c15_ext, tls13RecordChaChaArm64Cert.aux.c15_fns,
      tls13RecordChaChaArm64Cert.aux.c15_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c15_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c16_ext, tls13RecordChaChaArm64Cert.aux.c16_fns,
      tls13RecordChaChaArm64Cert.aux.c16_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c16_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c17_ext, tls13RecordChaChaArm64Cert.aux.c17_fns,
      tls13RecordChaChaArm64Cert.aux.c17_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c17_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c18_ext, tls13RecordChaChaArm64Cert.aux.c18_fns,
      tls13RecordChaChaArm64Cert.aux.c18_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c18_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c19_ext, tls13RecordChaChaArm64Cert.aux.c19_fns,
      tls13RecordChaChaArm64Cert.aux.c19_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c19_compiled⟩
  , ⟨tls13RecordChaChaArm64Cert.aux.c20_ext, tls13RecordChaChaArm64Cert.aux.c20_fns,
      tls13RecordChaChaArm64Cert.aux.c20_hints, 4096,
      tls13RecordChaChaArm64Cert.aux.c20_compiled⟩ ]

private noncomputable def ccDs0 : _root_.Program := chunksCode ccCs0
private noncomputable def ccDs1 : _root_.Program := chunksCode ccCs1
private noncomputable def ccDs2 : _root_.Program := chunksCode ccCs2
private noncomputable def ccDs3 : _root_.Program := chunksCode ccCs3

private theorem tls13RecordChaChaArm64Chunks_eq :
    tls13RecordChaChaArm64Cert.chunks = ccCs0 ++ (ccCs1 ++ (ccCs2 ++ ccCs3)) := rfl

private theorem tls13RecordChaChaArm64Code_eq_flatten :
    tls13RecordChaChaArm64Cert.code = [ccDs0, ccDs1, ccDs2, ccDs3].flatten := by
  change chunksCode tls13RecordChaChaArm64Cert.chunks =
    ccDs0 ++ (ccDs1 ++ (ccDs2 ++ (ccDs3 ++ [])))
  rw [tls13RecordChaChaArm64Chunks_eq, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    SegChunks.chunksCode_append]
  simp only [ccDs0, ccDs1, ccDs2, ccDs3, List.append_nil]

private theorem tls13RecordChaChaArm64Code_unique : ∀ (i j : Nat) (l : String),
    tls13RecordChaChaArm64Cert.code[i]? = some (.label l) →
    tls13RecordChaChaArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts tls13RecordChaChaArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    tls13RecordChaChaArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

arm64_meta_shard ccSk0 := ccDs0
arm64_meta_shard ccSk1 := ccDs1
arm64_meta_shard ccSk2 := ccDs2
arm64_meta_shard ccSk3 := ccDs3

arm64_img_meta tls13RecordChaChaArm64Meta := [ccSk0, ccSk1, ccSk2, ccSk3]
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]
  allowDup

arm64_encode_shard ccEnc0 := ccDs0 from tls13RecordChaChaArm64Meta at 0
arm64_encode_shard ccEnc1 := ccDs1 from tls13RecordChaChaArm64Meta at 1
arm64_encode_shard ccEnc2 := ccDs2 from tls13RecordChaChaArm64Meta at 2
arm64_encode_shard ccEnc3 := ccDs3 from tls13RecordChaChaArm64Meta at 3

arm64_img_lit tls13RecordChaChaArm64Img := tls13RecordChaChaArm64Meta
  with [ccEnc0, ccEnc1, ccEnc2, ccEnc3]
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]

arm64_walk_shard ccWk0 := ccDs0 on tls13RecordChaChaArm64Img using tls13RecordChaChaArm64Meta at 0
arm64_walk_shard ccWk1 := ccDs1 on tls13RecordChaChaArm64Img using tls13RecordChaChaArm64Meta at 1
arm64_walk_shard ccWk2 := ccDs2 on tls13RecordChaChaArm64Img using tls13RecordChaChaArm64Meta at 2
arm64_walk_shard ccWk3 := ccDs3 on tls13RecordChaChaArm64Img using tls13RecordChaChaArm64Meta at 3

arm64_chain_image tls13RecordChaChaArm64Img := tls13RecordChaChaArm64Cert.code
  from [ccDs0, ccDs1, ccDs2, ccDs3]
  with [ccWk0, ccWk1, ccWk2, ccWk3]
  unique tls13RecordChaChaArm64Code_unique
  proof tls13RecordChaChaArm64Code_eq_flatten

theorem tls13RecordChaChaArm64_abiClean :
    abiClean tls13RecordChaChaArm64Cert.code = true := by
  t_kernel_rfl

private theorem tls13RecordChaChaArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + tls13RecordChaChaArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf tls13RecordChaChaArm64Img.core base).prog = true :=
  fun _ _ => by rw [imageHostOf_prog]; t_kernel_rfl

private noncomputable def tls13RecordChaChaArm64RealRaw :
    Realization byteSem tls13RecordChaChaUnit :=
  realizeLinked tls13RecordChaChaUnit tls13RecordChaChaArm64Cert (by decide)
    tls13RecordChaChaArm64Img.image tls13RecordChaChaExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat tls13RecordChaChaArm64Img.core))
    (imageHostOf tls13RecordChaChaArm64Img.core) tls13RecordChaChaArm64Img.hosts
    tls13RecordChaChaArm64_abiClean tls13RecordChaChaArm64_noLitAddr

private theorem tls13RecordChaChaArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ tls13RecordChaChaExports →
      QbeCallSpec tls13RecordChaChaUnit fn abi dom post →
      tls13RecordChaChaArm64Img.image.Spec byteSem dom fn abi post :=
  tls13RecordChaChaArm64RealRaw.lift

/-- Closed host-free AArch64 realization of `tls13RecordChaChaUnit` (`0` hyps, `<= std3`). -/
@[native_realization] noncomputable def tls13RecordChaChaArm64Real :
    Realization byteSem tls13RecordChaChaUnit :=
  Realization.mk tls13RecordChaChaArm64Img.image tls13RecordChaChaExports
    tls13RecordChaChaArm64Real_lift

theorem tls13RecordSealChaCha20_arm64_sound (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) {ins : NativeInputs}
    (hdom : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros ins =
      true)
    {obs : NativeObs}
    (hrun : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros ins obs :=
  tls13RecordSeal_realized_sound .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real
    (by decide) seqNum contentLen ctype padZeros hdom hrun

theorem tls13RecordOpenChaCha20_arm64_sound (seqNum : UInt64) (recLen : Nat)
    {ins : NativeInputs}
    (hdom : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum recLen ins = true)
    {obs : NativeObs}
    (hrun : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum recLen) ins obs) :
    tls13RecordOpenPost .chacha20Poly1305Sha256 seqNum recLen ins obs :=
  tls13RecordOpen_realized_sound .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real
    (by decide) seqNum recLen hdom hrun

theorem tls13RecordChaCha20_arm64_roundtrip
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros : Nat}
    {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum
      (5 + (content.length + 1 + padZeros + 16)) #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum
        (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content :=
  realization_tls13Record_roundtrip .chacha20Poly1305Sha256
    tls13RecordChaChaArm64Real tls13RecordChaChaArm64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem tls13RecordChaCha20_arm64_tamper_reject
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros tagIdx : Nat}
    {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom .chacha20Poly1305Sha256 seqNum content.length ctype padZeros
      #[keyIv, content] = true)
    (hrunSeal : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_seal_chacha20"
      (tls13RecordSealAbi .chacha20Poly1305Sha256 seqNum content.length ctype padZeros)
      #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom .chacha20Poly1305Sha256 seqNum
      (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : tls13RecordChaChaArm64Real.image.Returns byteSem "tls13_record_open_chacha20"
      (tls13RecordOpenAbi .chacha20Poly1305Sha256 seqNum
        (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 :=
  realization_tls13Record_tamper_reject .chacha20Poly1305Sha256
    tls13RecordChaChaArm64Real tls13RecordChaChaArm64Real
    (by decide) (by decide) htag hmask hdomSeal hrunSeal hdomOpen hrunOpen

/-! ## 2. Zero-Relocation AArch64 ELF64 `.o` Check Across All 8 BSSL-M2 Units -/

private meta def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

private meta def checkZeroRelocArm64Elf (dir : System.FilePath) (stem : String)
    (u : QbeUnit) (expSyms : List String) : Lean.MetaM Unit := do
  let fns := u.mod.fns
  let globals := fns.map Fn.name
  let hints := fns.map (Fn.computeHints armTarget.toIsa armLegalTarget)
  let (code, _) ← match compileModule armTarget.toIsa armLegalTarget
      armTarget.frame.raBytes [] [] 0 fns hints with
    | .ok cb => pure cb
    | .error e => throwError "{stem}: Arm64 compileModule failed: {e}"
  let lmNoAlign ← match lowerDirectives globals code false true with
    | .ok m => pure m
    | .error e => throwError "{stem}: Arm64 ElfLower (loopAlign=false) failed: {e}"
  let lmAlign ← match lowerDirectives globals code true true with
    | .ok m => pure m
    | .error e => throwError "{stem}: Arm64 ElfLower (loopAlign=true) failed: {e}"
  if !lmNoAlign.relocs.isEmpty || !lmAlign.relocs.isEmpty then
    throwError "{stem}: expected 0 ELF relocs on closed AArch64 image"
  let ablob ← match assembleArm64 code {} with
    | .ok ab => pure ab
    | .error e => throwError "{stem}: assembleArm64 failed: {e}"
  if lmNoAlign.blob.bytes != ablob.bytes then
    throwError "{stem}: Arm64 ElfLower (loopAlign=false) byte parity mismatch"
  let elfObj ← match emitElf64 lmAlign (some expSyms) with
    | .ok bs => pure bs
    | .error e => throwError "{stem}: Arm64 emitElf64 failed: {e}"
  let objPath := dir / s!"{stem}.o"
  IO.FS.writeBinFile objPath elfObj
  let hdrOut ← IO.Process.output { cmd := "readelf", args := #["-hW", objPath.toString] }
  if hdrOut.exitCode != 0 || !hasSubstr hdrOut.stdout "AArch64" then
    throwError "{stem}: expected AArch64 ELF64 header:\n{hdrOut.stdout}\n{hdrOut.stderr}"
  let relOut ← IO.Process.output { cmd := "readelf", args := #["-rW", objPath.toString] }
  if relOut.exitCode != 0 || !hasSubstr relOut.stdout "no relocations" then
    throwError "{stem}: expected 0 ELF relocs in {stem}.o:\n{relOut.stdout}"
  let symOut ← IO.Process.output { cmd := "readelf", args := #["-sW", objPath.toString] }
  if symOut.exitCode != 0 || !hasSubstr symOut.stdout "FUNC    GLOBAL DEFAULT" ||
     !hasSubstr symOut.stdout "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected GLOBAL DEFAULT + GLOBAL HIDDEN symbols in {stem}.o"
  for sym in expSyms do
    if !hasSubstr symOut.stdout sym then
      throwError "{stem}: missing exported symbol '{sym}' in {stem}.o"

#eval show Lean.MetaM Unit from do
  IO.FS.withTempDir fun dir => do
    checkZeroRelocArm64Elf dir "bssl_cbs_cbb_arm64"
      LeanQbe.T.Examples.Crypto.CbsCbb.cbsCbbUnit
      LeanQbe.T.Examples.Crypto.CbsCbb.cbsCbbExports
    checkZeroRelocArm64Elf dir "bssl_sha384_arm64"
      LeanQbe.T.Examples.Crypto.Sha384.sha384Unit
      LeanQbe.T.Examples.Crypto.Sha384.sha384Exports
    checkZeroRelocArm64Elf dir "bssl_aes_gcm_arm64"
      LeanQbe.T.Examples.Crypto.AesGcm.aesGcmUnit
      LeanQbe.T.Examples.Crypto.AesGcm.aesGcmExports
    checkZeroRelocArm64Elf dir "bssl_tls13_ks256_arm64"
      tls13KeySched256Unit tls13KeySched256Exports
    checkZeroRelocArm64Elf dir "bssl_tls13_ks384_arm64"
      tls13KeySched384Unit tls13KeySched384Exports
    checkZeroRelocArm64Elf dir "bssl_tls13_rec_aes128_arm64"
      tls13RecordAesUnit tls13RecordAesExports
    checkZeroRelocArm64Elf dir "bssl_tls13_rec_aes256_arm64"
      tls13RecordAes256Unit tls13RecordAes256Exports
    checkZeroRelocArm64Elf dir "bssl_tls13_rec_chacha_arm64"
      tls13RecordChaChaUnit tls13RecordChaChaExports

/-! ## 3. `#assert_std3` Kernel Environment Guards (`<= std3`) -/

#assert_std3 tls13RecordChaChaArm64_abiClean
#assert_std3 tls13RecordChaChaArm64Real
#assert_std3 tls13RecordSealChaCha20_arm64_sound
#assert_std3 tls13RecordOpenChaCha20_arm64_sound
#assert_std3 tls13RecordChaCha20_arm64_roundtrip
#assert_std3 tls13RecordChaCha20_arm64_tamper_reject

end LeanQbeTest.T.BoringSslTls13Arm64Test
