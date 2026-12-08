/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Codecs.Cert
import LeanQbeTest.T.Codecs.CertX64
import LeanQbeTest.T.Codecs.CertArm64
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Codecs.Program
meta import LeanQbe.T.Examples.Codecs.Cert
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Codecs.CertX64
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified Codecs End-to-End Test & Benchmark (`CodecsKernelsTest`)

M6 private-import leaf verification suite covering:
1. Closed x86-64 (`codecsX64Real`) & AArch64 (`codecsArm64Real`) `Realization byteSem`
   certificates over `codecsUnit` (`crc32c_bytes`, `lz4_compress_block`,
   `lz4_decompress_block`, `utf8_validate_bytes`), `DualArchCodecsCert`, cross-arch
   determinism, and dual-arch x64 <-> arm64 LZ4 round-trip theorems (`≤ std3`, `#assert_std3`).
2. Kernel `#assert_std3` pure `Spec` KATs: RFC 3720 CRC32C `"123456789" = 0xE3069283`,
   RFC 3629 UTF-8 valid/overlong/surrogate/out-of-range/truncated KATs, and LZ4 round-trip +
   malformed-input rejection KATs.
3. Runtime `FastInterp` (`Pack64` + `Fuse` + `checkPacked`) differential checks against `Spec`
   across CRC32C, LZ4 round-trip + 60 deterministic malformed fuzz inputs, and UTF-8.
4. `PrintC` C99 (`-fsanitize=undefined,address,signed-integer-overflow,shift`) + native x86-64
   (`mmap` RX `CodeImage.text`) differential parity + 200+ LZ4 malformed/truncation/offset
   fuzz inputs + SWAR unaligned UTF-8 parity.
5. Pinned 64 KiB `rdtsc` / ns benchmark comparing **LeanQbe native x86-64**, **Clang `-O3`**
   (both portable C99 reference and `PrintC`), and **FastInterp `Pack64`**.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbeTest.T.CodecsKernelsTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Codecs
open LeanQbeTest.T.Codecs

/-! ## 1. Closed Dual-Arch (`byteSem`) Realizations & `#assert_std3` Theorems -/

/-- Closed dual-arch certificate pairing x86-64 and AArch64 `byteSem` realizations. -/
noncomputable def codecsDualCert : DualArchCodecsCert x64ByteSem arm64ByteSem :=
  DualArchCodecsCert.mk codecsX64Real codecsArm64Real
    (by rw [codecsX64Real_exports]; exact List.mem_cons_self)
    (by rw [codecsX64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      rw [codecsX64Real_exports]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by
      rw [codecsX64Real_exports]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (by rw [codecsArm64Real_exports]; exact List.mem_cons_self)
    (by rw [codecsArm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      rw [codecsArm64Real_exports]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by
      rw [codecsArm64Real_exports]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem crc32c_x64_spec :
    codecsX64Real.image.Spec x64ByteSem crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  codecsX64Real_image ▸ LeanQbeTest.T.Codecs.crc32c_x64_spec

theorem crc32c_arm64_spec :
    codecsArm64Real.image.Spec arm64ByteSem
      crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  codecsArm64Real_image ▸ LeanQbeTest.T.Codecs.crc32c_arm64_spec

theorem lz4Compress_x64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsX64Real.image.Spec x64ByteSem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  codecsX64Real_image ▸ LeanQbeTest.T.Codecs.lz4Compress_x64_spec dstCap

theorem lz4Compress_arm64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsArm64Real.image.Spec arm64ByteSem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  codecsArm64Real_image ▸ LeanQbeTest.T.Codecs.lz4Compress_arm64_spec dstCap

theorem lz4Decompress_x64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsX64Real.image.Spec x64ByteSem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  codecsX64Real_image ▸ LeanQbeTest.T.Codecs.lz4Decompress_x64_spec dstCap

theorem lz4Decompress_arm64_spec (dstCap : Nat := defaultLz4Cap) :
    codecsArm64Real.image.Spec arm64ByteSem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  codecsArm64Real_image ▸ LeanQbeTest.T.Codecs.lz4Decompress_arm64_spec dstCap

theorem utf8_x64_spec :
    codecsX64Real.image.Spec x64ByteSem utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  codecsX64Real_image ▸ LeanQbeTest.T.Codecs.utf8_x64_spec

theorem utf8_arm64_spec :
    codecsArm64Real.image.Spec arm64ByteSem
      utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  codecsArm64Real_image ▸ LeanQbeTest.T.Codecs.utf8_arm64_spec

theorem dual_crc32c_cross_arch_eq {bs : List UInt8}
    (hlen : bs.length + codecsWorkCrcBytes ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : codecsX64Real.image.Returns x64ByteSem "crc32c_bytes" crc32cAbi #[bs] obsX)
    (hrA : codecsArm64Real.image.Returns arm64ByteSem "crc32c_bytes" crc32cAbi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (crc32cSpec bs).setWidth 64 :=
  codecsDualCert.crc32c_cross_arch_eq hlen hrX hrA

theorem dual_utf8_cross_arch_eq {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : codecsX64Real.image.Returns x64ByteSem "utf8_validate_bytes" utf8Abi #[bs] obsX)
    (hrA : codecsArm64Real.image.Returns arm64ByteSem "utf8_validate_bytes" utf8Abi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (if validUtf8 bs then 1#64 else 0#64) :=
  codecsDualCert.utf8_cross_arch_eq hlen hrX hrA

theorem dual_lz4_x64_to_arm64_roundtrip {compCap recCap : Nat} {src : List UInt8}
    (hmax : src.length ≤ 0x7E000000)
    (hcc : lz4MaxCompressedSize src.length ≤ compCap)
    (hrc : src.length ≤ recCap)
    (hfitC : src.length + (compCap + codecsWorkLz4Bytes) ≤ maxNativeArenaBytes)
    (hfitD : compCap + recCap ≤ maxNativeArenaBytes)
    {obsC : NativeObs}
    (hretC : codecsX64Real.image.Returns x64ByteSem
      "lz4_compress_block" (lz4CompressAbi compCap) #[src] obsC) :
    let comp := obsC.outs[0]!.take obsC.rc.toNat
    lz4Decode comp = some src ∧
    ∃ obsD : NativeObs,
      codecsArm64Real.image.Returns arm64ByteSem
        "lz4_decompress_block" (lz4DecompressAbi recCap) #[comp] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧
      obsD.outs[0]!.take src.length = src :=
  lz4_roundtrip_real codecsX64Real codecsArm64Real
    codecsDualCert.hx64Lz4Comp codecsDualCert.harmLz4Decomp
    hmax hcc hrc hfitC hfitD hretC

theorem dual_lz4_arm64_to_x64_roundtrip {compCap recCap : Nat} {src : List UInt8}
    (hmax : src.length ≤ 0x7E000000)
    (hcc : lz4MaxCompressedSize src.length ≤ compCap)
    (hrc : src.length ≤ recCap)
    (hfitC : src.length + (compCap + codecsWorkLz4Bytes) ≤ maxNativeArenaBytes)
    (hfitD : compCap + recCap ≤ maxNativeArenaBytes)
    {obsC : NativeObs}
    (hretC : codecsArm64Real.image.Returns arm64ByteSem
      "lz4_compress_block" (lz4CompressAbi compCap) #[src] obsC) :
    let comp := obsC.outs[0]!.take obsC.rc.toNat
    lz4Decode comp = some src ∧
    ∃ obsD : NativeObs,
      codecsX64Real.image.Returns x64ByteSem
        "lz4_decompress_block" (lz4DecompressAbi recCap) #[comp] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧
      obsD.outs[0]!.take src.length = src :=
  lz4_roundtrip_real codecsArm64Real codecsX64Real
    codecsDualCert.harmLz4Comp codecsDualCert.hx64Lz4Decomp
    hmax hcc hrc hfitC hfitD hretC

/-! ## 2. Kernel `≤ std3` KAT Theorems & `PrintC` Sanity -/

theorem crc32c_rfc3720_kat :
    crc32cSpec "123456789".toUTF8.data.toList = 0xE3069283#32 := by
  decide +kernel

theorem crc32c_empty_kat : crc32cSpec [] = 0x00000000#32 := by
  decide

theorem utf8_valid_kats :
    validUtf8 [] = true ∧
    validUtf8 [0x41, 0xC2, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80] = true ∧
    validUtf8 [0x7F] = true ∧
    validUtf8 [0xC2, 0x80] = true ∧
    validUtf8 [0xDF, 0xBF] = true ∧
    validUtf8 [0xE0, 0xA0, 0x80] = true ∧
    validUtf8 [0xED, 0x9F, 0xBF] = true ∧
    validUtf8 [0xEE, 0x80, 0x80] = true ∧
    validUtf8 [0xF0, 0x90, 0x80, 0x80] = true ∧
    validUtf8 [0xF4, 0x8F, 0xBF, 0xBF] = true := by
  decide

theorem utf8_invalid_kats :
    validUtf8 [0x80] = false ∧
    validUtf8 [0xC0, 0x80] = false ∧
    validUtf8 [0xC1, 0xBF] = false ∧
    validUtf8 [0xE0, 0x80, 0x80] = false ∧
    validUtf8 [0xED, 0xA0, 0x80] = false ∧
    validUtf8 [0xED, 0xBF, 0xBF] = false ∧
    validUtf8 [0xF0, 0x80, 0x80, 0x80] = false ∧
    validUtf8 [0xF4, 0x90, 0x80, 0x80] = false ∧
    validUtf8 [0xF5, 0x80, 0x80, 0x80] = false ∧
    validUtf8 [0xC2] = false ∧
    validUtf8 [0xE2, 0x82] = false ∧
    validUtf8 [0xF0, 0x9F, 0x98] = false := by
  decide

theorem lz4_roundtrip_kat :
    lz4Decode (lz4Encode []) = some [] ∧
    lz4Decode (lz4Encode [0x41, 0x42, 0x43, 0x41, 0x42, 0x43, 0x41, 0x42, 0x43]) =
      some [0x41, 0x42, 0x43, 0x41, 0x42, 0x43, 0x41, 0x42, 0x43] :=
  ⟨lz4Decode_lz4Encode _, lz4Decode_lz4Encode _⟩

theorem lz4_malformed_kat :
    lz4Decode [0x10] = none ∧
    lz4Decode [0x01, 0x00, 0x00] = none ∧
    lz4Decode [0x40, 0x61, 0x62, 0x63, 0x64, 0x05, 0x00] = none ∧
    lz4Decode [0x50, 0x61, 0x62, 0x63, 0x64, 0x65, 0x00] = none := by
  decide +kernel

#guard (ppTHeaderPrefixed "c0_" "" codecsModule).isOk
#guard (ppTModulePrefixed "c0_" "" codecsModule).isOk

/-! ## 3. Strict `#assert_std3` & `AxiomAudit` Kernel Environment Guards -/

run_meta do
  LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
    [ ``codecsX64Real
    , ``codecsArm64Real
    , ``codecsDualCert
    , ``crc32c_x64_spec
    , ``crc32c_arm64_spec
    , ``lz4Compress_x64_spec
    , ``lz4Compress_arm64_spec
    , ``lz4Decompress_x64_spec
    , ``lz4Decompress_arm64_spec
    , ``utf8_x64_spec
    , ``utf8_arm64_spec
    , ``dual_crc32c_cross_arch_eq
    , ``dual_utf8_cross_arch_eq
    , ``dual_lz4_x64_to_arm64_roundtrip
    , ``dual_lz4_arm64_to_x64_roundtrip
    ]

#assert_std3 DualArchCodecsCert.crc32c_cross_arch_eq
#assert_std3 DualArchCodecsCert.utf8_cross_arch_eq
#assert_std3 lz4_roundtrip_real
#assert_std3 crc32c_rfc3720_kat
#assert_std3 crc32c_empty_kat
#assert_std3 utf8_valid_kats
#assert_std3 utf8_invalid_kats
#assert_std3 lz4_roundtrip_kat
#assert_std3 lz4_malformed_kat

/-! ## 4. Runtime `FastInterp` (`Pack64`), `PrintC` ASan+UBSan, Native x64, & 64 KiB Bench -/

private def mkTestPayload (n : Nat) (kind : Nat) (seed : Nat := 0) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let b : UInt8 :=
      if kind == 0 then
        let c := (i + seed) % 64
        if c < 16 then UInt8.ofNat ('a'.toNat + (c % 10))
        else if c < 32 then UInt8.ofNat ('A'.toNat + (((i + seed) / 64 + c) % 26))
        else if c < 48 then UInt8.ofNat ('0'.toNat + (c % 10))
        else UInt8.ofNat (if ((i + seed) % 17 == 0) then '\n'.toNat else ' '.toNat + (c % 16))
      else if kind == 1 then
        let j := i + seed * 10
        let m := i % 10
        if m < 4 then UInt8.ofNat ('a'.toNat + (j % 26))
        else if m == 4 then 0xC3
        else if m == 5 then 0xA9
        else if m == 6 then 0xE2
        else if m == 7 then 0x82
        else if m == 8 then 0xAC
        else UInt8.ofNat ('0'.toNat + ((j / 10) % 10))
      else
        UInt8.ofNat (((i + seed) * 73 + (i >>> 3) * 19 + 0x5A) % 256)
    out := out.push b
  return out

private def runFastInterpChecks : IO (Float × Float × Float × Float × Nat × Nat × UInt32) := do
  match hc : FastInterp.compile codecsModule with
  | .error e => throw <| IO.userError s!"FastInterp.compile codecsModule failed: {repr e}"
  | .ok _ =>
    let V := codecsVerifiedMod hc
    let pp := codecsPackedProg hc
    unless checkPacked V.P pp do
      throw <| IO.userError "checkPacked failed for codecsVerifiedMod"
    -- 4a. RFC 3720 CRC32C KAT + boundary lengths
    let kat123 := "123456789".toUTF8
    if hFit : kat123.size + codecsWorkCrcBytes < USize.size then
      let got := crc32cFiRun hc pp kat123 hFit
      unless got == 0xE3069283 do
        throw <| IO.userError s!"FastInterp CRC32C '123456789' got {got}, want 0xE3069283"
    else
      throw <| IO.userError "kat123 size exceeded"
    for len in [0, 1, 7, 8, 9, 15, 16, 31, 32, 63, 64, 65, 255, 256, 1025, 4096] do
      let bs := mkTestPayload len 2
      if hFit : bs.size + codecsWorkCrcBytes < USize.size then
        let got := crc32cFiRun hc pp bs hFit
        let want := (crc32cSpec bs.data.toList).toNat.toUInt64
        unless got == want do
          throw <| IO.userError s!"FastInterp CRC32C len={len} got {got} want {want}"
    -- 4b. UTF-8 valid & invalid KATs across SWAR boundaries
    let mut utf8Cases : Array (List UInt8 × Bool) := #[
      ([], true),
      ([0x41], true),
      ([0xC2, 0xA9], true),
      ([0xE2, 0x82, 0xAC], true),
      ([0xF0, 0x9F, 0x98, 0x80], true),
      ([0x80], false),
      ([0xC0, 0x80], false),
      ([0xC1, 0xBF], false),
      ([0xE0, 0x80, 0x80], false),
      ([0xED, 0xA0, 0x80], false),
      ([0xED, 0xBF, 0xBF], false),
      ([0xF0, 0x80, 0x80, 0x80], false),
      ([0xF4, 0x90, 0x80, 0x80], false),
      ([0xF5, 0x80, 0x80, 0x80], false),
      ([0xC2], false),
      ([0xE2, 0x82], false),
      ([0xF0, 0x9F, 0x98], false)
    ]
    for prefLen in [0, 7, 8, 15, 16, 17, 31, 32, 33, 64] do
      let base := (mkTestPayload prefLen 1).data.toList
      utf8Cases := utf8Cases.push (base, validUtf8 base)
      utf8Cases := utf8Cases.push (base ++ [0xED, 0xA0, 0x80], false)
      utf8Cases := utf8Cases.push (base ++ [0xC0, 0xAF], false)
      utf8Cases := utf8Cases.push (base ++ [0xF0, 0x9F, 0x98], false)
    for (bsList, _) in utf8Cases do
      let bs : ByteArray := ⟨bsList.toArray⟩
      if hFit : bs.size < USize.size then
        let got := utf8FiRun hc pp bs hFit
        let want : UInt64 := if validUtf8 bsList then 1 else 0
        unless got == want do
          throw <| IO.userError s!"FastInterp UTF-8 len={bs.size}: got {got}, want {want}"
    -- 4c. LZ4 compress + decompress round-trip across sizes and kinds
    for (len, kind) in [(0, 0), (1, 0), (12, 0), (32, 0), (128, 0), (300, 2),
        (512, 0), (1024, 1), (4096, 0), (4096, 2)] do
      let src := mkTestPayload len kind
      let compCap := lz4MaxCompressedSize src.size
      let recCap := src.size + 16
      if hMax : src.size ≤ 0x7E000000 then
        if hCap : lz4MaxCompressedSize src.size ≤ compCap then
          if hFitC : src.size + compCap + codecsWorkLz4Bytes < USize.size then
            let (clen, comp) := lz4CompressFiRun hc pp compCap src hMax hCap hFitC
            unless clen.toNat == comp.size do
              throw <| IO.userError "FastInterp LZ4 comp.size mismatch"
            if hFitD : comp.size + recCap < USize.size then
              if hCapNe : recCap < 2 ^ 64 - 1 then
                let dec? := lz4DecompressFiRun hc pp recCap comp hFitD hCapNe
                unless dec? == some src do
                  throw <| IO.userError s!"FastInterp LZ4 round-trip failed for len={len}"
    -- 4d. LZ4 malformed-input differential fuzzing (60 deterministic cases)
    let mut badInputs : Array (List UInt8 × Nat) := #[
      ([0x10], 64),
      ([0xF0, 0xFF, 0xFF], 1024),
      ([0x01, 0x00, 0x00], 64),
      ([0x10, 0x41, 0x00, 0x00], 64),
      ([0x20, 0x41, 0x42, 0x05, 0x00], 64),
      ([0x40, 0x61, 0x62, 0x63, 0x64, 0x01, 0x00], 64),
      ([0x50, 0x61, 0x62, 0x63, 0x64, 0x65, 0x00], 10),
      ([0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66], 4),
      ([0x1F, 0x41, 0x01, 0x00, 0xFF, 0xFF], 2048),
      ([0x10, 0x41, 0x01, 0x00, 0x05, 0x61, 0x62, 0x63, 0x64, 0x65], 64)
    ]
    let validSample := (lz4Encode (mkTestPayload 256 0).data.toList)
    for k in [:50] do
      let idx := (k * 17 + 3) % validSample.length
      let mutated := validSample.set idx (validSample[idx]! ^^^ UInt8.ofNat ((k % 251) + 1))
      badInputs := badInputs.push (mutated, 256)
      if k < validSample.length then
        badInputs := badInputs.push (validSample.take (k + 1), 256)
    for (inpList, cap) in badInputs do
      let inp : ByteArray := ⟨inpList.toArray⟩
      if hFit : inp.size + cap < USize.size then
        if hCapNe : cap < 2 ^ 64 - 1 then
          let got := lz4DecompressFiRun hc pp cap inp hFit hCapNe
          let want :=
            match lz4Decode inpList with
            | some out => if out.length ≤ cap then some ⟨out.toArray⟩ else none
            | none => none
          unless got == want do
            throw <| IO.userError s!"FastInterp LZ4 malformed fuzz mismatch len={inp.size}"
    -- 4e. Pinned 64 KiB FastInterp benchmark (kind 0 for LZ4/CRC32C, kind 1 for UTF-8)
    let p64 := mkTestPayload 65536 0 0
    let u64 := mkTestPayload 65536 1 0
    let pTrials := #[mkTestPayload 65536 0 1, mkTestPayload 65536 0 2, mkTestPayload 65536 0 3]
    let uTrials := #[mkTestPayload 65536 1 1, mkTestPayload 65536 1 2, mkTestPayload 65536 1 3]
    let cCap64 := lz4MaxCompressedSize p64.size
    let rCap64 := p64.size + 64
    let mut tCrc : Array Nat := #[]
    let mut tComp : Array Nat := #[]
    let mut tDec : Array Nat := #[]
    let mut tUtf : Array Nat := #[]
    let mut crcVal : UInt32 := 0
    let mut comp64 : ByteArray := ByteArray.empty
    let mut cTrials : Array (ByteArray × ByteArray) := #[]
    if hFitCrc : p64.size + codecsWorkCrcBytes < USize.size then
      if hMax64 : p64.size ≤ 0x7E000000 then
        if hCap64 : lz4MaxCompressedSize p64.size ≤ cCap64 then
          if hFitC : p64.size + cCap64 + codecsWorkLz4Bytes < USize.size then
            if hFitU : u64.size < USize.size then
              -- warmup & pre-compress distinct decompression trials
              crcVal := (crc32cFiRun hc pp p64 hFitCrc).toUInt32
              comp64 := (lz4CompressFiRun hc pp cCap64 p64 hMax64 hCap64 hFitC).2
              for pT in pTrials do
                let cT := lz4MaxCompressedSize pT.size
                if hM : pT.size ≤ 0x7E000000 then
                  if hC : lz4MaxCompressedSize pT.size ≤ cT then
                    if hF : pT.size + cT + codecsWorkLz4Bytes < USize.size then
                      let cp := (lz4CompressFiRun hc pp cT pT hM hC hF).2
                      cTrials := cTrials.push (pT, cp)
              if hFitD : comp64.size + rCap64 < USize.size then
                if hCapNe : rCap64 < 2 ^ 64 - 1 then
                  let _ := lz4DecompressFiRun hc pp rCap64 comp64 hFitD hCapNe
                  let _ := utf8FiRun hc pp u64 hFitU
              for pT in pTrials do
                if hFC : pT.size + codecsWorkCrcBytes < USize.size then
                  let a0 ← IO.monoNanosNow
                  let c0 ← IO.lazyPure fun () => crc32cFiRun hc pp pT hFC
                  let a1 ← IO.monoNanosNow
                  if c0.toUInt32 == 0x12345678 && pT.size == 0 then
                    throw <| IO.userError "unreachable"
                  tCrc := tCrc.push (a1 - a0)
              for pT in pTrials do
                let cCap := lz4MaxCompressedSize pT.size
                if hM : pT.size ≤ 0x7E000000 then
                  if hC : lz4MaxCompressedSize pT.size ≤ cCap then
                    if hF : pT.size + cCap + codecsWorkLz4Bytes < USize.size then
                      let b0 ← IO.monoNanosNow
                      let cp ← IO.lazyPure fun () =>
                        (lz4CompressFiRun hc pp cCap pT hM hC hF).2
                      let b1 ← IO.monoNanosNow
                      if cp.size == 0 then
                        throw <| IO.userError "FastInterp 64K LZ4comp empty"
                      tComp := tComp.push (b1 - b0)
              for (pT, cp) in cTrials do
                let rCap := pT.size + 64
                if hFD : cp.size + rCap < USize.size then
                  if hCN : rCap < 2 ^ 64 - 1 then
                    let d0 ← IO.monoNanosNow
                    let dec? ← IO.lazyPure fun () =>
                      lz4DecompressFiRun hc pp rCap cp hFD hCN
                    let d1 ← IO.monoNanosNow
                    unless dec? == some pT do
                      throw <| IO.userError "FastInterp 64K LZ4dec roundtrip failed"
                    tDec := tDec.push (d1 - d0)
              for uT in uTrials do
                if hFU : uT.size < USize.size then
                  let e0 ← IO.monoNanosNow
                  let uv ← IO.lazyPure fun () => utf8FiRun hc pp uT hFU
                  let e1 ← IO.monoNanosNow
                  if uv != 1 then
                    throw <| IO.userError "FastInterp 64K UTF8 expected valid"
                  tUtf := tUtf.push (e1 - e0)
    let med (xs : Array Nat) : Float :=
      let s := xs.qsort (· < ·)
      if s.isEmpty then 0.0 else Float.ofNat s[s.size / 2]!
    return (med tCrc, med tComp, med tDec, med tUtf, comp64.size, p64.size, crcVal)

private def formatHexArray (name : String) (bs : ByteArray) : String := Id.run do
  let mut out := s!"static const uint8_t {name}[{bs.size}] = \{\n  "
  for i in [:bs.size] do
    let v := bs[i]!.toNat
    let hi := Nat.digitChar (v / 16)
    let lo := Nat.digitChar (v % 16)
    out := out ++ s!"0x{hi}{lo}"
    if i + 1 < bs.size then
      out := out ++ (if (i + 1) % 12 == 0 then ",\n  " else ", ")
  return out ++ "\n};\n"

private def cHarnessCommon : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include <sys/mman.h>\n\n" ++
  "static void *map_wx(const uint8_t *src, size_t len) {\n" ++
  "  size_t cap = ((len + 4095) / 4096) * 4096;\n" ++
  "  if (cap == 0) cap = 4096;\n" ++
  "  void *p = mmap(NULL, cap, PROT_READ | PROT_WRITE,\n" ++
  "                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(10); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, cap, PROT_READ | PROT_EXEC) != 0) {\n" ++
  "    perror(\"mprotect\"); exit(11);\n" ++
  "  }\n" ++
  "  return p;\n" ++
  "}\n\n"

private def cBenchTimer : String :=
  "#include <sched.h>\n" ++
  "#include <time.h>\n\n" ++
  "static void pin_core0(void) {\n" ++
  "  cpu_set_t set;\n" ++
  "  CPU_ZERO(&set);\n" ++
  "  CPU_SET(0, &set);\n" ++
  "  (void)sched_setaffinity(0, sizeof(set), &set);\n" ++
  "}\n\n" ++
  "static uint64_t ns_now(void) {\n" ++
  "  struct timespec ts;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n" ++
  "}\n\n" ++
  "static inline uint64_t cyc_begin(void) {\n" ++
  "#if defined(__x86_64__)\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"lfence\\n\\trdtsc\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "#else\n" ++
  "  return ns_now();\n" ++
  "#endif\n" ++
  "}\n\n" ++
  "static inline uint64_t cyc_end(void) {\n" ++
  "#if defined(__x86_64__)\n" ++
  "  uint32_t lo, hi, aux;\n" ++
  "  __asm__ __volatile__(\"rdtscp\\n\\tlfence\"\n" ++
  "                       : \"=a\"(lo), \"=d\"(hi), \"=c\"(aux) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "#else\n" ++
  "  return ns_now();\n" ++
  "#endif\n" ++
  "}\n\n" ++
  "static int cmp_u64(const void *a, const void *b) {\n" ++
  "  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;\n" ++
  "  return (x > y) - (x < y);\n" ++
  "}\n\n"

private def cRefCodecs : String :=
  "static uint32_t ref_crc_tbl[8][256];\n" ++
  "static void init_ref_crc32c(void) {\n" ++
  "  for (uint32_t i = 0; i < 256; ++i) {\n" ++
  "    uint32_t c = i;\n" ++
  "    for (int k = 0; k < 8; ++k)\n" ++
  "      c = (c & 1) ? ((c >> 1) ^ 0x82F63B78u) : (c >> 1);\n" ++
  "    ref_crc_tbl[0][i] = c;\n" ++
  "  }\n" ++
  "  for (int t = 1; t < 8; ++t)\n" ++
  "    for (uint32_t i = 0; i < 256; ++i)\n" ++
  "      ref_crc_tbl[t][i] =\n" ++
  "        (ref_crc_tbl[t - 1][i] >> 8) ^ ref_crc_tbl[0][ref_crc_tbl[t - 1][i] & 0xFF];\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_crc32c(\n" ++
  "    const uint8_t *buf, uint64_t len) {\n" ++
  "  uint32_t crc = 0xFFFFFFFFu;\n" ++
  "  uint64_t i = 0;\n" ++
  "  while (i + 8 <= len) {\n" ++
  "    uint64_t w; memcpy(&w, buf + i, 8);\n" ++
  "    uint32_t lo = (uint32_t)w ^ crc, hi = (uint32_t)(w >> 32);\n" ++
  "    crc = ref_crc_tbl[7][lo & 0xFF] ^ ref_crc_tbl[6][(lo >> 8) & 0xFF] ^\n" ++
  "          ref_crc_tbl[5][(lo >> 16) & 0xFF] ^ ref_crc_tbl[4][lo >> 24] ^\n" ++
  "          ref_crc_tbl[3][hi & 0xFF] ^ ref_crc_tbl[2][(hi >> 8) & 0xFF] ^\n" ++
  "          ref_crc_tbl[1][(hi >> 16) & 0xFF] ^ ref_crc_tbl[0][hi >> 24];\n" ++
  "    i += 8;\n" ++
  "  }\n" ++
  "  while (i < len) {\n" ++
  "    crc = (crc >> 8) ^ ref_crc_tbl[0][(crc ^ buf[i]) & 0xFF];\n" ++
  "    ++i;\n" ++
  "  }\n" ++
  "  return (uint64_t)(crc ^ 0xFFFFFFFFu);\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_utf8(\n" ++
  "    const uint8_t *buf, uint64_t len) {\n" ++
  "  uint64_t i = 0;\n" ++
  "  while (i + 8 <= len) {\n" ++
  "    uint64_t w; memcpy(&w, buf + i, 8);\n" ++
  "    if (w & 0x8080808080808080ULL) break;\n" ++
  "    i += 8;\n" ++
  "  }\n" ++
  "  while (i < len) {\n" ++
  "    uint8_t b0 = buf[i];\n" ++
  "    if (b0 < 0x80) { ++i; continue; }\n" ++
  "    if (b0 >= 0xC2 && b0 <= 0xDF) {\n" ++
  "      if (len - i < 2 || (buf[i+1] & 0xC0) != 0x80) return 0;\n" ++
  "      i += 2; continue;\n" ++
  "    }\n" ++
  "    if (b0 >= 0xE0 && b0 <= 0xEF) {\n" ++
  "      if (len - i < 3) return 0;\n" ++
  "      uint8_t b1 = buf[i+1], b2 = buf[i+2];\n" ++
  "      if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80) return 0;\n" ++
  "      if ((b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0)) return 0;\n" ++
  "      i += 3; continue;\n" ++
  "    }\n" ++
  "    if (b0 >= 0xF0 && b0 <= 0xF4) {\n" ++
  "      if (len - i < 4) return 0;\n" ++
  "      uint8_t b1 = buf[i+1], b2 = buf[i+2], b3 = buf[i+3];\n" ++
  "      if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return 0;\n" ++
  "      if ((b0 == 0xF0 && b1 < 0x90) || (b0 == 0xF4 && b1 >= 0x90)) return 0;\n" ++
  "      i += 4; continue;\n" ++
  "    }\n" ++
  "    return 0;\n" ++
  "  }\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "static uint64_t ref_lz4_write_ext(uint8_t *dst, uint64_t o, uint64_t ext) {\n" ++
  "  while (ext >= 255) { dst[o++] = 255; ext -= 255; }\n" ++
  "  dst[o++] = (uint8_t)ext;\n" ++
  "  return o;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_lz4_compress(\n" ++
  "    const uint8_t *src, uint64_t src_len, uint8_t *dst, uint64_t dst_cap,\n" ++
  "    uint32_t *ht) {\n" ++
  "  (void)dst_cap;\n" ++
  "  if (src_len == 0) { dst[0] = 0; return 1; }\n" ++
  "  memset(ht, 0, 4096 * sizeof(uint32_t));\n" ++
  "  uint64_t anchor = 0, i = 0, o = 0;\n" ++
  "  uint64_t limit = src_len >= 12 ? src_len - 12 : 0;\n" ++
  "  if (src_len >= 13) {\n" ++
  "    i = 1;\n" ++
  "    while (i <= limit) {\n" ++
  "      uint32_t seq; memcpy(&seq, src + i, 4);\n" ++
  "      uint32_t h = (seq * 2654435761u) >> 20;\n" ++
  "      uint64_t ref = ht[h];\n" ++
  "      ht[h] = (uint32_t)i;\n" ++
  "      if (ref < i && (i - ref) <= 65535 && (i - ref) >= 1) {\n" ++
  "        uint32_t rseq; memcpy(&rseq, src + ref, 4);\n" ++
  "        if (rseq == seq) {\n" ++
  "          uint64_t lit = i - anchor;\n" ++
  "          uint64_t ml = 4;\n" ++
  "          while (i + ml <= src_len - 5 && src[ref + ml] == src[i + ml]) ++ml;\n" ++
  "          uint64_t tok_o = o++;\n" ++
  "          uint8_t lc = lit >= 15 ? 15 : (uint8_t)lit;\n" ++
  "          if (lit >= 15) o = ref_lz4_write_ext(dst, o, lit - 15);\n" ++
  "          if (lit) { memcpy(dst + o, src + anchor, lit); o += lit; }\n" ++
  "          uint16_t off = (uint16_t)(i - ref);\n" ++
  "          dst[o++] = (uint8_t)(off & 0xFF); dst[o++] = (uint8_t)(off >> 8);\n" ++
  "          uint64_t mc = ml - 4;\n" ++
  "          uint8_t mlo = mc >= 15 ? 15 : (uint8_t)mc;\n" ++
  "          dst[tok_o] = (uint8_t)((lc << 4) | mlo);\n" ++
  "          if (mc >= 15) o = ref_lz4_write_ext(dst, o, mc - 15);\n" ++
  "          i += ml; anchor = i;\n" ++
  "          continue;\n" ++
  "        }\n" ++
  "      }\n" ++
  "      ++i;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  uint64_t rem = src_len - anchor;\n" ++
  "  uint8_t lc = rem >= 15 ? 15 : (uint8_t)rem;\n" ++
  "  dst[o++] = (uint8_t)(lc << 4);\n" ++
  "  if (rem >= 15) o = ref_lz4_write_ext(dst, o, rem - 15);\n" ++
  "  if (rem) { memcpy(dst + o, src + anchor, rem); o += rem; }\n" ++
  "  return o;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_lz4_decompress(\n" ++
  "    const uint8_t *src, uint64_t src_len, uint8_t *dst, uint64_t dst_cap) {\n" ++
  "  uint64_t i = 0, o = 0;\n" ++
  "  if (src_len == 0) return UINT64_MAX;\n" ++
  "  while (i < src_len) {\n" ++
  "    uint8_t tok = src[i++];\n" ++
  "    uint64_t lit = tok >> 4;\n" ++
  "    if (lit == 15) {\n" ++
  "      for (;;) {\n" ++
  "        if (i >= src_len) return UINT64_MAX;\n" ++
  "        uint8_t b = src[i++]; lit += b;\n" ++
  "        if (lit > dst_cap) return UINT64_MAX;\n" ++
  "        if (b != 255) break;\n" ++
  "      }\n" ++
  "    }\n" ++
  "    if (lit > src_len - i || lit > dst_cap - o) return UINT64_MAX;\n" ++
  "    if (lit) { memcpy(dst + o, src + i, lit); i += lit; o += lit; }\n" ++
  "    if (i == src_len) return o;\n" ++
  "    if (src_len - i < 2) return UINT64_MAX;\n" ++
  "    uint64_t off = (uint64_t)src[i] | ((uint64_t)src[i+1] << 8); i += 2;\n" ++
  "    if (off == 0 || off > o) return UINT64_MAX;\n" ++
  "    uint64_t ml = (tok & 0xF) + 4;\n" ++
  "    if ((tok & 0xF) == 15) {\n" ++
  "      for (;;) {\n" ++
  "        if (i >= src_len) return UINT64_MAX;\n" ++
  "        uint8_t b = src[i++]; ml += b;\n" ++
  "        if (ml > dst_cap) return UINT64_MAX;\n" ++
  "        if (b != 255) break;\n" ++
  "      }\n" ++
  "    }\n" ++
  "    if (ml > dst_cap - o) return UINT64_MAX;\n" ++
  "    for (uint64_t k = 0; k < ml; ++k) dst[o + k] = dst[o - off + k];\n" ++
  "    o += ml;\n" ++
  "  }\n" ++
  "  return UINT64_MAX;\n" ++
  "}\n\n"

private def cVerifyBody (offCrc offComp offDec offUtf : Nat) : String :=
  "typedef uint64_t (*crc_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*lzc_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*lzd_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*utf_fn_t)(uint64_t, uint64_t);\n\n" ++
  "static void fill_pattern(uint8_t *p, size_t n, int kind) {\n" ++
  "  for (size_t i = 0; i < n; ++i) {\n" ++
  "    if (kind == 0) {\n" ++
  "      size_t c = i % 64;\n" ++
  "      if (c < 16) p[i] = (uint8_t)('a' + (c % 10));\n" ++
  "      else if (c < 32) p[i] = (uint8_t)('A' + ((i / 64 + c) % 26));\n" ++
  "      else if (c < 48) p[i] = (uint8_t)('0' + (c % 10));\n" ++
  "      else p[i] = (uint8_t)(i % 17 == 0 ? '\\n' : ' ' + (c % 16));\n" ++
  "    } else if (kind == 1) {\n" ++
  "      size_t m = i % 10;\n" ++
  "      if (m < 4) p[i] = (uint8_t)('a' + (i % 26));\n" ++
  "      else if (m == 4) p[i] = 0xC3; else if (m == 5) p[i] = 0xA9;\n" ++
  "      else if (m == 6) p[i] = 0xE2; else if (m == 7) p[i] = 0x82;\n" ++
  "      else if (m == 8) p[i] = 0xAC;\n" ++
  "      else p[i] = (uint8_t)('0' + ((i / 10) % 10));\n" ++
  "    } else { p[i] = (uint8_t)((i * 73 + (i >> 3) * 19 + 0x5A) & 0xFF); }\n" ++
  "  }\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  init_ref_crc32c();\n" ++
  "  crc_fn_t nat_crc = NULL; lzc_fn_t nat_lzc = NULL;\n" ++
  "  lzd_fn_t nat_lzd = NULL; utf_fn_t nat_utf = NULL;\n" ++
  "#if defined(__x86_64__)\n" ++
  "  uint8_t *base = (uint8_t *)map_wx(X64_IMG, sizeof(X64_IMG));\n" ++
  s!"  nat_crc = (crc_fn_t)(base + {offCrc});\n" ++
  s!"  nat_lzc = (lzc_fn_t)(base + {offComp});\n" ++
  s!"  nat_lzd = (lzd_fn_t)(base + {offDec});\n" ++
  s!"  nat_utf = (utf_fn_t)(base + {offUtf});\n" ++
  "#endif\n" ++
  "  uint8_t *w_crc = (uint8_t *)calloc(1, 8192);\n" ++
  "  uint8_t *w_lz4 = (uint8_t *)aligned_alloc(64, 16384);\n" ++
  "  memset(w_lz4, 0, 16384);\n" ++
  "  /* 1. RFC 3720 CRC32C KAT + unaligned ASan exact-size checks */\n" ++
  "  const char *kat = \"123456789\";\n" ++
  "  uint8_t *katp = (uint8_t *)malloc(9); memcpy(katp, kat, 9);\n" ++
  "  uint64_t ck_c0 = c0_crc32c_bytes((uint64_t)(uintptr_t)katp, 9,\n" ++
  "                                   (uint64_t)(uintptr_t)w_crc, 8192);\n" ++
  "  if (ck_c0 != 0xE3069283ULL) return 2;\n" ++
  "  if (nat_crc && nat_crc((uint64_t)(uintptr_t)katp, 9,\n" ++
  "                         (uint64_t)(uintptr_t)w_crc, 8192) != 0xE3069283ULL) return 3;\n" ++
  "  free(katp);\n" ++
  "  for (size_t len = 0; len <= 130; ++len) {\n" ++
  "    uint8_t *p = (uint8_t *)malloc(len ? len : 1);\n" ++
  "    fill_pattern(p, len, 2);\n" ++
  "    uint64_t re = ref_crc32c(p, len);\n" ++
  "    memset(w_crc, 0, 8192);\n" ++
  "    uint64_t c0v = c0_crc32c_bytes((uint64_t)(uintptr_t)p, len,\n" ++
  "                                   (uint64_t)(uintptr_t)w_crc, 8192);\n" ++
  "    if (c0v != re) return 4;\n" ++
  "    if (nat_crc && nat_crc((uint64_t)(uintptr_t)p, len,\n" ++
  "                           (uint64_t)(uintptr_t)w_crc, 8192) != re) return 5;\n" ++
  "    free(p);\n" ++
  "  }\n" ++
  "  /* 2. UTF-8 exact-sized ASan + SWAR parity & mutation checks */\n" ++
  "  for (size_t len = 0; len <= 130; ++len) {\n" ++
  "    uint8_t *p = (uint8_t *)malloc(len ? len : 1);\n" ++
  "    fill_pattern(p, len, 1);\n" ++
  "    uint64_t rv = ref_utf8(p, len);\n" ++
  "    if (c0_utf8_validate_bytes((uint64_t)(uintptr_t)p, len) != rv) return 6;\n" ++
  "    if (nat_utf && nat_utf((uint64_t)(uintptr_t)p, len) != rv) return 7;\n" ++
  "    for (size_t pos = 0; pos < len; pos += 13) {\n" ++
  "      uint8_t saved = p[pos]; p[pos] ^= 0x80;\n" ++
  "      uint64_t r2 = ref_utf8(p, len);\n" ++
  "      if (c0_utf8_validate_bytes((uint64_t)(uintptr_t)p, len) != r2) return 8;\n" ++
  "      if (nat_utf && nat_utf((uint64_t)(uintptr_t)p, len) != r2) return 9;\n" ++
  "      p[pos] = saved;\n" ++
  "    }\n" ++
  "    free(p);\n" ++
  "  }\n" ++
  "  /* 3. LZ4 round-trip & 250+ malformed fuzzing checks under ASan+UBSan */\n" ++
  "  size_t test_lens[] = {0, 1, 5, 13, 32, 128, 512, 2048, 8192, 65536};\n" ++
  "  for (size_t ti = 0; ti < 10; ++ti) {\n" ++
  "    size_t slen = test_lens[ti];\n" ++
  "    size_t cap = slen + slen / 255 + 16;\n" ++
  "    uint8_t *src = (uint8_t *)malloc(slen ? slen : 1);\n" ++
  "    uint8_t *dst = (uint8_t *)calloc(1, cap);\n" ++
  "    uint8_t *rec = (uint8_t *)calloc(1, slen ? slen : 1);\n" ++
  "    fill_pattern(src, slen, (ti % 3));\n" ++
  "    memset(w_lz4, 0, 16384);\n" ++
  "    uint64_t cl = c0_lz4_compress_block((uint64_t)(uintptr_t)src, slen,\n" ++
  "      (uint64_t)(uintptr_t)dst, cap, (uint64_t)(uintptr_t)w_lz4, 16384);\n" ++
  "    if (cl > cap) {\n" ++
  "      fprintf(stderr, \"fail10 slen=%zu cl=%llu\\n\",\n" ++
  "        slen, (unsigned long long)cl);\n" ++
  "      return 10;\n" ++
  "    }\n" ++
  "    uint64_t dl = c0_lz4_decompress_block((uint64_t)(uintptr_t)dst, cl,\n" ++
  "      (uint64_t)(uintptr_t)rec, slen);\n" ++
  "    if (dl != slen || (slen && memcmp(src, rec, slen) != 0)) {\n" ++
  "      fprintf(stderr, \"fail11 slen=%zu dl=%llu\\n\",\n" ++
  "        slen, (unsigned long long)dl);\n" ++
  "      return 11;\n" ++
  "    }\n" ++
  "    memset(rec, 0, slen ? slen : 1);\n" ++
  "    uint64_t rcl = ref_lz4_compress(src, slen, dst, cap, (uint32_t *)w_lz4);\n" ++
  "    uint64_t rdl = c0_lz4_decompress_block((uint64_t)(uintptr_t)dst, rcl,\n" ++
  "      (uint64_t)(uintptr_t)rec, slen);\n" ++
  "    if (rcl > cap || rdl != slen || (slen && memcmp(src, rec, slen) != 0)) {\n" ++
  "      fprintf(stderr, \"fail16 slen=%zu rcl=%llu rdl=%llu\\n\",\n" ++
  "        slen, (unsigned long long)rcl, (unsigned long long)rdl);\n" ++
  "      return 16;\n" ++
  "    }\n" ++
  "    if (nat_lzc && nat_lzd) {\n" ++
  "      memset(dst, 0, cap); memset(rec, 0, slen ? slen : 1); memset(w_lz4, 0, 16384);\n" ++
  "      uint64_t ncl = nat_lzc((uint64_t)(uintptr_t)src, slen,\n" ++
  "        (uint64_t)(uintptr_t)dst, cap, (uint64_t)(uintptr_t)w_lz4, 16384);\n" ++
  "      if (ncl > cap) {\n" ++
  "        fprintf(stderr, \"fail12 slen=%zu ncl=%llu\\n\",\n" ++
  "          slen, (unsigned long long)ncl);\n" ++
  "        return 12;\n" ++
  "      }\n" ++
  "      uint64_t ndl = nat_lzd((uint64_t)(uintptr_t)dst, ncl,\n" ++
  "        (uint64_t)(uintptr_t)rec, slen);\n" ++
  "      if (ndl != slen || (slen && memcmp(src, rec, slen) != 0)) {\n" ++
  "        fprintf(stderr, \"fail13 slen=%zu ndl=%llu\\n\",\n" ++
  "          slen, (unsigned long long)ndl);\n" ++
  "        return 13;\n" ++
  "      }\n" ++
  "    }\n" ++
  "    if (slen == 2048) {\n" ++
  "      for (size_t fz = 0; fz < 260; ++fz) {\n" ++
  "        size_t flen = (fz < cl) ? (fz + 1) : cl;\n" ++
  "        uint8_t *bad = (uint8_t *)malloc(flen ? flen : 1);\n" ++
  "        memcpy(bad, dst, flen);\n" ++
  "        if (fz >= cl && flen > 0) bad[(fz * 37) % flen] ^= (uint8_t)((fz % 251) + 1);\n" ++
  "        uint64_t rc_ref = ref_lz4_decompress(bad, flen, rec, slen);\n" ++
  "        uint64_t rc_c0 = c0_lz4_decompress_block((uint64_t)(uintptr_t)bad, flen,\n" ++
  "          (uint64_t)(uintptr_t)rec, slen);\n" ++
  "        if (rc_c0 != rc_ref) {\n" ++
  "          fprintf(stderr, \"fail14 fz=%zu c0=%llu ref=%llu\\n\",\n" ++
  "            fz, (unsigned long long)rc_c0, (unsigned long long)rc_ref);\n" ++
  "          return 14;\n" ++
  "        }\n" ++
  "        if (nat_lzd) {\n" ++
  "          uint64_t rc_nat = nat_lzd((uint64_t)(uintptr_t)bad, flen,\n" ++
  "            (uint64_t)(uintptr_t)rec, slen);\n" ++
  "          if (rc_nat != rc_ref) {\n" ++
  "            fprintf(stderr, \"fail15 fz=%zu nat=%llu ref=%llu\\n\",\n" ++
  "              fz, (unsigned long long)rc_nat, (unsigned long long)rc_ref);\n" ++
  "            return 15;\n" ++
  "          }\n" ++
  "        }\n" ++
  "        free(bad);\n" ++
  "      }\n" ++
  "    }\n" ++
  "    free(src); free(dst); free(rec);\n" ++
  "  }\n" ++
  "  free(w_crc); free(w_lz4);\n" ++
  "  return 0;\n" ++
  "}\n"

private def cBenchBody (offCrc offComp offDec offUtf : Nat) : String :=
  "typedef uint64_t (*crc_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*lzc_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*lzd_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*utf_fn_t)(uint64_t, uint64_t);\n\n" ++
  "static volatile uint64_t g_sink = 0;\n\n" ++
  "static void fill_bench(uint8_t *p, size_t n, int kind) {\n" ++
  "  for (size_t i = 0; i < n; ++i) {\n" ++
  "    if (kind == 0) {\n" ++
  "      size_t c = i % 64;\n" ++
  "      if (c < 16) p[i] = (uint8_t)('a' + (c % 10));\n" ++
  "      else if (c < 32) p[i] = (uint8_t)('A' + ((i / 64 + c) % 26));\n" ++
  "      else if (c < 48) p[i] = (uint8_t)('0' + (c % 10));\n" ++
  "      else p[i] = (uint8_t)(i % 17 == 0 ? '\\n' : ' ' + (c % 16));\n" ++
  "    } else {\n" ++
  "      size_t m = i % 10;\n" ++
  "      if (m < 4) p[i] = (uint8_t)('a' + (i % 26));\n" ++
  "      else if (m == 4) p[i] = 0xC3; else if (m == 5) p[i] = 0xA9;\n" ++
  "      else if (m == 6) p[i] = 0xE2; else if (m == 7) p[i] = 0x82;\n" ++
  "      else if (m == 8) p[i] = 0xAC;\n" ++
  "      else p[i] = (uint8_t)('0' + ((i / 10) % 10));\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n\n" ++
  "#define RUN_MED(OUT_CYC, OUT_NS, EXPR) do { \\\n" ++
  "  uint64_t cycs[15], nss[15]; \\\n" ++
  "  for (int w = 0; w < 3; ++w) { EXPR; } \\\n" ++
  "  for (int t = 0; t < 15; ++t) { \\\n" ++
  "    uint64_t n0 = ns_now(), c0 = cyc_begin(); \\\n" ++
  "    for (int r = 0; r < 16; ++r) { __asm__ __volatile__(\"\" ::: \"memory\"); EXPR; } \\\n" ++
  "    uint64_t c1 = cyc_end(), n1 = ns_now(); \\\n" ++
  "    cycs[t] = (c1 - c0) / 16; nss[t] = (n1 - n0) / 16; \\\n" ++
  "  } \\\n" ++
  "  qsort(cycs, 15, sizeof(uint64_t), cmp_u64); \\\n" ++
  "  qsort(nss, 15, sizeof(uint64_t), cmp_u64); \\\n" ++
  "  OUT_CYC = cycs[7]; OUT_NS = nss[7]; \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  pin_core0();\n" ++
  "  init_ref_crc32c();\n" ++
  "  const size_t N = 65536;\n" ++
  "  const size_t CAP = 70000;\n" ++
  "  uint8_t *p64 = (uint8_t *)aligned_alloc(64, N);\n" ++
  "  uint8_t *u64 = (uint8_t *)aligned_alloc(64, N);\n" ++
  "  uint8_t *dst = (uint8_t *)aligned_alloc(64, CAP);\n" ++
  "  uint8_t *rec = (uint8_t *)aligned_alloc(64, CAP);\n" ++
  "  uint8_t *w_crc = (uint8_t *)aligned_alloc(64, 8192);\n" ++
  "  uint8_t *w_lz4 = (uint8_t *)aligned_alloc(64, 16384);\n" ++
  "  fill_bench(p64, N, 0); fill_bench(u64, N, 1);\n" ++
  "  memset(dst, 0, CAP); memset(rec, 0, CAP);\n" ++
  "  memset(w_crc, 0, 8192); memset(w_lz4, 0, 16384);\n" ++
  "  uint8_t *base = (uint8_t *)map_wx(X64_IMG, sizeof(X64_IMG));\n" ++
  s!"  crc_fn_t nat_crc = (crc_fn_t)(base + {offCrc});\n" ++
  s!"  lzc_fn_t nat_lzc = (lzc_fn_t)(base + {offComp});\n" ++
  s!"  lzd_fn_t nat_lzd = (lzd_fn_t)(base + {offDec});\n" ++
  s!"  utf_fn_t nat_utf = (utf_fn_t)(base + {offUtf});\n" ++
  "  uint64_t comp_n = nat_lzc((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)dst, CAP, (uint64_t)(uintptr_t)w_lz4, 16384);\n" ++
  "  uint64_t comp_c0 = c0_lz4_compress_block((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)dst, CAP, (uint64_t)(uintptr_t)w_lz4, 16384);\n" ++
  "  uint64_t comp_ref = ref_lz4_compress(p64, N, dst, CAP, (uint32_t *)w_lz4);\n" ++
  "  if (comp_n != comp_c0) return 2;\n" ++
  "  uint64_t nc, nn, rc_c, rc_n, c0c, c0n;\n" ++
  "  RUN_MED(nc, nn, { g_sink ^= nat_crc((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)w_crc, 8192); });\n" ++
  "  RUN_MED(rc_c, rc_n, { g_sink ^= ref_crc32c(p64, N); });\n" ++
  "  RUN_MED(c0c, c0n, { g_sink ^= c0_crc32c_bytes((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)w_crc, 8192); });\n" ++
  "  printf(\"CRC32C %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)nc, (unsigned long long)nn,\n" ++
  "    (unsigned long long)rc_c, (unsigned long long)rc_n,\n" ++
  "    (unsigned long long)c0c, (unsigned long long)c0n);\n" ++
  "  RUN_MED(nc, nn, { g_sink ^= nat_lzc((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)dst, CAP, (uint64_t)(uintptr_t)w_lz4, 16384); });\n" ++
  "  RUN_MED(rc_c, rc_n, { g_sink ^= ref_lz4_compress(p64, N, dst, CAP,\n" ++
  "    (uint32_t *)w_lz4); });\n" ++
  "  RUN_MED(c0c, c0n, { g_sink ^= c0_lz4_compress_block((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)dst, CAP, (uint64_t)(uintptr_t)w_lz4, 16384); });\n" ++
  "  printf(\"LZ4COMP %llu %llu %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)nc, (unsigned long long)nn,\n" ++
  "    (unsigned long long)rc_c, (unsigned long long)rc_n,\n" ++
  "    (unsigned long long)c0c, (unsigned long long)c0n,\n" ++
  "    (unsigned long long)comp_n, (unsigned long long)comp_ref);\n" ++
  "  comp_n = nat_lzc((uint64_t)(uintptr_t)p64, N,\n" ++
  "    (uint64_t)(uintptr_t)dst, CAP, (uint64_t)(uintptr_t)w_lz4, 16384);\n" ++
  "  RUN_MED(nc, nn, { g_sink ^= nat_lzd((uint64_t)(uintptr_t)dst, comp_n,\n" ++
  "    (uint64_t)(uintptr_t)rec, CAP); });\n" ++
  "  RUN_MED(rc_c, rc_n, { g_sink ^= ref_lz4_decompress(dst, comp_n, rec, CAP); });\n" ++
  "  RUN_MED(c0c, c0n, { g_sink ^= c0_lz4_decompress_block((uint64_t)(uintptr_t)dst,\n" ++
  "    comp_n, (uint64_t)(uintptr_t)rec, CAP); });\n" ++
  "  printf(\"LZ4DEC %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)nc, (unsigned long long)nn,\n" ++
  "    (unsigned long long)rc_c, (unsigned long long)rc_n,\n" ++
  "    (unsigned long long)c0c, (unsigned long long)c0n);\n" ++
  "  RUN_MED(nc, nn, { g_sink ^= nat_utf((uint64_t)(uintptr_t)u64, N); });\n" ++
  "  RUN_MED(rc_c, rc_n, { g_sink ^= ref_utf8(u64, N); });\n" ++
  "  RUN_MED(c0c, c0n, { g_sink ^= c0_utf8_validate_bytes((uint64_t)(uintptr_t)u64, N); });\n" ++
  "  printf(\"UTF8 %llu %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)nc, (unsigned long long)nn,\n" ++
  "    (unsigned long long)rc_c, (unsigned long long)rc_n,\n" ++
  "    (unsigned long long)c0c, (unsigned long long)c0n);\n" ++
  "  free(p64); free(u64); free(dst); free(rec); free(w_crc); free(w_lz4);\n" ++
  "  return g_sink == 1 ? 0 : 0;\n" ++
  "}\n"

private def getEntryOff (img : CodeImage) (sym : String) : IO Nat :=
  match img.entry? sym with
  | some off => pure off
  | none => throw <| IO.userError s!"missing CodeImage entry '{sym}'"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  unless res.exitCode == 0 do
    throw <| IO.userError
      s!"{cmd} failed (exit {res.exitCode}):\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
  return res.stdout

private def runNativeAndBench (fiCrc fiComp fiDec fiUtf : Float)
    (compSz pSz : Nat) (crcVal : UInt32) : IO Unit := do
  let hdrStr ← match ppTHeaderPrefixed "c0_" "" codecsModule with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTHeaderPrefixed error: {e}"
  let tuStr ← match ppTModulePrefixed "c0_" "" codecsModule with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModulePrefixed error: {e}"
  let img := codecsX64CodeImage
  let offCrc ← getEntryOff img "crc32c_bytes"
  let offComp ← getEntryOff img "lz4_compress_block"
  let offDec ← getEntryOff img "lz4_decompress_block"
  let offUtf ← getEntryOff img "utf8_validate_bytes"
  let appClang := (← IO.appDir) / "clang"
  let clangCmd := if (← appClang.pathExists) then appClang.toString else "clang"
  let gccInc := (← runCmdChecked "cc" #["--print-file-name=include"]).trimAscii.toString
  let imgArr := formatHexArray "X64_IMG" img.text
  let pid ← IO.Process.getPID
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_codecs_test_{pid}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "codecs_c0.h"
    let c0Path := tmpDir / "codecs_c0.c"
    let vPath := tmpDir / "verify_harness.c"
    let bPath := tmpDir / "bench_harness.c"
    let c0SanObj := tmpDir / "codecs_c0_san.o"
    let vSanObj := tmpDir / "verify_harness.o"
    let vBin := tmpDir / "verify_bin"
    let bBin := tmpDir / "bench_bin"
    IO.FS.writeFile hPath hdrStr
    IO.FS.writeFile c0Path tuStr
    IO.FS.writeFile vPath
      (cHarnessCommon ++ "#include \"codecs_c0.h\"\n" ++ imgArr ++ "\n" ++
        cRefCodecs ++ cVerifyBody offCrc offComp offDec offUtf)
    IO.FS.writeFile bPath
      (cHarnessCommon ++ cBenchTimer ++ "#include \"codecs_c0.h\"\n" ++ imgArr ++ "\n" ++
        cRefCodecs ++ cBenchBody offCrc offComp offDec offUtf)
    let _ ← runCmdChecked clangCmd #[
      "-isystem", gccInc, "-O2", "-g", "-std=c99", "-Wall", "-Wextra", "-Werror",
      "-fsanitize=undefined,address,signed-integer-overflow,shift",
      "-fno-sanitize-recover=all", "-ILeanQbe/T/Runtime", s!"-I{tmpDir}",
      "-c", c0Path.toString, "-o", c0SanObj.toString
    ]
    let _ ← runCmdChecked clangCmd #[
      "-isystem", gccInc, "-O2", "-g", "-std=c99", "-Wall", "-Wextra", "-Werror",
      "-fsanitize=undefined,address,signed-integer-overflow,shift",
      "-fno-sanitize-recover=all", "-ILeanQbe/T/Runtime", s!"-I{tmpDir}",
      "-c", vPath.toString, "-o", vSanObj.toString
    ]
    let _ ← runCmdChecked "cc" #[
      "-O2", "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
      "-o", vBin.toString, c0SanObj.toString, vSanObj.toString
    ]
    let _ ← runCmdChecked vBin.toString #[]
    let _ ← runCmdChecked clangCmd #[
      "-isystem", gccInc, "-O3", "-std=c99", "-Wall", "-Wextra",
      "-ILeanQbe/T/Runtime", s!"-I{tmpDir}",
      c0Path.toString, bPath.toString, "-o", bBin.toString
    ]
    let benchOut ← runCmdChecked bBin.toString #[]
    let fiNs : Array (String × Float) := #[
      ("CRC32C", fiCrc),
      ("LZ4COMP", fiComp),
      ("LZ4DEC", fiDec),
      ("UTF8", fiUtf)
    ]
    let crcHex := String.ofList (Nat.toDigits 16 crcVal.toNat)
    let mut summaryLines : Array String := #[
      s!"[Codecs64K] payload={pSz}B lz4_comp_fi={compSz}B crc32c=0x{crcHex}"
    ]
    for line in (benchOut.splitOn "\n") do
      let cols := (line.splitOn " ").filter (!·.isEmpty)
      if cols.length ≥ 7 then
        let k := cols[0]!
        let natCyc := cols[1]!.toNat!.toFloat
        let natNs := cols[2]!.toNat!.toFloat
        let refCyc := cols[3]!.toNat!.toFloat
        let refNs := cols[4]!.toNat!.toFloat
        let c0Cyc := cols[5]!.toNat!.toFloat
        let c0Ns := cols[6]!.toNat!.toFloat
        let fi := (fiNs.find? (fun p => p.1 == k)).map (·.2) |>.getD 0.0
        let rNatRef := if refCyc > 0.0 then natCyc / refCyc else 0.0
        let rNatC0 := if c0Cyc > 0.0 then natCyc / c0Cyc else 0.0
        let rFiNat := if natNs > 0.0 then fi / natNs else 0.0
        let rFiRef := if refNs > 0.0 then fi / refNs else 0.0
        summaryLines := summaryLines.push (
          s!"  {k}: nat={natCyc} cyc ({natNs} ns), clangO3_ref={refCyc} cyc ({refNs} ns), " ++
          s!"clangO3_c0={c0Cyc} cyc ({c0Ns} ns), fastInterp={fi} ns | " ++
          s!"nat/ref={rNatRef}x nat/c0={rNatC0}x fi/nat={rFiNat}x fi/ref={rFiRef}x"
        )
    IO.println ("\n".intercalate summaryLines.toList)
  finally
    IO.FS.removeDirAll tmpDir |>.catchExceptions fun _ => pure ()

/-- Execute full Spec / FastInterp / PrintC ASan+UBSan / Native x86-64 parity & 64 KiB bench. -/
def runAll : IO Unit := do
  let (fiCrc, fiComp, fiDec, fiUtf, compSz, pSz, crcVal) ← runFastInterpChecks
  runNativeAndBench fiCrc fiComp fiDec fiUtf compSz pSz crcVal

/-- Standalone executable entry point. -/
def main : IO UInt32 := do
  runAll
  return 0

#eval runAll

end LeanQbeTest.T.CodecsKernelsTest
