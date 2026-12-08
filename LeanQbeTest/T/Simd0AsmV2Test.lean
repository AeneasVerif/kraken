module

import LeanQbe.T.Amd64.AsmV2.VexSimd0
import LeanQbe.T.Arm64.AsmV2.NeonSimd0
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.VexSimd0
meta import LeanQbe.T.Arm64.AsmV2.NeonSimd0
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Dual-Arch `SIMD-0` Verified SSE4.2/AVX2 VEX & AArch64 NEON `AsmV2` Parity Test (`<= std3`)

M6 private-import leaf test verifying:
1. Closed `<= std3` (`0` `bv_decide`, `0` `native_decide`, `0` `sorry`, `0` `unsafe`) dual-arch
   soundness witnesses guarded by `#assert_std3` and `checkAllowedAxioms`:
   - x86-64: 71 Intel XED vector rules (`SSE/SSE2/SSSE3/SSE4.1/SHA` + `VEX AVX/AVX2` `W128`/`W256`,
     2-byte `0xC5` & 3-byte `0xC4`), 65 standalone round-trip encode/decode samples, 19 fail-closed
     negative tests, and universal `XedDecodes` refinement across the 70-instruction RIP-relative
     vector suite (`x64_simd0_suite_refines_sound`).
   - AArch64: 32 official Arm `ISA_A64_xml` NEON & FP-GPR `<regdiagram>` rows (`205` total mutually
     disjoint rows across `25` groups), 40 round-trip encode/decode samples across all 18 `NeonOp`
     constructors, 12 fail-closed negative tests, and universal `assembleArm64_sound` word-level
     decode refinement (`arm64_simd0_neon_suite_sound`).
2. Verbatim substring check of all 30 `XedSubsetTextVec` blocks against vendored Intel XED
   `third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt`.
3. Byte-exact differential parity against `clang` + `llvm-objcopy` AND clean `llvm-objdump -d`
   disassembly of both `clang` objects and `LeanQbe.T.Asm.serializeElf64` objects on **both**
   `x86_64-linux-gnu` and `aarch64-linux-gnu`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Simd0AsmV2Test

open Lean Meta
open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.VexSimd0
open LeanQbe.T.Arm64.AsmV2.NeonSimd0
open LeanQbeTest.T.Common.StrUtil (strContains)
open LeanQbeTest.T.Common.AxiomAudit (checkAllowedAxioms)

/-! ## 1. Dual-Arch `<= std3` Soundness Witnesses -/

/-- Combined dual-arch `<= std3` theorem over all x86-64 XED vector rules, AArch64 `ArmXmlSpec`
NEON rows (`205` mutually disjoint rows), round-trip encode/decode samples, and fail-closed
negative tests. -/
theorem simd0_dual_arch_tables_and_negatives_sound :
    x64VecRuleCount = 71 ∧
    x64Simd0Samples.length = 65 ∧
    (x64Simd0Samples.all fun s => s.encodedBytes.isSome) = true ∧
    x64Simd0NegativesOk = true ∧
    arm64AllTableCount = 205 ∧
    arm64NeonTableIds.length = 32 ∧
    arm64AllGroupsDisjoint = true ∧
    (arm64NeonSamples.all fun s =>
      s.encodedWord.isSome && s.decodedEncId == some s.expectedEncId) = true ∧
    arm64NeonNegativesOk = true := by
  have ⟨hx1, hx2, hx3, hx4⟩ := x64_simd0_rules_and_negatives_sound
  have ⟨ha1, ha2, ha3, ha4, ha5⟩ := arm64_simd0_table_and_negatives_sound
  exact ⟨hx1, hx2, hx3, hx4, ha1, ha2, ha3, ha4, ha5⟩

/-- Combined dual-arch `<= std3` universal `CodeBlob` refinement theorem for both the x86-64
70-instruction SSE4.2/SHA/VEX suite and the AArch64 41-word NEON suite. -/
theorem simd0_dual_arch_suites_sound
    (xBlob aBlob : CodeBlob) (xAsm aAsm : String)
    (hx : assembleX64Simd0Suite = .ok (xBlob, xAsm))
    (ha : assembleArm64NeonSuite = .ok (aBlob, aAsm)) :
    xBlob.arch = .x86_64 ∧ xBlob.verifyDigest = true ∧
    aBlob.arch = .aarch64 ∧ aBlob.bytes.size = 164 ∧ aBlob.verifyDigest = true ∧
    (∃ slices : List (Nat × Nat),
      slices.length = 70 ∧
      ∀ p ∈ slices,
        1 ≤ p.2 ∧ p.2 ≤ 15 ∧ p.1 + p.2 ≤ xBlob.bytes.size ∧
        ∀ tail : List UInt8,
          ∃ x : XedDecodedInst,
            XedDecodes (ByteArray.mk ((xBlob.bytes.extract p.1 (p.1 + p.2)).data.toList ++
              tail).toArray) x ∧
            x.len = p.2) ∧
    (∀ k, k < 41 → (decodeArm64EncIdAt aBlob.bytes (4 * k)).isSome = true) := by
  obtain ⟨hxArch, hxDig, hxSlices⟩ := x64_simd0_suite_refines_sound xBlob xAsm hx
  obtain ⟨haArch, haSz, haDig, haDec⟩ := arm64_simd0_neon_suite_sound aBlob aAsm ha
  exact ⟨hxArch, hxDig, haArch, haSz, haDig, hxSlices, haDec⟩

/-- Master closed `<= std3` dual-arch soundness theorem combining both table/rule/negative
verification and universal `CodeBlob` decode refinement across x86-64 and AArch64. -/
theorem simd0_dual_arch_all_sound :
    (x64VecRuleCount = 71 ∧
     x64Simd0Samples.length = 65 ∧
     (x64Simd0Samples.all fun s => s.encodedBytes.isSome) = true ∧
     x64Simd0NegativesOk = true ∧
     arm64AllTableCount = 205 ∧
     arm64NeonTableIds.length = 32 ∧
     arm64AllGroupsDisjoint = true ∧
     (arm64NeonSamples.all fun s =>
       s.encodedWord.isSome && s.decodedEncId == some s.expectedEncId) = true ∧
     arm64NeonNegativesOk = true) ∧
    (∀ (xBlob aBlob : CodeBlob) (xAsm aAsm : String),
      assembleX64Simd0Suite = .ok (xBlob, xAsm) →
      assembleArm64NeonSuite = .ok (aBlob, aAsm) →
      xBlob.arch = .x86_64 ∧ xBlob.verifyDigest = true ∧
      aBlob.arch = .aarch64 ∧ aBlob.bytes.size = 164 ∧ aBlob.verifyDigest = true ∧
      (∃ slices : List (Nat × Nat),
        slices.length = 70 ∧
        ∀ p ∈ slices,
          1 ≤ p.2 ∧ p.2 ≤ 15 ∧ p.1 + p.2 ≤ xBlob.bytes.size ∧
          ∀ tail : List UInt8,
            ∃ x : XedDecodedInst,
              XedDecodes (ByteArray.mk ((xBlob.bytes.extract p.1 (p.1 + p.2)).data.toList ++
                tail).toArray) x ∧
              x.len = p.2) ∧
      (∀ k, k < 41 → (decodeArm64EncIdAt aBlob.bytes (4 * k)).isSome = true)) :=
  ⟨simd0_dual_arch_tables_and_negatives_sound, simd0_dual_arch_suites_sound⟩

#assert_std3 simd0_dual_arch_all_sound

/-! ## 2. Cross-Assembler (`clang` + `llvm-objcopy` + `llvm-objdump`) Differential Checks -/

private meta structure LlvmTools where
  clangCmd : String
  objcopyCmd : String
  objdumpCmd : String

private meta def findTool (candidates : List String) : MetaM (Option String) := do
  for c in candidates do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return some c
    catch _ => pure ()
  return none

private meta def discoverLlvmTools : MetaM LlvmTools := do
  let llvmBin :=
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/"
  let some clangCmd ← findTool [llvmBin ++ "clang", "clang"]
    | throwError "Simd0AsmV2Test: clang not found in crosstool or PATH"
  let some objcopyCmd ← findTool [llvmBin ++ "llvm-objcopy", "llvm-objcopy"]
    | throwError "Simd0AsmV2Test: llvm-objcopy not found in crosstool or PATH"
  let some objdumpCmd ← findTool [llvmBin ++ "llvm-objdump", "llvm-objdump"]
    | throwError "Simd0AsmV2Test: llvm-objdump not found in crosstool or PATH"
  pure { clangCmd, objcopyCmd, objdumpCmd }

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private meta def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b.toNat / 16) % 16]!
  let lo := digits[b.toNat % 16]!
  String.ofList [hi, lo]

private meta def hexBytes (bs : List UInt8) : String :=
  String.intercalate " " (bs.map hexByte)

private meta def assertByteArrayEq (tag : String) (ours refBytes : ByteArray) : MetaM Unit := do
  if ours != refBytes then
    let mut diffAt := 0
    let minSz := min ours.size refBytes.size
    let mut found := false
    for i in [:minSz] do
      if !found && ours[i]! != refBytes[i]! then
        diffAt := i
        found := true
    let sliceEnd := min minSz (diffAt + 16)
    let ourSlice := (ours.extract diffAt sliceEnd).data.toList
    let refSlice := (refBytes.extract diffAt sliceEnd).data.toList
    throwError
      "{tag}: byte mismatch (ours={ours.size}B vs clang={refBytes.size}B, first diff @{diffAt}):\n\
       ours : {hexBytes ourSlice}\nclang: {hexBytes refSlice}"

private meta def checkCodeBlobBinRoundtrip (tag : String) (blob : CodeBlob) : MetaM Unit := do
  if !blob.verifyDigest then
    throwError "{tag}: CodeBlob.verifyDigest failed"
  let raw := blob.toBin
  let rt ← expectOk s!"{tag}_ofBin" (CodeBlob.ofBin raw)
  if rt.arch != blob.arch || rt.bytes != blob.bytes || rt.digest != blob.digest then
    throwError "{tag}: CodeBlob.toBin/ofBin roundtrip mismatch"

private meta def checkVerbatimVecXedBlocks : MetaM Nat := do
  let xedPath : System.FilePath :=
    "third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt"
  let rawTxt ← IO.FS.readFile xedPath
  let allVecBlocks := xedBlocksVecSseRaw ++ xedBlocksVecAvxRaw
  let mut idx : Nat := 0
  for (ic, lines) in allVecBlocks do
    let blk := xedJoinLines lines
    if !strContains rawTxt blk then
      throwError s!"XedSubsetTextVec block {idx} ({ic}) not found verbatim in {xedPath}"
    idx := idx + 1
  pure allVecBlocks.length

private meta def assembleWithClang (tools : LlvmTools) (outDir : System.FilePath)
    (stem triple asmTxt : String) : MetaM (System.FilePath × ByteArray) := do
  let sPath := outDir / s!"{stem}.s"
  let oPath := outDir / s!"{stem}.clang.o"
  let binPath := outDir / s!"{stem}.clang.bin"
  IO.FS.writeFile sPath (asmTxt ++ "\n")
  let _ ← runCmd [tools.clangCmd, s!"--target={triple}", "-c", sPath.toString, "-o", oPath.toString]
  let _ ← runCmd [tools.objcopyCmd, "-O", "binary", "--only-section=.text",
    oPath.toString, binPath.toString]
  let bytes ← IO.FS.readBinFile binPath
  pure (oPath, bytes)

private meta def checkDisasmClean (tools : LlvmTools) (tag triple : String)
    (objPath : System.FilePath) (stopAddr? : Option Nat := none) : MetaM Unit := do
  let stopArgs := match stopAddr? with
    | some n => [s!"--stop-address={n}"]
    | none => []
  let dis ← runCmd ([tools.objdumpCmd, "-d", s!"--triple={triple}"] ++ stopArgs ++
    [objPath.toString])
  if strContains dis "<unknown>" || strContains dis "(bad)" || strContains dis ".inst" then
    throwError "{tag}: llvm-objdump reported invalid/unknown instruction:\n{dis}"

run_meta do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_simd0_asmv2_{ts}"
  IO.FS.createDirAll outDir
  try
    -- 1. Verbatim Intel XED check on all 30 vector blocks
    let nXedBlocks ← checkVerbatimVecXedBlocks
    if nXedBlocks != 30 then
      throwError "expected 30 XedSubsetTextVec blocks, got {nXedBlocks}"

    let tools ← discoverLlvmTools

    -- 2. x86-64 SSE4.2 / SHA & VEX AVX / AVX2 per-sample + full-suite byte-exact parity
    let mut x64SampleBytes : Array UInt8 := #[]
    let mut x64SampleAsmLines : Array String := #[]
    for s in x64Simd0Samples do
      let some bs := s.encodedBytes
        | throwError "x86-64 sample '{s.asmText}' failed to encode"
      let dec? := decodeX64VecBytes? s.expectedIclass bs
      if dec? != some (s.expectedIclass, bs.length) then
        throwError s!"x86-64 sample '{s.asmText}' roundtrip decode mismatch: got {reprStr dec?}"
      x64SampleBytes := x64SampleBytes ++ bs.toArray
      x64SampleAsmLines := x64SampleAsmLines.push s.asmText
    let (x64SamplesClangObj, x64SamplesClangBin) ←
      assembleWithClang tools outDir "x64_samples" "x86_64-linux-gnu"
        (String.intercalate "\n" x64SampleAsmLines.toList)
    assertByteArrayEq "x64_simd0_samples_65" (ByteArray.mk x64SampleBytes) x64SamplesClangBin
    checkDisasmClean tools "x64_samples_clang" "x86_64-linux-gnu" x64SamplesClangObj

    let (x64Blob, x64SuiteAsm) ← expectOk "assembleX64Simd0Suite" assembleX64Simd0Suite
    checkCodeBlobBinRoundtrip "x64_simd0_suite" x64Blob
    let (x64SuiteClangObj, x64SuiteClangBin) ←
      assembleWithClang tools outDir "x64_suite" "x86_64-linux-gnu" x64SuiteAsm
    assertByteArrayEq "x64_simd0_suite_rip" x64Blob.bytes x64SuiteClangBin
    let x64CodeEnd := x64Blob.bytes.size - 32
    checkDisasmClean tools "x64_suite_clang" "x86_64-linux-gnu" x64SuiteClangObj (some x64CodeEnd)
    let x64OwnElf ← expectOk "x64_own_elf"
      (serializeElf64
        { mach := .x86_64
          text := x64Blob.bytes.extract 0 x64CodeEnd
          rodata := x64Blob.bytes.extract x64CodeEnd x64Blob.bytes.size
          syms := [{ name := "x64_simd0_entry", textOff := 0, isGlobal := true,
                     isDefined := true, size := x64CodeEnd, isFunc := true }] })
    let x64OwnObj := outDir / "x64_suite.own.o"
    IO.FS.writeBinFile x64OwnObj x64OwnElf
    checkDisasmClean tools "x64_suite_own_elf" "x86_64-linux-gnu" x64OwnObj

    -- 3. AArch64 NEON 32/32 ArmXmlSpec row coverage + byte-exact parity vs clang/llvm-objdump
    let mut seenNeonIds : Std.HashSet String := {}
    for s in arm64NeonSamples do
      let some _ := s.encodedWord
        | throwError "arm64 NEON sample '{s.asmText}' failed to encode"
      let some decId := s.decodedEncId
        | throwError "arm64 NEON sample '{s.asmText}' failed decodeWord"
      if decId != s.expectedEncId then
        throwError "arm64 NEON sample '{s.asmText}' decoded {decId}, expected {s.expectedEncId}"
      seenNeonIds := seenNeonIds.insert decId
    for rowId in arm64NeonTableIds do
      if !seenNeonIds.contains rowId then
        throwError "ArmXmlSpec NEON row '{rowId}' not covered by arm64NeonSamples"
    if seenNeonIds.size != 32 || arm64NeonTableIds.length != 32 then
      throwError "expected 32/32 NEON ArmXmlSpec rows, got {seenNeonIds.size}"

    let (a64Blob, a64SuiteAsm) ← expectOk "assembleArm64NeonSuite" assembleArm64NeonSuite
    checkCodeBlobBinRoundtrip "arm64_simd0_suite" a64Blob
    let (a64ClangObj, a64ClangBin) ←
      assembleWithClang tools outDir "arm64_neon_suite" "aarch64-linux-gnu" a64SuiteAsm
    assertByteArrayEq "arm64_simd0_neon_suite" a64Blob.bytes a64ClangBin
    checkDisasmClean tools "arm64_neon_clang" "aarch64-linux-gnu" a64ClangObj
    let a64OwnElf ← expectOk "arm64_own_elf"
      (serializeElf64
        { mach := .aarch64
          text := a64Blob.bytes
          syms := [{ name := "neon_simd0_entry", textOff := 0, isGlobal := true,
                     isDefined := true, size := a64Blob.bytes.size, isFunc := true }]
          mapSyms := [{ name := "$x", textOff := 0 }] })
    let a64OwnObj := outDir / "arm64_neon_suite.own.o"
    IO.FS.writeBinFile a64OwnObj a64OwnElf
    checkDisasmClean tools "arm64_neon_own_elf" "aarch64-linux-gnu" a64OwnObj

    -- 4. Axiom audit (`<= std3`) across all per-arch & dual-arch SIMD-0 theorems
    checkAllowedAxioms
      [ ``LeanQbe.T.Amd64.AsmV2.VexSimd0.x64_simd0_rules_and_negatives_sound
      , ``LeanQbe.T.Amd64.AsmV2.VexSimd0.x64_simd0_suite_refines_sound
      , ``LeanQbe.T.Arm64.AsmV2.NeonSimd0.arm64_simd0_table_and_negatives_sound
      , ``LeanQbe.T.Arm64.AsmV2.NeonSimd0.arm64_simd0_neon_suite_sound
      , ``LeanQbeTest.T.Simd0AsmV2Test.simd0_dual_arch_tables_and_negatives_sound
      , ``LeanQbeTest.T.Simd0AsmV2Test.simd0_dual_arch_suites_sound
      , ``LeanQbeTest.T.Simd0AsmV2Test.simd0_dual_arch_all_sound
      ]
    IO.println <|
      s!"OK (Simd0AsmV2Test): xedVecBlocks={nXedBlocks}/30 verbatim, " ++
      s!"x64Samples={x64Simd0Samples.length} ({x64SamplesClangBin.size}B exact), " ++
      s!"x64Suite={x64Blob.bytes.size}B exact, " ++
      s!"arm64NeonRows={seenNeonIds.size}/32 (205 disjoint, {a64Blob.bytes.size}B exact), " ++
      s!"<= std3 PASS"
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

end LeanQbeTest.T.Simd0AsmV2Test
