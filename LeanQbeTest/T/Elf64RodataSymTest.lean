/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil

/-!
# ELF64 `.rodata` `STT_OBJECT` Symbols & Section Alignment Suite (`Elf64RodataSymTest`)

M6 private-import leaf test verifying `RO-0`:
1. `ElfSymDef.inRodata := true` emits `STT_OBJECT` (`symType = 1`, `st_shndx = 2`) with exact
   `.rodata`-relative `st_value` and `st_size`, honoring `STB_LOCAL` (`idx < sh_info`),
   `STB_GLOBAL` (`sh_info ≤ idx`), and `STV_HIDDEN` (`st_other = 2`).
2. `Elf64Input.rodataAlign` validates power-of-2 alignment, pads `.rodata` file offset to
   `max 8 rodataAlign` (`64`, `4096`), sets `.rodata` `sh_addralign`, and enforces `SHF_ALLOC` (`2`)
   only (non-writable, non-executable).
3. Invalid `.rodata` inputs (empty `.rodata`, undefined/func `.rodata` symbol, out-of-bounds
   `.rodata` slice, non-power-of-two/zero alignment) are rejected cleanly.
4. `Elf64Sound` theorems (`serializeElf64_rodata_section`, `serializeElf64_rodata_sym`,
   `serializeElf64_reloc_to_sym`) hold on x86-64 and AArch64 objects and pass `#assert_std3`.
5. `readelf -SW -sW -rW`, `objdump -h -t -r`, and native `clang -fuse-ld=lld` linking + execution
   (both `-no-pie` and `-fPIE -pie`, `0 TEXTREL`, NX stack) succeed end-to-end.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Elf64RodataSymTest

open Lean Meta
open LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound

/-! ## 1. Test Inputs (`x86_64` 64B-aligned & `aarch64` 4096B-aligned `.rodata`) -/

/-- `ro_read_local(uint64_t idx)`: `leaq k_local_tbl(%rip), %rax; movl (%rax,%rdi,4), %eax; ret`.
Odd 11-byte `.text` length exercises non-trivial 64-byte `.rodata` alignment padding. -/
def x64RodataText : ByteArray :=
  ByteArray.mk #[0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x04, 0xb8, 0xc3]

/-- 80-byte `.rodata` payload: 32B `k_global_ro` (`0..32`), 16B `k_hidden_ro` (`32..48`),
16B zero pad (`48..64`), and 16B `k_local_tbl` (`64..80`, four LE `uint32_t` words). -/
def x64RodataPayload : ByteArray :=
  "LEANQBE_RO0_GLOBAL_64B_ALIGNED!\x00".toUTF8 ++
  ByteArray.mk #[
    0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe,
    0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55,
    0xcc, 0xbb, 0xaa, 0x99, 0x00, 0xff, 0xee, 0xdd
  ]

def x64SymGlobalRo : ElfSymDef :=
  { name := "k_global_ro", textOff := 0, isGlobal := true, isDefined := true,
    size := 32, inRodata := true }

def x64SymHiddenRo : ElfSymDef :=
  { name := "k_hidden_ro", textOff := 32, isGlobal := true, isDefined := true,
    size := 16, isHidden := true, inRodata := true }

def x64SymLocalRo : ElfSymDef :=
  { name := "k_local_tbl", textOff := 64, isGlobal := false, isDefined := true,
    size := 16, inRodata := true }

def x64SymReadFn : ElfSymDef :=
  { name := "ro_read_local", textOff := 0, isGlobal := true, isDefined := true,
    size := 11, isFunc := true }

def x64RodataSymInput : Elf64Input :=
  { mach := .x86_64
    text := x64RodataText
    textAlign := 16
    rodata := x64RodataPayload
    rodataAlign := 64
    syms := [x64SymGlobalRo, x64SymHiddenRo, x64SymLocalRo, x64SymReadFn]
    relocs := [{ offset := 3, sym := "k_local_tbl", kind := .x86_64Pc32, addend := -4 }] }

/-- AArch64 `adrp x0, k_arm_tbl; add x0, x0, :lo12:k_arm_tbl; ldr w0, [x0]; ret`. -/
def arm64RodataText : ByteArray :=
  ByteArray.mk #[
    0x00, 0x00, 0x00, 0x90, 0x00, 0x00, 0x00, 0x91,
    0x00, 0x00, 0x40, 0xb9, 0xc0, 0x03, 0x5f, 0xd6
  ]

def arm64SymGlobalRo : ElfSymDef :=
  { name := "k_arm_hdr", textOff := 0, isGlobal := true, isDefined := true,
    size := 16, inRodata := true }

def arm64SymLocalRo : ElfSymDef :=
  { name := "k_arm_tbl", textOff := 64, isGlobal := false, isDefined := true,
    size := 16, inRodata := true }

def arm64RodataSymInput : Elf64Input :=
  { mach := .aarch64
    text := arm64RodataText
    textAlign := 8
    rodata := x64RodataPayload
    rodataAlign := 4096
    syms :=
      [ arm64SymGlobalRo
      , arm64SymLocalRo
      , { name := "a64_read_ro", textOff := 0, isGlobal := true, isDefined := true,
          size := 16, isFunc := true } ]
    mapSyms := [{ name := "$x", textOff := 0 }]
    relocs :=
      [ { offset := 0, sym := "k_arm_tbl", kind := .aarch64AdrPrelPgHi21, addend := 0 }
      , { offset := 4, sym := "k_arm_tbl", kind := .aarch64AddAbsLo12Nc, addend := 0 } ] }

/-! ## 2. Validation & Backward-Compatibility Proofs (`<= std3`) -/

def badEmptyRodataSymInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3],
    syms := [{ name := "bad_ro", textOff := 0, isGlobal := true, isDefined := true,
               size := 4, inRodata := true }] }

def badUndefRodataSymInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    syms := [{ name := "bad_undef", textOff := 0, isGlobal := true, isDefined := false,
               size := 4, inRodata := true }] }

def badFuncRodataSymInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    syms := [{ name := "bad_fn_ro", textOff := 0, isGlobal := true, isDefined := true,
               size := 4, isFunc := true, inRodata := true }] }

def badOobRodataSymInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    syms := [{ name := "bad_oob", textOff := 2, isGlobal := true, isDefined := true,
               size := 3, inRodata := true }] }

def badZeroAlignInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    rodataAlign := 0, syms := [] }

def badNonPow2AlignInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    rodataAlign := 6, syms := [] }

def okEmptyZeroAlignInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.empty,
    rodataAlign := 0, syms := [] }

def okSmallPow2AlignInput : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], rodata := ByteArray.mk #[1, 2, 3, 4],
    rodataAlign := 4, syms := [] }

theorem rodata_validation_rejects_bad :
    (serializeElf64 badEmptyRodataSymInput).isOk = false ∧
    (serializeElf64 badUndefRodataSymInput).isOk = false ∧
    (serializeElf64 badFuncRodataSymInput).isOk = false ∧
    (serializeElf64 badOobRodataSymInput).isOk = false ∧
    (serializeElf64 badZeroAlignInput).isOk = false ∧
    (serializeElf64 badNonPow2AlignInput).isOk = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def badRelocPastEndInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 1, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

def badRelocPartial4BInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0x90, 0x90, 0x90, 0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 1, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

def badOobTextSymInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0x90, 0xc3]
    syms := [{ name := "f", textOff := 1, isGlobal := true, isDefined := true,
               size := 2, isFunc := true }] }

def badOobMapSymInput : Elf64Input :=
  { mach := .aarch64
    text := ByteArray.mk #[0x1f, 0x20, 0x03, 0xd5]
    syms := []
    mapSyms := [{ name := "$x", textOff := 8 }] }

def okExact4BRelocInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0x90, 0x90, 0x90, 0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 0, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

private theorem rejected_of_sound_absurd {inp : Elf64Input}
    (habs : ∀ elf, serializeElf64 inp = .ok elf → False) :
    (serializeElf64 inp).isOk = false := by
  cases h : serializeElf64 inp with
  | error _ => rfl
  | ok elf => exact False.elim (habs elf h)

/-- Wave-2 P1-2: `serializeElf64` enforces 4-byte relocation slots (`offset + 4 <= text.size`),
defined `.text` symbol bounds, and mapping symbol offset bounds (`<= std3`). -/
theorem p1_2_reloc_and_sym_bounds_enforced :
    (serializeElf64 badRelocPastEndInput).isOk = false ∧
    (serializeElf64 badRelocPartial4BInput).isOk = false ∧
    (serializeElf64 badOobTextSymInput).isOk = false ∧
    (serializeElf64 badOobMapSymInput).isOk = false := by
  refine ⟨rejected_of_sound_absurd ?_, rejected_of_sound_absurd ?_, by decide, by decide⟩
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have h4 := (w.rela_entries 0 (by decide)).1
    simp [badRelocPastEndInput, ByteArray.size] at h4
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have h4 := (w.rela_entries 0 (by decide)).1
    simp [badRelocPartial4BInput, ByteArray.size] at h4

/-- General Wave-2 P1-2 constructive witness: any valid `serializeElf64` output guarantees
4-byte relocation slot bounds, `.text` symbol bounds, mapping symbol bounds, and `.symtab`/`.strtab`
32-bit bounds. -/
theorem p1_2_elf64_sound_bounds_witness (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    (∀ (j : Nat) (hj : j < inp.relocs.length), inp.relocs[j].offset + 4 ≤ inp.text.size) ∧
    (∀ s ∈ inp.syms, s.isDefined = true → s.inRodata = false → s.inDataRelRo = false →
      s.textOff + s.size ≤ inp.text.size) ∧
    (∀ ms ∈ inp.mapSyms, ms.textOff ≤ inp.text.size) ∧
    (∃ w : Elf64SoundWitness inp elf,
      w.symEntries.size < 4294967296 ∧ w.strtabBytes.size < 4294967296) := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  refine ⟨fun j hj => (w.rela_entries j hj).1, w.sym_text_wf,
    fun ms hms => (w.mapSyms_wf ms hms).2.2, ⟨w, w.symtab_u32_bounds⟩⟩

/-! ## 3. Kernel-Checked `Elf64Sound` Instantiations (`<= std3`) -/

theorem x64_rodata_section_verified (elf : ByteArray)
    (h : serializeElf64 x64RodataSymInput = .ok elf) :
    ∃ w : Elf64SoundWitness x64RodataSymInput elf,
      w.rodataOff % 64 = 0 ∧
      w.shdrs[2]!.shFlags = 2 ∧
      w.shdrs[2]!.shAddrAlign = 64 ∧
      elf.extract w.rodataOff (w.rodataOff + x64RodataPayload.size) = x64RodataPayload ∧
      HasCStrAt w.shstrBytes w.shdrs[2]!.shName ".rodata" := by
  obtain ⟨w, _, _, _, hmod, hext, _, hfl, _, _, hal, hnm⟩ :=
    serializeElf64_rodata_section x64RodataSymInput elf h (by decide)
  exact ⟨w, hmod, hfl, hal, hext, hnm⟩

theorem x64_rodata_local_sym_and_reloc_verified (elf : ByteArray)
    (h : serializeElf64 x64RodataSymInput = .ok elf) :
    (∃ (w : Elf64SoundWitness x64RodataSymInput elf) (idx : Nat),
      idx < w.symShInfo ∧
      symBind w.symEntries[idx]!.stInfo = 0 ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stShndx = 2 ∧
      w.symEntries[idx]!.stValue = 64 ∧
      w.symEntries[idx]!.stSize = 16 ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName "k_local_tbl" ∧
      elf.extract (w.rodataOff + 64) (w.rodataOff + 80) = x64RodataPayload.extract 64 80) ∧
    (∃ (w : Elf64SoundWitness x64RodataSymInput elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymMatchesDef x64SymLocalRo w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName "k_local_tbl") := by
  constructor
  · obtain ⟨w, idx, _, _, _, _, hloc, _, hlt, hbd, htp, _, hsh, hval, hsz, _, hcstr, hsl⟩ :=
      serializeElf64_rodata_sym x64RodataSymInput elf h x64SymLocalRo
        (by simp [x64RodataSymInput]) rfl
    exact ⟨w, idx, hloc rfl, hbd, htp, hsh, hval, hsz, hcstr, hsl⟩
  · obtain ⟨w, symIdx, hpos, hlt, _, hmatch, hcstr, _⟩ :=
      serializeElf64_reloc_to_sym x64RodataSymInput elf h 0 (by decide)
        x64SymLocalRo (by simp [x64RodataSymInput]) rfl
    exact ⟨w, symIdx, hpos, hlt, hmatch, hcstr⟩

theorem x64_rodata_global_and_hidden_syms_verified (elf : ByteArray)
    (h : serializeElf64 x64RodataSymInput = .ok elf) :
    (∃ (w : Elf64SoundWitness x64RodataSymInput elf) (idx : Nat),
      w.symShInfo ≤ idx ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stOther = 0 ∧
      w.symEntries[idx]!.stShndx = 2 ∧
      w.symEntries[idx]!.stValue = 0 ∧
      w.symEntries[idx]!.stSize = 32) ∧
    (∃ (w : Elf64SoundWitness x64RodataSymInput elf) (idx : Nat),
      w.symShInfo ≤ idx ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stOther = 2 ∧
      w.symEntries[idx]!.stShndx = 2 ∧
      w.symEntries[idx]!.stValue = 32 ∧
      w.symEntries[idx]!.stSize = 16) := by
  constructor
  · obtain ⟨w, idx, _, _, _, _, _, hglob, _, hbd, htp, hoth, hsh, hval, hsz, _⟩ :=
      serializeElf64_rodata_sym x64RodataSymInput elf h x64SymGlobalRo
        (by simp [x64RodataSymInput]) rfl
    exact ⟨w, idx, hglob rfl, hbd, htp, hoth, hsh, hval, hsz⟩
  · obtain ⟨w, idx, _, _, _, _, _, hglob, _, hbd, htp, hoth, hsh, hval, hsz, _⟩ :=
      serializeElf64_rodata_sym x64RodataSymInput elf h x64SymHiddenRo
        (by simp [x64RodataSymInput]) rfl
    exact ⟨w, idx, hglob rfl, hbd, htp, hoth, hsh, hval, hsz⟩

theorem arm64_rodata_page_align_and_relocs_verified (elf : ByteArray)
    (h : serializeElf64 arm64RodataSymInput = .ok elf) :
    ∃ (w : Elf64SoundWitness arm64RodataSymInput elf) (s0 s1 : Nat),
      w.rodataOff % 4096 = 0 ∧
      w.shdrs[2]!.shFlags = 2 ∧
      w.shdrs[2]!.shAddrAlign = 4096 ∧
      SymMatchesDef arm64SymLocalRo w.symEntries[s0]! ∧
      SymMatchesDef arm64SymLocalRo w.symEntries[s1]! := by
  obtain ⟨w⟩ := serializeElf64_sound arm64RodataSymInput elf h
  have hshdr := w.rodata_shdr (by decide)
  obtain ⟨s0, _, _, _, hm0, _⟩ :=
    w.rela_sym_matches 0 (by decide) arm64SymLocalRo (by simp [arm64RodataSymInput]) rfl
  obtain ⟨s1, _, _, _, hm1, _⟩ :=
    w.rela_sym_matches 1 (by decide) arm64SymLocalRo (by simp [arm64RodataSymInput]) rfl
  exact ⟨w, s0, s1, w.rodata_off_align (by decide), by rw [hshdr], by rw [hshdr]; rfl, hm0, hm1⟩

theorem small_pow2_align_rounds_to_8 (elf : ByteArray)
    (h : serializeElf64 okSmallPow2AlignInput = .ok elf) :
    ∃ w : Elf64SoundWitness okSmallPow2AlignInput elf,
      w.rodataOff % 8 = 0 ∧ w.shdrs[2]!.shAddrAlign = 8 := by
  obtain ⟨w, _, _, _, hmod, _, _, _, _, _, hal, _⟩ :=
    serializeElf64_rodata_section okSmallPow2AlignInput elf h (by decide)
  exact ⟨w, hmod, hal⟩

/-! ## 4. `readelf`, `objdump`, & Native `clang -fuse-ld=lld` Link/Exec Differential Tests -/

open LeanQbeTest.T.Common.StrUtil (strContains)

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def requireSub (tag hay needle : String) : MetaM Unit := do
  if !strContains hay needle then
    throwError "{tag}: missing expected substring `{needle}` in:\n{hay}"

private meta def verifyRodataObjTools (dir : System.FilePath) (stem : String)
    (inp : Elf64Input) (secExpects symExpects relExpects objHdrExpects objSymExpects
      objRelExpects : List String) : MetaM System.FilePath := do
  let elf ← IO.ofExcept (serializeElf64 inp)
  let objPath := dir / s!"{stem}.o"
  IO.FS.writeBinFile objPath elf
  let secOut ← runCmd ["readelf", "-SW", objPath.toString]
  for pat in secExpects do
    requireSub s!"{stem}/readelf -SW" secOut pat
  let symOut ← runCmd ["readelf", "-sW", objPath.toString]
  for pat in symExpects do
    requireSub s!"{stem}/readelf -sW" symOut pat
  let relOut ← runCmd ["readelf", "-rW", objPath.toString]
  for pat in relExpects do
    requireSub s!"{stem}/readelf -rW" relOut pat
  let objHdr ← runCmd ["objdump", "-h", objPath.toString]
  for pat in objHdrExpects do
    requireSub s!"{stem}/objdump -h" objHdr pat
  let objSym ← runCmd ["objdump", "-t", objPath.toString]
  for pat in objSymExpects do
    requireSub s!"{stem}/objdump -t" objSym pat
  let objRel ← runCmd ["objdump", "-r", objPath.toString]
  for pat in objRelExpects do
    requireSub s!"{stem}/objdump -r" objRel pat
  pure objPath

private meta def findLldFlags : MetaM (List String) := do
  let appBin := (← IO.appDir).toString
  let cands :=
    [ s!"{appBin}/ld.lld"
    , "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/ld.lld"
    , "ld.lld" ]
  for c in cands do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then
        return match (System.FilePath.mk c).parent with
          | some d => ["-fuse-ld=lld", s!"-B{d}"]
          | none => ["-fuse-ld=lld"]
    catch _ => pure ()
  return []

private meta def verifyClangLinkExec (dir : System.FilePath) (objPath : System.FilePath)
    (pieFlags : List String) (tag : String) : MetaM Unit := do
  let cSrc := String.intercalate "\n"
    [ "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <string.h>"
    , "extern uint32_t ro_read_local(uint64_t idx);"
    , "extern const uint8_t k_global_ro[32];"
    , "int main(void) {"
    , "  if (((uintptr_t)k_global_ro % 64) != 0) return 1;"
    , "  if (strcmp((const char *)k_global_ro, \"LEANQBE_RO0_GLOBAL_64B_ALIGNED!\") != 0)"
    , "    return 2;"
    , "  if (ro_read_local(0) != 0x11223344u) return 3;"
    , "  if (ro_read_local(1) != 0x55667788u) return 4;"
    , "  if (ro_read_local(2) != 0x99aabbccu) return 5;"
    , "  if (ro_read_local(3) != 0xddeeff00u) return 6;"
    , "  puts(\"RO0_CLANG_LINK_OK\");"
    , "  return 0;"
    , "}" ]
  let cPath := dir / s!"main_{tag}.c"
  let exePath := dir / s!"app_{tag}.exe"
  IO.FS.writeFile cPath cSrc
  let ldFlags ← findLldFlags
  let _ ← runCmd (["cc"] ++ ldFlags ++ pieFlags ++ ["-O1", cPath.toString,
    objPath.toString, "-o", exePath.toString])
  let dynOut ← runCmd ["readelf", "-d", exePath.toString]
  if strContains dynOut "TEXTREL" then
    throwError "{tag}: unexpected TEXTREL in linked binary:\n{dynOut}"
  let phOut ← runCmd ["readelf", "-lW", exePath.toString]
  if strContains phOut "RWE" then
    throwError "{tag}: unexpected executable RWE stack:\n{phOut}"
  let out ← runCmd [exePath.toString]
  requireSub s!"{tag}/exec" out "RO0_CLANG_LINK_OK"

run_meta do
  let ts ← IO.monoMsNow
  let dir := System.FilePath.mk s!"/tmp/leanqbe_ro0_{ts}"
  IO.FS.createDirAll dir
  try
    let x64Obj ← verifyRodataObjTools dir "x64_rodata_sym" x64RodataSymInput
      [".rodata           PROGBITS", "000080 000050", " 64", "   A  "]
      [ "OBJECT  LOCAL  DEFAULT    2 k_local_tbl"
      , "OBJECT  GLOBAL DEFAULT    2 k_global_ro"
      , "OBJECT  GLOBAL HIDDEN     2 k_hidden_ro"
      , "FUNC    GLOBAL DEFAULT    1 ro_read_local" ]
      ["R_X86_64_PC32", "k_local_tbl"]
      [".rodata", "CONTENTS, ALLOC, LOAD, READONLY, DATA", "2**6"]
      ["l     O .rodata", "g     O .rodata", ".hidden k_hidden_ro", "k_local_tbl", "k_global_ro"]
      ["R_X86_64_PC32", "k_local_tbl"]
    let _ ← verifyRodataObjTools dir "arm64_rodata_sym" arm64RodataSymInput
      [".rodata           PROGBITS", "001000 000050", "4096", "   A  "]
      [ "OBJECT  LOCAL  DEFAULT    2 k_arm_tbl"
      , "OBJECT  GLOBAL DEFAULT    2 k_arm_hdr"
      , "FUNC    GLOBAL DEFAULT    1 a64_read_ro" ]
      ["R_AARCH64_ADR_PREL_PG_HI21", "R_AARCH64_ADD_ABS_LO12_NC", "k_arm_tbl"]
      [".rodata", "CONTENTS, ALLOC, LOAD, READONLY, DATA", "2**12"]
      ["l     O .rodata", "g     O .rodata", "k_arm_tbl", "k_arm_hdr"]
      ["k_arm_tbl"]
    let emptyZeroElf ← IO.ofExcept (serializeElf64 okEmptyZeroAlignInput)
    let emptyZeroObj := dir / "empty_zero.o"
    IO.FS.writeBinFile emptyZeroObj emptyZeroElf
    let emptySec ← runCmd ["readelf", "-SW", emptyZeroObj.toString]
    if strContains emptySec ".rodata" then
      throwError "empty_zero.o should not emit .rodata:\n{emptySec}"
    let smallPow2Elf ← IO.ofExcept (serializeElf64 okSmallPow2AlignInput)
    let smallPow2Obj := dir / "small_pow2.o"
    IO.FS.writeBinFile smallPow2Obj smallPow2Elf
    let smallSec ← runCmd ["readelf", "-SW", smallPow2Obj.toString]
    requireSub "small_pow2/readelf -SW" smallSec ".rodata           PROGBITS"
    requireSub "small_pow2/readelf -SW" smallSec "  8\n"
    verifyClangLinkExec dir x64Obj ["-no-pie"] "nopie"
    verifyClangLinkExec dir x64Obj ["-fPIE", "-pie"] "pie"
    let ok4RelocElf ← IO.ofExcept (serializeElf64 okExact4BRelocInput)
    let ok4RelocObj := dir / "ok_exact_4b_reloc.o"
    IO.FS.writeBinFile ok4RelocObj ok4RelocElf
    let rel4Out ← runCmd ["readelf", "-rW", ok4RelocObj.toString]
    requireSub "ok_exact_4b_reloc/readelf -rW" rel4Out "R_X86_64_PLT32"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Strict `#assert_std3` Kernel Axiom & Closure Audit -/

#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.buildSymTab_sound
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_sound
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_rodata_section
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_rodata_sym
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_reloc_to_sym
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_global_func_sym
#assert_std3 rodata_validation_rejects_bad
#assert_std3 x64_rodata_section_verified
#assert_std3 x64_rodata_local_sym_and_reloc_verified
#assert_std3 x64_rodata_global_and_hidden_syms_verified
#assert_std3 arm64_rodata_page_align_and_relocs_verified
#assert_std3 small_pow2_align_rounds_to_8
#assert_std3 p1_2_reloc_and_sym_bounds_enforced
#assert_std3 p1_2_elf64_sound_bounds_witness

end LeanQbeTest.T.Elf64RodataSymTest
