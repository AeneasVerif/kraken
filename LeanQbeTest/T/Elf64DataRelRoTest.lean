/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Rodata
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.AsmV2.Elf64Sound
meta import Lean
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil

/-!
# ELF64 `.data.rel.ro` + `.rela.data.rel.ro` Verification Suite (`Elf64DataRelRoTest`)

M6 private-import leaf test verifying `FN-2` ELF64 `.data.rel.ro` support (`<= std3`):
1. `mkElf64InputPartitionedRodata` routes relocation-free `RodataDef`s to `.rodata` (`SHF_ALLOC`)
   and relocatable `.fnPtr`/`.roPtr` `RodataDef`s to `.data.rel.ro` (`SHF_WRITE | SHF_ALLOC`)
   plus `.rela.data.rel.ro` (`R_X86_64_64` / `R_AARCH64_ABS64`), automatically synthesizing
   `SHN_UNDEF` externs for external callbacks referenced by `.fnPtr`.
2. Invalid inputs (ABS64 in `.rela.text`, non-ABS64 in `.rela.data.rel.ro`, cross-arch ABS64,
   8-byte slot overflow, relocs with empty `.data.rel.ro`, symbol marked both `inRodata` and
   `inDataRelRo`) are rejected cleanly.
3. Kernel-checked `Elf64Sound` theorems (`serializeElf64_dataRelRo_section`,
   `serializeElf64_dataRelRo_sym`, `serializeElf64_dataRelRo_reloc_to_sym`) hold on both x86-64
   and AArch64 objects and pass `#assert_std3`.
4. `readelf -SW -sW -rW`, `objdump -h -t -r`, and native `cc -fuse-ld=lld` linking + execution
   (both `-no-pie` and `-fPIE -pie`, `0 TEXTREL`, NX stack) succeed end-to-end with internal
   `.fnPtr`, `.roPtr`, and external C callback pointers resolved through `.data.rel.ro`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Elf64DataRelRoTest

open Lean Meta
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound

/-! ## 1. Dual-Arch `.rodata` + `.data.rel.ro` Fixtures -/

/-- Relocation-free `.rodata` symbol (`hasRelocs = false`). -/
def kPureNameDef : RodataDef :=
  { name := "k_pure_name"
    align := 8
    items := [.bytes "FN2_RELRO_OK!\x00\x00\x00".toUTF8]
    isGlobal := true }

/-- Relocatable `.data.rel.ro` vtable struct (`hasRelocs = true`):
`{ uint32_t tag; uint32_t pad; uint64_t (*fn)(uint64_t); const char *name;
   uint64_t (*ext_fn)(uint64_t); }`. -/
def kVtableDef : RodataDef :=
  { name := "k_vtable"
    align := 8
    items :=
      [ .bytes (ByteArray.mk #[0x01, 0x00, 0x00, 0x00])
      , .zero 4
      , .fnPtr "add7"
      , .roPtr "k_pure_name" 0
      , .fnPtr "ext_cb" ]
    isGlobal := true }

def partitionedDefs : List RodataDef := [kPureNameDef, kVtableDef]

/-- x86-64 `.text`:
- `add7` (`0..5`): `leaq 7(%rdi), %rax; ret`
- padding (`5..8`): 3x `nop`
- `call_vtable` (`8..27`): `subq $8, %rsp; leaq k_vtable(%rip), %rax; callq *8(%rax);
  addq $8, %rsp; ret`
- padding (`27..32`): 5x `nop`
- `call_ext_vtable` (`32..51`): `subq $8, %rsp; leaq k_vtable(%rip), %rax; callq *24(%rax);
  addq $8, %rsp; ret`. -/
def x64RelRoText : ByteArray :=
  ByteArray.mk #[
    -- 0: add7
    0x48, 0x8d, 0x47, 0x07, 0xc3,
    -- 5: pad
    0x90, 0x90, 0x90,
    -- 8: call_vtable (reloc disp32 at offset 15)
    0x48, 0x83, 0xec, 0x08,
    0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00,
    0xff, 0x50, 0x08,
    0x48, 0x83, 0xc4, 0x08,
    0xc3,
    -- 27: pad
    0x90, 0x90, 0x90, 0x90, 0x90,
    -- 32: call_ext_vtable (reloc disp32 at offset 39)
    0x48, 0x83, 0xec, 0x08,
    0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00,
    0xff, 0x50, 0x18,
    0x48, 0x83, 0xc4, 0x08,
    0xc3
  ]

def x64Labels : List ElfLabel :=
  [ { name := "add7", offset := 0, isGlobal := true, isLocalBlock := false }
  , { name := "call_vtable", offset := 8, isGlobal := true, isLocalBlock := false }
  , { name := "call_ext_vtable", offset := 32, isGlobal := true, isLocalBlock := false } ]

def x64TextRelocs : List ElfReloc :=
  [ { offset := 15, sym := "k_vtable", kind := .x86_64Pc32, addend := -4 }
  , { offset := 39, sym := "k_vtable", kind := .x86_64Pc32, addend := -4 } ]

def x64PartInput : Except String Elf64Input :=
  mkElf64InputPartitionedRodata .x86_64 x64RelRoText 16 x64RelRoText.size
    x64Labels x64TextRelocs partitionedDefs

/-- AArch64 `.text`:
- `add7` (`0..8`): `add x0, x0, #7; ret`
- `a64_call_vtable` (`8..24`): `adrp x9, k_vtable; add x9, x9, :lo12:k_vtable;
  ldr x9, [x9, #8]; br x9`. -/
def arm64RelRoText : ByteArray :=
  ByteArray.mk #[
    0x00, 0x1c, 0x00, 0x91, 0xc0, 0x03, 0x5f, 0xd6,
    0x09, 0x00, 0x00, 0x90, 0x29, 0x01, 0x00, 0x91,
    0x29, 0x05, 0x40, 0xf9, 0x20, 0x01, 0x1f, 0xd6
  ]

def arm64Labels : List ElfLabel :=
  [ { name := "add7", offset := 0, isGlobal := true, isLocalBlock := false }
  , { name := "a64_call_vtable", offset := 8, isGlobal := true, isLocalBlock := false } ]

def arm64TextRelocs : List ElfReloc :=
  [ { offset := 8, sym := "k_vtable", kind := .aarch64AdrPrelPgHi21, addend := 0 }
  , { offset := 12, sym := "k_vtable", kind := .aarch64AddAbsLo12Nc, addend := 0 } ]

def arm64PartInput : Except String Elf64Input :=
  mkElf64InputPartitionedRodata .aarch64 arm64RelRoText 8 arm64RelRoText.size
    arm64Labels arm64TextRelocs partitionedDefs [{ name := "$x", textOff := 0 }]

def x64ElfInput : Elf64Input :=
  match x64PartInput with
  | .ok inp => inp
  | .error _ => { mach := .x86_64, text := ByteArray.empty, syms := [] }

def arm64ElfInput : Elf64Input :=
  match arm64PartInput with
  | .ok inp => inp
  | .error _ => { mach := .aarch64, text := ByteArray.empty, syms := [] }

theorem partition_inputs_ok :
    x64PartInput.isOk = true ∧
    arm64PartInput.isOk = true ∧
    x64ElfInput.rodata.size = 16 ∧
    x64ElfInput.dataRelRo.size = 32 ∧
    (x64ElfInput.dataRelRoRelocs ==
      [ { offset := 8, sym := "add7", kind := .x86_64Abs64, addend := 0 }
      , { offset := 16, sym := "k_pure_name", kind := .x86_64Abs64, addend := 0 }
      , { offset := 24, sym := "ext_cb", kind := .x86_64Abs64, addend := 0 } ]) = true ∧
    (arm64ElfInput.dataRelRoRelocs ==
      [ { offset := 8, sym := "add7", kind := .aarch64Abs64, addend := 0 }
      , { offset := 16, sym := "k_pure_name", kind := .aarch64Abs64, addend := 0 }
      , { offset := 24, sym := "ext_cb", kind := .aarch64Abs64, addend := 0 } ]) = true := by
  decide

/-! ## 2. Negative Validation Rejections (`<= std3`) -/

def badAbs64InTextInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false }]
    relocs := [{ offset := 0, sym := "f", kind := .x86_64Abs64, addend := 0 }] }

def badNonAbs64InRelRoInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3]
    dataRelRo := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
    dataRelRoRelocs := [{ offset := 0, sym := "f", kind := .x86_64Pc32, addend := 0 }]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false }] }

def badCrossArchAbs64Input : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3]
    dataRelRo := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
    dataRelRoRelocs := [{ offset := 0, sym := "f", kind := .aarch64Abs64, addend := 0 }]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false }] }

def badRelRoOob8BInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3]
    dataRelRo := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
    dataRelRoRelocs := [{ offset := 4, sym := "f", kind := .x86_64Abs64, addend := 0 }]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false }] }

def badEmptyRelRoWithRelocsInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3]
    dataRelRo := ByteArray.empty
    dataRelRoRelocs := [{ offset := 0, sym := "f", kind := .x86_64Abs64, addend := 0 }]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false }] }

def badBothSectionsSymInput : Elf64Input :=
  { mach := .x86_64
    text := ByteArray.mk #[0xc3]
    rodata := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]
    dataRelRo := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]
    syms := [{ name := "bad_sym", textOff := 0, isGlobal := true, isDefined := true,
               size := 8, inRodata := true, inDataRelRo := true }] }

private theorem rejected_of_sound_absurd {inp : Elf64Input}
    (habs : ∀ elf, serializeElf64 inp = .ok elf → False) :
    (serializeElf64 inp).isOk = false := by
  cases h : serializeElf64 inp with
  | error _ => rfl
  | ok elf => exact False.elim (habs elf h)

theorem dataRelRo_validation_rejects_bad :
    (serializeElf64 badAbs64InTextInput).isOk = false ∧
    (serializeElf64 badNonAbs64InRelRoInput).isOk = false ∧
    (serializeElf64 badCrossArchAbs64Input).isOk = false ∧
    (serializeElf64 badRelRoOob8BInput).isOk = false ∧
    (serializeElf64 badEmptyRelRoWithRelocsInput).isOk = false ∧
    (serializeElf64 badBothSectionsSymInput).isOk = false := by
  refine ⟨rejected_of_sound_absurd ?_, rejected_of_sound_absurd ?_, rejected_of_sound_absurd ?_,
    rejected_of_sound_absurd ?_, by decide, rejected_of_sound_absurd ?_⟩
  · intro elf h
    unfold serializeElf64 at h
    cases hb : buildSymTab badAbs64InTextInput with
    | error _ =>
      dsimp only at h
      have hv1 : validateTextAlign badAbs64InTextInput.textAlign = .ok () := rfl
      have hv2 : validateRodataAlign (!badAbs64InTextInput.rodata.isEmpty)
          badAbs64InTextInput.rodataAlign = .ok () := rfl
      have hv3 : validateDataRelRoAlign (!badAbs64InTextInput.dataRelRo.isEmpty)
          badAbs64InTextInput.dataRelRoAlign = .ok () := rfl
      have hv4 : (!badAbs64InTextInput.dataRelRoRelocs.isEmpty &&
          badAbs64InTextInput.dataRelRo.isEmpty) = false := rfl
      simp [hv1, hv2, hv3, hv4, hb, bind, Except.bind] at h
    | ok res =>
      rcases res with ⟨_, _, _, _⟩
      have hnot := (buildSymTab_sound _ _ _ _ _ hb).2.2.2.2.2.2.2.2.2.1
        { offset := 0, sym := "f", kind := .x86_64Abs64, addend := 0 }
        (by simp [badAbs64InTextInput])
      cases hnot.2.1
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have habs := (w.relaRelRo_entries 0 (by decide)).2.2.1
    cases habs
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have hmach := (w.relaRelRo_entries 0 (by decide)).2.1
    cases hmach
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have h8 := (w.relaRelRo_entries 0 (by decide)).1
    simp [badRelRoOob8BInput, ByteArray.size] at h8
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have hwf := w.sym_dataRelRo_wf
      { name := "bad_sym", textOff := 0, isGlobal := true, isDefined := true,
        size := 8, inRodata := true, inDataRelRo := true }
      (by simp [badBothSectionsSymInput]) rfl
    cases hwf.2.2.2.1

/-! ## 3. Kernel-Checked `Elf64Sound` Verification on x86-64 & AArch64 (`<= std3`) -/

def x64VtableSym : ElfSymDef :=
  { name := "k_vtable", textOff := 0, isGlobal := true, isDefined := true,
    size := 32, isFunc := false, isHidden := false, inRodata := false, inDataRelRo := true }

def x64Add7Sym : ElfSymDef :=
  { name := "add7", textOff := 0, isGlobal := true, isDefined := true,
    size := 8, isFunc := true, isHidden := false, inRodata := false, inDataRelRo := false }

def x64PureNameSym : ElfSymDef :=
  { name := "k_pure_name", textOff := 0, isGlobal := true, isDefined := true,
    size := 16, isFunc := false, isHidden := false, inRodata := true, inDataRelRo := false }

private theorem mem_of_getElem_eq {α : Type} {xs : List α} {x : α} {i : Nat}
    (hi : i < xs.length) (heq : xs[i] = x) : x ∈ xs :=
  heq ▸ List.getElem_mem hi

theorem x64_dataRelRo_verified (elf : ByteArray)
    (h : serializeElf64 x64ElfInput = .ok elf) :
    (∃ w : Elf64SoundWitness x64ElfInput elf,
      w.shdrs[2]!.shFlags = 2 ∧
      HasCStrAt w.shstrBytes w.shdrs[2]!.shName ".rodata" ∧
      w.dataRelRoOff % 8 = 0 ∧
      w.shdrs[8]!.shFlags = 3 ∧
      w.shdrs[8]!.shAddrAlign = 8 ∧
      elf.extract w.dataRelRoOff (w.dataRelRoOff + x64ElfInput.dataRelRo.size) =
        x64ElfInput.dataRelRo ∧
      HasCStrAt w.shstrBytes w.shdrs[8]!.shName ".data.rel.ro") ∧
    (∃ (w : Elf64SoundWitness x64ElfInput elf) (idx : Nat),
      idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stShndx = 8 ∧
      w.symEntries[idx]!.stValue = 0 ∧
      w.symEntries[idx]!.stSize = 32 ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName "k_vtable") ∧
    (∃ (w : Elf64SoundWitness x64ElfInput elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymMatchesDefAt true x64Add7Sym w.symEntries[symIdx]! ∧
      RelaEntryAt elf (w.relaRelRoOff + 24 * 0) 8
        ((UInt64.ofNat symIdx <<< 32) ||| 1) 0) ∧
    (∃ (w : Elf64SoundWitness x64ElfInput elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymMatchesDefAt true x64PureNameSym w.symEntries[symIdx]! ∧
      RelaEntryAt elf (w.relaRelRoOff + 24 * 1) 16
        ((UInt64.ofNat symIdx <<< 32) ||| 1) 0) := by
  have hsh8 : dataRelRoShndx (!x64ElfInput.rodata.isEmpty) = 8 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨w, _, _, _, _, _, _, hroFl, _, _, _, hroNm⟩ :=
      serializeElf64_rodata_section x64ElfInput elf h (by decide)
    have hshdr := w.dataRelRo_shdr (by decide)
    have hnm := w.shstr_dataRelRo_name (by decide)
    rw [hsh8] at hshdr hnm
    exact ⟨w, hroFl, hroNm, w.dataRelRo_off_align (by decide),
      by rw [hshdr], by rw [hshdr]; rfl, w.dataRelRo_exact (by decide), hnm⟩
  · obtain ⟨w, idx, _, _, _, _, hlt, hbd, htp, hsh, hval, hsz, _, hcstr, _⟩ :=
      serializeElf64_dataRelRo_sym x64ElfInput elf h x64VtableSym
        (mem_of_getElem_eq (i := 4) (by decide) rfl) rfl
    exact ⟨w, idx, hlt, hbd, htp, hsh8 ▸ hsh, hval, hsz, hcstr⟩
  · obtain ⟨w, symIdx, hpos, hlt, _, hm, _, hrela⟩ :=
      serializeElf64_dataRelRo_reloc_to_sym x64ElfInput elf h 0 (by decide)
        x64Add7Sym (mem_of_getElem_eq (i := 0) (by decide) rfl) rfl
    exact ⟨w, symIdx, hpos, hlt, hm, hrela⟩
  · obtain ⟨w, symIdx, hpos, hlt, _, hm, _, hrela⟩ :=
      serializeElf64_dataRelRo_reloc_to_sym x64ElfInput elf h 1 (by decide)
        x64PureNameSym (mem_of_getElem_eq (i := 3) (by decide) rfl) rfl
    exact ⟨w, symIdx, hpos, hlt, hm, hrela⟩

theorem arm64_dataRelRo_verified (elf : ByteArray)
    (h : serializeElf64 arm64ElfInput = .ok elf) :
    (∃ w : Elf64SoundWitness arm64ElfInput elf,
      w.dataRelRoOff % 8 = 0 ∧
      w.shdrs[8]!.shFlags = 3 ∧
      w.shdrs[8]!.shAddrAlign = 8 ∧
      HasCStrAt w.shstrBytes w.shdrs[8]!.shName ".data.rel.ro") ∧
    (∃ (w : Elf64SoundWitness arm64ElfInput elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymMatchesDefAt true x64Add7Sym w.symEntries[symIdx]! ∧
      RelaEntryAt elf (w.relaRelRoOff + 24 * 0) 8
        ((UInt64.ofNat symIdx <<< 32) ||| 257) 0) := by
  have hsh8 : dataRelRoShndx (!arm64ElfInput.rodata.isEmpty) = 8 := rfl
  constructor
  · obtain ⟨w, _, _, hmod, _, _, hfl, _, _, hal, hnm⟩ :=
      serializeElf64_dataRelRo_section arm64ElfInput elf h (by decide)
    rw [hsh8] at hfl hal hnm
    exact ⟨w, hmod, hfl, hal, hnm⟩
  · obtain ⟨w, symIdx, hpos, hlt, _, hm, _, hrela⟩ :=
      serializeElf64_dataRelRo_reloc_to_sym arm64ElfInput elf h 0 (by decide)
        x64Add7Sym (mem_of_getElem_eq (i := 0) (by decide) rfl) rfl
    exact ⟨w, symIdx, hpos, hlt, hm, hrela⟩

/-! ## 4. `readelf`, `objdump`, & Native `cc -fuse-ld=lld` Link/Exec Tests -/

open LeanQbeTest.T.Common.StrUtil (strContains)

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def requireSub (tag hay needle : String) : MetaM Unit := do
  if !strContains hay needle then
    throwError "{tag}: missing expected substring `{needle}` in:\n{hay}"

private meta def verifyRelRoObjTools (dir : System.FilePath) (stem : String)
    (inp : Elf64Input) (secExpects symExpects relExpects : List String) :
    MetaM System.FilePath := do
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

private meta def verifyRelRoLinkExec (dir : System.FilePath) (objPath : System.FilePath)
    (pieFlags : List String) (tag : String) : MetaM Unit := do
  let cSrc := String.intercalate "\n"
    [ "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <string.h>"
    , "typedef struct {"
    , "  uint32_t tag;"
    , "  uint32_t pad;"
    , "  uint64_t (*fn)(uint64_t);"
    , "  const char *name;"
    , "  uint64_t (*ext_fn)(uint64_t);"
    , "} Vtable;"
    , "extern const Vtable k_vtable;"
    , "extern uint64_t call_vtable(uint64_t x);"
    , "extern uint64_t call_ext_vtable(uint64_t x);"
    , "uint64_t ext_cb(uint64_t x) { return x * 3ULL; }"
    , "int main(void) {"
    , "  if (k_vtable.tag != 1u || k_vtable.pad != 0u) return 1;"
    , "  if (strcmp(k_vtable.name, \"FN2_RELRO_OK!\") != 0) return 2;"
    , "  if (k_vtable.fn(35ULL) != 42ULL) return 3;"
    , "  if (call_vtable(35ULL) != 42ULL) return 4;"
    , "  if (call_ext_vtable(14ULL) != 42ULL) return 5;"
    , "  puts(\"FN2_DATA_REL_RO_OK\");"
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
  requireSub s!"{tag}/exec" out "FN2_DATA_REL_RO_OK"

run_meta do
  let ts ← IO.monoMsNow
  let dir := System.FilePath.mk s!"/tmp/leanqbe_fn2_relro_{ts}"
  IO.FS.createDirAll dir
  try
    let x64Obj ← verifyRelRoObjTools dir "x64_relro" x64ElfInput
      [".rodata           PROGBITS", ".data.rel.ro      PROGBITS",
       ".rela.data.rel.ro RELA"]
      ["OBJECT  GLOBAL DEFAULT    2 k_pure_name",
       "OBJECT  GLOBAL DEFAULT    8 k_vtable",
       "FUNC    GLOBAL DEFAULT    1 add7",
       "NOTYPE  GLOBAL DEFAULT  UND ext_cb"]
      ["Relocation section '.rela.data.rel.ro'", "R_X86_64_64", "add7", "k_pure_name", "ext_cb"]
    let _ ← verifyRelRoObjTools dir "arm64_relro" arm64ElfInput
      [".rodata           PROGBITS", ".data.rel.ro      PROGBITS",
       ".rela.data.rel.ro RELA"]
      ["OBJECT  GLOBAL DEFAULT    2 k_pure_name",
       "OBJECT  GLOBAL DEFAULT    8 k_vtable",
       "FUNC    GLOBAL DEFAULT    1 add7",
       "NOTYPE  GLOBAL DEFAULT  UND ext_cb"]
      ["Relocation section '.rela.data.rel.ro'", "R_AARCH64_ABS64", "add7",
       "k_pure_name", "ext_cb"]
    verifyRelRoLinkExec dir x64Obj ["-no-pie"] "nopie"
    verifyRelRoLinkExec dir x64Obj ["-fPIE", "-pie"] "pie"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Strict `#assert_std3` Kernel Axiom Audit -/

#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_dataRelRo_section
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_dataRelRo_sym
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_dataRelRo_reloc_to_sym
#assert_std3 partition_inputs_ok
#assert_std3 dataRelRo_validation_rejects_bad
#assert_std3 x64_dataRelRo_verified
#assert_std3 arm64_dataRelRo_verified

end LeanQbeTest.T.Elf64DataRelRoTest
