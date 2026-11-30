module

import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Elf64Read
import LeanQbe.T.Asm.JitImage
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Elf64Read
meta import LeanQbe.T.Asm.JitImage

/-!
# Target-Neutral `Elf64Read` & `JitImage` Gate G-J0 Tests (`JitImageTest`)

Arch-free test suite verifying `LeanQbe.T.Asm.Elf64Read` and `LeanQbe.T.Asm.JitImage` (paired
with `JitImageX64Test` and `JitImageArm64Test` to preserve the cross-ISA import firewall):
1. Constructive `<= std3` theorem witnesses composing `readEhdr_mkEhdr`, `readEhdr_spec`,
   `readShdrs_spec`, `readObj_spec`, `readText_spec`, `JitImage.ofObj_spec`,
   `JitImage.verifyDigest_mkChecked`, `JitImage.entry?_mem`, and `JitImage.entry?_of_mem`.
2. Pure 64-bit FNV-1a reference vector `#guard` checks and digest tamper detection.
3. Lossless `Elf64Read.readObj ∘ Elf64.serializeElf64` and `JitImage.ofObj ∘ JitImage.toObj`
   roundtrips on both `EM_X86_64` and `EM_AARCH64` objects (including `.rodata`, `$x`/`$d`
   mapping symbols, local/global/`STT_FUNC` symbols, `0` and non-zero relocs).
4. Exhaustive negative malformed-ELF64 and relocation/undefined-symbol rejection tests.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.JitImageTest

open Lean Meta
open LeanQbe.T.Asm

/-! ## 1. Constructive Soundness & Roundtrip Witnesses (`<= std3`) -/

/-- Any `JitImage.ofObj` success witnesses valid ELF64 magic/header, exact `.text` slice,
`0` relocations on every `.text` relocation section, verified FNV-1a digest, and valid entries. -/
theorem ofObj_sound_bundle (bytes : ByteArray) (img : JitImage)
    (h : JitImage.ofObj bytes = .ok img) :
    ∃ (obj : ParsedElfObj) (ehdr : Elf64Ehdr) (shdrs : Array Elf64Shdr)
      (names : Array String) (textIdx : Nat) (_ : textIdx < shdrs.size),
      readObj bytes = .ok obj ∧
      readEhdr bytes = .ok ehdr ∧
      byteAt bytes 0 = 0x7f ∧ byteAt bytes 1 = 0x45 ∧
      byteAt bytes 2 = 0x4c ∧ byteAt bytes 3 = 0x46 ∧
      readU16LE bytes 16 = 1 ∧
      obj.relocCount = 0 ∧
      obj.undefSyms = [] ∧
      img.arch = JitArch.ofElfMach ehdr.mach ∧
      img.text = bytes.extract shdrs[textIdx].shOffset
        (shdrs[textIdx].shOffset + shdrs[textIdx].shSize) ∧
      img.verifyDigest = true ∧
      img.entries ≠ [] ∧
      (∀ e ∈ img.entries, e.offset ≤ img.text.size ∧ img.entry? e.name = some e.offset) ∧
      (∀ j (hj : j < shdrs.size) (hjn : j < names.size),
        isTextRelocSection textIdx names[j] shdrs[j] = true →
        shdrs[j].shSize = 0) := by
  rcases JitImage.ofObj_spec bytes img h with
    ⟨obj, hobj, hrc0, hu0, _, harch, htext, hene, _, hdig, hent⟩
  rcases readObj_spec bytes obj hobj with
    ⟨ehdr, shdrs, names, textIdx, htx, hehdr, _, _, hmach, _, _, hslice, _, _, hrelEmpty⟩
  have heh := readEhdr_spec bytes ehdr hehdr
  refine ⟨obj, ehdr, shdrs, names, textIdx, htx, hobj, hehdr,
    heh.2.1, heh.2.2.1, heh.2.2.2.1, heh.2.2.2.2.1,
    heh.2.2.2.2.2.2.2.2.1, hrc0, hu0, ?_, ?_, hdig, hene,
    fun e hem => ⟨(hent e hem).2.1, (hent e hem).2.2.1⟩,
    hrelEmpty hrc0⟩
  · rw [harch, hmach]
  · rw [htext, hslice]

/-- Constructive header roundtrip + `readText` empty-relocs bundle (`<= std3`). -/
theorem readEhdr_and_readText_bundle (mach : ElfMach) (shoff : UInt64)
    (shnum shstrndx : Nat) (tail : ByteArray)
    (hpos : 0 < shnum) (hlt : shnum < 65536) (hstr : shstrndx < shnum)
    (hbo : shoff.toNat + shnum * 64 ≤ 64 + tail.size)
    (bytes text : ByteArray) (syms : List ParsedElfSym)
    (hrt : readText bytes = .ok (text, syms)) :
    readEhdr (mkEhdr mach shoff shnum shstrndx ++ tail) =
      .ok { mach, shoff := shoff.toNat, shnum, shstrndx } ∧
    ∃ obj, readObj bytes = .ok obj ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      text = obj.text ∧ syms = obj.syms :=
  ⟨readEhdr_mkEhdr mach shoff shnum shstrndx tail hpos hlt hstr hbo,
   readText_spec bytes text syms hrt⟩

/-! ## 2. Pure 64-Bit FNV-1a Standard Vector `#guard`s -/

#guard fnv1a64 ByteArray.empty == 0xcbf29ce484222325
#guard fnv1a64 "a".toUTF8 == 0xaf63dc4c8601ec8c
#guard fnv1a64 "foobar".toUTF8 == 0x85944171f73967e8
#guard JitArch.ofElfMach (JitArch.toElfMach .x86_64) == .x86_64
#guard JitArch.ofElfMach (JitArch.toElfMach .aarch64) == .aarch64

/-! ## 3. `Elf64Read ∘ serializeElf64` & `JitImage.ofObj ∘ toObj` Roundtrips -/

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: unexpected error: {e}"

private meta def expectErr {α : Type} (tag : String) : Except String α → MetaM Unit
  | .error _ => pure ()
  | .ok _ => throwError "{tag}: expected Except.error, got ok"

private meta def checkRoundtrips : MetaM Unit := do
  -- 1. x86-64 closed reloc-free object with local + global + func symbols
  let x64Text := ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3, 0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]
  let x64Inp : Elf64Input := {
    mach := .x86_64
    text := x64Text
    textAlign := 16
    syms := [
      { name := "entry_id", textOff := 0, isGlobal := true, isDefined := true,
        size := 4, isFunc := true },
      { name := "helper_42", textOff := 4, isGlobal := false, isDefined := true,
        size := 6, isFunc := true }
    ]
    mapSyms := []
    relocs := []
  }
  let x64Bytes ← expectOk "ser_x64" (serializeElf64 x64Inp)
  let x64Obj ← expectOk "read_x64" (readObj x64Bytes)
  if x64Obj.mach != .x86_64 then throwError "x64 mach mismatch"
  if x64Obj.text != x64Text then throwError "x64 text mismatch"
  if x64Obj.textAlign != 16 then throwError "x64 textAlign mismatch"
  if !x64Obj.rodata.isEmpty then throwError "x64 expected empty rodata"
  if x64Obj.relocCount != 0 then throwError "x64 expected 0 relocs"
  if !x64Obj.undefSyms.isEmpty then throwError "x64 expected 0 undefSyms"
  let wantX64Syms : List ParsedElfSym := [
    { name := "helper_42", textOff := 4, size := 6, isGlobal := false, isFunc := true },
    { name := "entry_id", textOff := 0, size := 4, isGlobal := true, isFunc := true }
  ]
  if x64Obj.syms != wantX64Syms then
    throwError "x64 syms mismatch: {repr x64Obj.syms}"
  let (rtText, rtSyms) ← expectOk "readText_x64" (readText x64Bytes)
  if rtText != x64Text || rtSyms != wantX64Syms then
    throwError "x64 readText mismatch"
  let x64Img ← expectOk "ofObj_x64" (JitImage.ofObj x64Bytes)
  if x64Img.arch != .x86_64 || x64Img.text != x64Text then
    throwError "x64 JitImage arch/text mismatch"
  if x64Img.entries != [{ name := "entry_id", offset := 0 }] then
    throwError "x64 JitImage entries mismatch: {repr x64Img.entries}"
  if x64Img.entry? "entry_id" != some 0 || x64Img.entry? "helper_42" != none then
    throwError "x64 JitImage entry? mismatch"
  if !x64Img.verifyDigest then throwError "x64 verifyDigest failed"
  let x64ReObj ← expectOk "toObj_x64" x64Img.toObj
  let x64Img2 ← expectOk "ofObj_toObj_x64" (JitImage.ofObj x64ReObj)
  if x64Img2 != x64Img then throwError "x64 toObj/ofObj roundtrip mismatch"

  -- 2. AArch64 closed reloc-free object with $x/$d mapping symbols and inline pool tail
  let a64Text := ByteArray.mk #[
    0xc0, 0x03, 0x5f, 0xd6,  -- ret
    0x1f, 0x20, 0x03, 0xd5,  -- nop (pad)
    0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01  -- 64-bit literal pool
  ]
  let a64MapSyms : List ElfMapSym :=
    [{ name := "$x", textOff := 0 }, { name := "$d", textOff := 8 }]
  let a64Inp : Elf64Input := {
    mach := .aarch64
    text := a64Text
    textAlign := 8
    syms := [
      { name := "a64_entry", textOff := 0, isGlobal := true, isDefined := true },
      { name := "a64_local", textOff := 4, isGlobal := false, isDefined := true }
    ]
    mapSyms := a64MapSyms
    relocs := []
  }
  let a64Bytes ← expectOk "ser_a64" (serializeElf64 a64Inp)
  let a64Obj ← expectOk "read_a64" (readObj a64Bytes)
  if a64Obj.mach != .aarch64 || a64Obj.text != a64Text || a64Obj.relocCount != 0 then
    throwError "a64 readObj mismatch"
  if a64Obj.mapSyms != a64MapSyms then
    throwError "a64 mapSyms mismatch: {repr a64Obj.mapSyms}"
  let a64Img ← expectOk "ofObj_a64" (JitImage.ofObj a64Bytes)
  if a64Img.arch != .aarch64 || a64Img.entries != [{ name := "a64_entry", offset := 0 }] then
    throwError "a64 JitImage mismatch"
  if !a64Img.verifyDigest then throwError "a64 verifyDigest failed"
  let a64ReObj ← expectOk "toObj_a64" a64Img.toObj
  let a64Img2 ← expectOk "ofObj_toObj_a64" (JitImage.ofObj a64ReObj)
  if a64Img2 != a64Img then throwError "a64 toObj/ofObj roundtrip mismatch"

  -- 3. Digest tamper detection (arch, text byte, entry name, entry offset)
  if ({ x64Img with arch := .aarch64 }).verifyDigest then
    throwError "digest failed to detect arch change"
  if ({ x64Img with text := x64Text.set! 0 0x90 }).verifyDigest then
    throwError "digest failed to detect text byte flip"
  if ({ x64Img with entries := [{ name := "other", offset := 0 }] }).verifyDigest then
    throwError "digest failed to detect entry name change"
  if ({ x64Img with entries := [{ name := "entry_id", offset := 4 }] }).verifyDigest then
    throwError "digest failed to detect entry offset change"
  if ({ x64Img with digest := x64Img.digest ^^^ 1 }).verifyDigest then
    throwError "digest failed to detect corrupted digest"

  -- 4. Non-empty .rela.text is parsed accurately by readObj and rejected by readText/ofObj
  let relInp : Elf64Input := {
    mach := .x86_64
    text := ByteArray.mk #[0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3]
    syms := [{ name := "caller", textOff := 0, isGlobal := true, isDefined := true }]
    relocs := [{ offset := 1, sym := "ext_fn", kind := .x86_64Plt32, addend := -4 }]
  }
  let relBytes ← expectOk "ser_rel" (serializeElf64 relInp)
  let relObj ← expectOk "read_rel" (readObj relBytes)
  if relObj.relocCount != 1 || relObj.undefSyms != ["ext_fn"] then
    throwError "relObj expected relocCount=1 & undefSyms=[ext_fn], got {relObj.relocCount}"
  expectErr "readText_rel" (readText relBytes)
  expectErr "ofObj_rel" (JitImage.ofObj relBytes)

  -- 5. Non-empty .rodata is parsed by readObj and rejected by JitImage.ofObj
  let roInp : Elf64Input := {
    mach := .x86_64
    text := ByteArray.mk #[0xc3]
    rodata := ByteArray.mk #[1, 2, 3, 4]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := true }]
  }
  let roBytes ← expectOk "ser_ro" (serializeElf64 roInp)
  let roObj ← expectOk "read_ro" (readObj roBytes)
  if roObj.rodata != ByteArray.mk #[1, 2, 3, 4] then
    throwError "roObj rodata mismatch"
  expectErr "ofObj_ro" (JitImage.ofObj roBytes)

  -- 6. Local-only object (0 globals) rejected by JitImage.ofObj
  let locInp : Elf64Input := {
    mach := .x86_64
    text := ByteArray.mk #[0xc3]
    syms := [{ name := "only_local", textOff := 0, isGlobal := false, isDefined := true }]
  }
  let locBytes ← expectOk "ser_loc" (serializeElf64 locInp)
  let locObj ← expectOk "read_loc" (readObj locBytes)
  if locObj.syms.length != 1 then throwError "locObj expected 1 local sym"
  expectErr "ofObj_no_globals" (JitImage.ofObj locBytes)

private meta def checkMalformedElfErrors : MetaM Unit := do
  expectErr "too_small" (readObj (ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46]))
  let baseInp : Elf64Input := {
    mach := .x86_64
    text := ByteArray.mk #[0xc3]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := true }]
  }
  let valid ← expectOk "valid_base" (serializeElf64 baseInp)
  expectErr "bad_magic" (readObj (valid.set! 0 0x00))
  expectErr "bad_class" (readObj (valid.set! 4 1))
  expectErr "bad_endian" (readObj (valid.set! 5 2))
  expectErr "bad_ident_ver" (readObj (valid.set! 6 2))
  expectErr "bad_etype" (readObj (valid.set! 16 2))
  expectErr "bad_emach" (readObj (valid.set! 18 40))
  expectErr "bad_ever" (readObj (valid.set! 20 2))
  expectErr "bad_ehsize" (readObj (valid.set! 52 32))
  expectErr "bad_shentsize" (readObj (valid.set! 58 32))
  expectErr "zero_shnum" (readObj (valid.set! 60 0))
  expectErr "oob_shstrndx" (readObj (valid.set! 62 99))
  expectErr "truncated_shdrs" (readObj (valid.extract 0 (valid.size - 8)))
  -- checkEntries negative paths
  expectErr "check_empty_globals" (JitImage.checkEntries [] [{ name := "f", offset := 0 }] 4)
  expectErr "check_empty_entries" (JitImage.checkEntries ["f"] [] 4)
  expectErr "check_oob_offset" (JitImage.checkEntries ["f"] [{ name := "f", offset := 5 }] 4)
  expectErr "check_dup_entry"
    (JitImage.checkEntries ["f"] [{ name := "f", offset := 0 }, { name := "f", offset := 2 }] 4)
  expectErr "check_missing_global"
    (JitImage.checkEntries ["g"] [{ name := "f", offset := 0 }] 4)

run_meta do
  checkRoundtrips
  checkMalformedElfErrors
  IO.println ("OK (JitImageTest): FNV-1a vectors, x64/Arm64 ELF64 roundtrips, " ++
    "tamper & error paths PASS")

end LeanQbeTest.T.JitImageTest
