/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
import Std.Data.HashMap.Lemmas

/-!
# Verified ELF64 `ET_REL` Serialization Soundness (`AsmV2.Elf64Sound`)

Kernel-verified (`<= std3`, `0` `sorry`) soundness proofs for `LeanQbe.T.Asm.serializeElf64`
and `LeanQbe.T.Asm.serializeCodeBlobElf64`:
1. **ELF64 Header (`Ehdr`)**: exact `0x7f "ELF"` magic, `ELFCLASS64`, `ELFDATA2LSB`,
   `ET_REL`, `EM_X86_64` (`62`) / `EM_AARCH64` (`183`), `e_ehsize = 64`, `e_shentsize = 64`,
   `e_shnum`, `e_shstrndx`, and 8-byte-aligned `e_shoff` with `shoff + 64 * shnum = elf.size`.
2. **Exact `.text` & `.rodata` Embedding & W^X**: `elf.extract 64 (64 + inp.text.size) = inp.text`,
   with `.text` section header `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR` (`6`, non-writable),
   optional `.rodata` section (`SHT_PROGBITS`, `SHF_ALLOC` = `2`, aligned to
   `max 8 inp.rodataAlign`), and `.note.GNU-stack` `sh_flags = 0` (non-executable stack).
3. **Relocation Table (`.rela.text`)**: exact `24 * inp.relocs.length` size (`0` when closed
   `inp.relocs = []`), every `r ∈ inp.relocs` validated for machine compatibility, in-bounds
   4-byte slot `r.offset + 4 ≤ inp.text.size`, valid symbol index, and exact 24-byte `Elf64_Rela`.
4. **Symbol & String Tables (`.symtab`, `.strtab`, `.shstrtab`)**: mandatory `STN_UNDEF`
   entry `0`, strict ELF64 ABI `STB_LOCAL` (`< sh_info`) before `STB_GLOBAL` (`≥ sh_info`)
   partition, exact 24-byte `Elf64_Sym` encoding (`STT_FUNC` in `.text`, `STT_OBJECT` in `.rodata`)
   for every `s ∈ inp.syms` with NUL-terminated name in `.strtab`, and exact `.shstrtab` names.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.AsmV2.Elf64Sound

open LeanQbe.T.Asm

instance : Inhabited SymEntry :=
  ⟨{ stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 }⟩

instance : Inhabited Shdr :=
  ⟨{ shName := 0, shType := 0, shFlags := 0, shAddr := 0, shOffset := 0, shSize := 0,
     shLink := 0, shInfo := 0, shAddrAlign := 0, shEntSize := 0 }⟩

/-! ## 1. Pure Little-Endian ELF64 Byte Decoders & Spec Predicates -/

/-- Canonical 16-byte ELF64 little-endian `e_ident` prefix. -/
@[expose] def elf64Ident : ByteArray :=
  ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Read a byte at `off`, returning `0` if out of bounds. -/
@[expose] def readU8 (bs : ByteArray) (off : Nat) : UInt8 :=
  bs.data.getD off 0

/-- Read a 16-bit little-endian unsigned integer at `off`. -/
@[expose] def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  (readU8 bs off).toNat + (readU8 bs (off + 1)).toNat * 256

/-- Read a 32-bit little-endian unsigned integer at `off`. -/
@[expose] def readU32LE (bs : ByteArray) (off : Nat) : Nat :=
  (readU8 bs off).toNat +
  (readU8 bs (off + 1)).toNat * 256 +
  (readU8 bs (off + 2)).toNat * 65536 +
  (readU8 bs (off + 3)).toNat * 16777216

/-- Read a 64-bit little-endian unsigned integer at `off`. -/
@[expose] def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  UInt64.ofNat (readU32LE bs off + readU32LE bs (off + 4) * 4294967296)

/-- Unambiguous NUL-terminated UTF-8 string `s` occurs at byte offset `off` inside `bs`:
`s` appears verbatim at `[off, off + s.toUTF8.size)`, byte `off + s.toUTF8.size` is `0`, and no
byte inside `[off, off + s.toUTF8.size)` is `0` (ruling out embedded NUL-byte injection). -/
@[expose] def HasCStrAt (bs : ByteArray) (off : Nat) (s : String) : Prop :=
  off + s.toUTF8.size < bs.size ∧
  bs.extract off (off + s.toUTF8.size) = s.toUTF8 ∧
  readU8 bs (off + s.toUTF8.size) = 0 ∧
  ∀ i < s.toUTF8.size, readU8 bs (off + i) ≠ 0

/-- Exact 24-byte `Elf64_Rela` entry serialization. -/
@[expose] def encodeRelaEntry (rOff rInfo : UInt64) (rAddend : Int64) : ByteArray :=
  ByteArray.empty
    |> (pushU64LE · rOff)
    |> (pushU64LE · rInfo)
    |> (pushI64LE · rAddend)

/-- Predicate asserting `bs` contains an exact 24-byte `Elf64_Rela` record at `off`. -/
@[expose] def RelaEntryAt (bs : ByteArray) (off : Nat)
    (rOff rInfo : UInt64) (rAddend : Int64) : Prop :=
  off + 24 ≤ bs.size ∧ bs.extract off (off + 24) = encodeRelaEntry rOff rInfo rAddend

/-- Predicate asserting `bs` contains an exact 24-byte `Elf64_Sym` record at `off`. -/
@[expose] def SymEntryAt (bs : ByteArray) (off : Nat) (e : SymEntry) : Prop :=
  off + 24 ≤ bs.size ∧ bs.extract off (off + 24) = pushSymEntry ByteArray.empty e

/-- Predicate asserting `bs` contains an exact 64-byte `Elf64_Shdr` record at `off`. -/
@[expose] def ShdrAt (bs : ByteArray) (off : Nat) (h : Shdr) : Prop :=
  off + 64 ≤ bs.size ∧ bs.extract off (off + 64) = pushShdr ByteArray.empty h

/-- Canonical ELF64 symbol binding nibble (`STB_LOCAL = 0`, `STB_GLOBAL = 1`). -/
@[expose] def symBind (stInfo : UInt8) : UInt8 := stInfo >>> 4

/-- Canonical ELF64 symbol type nibble
(`STT_NOTYPE = 0`, `STT_OBJECT = 1`, `STT_FUNC = 2`, `STT_SECTION = 3`). -/
@[expose] def symType (stInfo : UInt8) : UInt8 := stInfo &&& 0x0f

/-- Expected `SymEntry` fields (modulo `stName`) for a declared `ElfSymDef`. -/
@[expose] def SymMatchesDef (s : ElfSymDef) (e : SymEntry) : Prop :=
  if s.isDefined && !s.isGlobal then
    symBind e.stInfo = 0 ∧
    symType e.stInfo = symDefType s ∧
    e.stOther = (if s.isHidden then 2 else 0) ∧
    e.stShndx = symDefShndx s ∧
    e.stValue = UInt64.ofNat s.textOff ∧
    e.stSize = UInt64.ofNat s.size
  else
    symBind e.stInfo = 1 ∧
    symType e.stInfo = symDefType s ∧
    e.stOther = (if s.isHidden && s.isDefined then 2 else 0) ∧
    e.stShndx = symDefShndx s ∧
    e.stValue = (if s.isDefined then UInt64.ofNat s.textOff else 0) ∧
    e.stSize = (if s.isDefined then UInt64.ofNat s.size else 0)

/-! ## 2. `ByteArray` Algebraic Lemmas -/

private theorem ba_eq_iff_toList {a b : ByteArray} :
    a = b ↔ a.data.toList = b.data.toList := by
  cases a with | mk da =>
  cases b with | mk db =>
  simp only [ByteArray.mk.injEq]
  exact ⟨congrArg Array.toList, Array.ext'⟩

private theorem ba_empty_toList : ByteArray.empty.data.toList = [] := rfl

private theorem ba_empty_size : ByteArray.empty.size = 0 := rfl

private theorem ba_size_eq_toList (a : ByteArray) : a.size = a.data.toList.length := by
  rw [ByteArray.size, Array.size_eq_length_toList]

private theorem ba_push_toList (a : ByteArray) (x : UInt8) :
    (a.push x).data.toList = a.data.toList ++ [x] := by
  cases a; dsimp only [ByteArray.push]; exact Array.toList_push

private theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

private theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

private theorem ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  rw [ba_eq_iff_toList, ba_append_toList, ba_empty_toList, List.nil_append]

private theorem ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  rw [ba_eq_iff_toList, ba_append_toList, ba_empty_toList, List.append_nil]

private theorem ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

private theorem ba_size_push (a : ByteArray) (x : UInt8) : (a.push x).size = a.size + 1 := by
  rw [ba_size_eq_toList, ba_size_eq_toList, ba_push_toList, List.length_append,
    List.length_singleton]

private theorem ba_extract_toList (a : ByteArray) (s e : Nat) :
    (a.extract s e).data.toList = (a.data.toList.drop s).take (e - s) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

private theorem ba_getD_eq_toList (a : ByteArray) (i : Nat) (d : UInt8) :
    a.data.getD i d = a.data.toList.getD i d := by
  rw [Array.getD, List.getD_eq_getElem?_getD]
  by_cases h : i < a.data.size
  · have h' : i < a.data.toList.length := by rwa [Array.length_toList]
    simp only [h, ↓reduceDIte, List.getElem?_eq_getElem h', Option.getD_some]
    rfl
  · have h' : ¬ i < a.data.toList.length := by rwa [Array.length_toList]
    simp only [h, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt h'), Option.getD_none]

private theorem ba_extract_append_left {a b : ByteArray} {s e : Nat} (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  by_cases hse : s ≤ e
  · rw [List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · have hz : e - s = 0 := by omega
    simp [hz]

private theorem ba_extract_append_right {a b : ByteArray} {s e : Nat} (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← hsz]
  have hsub : e - a.size - (s - a.size) = e - s := by omega
  rw [hsub]

private theorem ba_extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_size_eq_toList, List.drop_zero, Nat.sub_zero,
    List.take_length]

private theorem ba_extract_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have h1 : a.size + b.size ≤ (a ++ b).size := by rw [ba_size_append]; omega
  rw [ba_extract_append_left h1, ba_extract_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  exact ba_extract_self b

private theorem ba_extract_sub {a : ByteArray} {s1 e1 s2 e2 : Nat}
    (hle : s1 + e2 ≤ e1) :
    (a.extract s1 e1).extract s2 e2 = a.extract (s1 + s2) (s1 + e2) := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_extract_toList]
  rw [List.drop_take, List.drop_drop, List.take_take]
  have h1 : min (e2 - s2) (e1 - s1 - s2) = e2 - s2 := Nat.min_eq_left (by omega)
  have h2 : s1 + e2 - (s1 + s2) = e2 - s2 := by omega
  rw [h1, h2]

private theorem ba_extract_of_eq_mid {bs pre mid post : ByteArray} {off : Nat}
    (hbs : bs = pre ++ (mid ++ post)) (hoff : pre.size = off) :
    bs.extract off (off + mid.size) = mid := by
  rw [hbs, ← ba_append_assoc, ← hoff]
  exact ba_extract_mid pre mid post

private theorem ba_extract_entry_of_slice {bs sec enc : ByteArray} {secOff stride idx : Nat}
    (hsec : bs.extract secOff (secOff + sec.size) = sec)
    (hle : secOff + sec.size ≤ bs.size)
    (hsz : stride * idx + stride ≤ sec.size)
    (hext : sec.extract (stride * idx) (stride * idx + stride) = enc) :
    (secOff + stride * idx) + stride ≤ bs.size ∧
    bs.extract (secOff + stride * idx) ((secOff + stride * idx) + stride) = enc := by
  refine ⟨by omega, ?_⟩
  have hsub := ba_extract_sub (a := bs) (s1 := secOff) (e1 := secOff + sec.size)
    (s2 := stride * idx) (e2 := stride * idx + stride) (by omega)
  rw [hsec] at hsub
  rw [Nat.add_assoc, ← hsub, hext]

private theorem readU8_append_left {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    readU8 (a ++ b) i = readU8 a i := by
  unfold readU8
  rw [ba_getD_eq_toList, ba_getD_eq_toList, ba_append_toList]
  rw [ba_size_eq_toList] at hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem readU8_append_right {a b : ByteArray} {i : Nat} (hi : a.size ≤ i) :
    readU8 (a ++ b) i = readU8 b (i - a.size) := by
  unfold readU8
  rw [ba_getD_eq_toList, ba_getD_eq_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), ← hsz]

private theorem hasCStrAt_append {a b : ByteArray} {off : Nat} {s : String}
    (h : HasCStrAt a off s) : HasCStrAt (a ++ b) off s := by
  rcases h with ⟨hlt, hext, hnul, hno⟩
  refine ⟨by rw [ba_size_append]; omega, ?_, ?_, ?_⟩
  · rw [ba_extract_append_left (by omega)]; exact hext
  · rw [readU8_append_left hlt]; exact hnul
  · intro i hi; rw [readU8_append_left (by omega)]; exact hno i hi

/-- No string containing an embedded NUL byte can satisfy `HasCStrAt` (`S1-12`). -/
theorem not_hasCStrAt_of_hasNulByte {bs : ByteArray} {off : Nat} {s : String}
    (hnul : hasNulByte s = true) : ¬ HasCStrAt bs off s := by
  rintro ⟨hlt, hext, _, hno⟩
  obtain ⟨i, hiL, hget⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp hnul)
  have hi : i < s.toUTF8.size := by rwa [ba_size_eq_toList]
  have hr1 : readU8 (bs.extract off (off + s.toUTF8.size)) i = 0 := by
    rw [hext]; unfold readU8
    rw [ba_getD_eq_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL,
      Option.getD_some, hget]
  have hr2 : readU8 (bs.extract off (off + s.toUTF8.size)) i = readU8 bs (off + i) := by
    unfold readU8
    rw [ba_getD_eq_toList, ba_getD_eq_toList, ba_extract_toList, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  exact hno i hi (hr2 ▸ hr1)

/-! ## 3. Push & Alignment Helper Lemmas -/

private theorem pushU8_eq_append (buf : ByteArray) (v : UInt8) :
    pushU8 buf v = buf ++ pushU8 ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU8, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append]

private theorem pushU16LE_eq_append (buf : ByteArray) (v : Nat) :
    pushU16LE buf v = buf ++ pushU16LE ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU16LE, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.append_assoc]

private theorem pushU32LE_eq_append (buf : ByteArray) (v : Nat) :
    pushU32LE buf v = buf ++ pushU32LE ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU32LE, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.append_assoc]

private theorem pushU64LE_eq_append (buf : ByteArray) (v : UInt64) :
    pushU64LE buf v = buf ++ pushU64LE ByteArray.empty v := by
  unfold pushU64LE; dsimp only
  rw [pushU32LE_eq_append buf, pushU32LE_eq_append (buf ++ _),
    pushU32LE_eq_append (pushU32LE ByteArray.empty _), ba_append_assoc]

private theorem pushI64LE_eq_append (buf : ByteArray) (v : Int64) :
    pushI64LE buf v = buf ++ pushI64LE ByteArray.empty v :=
  pushU64LE_eq_append buf v.toUInt64

private theorem pushU8_size (buf : ByteArray) (v : UInt8) : (pushU8 buf v).size = buf.size + 1 := by
  simp only [pushU8, ba_size_push]

private theorem pushU16LE_size (buf : ByteArray) (v : Nat) :
    (pushU16LE buf v).size = buf.size + 2 := by
  simp only [pushU16LE, ba_size_push]

private theorem pushU32LE_size (buf : ByteArray) (v : Nat) :
    (pushU32LE buf v).size = buf.size + 4 := by
  simp only [pushU32LE, ba_size_push]

private theorem pushU64LE_size (buf : ByteArray) (v : UInt64) :
    (pushU64LE buf v).size = buf.size + 8 := by
  simp only [pushU64LE, pushU32LE_size]

private theorem pushI64LE_size (buf : ByteArray) (v : Int64) :
    (pushI64LE buf v).size = buf.size + 8 :=
  pushU64LE_size buf v.toUInt64

private theorem pushSymEntry_eq_append (buf : ByteArray) (e : SymEntry) :
    pushSymEntry buf e = buf ++ pushSymEntry ByteArray.empty e := by
  unfold pushSymEntry; dsimp only
  rw [pushU32LE_eq_append buf, pushU8_eq_append (buf ++ _), pushU8_eq_append (_ ++ _),
    pushU16LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _)]
  rw [pushU8_eq_append (pushU32LE ByteArray.empty _), pushU8_eq_append (_ ++ _),
    pushU16LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _)]
  simp only [ba_append_assoc]

private theorem pushSymEntry_size (buf : ByteArray) (e : SymEntry) :
    (pushSymEntry buf e).size = buf.size + 24 := by
  simp only [pushSymEntry, pushU32LE_size, pushU8_size, pushU16LE_size, pushU64LE_size]

private theorem pushShdr_eq_append (buf : ByteArray) (h : Shdr) :
    pushShdr buf h = buf ++ pushShdr ByteArray.empty h := by
  unfold pushShdr; dsimp only
  rw [pushU32LE_eq_append buf, pushU32LE_eq_append (buf ++ _), pushU64LE_eq_append (_ ++ _),
    pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
    pushU32LE_eq_append (_ ++ _), pushU32LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
    pushU64LE_eq_append (_ ++ _)]
  rw [pushU32LE_eq_append (pushU32LE ByteArray.empty _), pushU64LE_eq_append (_ ++ _),
    pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
    pushU32LE_eq_append (_ ++ _), pushU32LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
    pushU64LE_eq_append (_ ++ _)]
  simp only [ba_append_assoc]

private theorem pushShdr_size (buf : ByteArray) (h : Shdr) :
    (pushShdr buf h).size = buf.size + 64 := by
  simp only [pushShdr, pushU32LE_size, pushU64LE_size]

private theorem pushEhdr_size (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat) :
    (pushEhdr ByteArray.empty mach shoff shnum shstrndx).size = 64 := by
  unfold pushEhdr
  simp only [pushU16LE_size, pushU32LE_size, pushU64LE_size]
  have h16 : (Array.foldl ByteArray.push ByteArray.empty
      #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).size = 16 := rfl
  rw [h16]

private theorem encodeRelaEntry_size (rOff rInfo : UInt64) (rAddend : Int64) :
    (encodeRelaEntry rOff rInfo rAddend).size = 24 := by
  simp only [encodeRelaEntry, pushU64LE_size, pushI64LE_size, ba_empty_size]

private theorem foldl_push_zero (buf : ByteArray) (xs : List Nat) :
    (xs.foldl (fun b _ => b.push 0) buf).data.toList =
      buf.data.toList ++ List.replicate xs.length 0 := by
  induction xs generalizing buf with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.foldl_cons, ih, ba_push_toList, List.length_cons,
      List.replicate_succ, List.append_assoc, List.singleton_append]

private theorem foldl_push_zero_size (buf : ByteArray) (xs : List Nat) :
    (xs.foldl (fun b _ => b.push 0) buf).size = buf.size + xs.length := by
  rw [ba_size_eq_toList, ba_size_eq_toList, foldl_push_zero, List.length_append,
    List.length_replicate]

private theorem forIn_id_push_zero (xs : List Nat) (buf : ByteArray) :
    (forIn (m := Id) xs buf fun _ b => pure (ForInStep.yield (b.push 0))) =
      xs.foldl (fun b _ => b.push 0) buf := by
  induction xs generalizing buf with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.forIn_cons]
    exact ih (buf.push 0)

private theorem padToAlign_spec (align : Nat) (buf : ByteArray) :
    let a := max 1 align
    ∃ pad : ByteArray, pad.size < a ∧ padToAlign align buf = buf ++ pad ∧
      (padToAlign align buf).size % a = 0 := by
  dsimp only
  unfold padToAlign
  have hpos : 0 < max 1 align := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 align)
  have hlt : buf.size % max 1 align < max 1 align := Nat.mod_lt _ hpos
  by_cases h0 : buf.size % max 1 align = 0
  · refine ⟨ByteArray.empty, hpos, by simp [h0], by simp [h0]⟩
  · have hne : (buf.size % max 1 align == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have h1 : (Id.run do
        let mut out := buf
        for _ in [0:max 1 align - buf.size % max 1 align] do out := out.push 0
        return out) =
        forIn (m := Id) (List.range' 0 (max 1 align - buf.size % max 1 align)) buf
          fun _ b => pure (ForInStep.yield (b.push 0)) := by
      simp only [Id.run, pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
      rfl
    rw [h1, forIn_id_push_zero]
    refine ⟨ByteArray.mk (Array.replicate (max 1 align - buf.size % max 1 align) 0),
      ?_, ?_, ?_⟩
    · show (Array.replicate (max 1 align - buf.size % max 1 align) 0).size < max 1 align
      rw [Array.size_replicate]; omega
    · rw [ba_eq_iff_toList, foldl_push_zero, ba_append_toList, List.length_range']
      simp [Array.toList_replicate]
    · rw [foldl_push_zero_size, List.length_range']
      have hm := Nat.mod_lt buf.size hpos
      have hd := Nat.div_add_mod buf.size (max 1 align)
      have heq : buf.size + (max 1 align - buf.size % max 1 align) =
          max 1 align * (buf.size / max 1 align + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_mod_right]

private theorem padTo8_spec (buf : ByteArray) :
    ∃ pad : ByteArray, pad.size < 8 ∧ padTo8 buf = buf ++ pad ∧ (padTo8 buf).size % 8 = 0 :=
  padToAlign_spec 8 buf

/-! ## 4. Little-Endian Decoder Round-Trip Lemmas -/

private theorem u8_ofNat_and_ff (v : Nat) : (UInt8.ofNat (v &&& 0xff)).toNat = v % 256 := by
  have h1 : v &&& 0xff = v % 256 := by
    change v &&& (2 ^ 8 - 1) = v % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod v 8
  rw [h1]
  exact UInt8.toNat_ofNat_of_lt (Nat.mod_lt v (by decide))

private theorem readU16LE_pushU16LE (v : Nat) :
    readU16LE (pushU16LE ByteArray.empty v) 0 = v % 65536 := by
  unfold readU16LE readU8 pushU16LE
  simp only [ba_getD_eq_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, u8_ofNat_and_ff,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem readU32LE_pushU32LE (v : Nat) :
    readU32LE (pushU32LE ByteArray.empty v) 0 = v % 4294967296 := by
  unfold readU32LE readU8 pushU32LE
  simp only [ba_getD_eq_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, u8_ofNat_and_ff,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem readU16LE_append_left {a b : ByteArray} {off : Nat} (h : off + 2 ≤ a.size) :
    readU16LE (a ++ b) off = readU16LE a off := by
  unfold readU16LE
  rw [readU8_append_left (by omega), readU8_append_left (by omega)]

private theorem readU32LE_append_left {a b : ByteArray} {off : Nat} (h : off + 4 ≤ a.size) :
    readU32LE (a ++ b) off = readU32LE a off := by
  unfold readU32LE
  rw [readU8_append_left (by omega), readU8_append_left (by omega),
    readU8_append_left (by omega), readU8_append_left (by omega)]

private theorem readU64LE_append_left {a b : ByteArray} {off : Nat} (h : off + 8 ≤ a.size) :
    readU64LE (a ++ b) off = readU64LE a off := by
  unfold readU64LE
  rw [readU32LE_append_left (by omega), readU32LE_append_left (by omega)]

private theorem readU16LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU16LE (a ++ b) off = readU16LE b (off - a.size) := by
  unfold readU16LE
  rw [readU8_append_right h, readU8_append_right (by omega), Nat.sub_add_comm h]

private theorem readU32LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU32LE (a ++ b) off = readU32LE b (off - a.size) := by
  unfold readU32LE
  rw [readU8_append_right h, readU8_append_right (by omega), readU8_append_right (by omega),
    readU8_append_right (by omega)]
  have h1 : off + 1 - a.size = off - a.size + 1 := by omega
  have h2 : off + 2 - a.size = off - a.size + 2 := by omega
  have h3 : off + 3 - a.size = off - a.size + 3 := by omega
  rw [h1, h2, h3]

private theorem readU64LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU64LE (a ++ b) off = readU64LE b (off - a.size) := by
  unfold readU64LE
  rw [readU32LE_append_right h, readU32LE_append_right (by omega)]
  have h4 : off + 4 - a.size = off - a.size + 4 := by omega
  rw [h4]

private theorem readU8_append_mid {pre mid post : ByteArray} {i : Nat} (hi : i < mid.size) :
    readU8 (pre ++ mid ++ post) (pre.size + i) = readU8 mid i := by
  rw [readU8_append_left (a := pre ++ mid) (by rw [ba_size_append]; omega),
    readU8_append_right (a := pre) (by omega), Nat.add_sub_cancel_left]

private theorem readU32LE_append_mid {pre mid post : ByteArray} (hsz : mid.size = 4) :
    readU32LE (pre ++ mid ++ post) pre.size = readU32LE mid 0 := by
  rw [readU32LE_append_left (by rw [ba_size_append]; omega),
    readU32LE_append_right (Nat.le_refl _), Nat.sub_self]

private theorem readU64LE_pushU64LE (v : UInt64) :
    readU64LE (pushU64LE ByteArray.empty v) 0 = v := by
  unfold readU64LE pushU64LE; dsimp only
  rw [pushU32LE_eq_append (pushU32LE ByteArray.empty _)]
  let lo := pushU32LE ByteArray.empty (v.toNat &&& 0xffffffff)
  let hi := pushU32LE ByteArray.empty (v.toNat >>> 32)
  have hlosz : lo.size = 4 := by simp only [lo, pushU32LE_size, ba_empty_size]
  have hhisz : hi.size = 4 := by simp only [hi, pushU32LE_size, ba_empty_size]
  have hl : readU32LE (lo ++ hi) 0 = v.toNat % 4294967296 := by
    have h1 := readU32LE_append_mid (pre := ByteArray.empty) (mid := lo) (post := hi) hlosz
    rw [ba_empty_append, ba_empty_size] at h1
    rw [h1, readU32LE_pushU32LE]
    have hand : v.toNat &&& 0xffffffff = v.toNat % 2 ^ 32 :=
      Nat.and_two_pow_sub_one_eq_mod v.toNat 32
    rw [hand]; omega
  have hr : readU32LE (lo ++ hi) 4 = (v.toNat / 4294967296) % 4294967296 := by
    have h1 := readU32LE_append_mid (pre := lo) (mid := hi) (post := ByteArray.empty) hhisz
    rw [ba_append_empty, hlosz] at h1
    rw [h1, readU32LE_pushU32LE, Nat.shiftRight_eq_div_pow]
  change UInt64.ofNat (readU32LE (lo ++ hi) 0 + readU32LE (lo ++ hi) 4 * 4294967296) = v
  rw [hl, hr]
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hdiv : v.toNat / 4294967296 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hrecomb : v.toNat % 4294967296 + v.toNat / 4294967296 * 4294967296 = v.toNat := by omega
  rw [hrecomb, UInt64.ofNat_toNat]

/-- Exact field-decoding theorem for `pushEhdr`. -/
theorem pushEhdr_fields (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat) :
    let h := pushEhdr ByteArray.empty mach shoff shnum shstrndx
    h.size = 64 ∧
    h.extract 0 16 = elf64Ident ∧
    readU16LE h 16 = 1 ∧
    readU16LE h 18 = elfMachineCode mach ∧
    readU32LE h 20 = 1 ∧
    readU64LE h 24 = 0 ∧
    readU64LE h 32 = 0 ∧
    readU64LE h 40 = shoff ∧
    readU32LE h 48 = 0 ∧
    readU16LE h 52 = 64 ∧
    readU16LE h 54 = 0 ∧
    readU16LE h 56 = 0 ∧
    readU16LE h 58 = 64 ∧
    readU16LE h 60 = shnum % 65536 ∧
    readU16LE h 62 = shstrndx % 65536 := by
  dsimp only
  have hfold : Array.foldl ByteArray.push ByteArray.empty
      #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = elf64Ident := rfl
  have hdecomp : pushEhdr ByteArray.empty mach shoff shnum shstrndx =
      elf64Ident ++ (pushU16LE ByteArray.empty 1 ++
      (pushU16LE ByteArray.empty (elfMachineCode mach) ++
      (pushU32LE ByteArray.empty 1 ++ (pushU64LE ByteArray.empty 0 ++
      (pushU64LE ByteArray.empty 0 ++ (pushU64LE ByteArray.empty shoff ++
      (pushU32LE ByteArray.empty 0 ++ (pushU16LE ByteArray.empty 64 ++
      (pushU16LE ByteArray.empty 0 ++ (pushU16LE ByteArray.empty 0 ++
      (pushU16LE ByteArray.empty 64 ++ (pushU16LE ByteArray.empty shnum ++
      pushU16LE ByteArray.empty shstrndx)))))))))))) := by
    unfold pushEhdr; dsimp only
    rw [hfold, pushU16LE_eq_append elf64Ident, pushU16LE_eq_append (_ ++ _),
      pushU32LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
      pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
      pushU32LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _)]
    simp only [ba_append_assoc]
  have hsz_id : elf64Ident.size = 16 := rfl
  have hsz_u16 (x : Nat) : (pushU16LE ByteArray.empty x).size = 2 := by
    simp only [pushU16LE_size, ba_empty_size]
  have hsz_u32 (x : Nat) : (pushU32LE ByteArray.empty x).size = 4 := by
    simp only [pushU32LE_size, ba_empty_size]
  have hsz_u64 (x : UInt64) : (pushU64LE ByteArray.empty x).size = 8 := by
    simp only [pushU64LE_size, ba_empty_size]
  have p16 {a b : ByteArray} {off k : Nat} (ha : a.size = k) (hk : k ≤ off) :
      readU16LE (a ++ b) off = readU16LE b (off - k) := ha ▸ readU16LE_append_right (ha ▸ hk)
  have p32 {a b : ByteArray} {off k : Nat} (ha : a.size = k) (hk : k ≤ off) :
      readU32LE (a ++ b) off = readU32LE b (off - k) := ha ▸ readU32LE_append_right (ha ▸ hk)
  have p64 {a b : ByteArray} {off k : Nat} (ha : a.size = k) (hk : k ≤ off) :
      readU64LE (a ++ b) off = readU64LE b (off - k) := ha ▸ readU64LE_append_right (ha ▸ hk)
  refine ⟨pushEhdr_size mach shoff shnum shstrndx,
    by rw [hdecomp, ba_extract_append_left (by omega), ← hsz_id, ba_extract_self],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hdecomp]
    repeat
      first
      | rw [p16 hsz_id (by decide)]
      | rw [p16 (hsz_u16 _) (by decide)]
      | rw [p16 (hsz_u32 _) (by decide)]
      | rw [p16 (hsz_u64 _) (by decide)]
      | rw [p32 hsz_id (by decide)]
      | rw [p32 (hsz_u16 _) (by decide)]
      | rw [p32 (hsz_u32 _) (by decide)]
      | rw [p32 (hsz_u64 _) (by decide)]
      | rw [p64 hsz_id (by decide)]
      | rw [p64 (hsz_u16 _) (by decide)]
      | rw [p64 (hsz_u32 _) (by decide)]
      | rw [p64 (hsz_u64 _) (by decide)]
    try rw [readU16LE_append_left (by rw [hsz_u16]; decide)]
    try rw [readU32LE_append_left (by rw [hsz_u32]; decide)]
    try rw [readU64LE_append_left (by rw [hsz_u64]; decide)]
    first
    | exact readU16LE_pushU16LE _
    | exact readU32LE_pushU32LE _
    | exact readU64LE_pushU64LE _
    | (change readU16LE _ 0 = _; rw [readU16LE_pushU16LE]; cases mach <;> decide)

/-! ## 5. `StrTab` & `buildSymTab` Soundness -/

/-- Well-formedness of an ELF64 string table: starts with NUL and every interned key maps to its
exact NUL-terminated UTF-8 bytes. -/
@[expose] def StrTabWf (st : StrTab) : Prop :=
  0 < st.bytes.size ∧
  readU8 st.bytes 0 = 0 ∧
  ∀ s off, st.offsets.get? s = some off → HasCStrAt st.bytes off s

private theorem strTab_empty_wf : StrTabWf StrTab.empty := by
  refine ⟨by decide, rfl, ?_⟩
  intro s off hget
  unfold StrTab.empty at hget
  rw [Std.HashMap.get?_insert] at hget
  split at hget
  · rename_i heq
    have hs : s = "" := (beq_iff_eq.mp heq).symm
    subst hs
    injection hget with hoff; subst hoff
    have hutf : "".toUTF8 = ByteArray.empty := rfl
    refine ⟨by decide, ?_, rfl, fun i hi => by rw [hutf, ba_empty_size] at hi; omega⟩
    rw [hutf, ba_eq_iff_toList, ba_extract_toList]; rfl
  · simp at hget

private theorem readU8_ne_zero_of_hasNulByte_false {s : String} (hnul : hasNulByte s = false)
    {i : Nat} (hi : i < s.toUTF8.size) : readU8 s.toUTF8 i ≠ 0 := by
  have hnotmem : (0 : UInt8) ∉ s.toUTF8.data.toList := by
    unfold hasNulByte at hnul
    intro hm
    exact Bool.false_ne_true (hnul.symm.trans (List.contains_iff_mem.mpr hm))
  have hiL : i < s.toUTF8.data.toList.length := by rwa [← ba_size_eq_toList]
  unfold readU8
  rw [ba_getD_eq_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL,
    Option.getD_some]
  intro heq
  exact hnotmem (heq ▸ List.getElem_mem hiL)

private theorem strTab_intern_sound (st : StrTab) (s : String) (hwf : StrTabWf st)
    (hnul : hasNulByte s = false) :
    let res := st.intern s
    StrTabWf res.2 ∧
    HasCStrAt res.2.bytes res.1 s ∧
    (∃ tail, res.2.bytes = st.bytes ++ tail) ∧
    res.2.offsets.get? s = some res.1 := by
  dsimp only [StrTab.intern]
  cases hget : st.offsets.get? s with
  | some off =>
    dsimp only
    refine ⟨hwf, hwf.2.2 s off hget, ⟨ByteArray.empty, (ba_append_empty _).symm⟩, hget⟩
  | none =>
    dsimp only
    have hbytes' : (st.bytes ++ s.toUTF8).push 0 =
        st.bytes ++ (s.toUTF8 ++ ByteArray.mk #[0]) := by
      rw [ba_eq_iff_toList]
      simp only [ba_push_toList, ba_append_toList, List.append_assoc]
    have hsz' : ((st.bytes ++ s.toUTF8).push 0).size = st.bytes.size + s.toUTF8.size + 1 := by
      rw [ba_size_push, ba_size_append]
    have hcstr : HasCStrAt ((st.bytes ++ s.toUTF8).push 0) st.bytes.size s := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hbytes', ba_extract_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, Nat.add_sub_cancel_left]
        rw [ba_extract_append_left (Nat.le_refl _), ba_extract_self]
      · rw [hbytes', readU8_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [readU8_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · intro i hi
        have hgrp : (st.bytes ++ s.toUTF8).push 0 = st.bytes ++ s.toUTF8 ++ ByteArray.mk #[0] := by
          rw [hbytes', ba_append_assoc]
        rw [hgrp, readU8_append_mid hi]
        exact readU8_ne_zero_of_hasNulByte_false hnul hi
    refine ⟨⟨by show 0 < ((st.bytes ++ s.toUTF8).push 0).size; omega, ?_, ?_⟩,
      hcstr, ⟨s.toUTF8 ++ ByteArray.mk #[0], hbytes'⟩, ?_⟩
    · rw [hbytes', readU8_append_left hwf.1]; exact hwf.2.1
    · intro s' off' hget'
      rw [Std.HashMap.get?_insert] at hget'
      split at hget'
      · rename_i heq
        have hs : s' = s := (beq_iff_eq.mp heq).symm
        subst hs; injection hget' with hoff; subst hoff; exact hcstr
      · rw [hbytes']
        exact hasCStrAt_append (hwf.2.2 s' off' hget')
    · rw [Std.HashMap.get?_insert]; simp

private theorem validateSymDef_ok {hasRodata : Bool} {textSize rodataSize : Nat} {s : ElfSymDef}
    (h : validateSymDef hasRodata textSize rodataSize s = .ok ()) :
    !s.name.isEmpty = true ∧
    (s.inRodata = true →
      hasRodata = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ rodataSize) ∧
    (s.isDefined = true → s.inRodata = false → s.textOff + s.size ≤ textSize) := by
  unfold validateSymDef at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · refine ⟨by simp_all, fun hr => ?_, fun hd hn => ?_⟩
              · simp_all [Nat.not_lt]
              · simp_all [Nat.not_lt]

/-- Helper: unfolding `for s in xs` inside `Except String` for `localSyms`/`globalSyms`. -/
private def buildSymLoop1 (hasRodata : Bool) (textSize rodataSize : Nat)
    (syms : List ElfSymDef) (seen : Std.HashMap String Bool)
    (loc glob : List ElfSymDef) :
    Except String (Std.HashMap String Bool × List ElfSymDef × List ElfSymDef) :=
  match syms with
  | [] => .ok (seen, loc, glob)
  | s :: rest => do
    validateSymDef hasRodata textSize rodataSize s
    if seen.contains s.name then
      .error s!"Elf64: duplicate symbol '{s.name}'"
    else
      let seen' := seen.insert s.name true
      if s.isDefined && !s.isGlobal then
        buildSymLoop1 hasRodata textSize rodataSize rest seen' (loc ++ [s]) glob
      else
        buildSymLoop1 hasRodata textSize rodataSize rest seen' loc (glob ++ [s])

private def buildSymLoop2 (mach : ElfMach) (relocs : List ElfReloc)
    (seen : Std.HashMap String Bool) (glob : List ElfSymDef) :
    Except String (Std.HashMap String Bool × List ElfSymDef) :=
  match relocs with
  | [] => .ok (seen, glob)
  | r :: rest => do
    validateRelocMach mach r.kind
    if r.sym.isEmpty then
      .error "Elf64: empty relocation symbol"
    else if !seen.contains r.sym then
      let seen' := seen.insert r.sym true
      let glob' := glob ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]
      buildSymLoop2 mach rest seen' glob'
    else
      buildSymLoop2 mach rest seen glob

private def buildMapSymsLoop (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry) :
    StrTab × Array SymEntry :=
  match ms with
  | [] => (st, ents)
  | m :: rest =>
    let (off, st') := st.intern m.name
    let ents' := ents.push {
      stName := off, stInfo := 0, stOther := 0, stShndx := 1,
      stValue := UInt64.ofNat m.textOff, stSize := 0
    }
    buildMapSymsLoop rest st' ents'

private def mkLocalSymEntry (s : ElfSymDef) (off : Nat) : SymEntry :=
  { stName := off,
    stInfo := symDefType s,
    stOther := if s.isHidden = true then 2 else 0,
    stShndx := symDefShndx s,
    stValue := UInt64.ofNat s.textOff,
    stSize := UInt64.ofNat s.size }

private def mkGlobalSymEntry (s : ElfSymDef) (off : Nat) : SymEntry :=
  { stName := off,
    stInfo := ((1 : UInt8) <<< 4) ||| symDefType s,
    stOther := if (s.isHidden && s.isDefined) = true then 2 else 0,
    stShndx := symDefShndx s,
    stValue := if s.isDefined = true then UInt64.ofNat s.textOff else 0,
    stSize := if s.isDefined = true then UInt64.ofNat s.size else 0 }

private def buildIndexedSymsLoop (mkEnt : ElfSymDef → Nat → SymEntry) (xs : List ElfSymDef)
    (st : StrTab) (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    StrTab × Array SymEntry × Std.HashMap String Nat :=
  match xs with
  | [] => (st, ents, idxMap)
  | s :: rest =>
    let (off, st') := st.intern s.name
    buildIndexedSymsLoop mkEnt rest st' (ents.push (mkEnt s off)) (idxMap.insert s.name ents.size)

private theorem forIn_loop1_eq (hasRodata : Bool) (textSize rodataSize : Nat)
    (syms : List ElfSymDef) (seen : Std.HashMap String Bool) (loc glob : List ElfSymDef) :
    (forIn (m := Except String) syms (seen, loc, glob) fun s __s => do
      validateSymDef hasRodata textSize rodataSize s
      if __s.fst.contains s.name = true then do
        throw s!"Elf64: duplicate symbol '{s.name}'"
        pure (ForInStep.yield (__s.fst, __s.snd.fst, __s.snd.snd))
      else if (s.isDefined && !s.isGlobal) = true then
        pure (ForInStep.yield (__s.fst.insert s.name true, __s.snd.fst ++ [s], __s.snd.snd))
      else
        pure (ForInStep.yield (__s.fst.insert s.name true, __s.snd.fst, __s.snd.snd ++ [s]))) =
      buildSymLoop1 hasRodata textSize rodataSize syms seen loc glob := by
  induction syms generalizing seen loc glob with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoop1]
    cases hv : validateSymDef hasRodata textSize rodataSize s with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [bind, Except.bind]
      by_cases hc : seen.contains s.name = true
      · simp [hc, throw, throwThe, MonadExceptOf.throw]
      · simp only [hc]
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · simp only [hlg, pure, Except.pure, ↓reduceIte]
          exact ih _ _ _
        · simp only [hlg, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
          exact ih _ _ _

private theorem forIn_loop2_eq (mach : ElfMach) (relocs : List ElfReloc)
    (seen : Std.HashMap String Bool) (glob : List ElfSymDef) :
    (forIn (m := Except String) relocs (seen, glob) fun r __s => do
      validateRelocMach mach r.kind
      if r.sym.isEmpty = true then do
        throw "Elf64: empty relocation symbol"
        if (!__s.fst.contains r.sym) = true then
          pure (ForInStep.yield (__s.fst.insert r.sym true,
            __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
        else pure (ForInStep.yield (__s.fst, __s.snd))
      else if (!__s.fst.contains r.sym) = true then
        pure (ForInStep.yield (__s.fst.insert r.sym true,
          __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
      else pure (ForInStep.yield (__s.fst, __s.snd))) =
      buildSymLoop2 mach relocs seen glob := by
  induction relocs generalizing seen glob with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoop2]
    cases hv : validateRelocMach mach r.kind with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [bind, Except.bind]
      by_cases he : r.sym.isEmpty = true
      · simp [he, throw, throwThe, MonadExceptOf.throw]
      · simp only [he]
        by_cases hc : seen.contains r.sym = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
          exact ih _ _
        · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte, pure, Except.pure]
          exact ih _ _

private theorem forIn_mapSyms_eq (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry) :
    (forIn (m := Except String) ms (st, ents) fun ms __s =>
      pure (ForInStep.yield ((__s.fst.intern ms.name).snd,
        __s.snd.push {
          stName := (__s.fst.intern ms.name).fst, stInfo := 0, stOther := 0, stShndx := 1,
          stValue := UInt64.ofNat ms.textOff, stSize := 0
        }))) =
      .ok (buildMapSymsLoop ms st ents) := by
  induction ms generalizing st ents with
  | nil => rfl
  | cons m rest ih =>
    rw [List.forIn_cons]
    simp only [buildMapSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _

private theorem forIn_indexedSyms_eq (mkEnt : ElfSymDef → Nat → SymEntry) (xs : List ElfSymDef)
    (st : StrTab) (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) xs (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push (mkEnt s (__s.fst.intern s.name).fst),
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop mkEnt xs st ents idxMap) := by
  induction xs generalizing st ents idxMap with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildIndexedSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _ _

private theorem forIn_localSyms_eq (ls : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) ls (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := symDefType s,
          stOther := if s.isHidden = true then 2 else 0,
          stShndx := symDefShndx s,
          stValue := UInt64.ofNat s.textOff,
          stSize := UInt64.ofNat s.size
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop mkLocalSymEntry ls st ents idxMap) :=
  forIn_indexedSyms_eq mkLocalSymEntry ls st ents idxMap

private theorem forIn_globalSyms_eq (gs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) gs (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := ((1 : UInt8) <<< 4) ||| symDefType s,
          stOther := if (s.isHidden && s.isDefined) = true then 2 else 0,
          stShndx := symDefShndx s,
          stValue := if s.isDefined = true then UInt64.ofNat s.textOff else 0,
          stSize := if s.isDefined = true then UInt64.ofNat s.size else 0
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop mkGlobalSymEntry gs st ents idxMap) :=
  forIn_indexedSyms_eq mkGlobalSymEntry gs st ents idxMap

private theorem forall_mem_snoc {α : Type} {P : α → Prop} {xs : List α} {x : α}
    (hxs : ∀ y ∈ xs, P y) (hx : P x) : ∀ y ∈ xs ++ [x], P y := by
  intro y hy
  rcases List.mem_append.mp hy with hl | hr
  · exact hxs y hl
  · rwa [List.mem_singleton.mp hr]

private theorem nodup_snoc_right {loc glob : List ElfSymDef} {s : ElfSymDef}
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hnotmem : s.name ∉ loc.map (·.name) ++ glob.map (·.name)) :
    (loc.map (·.name) ++ (glob ++ [s]).map (·.name)).Nodup := by
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [← List.append_assoc, List.nodup_append]
  refine ⟨hNodup, by simp, fun a ha b hb heq => ?_⟩
  subst heq; simp only [List.mem_singleton] at hb; subst hb; exact hnotmem ha

private theorem buildSymLoop1_inv (hasRodata : Bool) (textSize rodataSize : Nat)
    (syms : List ElfSymDef)
    (seen seen' : Std.HashMap String Bool) (loc glob loc' glob' : List ElfSymDef)
    (hSeen : ∀ x, seen.contains x = true ↔ x ∈ loc.map (·.name) ++ glob.map (·.name))
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hLoc : ∀ s ∈ loc, s.isDefined = true ∧ s.isGlobal = false)
    (hGlob : ∀ s ∈ glob, !(s.isDefined && !s.isGlobal) = true)
    (hSymNul : ∀ s ∈ syms, hasNulByte s.name = false)
    (hLocNul : ∀ s ∈ loc, hasNulByte s.name = false)
    (hGlobNul : ∀ s ∈ glob, hasNulByte s.name = false)
    (h : buildSymLoop1 hasRodata textSize rodataSize syms seen loc glob =
      .ok (seen', loc', glob')) :
    (∀ x, seen'.contains x = true ↔ x ∈ loc'.map (·.name) ++ glob'.map (·.name)) ∧
    (loc'.map (·.name) ++ glob'.map (·.name)).Nodup ∧
    (∀ s ∈ loc', s.isDefined = true ∧ s.isGlobal = false) ∧
    (∀ s ∈ glob', !(s.isDefined && !s.isGlobal) = true) ∧
    (∀ s ∈ syms, !s.name.isEmpty = true ∧
      (s.inRodata = true →
        hasRodata = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
        s.textOff + s.size ≤ rodataSize) ∧
      (s.isDefined = true → s.inRodata = false → s.textOff + s.size ≤ textSize) ∧
      ((s.isDefined && !s.isGlobal) = true → s ∈ loc') ∧
      ((s.isDefined && !s.isGlobal) = false → s ∈ glob')) ∧
    (∀ s ∈ loc, s ∈ loc') ∧ (∀ s ∈ glob, s ∈ glob') ∧
    (∀ s ∈ loc', hasNulByte s.name = false) ∧ (∀ s ∈ glob', hasNulByte s.name = false) := by
  induction syms generalizing seen loc glob with
  | nil =>
    simp only [buildSymLoop1, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hSeen, hNodup, hLoc, hGlob, fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ h => h, fun _ h => h, hLocNul, hGlobNul⟩
  | cons s rest ih =>
    simp only [buildSymLoop1] at h
    have hsNul := hSymNul s List.mem_cons_self
    have hrNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hSymNul t (List.mem_cons_of_mem _ ht)
    cases hv : validateSymDef hasRodata textSize rodataSize s with
    | error e => simp [hv, bind, Except.bind] at h
    | ok u =>
      simp only [hv, bind, Except.bind] at h
      have ⟨hne, hro, htx⟩ := validateSymDef_ok hv
      by_cases hc : seen.contains s.name = true
      · simp [hc] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have hnotmem : s.name ∉ loc.map (·.name) ++ glob.map (·.name) := by
          intro hm; exact hc ((hSeen s.name).mpr hm)
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · simp only [hlg, ↓reduceIte] at h
          have hSeen1 : ∀ x, (seen.insert s.name true).contains x = true ↔
              x ∈ (loc ++ [s]).map (·.name) ++ glob.map (·.name) := by
            intro x
            rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            grind
          have hNodup1 : ((loc ++ [s]).map (·.name) ++ glob.map (·.name)).Nodup := by
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [List.append_assoc, List.nodup_append]
            refine ⟨(List.nodup_append.mp hNodup).1, ?_, ?_⟩
            · rw [List.singleton_append, List.nodup_cons]
              refine ⟨fun hm => hnotmem (List.mem_append_right _ hm),
                (List.nodup_append.mp hNodup).2.1⟩
            · intro a ha b hb heq
              subst heq
              rw [List.singleton_append] at hb
              rcases List.mem_cons.mp hb with rfl | hbg
              · exact hnotmem (List.mem_append_left _ ha)
              · exact (List.nodup_append.mp hNodup).2.2 a ha a hbg rfl
          have hLoc1 := forall_mem_snoc hLoc (by
            simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hlg)
          have hLocNul1 := forall_mem_snoc hLocNul hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc1 hGlob hrNul hLocNul1 hGlobNul h
          refine ⟨r1, r2, r3, r4, ?_, fun x hx => r6 x (List.mem_append_left _ hx), r7, r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨hne, hro, htx,
              fun _ => r6 t (List.mem_append_right _ List.mem_cons_self),
              fun hf => absurd hlg (by simp [hf])⟩
          · exact r5 t htl
        · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ↓reduceIte] at h
          have hSeen1 : ∀ x, (seen.insert s.name true).contains x = true ↔
              x ∈ loc.map (·.name) ++ (glob ++ [s]).map (·.name) := by
            intro x
            rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            grind
          have hNodup1 := nodup_snoc_right hNodup hnotmem
          have hGlob1 : ∀ t ∈ glob ++ [s], !(t.isDefined && !t.isGlobal) = true :=
            forall_mem_snoc hGlob (by simp [hlg])
          have hGlobNul1 := forall_mem_snoc hGlobNul hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc hGlob1 hrNul hLocNul hGlobNul1 h
          refine ⟨r1, r2, r3, r4, ?_, r6, fun x hx => r7 x (List.mem_append_left _ hx), r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨hne, hro, htx, fun ht' => absurd ht' hlg,
              fun _ => r7 t (List.mem_append_right _ List.mem_cons_self)⟩
          · exact r5 t htl

private theorem buildSymLoop2_inv (mach : ElfMach) (relocs : List ElfReloc)
    (loc : List ElfSymDef) (seen seen' : Std.HashMap String Bool) (glob glob' : List ElfSymDef)
    (hSeen : ∀ x, seen.contains x = true ↔ x ∈ loc.map (·.name) ++ glob.map (·.name))
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hRelNul : ∀ r ∈ relocs, hasNulByte r.sym = false)
    (hGlobNul : ∀ s ∈ glob, hasNulByte s.name = false)
    (h : buildSymLoop2 mach relocs seen glob = .ok (seen', glob')) :
    (∀ x, seen'.contains x = true ↔ x ∈ loc.map (·.name) ++ glob'.map (·.name)) ∧
    (loc.map (·.name) ++ glob'.map (·.name)).Nodup ∧
    (∀ s ∈ glob, s ∈ glob') ∧
    (∀ s ∈ glob', hasNulByte s.name = false) ∧
    (∀ r ∈ relocs, validateRelocMach mach r.kind = .ok () ∧ !r.sym.isEmpty = true ∧
      r.sym ∈ loc.map (·.name) ++ glob'.map (·.name)) := by
  induction relocs generalizing seen glob with
  | nil =>
    simp only [buildSymLoop2, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hSeen, hNodup, fun _ hm => hm, hGlobNul,
      fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons r rest ih =>
    simp only [buildSymLoop2] at h
    have hr0 := hRelNul r List.mem_cons_self
    have hrRest : ∀ q ∈ rest, hasNulByte q.sym = false :=
      fun q hq => hRelNul q (List.mem_cons_of_mem _ hq)
    cases hv : validateRelocMach mach r.kind with
    | error e => simp [hv, bind, Except.bind] at h
    | ok u =>
      simp only [hv, bind, Except.bind] at h
      by_cases he : r.sym.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc : seen.contains r.sym = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have ⟨r1, r2, r3, rNul, r4⟩ := ih _ _ hSeen hNodup hrRest hGlobNul h
          refine ⟨r1, r2, r3, rNul, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | htl
          · refine ⟨hv, by simp [Bool.eq_false_iff.mpr he], ?_⟩
            rcases List.mem_append.mp ((hSeen q.sym).mp hc) with hl | hg
            · exact List.mem_append_left _ hl
            · rcases List.mem_map.mp hg with ⟨s, hs, hnm⟩
              exact List.mem_append_right _ (List.mem_map.mpr ⟨s, r3 s hs, hnm⟩)
          · exact r4 q htl
        · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h
          have hnotmem : r.sym ∉ loc.map (·.name) ++ glob.map (·.name) := by
            intro hm; exact hc ((hSeen r.sym).mpr hm)
          let uSym : ElfSymDef :=
            { name := r.sym, textOff := 0, isGlobal := true, isDefined := false }
          have hSeen1 : ∀ x, (seen.insert r.sym true).contains x = true ↔
              x ∈ loc.map (·.name) ++ (glob ++ [uSym]).map (·.name) := by
            intro x
            rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
            simp only [uSym, List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            grind
          have hNodup1 := nodup_snoc_right (s := uSym) hNodup hnotmem
          have hGlobNul1 : ∀ t ∈ glob ++ [uSym], hasNulByte t.name = false :=
            forall_mem_snoc (x := uSym) hGlobNul hr0
          have ⟨r1, r2, r3, rNul, r4⟩ := ih _ _ hSeen1 hNodup1 hrRest hGlobNul1 h
          refine ⟨r1, r2, fun s hs => r3 s (List.mem_append_left _ hs), rNul, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | htl
          · refine ⟨hv, by simp [Bool.eq_false_iff.mpr he], ?_⟩
            exact List.mem_append_right _
              (List.mem_map.mpr ⟨uSym, r3 uSym (List.mem_append_right _ List.mem_cons_self), rfl⟩)
          · exact r4 q htl

private theorem arr_getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : Nat}
    (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  have hi' : i < (a.push x).size := by rw [Array.size_push]; omega
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_push_lt hi]

private theorem arr_getElem!_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  have hi' : a.size < (a.push x).size := by rw [Array.size_push]; omega
  rw [getElem!_pos _ a.size hi', Array.getElem_push_eq]

private theorem buildMapSymsLoop_inv (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry)
    (hwf : StrTabWf st)
    (hLocal : ∀ i, i < ents.size → symBind ents[i]!.stInfo = 0 ∧
      ents[i]!.stName < st.bytes.size)
    (hNul : ∀ m ∈ ms, hasNulByte m.name = false) :
    let res := buildMapSymsLoop ms st ents
    StrTabWf res.1 ∧
    ents.size ≤ res.2.size ∧
    (∀ i, i < ents.size → res.2[i]! = ents[i]!) ∧
    (∀ i, i < res.2.size → symBind res.2[i]!.stInfo = 0 ∧
      res.2[i]!.stName < res.1.bytes.size) := by
  induction ms generalizing st ents with
  | nil => exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hLocal⟩
  | cons m rest ih =>
    dsimp only [buildMapSymsLoop]
    have hInt := strTab_intern_sound st m.name hwf (hNul m List.mem_cons_self)
    rcases hInt with ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩
    let e : SymEntry := {
      stName := (st.intern m.name).1, stInfo := 0, stOther := 0, stShndx := 1,
      stValue := UInt64.ofNat m.textOff, stSize := 0
    }
    have hLocal' : ∀ i (hi : i < (ents.push e).size),
        symBind (ents.push e)[i]!.stInfo = 0 ∧
        (ents.push e)[i]!.stName < (st.intern m.name).2.bytes.size := by
      intro i hi
      rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        refine ⟨(hLocal i hlt).1, ?_⟩
        rw [hbytes, ba_size_append]; have := (hLocal i hlt).2; omega
      · have heq : i = ents.size := by omega
        subst heq
        rw [arr_getElem!_push_eq]
        exact ⟨by dsimp only [symBind, e]; rfl,
          by show (st.intern m.name).1 < _; have := hcstr.1; omega⟩
    have ⟨r1, r2, r3, r4⟩ := ih (st.intern m.name).2 (ents.push e) hwf' hLocal'
      (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    refine ⟨r1, ?_, ?_, r4⟩
    · change ents.size ≤ (buildMapSymsLoop rest (st.intern m.name).2 (ents.push e)).2.size
      rw [Array.size_push] at r2; omega
    · intro i hi
      change (buildMapSymsLoop rest (st.intern m.name).2 (ents.push e)).2[i]! = ents[i]!
      rw [r3 i (by rw [Array.size_push]; omega), arr_getElem!_push_lt _ _ hi]

private theorem buildIndexedSymsLoop_grow (mkEnt : ElfSymDef → Nat → SymEntry)
    (xs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (hwf : StrTabWf st)
    (hNul : ∀ s ∈ xs, hasNulByte s.name = false) :
    ∃ tail, (buildIndexedSymsLoop mkEnt xs st ents idxMap).1.bytes = st.bytes ++ tail := by
  induction xs generalizing st ents idxMap with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm⟩
  | cons t ts ih =>
    dsimp only [buildIndexedSymsLoop]
    have ⟨hw1, _, ⟨tl1, hb1⟩, _⟩ := strTab_intern_sound st t.name hwf (hNul t List.mem_cons_self)
    have ⟨tl2, hb2⟩ := ih (st.intern t.name).2 (ents.push (mkEnt t (st.intern t.name).1))
      (idxMap.insert t.name ents.size) hw1 (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    exact ⟨tl1 ++ tl2, by rw [hb2, hb1, ba_append_assoc]⟩

private theorem buildIndexedSymsLoop_inv (mkEnt : ElfSymDef → Nat → SymEntry) (bindVal : UInt8)
    (hName : ∀ s off, (mkEnt s off).stName = off)
    (hBind : ∀ s off, symBind (mkEnt s off).stInfo = bindVal)
    (xs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (baseIdx : Nat)
    (hPos : 0 < ents.size) (hBase : baseIdx ≤ ents.size) (hwf : StrTabWf st)
    (hEnts : ∀ i, i < ents.size → ents[i]!.stName < st.bytes.size ∧
      (baseIdx ≤ i → symBind ents[i]!.stInfo = bindVal))
    (hMap : ∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < ents.size)
    (hNul : ∀ s ∈ xs, hasNulByte s.name = false)
    (hNodup : (xs.map (·.name)).Nodup) :
    let res := buildIndexedSymsLoop mkEnt xs st ents idxMap
    StrTabWf res.1 ∧
    ents.size ≤ res.2.1.size ∧
    (∀ i, i < ents.size → res.2.1[i]! = ents[i]!) ∧
    (∀ i, i < res.2.1.size → res.2.1[i]!.stName < res.1.bytes.size ∧
      (baseIdx ≤ i → symBind res.2.1[i]!.stInfo = bindVal)) ∧
    (∀ nm idx, res.2.2.get? nm = some idx → 0 < idx ∧ idx < res.2.1.size) ∧
    (∀ s ∈ xs, ∃ idx off, ents.size ≤ idx ∧ idx < res.2.1.size ∧
      res.2.2.get? s.name = some idx ∧
      res.2.1[idx]! = mkEnt s off ∧
      HasCStrAt res.1.bytes res.2.1[idx]!.stName s.name) ∧
    (∀ nm idx, idxMap.get? nm = some idx → nm ∉ xs.map (·.name) →
      res.2.2.get? nm = some idx) := by
  induction xs generalizing st ents idxMap with
  | nil =>
    exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hEnts, hMap,
      fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ hg _ => hg⟩
  | cons s rest ih =>
    dsimp only [buildIndexedSymsLoop]
    have ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩ :=
      strTab_intern_sound st s.name hwf (hNul s List.mem_cons_self)
    have ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
    let off := (st.intern s.name).1
    let st' := (st.intern s.name).2
    let e := mkEnt s off
    have hEnts' : ∀ i, i < (ents.push e).size →
        (ents.push e)[i]!.stName < st'.bytes.size ∧
        (baseIdx ≤ i → symBind (ents.push e)[i]!.stInfo = bindVal) := by
      intro i hi; rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        exact ⟨by rw [hbytes, ba_size_append]; have := (hEnts i hlt).1; omega, (hEnts i hlt).2⟩
      · have heq : i = ents.size := by omega
        subst heq; rw [arr_getElem!_push_eq]
        exact ⟨by dsimp only [e, off, st']; rw [hName]; have := hcstr.1; omega,
          fun _ => hBind s off⟩
    have hMap' : ∀ nm idx, (idxMap.insert s.name ents.size).get? nm = some idx →
        0 < idx ∧ idx < (ents.push e).size := by
      intro nm idx hg; rw [Std.HashMap.get?_insert] at hg
      split at hg
      · injection hg with h; subst h; rw [Array.size_push]; omega
      · have := hMap nm idx hg; rw [Array.size_push]; omega
    have hRestNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hNul t (List.mem_cons_of_mem _ ht)
    have ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
      ih st' (ents.push e) (idxMap.insert s.name ents.size)
        (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)
        hwf' hEnts' hMap' hRestNul hRestNodup
    have ⟨tl2, htl2⟩ := buildIndexedSymsLoop_grow mkEnt rest st' (ents.push e)
      (idxMap.insert s.name ents.size) hwf' hRestNul
    refine ⟨r1, by rw [Array.size_push] at r2; exact Nat.le_of_lt r2,
      fun i hi => by rw [r3 i (by rw [Array.size_push]; omega), arr_getElem!_push_lt _ _ hi],
      r4, r5, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · have hltSz : ents.size < (ents.push e).size := by rw [Array.size_push]; omega
        have hAt : (buildIndexedSymsLoop mkEnt rest st' (ents.push e)
            (idxMap.insert t.name ents.size)).2.1[ents.size]! = e := by
          rw [r3 ents.size hltSz, arr_getElem!_push_eq]
        refine ⟨ents.size, off, Nat.le_refl _, Nat.lt_of_lt_of_le hltSz r2,
          r7 t.name ents.size (by rw [Std.HashMap.get?_insert]; simp) hNotInRest, hAt, ?_⟩
        rw [hAt, hName, htl2]; exact hasCStrAt_append hcstr
      · rcases r6 t htl with ⟨idx, off', hge', hlt', hget', hent', hcstr'⟩
        exact ⟨idx, off', by rw [Array.size_push] at hge'; omega, hlt', hget', hent', hcstr'⟩
    · intro nm idx hg hnm
      have hne : s.name ≠ nm := fun heq => hnm (by simp [heq])
      refine r7 nm idx ?_ (fun hm => hnm (List.mem_cons_of_mem _ hm))
      rw [Std.HashMap.get?_insert]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hg

private theorem symMatchesDef_mkLocal {s : ElfSymDef} (off : Nat)
    (hDef : s.isDefined = true) (hGlob : s.isGlobal = false) :
    SymMatchesDef s (mkLocalSymEntry s off) := by
  unfold SymMatchesDef mkLocalSymEntry symBind symType
  simp only [hDef, hGlob, Bool.not_false, Bool.and_self, ↓reduceIte]
  cases hf : s.isFunc <;> cases hr : s.inRodata <;> cases hh : s.isHidden <;>
    simp [symDefType, hDef, hf, hr] <;> decide

private theorem symMatchesDef_mkGlobal {s : ElfSymDef} (off : Nat)
    (hlgf : (s.isDefined && !s.isGlobal) = false) :
    SymMatchesDef s (mkGlobalSymEntry s off) := by
  unfold SymMatchesDef mkGlobalSymEntry symBind symType
  simp only [hlgf, Bool.false_eq_true, ↓reduceIte]
  cases hf : s.isFunc <;> cases hr : s.inRodata <;> cases hd : s.isDefined <;>
    cases hh : s.isHidden <;> simp [symDefType, hf, hr, hd] <;> decide

/-- Complete structural soundness of `buildSymTab`. -/
theorem buildSymTab_sound (inp : Elf64Input) (entries : Array SymEntry) (shInfo : Nat)
    (strtab : StrTab) (idxMap : Std.HashMap String Nat)
    (h : buildSymTab inp = .ok (entries, shInfo, strtab, idxMap)) :
    StrTabWf strtab ∧
    0 < shInfo ∧ shInfo ≤ entries.size ∧
    entries[0]! = { stName := 0, stInfo := 0, stOther := 0, stShndx := 0,
                    stValue := 0, stSize := 0 } ∧
    (∀ i, i < shInfo → symBind entries[i]!.stInfo = 0) ∧
    (∀ i, shInfo ≤ i → i < entries.size → symBind entries[i]!.stInfo = 1) ∧
    (∀ i, i < entries.size → entries[i]!.stName < strtab.bytes.size) ∧
    (∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < entries.size) ∧
    (∀ s ∈ inp.syms, !s.name.isEmpty = true ∧ hasNulByte s.name = false ∧
      ∃ idx < entries.size, idxMap.get? s.name = some idx ∧
        ((s.isDefined && !s.isGlobal) = true → idx < shInfo) ∧
        ((s.isDefined && !s.isGlobal) = false → shInfo ≤ idx) ∧
        SymMatchesDef s entries[idx]! ∧
        HasCStrAt strtab.bytes entries[idx]!.stName s.name) ∧
    (∀ r ∈ inp.relocs, validateRelocMach inp.mach r.kind = .ok () ∧
      !r.sym.isEmpty = true ∧ hasNulByte r.sym = false ∧
      ∃ idx, 0 < idx ∧ idx < entries.size ∧ idxMap.get? r.sym = some idx ∧
        HasCStrAt strtab.bytes entries[idx]!.stName r.sym) ∧
    (∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size) ∧
    (∀ s ∈ inp.syms, s.inRodata = true →
      inp.rodata.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ inp.rodata.size) ∧
    (∀ s ∈ inp.syms,
      s.isDefined = true → s.inRodata = false → s.textOff + s.size ≤ inp.text.size) ∧
    entries.size < 4294967296 ∧ strtab.bytes.size < 4294967296 := by
  unfold buildSymTab at h
  by_cases hsn : (inp.syms.any (fun s => hasNulByte s.name)) = true
  · simp [hsn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hsn, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hrn : (inp.relocs.any (fun r => hasNulByte r.sym)) = true
  · simp [hrn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hrn, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hmn :
      (inp.mapSyms.any (fun ms =>
        ms.name.isEmpty || hasNulByte ms.name || ms.textOff > inp.text.size)) = true
  · simp [hmn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hmn, Bool.false_eq_true, ↓reduceIte] at h
  have hSymNul : ∀ s ∈ inp.syms, hasNulByte s.name = false := by
    intro s hs; exact Bool.eq_false_iff.mpr fun ht => hsn (List.any_eq_true.mpr ⟨s, hs, ht⟩)
  have hRelNul : ∀ r ∈ inp.relocs, hasNulByte r.sym = false := by
    intro r hr; exact Bool.eq_false_iff.mpr fun ht => hrn (List.any_eq_true.mpr ⟨r, hr, ht⟩)
  have hMapOk : ∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size := by
    intro ms hms
    refine ⟨Bool.eq_false_iff.mpr fun ht =>
        hmn (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩),
      Bool.eq_false_iff.mpr fun ht =>
        hmn (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩),
      Nat.le_of_not_lt fun hgt =>
        hmn (List.any_eq_true.mpr ⟨ms, hms, by simp [hgt]⟩)⟩
  simp only [forIn_loop1_eq, forIn_loop2_eq, forIn_mapSyms_eq, forIn_localSyms_eq,
    forIn_globalSyms_eq] at h
  cases hl1 : buildSymLoop1 (!inp.rodata.isEmpty) inp.text.size inp.rodata.size
      inp.syms {} [] [] with
  | error e => simp [hl1, bind, Except.bind] at h
  | ok p1 =>
    rcases p1 with ⟨seen1, loc, glob1⟩
    simp only [hl1, bind, Except.bind] at h
    cases hl2 : buildSymLoop2 inp.mach inp.relocs seen1 glob1 with
    | error e => simp [hl2] at h
    | ok p2 =>
      rcases p2 with ⟨seen2, glob2⟩
      simp only [hl2, pure, Except.pure] at h
      let initEnts : Array SymEntry :=
        if inp.emitTextSectionSym then
          #[{ stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 },
            { stName := 0, stInfo := 3, stOther := 0, stShndx := 1, stValue := 0, stSize := 0 }]
        else
          #[{ stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 }]
      have hU32 :
          (let r1 := buildMapSymsLoop inp.mapSyms StrTab.empty initEnts
           let r2 := buildIndexedSymsLoop mkLocalSymEntry loc r1.1 r1.2 {}
           let r3 := buildIndexedSymsLoop mkGlobalSymEntry glob2 r2.1 r2.2.1 r2.2.2
           (r3.2.1.size < 4294967296 ∧ r3.1.bytes.size < 4294967296) ∧
           (r3.2.1, r2.2.1.size, r3.1, r3.2.2) = (entries, shInfo, strtab, idxMap)) := by
        cases hts : inp.emitTextSectionSym <;>
          simp only [initEnts, hts, Bool.false_eq_true, ↓reduceIte] at h ⊢
        all_goals
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · rename_i hge
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hge
            exact ⟨hge, Except.ok.inj h⟩
      rcases hU32 with ⟨⟨hEntLt, hStrLt⟩, hEqFinal⟩
      simp only [Prod.mk.injEq] at hEqFinal
      rcases hEqFinal with ⟨rfl, rfl, rfl, rfl⟩
      have ⟨hSeen1, hNodup1, hLoc1, _, hSyms1, _, _, hLocNul1, hGlobNul1⟩ :=
        buildSymLoop1_inv (!inp.rodata.isEmpty) inp.text.size inp.rodata.size inp.syms
          {} seen1 [] [] loc glob1
          (fun x => by simp) List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
          hSymNul (fun _ hm => by cases hm) (fun _ hm => by cases hm) hl1
      have ⟨_, hNodup2, hGlobSub, hGlobNul2, hRels2⟩ :=
        buildSymLoop2_inv inp.mach inp.relocs loc seen1 seen2 glob1 glob2
          hSeen1 hNodup1 hRelNul hGlobNul1 hl2
      have hLocNodup : (loc.map (·.name)).Nodup := (List.nodup_append.mp hNodup2).1
      have hGlobNodup : (glob2.map (·.name)).Nodup := (List.nodup_append.mp hNodup2).2.1
      have hDisj : ∀ nm, nm ∈ loc.map (·.name) → nm ∉ glob2.map (·.name) :=
        fun nm hl hg => (List.nodup_append.mp hNodup2).2.2 nm hl nm hg rfl
      have hInitSz : 0 < initEnts.size := by
        cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
      have hInit0 : initEnts[0]! =
          { stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 } := by
        cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
      have hInitLocal : ∀ i, i < initEnts.size → symBind initEnts[i]!.stInfo = 0 ∧
          initEnts[i]!.stName < StrTab.empty.bytes.size := by
        have hStSz : 0 < StrTab.empty.bytes.size := strTab_empty_wf.1
        cases hts : inp.emitTextSectionSym <;> intro i hi <;> simp [initEnts, hts] at hi
        · subst hi; exact ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
        · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            exact ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
      have ⟨hwfM, hSzM, hPresM, hLocM⟩ := buildMapSymsLoop_inv inp.mapSyms StrTab.empty initEnts
        strTab_empty_wf hInitLocal (fun ms hms => (hMapOk ms hms).2.1)
      let r1 := buildMapSymsLoop inp.mapSyms StrTab.empty initEnts
      have hPosM : 0 < r1.2.size := by dsimp only [r1]; omega
      have ⟨hwfL, hSzL, hPresL, hLocL, hMapL, hSymsL, _⟩ :=
        buildIndexedSymsLoop_inv mkLocalSymEntry 0 (fun _ _ => rfl)
          (fun s _ => by
            unfold symBind mkLocalSymEntry symDefType; dsimp only
            cases s.isDefined <;> cases s.isFunc <;> cases s.inRodata <;> decide)
          loc r1.1 r1.2 {} 0 hPosM (Nat.zero_le _) hwfM
          (fun i hi => ⟨(hLocM i hi).2, fun _ => (hLocM i hi).1⟩)
          (fun _ _ hg => by simp at hg) hLocNul1 hLocNodup
      let r2 := buildIndexedSymsLoop mkLocalSymEntry loc r1.1 r1.2 {}
      have hPosL : 0 < r2.2.1.size := by dsimp only [r2]; omega
      have ⟨hwfG, hSzG, hPresG, hEntsG, hMapG, hSymsG, hPresIdxG⟩ :=
        buildIndexedSymsLoop_inv mkGlobalSymEntry 1 (fun _ _ => rfl)
          (fun s _ => by
            unfold symBind mkGlobalSymEntry symDefType; dsimp only
            cases s.isDefined <;> cases s.isFunc <;> cases s.inRodata <;> decide)
          glob2 r2.1 r2.2.1 r2.2.2 r2.2.1.size hPosL (Nat.le_refl _) hwfL
          (fun i hi => ⟨(hLocL i hi).1, fun hge => by omega⟩) hMapL hGlobNul2 hGlobNodup
      have ⟨tlG, htlG⟩ :=
        buildIndexedSymsLoop_grow mkGlobalSymEntry glob2 r2.1 r2.2.1 r2.2.2 hwfL hGlobNul2
      dsimp only [r1, r2] at hSzM hSzL hSzG hPresM hPresL hPresG hLocM hLocL hEntsG hMapL hMapG ⊢
      dsimp only [r1, r2] at hSymsL hSymsG hPresIdxG htlG
      refine ⟨hwfG, by omega, hSzG, ?_,
        fun i hi => by rw [hPresG i hi]; exact (hLocL i hi).2 (Nat.zero_le _),
        fun i hge hlt => (hEntsG i hlt).2 hge,
        fun i hlt => (hEntsG i hlt).1, hMapG, ?_, ?_, hMapOk,
        fun s hs hro => by
          have ht := (hSyms1 s hs).2.1 hro
          exact ⟨by simpa using ht.1, ht.2⟩,
        fun s hs hd hn => (hSyms1 s hs).2.2.1 hd hn,
        hEntLt, hStrLt⟩
      · rw [hPresG 0 (by omega), hPresL 0 (by omega), hPresM 0 hInitSz, hInit0]
      · intro s hs
        have ⟨hne, _, _, hInLoc, hInGlob⟩ := hSyms1 s hs
        refine ⟨hne, hSymNul s hs, ?_⟩
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · have hsl := hInLoc hlg
          rcases hSymsL s hsl with ⟨idx, off, _, hidxL, hgetL, hentL, hcstrL⟩
          have ⟨hsDef, hsGlob⟩ := hLoc1 s hsl
          refine ⟨idx, by omega,
            hPresIdxG s.name idx hgetL (hDisj s.name (List.mem_map.mpr ⟨s, hsl, rfl⟩)),
            fun _ => hidxL, fun hf => absurd hlg (by simp [hf]), ?_, ?_⟩
          · rw [hPresG idx hidxL, hentL]; exact symMatchesDef_mkLocal off hsDef hsGlob
          · rw [hPresG idx hidxL, htlG]; exact hasCStrAt_append hcstrL
        · have hlgf := Bool.eq_false_iff.mpr hlg
          rcases hSymsG s (hGlobSub s (hInGlob hlgf)) with ⟨idx, off, hge, hlt, hgetG, hentG, hcG⟩
          exact ⟨idx, hlt, hgetG, fun ht => absurd ht hlg, fun _ => hge,
            hentG ▸ symMatchesDef_mkGlobal off hlgf, hcG⟩
      · intro r hr
        have ⟨hv, hne, hmem⟩ := hRels2 r hr
        refine ⟨hv, hne, hRelNul r hr, ?_⟩
        rcases List.mem_append.mp hmem with hml | hmg
        · rcases List.mem_map.mp hml with ⟨s, hsl, hnm⟩
          rcases hSymsL s hsl with ⟨idx, _, hgeM, hidxL, hgetL, _, hcstrL⟩
          refine ⟨idx, by omega, by omega,
            hnm ▸ hPresIdxG s.name idx hgetL (hDisj s.name (hnm ▸ hml)), ?_⟩
          rw [← hnm, hPresG idx hidxL, htlG]; exact hasCStrAt_append hcstrL
        · rcases List.mem_map.mp hmg with ⟨s, hsg, hnm⟩
          rcases hSymsG s hsg with ⟨idx, _, hge, hlt, hgetG, _, hcstrG⟩
          exact ⟨idx, by omega, hlt, hnm ▸ hgetG, hnm ▸ hcstrG⟩

/-! ## 6. Serialization Loop Lemmas (`.rela.text`, `.symtab`, `shdrs`) -/

private def serializeRelasLoop (textSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) : Except String ByteArray :=
  match relocs with
  | [] => .ok acc
  | r :: rest =>
    if r.offset + 4 > textSize then
      .error s!"Elf64: reloc slot [{r.offset}, {r.offset + 4}) exceeds .text size {textSize}"
    else
      match idxMap.get? r.sym with
      | none => .error s!"Elf64: missing symbol index for '{r.sym}'"
      | some symIdx =>
        let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        let acc' := acc
          |> (pushU64LE · (UInt64.ofNat r.offset))
          |> (pushU64LE · rInfo)
          |> (pushI64LE · r.addend)
        serializeRelasLoop textSize idxMap rest acc'

private theorem forIn_relas_eq (textSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) :
    (forIn (m := Except String) relocs acc fun r __s =>
      if r.offset + 4 > textSize then do
        throw s!"Elf64: reloc slot [{r.offset}, {r.offset + 4}) exceeds .text size {textSize}"
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)
      else
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)) =
      serializeRelasLoop textSize idxMap relocs acc := by
  induction relocs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [serializeRelasLoop]
    by_cases ho : r.offset + 4 > textSize
    · simp [ho, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [ho, ↓reduceIte]
      cases hg : idxMap.get? r.sym with
      | none => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | some symIdx =>
        simp only [pure, Except.pure, bind, Except.bind]
        exact ih _

private theorem serializeRelasLoop_sound (textSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc out : ByteArray)
    (h : serializeRelasLoop textSize idxMap relocs acc = .ok out) :
    ∃ tail, out = acc ++ tail ∧ tail.size = 24 * relocs.length ∧
      ∀ (j : Nat) (hj : j < relocs.length),
        let r := relocs[j]
        r.offset + 4 ≤ textSize ∧
        ∃ symIdx, idxMap.get? r.sym = some symIdx ∧
          let rInfo : UInt64 :=
            (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
          RelaEntryAt tail (24 * j) (UInt64.ofNat r.offset) rInfo r.addend := by
  induction relocs generalizing acc with
  | nil =>
    simp only [serializeRelasLoop, Except.ok.injEq] at h
    subst h
    exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun j hj => by simp at hj⟩
  | cons r rest ih =>
    simp only [serializeRelasLoop] at h
    by_cases ho : r.offset + 4 > textSize
    · simp [ho] at h
    · simp only [ho, ↓reduceIte] at h
      cases hg : idxMap.get? r.sym with
      | none => simp only [hg] at h; cases h
      | some symIdx =>
        simp only [hg] at h
        let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        let entry := encodeRelaEntry (UInt64.ofNat r.offset) rInfo r.addend
        have hstep : pushI64LE (pushU64LE (pushU64LE acc (UInt64.ofNat r.offset)) rInfo)
            r.addend = acc ++ entry := by
          unfold entry encodeRelaEntry; dsimp only
          rw [pushU64LE_eq_append acc, pushU64LE_eq_append (acc ++ _),
            pushI64LE_eq_append (_ ++ _),
            pushU64LE_eq_append (pushU64LE ByteArray.empty _),
            pushI64LE_eq_append (_ ++ _)]
          simp only [ba_append_assoc]
        rw [hstep] at h
        rcases ih (acc ++ entry) h with ⟨tail, hout, htsz, hrest⟩
        have hesz : entry.size = 24 := encodeRelaEntry_size _ _ _
        refine ⟨entry ++ tail, by rw [hout, ba_append_assoc], ?_, ?_⟩
        · rw [ba_size_append, hesz, htsz, List.length_cons]; omega
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            refine ⟨by omega, symIdx, hg, ?_⟩
            refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
            rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left (by omega)]
            simpa [hesz] using ba_extract_self entry
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            have ⟨ho', sym', hg', hre⟩ := hrest j' hj'
            refine ⟨ho', sym', hg', ?_⟩
            rcases hre with ⟨hsz', hext'⟩
            refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
            rw [ba_extract_append_right (by rw [hesz]; omega)]
            have h1 : 24 * (j' + 1) - entry.size = 24 * j' := by rw [hesz]; omega
            have h2 : 24 * (j' + 1) + 24 - entry.size = 24 * j' + 24 := by rw [hesz]; omega
            rw [h1, h2]
            exact hext'

private def serializeRecordsLoop {α : Type} (pushFn : ByteArray → α → ByteArray)
    (xs : List α) (acc : ByteArray) : ByteArray :=
  match xs with
  | [] => acc
  | x :: rest => serializeRecordsLoop pushFn rest (pushFn acc x)

private theorem forIn_records_eq {α : Type} (pushFn : ByteArray → α → ByteArray)
    (arr : Array α) (acc : ByteArray) :
    (forIn (m := Except String) arr acc fun x b => pure (ForInStep.yield (pushFn b x))) =
      .ok (serializeRecordsLoop pushFn arr.toList acc) := by
  have hlist : ∀ (xs : List α) (a : ByteArray),
      (forIn (m := Except String) xs a fun x b => pure (ForInStep.yield (pushFn b x))) =
        .ok (serializeRecordsLoop pushFn xs a) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro a; rw [List.forIn_cons]
      simp only [serializeRecordsLoop, pure, Except.pure, bind, Except.bind]; exact ih _
  rw [← Array.forIn_toList]; exact hlist arr.toList acc

private theorem serializeRecordsLoop_sound {α : Type} (pushFn : ByteArray → α → ByteArray)
    (stride : Nat) (hApp : ∀ b x, pushFn b x = b ++ pushFn ByteArray.empty x)
    (hSz : ∀ x, (pushFn ByteArray.empty x).size = stride)
    (xs : List α) (acc : ByteArray) :
    ∃ tail, serializeRecordsLoop pushFn xs acc = acc ++ tail ∧
      tail.size = stride * xs.length ∧
      ∀ (i : Nat) (hi : i < xs.length),
        stride * i + stride ≤ tail.size ∧
        tail.extract (stride * i) (stride * i + stride) = pushFn ByteArray.empty xs[i] := by
  induction xs generalizing acc with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun _ hi => by simp at hi⟩
  | cons x rest ih =>
    simp only [serializeRecordsLoop, hApp acc x]
    rcases ih (acc ++ pushFn ByteArray.empty x) with ⟨tail, hout, htsz, hrest⟩
    have hxsz := hSz x
    refine ⟨pushFn ByteArray.empty x ++ tail, by rw [hout, ba_append_assoc],
      by rw [ba_size_append, hxsz, htsz, List.length_cons, Nat.mul_succ]; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨by rw [ba_size_append, hxsz]; omega, ?_⟩
      rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left (by omega)]
      simpa [hxsz] using ba_extract_self (pushFn ByteArray.empty x)
    | succ i' =>
      rcases hrest i' (by simp at hi; omega) with ⟨hsz', hext'⟩
      have hmul : stride * (i' + 1) = stride * i' + stride := Nat.mul_succ stride i'
      refine ⟨by rw [ba_size_append, hxsz, hmul]; omega, ?_⟩
      rw [ba_extract_append_right (by rw [hxsz, hmul]; omega)]
      have h1 : stride * (i' + 1) - (pushFn ByteArray.empty x).size = stride * i' := by
        rw [hxsz, hmul]; omega
      have h2 : stride * (i' + 1) + stride - (pushFn ByteArray.empty x).size =
          stride * i' + stride := by rw [hxsz, hmul]; omega
      rw [h1, h2]; exact hext'

private theorem forIn_syms_eq (ents : Array SymEntry) (acc : ByteArray) :
    (forIn (m := Except String) ents acc fun e symBytes =>
      pure (ForInStep.yield (pushSymEntry symBytes e))) =
      .ok (serializeRecordsLoop pushSymEntry ents.toList acc) :=
  forIn_records_eq pushSymEntry ents acc

private theorem forIn_shdrs_eq (shdrs : Array Shdr) (acc : ByteArray) :
    (forIn (m := Except String) shdrs acc fun sh body =>
      pure (ForInStep.yield (pushShdr body sh))) =
      .ok (serializeRecordsLoop pushShdr shdrs.toList acc) :=
  forIn_records_eq pushShdr shdrs acc

/-! ## 7. Master ELF64 `ET_REL` Soundness Theorems -/

/-- Complete verified layout record for an ELF64 `ET_REL` object emitted by `serializeElf64`. -/
structure Elf64SoundWitness (inp : Elf64Input) (elf : ByteArray) where
  shnum : Nat
  shstrtabIdx : Nat
  shoff : Nat
  rodataOff : Nat
  relaOff : Nat
  symOff : Nat
  strOff : Nat
  shstrOff : Nat
  symEntries : Array SymEntry
  symShInfo : Nat
  strtabBytes : ByteArray
  shstrBytes : ByteArray
  shdrs : Array Shdr
  /-- Section count (`7` without `.rodata`, `8` with `.rodata`). -/
  shnum_eq : shnum = if inp.rodata.isEmpty then 7 else 8
  shstrtabIdx_eq : shstrtabIdx = shnum - 1
  shdrs_size : shdrs.size = shnum
  /-- Exact 8-byte-aligned section header table terminating `elf`. -/
  shoff_align : shoff % 8 = 0
  elf_size : elf.size = shoff + 64 * shnum
  /-- Exact ELF64 `ET_REL` header at `[0, 64)`. -/
  ehdr_ident : elf.extract 0 16 = elf64Ident
  ehdr_type : readU16LE elf 16 = 1
  ehdr_mach : readU16LE elf 18 = elfMachineCode inp.mach
  ehdr_version : readU32LE elf 20 = 1
  ehdr_entry : readU64LE elf 24 = 0
  ehdr_phoff : readU64LE elf 32 = 0
  ehdr_shoff : readU64LE elf 40 = UInt64.ofNat shoff
  ehdr_ehsize : readU16LE elf 52 = 64
  ehdr_phentsize : readU16LE elf 54 = 0
  ehdr_phnum : readU16LE elf 56 = 0
  ehdr_shentsize : readU16LE elf 58 = 64
  ehdr_shnum : readU16LE elf 60 = shnum
  ehdr_shstrndx : readU16LE elf 62 = shstrtabIdx
  /-- Exact `.text` byte embedding at `[64, 64 + inp.text.size)` and validated `.text` alignment. -/
  text_align_pow2 : isPow2Nat inp.textAlign = true
  text_align_le_64 : inp.textAlign ≤ 64
  text_off_align : 64 % inp.textAlign = 0
  text_bounds : 64 + inp.text.size ≤ shoff
  text_exact : elf.extract 64 (64 + inp.text.size) = inp.text
  /-- Optional `.rodata` (`shdrs[2]`): power-of-2 alignment, read-only `SHF_ALLOC`, verbatim. -/
  rodata_align_pow2 : inp.rodata.isEmpty = false → isPow2Nat inp.rodataAlign = true
  rodata_bounds :
    inp.rodata.isEmpty = false →
    64 + inp.text.size ≤ rodataOff ∧ rodataOff + inp.rodata.size ≤ relaOff
  rodata_off_align : inp.rodata.isEmpty = false → rodataOff % max 8 inp.rodataAlign = 0
  rodata_exact :
    inp.rodata.isEmpty = false → elf.extract rodataOff (rodataOff + inp.rodata.size) = inp.rodata
  rodata_shdr :
    inp.rodata.isEmpty = false →
    shdrs[2]! =
      { shName := shdrs[2]!.shName, shType := 1, shFlags := 2, shAddr := 0,
        shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.rodataAlign),
        shEntSize := 0 }
  /-- Every section header `i < shnum` is serialized verbatim at `shoff + 64 * i`. -/
  shdr_at : ∀ i (hi : i < shdrs.size), ShdrAt elf (shoff + 64 * i) shdrs[i]
  /-- `.text` section header (`shdrs[1]`): `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR` (W^X). -/
  text_shdr :
    shdrs[1]! =
      { shName := shdrs[1]!.shName, shType := 1, shFlags := 6, shAddr := 0,
        shOffset := 64, shSize := UInt64.ofNat inp.text.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
        shEntSize := 0 }
  /-- `.note.GNU-stack` section has `shFlags = 0` (non-executable stack) and `shSize = 0`. -/
  note_nx_stack :
    let noteIdx := if inp.rodata.isEmpty then 2 else 3
    shdrs[noteIdx]!.shType = 1 ∧ shdrs[noteIdx]!.shFlags = 0 ∧ shdrs[noteIdx]!.shSize = 0
  /-- `.rela.text` section header and exact 24-byte `Elf64_Rela` entries. -/
  rela_shdr :
    let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    shdrs[relaIdx]!.shType = 4 ∧
    shdrs[relaIdx]!.shFlags = 0x40 ∧
    shdrs[relaIdx]!.shOffset = UInt64.ofNat relaOff ∧
    shdrs[relaIdx]!.shSize = UInt64.ofNat (24 * inp.relocs.length) ∧
    shdrs[relaIdx]!.shLink = symtabIdx ∧
    shdrs[relaIdx]!.shInfo = 1 ∧
    shdrs[relaIdx]!.shEntSize = 24
  rela_bounds : relaOff + 24 * inp.relocs.length ≤ symOff
  rela_entries :
    ∀ (j : Nat) (hj : j < inp.relocs.length),
      let r := inp.relocs[j]
      r.offset + 4 ≤ inp.text.size ∧
      validateRelocMach inp.mach r.kind = .ok () ∧
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName r.sym ∧
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  /-- `.symtab` section header, `STN_UNDEF`, `STB_LOCAL` before `STB_GLOBAL` ABI invariant. -/
  sym_shdr :
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    let strtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 3
    shdrs[symtabIdx]!.shType = 2 ∧
    shdrs[symtabIdx]!.shOffset = UInt64.ofNat symOff ∧
    shdrs[symtabIdx]!.shSize = UInt64.ofNat (24 * symEntries.size) ∧
    shdrs[symtabIdx]!.shLink = strtabIdx ∧
    shdrs[symtabIdx]!.shInfo = symShInfo ∧
    shdrs[symtabIdx]!.shEntSize = 24
  sym_bounds : symOff + 24 * symEntries.size = strOff
  sym_shinfo_bounds : 0 < symShInfo ∧ symShInfo ≤ symEntries.size
  sym_undef0 :
    symEntries[0]! = { stName := 0, stInfo := 0, stOther := 0, stShndx := 0,
                       stValue := 0, stSize := 0 }
  sym_local_lt : ∀ i, i < symShInfo → symBind symEntries[i]!.stInfo = 0
  sym_global_ge : ∀ i, symShInfo ≤ i → i < symEntries.size → symBind symEntries[i]!.stInfo = 1
  sym_entry_at : ∀ i (hi : i < symEntries.size), SymEntryAt elf (symOff + 24 * i) symEntries[i]
  /-- `.strtab` section bytes embedded verbatim at `[strOff, strOff + strtabBytes.size)`. -/
  str_bounds : strOff + strtabBytes.size = shstrOff
  str_exact : elf.extract strOff (strOff + strtabBytes.size) = strtabBytes
  /-- Every declared `s ∈ inp.syms` appears in `.symtab` with exact fields and `.strtab` name. -/
  sym_def_present :
    ∀ s ∈ inp.syms,
      ∃ idx < symEntries.size,
        ((s.isDefined && !s.isGlobal) = true → idx < symShInfo) ∧
        ((s.isDefined && !s.isGlobal) = false → symShInfo ≤ idx) ∧
        SymMatchesDef s symEntries[idx]! ∧
        SymEntryAt elf (symOff + 24 * idx) symEntries[idx]! ∧
        HasCStrAt strtabBytes symEntries[idx]!.stName s.name
  /-- Every `.rodata` symbol (`s.inRodata = true`) is defined, non-func, and within `.rodata`. -/
  sym_rodata_wf :
    ∀ s ∈ inp.syms, s.inRodata = true →
      inp.rodata.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ inp.rodata.size
  /-- Every defined `.text` symbol lies within `[0, inp.text.size]`. -/
  sym_text_wf :
    ∀ s ∈ inp.syms,
      s.isDefined = true → s.inRodata = false → s.textOff + s.size ≤ inp.text.size
  /-- Every mapping symbol is non-empty, NUL-free, and within `[0, inp.text.size]`. -/
  mapSyms_wf :
    ∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size
  /-- `.symtab` entry count and `.strtab` byte length fit without 32-bit truncation. -/
  symtab_u32_bounds : symEntries.size < 4294967296 ∧ strtabBytes.size < 4294967296
  /-- Every relocation targeting a declared `s ∈ inp.syms` resolves to `s`'s `.symtab` entry. -/
  rela_sym_matches :
    ∀ (j : Nat) (hj : j < inp.relocs.length),
      ∀ s ∈ inp.syms, inp.relocs[j].sym = s.name →
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        SymMatchesDef s symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName s.name ∧
        let r := inp.relocs[j]
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  /-- `.shstrtab` embedded verbatim and resolves `.text`, optional `.rodata`, `.note.GNU-stack`,
  `.rela.text`, `.symtab`, `.strtab`, and `.shstrtab` names. -/
  shstr_bounds : shstrOff + shstrBytes.size ≤ shoff
  shstr_exact : elf.extract shstrOff (shstrOff + shstrBytes.size) = shstrBytes
  shstr_text_name : HasCStrAt shstrBytes shdrs[1]!.shName ".text"
  shstr_rodata_name : inp.rodata.isEmpty = false → HasCStrAt shstrBytes shdrs[2]!.shName ".rodata"
  shstr_note_name :
    let noteIdx := if inp.rodata.isEmpty then 2 else 3
    HasCStrAt shstrBytes shdrs[noteIdx]!.shName ".note.GNU-stack"
  shstr_rela_name :
    let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
    HasCStrAt shstrBytes shdrs[relaIdx]!.shName ".rela.text"
  shstr_sym_name :
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    HasCStrAt shstrBytes shdrs[symtabIdx]!.shName ".symtab"
  shstr_str_name :
    let strtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 3
    HasCStrAt shstrBytes shdrs[strtabIdx]!.shName ".strtab"
  shstr_shstr_name : HasCStrAt shstrBytes shdrs[shstrtabIdx]!.shName ".shstrtab"

/-- Helper lemma proving `.shstrtab` well-formedness & exact name offsets for the section names. -/
private theorem shstr_names_sound (hasRodata : Bool) :
    let (nmText, shstr1) := StrTab.empty.intern ".text"
    let (nmRodata, shstr2) := if hasRodata then shstr1.intern ".rodata" else (0, shstr1)
    let (nmNote, shstr3) := shstr2.intern ".note.GNU-stack"
    let (nmRela, shstr4) := shstr3.intern ".rela.text"
    let (nmSym, shstr5) := shstr4.intern ".symtab"
    let (nmStr, shstr6) := shstr5.intern ".strtab"
    let (nmShstr, shstr7) := shstr6.intern ".shstrtab"
    HasCStrAt shstr7.bytes nmText ".text" ∧
    (hasRodata = true → HasCStrAt shstr7.bytes nmRodata ".rodata") ∧
    HasCStrAt shstr7.bytes nmNote ".note.GNU-stack" ∧
    HasCStrAt shstr7.bytes nmRela ".rela.text" ∧
    HasCStrAt shstr7.bytes nmSym ".symtab" ∧
    HasCStrAt shstr7.bytes nmStr ".strtab" ∧
    HasCStrAt shstr7.bytes nmShstr ".shstrtab" := by
  let p1 := StrTab.empty.intern ".text"
  let p2 := if hasRodata then p1.2.intern ".rodata" else (0, p1.2)
  let p3 := p2.2.intern ".note.GNU-stack"
  let p4 := p3.2.intern ".rela.text"
  let p5 := p4.2.intern ".symtab"
  let p6 := p5.2.intern ".strtab"
  let p7 := p6.2.intern ".shstrtab"
  have ⟨hwf1, hc1, _, _⟩ := strTab_intern_sound StrTab.empty ".text" strTab_empty_wf (by decide)
  have ⟨hwf2, ⟨tl2, htl2⟩, hc2⟩ :
      StrTabWf p2.2 ∧ (∃ tl, p2.2.bytes = p1.2.bytes ++ tl) ∧
        (hasRodata = true → HasCStrAt p2.2.bytes p2.1 ".rodata") := by
    cases hasRodata with
    | false => exact ⟨hwf1, ⟨ByteArray.empty, (ba_append_empty _).symm⟩, fun h => by cases h⟩
    | true =>
      have hr := strTab_intern_sound p1.2 ".rodata" hwf1 (by decide)
      exact ⟨hr.1, hr.2.2.1, fun _ => hr.2.1⟩
  have ⟨hwf3, hc3, ⟨tl3, htl3⟩, _⟩ := strTab_intern_sound p2.2 ".note.GNU-stack" hwf2 (by decide)
  have ⟨hwf4, hc4, ⟨tl4, htl4⟩, _⟩ := strTab_intern_sound p3.2 ".rela.text" hwf3 (by decide)
  have ⟨hwf5, hc5, ⟨tl5, htl5⟩, _⟩ := strTab_intern_sound p4.2 ".symtab" hwf4 (by decide)
  have ⟨hwf6, hc6, ⟨tl6, htl6⟩, _⟩ := strTab_intern_sound p5.2 ".strtab" hwf5 (by decide)
  have ⟨_, hc7, ⟨tl7, htl7⟩, _⟩ := strTab_intern_sound p6.2 ".shstrtab" hwf6 (by decide)
  change HasCStrAt p7.2.bytes p1.1 ".text" ∧
    (hasRodata = true → HasCStrAt p7.2.bytes p2.1 ".rodata") ∧
    HasCStrAt p7.2.bytes p3.1 ".note.GNU-stack" ∧ HasCStrAt p7.2.bytes p4.1 ".rela.text" ∧
    HasCStrAt p7.2.bytes p5.1 ".symtab" ∧ HasCStrAt p7.2.bytes p6.1 ".strtab" ∧
    HasCStrAt p7.2.bytes p7.1 ".shstrtab"
  refine ⟨?_, fun hr => ?_, ?_, ?_, ?_, by rw [htl7]; exact hasCStrAt_append hc6, hc7⟩
  · rw [htl7, htl6, htl5, htl4, htl3, htl2]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc1)))))
  · rw [htl7, htl6, htl5, htl4, htl3]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (hasCStrAt_append (hc2 hr)))))
  · rw [htl7, htl6, htl5, htl4]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc3)))
  · rw [htl7, htl6, htl5]; exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc4))
  · rw [htl7, htl6]; exact hasCStrAt_append (hasCStrAt_append hc5)

private theorem forIn_zeros64_except :
    (forIn (m := Except String) [:64] ByteArray.empty fun _ b =>
      pure (ForInStep.yield (b.push 0))) =
      .ok ((List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.reduceAdd, Nat.add_one_sub_one, Nat.div_one]
  suffices ∀ (xs : List Nat) (buf : ByteArray),
      (forIn (m := Except String) xs buf fun _ b => pure (ForInStep.yield (b.push 0))) =
        .ok (xs.foldl (fun b _ => b.push 0) buf) from this _ _
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons _ rest ih =>
    intro buf
    rw [List.forIn_cons]
    simp only [pure, Except.pure, bind, Except.bind, List.foldl_cons]
    exact ih _

private theorem except_bind_ok {α β : Type} {a : α} {f : α → Except String β} :
    (Except.ok a >>= f) = f a := rfl

private theorem mod64_eq_zero_of_isPow2_le64 {a : Nat}
    (hp : isPow2Nat a = true) (hle : a ≤ 64) : 64 % a = 0 := by
  have hdec : ∀ n ≤ 64, isPow2Nat n = true → 64 % n = 0 := by decide
  exact hdec a hle hp

/-- Master soundness theorem for `LeanQbe.T.Asm.serializeElf64` (`<= std3`, `0` `sorry`). -/
theorem serializeElf64_sound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    Nonempty (Elf64SoundWitness inp elf) := by
  unfold serializeElf64 at h
  dsimp only at h
  rcases htal : validateTextAlign inp.textAlign with e | _
  · rw [htal] at h; cases h
  rw [htal, except_bind_ok] at h
  have hTextAlign : isPow2Nat inp.textAlign = true ∧ inp.textAlign ≤ 64 := by
    unfold validateTextAlign at htal
    by_cases hbad : (!isPow2Nat inp.textAlign || inp.textAlign > 64) = true
    · simp [hbad] at htal
    · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
      exact ⟨by cases hp : isPow2Nat inp.textAlign <;> simp [hp] at hbad ⊢,
        Nat.le_of_not_lt hbad.2⟩
  cases hral : validateRodataAlign (!inp.rodata.isEmpty) inp.rodataAlign with
  | error e => rw [hral] at h; cases h
  | ok u =>
    rw [hral, except_bind_ok] at h
    have hRodPow2 : inp.rodata.isEmpty = false → isPow2Nat inp.rodataAlign = true := by
      intro hhr
      unfold validateRodataAlign at hral
      simp only [hhr, Bool.not_false, Bool.true_and] at hral
      by_cases hp : isPow2Nat inp.rodataAlign = true
      · exact hp
      · simp [hp] at hral
    let hasRodata := !inp.rodata.isEmpty
    cases hsym : buildSymTab inp with
    | error e => rw [hsym] at h; cases h
    | ok symRes =>
      rcases symRes with ⟨symEntries, symShInfo, strtab, idxMap⟩
      rw [hsym, except_bind_ok] at h
      dsimp only at h
      erw [forIn_relas_eq] at h
      simp only [forIn_syms_eq, forIn_zeros64_except, forIn_shdrs_eq, bind, Except.bind] at h
      cases hrel : serializeRelasLoop inp.text.size idxMap inp.relocs ByteArray.empty with
      | error e => simp [hrel] at h
      | ok relaTail =>
        have hsecNul :
            ([".text", ".rodata", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab",
              ".shstrtab"].any hasNulByte) = false := by decide
        simp only [hrel, hsecNul, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
        have hSymSnd := buildSymTab_sound inp symEntries symShInfo strtab idxMap hsym
        rcases hSymSnd with ⟨hStrWf, hShPos, hShLe, hUndef0, hLocLt, hGlobGe, _, hIdxBnd,
          hSymDefs, hRelSyms, hMapOk, hSymRo, hSymTex, hSymEntU32, hStrU32⟩
        have hRelSnd := serializeRelasLoop_sound inp.text.size idxMap inp.relocs
          ByteArray.empty relaTail hrel
        rcases hRelSnd with ⟨relaTail', hRelaEq, hRelaSz, hRelaAt⟩
        rw [ba_empty_append] at hRelaEq; subst hRelaEq
        have ⟨symTail, hSymBytesEq, hSymBytesSz, hSymAt⟩ :=
          serializeRecordsLoop_sound pushSymEntry 24 pushSymEntry_eq_append
            (fun e => by simp only [pushSymEntry_size, ba_empty_size])
            symEntries.toList ByteArray.empty
        rw [ba_empty_append] at hSymBytesEq
        let z64 : ByteArray := (List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty
        have hz64 : z64.size = 64 := by
          rw [foldl_push_zero_size, ba_empty_size, List.length_range']
        let effRodataAlign := max 8 inp.rodataAlign
        let noteIdx := if hasRodata then 3 else 2
        let symtabIdx := noteIdx + 2
        let strtabIdx := noteIdx + 3
        let shstrtabIdx := noteIdx + 4
        let shnum := noteIdx + 5
        let p1 := StrTab.empty.intern ".text"
        let p2 := if hasRodata then p1.2.intern ".rodata" else (0, p1.2)
        let p3 := p2.2.intern ".note.GNU-stack"
        let p4 := p3.2.intern ".rela.text"
        let p5 := p4.2.intern ".symtab"
        let p6 := p5.2.intern ".strtab"
        let p7 := p6.2.intern ".shstrtab"
        let shstr := p7.2
        let bText := z64 ++ inp.text
        have hbTextSz : bText.size = 64 + inp.text.size := by rw [ba_size_append, hz64]
        let rodataOff := if hasRodata then (padToAlign effRodataAlign bText).size else 0
        rcases padToAlign_spec effRodataAlign bText with ⟨padR, _, hpadR, hRodMod⟩
        let bRod : ByteArray :=
          if hasRodata then padToAlign effRodataAlign bText ++ inp.rodata else bText
        let rodSeg : ByteArray := if hasRodata then padR ++ inp.rodata else ByteArray.empty
        have hbRodEq : bRod = bText ++ rodSeg := by
          cases hhr : hasRodata with
          | false => simp [bRod, rodSeg, hhr]
          | true => simp [bRod, rodSeg, hhr, hpadR, ba_append_assoc]
        rcases padTo8_spec bRod with ⟨padRela, _, hpadRela, _⟩
        let bRelaPre := padTo8 bRod
        let relaOff := bRelaPre.size
        let bRela := bRelaPre ++ relaTail
        rcases padTo8_spec bRela with ⟨padSym, _, hpadSym, _⟩
        let bSymPre := padTo8 bRela
        let symOff := bSymPre.size
        let bSym := bSymPre ++ symTail
        let strOff := bSym.size
        let bStr := bSym ++ strtab.bytes
        let shstrOff := bStr.size
        let bShstr := bStr ++ shstr.bytes
        rcases padTo8_spec bShstr with ⟨padSh, _, hpadSh, hshAlign⟩
        let bShPre := padTo8 bShstr
        let shoff := bShPre.size
        let shdrs : Array Shdr :=
          let s0 : Array Shdr := #[
            { shName := 0, shType := 0, shFlags := 0, shAddr := 0, shOffset := 0, shSize := 0,
              shLink := 0, shInfo := 0, shAddrAlign := 0, shEntSize := 0 },
            { shName := p1.1, shType := 1, shFlags := 6, shAddr := 0,
              shOffset := UInt64.ofNat z64.size, shSize := UInt64.ofNat inp.text.size,
              shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
              shEntSize := 0 }
          ]
          let s1 := if hasRodata then
            s0.push {
              shName := p2.1, shType := 1, shFlags := 2, shAddr := 0,
              shOffset := UInt64.ofNat (padToAlign effRodataAlign bText).size,
              shSize := UInt64.ofNat inp.rodata.size,
              shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat effRodataAlign, shEntSize := 0
            }
          else s0
          s1
            |>.push { shName := p3.1, shType := 1, shFlags := 0, shAddr := 0,
                      shOffset := UInt64.ofNat bRod.size, shSize := 0,
                      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0 }
            |>.push { shName := p4.1, shType := 4, shFlags := 0x40, shAddr := 0,
                      shOffset := UInt64.ofNat relaOff, shSize := UInt64.ofNat relaTail.size,
                      shLink := symtabIdx, shInfo := 1, shAddrAlign := 8, shEntSize := 24 }
            |>.push { shName := p5.1, shType := 2, shFlags := 0, shAddr := 0,
                      shOffset := UInt64.ofNat symOff, shSize := UInt64.ofNat symTail.size,
                      shLink := strtabIdx, shInfo := symShInfo, shAddrAlign := 8, shEntSize := 24 }
            |>.push { shName := p6.1, shType := 3, shFlags := 0, shAddr := 0,
                      shOffset := UInt64.ofNat strOff, shSize := UInt64.ofNat strtab.bytes.size,
                      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0 }
            |>.push { shName := p7.1, shType := 3, shFlags := 0, shAddr := 0,
                      shOffset := UInt64.ofNat shstrOff, shSize := UInt64.ofNat shstr.bytes.size,
                      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0 }
        have ⟨shTail, hShTailEq, hShTailSz, hShAt⟩ :=
          serializeRecordsLoop_sound pushShdr 64 pushShdr_eq_append
            (fun sh => by simp only [pushShdr_size, ba_empty_size]) shdrs.toList bShPre
        let hdr := pushEhdr ByteArray.empty inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
        have hBodyFull : serializeRecordsLoop pushShdr shdrs.toList bShPre =
            z64 ++ (inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++ symTail ++
              strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
          rw [hShTailEq]
          simp only [bShPre, hpadSh, bShstr, bStr, bSym, bSymPre, hpadSym, bRela, bRelaPre,
            hpadRela, hbRodEq, bText, ba_append_assoc]
        have hElfEq : elf = hdr ++ (inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail ++ strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
          have h' : hdr ++ (serializeRecordsLoop pushShdr shdrs.toList bShPre).extract 64
              (serializeRecordsLoop pushShdr shdrs.toList bShPre).size = elf := by
            cases hro : inp.rodata.isEmpty <;>
              simp only [hdr, shoff, shstrOff, strOff, symOff, relaOff, bShPre, bShstr, bStr, bSym,
                bSymPre, bRela, bRelaPre, bRod, bText, z64, hasRodata, noteIdx, symtabIdx,
                strtabIdx, shstrtabIdx, shnum, shdrs, shstr, p1, p2, p3, p4, p5, p6, p7,
                hSymBytesEq, hro, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                at h ⊢ <;>
              exact Except.ok.inj h
          rw [← h', hBodyFull, ba_size_append, ← hz64, ba_extract_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, Nat.add_sub_cancel_left]
          rw [ba_extract_self]
        have hHdrF := pushEhdr_fields inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
        have hHdrSz : hdr.size = 64 := hHdrF.1
        have hShnumEq : shnum = if inp.rodata.isEmpty then 7 else 8 := by
          cases hro : inp.rodata.isEmpty <;> simp [shnum, noteIdx, hasRodata, hro]
        have hShdrsSz : shdrs.size = shnum := by
          cases hro : inp.rodata.isEmpty <;> simp [shdrs, shnum, noteIdx, hasRodata, hro]
        have hShoffSz : shoff = 64 + inp.text.size + rodSeg.size + padRela.size + relaTail.size +
            padSym.size + symTail.size + strtab.bytes.size + shstr.bytes.size + padSh.size := by
          simp only [shoff, bShPre, hpadSh, bShstr, bStr, bSym, bSymPre, hpadSym, bRela, bRelaPre,
            hpadRela, hbRodEq, bText, ba_size_append, hz64]
        have hRelaOffEq : relaOff = 64 + inp.text.size + rodSeg.size + padRela.size := by
          simp only [relaOff, bRelaPre, hpadRela, hbRodEq, bText, ba_size_append, hz64]
        have hSymOffEq : symOff = relaOff + relaTail.size + padSym.size := by
          simp only [symOff, bSymPre, hpadSym, bRela, relaOff, ba_size_append]
        have hStrOffEq : strOff = symOff + symTail.size := by
          simp only [strOff, bSym, symOff, ba_size_append]
        have hShstrOffEq : shstrOff = strOff + strtab.bytes.size := by
          simp only [shstrOff, bStr, strOff, ba_size_append]
        have hShTailSz' : shTail.size = 64 * shnum := by
          rw [hShTailSz, Array.length_toList, hShdrsSz]
        have hElfSz : elf.size = shoff + 64 * shnum := by
          rw [hElfEq, ba_size_append, hHdrSz]
          simp only [ba_size_append, hShTailSz']; omega
        have hShstrNames := shstr_names_sound hasRodata
        have hRead16Elf (off : Nat) (ho : off + 2 ≤ 64) :
            readU16LE elf off = readU16LE hdr off := by
          rw [hElfEq, readU16LE_append_left (by omega)]
        have hRead32Elf (off : Nat) (ho : off + 4 ≤ 64) :
            readU32LE elf off = readU32LE hdr off := by
          rw [hElfEq, readU32LE_append_left (by omega)]
        have hRead64Elf (off : Nat) (ho : off + 8 ≤ 64) :
            readU64LE elf off = readU64LE hdr off := by
          rw [hElfEq, readU64LE_append_left (by omega)]
        have hElfRelaSlice : elf.extract relaOff (relaOff + relaTail.size) = relaTail :=
          ba_extract_of_eq_mid (pre := hdr ++ inp.text ++ rodSeg ++ padRela)
            (by rw [hElfEq]; simp only [ba_append_assoc]; rfl)
            (by simp only [ba_size_append, hHdrSz]; omega)
        have hElfSymSlice : elf.extract symOff (symOff + symTail.size) = symTail :=
          ba_extract_of_eq_mid (pre := hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym)
            (by rw [hElfEq]; simp only [ba_append_assoc]; rfl)
            (by simp only [ba_size_append, hHdrSz]; omega)
        have hElfStrSlice : elf.extract strOff (strOff + strtab.bytes.size) = strtab.bytes :=
          ba_extract_of_eq_mid
            (pre := hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++ symTail)
            (by rw [hElfEq]; simp only [ba_append_assoc]; rfl)
            (by simp only [ba_size_append, hHdrSz]; omega)
        have hElfShstrSlice : elf.extract shstrOff (shstrOff + shstr.bytes.size) = shstr.bytes :=
          ba_extract_of_eq_mid (pre := hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
              symTail ++ strtab.bytes)
            (by rw [hElfEq]; simp only [ba_append_assoc]; rfl)
            (by simp only [ba_size_append, hHdrSz]; omega)
        have hElfShSlice : elf.extract shoff (shoff + shTail.size) = shTail :=
          ba_extract_of_eq_mid (pre := hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
              symTail ++ strtab.bytes ++ shstr.bytes ++ padSh) (post := ByteArray.empty)
            (by rw [hElfEq]; simp only [ba_append_assoc, ba_append_empty])
            (by simp only [ba_size_append, hHdrSz]; omega)
        have hSymEntryAt : ∀ i (hi : i < symEntries.size),
            SymEntryAt elf (symOff + 24 * i) symEntries[i] := by
          intro i hi
          rcases hSymAt i (by simpa using hi) with ⟨hsz', hext'⟩
          exact ba_extract_entry_of_slice hElfSymSlice (by omega) hsz' hext'
        have hShnumLt : shnum < 65536 := by rw [hShnumEq]; cases inp.rodata.isEmpty <;> decide
        refine ⟨{
          shnum, shstrtabIdx, shoff, rodataOff, relaOff, symOff, strOff, shstrOff,
          symEntries, symShInfo, strtabBytes := strtab.bytes, shstrBytes := shstr.bytes, shdrs,
          shnum_eq := hShnumEq,
          shstrtabIdx_eq := by omega,
          shdrs_size := hShdrsSz,
          shoff_align := hshAlign,
          elf_size := hElfSz,
          ehdr_ident := by rw [hElfEq, ba_extract_append_left (by omega)]; exact hHdrF.2.1,
          ehdr_type := by rw [hRead16Elf 16 (by decide)]; exact hHdrF.2.2.1,
          ehdr_mach := by rw [hRead16Elf 18 (by decide)]; exact hHdrF.2.2.2.1,
          ehdr_version := by rw [hRead32Elf 20 (by decide)]; exact hHdrF.2.2.2.2.1,
          ehdr_entry := by rw [hRead64Elf 24 (by decide)]; exact hHdrF.2.2.2.2.2.1,
          ehdr_phoff := by rw [hRead64Elf 32 (by decide)]; exact hHdrF.2.2.2.2.2.2.1,
          ehdr_shoff := by rw [hRead64Elf 40 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.1,
          ehdr_ehsize := by rw [hRead16Elf 52 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.1,
          ehdr_phentsize := by rw [hRead16Elf 54 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.1,
          ehdr_phnum := by rw [hRead16Elf 56 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.1,
          ehdr_shentsize := by
            rw [hRead16Elf 58 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ehdr_shnum := by
            rw [hRead16Elf 60 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact Nat.mod_eq_of_lt hShnumLt,
          ehdr_shstrndx := by
            rw [hRead16Elf 62 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            exact Nat.mod_eq_of_lt (by omega),
          text_align_pow2 := hTextAlign.1,
          text_align_le_64 := hTextAlign.2,
          text_off_align := mod64_eq_zero_of_isPow2_le64 hTextAlign.1 hTextAlign.2,
          text_bounds := by omega,
          text_exact :=
            ba_extract_of_eq_mid (pre := hdr) (by rw [hElfEq]; simp only [ba_append_assoc]; rfl)
              hHdrSz,
          rodata_align_pow2 := hRodPow2,
          rodata_bounds := fun hne => by
            have hro : hasRodata = true := by simp [hasRodata, hne]
            have h1 : rodataOff = (bText ++ padR).size := by
              simp only [rodataOff, hro, ↓reduceIte, hpadR]
            have h2 : relaOff = (bText ++ padR ++ inp.rodata ++ padRela).size := by
              simp only [relaOff, bRelaPre, hpadRela, hbRodEq, rodSeg, hro, ↓reduceIte,
                ba_append_assoc]
            rw [ba_size_append, hbTextSz] at h1
            simp only [ba_size_append, hbTextSz] at h2
            omega,
          rodata_off_align := fun hne => by
            have hro : hasRodata = true := by simp [hasRodata, hne]
            have hm : max 1 effRodataAlign = effRodataAlign := by dsimp [effRodataAlign]; omega
            simpa only [rodataOff, hro, ↓reduceIte, hm] using hRodMod,
          rodata_exact := fun hne => by
            have hro : hasRodata = true := by simp [hasRodata, hne]
            have hpre : (hdr ++ inp.text ++ padR).size = rodataOff := by
              simp only [rodataOff, hro, ↓reduceIte, hpadR, ba_size_append, hHdrSz, hbTextSz]
            exact ba_extract_of_eq_mid (pre := hdr ++ inp.text ++ padR)
              (post := padRela ++ relaTail ++ padSym ++ symTail ++ strtab.bytes ++ shstr.bytes ++
                padSh ++ shTail)
              (by rw [hElfEq]; simp only [rodSeg, hro, ↓reduceIte, ba_append_assoc])
              hpre,
          rodata_shdr := fun hne => by
            have hro : hasRodata = true := by simp [hasRodata, hne]
            simp [shdrs, hasRodata, hro, rodataOff, effRodataAlign],
          shdr_at := fun i hi => by
            rcases hShAt i (by simpa using hi) with ⟨hsz', hext'⟩
            exact ba_extract_entry_of_slice hElfShSlice (by omega) hsz' hext',
          text_shdr := by cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro, hz64],
          note_nx_stack := by cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro],
          rela_shdr := by
            cases hro : inp.rodata.isEmpty <;>
              simp [shdrs, hasRodata, hro, noteIdx, symtabIdx, hRelaSz],
          rela_bounds := by omega,
          rela_entries := fun j hj => by
            have ⟨ho, symIdx, hg, hsz', hext'⟩ := hRelaAt j hj
            have ⟨hvm, _, _, idx', hpos', hlt', hg', hcstr'⟩ :=
              hRelSyms inp.relocs[j] (List.getElem_mem hj)
            cases Option.some.inj (hg.symm.trans hg')
            have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hlt']
            exact ⟨ho, hvm, symIdx, hlt', hpos', heqEnt ▸ hSymEntryAt symIdx hlt', hcstr',
              ba_extract_entry_of_slice hElfRelaSlice (by omega) hsz' hext'⟩,
          sym_shdr := by
            cases hro : inp.rodata.isEmpty <;>
              simp [shdrs, hasRodata, hro, noteIdx, symtabIdx, strtabIdx, hSymBytesSz],
          sym_bounds := by simp [hStrOffEq, hSymBytesSz],
          sym_shinfo_bounds := ⟨hShPos, hShLe⟩,
          sym_undef0 := hUndef0,
          sym_local_lt := hLocLt,
          sym_global_ge := hGlobGe,
          sym_entry_at := hSymEntryAt,
          str_bounds := hShstrOffEq.symm,
          str_exact := hElfStrSlice,
          sym_def_present := fun s hs => by
            rcases hSymDefs s hs with ⟨_, _, idx, hlt, _, hLocIdx, hGlobIdx, hMatch, hCStr⟩
            have heq : symEntries[idx]! = symEntries[idx] := by simp [hlt]
            exact ⟨idx, hlt, hLocIdx, hGlobIdx, hMatch, heq ▸ hSymEntryAt idx hlt, hCStr⟩,
          sym_rodata_wf := hSymRo,
          sym_text_wf := hSymTex,
          mapSyms_wf := hMapOk,
          symtab_u32_bounds := ⟨hSymEntU32, hStrU32⟩,
          rela_sym_matches := fun j hj s hs heq => by
            have ⟨_, symIdx, hg, hsz', hext'⟩ := hRelaAt j hj
            have ⟨_, _, idxS, hltS, hgS, _, _, hMatch, hCStrS⟩ := hSymDefs s hs
            have hpos := (hIdxBnd s.name idxS hgS).1
            rw [heq] at hg
            cases Option.some.inj (hg.symm.trans hgS)
            have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hltS]
            exact ⟨symIdx, hltS, hpos, heqEnt ▸ hSymEntryAt symIdx hltS, hMatch, hCStrS,
              ba_extract_entry_of_slice hElfRelaSlice (by omega) hsz' hext'⟩,
          shstr_bounds := by omega,
          shstr_exact := hElfShstrSlice,
          shstr_text_name := by
            rw [show shdrs[1]!.shName = p1.1 by cases hhr : hasRodata <;> simp [shdrs, hhr]]
            exact hShstrNames.1,
          shstr_rodata_name := fun hne => by
            rw [show shdrs[2]!.shName = p2.1 by simp [shdrs, hasRodata, hne]]
            exact hShstrNames.2.1 (by simp [hasRodata, hne]),
          shstr_note_name := by
            dsimp only
            rw [show shdrs[if inp.rodata.isEmpty then 2 else 3]!.shName = p3.1 by
              cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]]
            exact hShstrNames.2.2.1,
          shstr_rela_name := by
            dsimp only
            rw [show shdrs[(if inp.rodata.isEmpty then 2 else 3) + 1]!.shName = p4.1 by
              cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]]
            exact hShstrNames.2.2.2.1,
          shstr_sym_name := by
            dsimp only
            rw [show shdrs[(if inp.rodata.isEmpty then 2 else 3) + 2]!.shName = p5.1 by
              cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]]
            exact hShstrNames.2.2.2.2.1,
          shstr_str_name := by
            dsimp only
            rw [show shdrs[(if inp.rodata.isEmpty then 2 else 3) + 3]!.shName = p6.1 by
              cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]]
            exact hShstrNames.2.2.2.2.2.1,
          shstr_shstr_name := by
            rw [show shdrs[shstrtabIdx]!.shName = p7.1 by
              cases hhr : hasRodata <;> simp [shdrs, shstrtabIdx, noteIdx, hhr]]
            exact hShstrNames.2.2.2.2.2.2
        }⟩

/-- Direct `.text` byte embedding corollary: `elf.extract 64 (64 + inp.text.size) = inp.text`. -/
theorem serializeElf64_text_exact (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    64 + inp.text.size ≤ elf.size ∧ elf.extract 64 (64 + inp.text.size) = inp.text := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  exact ⟨by have := w.text_bounds; have := w.elf_size; omega, w.text_exact⟩

/-- Direct closed-module (`inp.relocs = []`) corollary: `.rela.text` has `sh_size = 0`. -/
theorem serializeElf64_no_relocs (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (hno : inp.relocs = []) :
    ∃ w : Elf64SoundWitness inp elf,
      let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
      w.shdrs[relaIdx]!.shSize = 0 := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  refine ⟨w, ?_⟩
  have hr := w.rela_shdr.2.2.2.1
  simp only [hno, List.length_nil, Nat.mul_zero] at hr
  exact hr

/-- Direct global-function export corollary (e.g., `"kissat_solve_bytes"`): every defined
global function symbol in `inp.syms` appears in `.symtab` (`STB_GLOBAL`, `STT_FUNC`,
`st_shndx = 1`, `st_value = s.textOff`, `st_size = s.size`) with its NUL-terminated name in
`.strtab`. -/
theorem serializeElf64_global_func_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef)
    (hmem : s ∈ inp.syms) (hdef : s.isDefined = true)
    (hglob : s.isGlobal = true) (hfunc : s.isFunc = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 2 ∧
      w.symEntries[idx]!.stShndx = 1 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.sym_def_present s hmem with ⟨idx, hlt, _, hge, hmatch, hat, hcstr⟩
  have hng : (s.isDefined && !s.isGlobal) = false := by simp [hdef, hglob]
  have hnotro : s.inRodata = false :=
    Bool.eq_false_iff.mpr fun hr =>
      Bool.false_ne_true ((w.sym_rodata_wf s hmem hr).2.2.1.symm.trans hfunc)
  unfold SymMatchesDef at hmatch
  simp only [hdef, hglob, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    symDefType, symDefShndx, hfunc, hnotro] at hmatch
  exact ⟨w, idx, hge hng, hlt, hmatch.1, hmatch.2.1, hmatch.2.2.2.1,
    hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr⟩

/-- Direct `.rodata` section soundness corollary (`inp.rodata.isEmpty = false`): aligned at
`max 8 inp.rodataAlign` (power-of-2), `SHF_ALLOC` only (non-writable, non-executable), and
byte-exact inside `elf`. -/
theorem serializeElf64_rodata_section (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (hne : inp.rodata.isEmpty = false) :
    ∃ w : Elf64SoundWitness inp elf,
      isPow2Nat inp.rodataAlign = true ∧
      64 + inp.text.size ≤ w.rodataOff ∧
      w.rodataOff + inp.rodata.size ≤ elf.size ∧
      w.rodataOff % max 8 inp.rodataAlign = 0 ∧
      elf.extract w.rodataOff (w.rodataOff + inp.rodata.size) = inp.rodata ∧
      w.shdrs[2]!.shType = 1 ∧
      w.shdrs[2]!.shFlags = 2 ∧
      w.shdrs[2]!.shOffset = UInt64.ofNat w.rodataOff ∧
      w.shdrs[2]!.shSize = UInt64.ofNat inp.rodata.size ∧
      w.shdrs[2]!.shAddrAlign = UInt64.ofNat (max 8 inp.rodataAlign) ∧
      HasCStrAt w.shstrBytes w.shdrs[2]!.shName ".rodata" := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have hb := w.rodata_bounds hne
  have hr := w.rela_bounds
  have hs := w.sym_bounds
  have hst := w.str_bounds
  have hsh := w.shstr_bounds
  have he := w.elf_size
  have hshdr := w.rodata_shdr hne
  refine ⟨w, w.rodata_align_pow2 hne, hb.1, by omega, w.rodata_off_align hne, w.rodata_exact hne,
    by rw [hshdr], by rw [hshdr], by rw [hshdr], by rw [hshdr], by rw [hshdr],
    w.shstr_rodata_name hne⟩

/-- Direct `.rodata` symbol export corollary: every `.rodata` symbol `s ∈ inp.syms`
(`s.inRodata = true`) appears in `.symtab` (`STT_OBJECT`, `st_shndx = 2`,
`st_value = s.textOff`, `st_size = s.size`, `STB_LOCAL` or `STB_GLOBAL` per `s.isGlobal`),
its NUL-terminated name appears in `.strtab`, and its byte slice inside `elf` matches
`inp.rodata.extract s.textOff (s.textOff + s.size)` verbatim. -/
theorem serializeElf64_rodata_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef)
    (hmem : s ∈ inp.syms) (hro : s.inRodata = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      inp.rodata.isEmpty = false ∧
      s.isDefined = true ∧ s.isFunc = false ∧ s.textOff + s.size ≤ inp.rodata.size ∧
      (s.isGlobal = false → idx < w.symShInfo) ∧
      (s.isGlobal = true → w.symShInfo ≤ idx) ∧
      idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = (if s.isGlobal then 1 else 0) ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stOther = (if s.isHidden then 2 else 0) ∧
      w.symEntries[idx]!.stShndx = 2 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name ∧
      elf.extract (w.rodataOff + s.textOff) (w.rodataOff + s.textOff + s.size) =
        inp.rodata.extract s.textOff (s.textOff + s.size) := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have ⟨hne, hdef, hnfunc, hsz⟩ := w.sym_rodata_wf s hmem hro
  rcases w.sym_def_present s hmem with ⟨idx, hlt, hloc, hglob, hmatch, hat, hcstr⟩
  have hsub := ba_extract_sub (a := elf) (s1 := w.rodataOff) (e1 := w.rodataOff + inp.rodata.size)
    (s2 := s.textOff) (e2 := s.textOff + s.size) (by omega)
  rw [w.rodata_exact hne] at hsub
  have hslice : elf.extract (w.rodataOff + s.textOff) (w.rodataOff + s.textOff + s.size) =
      inp.rodata.extract s.textOff (s.textOff + s.size) := by
    rw [Nat.add_assoc, ← hsub]
  unfold SymMatchesDef at hmatch
  cases hg : s.isGlobal <;>
    simp only [hdef, hg, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, symDefType, symDefShndx, hnfunc, hro]
      at hmatch
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz, fun _ => hloc (by simp [hdef, hg]),
      fun ht => absurd ht Bool.false_ne_true,
      hlt, by simp [hmatch.1], hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1,
      hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz,
      fun hf => absurd hf.symm Bool.false_ne_true, fun _ => hglob (by simp [hdef, hg]),
      hlt, by simp [hmatch.1], hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1,
      hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩

/-- Direct relocation-to-symbol binding corollary: when `.rela.text` relocation `inp.relocs[j]`
targets a declared symbol `s ∈ inp.syms` (e.g., a `.rodata` `STT_OBJECT` symbol), its
relocation entry binds `symIdx` directly to `s`'s `.symtab` record and `.strtab` name. -/
theorem serializeElf64_reloc_to_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.relocs.length)
    (s : ElfSymDef) (hs : s ∈ inp.syms) (heq : inp.relocs[j].sym = s.name) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      SymMatchesDef s w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName s.name ∧
      RelaEntryAt elf (w.relaOff + 24 * j) (UInt64.ofNat inp.relocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode inp.relocs[j].kind))
        inp.relocs[j].addend := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.rela_sym_matches j hj s hs heq with
    ⟨symIdx, hlt, hpos, hsymAt, hmatch, hcstr, hrela⟩
  exact ⟨w, symIdx, hpos, hlt, hsymAt, hmatch, hcstr, hrela⟩

/-- Soundness corollary for `serializeCodeBlobElf64`: exact `.text = blob.bytes`, `0` relocs,
and exported global `STT_FUNC` symbol `symName` at offset `0` with `st_size = blob.bytes.size`. -/
theorem serializeCodeBlobElf64_sound (blob : CodeBlob) (symName : String) (textAlign : Nat)
    (elf : ByteArray) (h : serializeCodeBlobElf64 blob symName textAlign = .ok elf) :
    64 + blob.bytes.size ≤ elf.size ∧
    elf.extract 64 (64 + blob.bytes.size) = blob.bytes ∧
    readU16LE elf 16 = 1 ∧
    readU16LE elf 18 = elfMachineCode blob.arch.toElfMach := by
  unfold serializeCodeBlobElf64 at h
  by_cases he : symName.isEmpty = true
  · simp [he, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hnul : hasNulByte symName = true
    · simp only [hnul, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
    · simp only [hnul, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w⟩ := serializeElf64_sound _ elf h
      have h1 := w.text_bounds
      have h2 := w.elf_size
      dsimp only at h1 h2
      exact ⟨by omega, w.text_exact, w.ehdr_type, w.ehdr_mach⟩

end LeanQbe.T.AsmV2.Elf64Sound
