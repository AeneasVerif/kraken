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
2. **Exact `.text` Embedding & W^X**: `elf.extract 64 (64 + inp.text.size) = inp.text`, with
   `.text` section header `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR` (`6`, non-writable), and
   `.note.GNU-stack` `sh_flags = 0` (non-executable stack).
3. **Relocation Table (`.rela.text`)**: exact `24 * inp.relocs.length` size (`0` when closed
   `inp.relocs = []`), every `r ∈ inp.relocs` validated for machine compatibility, in-bounds
   `r.offset ≤ inp.text.size`, valid symbol index, and exact 24-byte `Elf64_Rela` encoding.
4. **Symbol & String Tables (`.symtab`, `.strtab`, `.shstrtab`)**: mandatory `STN_UNDEF`
   entry `0`, strict ELF64 ABI `STB_LOCAL` (`< sh_info`) before `STB_GLOBAL` (`≥ sh_info`)
   partition, exact 24-byte `Elf64_Sym` encoding for every `s ∈ inp.syms` with NUL-terminated
   name in `.strtab`, and exact `.shstrtab` section names.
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

/-- Canonical ELF64 symbol type nibble (`STT_NOTYPE = 0`, `STT_FUNC = 2`, `STT_SECTION = 3`). -/
@[expose] def symType (stInfo : UInt8) : UInt8 := stInfo &&& 0x0f

/-- Expected `SymEntry` fields (modulo `stName`) for a declared `ElfSymDef`. -/
@[expose] def SymMatchesDef (s : ElfSymDef) (e : SymEntry) : Prop :=
  if s.isDefined && !s.isGlobal then
    symBind e.stInfo = 0 ∧
    symType e.stInfo = (if s.isFunc then 2 else 0) ∧
    e.stOther = (if s.isHidden then 2 else 0) ∧
    e.stShndx = 1 ∧
    e.stValue = UInt64.ofNat s.textOff ∧
    e.stSize = UInt64.ofNat s.size
  else
    symBind e.stInfo = 1 ∧
    symType e.stInfo = (if s.isFunc && s.isDefined then 2 else 0) ∧
    e.stOther = (if s.isHidden && s.isDefined then 2 else 0) ∧
    e.stShndx = (if s.isDefined then 1 else 0) ∧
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

private theorem zeros64_size :
    (Id.run do
      let mut body := ByteArray.empty
      for _ in [0:64] do body := body.push 0
      return body).size = 64 := by
  have h1 : (Id.run do
      let mut body := ByteArray.empty
      for _ in [0:64] do body := body.push 0
      return body) =
      forIn (m := Id) (List.range' 0 64) ByteArray.empty fun _ b =>
        pure (ForInStep.yield (b.push 0)) := by
    simp only [Id.run, pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.reduceAdd, Nat.add_one_sub_one, Nat.div_one]
    rfl
  rw [h1, forIn_id_push_zero, foldl_push_zero_size, ba_empty_size, List.length_range']

private theorem padTo8_spec (buf : ByteArray) :
    ∃ pad : ByteArray, pad.size < 8 ∧ padTo8 buf = buf ++ pad ∧ (padTo8 buf).size % 8 = 0 := by
  unfold padTo8
  have hlt : buf.size % 8 < 8 := Nat.mod_lt _ (by decide)
  by_cases h0 : buf.size % 8 = 0
  · refine ⟨ByteArray.empty, by decide, by simp [h0], by simp [h0]⟩
  · have hne : (buf.size % 8 == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have h1 : (Id.run do
        let mut out := buf
        for _ in [0:8 - buf.size % 8] do out := out.push 0
        return out) =
        forIn (m := Id) (List.range' 0 (8 - buf.size % 8)) buf fun _ b =>
          pure (ForInStep.yield (b.push 0)) := by
      simp only [Id.run, pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
      rfl
    rw [h1, forIn_id_push_zero]
    refine ⟨ByteArray.mk (Array.replicate (8 - buf.size % 8) 0), ?_, ?_, ?_⟩
    · show (Array.replicate (8 - buf.size % 8) 0).size < 8
      rw [Array.size_replicate]; omega
    · rw [ba_eq_iff_toList, foldl_push_zero, ba_append_toList, List.length_range']
      simp [Array.toList_replicate]
    · rw [foldl_push_zero_size, List.length_range']
      have : buf.size = buf.data.size := rfl
      omega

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

private theorem readU8_append_mid {pre mid post : ByteArray} {i : Nat} (hi : i < mid.size) :
    readU8 (pre ++ mid ++ post) (pre.size + i) = readU8 mid i := by
  rw [readU8_append_left (a := pre ++ mid) (by rw [ba_size_append]; omega),
    readU8_append_right (a := pre) (by omega), Nat.add_sub_cancel_left]

private theorem readU16LE_append_mid {pre mid post : ByteArray} (hsz : mid.size = 2) :
    readU16LE (pre ++ mid ++ post) pre.size = readU16LE mid 0 := by
  unfold readU16LE
  have h0 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 0) (by omega)
  have h1 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 1) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]

private theorem readU32LE_append_mid {pre mid post : ByteArray} (hsz : mid.size = 4) :
    readU32LE (pre ++ mid ++ post) pre.size = readU32LE mid 0 := by
  unfold readU32LE
  have h0 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 0) (by omega)
  have h1 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 1) (by omega)
  have h2 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 2) (by omega)
  have h3 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 3) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem readU64LE_append_mid {pre mid post : ByteArray} (hsz : mid.size = 8) :
    readU64LE (pre ++ mid ++ post) pre.size = readU64LE mid 0 := by
  unfold readU64LE readU32LE
  have h0 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 0) (by omega)
  have h1 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 1) (by omega)
  have h2 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 2) (by omega)
  have h3 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 3) (by omega)
  have h4 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 4) (by omega)
  have h5 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 5) (by omega)
  have h6 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 6) (by omega)
  have h7 := readU8_append_mid (pre := pre) (mid := mid) (post := post) (i := 7) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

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
      elf64Ident ++ pushU16LE ByteArray.empty 1 ++
      pushU16LE ByteArray.empty (elfMachineCode mach) ++
      pushU32LE ByteArray.empty 1 ++ pushU64LE ByteArray.empty 0 ++
      pushU64LE ByteArray.empty 0 ++ pushU64LE ByteArray.empty shoff ++
      pushU32LE ByteArray.empty 0 ++ pushU16LE ByteArray.empty 64 ++
      pushU16LE ByteArray.empty 0 ++ pushU16LE ByteArray.empty 0 ++
      pushU16LE ByteArray.empty 64 ++ pushU16LE ByteArray.empty shnum ++
      pushU16LE ByteArray.empty shstrndx := by
    unfold pushEhdr; dsimp only
    rw [hfold]
    rw [pushU16LE_eq_append elf64Ident, pushU16LE_eq_append (_ ++ _),
      pushU32LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
      pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _),
      pushU32LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _), pushU16LE_eq_append (_ ++ _),
      pushU16LE_eq_append (_ ++ _)]
  have hsz_id : elf64Ident.size = 16 := rfl
  have hsz_u16 : ∀ x, (pushU16LE ByteArray.empty x).size = 2 := fun _ => by
    simp only [pushU16LE_size, ba_empty_size]
  have hsz_u32 : ∀ x, (pushU32LE ByteArray.empty x).size = 4 := fun _ => by
    simp only [pushU32LE_size, ba_empty_size]
  have hsz_u64 : ∀ x, (pushU64LE ByteArray.empty x).size = 8 := fun _ => by
    simp only [pushU64LE_size, ba_empty_size]
  have hslice16 : ∀ (pre post : ByteArray) (v : Nat) (off : Nat), pre.size = off →
      readU16LE (pre ++ pushU16LE ByteArray.empty v ++ post) off = v % 65536 := by
    intro pre post v off ho; subst ho; rw [readU16LE_append_mid (hsz_u16 v), readU16LE_pushU16LE]
  have hslice32 : ∀ (pre post : ByteArray) (v : Nat) (off : Nat), pre.size = off →
      readU32LE (pre ++ pushU32LE ByteArray.empty v ++ post) off = v % 4294967296 := by
    intro pre post v off ho; subst ho; rw [readU32LE_append_mid (hsz_u32 v), readU32LE_pushU32LE]
  have hslice64 : ∀ (pre post : ByteArray) (v : UInt64) (off : Nat), pre.size = off →
      readU64LE (pre ++ pushU64LE ByteArray.empty v ++ post) off = v := by
    intro pre post v off ho; subst ho; rw [readU64LE_append_mid (hsz_u64 v), readU64LE_pushU64LE]
  refine ⟨pushEhdr_size mach shoff shnum shstrndx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hdecomp]
    simp only [ba_append_assoc]
    rw [ba_extract_append_left (by omega), ← hsz_id, ba_extract_self]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        a ++ b ++ (c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 16 hsz_id]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b) ++ c ++ (d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 18 (by simp only [ba_size_append, hsz_id, hsz_u16])]
    cases mach <;> decide
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c) ++ d ++ (e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice32 _ _ _ 20 (by simp only [ba_size_append, hsz_id, hsz_u16])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d) ++ e ++ (f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice64 _ _ _ 24 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e) ++ f ++ (g ++ h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice64 _ _ _ 32 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f) ++ g ++ (h ++ i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice64 _ _ _ 40 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g) ++ h ++ (i ++ j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice32 _ _ _ 48 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) ++ i ++ (j ++ k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 52 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i) ++ j ++ (k ++ l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 54 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j) ++ k ++ (l ++ m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 56 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k) ++ l ++ (m ++ n) := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 58 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp]
    have hg : ∀ (a b c d e f g h i j k l m n : ByteArray),
        a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n =
        (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l) ++ m ++ n := by
      intros; simp only [ba_append_assoc]
    rw [hg, hslice16 _ _ _ 60 (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])]
  · rw [hdecomp, ← ba_append_empty (_ ++ pushU16LE ByteArray.empty shstrndx)]
    exact hslice16 _ ByteArray.empty shstrndx 62
      (by simp only [ba_size_append, hsz_id, hsz_u16, hsz_u32, hsz_u64])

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

/-- Helper: unfolding `for s in xs` inside `Except String` for `localSyms`/`globalSyms`. -/
private def buildSymLoop1 (syms : List ElfSymDef)
    (seen : Std.HashMap String Bool) (loc glob : List ElfSymDef) :
    Except String (Std.HashMap String Bool × List ElfSymDef × List ElfSymDef) :=
  match syms with
  | [] => .ok (seen, loc, glob)
  | s :: rest =>
    if s.name.isEmpty then
      .error "Elf64: empty symbol name"
    else if seen.contains s.name then
      .error s!"Elf64: duplicate symbol '{s.name}'"
    else
      let seen' := seen.insert s.name true
      if s.isDefined && !s.isGlobal then
        buildSymLoop1 rest seen' (loc ++ [s]) glob
      else
        buildSymLoop1 rest seen' loc (glob ++ [s])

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

private def buildLocalSymsLoop (ls : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    StrTab × Array SymEntry × Std.HashMap String Nat :=
  match ls with
  | [] => (st, ents, idxMap)
  | s :: rest =>
    let (off, st') := st.intern s.name
    let idx := ents.size
    let stype : UInt8 := if s.isFunc then 2 else 0
    let stOther : UInt8 := if s.isHidden then 2 else 0
    let ents' := ents.push {
      stName := off, stInfo := stype, stOther, stShndx := 1,
      stValue := UInt64.ofNat s.textOff, stSize := UInt64.ofNat s.size
    }
    buildLocalSymsLoop rest st' ents' (idxMap.insert s.name idx)

private def buildGlobalSymsLoop (gs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    StrTab × Array SymEntry × Std.HashMap String Nat :=
  match gs with
  | [] => (st, ents, idxMap)
  | s :: rest =>
    let (off, st') := st.intern s.name
    let idx := ents.size
    let stype : UInt8 := if s.isFunc && s.isDefined then 2 else 0
    let stInfo : UInt8 := ((1 : UInt8) <<< 4) ||| stype
    let stOther : UInt8 := if s.isHidden && s.isDefined then 2 else 0
    let shndx := if s.isDefined then 1 else 0
    let val := if s.isDefined then UInt64.ofNat s.textOff else 0
    let sz := if s.isDefined then UInt64.ofNat s.size else 0
    let ents' := ents.push {
      stName := off, stInfo, stOther, stShndx := shndx, stValue := val, stSize := sz
    }
    buildGlobalSymsLoop rest st' ents' (idxMap.insert s.name idx)

private theorem forIn_loop1_eq (syms : List ElfSymDef)
    (seen : Std.HashMap String Bool) (loc glob : List ElfSymDef) :
    (forIn (m := Except String) syms (seen, loc, glob) fun s __s =>
      have seenNames := __s.fst
      have __s := __s.snd
      have localSyms := __s.fst
      have globalSyms := __s.snd
      have __do_jp := fun (__r : Unit) =>
        have __do_jp := fun (__r : Unit) =>
          have seenNames := seenNames.insert s.name true
          if (s.isDefined && !s.isGlobal) = true then
            have localSyms := localSyms ++ [s]
            pure (ForInStep.yield (seenNames, localSyms, globalSyms))
          else
            have globalSyms := globalSyms ++ [s]
            pure (ForInStep.yield (seenNames, localSyms, globalSyms))
        if seenNames.contains s.name = true then do
          let __r ← throw s!"Elf64: duplicate symbol '{s.name}'"
          __do_jp __r
        else __do_jp ()
      if s.name.isEmpty = true then do
        let __r ← throw "Elf64: empty symbol name"
        __do_jp __r
      else __do_jp ()) =
      buildSymLoop1 syms seen loc glob := by
  induction syms generalizing seen loc glob with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoop1]
    by_cases he : s.name.isEmpty = true
    · simp [he, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [he]
      by_cases hc : seen.contains s.name = true
      · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · simp only [hc]
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · simp only [hlg, pure, Except.pure, bind, Except.bind]
          exact ih _ _ _
        · simp only [hlg, pure, Except.pure, bind, Except.bind]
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

private theorem forIn_localSyms_eq (ls : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) ls (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := if s.isFunc = true then 2 else 0,
          stOther := if s.isHidden = true then 2 else 0,
          stShndx := 1,
          stValue := UInt64.ofNat s.textOff,
          stSize := UInt64.ofNat s.size
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildLocalSymsLoop ls st ents idxMap) := by
  induction ls generalizing st ents idxMap with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildLocalSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _ _

private theorem forIn_globalSyms_eq (gs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) gs (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := ((1 : UInt8) <<< 4) ||| if (s.isFunc && s.isDefined) = true then 2 else 0,
          stOther := if (s.isHidden && s.isDefined) = true then 2 else 0,
          stShndx := if s.isDefined = true then 1 else 0,
          stValue := if s.isDefined = true then UInt64.ofNat s.textOff else 0,
          stSize := if s.isDefined = true then UInt64.ofNat s.size else 0
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildGlobalSymsLoop gs st ents idxMap) := by
  induction gs generalizing st ents idxMap with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildGlobalSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _ _

private theorem buildSymLoop1_inv (syms : List ElfSymDef)
    (seen seen' : Std.HashMap String Bool) (loc glob loc' glob' : List ElfSymDef)
    (hSeen : ∀ x, seen.contains x = true ↔ x ∈ loc.map (·.name) ++ glob.map (·.name))
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hLoc : ∀ s ∈ loc, s.isDefined = true ∧ s.isGlobal = false)
    (hGlob : ∀ s ∈ glob, !(s.isDefined && !s.isGlobal) = true)
    (hSymNul : ∀ s ∈ syms, hasNulByte s.name = false)
    (hLocNul : ∀ s ∈ loc, hasNulByte s.name = false)
    (hGlobNul : ∀ s ∈ glob, hasNulByte s.name = false)
    (h : buildSymLoop1 syms seen loc glob = .ok (seen', loc', glob')) :
    (∀ x, seen'.contains x = true ↔ x ∈ loc'.map (·.name) ++ glob'.map (·.name)) ∧
    (loc'.map (·.name) ++ glob'.map (·.name)).Nodup ∧
    (∀ s ∈ loc', s.isDefined = true ∧ s.isGlobal = false) ∧
    (∀ s ∈ glob', !(s.isDefined && !s.isGlobal) = true) ∧
    (∀ s ∈ syms, !s.name.isEmpty = true ∧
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
    by_cases he : s.name.isEmpty = true
    · simp [he] at h
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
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
          have hLoc1 : ∀ t ∈ loc ++ [s], t.isDefined = true ∧ t.isGlobal = false := by
            intro t ht
            rcases List.mem_append.mp ht with hl | hr
            · exact hLoc t hl
            · simp only [List.mem_singleton] at hr; subst hr
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlg; exact hlg
          have hLocNul1 : ∀ t ∈ loc ++ [s], hasNulByte t.name = false := by
            intro t ht
            rcases List.mem_append.mp ht with hl | hr
            · exact hLocNul t hl
            · simp only [List.mem_singleton] at hr; subst hr; exact hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc1 hGlob hrNul hLocNul1 hGlobNul h
          refine ⟨r1, r2, r3, r4, ?_, fun x hx => r6 x (List.mem_append_left _ hx), r7, r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · refine ⟨by simp [Bool.eq_false_iff.mpr he],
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
          have hNodup1 : (loc.map (·.name) ++ (glob ++ [s]).map (·.name)).Nodup := by
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [← List.append_assoc, List.nodup_append]
            refine ⟨hNodup, by simp, ?_⟩
            intro a ha b hb heq; subst heq
            simp only [List.mem_singleton] at hb; subst hb
            exact hnotmem ha
          have hGlob1 : ∀ t ∈ glob ++ [s], !(t.isDefined && !t.isGlobal) = true := by
            intro t ht
            rcases List.mem_append.mp ht with hl | hr
            · exact hGlob t hl
            · simp only [List.mem_singleton] at hr; subst hr
              simp [Bool.eq_false_iff.mpr hlg]
          have hGlobNul1 : ∀ t ∈ glob ++ [s], hasNulByte t.name = false := by
            intro t ht
            rcases List.mem_append.mp ht with hl | hr
            · exact hGlobNul t hl
            · simp only [List.mem_singleton] at hr; subst hr; exact hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc hGlob1 hrNul hLocNul hGlobNul1 h
          refine ⟨r1, r2, r3, r4, ?_, r6, fun x hx => r7 x (List.mem_append_left _ hx), r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · refine ⟨by simp [Bool.eq_false_iff.mpr he],
              fun ht' => absurd ht' hlg,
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
          have hNodup1 : (loc.map (·.name) ++ (glob ++ [uSym]).map (·.name)).Nodup := by
            simp only [uSym, List.map_append, List.map_cons, List.map_nil]
            rw [← List.append_assoc, List.nodup_append]
            refine ⟨hNodup, by simp, ?_⟩
            intro a ha b hb heq; subst heq
            simp only [List.mem_singleton] at hb; subst hb
            exact hnotmem ha
          have hGlobNul1 : ∀ t ∈ glob ++ [uSym], hasNulByte t.name = false := by
            intro t ht
            rcases List.mem_append.mp ht with hl | hr
            · exact hGlobNul t hl
            · simp only [List.mem_singleton] at hr; subst hr; exact hr0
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

private theorem buildLocalSymsLoop_grow (ls : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (hwf : StrTabWf st)
    (hNul : ∀ s ∈ ls, hasNulByte s.name = false) :
    ∃ tail, (buildLocalSymsLoop ls st ents idxMap).1.bytes = st.bytes ++ tail := by
  induction ls generalizing st ents idxMap with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm⟩
  | cons t ts ih =>
    dsimp only [buildLocalSymsLoop]
    have ⟨hw1, _, ⟨tl1, hb1⟩, _⟩ := strTab_intern_sound st t.name hwf (hNul t List.mem_cons_self)
    let ents' := ents.push {
      stName := (st.intern t.name).1,
      stInfo := if t.isFunc then 2 else 0,
      stOther := if t.isHidden then 2 else 0,
      stShndx := 1,
      stValue := UInt64.ofNat t.textOff,
      stSize := UInt64.ofNat t.size
    }
    have ⟨tl2, hb2⟩ := ih (st.intern t.name).2 ents' (idxMap.insert t.name ents.size) hw1
      (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    exact ⟨tl1 ++ tl2, by rw [hb2, hb1, ba_append_assoc]⟩

private theorem buildLocalSymsLoop_inv (ls : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat)
    (hPos : 0 < ents.size)
    (hwf : StrTabWf st)
    (hLocal : ∀ i, i < ents.size → symBind ents[i]!.stInfo = 0 ∧
      ents[i]!.stName < st.bytes.size)
    (hMap : ∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < ents.size)
    (hLs : ∀ s ∈ ls, s.isDefined = true ∧ s.isGlobal = false)
    (hNul : ∀ s ∈ ls, hasNulByte s.name = false)
    (hNodup : (ls.map (·.name)).Nodup) :
    let res := buildLocalSymsLoop ls st ents idxMap
    StrTabWf res.1 ∧
    ents.size ≤ res.2.1.size ∧
    (∀ i, i < ents.size → res.2.1[i]! = ents[i]!) ∧
    (∀ i, i < res.2.1.size → symBind res.2.1[i]!.stInfo = 0 ∧
      res.2.1[i]!.stName < res.1.bytes.size) ∧
    (∀ nm idx, res.2.2.get? nm = some idx → 0 < idx ∧ idx < res.2.1.size) ∧
    (∀ s ∈ ls, ∃ idx, 0 < idx ∧ idx < res.2.1.size ∧
      res.2.2.get? s.name = some idx ∧
      SymMatchesDef s res.2.1[idx]! ∧
      HasCStrAt res.1.bytes res.2.1[idx]!.stName s.name) ∧
    (∀ nm idx, idxMap.get? nm = some idx → nm ∉ ls.map (·.name) →
      res.2.2.get? nm = some idx) := by
  induction ls generalizing st ents idxMap with
  | nil =>
    exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hLocal, hMap,
      fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ hg _ => hg⟩
  | cons s rest ih =>
    dsimp only [buildLocalSymsLoop]
    have hInt := strTab_intern_sound st s.name hwf (hNul s List.mem_cons_self)
    rcases hInt with ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩
    have ⟨hsDef, hsGlob⟩ := hLs s List.mem_cons_self
    have ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
    let stype : UInt8 := if s.isFunc then 2 else 0
    let stOther : UInt8 := if s.isHidden then 2 else 0
    let e : SymEntry := {
      stName := (st.intern s.name).1, stInfo := stype, stOther, stShndx := 1,
      stValue := UInt64.ofNat s.textOff, stSize := UInt64.ofNat s.size
    }
    have hBindE : symBind e.stInfo = 0 := by
      unfold symBind; dsimp only [e, stype]; cases s.isFunc <;> decide
    have hMatchE : SymMatchesDef s e := by
      unfold SymMatchesDef
      simp only [hsDef, hsGlob, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine ⟨hBindE, ?_, rfl, rfl, rfl, rfl⟩
      unfold symType; dsimp only [e, stype]; cases s.isFunc <;> decide
    have hLocal' : ∀ i (hi : i < (ents.push e).size),
        symBind (ents.push e)[i]!.stInfo = 0 ∧
        (ents.push e)[i]!.stName < (st.intern s.name).2.bytes.size := by
      intro i hi
      rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        refine ⟨(hLocal i hlt).1, ?_⟩
        rw [hbytes, ba_size_append]; have := (hLocal i hlt).2; omega
      · have heq : i = ents.size := by omega
        subst heq; rw [arr_getElem!_push_eq]
        exact ⟨hBindE, by show (st.intern s.name).1 < _; have := hcstr.1; omega⟩
    have hMap' : ∀ nm idx, (idxMap.insert s.name ents.size).get? nm = some idx →
        0 < idx ∧ idx < (ents.push e).size := by
      intro nm idx hg
      rw [Std.HashMap.get?_insert] at hg
      split at hg
      · injection hg with h; subst h; rw [Array.size_push]; omega
      · have := hMap nm idx hg; rw [Array.size_push]; omega
    have hRestLs : ∀ t ∈ rest, t.isDefined = true ∧ t.isGlobal = false :=
      fun t ht => hLs t (List.mem_cons_of_mem _ ht)
    have hRestNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hNul t (List.mem_cons_of_mem _ ht)
    have ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
      ih (st.intern s.name).2 (ents.push e) (idxMap.insert s.name ents.size)
        (by rw [Array.size_push]; omega) hwf' hLocal' hMap' hRestLs hRestNul hRestNodup
    have hGrow := buildLocalSymsLoop_grow rest (st.intern s.name).2 (ents.push e)
      (idxMap.insert s.name ents.size) hwf' hRestNul
    refine ⟨r1, ?_, ?_, r4, r5, ?_, ?_⟩
    · change ents.size ≤ (buildLocalSymsLoop rest (st.intern s.name).2 (ents.push e)
        (idxMap.insert s.name ents.size)).2.1.size
      rw [Array.size_push] at r2; omega
    · intro i hi
      change (buildLocalSymsLoop rest (st.intern s.name).2 (ents.push e)
        (idxMap.insert s.name ents.size)).2.1[i]! = ents[i]!
      rw [r3 i (by rw [Array.size_push]; omega), arr_getElem!_push_lt _ _ hi]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · refine ⟨ents.size, hPos, ?_, ?_, ?_, ?_⟩
        · change ents.size < (buildLocalSymsLoop rest (st.intern t.name).2 (ents.push e)
            (idxMap.insert t.name ents.size)).2.1.size
          rw [Array.size_push] at r2; omega
        · apply r7 t.name ents.size (by rw [Std.HashMap.get?_insert]; simp) hNotInRest
        · change SymMatchesDef t (buildLocalSymsLoop rest (st.intern t.name).2 (ents.push e)
            (idxMap.insert t.name ents.size)).2.1[ents.size]!
          rw [r3 ents.size (by rw [Array.size_push]; omega), arr_getElem!_push_eq]
          exact hMatchE
        · change HasCStrAt (buildLocalSymsLoop rest (st.intern t.name).2 (ents.push e)
            (idxMap.insert t.name ents.size)).1.bytes
            (buildLocalSymsLoop rest (st.intern t.name).2 (ents.push e)
              (idxMap.insert t.name ents.size)).2.1[ents.size]!.stName t.name
          rw [r3 ents.size (by rw [Array.size_push]; omega), arr_getElem!_push_eq]
          rcases hGrow with ⟨tl2, htl2⟩
          rw [htl2]
          exact hasCStrAt_append hcstr
      · exact r6 t htl
    · intro nm idx hg hnm
      have hne : s.name ≠ nm := fun heq => hnm (by simp [heq])
      have hnotr : nm ∉ rest.map (·.name) := fun hm => hnm (List.mem_cons_of_mem _ hm)
      apply r7 nm idx _ hnotr
      rw [Std.HashMap.get?_insert]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hg

private theorem buildGlobalSymsLoop_grow (gs : List ElfSymDef) (st : StrTab)
    (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) (hwf : StrTabWf st)
    (hNul : ∀ s ∈ gs, hasNulByte s.name = false) :
    ∃ tail, (buildGlobalSymsLoop gs st ents idxMap).1.bytes = st.bytes ++ tail := by
  induction gs generalizing st ents idxMap with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm⟩
  | cons t ts ih =>
    dsimp only [buildGlobalSymsLoop]
    have ⟨hw1, _, ⟨tl1, hb1⟩, _⟩ := strTab_intern_sound st t.name hwf (hNul t List.mem_cons_self)
    let stype : UInt8 := if t.isFunc && t.isDefined then 2 else 0
    let ents' := ents.push {
      stName := (st.intern t.name).1,
      stInfo := ((1 : UInt8) <<< 4) ||| stype,
      stOther := if t.isHidden && t.isDefined then 2 else 0,
      stShndx := if t.isDefined then 1 else 0,
      stValue := if t.isDefined then UInt64.ofNat t.textOff else 0,
      stSize := if t.isDefined then UInt64.ofNat t.size else 0
    }
    have ⟨tl2, hb2⟩ := ih (st.intern t.name).2 ents' (idxMap.insert t.name ents.size) hw1
      (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    exact ⟨tl1 ++ tl2, by rw [hb2, hb1, ba_append_assoc]⟩

private theorem buildGlobalSymsLoop_inv (gs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (shInfo : Nat)
    (hShPos : 0 < shInfo)
    (hSh : shInfo ≤ ents.size)
    (hwf : StrTabWf st)
    (hEnts : ∀ i, i < ents.size → ents[i]!.stName < st.bytes.size ∧
      (shInfo ≤ i → symBind ents[i]!.stInfo = 1))
    (hMap : ∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < ents.size)
    (hNul : ∀ s ∈ gs, hasNulByte s.name = false)
    (hNodup : (gs.map (·.name)).Nodup) :
    let res := buildGlobalSymsLoop gs st ents idxMap
    StrTabWf res.1 ∧
    ents.size ≤ res.2.1.size ∧
    (∀ i, i < ents.size → res.2.1[i]! = ents[i]!) ∧
    (∀ i, i < res.2.1.size → res.2.1[i]!.stName < res.1.bytes.size ∧
      (shInfo ≤ i → symBind res.2.1[i]!.stInfo = 1)) ∧
    (∀ nm idx, res.2.2.get? nm = some idx → 0 < idx ∧ idx < res.2.1.size) ∧
    (∀ s ∈ gs, !(s.isDefined && !s.isGlobal) = true →
      ∃ idx, shInfo ≤ idx ∧ idx < res.2.1.size ∧
        res.2.2.get? s.name = some idx ∧
        SymMatchesDef s res.2.1[idx]! ∧
        HasCStrAt res.1.bytes res.2.1[idx]!.stName s.name) ∧
    (∀ s ∈ gs, ∃ idx, shInfo ≤ idx ∧ idx < res.2.1.size ∧
      res.2.2.get? s.name = some idx ∧
      HasCStrAt res.1.bytes res.2.1[idx]!.stName s.name) ∧
    (∀ nm idx, idxMap.get? nm = some idx → nm ∉ gs.map (·.name) →
      res.2.2.get? nm = some idx) := by
  induction gs generalizing st ents idxMap with
  | nil =>
    exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hEnts, hMap,
      fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ hg _ => hg⟩
  | cons s rest ih =>
    dsimp only [buildGlobalSymsLoop]
    have hInt := strTab_intern_sound st s.name hwf (hNul s List.mem_cons_self)
    rcases hInt with ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩
    have ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
    let stype : UInt8 := if s.isFunc && s.isDefined then 2 else 0
    let stInfo : UInt8 := ((1 : UInt8) <<< 4) ||| stype
    let stOther : UInt8 := if s.isHidden && s.isDefined then 2 else 0
    let shndx := if s.isDefined then 1 else 0
    let val := if s.isDefined then UInt64.ofNat s.textOff else 0
    let sz := if s.isDefined then UInt64.ofNat s.size else 0
    let e : SymEntry := {
      stName := (st.intern s.name).1, stInfo, stOther,
      stShndx := shndx, stValue := val, stSize := sz
    }
    have hBindE : symBind e.stInfo = 1 := by
      unfold symBind; dsimp only [e, stInfo, stype]; cases s.isFunc <;> cases s.isDefined <;> decide
    have hTypeE : symType e.stInfo = (if s.isFunc && s.isDefined then 2 else 0) := by
      unfold symType; dsimp only [e, stInfo, stype]; cases s.isFunc <;> cases s.isDefined <;> decide
    have hEnts' : ∀ i (hi : i < (ents.push e).size),
        (ents.push e)[i]!.stName < (st.intern s.name).2.bytes.size ∧
        (shInfo ≤ i → symBind (ents.push e)[i]!.stInfo = 1) := by
      intro i hi
      rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        refine ⟨?_, (hEnts i hlt).2⟩
        rw [hbytes, ba_size_append]; have := (hEnts i hlt).1; omega
      · have heq : i = ents.size := by omega
        subst heq; rw [arr_getElem!_push_eq]
        exact ⟨by show (st.intern s.name).1 < _; have := hcstr.1; omega, fun _ => hBindE⟩
    have hMap' : ∀ nm idx, (idxMap.insert s.name ents.size).get? nm = some idx →
        0 < idx ∧ idx < (ents.push e).size := by
      intro nm idx hg
      rw [Std.HashMap.get?_insert] at hg
      split at hg
      · injection hg with h; subst h; rw [Array.size_push]; omega
      · have := hMap nm idx hg; rw [Array.size_push]; omega
    have hRestNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hNul t (List.mem_cons_of_mem _ ht)
    have ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      ih (st.intern s.name).2 (ents.push e) (idxMap.insert s.name ents.size)
        (by rw [Array.size_push]; omega) hwf' hEnts' hMap' hRestNul hRestNodup
    have hGrow := buildGlobalSymsLoop_grow rest (st.intern s.name).2 (ents.push e)
      (idxMap.insert s.name ents.size) hwf' hRestNul
    have hSelfCStr : HasCStrAt (buildGlobalSymsLoop rest (st.intern s.name).2 (ents.push e)
        (idxMap.insert s.name ents.size)).1.bytes
        (buildGlobalSymsLoop rest (st.intern s.name).2 (ents.push e)
          (idxMap.insert s.name ents.size)).2.1[ents.size]!.stName s.name := by
      rw [r3 ents.size (by rw [Array.size_push]; omega), arr_getElem!_push_eq]
      rcases hGrow with ⟨tl2, htl2⟩
      rw [htl2]; exact hasCStrAt_append hcstr
    refine ⟨r1, ?_, ?_, r4, r5, ?_, ?_, ?_⟩
    · change ents.size ≤ (buildGlobalSymsLoop rest (st.intern s.name).2 (ents.push e)
        (idxMap.insert s.name ents.size)).2.1.size
      rw [Array.size_push] at r2; omega
    · intro i hi
      change (buildGlobalSymsLoop rest (st.intern s.name).2 (ents.push e)
        (idxMap.insert s.name ents.size)).2.1[i]! = ents[i]!
      rw [r3 i (by rw [Array.size_push]; omega), arr_getElem!_push_lt _ _ hi]
    · intro t ht hng
      rcases List.mem_cons.mp ht with rfl | htl
      · refine ⟨ents.size, hSh, ?_, ?_, ?_, hSelfCStr⟩
        · change ents.size < (buildGlobalSymsLoop rest (st.intern t.name).2 (ents.push e)
            (idxMap.insert t.name ents.size)).2.1.size
          rw [Array.size_push] at r2; omega
        · apply r8 t.name ents.size (by rw [Std.HashMap.get?_insert]; simp) hNotInRest
        · change SymMatchesDef t (buildGlobalSymsLoop rest (st.intern t.name).2 (ents.push e)
            (idxMap.insert t.name ents.size)).2.1[ents.size]!
          rw [r3 ents.size (by rw [Array.size_push]; omega), arr_getElem!_push_eq]
          unfold SymMatchesDef
          have hlgf : (t.isDefined && !t.isGlobal) = false := by
            cases hb : (t.isDefined && !t.isGlobal) <;> simp_all
          simp only [hlgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hBindE, hTypeE, rfl, rfl, rfl, rfl⟩
      · exact r6 t htl hng
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · refine ⟨ents.size, hSh, ?_,
          r8 t.name ents.size (by rw [Std.HashMap.get?_insert]; simp) hNotInRest, hSelfCStr⟩
        change ents.size < (buildGlobalSymsLoop rest (st.intern t.name).2 (ents.push e)
          (idxMap.insert t.name ents.size)).2.1.size
        rw [Array.size_push] at r2; omega
      · exact r7 t htl
    · intro nm idx hg hnm
      have hne : s.name ≠ nm := fun heq => hnm (by simp [heq])
      have hnotr : nm ∉ rest.map (·.name) := fun hm => hnm (List.mem_cons_of_mem _ hm)
      apply r8 nm idx _ hnotr
      rw [Std.HashMap.get?_insert]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hg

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
    (∀ ms ∈ inp.mapSyms, ms.name.isEmpty = false ∧ hasNulByte ms.name = false) := by
  unfold buildSymTab at h
  by_cases hsn : (inp.syms.any (fun s => hasNulByte s.name)) = true
  · simp [hsn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hsn, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hrn : (inp.relocs.any (fun r => hasNulByte r.sym)) = true
  · simp [hrn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hrn, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hmn : (inp.mapSyms.any (fun ms => ms.name.isEmpty || hasNulByte ms.name)) = true
  · simp [hmn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [Bool.eq_false_iff.mpr hmn, Bool.false_eq_true, ↓reduceIte] at h
  have hSymNul : ∀ s ∈ inp.syms, hasNulByte s.name = false := by
    intro s hs; exact Bool.eq_false_iff.mpr fun ht => hsn (List.any_eq_true.mpr ⟨s, hs, ht⟩)
  have hRelNul : ∀ r ∈ inp.relocs, hasNulByte r.sym = false := by
    intro r hr; exact Bool.eq_false_iff.mpr fun ht => hrn (List.any_eq_true.mpr ⟨r, hr, ht⟩)
  have hMapOk : ∀ ms ∈ inp.mapSyms, ms.name.isEmpty = false ∧ hasNulByte ms.name = false := by
    intro ms hms
    refine ⟨Bool.eq_false_iff.mpr fun ht =>
        hmn (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩),
      Bool.eq_false_iff.mpr fun ht =>
        hmn (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩)⟩
  simp only [forIn_loop1_eq, forIn_loop2_eq, forIn_mapSyms_eq, forIn_localSyms_eq,
    forIn_globalSyms_eq] at h
  cases hl1 : buildSymLoop1 inp.syms {} [] [] with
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
      have hEqFinal :
          (let r1 := buildMapSymsLoop inp.mapSyms StrTab.empty initEnts
           let r2 := buildLocalSymsLoop loc r1.1 r1.2 {}
           let r3 := buildGlobalSymsLoop glob2 r2.1 r2.2.1 r2.2.2
           (r3.2.1, r2.2.1.size, r3.1, r3.2.2)) = (entries, shInfo, strtab, idxMap) := by
        cases hts : inp.emitTextSectionSym <;>
          simpa [initEnts, hts] using h
      simp only [Prod.mk.injEq] at hEqFinal
      rcases hEqFinal with ⟨rfl, rfl, rfl, rfl⟩
      have ⟨hSeen1, hNodup1, hLoc1, _, hSyms1, _, _, hLocNul1, hGlobNul1⟩ :=
        buildSymLoop1_inv inp.syms {} seen1 [] [] loc glob1
          (fun x => by simp) List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
          hSymNul (fun _ hm => by cases hm) (fun _ hm => by cases hm) hl1
      have ⟨_, hNodup2, hGlobSub, hGlobNul2, hRels2⟩ :=
        buildSymLoop2_inv inp.mach inp.relocs loc seen1 seen2 glob1 glob2
          hSeen1 hNodup1 hRelNul hGlobNul1 hl2
      have hLocNodup : (loc.map (·.name)).Nodup := (List.nodup_append.mp hNodup2).1
      have hGlobNodup : (glob2.map (·.name)).Nodup := (List.nodup_append.mp hNodup2).2.1
      have hDisj : ∀ nm, nm ∈ loc.map (·.name) → nm ∉ glob2.map (·.name) := by
        intro nm hl hg; exact (List.nodup_append.mp hNodup2).2.2 nm hl nm hg rfl
      have hInitSz : 0 < initEnts.size := by
        cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
      have hInit0 : initEnts[0]! =
          { stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 } := by
        cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
      have hInitLocal : ∀ i, i < initEnts.size → symBind initEnts[i]!.stInfo = 0 ∧
          initEnts[i]!.stName < StrTab.empty.bytes.size := by
        have hStSz : 0 < StrTab.empty.bytes.size := strTab_empty_wf.1
        cases hts : inp.emitTextSectionSym with
        | false =>
          intro i hi
          have : i = 0 := by simp [initEnts, hts] at hi; omega
          subst this
          refine ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
        | true =>
          intro i hi
          have : i = 0 ∨ i = 1 := by simp [initEnts, hts] at hi; omega
          rcases this with rfl | rfl
          · refine ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
          · refine ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
      have hMapRes := buildMapSymsLoop_inv inp.mapSyms StrTab.empty initEnts
        strTab_empty_wf hInitLocal (fun ms hms => (hMapOk ms hms).2)
      rcases hMapRes with ⟨hwfM, hSzM, hPresM, hLocM⟩
      let stM := (buildMapSymsLoop inp.mapSyms StrTab.empty initEnts).1
      let entsM := (buildMapSymsLoop inp.mapSyms StrTab.empty initEnts).2
      have hPosM : 0 < entsM.size := by dsimp only [entsM]; omega
      have hLocRes := buildLocalSymsLoop_inv loc stM entsM {} hPosM hwfM hLocM
        (fun _ _ hg => by simp at hg) hLoc1 hLocNul1 hLocNodup
      rcases hLocRes with ⟨hwfL, hSzL, hPresL, hLocL, hMapL, hSymsL, _⟩
      let stL := (buildLocalSymsLoop loc stM entsM {}).1
      let entsL := (buildLocalSymsLoop loc stM entsM {}).2.1
      let idxL := (buildLocalSymsLoop loc stM entsM {}).2.2
      have hPosL : 0 < entsL.size := by dsimp only [entsL]; omega
      have hGlobRes := buildGlobalSymsLoop_inv glob2 stL entsL idxL entsL.size hPosL (Nat.le_refl _)
        hwfL (fun i hi => ⟨(hLocL i hi).2, fun hge => by omega⟩) hMapL hGlobNul2 hGlobNodup
      rcases hGlobRes with ⟨hwfG, hSzG, hPresG, hEntsG, hMapG, hSymsG, hAnyG, hPresIdxG⟩
      have hGrowG := buildGlobalSymsLoop_grow glob2 stL entsL idxL hwfL hGlobNul2
      dsimp only [stM, entsM, stL, entsL, idxL] at hSzM hSzL hSzG hPresM hPresL hPresG ⊢
      dsimp only [stM, entsM, stL, entsL, idxL] at hLocM hLocL hEntsG hMapL hMapG
      dsimp only [stM, entsM, stL, entsL, idxL] at hSymsL hSymsG hAnyG hPresIdxG
      refine ⟨hwfG, by omega, hSzG, ?_, ?_, ?_, ?_, hMapG, ?_, ?_, hMapOk⟩
      · rw [hPresG 0 (by omega), hPresL 0 (by omega), hPresM 0 hInitSz, hInit0]
      · intro i hi
        rw [hPresG i hi]; exact (hLocL i hi).1
      · intro i hge hlt
        exact (hEntsG i hlt).2 hge
      · intro i hlt
        exact (hEntsG i hlt).1
      · intro s hs
        have ⟨hne, hInLoc, hInGlob⟩ := hSyms1 s hs
        refine ⟨hne, hSymNul s hs, ?_⟩
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · have hsl : s ∈ loc := hInLoc hlg
          rcases hSymsL s hsl with ⟨idx, _, hidxL, hgetL, hmatch, hcstrL⟩
          have hnmLoc : s.name ∈ loc.map (·.name) := List.mem_map.mpr ⟨s, hsl, rfl⟩
          have hgetG := hPresIdxG s.name idx hgetL (hDisj s.name hnmLoc)
          refine ⟨idx, by omega, hgetG, fun _ => hidxL, fun hf => absurd hlg (by simp [hf]), ?_, ?_⟩
          · rw [hPresG idx hidxL]; exact hmatch
          · rw [hPresG idx hidxL]
            rcases hGrowG with ⟨tl, htl⟩
            rw [htl]; exact hasCStrAt_append hcstrL
        · have hlgf : (s.isDefined && !s.isGlobal) = false := Bool.eq_false_iff.mpr hlg
          have hsg1 : s ∈ glob1 := hInGlob hlgf
          have hsg2 : s ∈ glob2 := hGlobSub s hsg1
          rcases hSymsG s hsg2 (by simp [hlgf]) with ⟨idx, hge, hlt, hgetG, hmatch, hcstrG⟩
          exact ⟨idx, hlt, hgetG, fun ht => absurd ht hlg, fun _ => hge, hmatch, hcstrG⟩
      · intro r hr
        have ⟨hv, hne, hmem⟩ := hRels2 r hr
        refine ⟨hv, hne, hRelNul r hr, ?_⟩
        rcases List.mem_append.mp hmem with hml | hmg
        · rcases List.mem_map.mp hml with ⟨s, hsl, hnm⟩
          rcases hSymsL s hsl with ⟨idx, hpos, hidxL, hgetL, _, hcstrL⟩
          have hgetG := hPresIdxG s.name idx hgetL (hDisj s.name (hnm ▸ hml))
          refine ⟨idx, hpos, by omega, hnm ▸ hgetG, ?_⟩
          rw [← hnm, hPresG idx hidxL]
          rcases hGrowG with ⟨tl, htl⟩
          rw [htl]; exact hasCStrAt_append hcstrL
        · rcases List.mem_map.mp hmg with ⟨s, hsg, hnm⟩
          rcases hAnyG s hsg with ⟨idx, hge, hlt, hgetG, hcstrG⟩
          exact ⟨idx, by omega, hlt, hnm ▸ hgetG, hnm ▸ hcstrG⟩

/-! ## 6. Serialization Loop Lemmas (`.rela.text`, `.symtab`, `shdrs`) -/

private def serializeRelasLoop (textSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) : Except String ByteArray :=
  match relocs with
  | [] => .ok acc
  | r :: rest =>
    if r.offset > textSize then
      .error s!"Elf64: relocation offset {r.offset} exceeds .text size {textSize}"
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
      if r.offset > textSize then do
        throw s!"Elf64: relocation offset {r.offset} exceeds .text size {textSize}"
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
    by_cases ho : r.offset > textSize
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
        r.offset ≤ textSize ∧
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
    by_cases ho : r.offset > textSize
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

private def serializeSymsLoop (ents : List SymEntry) (acc : ByteArray) : ByteArray :=
  match ents with
  | [] => acc
  | e :: rest => serializeSymsLoop rest (pushSymEntry acc e)

private theorem forIn_syms_eq (ents : Array SymEntry) (acc : ByteArray) :
    (forIn (m := Except String) ents acc fun e symBytes =>
      pure (ForInStep.yield (pushSymEntry symBytes e))) =
      .ok (serializeSymsLoop ents.toList acc) := by
  have hlist : ∀ (xs : List SymEntry) (a : ByteArray),
      (forIn (m := Except String) xs a fun e symBytes =>
        pure (ForInStep.yield (pushSymEntry symBytes e))) =
        .ok (serializeSymsLoop xs a) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro a
      rw [List.forIn_cons]
      simp only [serializeSymsLoop, pure, Except.pure, bind, Except.bind]
      exact ih _
  rw [← Array.forIn_toList]
  exact hlist ents.toList acc

private theorem serializeSymsLoop_sound (ents : List SymEntry) (acc : ByteArray) :
    ∃ tail, serializeSymsLoop ents acc = acc ++ tail ∧
      tail.size = 24 * ents.length ∧
      ∀ (i : Nat) (hi : i < ents.length), SymEntryAt tail (24 * i) ents[i] := by
  induction ents generalizing acc with
  | nil =>
    exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun i hi => by simp at hi⟩
  | cons e rest ih =>
    simp only [serializeSymsLoop]
    rw [pushSymEntry_eq_append acc e]
    rcases ih (acc ++ pushSymEntry ByteArray.empty e) with ⟨tail, hout, htsz, hrest⟩
    have hesz : (pushSymEntry ByteArray.empty e).size = 24 := by
      simp only [pushSymEntry_size, ba_empty_size]
    refine ⟨pushSymEntry ByteArray.empty e ++ tail, by rw [hout, ba_append_assoc], ?_, ?_⟩
    · rw [ba_size_append, hesz, htsz, List.length_cons]; omega
    · intro i hi
      cases i with
      | zero =>
        refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
        rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left (by omega)]
        simpa [hesz] using ba_extract_self (pushSymEntry ByteArray.empty e)
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        rcases hrest i' hi' with ⟨hsz', hext'⟩
        refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
        rw [ba_extract_append_right (by rw [hesz]; omega)]
        have h1 : 24 * (i' + 1) - (pushSymEntry ByteArray.empty e).size = 24 * i' := by
          rw [hesz]; omega
        have h2 : 24 * (i' + 1) + 24 - (pushSymEntry ByteArray.empty e).size = 24 * i' + 24 := by
          rw [hesz]; omega
        rw [h1, h2]
        exact hext'

private def serializeShdrsLoop (shdrs : List Shdr) (acc : ByteArray) : ByteArray :=
  match shdrs with
  | [] => acc
  | sh :: rest => serializeShdrsLoop rest (pushShdr acc sh)

private theorem forIn_shdrs_eq (shdrs : Array Shdr) (acc : ByteArray) :
    (forIn (m := Except String) shdrs acc fun sh body =>
      pure (ForInStep.yield (pushShdr body sh))) =
      .ok (serializeShdrsLoop shdrs.toList acc) := by
  have hlist : ∀ (xs : List Shdr) (a : ByteArray),
      (forIn (m := Except String) xs a fun sh body =>
        pure (ForInStep.yield (pushShdr body sh))) =
        .ok (serializeShdrsLoop xs a) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons sh rest ih =>
      intro a
      rw [List.forIn_cons]
      simp only [serializeShdrsLoop, pure, Except.pure, bind, Except.bind]
      exact ih _
  rw [← Array.forIn_toList]
  exact hlist shdrs.toList acc

private theorem serializeShdrsLoop_sound (shdrs : List Shdr) (acc : ByteArray) :
    ∃ tail, serializeShdrsLoop shdrs acc = acc ++ tail ∧
      tail.size = 64 * shdrs.length ∧
      ∀ (i : Nat) (hi : i < shdrs.length), ShdrAt tail (64 * i) shdrs[i] := by
  induction shdrs generalizing acc with
  | nil =>
    exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun i hi => by simp at hi⟩
  | cons sh rest ih =>
    simp only [serializeShdrsLoop]
    rw [pushShdr_eq_append acc sh]
    rcases ih (acc ++ pushShdr ByteArray.empty sh) with ⟨tail, hout, htsz, hrest⟩
    have hesz : (pushShdr ByteArray.empty sh).size = 64 := by
      simp only [pushShdr_size, ba_empty_size]
    refine ⟨pushShdr ByteArray.empty sh ++ tail, by rw [hout, ba_append_assoc], ?_, ?_⟩
    · rw [ba_size_append, hesz, htsz, List.length_cons]; omega
    · intro i hi
      cases i with
      | zero =>
        refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
        rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left (by omega)]
        simpa [hesz] using ba_extract_self (pushShdr ByteArray.empty sh)
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        rcases hrest i' hi' with ⟨hsz', hext'⟩
        refine ⟨by rw [ba_size_append, hesz]; omega, ?_⟩
        rw [ba_extract_append_right (by rw [hesz]; omega)]
        have h1 : 64 * (i' + 1) - (pushShdr ByteArray.empty sh).size = 64 * i' := by
          rw [hesz]; omega
        have h2 : 64 * (i' + 1) + 64 - (pushShdr ByteArray.empty sh).size = 64 * i' + 64 := by
          rw [hesz]; omega
        rw [h1, h2]
        exact hext'

/-! ## 7. Master ELF64 `ET_REL` Soundness Theorems -/

/-- Complete verified layout record for an ELF64 `ET_REL` object emitted by `serializeElf64`. -/
structure Elf64SoundWitness (inp : Elf64Input) (elf : ByteArray) where
  shnum : Nat
  shstrtabIdx : Nat
  shoff : Nat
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
  /-- Exact `.text` byte embedding at `[64, 64 + inp.text.size)`. -/
  text_bounds : 64 + inp.text.size ≤ shoff
  text_exact : elf.extract 64 (64 + inp.text.size) = inp.text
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
      r.offset ≤ inp.text.size ∧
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
  /-- `.shstrtab` embedded verbatim and resolves `.text`, `.note.GNU-stack`, `.rela.text`,
  `.symtab`, `.strtab`, and `.shstrtab` names. -/
  shstr_bounds : shstrOff + shstrBytes.size ≤ shoff
  shstr_exact : elf.extract shstrOff (shstrOff + shstrBytes.size) = shstrBytes
  shstr_text_name : HasCStrAt shstrBytes shdrs[1]!.shName ".text"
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
  have h1 := strTab_intern_sound StrTab.empty ".text" strTab_empty_wf (by decide)
  have hwf1 := h1.1
  have h2 : StrTabWf (if hasRodata then (StrTab.empty.intern ".text").2.intern ".rodata"
      else (0, (StrTab.empty.intern ".text").2)).2 ∧
      (∃ tl, (if hasRodata then (StrTab.empty.intern ".text").2.intern ".rodata"
      else (0, (StrTab.empty.intern ".text").2)).2.bytes =
        (StrTab.empty.intern ".text").2.bytes ++ tl) ∧
      (hasRodata = true →
        HasCStrAt (if hasRodata then (StrTab.empty.intern ".text").2.intern ".rodata"
        else (0, (StrTab.empty.intern ".text").2)).2.bytes
        (if hasRodata then (StrTab.empty.intern ".text").2.intern ".rodata"
        else (0, (StrTab.empty.intern ".text").2)).1 ".rodata") := by
    cases hasRodata with
    | false => exact ⟨hwf1, ⟨ByteArray.empty, (ba_append_empty _).symm⟩, fun h => by cases h⟩
    | true =>
      have hr := strTab_intern_sound (StrTab.empty.intern ".text").2 ".rodata" hwf1 (by decide)
      exact ⟨hr.1, hr.2.2.1, fun _ => hr.2.1⟩
  let s2 := if hasRodata then (StrTab.empty.intern ".text").2.intern ".rodata"
    else (0, (StrTab.empty.intern ".text").2)
  have h3 := strTab_intern_sound s2.2 ".note.GNU-stack" h2.1 (by decide)
  have h4 := strTab_intern_sound (s2.2.intern ".note.GNU-stack").2 ".rela.text" h3.1 (by decide)
  have h5 := strTab_intern_sound ((s2.2.intern ".note.GNU-stack").2.intern ".rela.text").2
    ".symtab" h4.1 (by decide)
  have h6 := strTab_intern_sound
    (((s2.2.intern ".note.GNU-stack").2.intern ".rela.text").2.intern ".symtab").2 ".strtab" h5.1
    (by decide)
  have h7 := strTab_intern_sound
    ((((s2.2.intern ".note.GNU-stack").2.intern ".rela.text").2.intern ".symtab").2.intern
      ".strtab").2 ".shstrtab" h6.1 (by decide)
  rcases h2.2.1 with ⟨tl2, htl2⟩
  rcases h3.2.2.1 with ⟨tl3, htl3⟩
  rcases h4.2.2.1 with ⟨tl4, htl4⟩
  rcases h5.2.2.1 with ⟨tl5, htl5⟩
  rcases h6.2.2.1 with ⟨tl6, htl6⟩
  rcases h7.2.2.1 with ⟨tl7, htl7⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7.2.1⟩
  · rw [htl7, htl6, htl5, htl4, htl3, htl2]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (hasCStrAt_append h1.2.1)))))
  · intro hr
    rw [htl7, htl6, htl5, htl4, htl3]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (h2.2.2 hr)))))
  · rw [htl7, htl6, htl5, htl4]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append h3.2.1)))
  · rw [htl7, htl6, htl5]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append h4.2.1))
  · rw [htl7, htl6]
    exact hasCStrAt_append (hasCStrAt_append h5.2.1)
  · rw [htl7]
    exact hasCStrAt_append h6.2.1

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

/-- Master soundness theorem for `LeanQbe.T.Asm.serializeElf64` (`<= std3`, `0` `sorry`). -/
theorem serializeElf64_sound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    Nonempty (Elf64SoundWitness inp elf) := by
  unfold serializeElf64 at h
  cases hsym : buildSymTab inp with
  | error e => simp [hsym, bind, Except.bind] at h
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
        hSymDefs, hRelSyms, _⟩
      have hRelSnd := serializeRelasLoop_sound inp.text.size idxMap inp.relocs
        ByteArray.empty relaTail hrel
      rcases hRelSnd with ⟨relaTail', hRelaEq, hRelaSz, hRelaAt⟩
      rw [ba_empty_append] at hRelaEq; subst hRelaEq
      have hSymsLoop := serializeSymsLoop_sound symEntries.toList ByteArray.empty
      rcases hSymsLoop with ⟨symTail, hSymBytesEq, hSymBytesSz, hSymAt⟩
      rw [ba_empty_append] at hSymBytesEq
      let z64 : ByteArray := (List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty
      have hz64 : z64.size = 64 := by
        rw [foldl_push_zero_size, ba_empty_size, List.length_range']
      let hasRodata := !inp.rodata.isEmpty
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
      let bRod : ByteArray :=
        if hasRodata then padTo8 bText ++ inp.rodata else bText
      have hRodPad : ∃ rodSeg : ByteArray, bRod = bText ++ rodSeg := by
        cases hhr : hasRodata with
        | false => exact ⟨ByteArray.empty, by simp [bRod, hhr]⟩
        | true =>
          rcases padTo8_spec bText with ⟨padR, _, hpadR, _⟩
          exact ⟨padR ++ inp.rodata, by simp [bRod, hhr, hpadR, ba_append_assoc]⟩
      rcases hRodPad with ⟨rodSeg, hbRodEq⟩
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
            shOffset := UInt64.ofNat (padTo8 bText).size, shSize := UInt64.ofNat inp.rodata.size,
            shLink := 0, shInfo := 0, shAddrAlign := 8, shEntSize := 0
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
      have hShdrsLoop := serializeShdrsLoop_sound shdrs.toList bShPre
      rcases hShdrsLoop with ⟨shTail, hShTailEq, hShTailSz, hShAt⟩
      let hdr := pushEhdr ByteArray.empty inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
      have hBodyFull : serializeShdrsLoop shdrs.toList bShPre =
          z64 ++ (inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++ symTail ++
            strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
        rw [hShTailEq]
        simp only [bShPre, hpadSh, bShstr, bStr, bSym, bSymPre, hpadSym, bRela, bRelaPre,
          hpadRela, hbRodEq, bText, ba_append_assoc]
      have hElfEq : elf = hdr ++ (inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
          symTail ++ strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
        have h' : hdr ++ (serializeShdrsLoop shdrs.toList bShPre).extract 64
            (serializeShdrsLoop shdrs.toList bShPre).size = elf := by
          cases hro : inp.rodata.isEmpty
          · simp only [hdr, shoff, shstrOff, strOff, symOff, relaOff, bShPre, bShstr, bStr, bSym,
              bSymPre, bRela, bRelaPre, bRod, bText, z64, hasRodata, noteIdx, symtabIdx, strtabIdx,
              shstrtabIdx, shnum, shdrs, shstr, p1, p2, p3, p4, p5, p6, p7, hSymBytesEq, hro,
              Bool.not_false, ↓reduceIte] at h ⊢
            exact Except.ok.inj h
          · simp only [hdr, shoff, shstrOff, strOff, symOff, relaOff, bShPre, bShstr, bStr, bSym,
              bSymPre, bRela, bRelaPre, bRod, bText, z64, hasRodata, noteIdx, symtabIdx, strtabIdx,
              shstrtabIdx, shnum, shdrs, shstr, p1, p2, p3, p4, p5, p6, p7, hSymBytesEq, hro,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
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
      have hElfSz : elf.size = shoff + 64 * shnum := by
        rw [hElfEq, ba_size_append, hHdrSz]
        simp only [ba_size_append, hShTailSz, Array.length_toList, hShdrsSz]
        omega
      have hShstrNames := shstr_names_sound hasRodata
      have hElfPre64 : elf.extract 0 64 = hdr := by
        rw [hElfEq, ba_extract_append_left (by omega), ← hHdrSz, ba_extract_self]
      have hRead16Elf : ∀ off, off + 2 ≤ 64 → readU16LE elf off = readU16LE hdr off := by
        intro off ho
        unfold readU16LE
        rw [hElfEq, readU8_append_left (by omega), readU8_append_left (by omega)]
      have hRead32Elf : ∀ off, off + 4 ≤ 64 → readU32LE elf off = readU32LE hdr off := by
        intro off ho
        unfold readU32LE
        rw [hElfEq, readU8_append_left (by omega), readU8_append_left (by omega),
          readU8_append_left (by omega), readU8_append_left (by omega)]
      have hRead64Elf : ∀ off, off + 8 ≤ 64 → readU64LE elf off = readU64LE hdr off := by
        intro off ho
        unfold readU64LE readU32LE
        rw [hElfEq, readU8_append_left (by omega), readU8_append_left (by omega),
          readU8_append_left (by omega), readU8_append_left (by omega),
          readU8_append_left (by omega), readU8_append_left (by omega),
          readU8_append_left (by omega), readU8_append_left (by omega)]
      have hElfRelaSlice : elf.extract relaOff (relaOff + relaTail.size) = relaTail := by
        have hgroup : elf = (hdr ++ inp.text ++ rodSeg ++ padRela) ++ relaTail ++
            (padSym ++ symTail ++ strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
          rw [hElfEq]; simp only [ba_append_assoc]
        have hpre : (hdr ++ inp.text ++ rodSeg ++ padRela).size = relaOff := by
          simp only [ba_size_append, hHdrSz]; omega
        rw [hgroup, ← hpre]
        exact ba_extract_mid _ _ _
      have hElfSymSlice : elf.extract symOff (symOff + symTail.size) = symTail := by
        have hgroup : elf = (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym) ++
            symTail ++ (strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
          rw [hElfEq]; simp only [ba_append_assoc]
        have hpre : (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym).size = symOff := by
          simp only [ba_size_append, hHdrSz]; omega
        rw [hgroup, ← hpre]
        exact ba_extract_mid _ _ _
      have hElfStrSlice : elf.extract strOff (strOff + strtab.bytes.size) = strtab.bytes := by
        have hgroup : elf = (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail) ++ strtab.bytes ++ (shstr.bytes ++ padSh ++ shTail) := by
          rw [hElfEq]; simp only [ba_append_assoc]
        have hpre : (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail).size = strOff := by
          simp only [ba_size_append, hHdrSz]; omega
        rw [hgroup, ← hpre]
        exact ba_extract_mid _ _ _
      have hElfShstrSlice : elf.extract shstrOff (shstrOff + shstr.bytes.size) = shstr.bytes := by
        have hgroup : elf = (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail ++ strtab.bytes) ++ shstr.bytes ++ (padSh ++ shTail) := by
          rw [hElfEq]; simp only [ba_append_assoc]
        have hpre : (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail ++ strtab.bytes).size = shstrOff := by
          simp only [ba_size_append, hHdrSz]; omega
        rw [hgroup, ← hpre]
        exact ba_extract_mid _ _ _
      have hElfShSlice : elf.extract shoff (shoff + shTail.size) = shTail := by
        have hgroup : elf = (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail ++ strtab.bytes ++ shstr.bytes ++ padSh) ++ shTail ++ ByteArray.empty := by
          rw [hElfEq, ba_append_empty]; simp only [ba_append_assoc]
        have hpre : (hdr ++ inp.text ++ rodSeg ++ padRela ++ relaTail ++ padSym ++
            symTail ++ strtab.bytes ++ shstr.bytes ++ padSh).size = shoff := by
          simp only [ba_size_append, hHdrSz]; omega
        rw [hgroup, ← hpre]
        exact ba_extract_mid _ _ _
      have hSymEntryAt : ∀ i (hi : i < symEntries.size),
          SymEntryAt elf (symOff + 24 * i) symEntries[i] := by
        intro i hi
        have hiL : i < symEntries.toList.length := by simpa using hi
        rcases hSymAt i hiL with ⟨hsz', hext'⟩
        refine ⟨by omega, ?_⟩
        have hsub := ba_extract_sub (a := elf) (s1 := symOff) (e1 := symOff + symTail.size)
          (s2 := 24 * i) (e2 := 24 * i + 24) (by omega)
        rw [hElfSymSlice] at hsub
        rw [Nat.add_assoc, ← hsub, hext']
        rfl
      refine ⟨{
        shnum, shstrtabIdx, shoff, relaOff, symOff, strOff, shstrOff,
        symEntries, symShInfo, strtabBytes := strtab.bytes, shstrBytes := shstr.bytes, shdrs,
        shnum_eq := hShnumEq,
        shstrtabIdx_eq := by omega,
        shdrs_size := hShdrsSz,
        shoff_align := hshAlign,
        elf_size := hElfSz,
        ehdr_ident := by
          rw [hElfEq, ba_extract_append_left (by omega)]
          exact hHdrF.2.1,
        ehdr_type := by rw [hRead16Elf 16 (by decide)]; exact hHdrF.2.2.1,
        ehdr_mach := by rw [hRead16Elf 18 (by decide)]; exact hHdrF.2.2.2.1,
        ehdr_version := by rw [hRead32Elf 20 (by decide)]; exact hHdrF.2.2.2.2.1,
        ehdr_entry := by rw [hRead64Elf 24 (by decide)]; exact hHdrF.2.2.2.2.2.1,
        ehdr_phoff := by rw [hRead64Elf 32 (by decide)]; exact hHdrF.2.2.2.2.2.2.1,
        ehdr_shoff := by rw [hRead64Elf 40 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.1,
        ehdr_ehsize := by rw [hRead16Elf 52 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.1,
        ehdr_phentsize := by rw [hRead16Elf 54 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.1,
        ehdr_phnum := by rw [hRead16Elf 56 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.1,
        ehdr_shentsize := by rw [hRead16Elf 58 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ehdr_shnum := by
          rw [hRead16Elf 60 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have : shnum < 65536 := by rw [hShnumEq]; cases inp.rodata.isEmpty <;> decide
          exact Nat.mod_eq_of_lt this,
        ehdr_shstrndx := by
          rw [hRead16Elf 62 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          have : shstrtabIdx < 65536 := by
            have : shnum < 65536 := by rw [hShnumEq]; cases inp.rodata.isEmpty <;> decide
            omega
          exact Nat.mod_eq_of_lt this,
        text_bounds := by omega,
        text_exact := by
          have hgroup : elf = hdr ++ inp.text ++ (rodSeg ++ padRela ++ relaTail ++ padSym ++
              symTail ++ strtab.bytes ++ shstr.bytes ++ padSh ++ shTail) := by
            rw [hElfEq]; simp only [ba_append_assoc]
          rw [hgroup, ← hHdrSz]
          exact ba_extract_mid _ _ _,
        shdr_at := by
          intro i hi
          have hiL : i < shdrs.toList.length := by simpa using hi
          rcases hShAt i hiL with ⟨hsz', hext'⟩
          refine ⟨by omega, ?_⟩
          have hsub := ba_extract_sub (a := elf) (s1 := shoff) (e1 := shoff + shTail.size)
            (s2 := 64 * i) (e2 := 64 * i + 64) (by omega)
          rw [hElfShSlice] at hsub
          rw [Nat.add_assoc, ← hsub, hext']
          rfl,
        text_shdr := by
          cases hro : inp.rodata.isEmpty <;>
            simp [shdrs, hasRodata, hro, hz64],
        note_nx_stack := by
          cases hro : inp.rodata.isEmpty <;>
            simp [shdrs, hasRodata, hro],
        rela_shdr := by
          cases hro : inp.rodata.isEmpty <;>
            simp [shdrs, hasRodata, hro, noteIdx, symtabIdx, hRelaSz],
        rela_bounds := by omega,
        rela_entries := by
          intro j hj
          have ⟨ho, symIdx, hg, hre⟩ := hRelaAt j hj
          have hrmem : inp.relocs[j] ∈ inp.relocs := List.getElem_mem hj
          have ⟨hvm, _, _, idx', hpos', hlt', hg', hcstr'⟩ := hRelSyms inp.relocs[j] hrmem
          have hidxEq : symIdx = idx' := Option.some.inj (hg.symm.trans hg')
          subst hidxEq
          have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hlt']
          refine ⟨ho, hvm, symIdx, hlt', hpos', heqEnt ▸ hSymEntryAt symIdx hlt', hcstr', ?_⟩
          rcases hre with ⟨hsz', hext'⟩
          refine ⟨by omega, ?_⟩
          have hsub := ba_extract_sub (a := elf) (s1 := relaOff) (e1 := relaOff + relaTail.size)
            (s2 := 24 * j) (e2 := 24 * j + 24) (by omega)
          rw [hElfRelaSlice] at hsub
          rw [Nat.add_assoc, ← hsub, hext'],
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
        sym_def_present := by
          intro s hs
          rcases hSymDefs s hs with ⟨_, _, idx, hlt, _, hLocIdx, hGlobIdx, hMatch, hCStr⟩
          refine ⟨idx, hlt, hLocIdx, hGlobIdx, hMatch, ?_, hCStr⟩
          have heq : symEntries[idx]! = symEntries[idx] := by simp [hlt]
          rw [heq]; exact hSymEntryAt idx hlt,
        shstr_bounds := by omega,
        shstr_exact := hElfShstrSlice,
        shstr_text_name := by
          have hnm : shdrs[1]!.shName = p1.1 := by
            cases hhr : hasRodata <;> simp [shdrs, hhr]
          rw [hnm]; exact (shstr_names_sound hasRodata).1,
        shstr_note_name := by
          dsimp only
          have hnm : shdrs[if inp.rodata.isEmpty then 2 else 3]!.shName = p3.1 := by
            cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]
          rw [hnm]; exact (shstr_names_sound hasRodata).2.2.1,
        shstr_rela_name := by
          dsimp only
          have hnm : shdrs[(if inp.rodata.isEmpty then 2 else 3) + 1]!.shName = p4.1 := by
            cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]
          rw [hnm]; exact (shstr_names_sound hasRodata).2.2.2.1,
        shstr_sym_name := by
          dsimp only
          have hnm : shdrs[(if inp.rodata.isEmpty then 2 else 3) + 2]!.shName = p5.1 := by
            cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]
          rw [hnm]; exact (shstr_names_sound hasRodata).2.2.2.2.1,
        shstr_str_name := by
          dsimp only
          have hnm : shdrs[(if inp.rodata.isEmpty then 2 else 3) + 3]!.shName = p6.1 := by
            cases hro : inp.rodata.isEmpty <;> simp [shdrs, hasRodata, hro]
          rw [hnm]; exact (shstr_names_sound hasRodata).2.2.2.2.2.1,
        shstr_shstr_name := by
          have hnm : shdrs[shstrtabIdx]!.shName = p7.1 := by
            cases hhr : hasRodata <;> simp [shdrs, shstrtabIdx, noteIdx, hhr]
          rw [hnm]; exact (shstr_names_sound hasRodata).2.2.2.2.2.2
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
  unfold SymMatchesDef at hmatch
  simp only [hdef, hglob, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hfunc, Bool.and_self] at hmatch
  exact ⟨w, idx, hge hng, hlt, hmatch.1, hmatch.2.1, hmatch.2.2.2.1,
    hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr⟩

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
