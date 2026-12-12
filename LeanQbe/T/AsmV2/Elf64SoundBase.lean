/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
import Std.Data.HashMap.Lemmas

/-!
# ELF64 Soundness Core Decoders, ByteArray Algebra, `Ehdr`, & `StrTab` (`AsmV2.Elf64SoundBase`)

Pure foundational definitions and lemmas shared by `LeanQbe.T.AsmV2.Elf64Sound`:
* Little-endian byte decoders (`readU8`, `readU16LE`, `readU32LE`, `readU64LE`) and record
  predicates (`HasCStrAt`, `RelaEntryAt`, `SymEntryAt`, `ShdrAt`, `SymMatchesDefAt`,
  `SymMatchesDef`).
* `ByteArray` concatenation/extraction/push/alignment algebra (`padToAlign_spec`, `padTo8_spec`).
* Little-endian round-trip lemmas (`readU16LE_pushU16LE`, `readU32LE_pushU32LE`,
  `readU64LE_pushU64LE`) and `pushEhdr_fields`.
* String-table invariant `StrTabWf`, `strTab_empty_wf`, and `strTab_intern_sound`.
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

/-- Expected `SymEntry` fields (modulo `stName`) for a declared `ElfSymDef` given whether `.rodata`
is present (`hasRodata`, determining `.data.rel.ro`'s section index `7` vs `8`). -/
@[expose] def SymMatchesDefAt (hasRodata : Bool) (s : ElfSymDef) (e : SymEntry) : Prop :=
  if s.isDefined && !s.isGlobal then
    symBind e.stInfo = 0 ∧
    symType e.stInfo = symDefType s ∧
    e.stOther = (if s.isHidden then 2 else 0) ∧
    e.stShndx = symDefShndxAt hasRodata s ∧
    e.stValue = UInt64.ofNat s.textOff ∧
    e.stSize = UInt64.ofNat s.size
  else
    symBind e.stInfo = 1 ∧
    symType e.stInfo = symDefType s ∧
    e.stOther = (if s.isHidden && s.isDefined then 2 else 0) ∧
    e.stShndx = symDefShndxAt hasRodata s ∧
    e.stValue = (if s.isDefined then UInt64.ofNat s.textOff else 0) ∧
    e.stSize = (if s.isDefined then UInt64.ofNat s.size else 0)

/-- 2-argument compatibility wrapper for `SymMatchesDefAt`. -/
@[expose] def SymMatchesDef (s : ElfSymDef) (e : SymEntry) : Prop :=
  ∃ hasRodata : Bool, SymMatchesDefAt hasRodata s e

/-! ## 2. `ByteArray` Algebraic Lemmas -/

theorem ba_eq_iff_toList {a b : ByteArray} :
    a = b ↔ a.data.toList = b.data.toList := by
  cases a with | mk da =>
  cases b with | mk db =>
  simp only [ByteArray.mk.injEq]
  exact ⟨congrArg Array.toList, Array.ext'⟩

theorem ba_empty_toList : ByteArray.empty.data.toList = [] := rfl

theorem ba_empty_size : ByteArray.empty.size = 0 := rfl

theorem ba_size_eq_toList (a : ByteArray) : a.size = a.data.toList.length := by
  rw [ByteArray.size, Array.size_eq_length_toList]

theorem ba_push_toList (a : ByteArray) (x : UInt8) :
    (a.push x).data.toList = a.data.toList ++ [x] := by
  cases a; dsimp only [ByteArray.push]; exact Array.toList_push

theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

theorem ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  rw [ba_eq_iff_toList, ba_append_toList, ba_empty_toList, List.nil_append]

theorem ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  rw [ba_eq_iff_toList, ba_append_toList, ba_empty_toList, List.append_nil]

theorem ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

theorem ba_size_push (a : ByteArray) (x : UInt8) : (a.push x).size = a.size + 1 := by
  rw [ba_size_eq_toList, ba_size_eq_toList, ba_push_toList, List.length_append,
    List.length_singleton]

theorem ba_extract_toList (a : ByteArray) (s e : Nat) :
    (a.extract s e).data.toList = (a.data.toList.drop s).take (e - s) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem ba_getD_eq_toList (a : ByteArray) (i : Nat) (d : UInt8) :
    a.data.getD i d = a.data.toList.getD i d := by
  rw [Array.getD, List.getD_eq_getElem?_getD]
  by_cases h : i < a.data.size
  · have h' : i < a.data.toList.length := by rwa [Array.length_toList]
    simp only [h, ↓reduceDIte, List.getElem?_eq_getElem h', Option.getD_some]
    rfl
  · have h' : ¬ i < a.data.toList.length := by rwa [Array.length_toList]
    simp only [h, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt h'), Option.getD_none]

theorem ba_extract_append_left {a b : ByteArray} {s e : Nat} (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  by_cases hse : s ≤ e
  · rw [List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · have hz : e - s = 0 := by omega
    simp [hz]

theorem ba_extract_append_right {a b : ByteArray} {s e : Nat} (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← hsz]
  have hsub : e - a.size - (s - a.size) = e - s := by omega
  rw [hsub]

theorem ba_extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_size_eq_toList, List.drop_zero, Nat.sub_zero,
    List.take_length]

theorem ba_extract_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have h1 : a.size + b.size ≤ (a ++ b).size := by rw [ba_size_append]; omega
  rw [ba_extract_append_left h1, ba_extract_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  exact ba_extract_self b

theorem ba_extract_sub {a : ByteArray} {s1 e1 s2 e2 : Nat}
    (hle : s1 + e2 ≤ e1) :
    (a.extract s1 e1).extract s2 e2 = a.extract (s1 + s2) (s1 + e2) := by
  rw [ba_eq_iff_toList, ba_extract_toList, ba_extract_toList, ba_extract_toList]
  rw [List.drop_take, List.drop_drop, List.take_take]
  have h1 : min (e2 - s2) (e1 - s1 - s2) = e2 - s2 := Nat.min_eq_left (by omega)
  have h2 : s1 + e2 - (s1 + s2) = e2 - s2 := by omega
  rw [h1, h2]

theorem ba_extract_of_eq_mid {bs pre mid post : ByteArray} {off : Nat}
    (hbs : bs = pre ++ (mid ++ post)) (hoff : pre.size = off) :
    bs.extract off (off + mid.size) = mid := by
  rw [hbs, ← ba_append_assoc, ← hoff]
  exact ba_extract_mid pre mid post

theorem ba_extract_entry_of_slice {bs sec enc : ByteArray} {secOff stride idx : Nat}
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

theorem readU8_append_left {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    readU8 (a ++ b) i = readU8 a i := by
  unfold readU8
  rw [ba_getD_eq_toList, ba_getD_eq_toList, ba_append_toList]
  rw [ba_size_eq_toList] at hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem readU8_append_right {a b : ByteArray} {i : Nat} (hi : a.size ≤ i) :
    readU8 (a ++ b) i = readU8 b (i - a.size) := by
  unfold readU8
  rw [ba_getD_eq_toList, ba_getD_eq_toList, ba_append_toList]
  have hsz := ba_size_eq_toList a
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), ← hsz]

theorem hasCStrAt_append {a b : ByteArray} {off : Nat} {s : String}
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

theorem pushU8_eq_append (buf : ByteArray) (v : UInt8) :
    pushU8 buf v = buf ++ pushU8 ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU8, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append]

theorem pushU16LE_eq_append (buf : ByteArray) (v : Nat) :
    pushU16LE buf v = buf ++ pushU16LE ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU16LE, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.append_assoc]

theorem pushU32LE_eq_append (buf : ByteArray) (v : Nat) :
    pushU32LE buf v = buf ++ pushU32LE ByteArray.empty v := by
  rw [ba_eq_iff_toList]
  simp only [pushU32LE, ba_append_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.append_assoc]

theorem pushU64LE_eq_append (buf : ByteArray) (v : UInt64) :
    pushU64LE buf v = buf ++ pushU64LE ByteArray.empty v := by
  unfold pushU64LE; dsimp only
  rw [pushU32LE_eq_append buf, pushU32LE_eq_append (buf ++ _),
    pushU32LE_eq_append (pushU32LE ByteArray.empty _), ba_append_assoc]

theorem pushI64LE_eq_append (buf : ByteArray) (v : Int64) :
    pushI64LE buf v = buf ++ pushI64LE ByteArray.empty v :=
  pushU64LE_eq_append buf v.toUInt64

theorem pushU8_size (buf : ByteArray) (v : UInt8) : (pushU8 buf v).size = buf.size + 1 := by
  simp only [pushU8, ba_size_push]

theorem pushU16LE_size (buf : ByteArray) (v : Nat) :
    (pushU16LE buf v).size = buf.size + 2 := by
  simp only [pushU16LE, ba_size_push]

theorem pushU32LE_size (buf : ByteArray) (v : Nat) :
    (pushU32LE buf v).size = buf.size + 4 := by
  simp only [pushU32LE, ba_size_push]

theorem pushU64LE_size (buf : ByteArray) (v : UInt64) :
    (pushU64LE buf v).size = buf.size + 8 := by
  simp only [pushU64LE, pushU32LE_size]

theorem pushI64LE_size (buf : ByteArray) (v : Int64) :
    (pushI64LE buf v).size = buf.size + 8 :=
  pushU64LE_size buf v.toUInt64

theorem pushSymEntry_eq_append (buf : ByteArray) (e : SymEntry) :
    pushSymEntry buf e = buf ++ pushSymEntry ByteArray.empty e := by
  unfold pushSymEntry; dsimp only
  rw [pushU32LE_eq_append buf, pushU8_eq_append (buf ++ _), pushU8_eq_append (_ ++ _),
    pushU16LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _)]
  rw [pushU8_eq_append (pushU32LE ByteArray.empty _), pushU8_eq_append (_ ++ _),
    pushU16LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _), pushU64LE_eq_append (_ ++ _)]
  simp only [ba_append_assoc]

theorem pushSymEntry_size (buf : ByteArray) (e : SymEntry) :
    (pushSymEntry buf e).size = buf.size + 24 := by
  simp only [pushSymEntry, pushU32LE_size, pushU8_size, pushU16LE_size, pushU64LE_size]

theorem pushShdr_eq_append (buf : ByteArray) (h : Shdr) :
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

theorem pushShdr_size (buf : ByteArray) (h : Shdr) :
    (pushShdr buf h).size = buf.size + 64 := by
  simp only [pushShdr, pushU32LE_size, pushU64LE_size]

theorem pushEhdr_size (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat) :
    (pushEhdr ByteArray.empty mach shoff shnum shstrndx).size = 64 := by
  unfold pushEhdr
  simp only [pushU16LE_size, pushU32LE_size, pushU64LE_size]
  have h16 : (Array.foldl ByteArray.push ByteArray.empty
      #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).size = 16 := rfl
  rw [h16]

theorem encodeRelaEntry_size (rOff rInfo : UInt64) (rAddend : Int64) :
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

theorem padToAlign_spec (align : Nat) (buf : ByteArray) :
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

theorem padTo8_spec (buf : ByteArray) :
    ∃ pad : ByteArray, pad.size < 8 ∧ padTo8 buf = buf ++ pad ∧ (padTo8 buf).size % 8 = 0 :=
  padToAlign_spec 8 buf

/-! ## 4. Little-Endian Decoder Round-Trip Lemmas -/

private theorem u8_ofNat_and_ff (v : Nat) : (UInt8.ofNat (v &&& 0xff)).toNat = v % 256 := by
  have h1 : v &&& 0xff = v % 256 := by
    change v &&& (2 ^ 8 - 1) = v % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod v 8
  rw [h1]
  exact UInt8.toNat_ofNat_of_lt (Nat.mod_lt v (by decide))

theorem readU16LE_pushU16LE (v : Nat) :
    readU16LE (pushU16LE ByteArray.empty v) 0 = v % 65536 := by
  unfold readU16LE readU8 pushU16LE
  simp only [ba_getD_eq_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, u8_ofNat_and_ff,
    Nat.shiftRight_eq_div_pow]
  omega

theorem readU32LE_pushU32LE (v : Nat) :
    readU32LE (pushU32LE ByteArray.empty v) 0 = v % 4294967296 := by
  unfold readU32LE readU8 pushU32LE
  simp only [ba_getD_eq_toList, ba_push_toList, ba_empty_toList, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, u8_ofNat_and_ff,
    Nat.shiftRight_eq_div_pow]
  omega

theorem readU16LE_append_left {a b : ByteArray} {off : Nat} (h : off + 2 ≤ a.size) :
    readU16LE (a ++ b) off = readU16LE a off := by
  unfold readU16LE
  rw [readU8_append_left (by omega), readU8_append_left (by omega)]

theorem readU32LE_append_left {a b : ByteArray} {off : Nat} (h : off + 4 ≤ a.size) :
    readU32LE (a ++ b) off = readU32LE a off := by
  unfold readU32LE
  rw [readU8_append_left (by omega), readU8_append_left (by omega),
    readU8_append_left (by omega), readU8_append_left (by omega)]

theorem readU64LE_append_left {a b : ByteArray} {off : Nat} (h : off + 8 ≤ a.size) :
    readU64LE (a ++ b) off = readU64LE a off := by
  unfold readU64LE
  rw [readU32LE_append_left (by omega), readU32LE_append_left (by omega)]

theorem readU16LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU16LE (a ++ b) off = readU16LE b (off - a.size) := by
  unfold readU16LE
  rw [readU8_append_right h, readU8_append_right (by omega), Nat.sub_add_comm h]

theorem readU32LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU32LE (a ++ b) off = readU32LE b (off - a.size) := by
  unfold readU32LE
  rw [readU8_append_right h, readU8_append_right (by omega), readU8_append_right (by omega),
    readU8_append_right (by omega)]
  have h1 : off + 1 - a.size = off - a.size + 1 := by omega
  have h2 : off + 2 - a.size = off - a.size + 2 := by omega
  have h3 : off + 3 - a.size = off - a.size + 3 := by omega
  rw [h1, h2, h3]

theorem readU64LE_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    readU64LE (a ++ b) off = readU64LE b (off - a.size) := by
  unfold readU64LE
  rw [readU32LE_append_right h, readU32LE_append_right (by omega)]
  have h4 : off + 4 - a.size = off - a.size + 4 := by omega
  rw [h4]

theorem readU8_append_mid {pre mid post : ByteArray} {i : Nat} (hi : i < mid.size) :
    readU8 (pre ++ mid ++ post) (pre.size + i) = readU8 mid i := by
  rw [readU8_append_left (a := pre ++ mid) (by rw [ba_size_append]; omega),
    readU8_append_right (a := pre) (by omega), Nat.add_sub_cancel_left]

theorem readU32LE_append_mid {pre mid post : ByteArray} (hsz : mid.size = 4) :
    readU32LE (pre ++ mid ++ post) pre.size = readU32LE mid 0 := by
  rw [readU32LE_append_left (by rw [ba_size_append]; omega),
    readU32LE_append_right (Nat.le_refl _), Nat.sub_self]

theorem readU64LE_pushU64LE (v : UInt64) :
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

/-! ## 5. `StrTab` Soundness -/

/-- Well-formedness of an ELF64 string table: starts with NUL and every interned key maps to its
exact NUL-terminated UTF-8 bytes. -/
@[expose] def StrTabWf (st : StrTab) : Prop :=
  0 < st.bytes.size ∧
  readU8 st.bytes 0 = 0 ∧
  ∀ s off, st.offsets.get? s = some off → HasCStrAt st.bytes off s

theorem strTab_empty_wf : StrTabWf StrTab.empty := by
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

theorem readU8_ne_zero_of_hasNulByte_false {s : String} (hnul : hasNulByte s = false)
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

theorem strTab_intern_sound (st : StrTab) (s : String) (hwf : StrTabWf st)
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

end LeanQbe.T.AsmV2.Elf64Sound
