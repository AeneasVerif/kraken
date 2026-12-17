module

public import LeanQbe.T.Asm.CodeBlob
public import Std.Data.HashMap.Basic

/-!
# Shared ELF64 Relocatable Object (`ET_REL`) Serializer

Target-neutral ELF64 object emitter shared across AArch64 and x86-64 backends.
Emits a standard little-endian `ET_REL` object with `.text`, optional `.rodata`,
`.note.GNU-stack`, `.rela.text`, `.symtab` (strictly `STB_LOCAL` before `STB_GLOBAL`
with `sh_info` equal to the first global symbol index), `.strtab`, and `.shstrtab`.
Supports AArch64 mapping symbols (`$x`, `$d`), `R_AARCH64_CALL26`, `R_AARCH64_JUMP26`,
`R_AARCH64_ADR_PREL_LO21`, `R_AARCH64_ADR_PREL_PG_HI21`, `R_AARCH64_ADD_ABS_LO12_NC`,
`R_X86_64_PLT32`, and `R_X86_64_PC32`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Asm

/-- Target ELF64 machine architecture. -/
inductive ElfMach where
  | aarch64
  | x86_64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- ELF64 relocation kind supported in `.rela.text` and `.rela.data.rel.ro`. -/
inductive RelocKind where
  | aarch64Call26
  | aarch64Jump26
  | aarch64AdrPrelLo21
  | aarch64AdrPrelPgHi21
  | aarch64AddAbsLo12Nc
  | x86_64Plt32
  | x86_64Pc32
  | x86_64Abs64
  | aarch64Abs64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True iff `k` is a 64-bit absolute pointer relocation (`R_X86_64_64` / `R_AARCH64_ABS64`),
valid only in `.rela.data.rel.ro` (8-byte slots) and rejected in `.rela.text`. -/
def RelocKind.isAbs64 : RelocKind → Bool
  | .x86_64Abs64 | .aarch64Abs64 => true
  | _ => false

/-- Single `.rela.text` relocation entry. -/
structure ElfReloc where
  offset : Nat
  sym : String
  kind : RelocKind
  addend : Int64
  deriving Repr, BEq, Inhabited

/-- Symbol definition (or extern declaration when `isDefined = false`).
`isFunc` emits `STT_FUNC` (`st_info` type `2`) with `st_size := size`;
`inRodata` emits `STT_OBJECT` (`st_info` type `1`, `st_shndx := 2`, `.rodata` offset `textOff`);
`inDataRelRo` emits `STT_OBJECT` (`st_info` type `1`, `.data.rel.ro` section index);
`isHidden` emits `STV_HIDDEN` (`st_other := 2`). -/
structure ElfSymDef where
  name : String
  textOff : Nat
  isGlobal : Bool
  isDefined : Bool
  size : Nat := 0
  isFunc : Bool := false
  isHidden : Bool := false
  inRodata : Bool := false
  inDataRelRo : Bool := false
  deriving Repr, BEq, Inhabited

/-- Mapping symbol (`$x` or `$d`) at a byte offset in `.text`. -/
structure ElfMapSym where
  name : String
  textOff : Nat
  deriving Repr, BEq, Inhabited

/-- Complete inputs for serializing an ELF64 `ET_REL` object file. -/
structure Elf64Input where
  mach : ElfMach
  text : ByteArray
  textAlign : Nat := 8
  rodata : ByteArray := ByteArray.empty
  rodataAlign : Nat := 8
  dataRelRo : ByteArray := ByteArray.empty
  dataRelRoAlign : Nat := 8
  dataRelRoRelocs : List ElfReloc := []
  syms : List ElfSymDef
  mapSyms : List ElfMapSym := []
  relocs : List ElfReloc := []
  emitTextSectionSym : Bool := true
  deriving Inhabited

def pushU8 (buf : ByteArray) (v : UInt8) : ByteArray :=
  buf.push v

def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf
    |>.push (UInt8.ofNat (v &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 8) &&& 0xff))

def pushU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf
    |>.push (UInt8.ofNat (v &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 8) &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 16) &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 24) &&& 0xff))

def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  let n := v.toNat
  (pushU32LE buf (n &&& 0xffffffff)) |> fun b => pushU32LE b (n >>> 32)

def pushI64LE (buf : ByteArray) (v : Int64) : ByteArray :=
  pushU64LE buf v.toUInt64

/-- True iff `n` is a positive power of two. -/
def isPow2Nat (n : Nat) : Bool :=
  0 < n && (n &&& (n - 1)) == 0

/-- Pad `buf` with trailing `0` bytes up to the next multiple of `max 1 align`. -/
def padToAlign (align : Nat) (buf : ByteArray) : ByteArray :=
  let a := max 1 align
  let rem := buf.size % a
  if rem == 0 then buf
  else
    let pad := a - rem
    Id.run do
      let mut out := buf
      for _ in [0:pad] do
        out := out.push 0
      return out

def padTo8 (buf : ByteArray) : ByteArray :=
  padToAlign 8 buf

structure StrTab where
  bytes : ByteArray
  offsets : Std.HashMap String Nat

def StrTab.empty : StrTab :=
  { bytes := ByteArray.empty.push 0, offsets := ({} : Std.HashMap String Nat).insert "" 0 }

def StrTab.intern (st : StrTab) (s : String) : Nat × StrTab :=
  match st.offsets.get? s with
  | some off => (off, st)
  | none =>
    let off := st.bytes.size
    let utf8 := s.toUTF8
    let bytes := (st.bytes ++ utf8).push 0
    (off, { bytes, offsets := st.offsets.insert s off })

/-- True iff `s` contains an embedded NUL (`0x00`) UTF-8 byte. -/
def hasNulByte (s : String) : Bool :=
  s.toUTF8.data.toList.contains 0

/-- Intern `s` into `st` after rejecting embedded NUL (`0x00`) bytes. -/
def StrTab.internChecked (st : StrTab) (s : String) : Except String (Nat × StrTab) :=
  if hasNulByte s then
    .error "Elf64: NUL byte in string table entry"
  else
    .ok (st.intern s)

def elfMachineCode : ElfMach → Nat
  | .aarch64 => 183
  | .x86_64 => 62

def relocTypeCode : RelocKind → Nat
  | .aarch64Call26 => 283
  | .aarch64Jump26 => 282
  | .aarch64AdrPrelLo21 => 274
  | .aarch64AdrPrelPgHi21 => 275
  | .aarch64AddAbsLo12Nc => 277
  | .x86_64Plt32 => 4
  | .x86_64Pc32 => 2
  | .x86_64Abs64 => 1
  | .aarch64Abs64 => 257

structure SymEntry where
  stName : Nat
  stInfo : UInt8
  stOther : UInt8
  stShndx : Nat
  stValue : UInt64
  stSize : UInt64

def pushSymEntry (buf : ByteArray) (e : SymEntry) : ByteArray :=
  buf
    |> (pushU32LE · e.stName)
    |> (pushU8 · e.stInfo)
    |> (pushU8 · e.stOther)
    |> (pushU16LE · e.stShndx)
    |> (pushU64LE · e.stValue)
    |> (pushU64LE · e.stSize)

structure Shdr where
  shName : Nat
  shType : Nat
  shFlags : UInt64
  shAddr : UInt64
  shOffset : UInt64
  shSize : UInt64
  shLink : Nat
  shInfo : Nat
  shAddrAlign : UInt64
  shEntSize : UInt64

def pushShdr (buf : ByteArray) (h : Shdr) : ByteArray :=
  buf
    |> (pushU32LE · h.shName)
    |> (pushU32LE · h.shType)
    |> (pushU64LE · h.shFlags)
    |> (pushU64LE · h.shAddr)
    |> (pushU64LE · h.shOffset)
    |> (pushU64LE · h.shSize)
    |> (pushU32LE · h.shLink)
    |> (pushU32LE · h.shInfo)
    |> (pushU64LE · h.shAddrAlign)
    |> (pushU64LE · h.shEntSize)

def pushEhdr (buf : ByteArray) (mach : ElfMach) (shoff : UInt64)
    (shnum shstrndx : Nat) : ByteArray :=
  let ident : Array UInt8 :=
    #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let b := ident.foldl ByteArray.push buf
  b
    |> (pushU16LE · 1)                   -- e_type = ET_REL
    |> (pushU16LE · (elfMachineCode mach))
    |> (pushU32LE · 1)                   -- e_version = EV_CURRENT
    |> (pushU64LE · 0)                   -- e_entry
    |> (pushU64LE · 0)                   -- e_phoff
    |> (pushU64LE · shoff)               -- e_shoff
    |> (pushU32LE · 0)                   -- e_flags
    |> (pushU16LE · 64)                  -- e_ehsize
    |> (pushU16LE · 0)                   -- e_phentsize
    |> (pushU16LE · 0)                   -- e_phnum
    |> (pushU16LE · 64)                  -- e_shentsize
    |> (pushU16LE · shnum)               -- e_shnum
    |> (pushU16LE · shstrndx)            -- e_shstrndx

def validateRelocMach (mach : ElfMach) (k : RelocKind) : Except String Unit :=
  match mach, k with
  | .aarch64, .aarch64Call26 => .ok ()
  | .aarch64, .aarch64Jump26 => .ok ()
  | .aarch64, .aarch64AdrPrelLo21 => .ok ()
  | .aarch64, .aarch64AdrPrelPgHi21 => .ok ()
  | .aarch64, .aarch64AddAbsLo12Nc => .ok ()
  | .aarch64, .aarch64Abs64 => .ok ()
  | .x86_64, .x86_64Plt32 => .ok ()
  | .x86_64, .x86_64Pc32 => .ok ()
  | .x86_64, .x86_64Abs64 => .ok ()
  | _, _ => .error "Elf64: relocation kind does not match target machine"

/-- Section index of `.data.rel.ro` (`7` without `.rodata`, `8` with `.rodata`). -/
def dataRelRoShndx (hasRodata : Bool) : Nat :=
  if hasRodata then 8 else 7

/-- ELF64 symbol type nibble (`STT_FUNC = 2`, `STT_OBJECT = 1`, `STT_NOTYPE = 0`). -/
def symDefType (s : ElfSymDef) : UInt8 :=
  if !s.isDefined then 0
  else if s.isFunc then 2
  else if s.inRodata || s.inDataRelRo then 1
  else 0

/-- ELF64 section index for `ElfSymDef` (`SHN_UNDEF = 0`, `.text = 1`, `.rodata = 2`,
`.data.rel.ro = dataRelRoShndx hasRodata`). -/
def symDefShndxAt (hasRodata : Bool) (s : ElfSymDef) : Nat :=
  if !s.isDefined then 0
  else if s.inRodata then 2
  else if s.inDataRelRo then dataRelRoShndx hasRodata
  else 1

/-- Legacy 1-argument `symDefShndx` (exact match for `.text`/`.rodata`/`SHN_UNDEF` symbols). -/
def symDefShndx (s : ElfSymDef) : Nat :=
  symDefShndxAt false s

/-- Validate a single `ElfSymDef` against `.text`, `.rodata`, and `.data.rel.ro` bounds. -/
def validateSymDef (hasRodata hasDataRelRo : Bool)
    (textSize rodataSize dataRelRoSize : Nat) (s : ElfSymDef) :
    Except String Unit :=
  if s.name.isEmpty then
    .error "Elf64: empty symbol name"
  else if s.inRodata && s.inDataRelRo then
    .error s!"Elf64: symbol '{s.name}' cannot be in both .rodata and .data.rel.ro"
  else if s.inRodata && !hasRodata then
    .error s!"Elf64: .rodata symbol '{s.name}' requires non-empty .rodata"
  else if s.inRodata && !s.isDefined then
    .error s!"Elf64: undefined symbol '{s.name}' cannot be in .rodata"
  else if s.inRodata && s.isFunc then
    .error s!"Elf64: symbol '{s.name}' cannot be both isFunc and inRodata"
  else if s.inRodata && s.textOff + s.size > rodataSize then
    .error s!"Elf64: .rodata symbol '{s.name}' exceeds .rodata size {rodataSize}"
  else if s.inDataRelRo && !hasDataRelRo then
    .error s!"Elf64: .data.rel.ro symbol '{s.name}' requires non-empty .data.rel.ro"
  else if s.inDataRelRo && !s.isDefined then
    .error s!"Elf64: undefined symbol '{s.name}' cannot be in .data.rel.ro"
  else if s.inDataRelRo && s.isFunc then
    .error s!"Elf64: symbol '{s.name}' cannot be both isFunc and inDataRelRo"
  else if s.inDataRelRo && s.textOff + s.size > dataRelRoSize then
    .error s!"Elf64: .data.rel.ro symbol '{s.name}' exceeds .data.rel.ro size {dataRelRoSize}"
  else if s.isDefined && !s.inRodata && !s.inDataRelRo && s.textOff + s.size > textSize then
    .error s!"Elf64: .text symbol '{s.name}' exceeds .text size {textSize}"
  else
    .ok ()

/-- Build `.symtab` (local entries first, then global entries), `.strtab`, and `symIdxMap`. -/
def buildSymTab (inp : Elf64Input) :
    Except String (Array SymEntry × Nat × StrTab × Std.HashMap String Nat) := do
  if inp.syms.any (fun s => hasNulByte s.name) then
    throw "Elf64: NUL byte in symbol name"
  if inp.relocs.any (fun r => hasNulByte r.sym) then
    throw "Elf64: NUL byte in relocation symbol"
  if inp.dataRelRoRelocs.any (fun r => hasNulByte r.sym) then
    throw "Elf64: NUL byte in .data.rel.ro relocation symbol"
  if inp.mapSyms.any (fun ms =>
      ms.name.isEmpty || hasNulByte ms.name || ms.textOff > inp.text.size) then
    throw "Elf64: invalid mapping symbol"
  let hasRodata := !inp.rodata.isEmpty
  let hasDataRelRo := !inp.dataRelRo.isEmpty
  let mut seenNames : Std.HashMap String Bool := {}
  let mut localSyms : List ElfSymDef := []
  let mut globalSyms : List ElfSymDef := []
  for s in inp.syms do
    validateSymDef hasRodata hasDataRelRo inp.text.size inp.rodata.size inp.dataRelRo.size s
    if seenNames.contains s.name then
      throw s!"Elf64: duplicate symbol '{s.name}'"
    else
      seenNames := seenNames.insert s.name true
      if s.isDefined && !s.isGlobal then
        localSyms := localSyms ++ [s]
      else
        globalSyms := globalSyms ++ [s]
  -- Append any `.rela.text` relocation targets not yet declared in `inp.syms` as undefined globals.
  for r in inp.relocs do
    validateRelocMach inp.mach r.kind
    if r.kind.isAbs64 then
      throw "Elf64: 64-bit absolute relocation not permitted in .rela.text"
    if r.sym.isEmpty then
      throw "Elf64: empty relocation symbol"
    if !seenNames.contains r.sym then
      seenNames := seenNames.insert r.sym true
      globalSyms := globalSyms ++
        [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]
  -- Append any `.rela.data.rel.ro` targets not yet declared in `inp.syms` as undefined globals.
  for r in inp.dataRelRoRelocs do
    validateRelocMach inp.mach r.kind
    if !r.kind.isAbs64 then
      throw "Elf64: non-ABS64 relocation not permitted in .rela.data.rel.ro"
    if r.sym.isEmpty then
      throw "Elf64: empty .data.rel.ro relocation symbol"
    if !seenNames.contains r.sym then
      seenNames := seenNames.insert r.sym true
      globalSyms := globalSyms ++
        [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]

  let mut strtab := StrTab.empty
  let mut entries : Array SymEntry := #[{
    stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0
  }]
  let mut idxMap : Std.HashMap String Nat := {}

  if inp.emitTextSectionSym then
    entries := entries.push {
      stName := 0, stInfo := 3, stOther := 0, stShndx := 1, stValue := 0, stSize := 0
    }

  for ms in inp.mapSyms do
    let (off, st') := strtab.intern ms.name
    strtab := st'
    entries := entries.push {
      stName := off, stInfo := 0, stOther := 0, stShndx := 1,
      stValue := UInt64.ofNat ms.textOff, stSize := 0
    }

  for s in localSyms do
    let (off, st') := strtab.intern s.name
    strtab := st'
    let idx := entries.size
    let stype : UInt8 := symDefType s
    let stOther : UInt8 := if s.isHidden then 2 else 0
    entries := entries.push {
      stName := off, stInfo := stype, stOther, stShndx := symDefShndxAt hasRodata s,
      stValue := UInt64.ofNat s.textOff, stSize := UInt64.ofNat s.size
    }
    idxMap := idxMap.insert s.name idx

  let shInfo := entries.size

  for s in globalSyms do
    let (off, st') := strtab.intern s.name
    strtab := st'
    let idx := entries.size
    let stype : UInt8 := symDefType s
    let stInfo : UInt8 := ((1 : UInt8) <<< 4) ||| stype
    let stOther : UInt8 := if s.isHidden && s.isDefined then 2 else 0
    let shndx := symDefShndxAt hasRodata s
    let val := if s.isDefined then UInt64.ofNat s.textOff else 0
    let sz := if s.isDefined then UInt64.ofNat s.size else 0
    entries := entries.push {
      stName := off, stInfo, stOther, stShndx := shndx, stValue := val, stSize := sz
    }
    idxMap := idxMap.insert s.name idx

  if entries.size ≥ 4294967296 || strtab.bytes.size ≥ 4294967296 then
    throw "Elf64: .symtab or .strtab exceeds 32-bit ELF index space"
  pure (entries, shInfo, strtab, idxMap)

/-- Validate `.text` section alignment: must be a positive power of two `≤ 64` so the fixed
64-byte ELF64 header (`sh_offset = 64`) satisfies `sh_offset % sh_addralign = 0`. -/
def validateTextAlign (textAlign : Nat) : Except String Unit :=
  if !isPow2Nat textAlign || textAlign > 64 then
    .error s!"Elf64: invalid .text alignment {textAlign} (must be power of 2 in 1..64)"
  else
    .ok ()

/-- Validate `.rodata` section alignment when `.rodata` is non-empty. -/
def validateRodataAlign (hasRodata : Bool) (rodataAlign : Nat) : Except String Unit :=
  if hasRodata && !isPow2Nat rodataAlign then
    .error s!"Elf64: invalid .rodata alignment {rodataAlign}"
  else
    .ok ()

/-- Validate `.data.rel.ro` section alignment when `.data.rel.ro` is non-empty. -/
def validateDataRelRoAlign (hasDataRelRo : Bool) (dataRelRoAlign : Nat) : Except String Unit :=
  if hasDataRelRo && !isPow2Nat dataRelRoAlign then
    .error s!"Elf64: invalid .data.rel.ro alignment {dataRelRoAlign}"
  else
    .ok ()

/-- Serialize an `Elf64Input` into a valid little-endian ELF64 `ET_REL` byte array.
When `inp.dataRelRo` and `inp.dataRelRoRelocs` are empty, emitted bytes are bit-for-bit identical
to the base `.text`/`.rodata` layout; when non-empty, `.data.rel.ro` (and optional
`.rela.data.rel.ro`) are appended after `.shstrtab` so all base section indices remain fixed. -/
def serializeElf64 (inp : Elf64Input) : Except String ByteArray := do
  validateTextAlign inp.textAlign
  let hasRodata := !inp.rodata.isEmpty
  let hasDataRelRo := !inp.dataRelRo.isEmpty
  let hasRelaDataRelRo := !inp.dataRelRoRelocs.isEmpty
  if hasRelaDataRelRo && !hasDataRelRo then
    throw "Elf64: .rela.data.rel.ro requires non-empty .data.rel.ro"
  validateRodataAlign hasRodata inp.rodataAlign
  validateDataRelRoAlign hasDataRelRo inp.dataRelRoAlign
  let effRodataAlign := max 8 inp.rodataAlign
  let effDataRelRoAlign := max 8 inp.dataRelRoAlign
  let (symEntries, symShInfo, strtab, idxMap) ← buildSymTab inp
  let mut relaBytes := ByteArray.empty
  for r in inp.relocs do
    if r.offset + 4 > inp.text.size then
      throw s!"Elf64: reloc slot [{r.offset}, {r.offset + 4}) exceeds .text size {inp.text.size}"
    let some symIdx := idxMap.get? r.sym
      | throw s!"Elf64: missing symbol index for '{r.sym}'"
    let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
    relaBytes := relaBytes
      |> (pushU64LE · (UInt64.ofNat r.offset))
      |> (pushU64LE · rInfo)
      |> (pushI64LE · r.addend)

  let mut relaRelRoBytes := ByteArray.empty
  for r in inp.dataRelRoRelocs do
    if r.offset + 8 > inp.dataRelRo.size then
      throw s!"Elf64: relro reloc slot [{r.offset}, {r.offset + 8}) exceeds .data.rel.ro size"
    let some symIdx := idxMap.get? r.sym
      | throw s!"Elf64: missing symbol index for '{r.sym}'"
    let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
    relaRelRoBytes := relaRelRoBytes
      |> (pushU64LE · (UInt64.ofNat r.offset))
      |> (pushU64LE · rInfo)
      |> (pushI64LE · r.addend)

  let mut symBytes := ByteArray.empty
  for e in symEntries do
    symBytes := pushSymEntry symBytes e

  let noteIdx := if hasRodata then 3 else 2
  let symtabIdx := noteIdx + 2
  let strtabIdx := noteIdx + 3
  let shstrtabIdx := noteIdx + 4
  let dataRelRoIdx := noteIdx + 5
  let shnum :=
    noteIdx + 5 + (if hasDataRelRo then 1 else 0) + (if hasRelaDataRelRo then 1 else 0)

  let secNames : List String :=
    [".text", ".rodata", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab",
     ".data.rel.ro", ".rela.data.rel.ro"]
  if secNames.any hasNulByte then
    throw "Elf64: NUL byte in section name"
  let mut shstr := StrTab.empty
  let (nmText, shstr1) := shstr.intern ".text"
  let (nmRodata, shstr2) := if hasRodata then shstr1.intern ".rodata" else (0, shstr1)
  let (nmNote, shstr3) := shstr2.intern ".note.GNU-stack"
  let (nmRela, shstr4) := shstr3.intern ".rela.text"
  let (nmSym, shstr5) := shstr4.intern ".symtab"
  let (nmStr, shstr6) := shstr5.intern ".strtab"
  let (nmShstr, shstr7) := shstr6.intern ".shstrtab"
  let (nmDataRelRo, shstr8) := if hasDataRelRo then shstr7.intern ".data.rel.ro" else (0, shstr7)
  let (nmRelaRelRo, shstr9) :=
    if hasRelaDataRelRo then shstr8.intern ".rela.data.rel.ro" else (0, shstr8)
  shstr := shstr9

  let mut body := ByteArray.empty
  for _ in [0:64] do body := body.push 0 -- placeholder for Elf64_Ehdr

  let textOff := body.size
  body := body ++ inp.text

  let mut rodataOff := 0
  if hasRodata then
    body := padToAlign effRodataAlign body
    rodataOff := body.size
    body := body ++ inp.rodata

  let noteOff := body.size

  body := padTo8 body
  let relaOff := body.size
  body := body ++ relaBytes

  body := padTo8 body
  let symOff := body.size
  body := body ++ symBytes

  let strOff := body.size
  body := body ++ strtab.bytes

  let shstrOff := body.size
  body := body ++ shstr.bytes

  let mut dataRelRoOff := 0
  if hasDataRelRo then
    body := padToAlign effDataRelRoAlign body
    dataRelRoOff := body.size
    body := body ++ inp.dataRelRo

  let mut relaRelRoOff := 0
  if hasRelaDataRelRo then
    body := padTo8 body
    relaRelRoOff := body.size
    body := body ++ relaRelRoBytes

  body := padTo8 body
  let shoff := body.size

  let mut shdrs : Array Shdr := #[
    { shName := 0, shType := 0, shFlags := 0, shAddr := 0, shOffset := 0, shSize := 0,
      shLink := 0, shInfo := 0, shAddrAlign := 0, shEntSize := 0 },
    { shName := nmText, shType := 1, shFlags := 6, shAddr := 0,
      shOffset := UInt64.ofNat textOff, shSize := UInt64.ofNat inp.text.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
      shEntSize := 0 }
  ]
  if hasRodata then
    shdrs := shdrs.push {
      shName := nmRodata, shType := 1, shFlags := 2, shAddr := 0,
      shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat effRodataAlign, shEntSize := 0
    }
  shdrs := shdrs.push {
    shName := nmNote, shType := 1, shFlags := 0, shAddr := 0,
    shOffset := UInt64.ofNat noteOff, shSize := 0,
    shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
  }
  shdrs := shdrs.push {
    shName := nmRela, shType := 4, shFlags := 0x40, shAddr := 0,
    shOffset := UInt64.ofNat relaOff, shSize := UInt64.ofNat relaBytes.size,
    shLink := symtabIdx, shInfo := 1, shAddrAlign := 8, shEntSize := 24
  }
  shdrs := shdrs.push {
    shName := nmSym, shType := 2, shFlags := 0, shAddr := 0,
    shOffset := UInt64.ofNat symOff, shSize := UInt64.ofNat symBytes.size,
    shLink := strtabIdx, shInfo := symShInfo, shAddrAlign := 8, shEntSize := 24
  }
  shdrs := shdrs.push {
    shName := nmStr, shType := 3, shFlags := 0, shAddr := 0,
    shOffset := UInt64.ofNat strOff, shSize := UInt64.ofNat strtab.bytes.size,
    shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
  }
  shdrs := shdrs.push {
    shName := nmShstr, shType := 3, shFlags := 0, shAddr := 0,
    shOffset := UInt64.ofNat shstrOff, shSize := UInt64.ofNat shstr.bytes.size,
    shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
  }
  if hasDataRelRo then
    shdrs := shdrs.push {
      shName := nmDataRelRo, shType := 1, shFlags := 3, shAddr := 0,
      shOffset := UInt64.ofNat dataRelRoOff, shSize := UInt64.ofNat inp.dataRelRo.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat effDataRelRoAlign, shEntSize := 0
    }
  if hasRelaDataRelRo then
    shdrs := shdrs.push {
      shName := nmRelaRelRo, shType := 4, shFlags := 0x40, shAddr := 0,
      shOffset := UInt64.ofNat relaRelRoOff, shSize := UInt64.ofNat relaRelRoBytes.size,
      shLink := symtabIdx, shInfo := dataRelRoIdx, shAddrAlign := 8, shEntSize := 24
    }

  for sh in shdrs do
    body := pushShdr body sh

  let hdr := pushEhdr ByteArray.empty inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
  let finalBytes := hdr ++ body.extract 64 body.size
  pure finalBytes

/-- Map a `CodeBlob` target tag to `ElfMach`. -/
def Arch.toElfMach : Arch → ElfMach
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Wrap a relocation-free `CodeBlob` in a single-symbol ELF64 `ET_REL` `.o` image
exporting `symName` (`STT_FUNC`, `STB_GLOBAL`) at `.text` offset `0`. -/
def serializeCodeBlobElf64 (blob : CodeBlob) (symName : String)
    (textAlign : Nat := 16) : Except String ByteArray := do
  if symName.isEmpty then
    throw "Elf64: empty symbol name"
  if hasNulByte symName then
    throw "Elf64: NUL byte in symbol name"
  let mapSyms := if blob.arch == .aarch64 then [{ name := "$x", textOff := 0 }] else []
  serializeElf64
    { mach := blob.arch.toElfMach
      text := blob.bytes
      textAlign := textAlign
      syms :=
        [ { name := symName
            textOff := 0
            isGlobal := true
            isDefined := true
            size := blob.bytes.size
            isFunc := true } ]
      mapSyms
      emitTextSectionSym := true }

end LeanQbe.T.Asm
