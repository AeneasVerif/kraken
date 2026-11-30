module

public import LeanQbe.T.Asm.Elf64

/-!
# Pure Total ELF64 Relocatable Object (`ET_REL`) Reader

Target-neutral, zero-FFI reader for little-endian ELF64 `ET_REL` `.o` files emitted by
`LeanQbe.T.Asm.Elf64`. Parses:
- the 64-byte ELF64 header (`EM_X86_64` / `EM_AARCH64`, `ET_REL`, `ELFCLASS64`, `ELFDATA2LSB`),
- the section header table (`SHT_PROGBITS` `.text` / optional `.rodata`, `SHT_SYMTAB`,
  `SHT_STRTAB`, and `SHT_RELA` / `SHT_REL` sections targeting `.text`),
- `.text` bytes, defined `.text` symbols (local & global, with offsets, sizes, and `STT_FUNC`
  flags), AArch64 `$x`/`$d` mapping symbols, undefined (`SHN_UNDEF`) symbols, and exact `.text`
  relocation count.

Includes constructive `<= std3` soundness and header roundtrip theorems (`readEhdr_mkEhdr`,
`readEhdr_spec`, `readShdrs_spec`, `readObj_spec`, `readText_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Asm

/-! ## 1. Total Little-Endian Byte Readers -/

/-- Total byte lookup returning `0` when `i ≥ bs.size`. -/
@[expose] public def byteAt (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then (bs[i]'h).toNat else 0

/-- Read a 16-bit unsigned little-endian integer at byte offset `off`. -/
@[expose] public def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  byteAt bs off + 256 * byteAt bs (off + 1)

/-- Read a 32-bit unsigned little-endian integer at byte offset `off`. -/
@[expose] public def readU32LE (bs : ByteArray) (off : Nat) : Nat :=
  readU16LE bs off + 65536 * readU16LE bs (off + 2)

/-- Read a 64-bit unsigned little-endian integer at byte offset `off`. -/
@[expose] public def readU64LE (bs : ByteArray) (off : Nat) : Nat :=
  readU32LE bs off + 4294967296 * readU32LE bs (off + 4)

/-! ## 2. Parsed ELF64 Structures -/

/-- Validated ELF64 `ET_REL` file header fields. -/
public structure Elf64Ehdr where
  mach : ElfMach
  shoff : Nat
  shnum : Nat
  shstrndx : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parsed ELF64 section header entry (`Elf64_Shdr`). -/
public structure Elf64Shdr where
  shName : Nat
  shType : Nat
  shFlags : Nat
  shAddr : Nat
  shOffset : Nat
  shSize : Nat
  shLink : Nat
  shInfo : Nat
  shAddrAlign : Nat
  shEntSize : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Defined `.text` symbol parsed from `.symtab` + `.strtab`. -/
public structure ParsedElfSym where
  name : String
  textOff : Nat
  size : Nat
  isGlobal : Bool
  isFunc : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete parsed representation of a relocatable ELF64 `.o` object. -/
public structure ParsedElfObj where
  mach : ElfMach
  text : ByteArray
  textAlign : Nat
  rodata : ByteArray
  syms : List ParsedElfSym
  mapSyms : List ElfMapSym
  undefSyms : List String
  relocCount : Nat
  deriving BEq, Inhabited

/-! ## 3. Header, Section, String Table, Relocation, & Symbol Parsers -/

/-- Parse ELF64 `e_machine` field (`EM_X86_64 = 62`, `EM_AARCH64 = 183`). -/
@[expose] public def parseElfMach (m : Nat) : Except String ElfMach :=
  if m == 62 then .ok .x86_64
  else if m == 183 then .ok .aarch64
  else .error s!"Elf64Read: unsupported e_machine {m} (expected 62 or 183)"

/-- Parse and validate the 64-byte ELF64 `ET_REL` header (`EM_X86_64` or `EM_AARCH64`). -/
@[expose] public def readEhdr (bytes : ByteArray) : Except String Elf64Ehdr :=
  if bytes.size < 64 then
    .error s!"Elf64Read: object too small ({bytes.size} < 64 bytes)"
  else if byteAt bytes 0 != 0x7f || byteAt bytes 1 != 0x45 ||
      byteAt bytes 2 != 0x4c || byteAt bytes 3 != 0x46 then
    .error "Elf64Read: invalid ELF magic"
  else if byteAt bytes 4 != 2 then
    .error s!"Elf64Read: expected ELFCLASS64 (2), got {byteAt bytes 4}"
  else if byteAt bytes 5 != 1 then
    .error s!"Elf64Read: expected ELFDATA2LSB (1), got {byteAt bytes 5}"
  else if byteAt bytes 6 != 1 then
    .error s!"Elf64Read: expected EV_CURRENT ident (1), got {byteAt bytes 6}"
  else if readU16LE bytes 16 != 1 then
    .error s!"Elf64Read: expected ET_REL (1), got {readU16LE bytes 16}"
  else
    match parseElfMach (readU16LE bytes 18) with
    | .error e => .error e
    | .ok mach =>
      if readU32LE bytes 20 != 1 then
        .error "Elf64Read: expected e_version = EV_CURRENT (1)"
      else if readU16LE bytes 52 != 64 then
        .error s!"Elf64Read: unexpected e_ehsize {readU16LE bytes 52} (expected 64)"
      else if readU16LE bytes 58 != 64 then
        .error s!"Elf64Read: unexpected e_shentsize {readU16LE bytes 58} (expected 64)"
      else
        let shoff := readU64LE bytes 40
        let shnum := readU16LE bytes 60
        let shstrndx := readU16LE bytes 62
        if shnum == 0 then
          .error "Elf64Read: e_shnum = 0"
        else if shstrndx >= shnum then
          .error s!"Elf64Read: e_shstrndx ({shstrndx}) >= e_shnum ({shnum})"
        else if shoff + shnum * 64 > bytes.size then
          .error
            s!"Elf64Read: section header table [{shoff}..{shoff + shnum * 64}) exceeds {bytes.size}"
        else
          .ok { mach, shoff, shnum, shstrndx }

/-- Parse one 64-byte `Elf64_Shdr` at byte offset `off`. -/
@[expose] public def readShdrAt (bytes : ByteArray) (off : Nat) : Elf64Shdr :=
  { shName := readU32LE bytes off
    shType := readU32LE bytes (off + 4)
    shFlags := readU64LE bytes (off + 8)
    shAddr := readU64LE bytes (off + 16)
    shOffset := readU64LE bytes (off + 24)
    shSize := readU64LE bytes (off + 32)
    shLink := readU32LE bytes (off + 40)
    shInfo := readU32LE bytes (off + 44)
    shAddrAlign := readU64LE bytes (off + 48)
    shEntSize := readU64LE bytes (off + 56) }

/-- Tail-recursive section header table parser (`count` remaining entries starting at `idx`). -/
@[expose] public def readShdrsAux (bytes : ByteArray) (shoff idx : Nat)
    (acc : Array Elf64Shdr) : Nat → Array Elf64Shdr
  | 0 => acc
  | k + 1 =>
    let sh := readShdrAt bytes (shoff + idx * 64)
    readShdrsAux bytes shoff (idx + 1) (acc.push sh) k

/-- Parse and validate the full section header table described by `ehdr`. -/
@[expose] public def readShdrs (bytes : ByteArray) (ehdr : Elf64Ehdr) :
    Except String (Array Elf64Shdr) :=
  if ehdr.shnum == 0 then
    .error "Elf64Read: empty section header table"
  else if ehdr.shoff + ehdr.shnum * 64 > bytes.size then
    .error "Elf64Read: section header table out of bounds"
  else
    let shdrs := readShdrsAux bytes ehdr.shoff 0 (Array.mkEmpty ehdr.shnum) ehdr.shnum
    if h : 0 < shdrs.size then
      if shdrs[0].shType != 0 then
        .error s!"Elf64Read: section 0 is not SHT_NULL (sh_type={shdrs[0].shType})"
      else
        .ok shdrs
    else
      .error "Elf64Read: empty section header table"

/-- Structurally recursive scan for the first `0` byte starting at `pos` within `fuel` bytes. -/
@[expose] public def findNul (bytes : ByteArray) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if byteAt bytes pos == 0 then some pos
    else findNul bytes (pos + 1) fuel

/-- Read a NUL-terminated UTF-8 string at `nameOff` inside `[strOff, strOff + strSize)`. -/
@[expose] public def readCString (bytes : ByteArray) (strOff strSize nameOff : Nat) :
    Except String String :=
  if strOff + strSize > bytes.size then
    .error "Elf64Read: string table out of bounds"
  else if nameOff >= strSize then
    .error s!"Elf64Read: string offset {nameOff} >= strtab size {strSize}"
  else
    let start := strOff + nameOff
    match findNul bytes start (strSize - nameOff) with
    | none => .error s!"Elf64Read: unterminated string at offset {nameOff}"
    | some endPos =>
      match String.fromUTF8? (bytes.extract start endPos) with
      | some s => .ok s
      | none => .error s!"Elf64Read: invalid UTF-8 string at offset {nameOff}"

/-- Decode all section names from `.shstrtab` into an array aligned with `shdrs`. -/
@[expose] public def readSectionNamesAux (bytes : ByteArray) (strOff strSize : Nat)
    (shdrs : Array Elf64Shdr) (idx : Nat) (acc : Array String) :
    Nat → Except String (Array String)
  | 0 => .ok acc
  | k + 1 =>
    if h : idx < shdrs.size then
      match readCString bytes strOff strSize shdrs[idx].shName with
      | .error e => .error e
      | .ok nm => readSectionNamesAux bytes strOff strSize shdrs (idx + 1) (acc.push nm) k
    else
      .error "Elf64Read: internal section index out of bounds"

/-- Locate the unique section index matching `target` (if any), rejecting duplicates. -/
@[expose] public def findUniqueSectionAux (names : Array String) (target : String)
    (idx : Nat) (found : Option Nat) : Nat → Except String (Option Nat)
  | 0 => .ok found
  | k + 1 =>
    if h : idx < names.size then
      if names[idx] == target then
        match found with
        | some _ => .error s!"Elf64Read: duplicate section '{target}'"
        | none => findUniqueSectionAux names target (idx + 1) (some idx) k
      else
        findUniqueSectionAux names target (idx + 1) found k
    else
      .error "Elf64Read: internal section name index out of bounds"

/-- True iff `sh` (with section name `nm`) is a relocation section targeting `.text` (`textIdx`). -/
@[expose] public def isTextRelocSection (textIdx : Nat) (nm : String) (sh : Elf64Shdr) : Bool :=
  (sh.shType == 4 || sh.shType == 9) &&
    (sh.shInfo == textIdx || nm == ".rela.text" || nm == ".rel.text")

/-- Validate a single `.text` relocation section and return its relocation entry count. -/
@[expose] public def validateTextRelocSection (bytesSize : Nat) (sh : Elf64Shdr) :
    Except String Nat :=
  if sh.shOffset + sh.shSize > bytesSize then
    .error "Elf64Read: relocation section out of bounds"
  else if sh.shType == 4 then
    if sh.shEntSize != 24 then
      .error s!"Elf64Read: invalid SHT_RELA sh_entsize {sh.shEntSize} (expected 24)"
    else if sh.shSize % 24 != 0 then
      .error s!"Elf64Read: SHT_RELA size {sh.shSize} not a multiple of 24"
    else
      .ok (sh.shSize / 24)
  else if sh.shType == 9 then
    if sh.shEntSize != 16 then
      .error s!"Elf64Read: invalid SHT_REL sh_entsize {sh.shEntSize} (expected 16)"
    else if sh.shSize % 16 != 0 then
      .error s!"Elf64Read: SHT_REL size {sh.shSize} not a multiple of 16"
    else
      .ok (sh.shSize / 16)
  else
    .error s!"Elf64Read: unexpected relocation section type {sh.shType}"

/-- Sum validated relocation counts across all relocation sections targeting `.text`. -/
@[expose] public def countTextRelocsAux (bytesSize textIdx : Nat)
    (shdrs : Array Elf64Shdr) (names : Array String) (idx acc : Nat) :
    Nat → Except String Nat
  | 0 => .ok acc
  | k + 1 =>
    if h : idx < shdrs.size then
      if hn : idx < names.size then
        let sh := shdrs[idx]
        let nm := names[idx]
        if isTextRelocSection textIdx nm sh then
          match validateTextRelocSection bytesSize sh with
          | .error e => .error e
          | .ok cnt =>
            countTextRelocsAux bytesSize textIdx shdrs names (idx + 1) (acc + cnt) k
        else
          countTextRelocsAux bytesSize textIdx shdrs names (idx + 1) acc k
      else
        .error "Elf64Read: internal section name array length mismatch"
    else
      .error "Elf64Read: internal section header index out of bounds"

/-- Recognize AArch64 ELF mapping symbol names (`$x`, `$d`, `$x.*`, `$d.*`). -/
@[expose] public def isMappingSymName (name : String) : Bool :=
  name == "$x" || name == "$d" || name.startsWith "$x." || name.startsWith "$d."

/-- Accumulated result of scanning `.symtab` entries. -/
public structure ParsedSymTab where
  syms : List ParsedElfSym
  mapSyms : List ElfMapSym
  undefSyms : List String
  deriving Repr, BEq, Inhabited

/-- Parse one `.symtab` entry at index `idx` and update accumulators. -/
@[expose] public def stepSymEntry (bytes : ByteArray) (symOff symShInfo : Nat)
    (strOff strSize textIdx textSize idx : Nat)
    (symsAcc : List ParsedElfSym) (mapAcc : List ElfMapSym) (undefAcc : List String) :
    Except String (List ParsedElfSym × List ElfMapSym × List String) :=
  let off := symOff + idx * 24
  let stName := readU32LE bytes off
  let stInfo := byteAt bytes (off + 4)
  let stShndx := readU16LE bytes (off + 6)
  let stValue := readU64LE bytes (off + 8)
  let stSize := readU64LE bytes (off + 16)
  let stBind := stInfo / 16
  let stType := stInfo % 16
  if idx < symShInfo && stBind != 0 then
    .error s!"Elf64Read: non-local symbol at index {idx} < sh_info ({symShInfo})"
  else if idx >= symShInfo && stBind == 0 then
    .error s!"Elf64Read: local symbol at index {idx} >= sh_info ({symShInfo})"
  else if stType == 3 || stType == 4 then
    .ok (symsAcc, mapAcc, undefAcc)
  else
    match readCString bytes strOff strSize stName with
    | .error e => .error e
    | .ok name =>
      if stShndx == 0 then
        let undefAcc' := if name.isEmpty then undefAcc else name :: undefAcc
        .ok (symsAcc, mapAcc, undefAcc')
      else if stShndx == textIdx then
        if name.isEmpty then
          .error s!"Elf64Read: empty defined .text symbol name at index {idx}"
        else if stValue > textSize then
          .error s!"Elf64Read: symbol '{name}' offset {stValue} exceeds .text size {textSize}"
        else if stBind == 0 && stType == 0 && isMappingSymName name then
          .ok (symsAcc, { name, textOff := stValue } :: mapAcc, undefAcc)
        else if stBind == 0 || stBind == 1 then
          let sym : ParsedElfSym := {
            name
            textOff := stValue
            size := stSize
            isGlobal := (stBind == 1)
            isFunc := (stType == 2)
          }
          .ok (sym :: symsAcc, mapAcc, undefAcc)
        else
          .error s!"Elf64Read: unsupported symbol binding {stBind} for '{name}'"
      else
        .ok (symsAcc, mapAcc, undefAcc)

/-- Tail-recursive `.symtab` parser scanning `rem` entries starting at index `idx`. -/
@[expose] public def readSymTabAux (bytes : ByteArray) (symOff symShInfo : Nat)
    (strOff strSize textIdx textSize idx : Nat)
    (symsAcc : List ParsedElfSym) (mapAcc : List ElfMapSym) (undefAcc : List String) :
    Nat → Except String ParsedSymTab
  | 0 => .ok { syms := symsAcc.reverse, mapSyms := mapAcc.reverse, undefSyms := undefAcc.reverse }
  | k + 1 =>
    match stepSymEntry bytes symOff symShInfo strOff strSize textIdx textSize idx
        symsAcc mapAcc undefAcc with
    | .error e => .error e
    | .ok (symsAcc', mapAcc', undefAcc') =>
      readSymTabAux bytes symOff symShInfo strOff strSize textIdx textSize (idx + 1)
        symsAcc' mapAcc' undefAcc' k

/-- Parse and validate `.symtab` + its linked `.strtab` for `.text` section `textIdx`. -/
@[expose] public def readSymTab (bytes : ByteArray) (symSh strSh : Elf64Shdr)
    (textIdx textSize : Nat) : Except String ParsedSymTab :=
  if symSh.shType != 2 then
    .error s!"Elf64Read: .symtab has sh_type={symSh.shType} (expected SHT_SYMTAB=2)"
  else if symSh.shEntSize != 24 then
    .error s!"Elf64Read: .symtab sh_entsize={symSh.shEntSize} (expected 24)"
  else if symSh.shSize % 24 != 0 then
    .error s!"Elf64Read: .symtab size {symSh.shSize} not a multiple of 24"
  else if symSh.shOffset + symSh.shSize > bytes.size then
    .error "Elf64Read: .symtab out of bounds"
  else if strSh.shType != 3 then
    .error s!"Elf64Read: linked .strtab has sh_type={strSh.shType} (expected SHT_STRTAB=3)"
  else if strSh.shOffset + strSh.shSize > bytes.size then
    .error "Elf64Read: linked .strtab out of bounds"
  else
    let numSyms := symSh.shSize / 24
    if numSyms == 0 then
      .error "Elf64Read: .symtab missing initial null symbol entry"
    else if symSh.shInfo > numSyms then
      .error s!"Elf64Read: .symtab sh_info ({symSh.shInfo}) > symbol count ({numSyms})"
    else
      readSymTabAux bytes symSh.shOffset symSh.shInfo strSh.shOffset strSh.shSize
        textIdx textSize 1 [] [] [] (numSyms - 1)

/-- Extract optional `.rodata` section bytes if present. -/
@[expose] public def readOptionalRodata (bytes : ByteArray) (shdrs : Array Elf64Shdr)
    (names : Array String) : Except String ByteArray :=
  match findUniqueSectionAux names ".rodata" 0 none names.size with
  | .error e => .error e
  | .ok none => .ok ByteArray.empty
  | .ok (some rIdx) =>
    if hro : rIdx < shdrs.size then
      let roSh := shdrs[rIdx]
      if roSh.shType != 1 then
        .error s!"Elf64Read: .rodata has sh_type={roSh.shType} (expected 1)"
      else if roSh.shOffset + roSh.shSize > bytes.size then
        .error "Elf64Read: .rodata section out of bounds"
      else
        .ok (bytes.extract roSh.shOffset (roSh.shOffset + roSh.shSize))
    else
      .error "Elf64Read: internal .rodata index out of bounds"

/-- Parse a complete little-endian ELF64 `ET_REL` object (`EM_X86_64` or `EM_AARCH64`). -/
@[expose] public def readObj (bytes : ByteArray) : Except String ParsedElfObj :=
  match readEhdr bytes with
  | .error e => .error e
  | .ok ehdr =>
    match readShdrs bytes ehdr with
    | .error e => .error e
    | .ok shdrs =>
      if hsh : ehdr.shstrndx < shdrs.size then
        let shstr := shdrs[ehdr.shstrndx]
        if shstr.shType != 3 then
          .error s!"Elf64Read: .shstrtab has sh_type={shstr.shType} (expected 3)"
        else if shstr.shOffset + shstr.shSize > bytes.size then
          .error "Elf64Read: .shstrtab out of bounds"
        else
          match readSectionNamesAux bytes shstr.shOffset shstr.shSize shdrs 0
              (Array.mkEmpty shdrs.size) shdrs.size with
          | .error e => .error e
          | .ok names =>
            match findUniqueSectionAux names ".text" 0 none names.size with
            | .error e => .error e
            | .ok none => .error "Elf64Read: missing .text section"
            | .ok (some textIdx) =>
              if htx : textIdx < shdrs.size then
                let textSh := shdrs[textIdx]
                if textSh.shType != 1 then
                  .error
                    s!"Elf64Read: .text has sh_type={textSh.shType} (expected SHT_PROGBITS=1)"
                else if textSh.shOffset + textSh.shSize > bytes.size then
                  .error "Elf64Read: .text section out of bounds"
                else
                  let textBytes := bytes.extract textSh.shOffset (textSh.shOffset + textSh.shSize)
                  match readOptionalRodata bytes shdrs names with
                  | .error e => .error e
                  | .ok rodataBytes =>
                    match countTextRelocsAux bytes.size textIdx shdrs names 0 0 shdrs.size with
                    | .error e => .error e
                    | .ok relocCount =>
                      match findUniqueSectionAux names ".symtab" 0 none names.size with
                      | .error e => .error e
                      | .ok none => .error "Elf64Read: missing .symtab section"
                      | .ok (some symIdx) =>
                        if hsy : symIdx < shdrs.size then
                          let symSh := shdrs[symIdx]
                          if hst : symSh.shLink < shdrs.size then
                            let strSh := shdrs[symSh.shLink]
                            match readSymTab bytes symSh strSh textIdx textBytes.size with
                            | .error e => .error e
                            | .ok symTab =>
                              .ok {
                                mach := ehdr.mach
                                text := textBytes
                                textAlign := textSh.shAddrAlign
                                rodata := rodataBytes
                                syms := symTab.syms
                                mapSyms := symTab.mapSyms
                                undefSyms := symTab.undefSyms
                                relocCount
                              }
                          else
                            .error s!"Elf64Read: .symtab sh_link ({symSh.shLink}) out of bounds"
                        else
                          .error "Elf64Read: internal .symtab index out of bounds"
              else
                .error "Elf64Read: internal .text index out of bounds"
      else
        .error "Elf64Read: internal .shstrtab index out of bounds"

/-- Parse a relocation-free `.text` section and its defined symbols from an ELF64 `.o` image,
failing if any `.text` relocations or undefined symbols remain. -/
@[expose] public def readText (bytes : ByteArray) :
    Except String (ByteArray × List ParsedElfSym) :=
  match readObj bytes with
  | .error e => .error e
  | .ok obj =>
    if obj.relocCount != 0 then
      .error s!"Elf64Read.readText: object has {obj.relocCount} unresolved relocation(s)"
    else if !obj.undefSyms.isEmpty then
      .error s!"Elf64Read.readText: object has undefined symbol(s): {obj.undefSyms}"
    else
      .ok (obj.text, obj.syms)

/-! ## 4. Canonical ELF64 Header Builder & Constructive Soundness Theorems (`<= std3`) -/

/-- Canonical 64-byte little-endian ELF64 `ET_REL` header matching `Elf64.serializeElf64`. -/
@[expose] public def mkEhdr (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat) : ByteArray :=
  let mCode : Nat := match mach with | .aarch64 => 183 | .x86_64 => 62
  let s := shoff.toNat
  ByteArray.mk #[
    -- e_ident[0..15]: \x7fELF, ELFCLASS64(2), ELFDATA2LSB(1), EV_CURRENT(1), padding
    0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -- e_type = ET_REL (1), e_machine = 62 | 183
    1, 0, UInt8.ofNat (mCode % 256), UInt8.ofNat ((mCode / 256) % 256),
    -- e_version = EV_CURRENT (1)
    1, 0, 0, 0,
    -- e_entry = 0
    0, 0, 0, 0, 0, 0, 0, 0,
    -- e_phoff = 0
    0, 0, 0, 0, 0, 0, 0, 0,
    -- e_shoff (little-endian u64)
    UInt8.ofNat (s % 256),
    UInt8.ofNat ((s / 256) % 256),
    UInt8.ofNat ((s / 65536) % 256),
    UInt8.ofNat ((s / 16777216) % 256),
    UInt8.ofNat ((s / 4294967296) % 256),
    UInt8.ofNat ((s / 1099511627776) % 256),
    UInt8.ofNat ((s / 281474976710656) % 256),
    UInt8.ofNat ((s / 72057594037927936) % 256),
    -- e_flags = 0
    0, 0, 0, 0,
    -- e_ehsize = 64, e_phentsize = 0, e_phnum = 0, e_shentsize = 64
    64, 0, 0, 0, 0, 0, 64, 0,
    -- e_shnum, e_shstrndx (little-endian u16)
    UInt8.ofNat (shnum % 256), UInt8.ofNat ((shnum / 256) % 256),
    UInt8.ofNat (shstrndx % 256), UInt8.ofNat ((shstrndx / 256) % 256)
  ]

public theorem mkEhdr_size (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat) :
    (mkEhdr mach shoff shnum shstrndx).size = 64 := rfl

private theorem byteAt_append_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [byteAt, hi, hi', ↓reduceDIte]
  rw [ByteArray.getElem_append_left hi]

private theorem readU16LE_append_left (a b : ByteArray) {off : Nat} (h : off + 2 ≤ a.size) :
    readU16LE (a ++ b) off = readU16LE a off := by
  unfold readU16LE
  rw [byteAt_append_left a b (by omega), byteAt_append_left a b (by omega)]

private theorem readU32LE_append_left (a b : ByteArray) {off : Nat} (h : off + 4 ≤ a.size) :
    readU32LE (a ++ b) off = readU32LE a off := by
  unfold readU32LE
  rw [readU16LE_append_left a b (by omega), readU16LE_append_left a b (by omega)]

private theorem readU64LE_append_left (a b : ByteArray) {off : Nat} (h : off + 8 ≤ a.size) :
    readU64LE (a ++ b) off = readU64LE a off := by
  unfold readU64LE
  rw [readU32LE_append_left a b (by omega), readU32LE_append_left a b (by omega)]

private theorem toNat_ofNat_mod256 (x : Nat) : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  omega

/-- Constructive roundtrip: `readEhdr` recovers `(mach, shoff, shnum, shstrndx)` verbatim
from any `mkEhdr mach shoff shnum shstrndx ++ tail` with in-bounds section header table. -/
public theorem readEhdr_mkEhdr (mach : ElfMach) (shoff : UInt64) (shnum shstrndx : Nat)
    (tail : ByteArray)
    (hshnum_pos : 0 < shnum) (hshnum_lt : shnum < 65536)
    (hshstr : shstrndx < shnum)
    (hbounds : shoff.toNat + shnum * 64 ≤ 64 + tail.size) :
    readEhdr (mkEhdr mach shoff shnum shstrndx ++ tail) =
      .ok { mach, shoff := shoff.toNat, shnum, shstrndx } := by
  have hsz : (mkEhdr mach shoff shnum shstrndx ++ tail).size = 64 + tail.size := by
    rw [ByteArray.size_append, mkEhdr_size]
  have hshoff_lt : shoff.toNat < 2 ^ 64 := shoff.toBitVec.isLt
  have hhdrSz : (mkEhdr mach shoff shnum shstrndx).size = 64 := mkEhdr_size _ _ _ _
  have hread_shoff : readU64LE (mkEhdr mach shoff shnum shstrndx) 40 = shoff.toNat := by
    have h40 : byteAt (mkEhdr mach shoff shnum shstrndx) 40 = shoff.toNat % 256 :=
      toNat_ofNat_mod256 _
    have h41 : byteAt (mkEhdr mach shoff shnum shstrndx) 41 = (shoff.toNat / 256) % 256 :=
      toNat_ofNat_mod256 _
    have h42 : byteAt (mkEhdr mach shoff shnum shstrndx) 42 = (shoff.toNat / 65536) % 256 :=
      toNat_ofNat_mod256 _
    have h43 : byteAt (mkEhdr mach shoff shnum shstrndx) 43 =
        (shoff.toNat / 16777216) % 256 := toNat_ofNat_mod256 _
    have h44 : byteAt (mkEhdr mach shoff shnum shstrndx) 44 =
        (shoff.toNat / 4294967296) % 256 := toNat_ofNat_mod256 _
    have h45 : byteAt (mkEhdr mach shoff shnum shstrndx) 45 =
        (shoff.toNat / 1099511627776) % 256 := toNat_ofNat_mod256 _
    have h46 : byteAt (mkEhdr mach shoff shnum shstrndx) 46 =
        (shoff.toNat / 281474976710656) % 256 := toNat_ofNat_mod256 _
    have h47 : byteAt (mkEhdr mach shoff shnum shstrndx) 47 =
        (shoff.toNat / 72057594037927936) % 256 := toNat_ofNat_mod256 _
    unfold readU64LE readU32LE readU16LE
    rw [h40, h41, h42, h43, h44, h45, h46, h47]
    omega
  have hread_shnum : readU16LE (mkEhdr mach shoff shnum shstrndx) 60 = shnum := by
    have h60 : byteAt (mkEhdr mach shoff shnum shstrndx) 60 = shnum % 256 :=
      toNat_ofNat_mod256 _
    have h61 : byteAt (mkEhdr mach shoff shnum shstrndx) 61 = (shnum / 256) % 256 :=
      toNat_ofNat_mod256 _
    unfold readU16LE; rw [h60, h61]; omega
  have hread_shstr : readU16LE (mkEhdr mach shoff shnum shstrndx) 62 = shstrndx := by
    have h62 : byteAt (mkEhdr mach shoff shnum shstrndx) 62 = shstrndx % 256 :=
      toNat_ofNat_mod256 _
    have h63 : byteAt (mkEhdr mach shoff shnum shstrndx) 63 = (shstrndx / 256) % 256 :=
      toNat_ofNat_mod256 _
    unfold readU16LE; rw [h62, h63]; omega
  have hb0 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 0 = 0x7f := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb1 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 1 = 0x45 := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb2 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 2 = 0x4c := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb3 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 3 = 0x46 := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb4 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 4 = 2 := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb5 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 5 = 1 := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hb6 : byteAt (mkEhdr mach shoff shnum shstrndx ++ tail) 6 = 1 := by
    rw [byteAt_append_left _ tail (by omega)]; rfl
  have hu16 : readU16LE (mkEhdr mach shoff shnum shstrndx ++ tail) 16 = 1 := by
    rw [readU16LE_append_left _ tail (by omega)]; rfl
  have hu20 : readU32LE (mkEhdr mach shoff shnum shstrndx ++ tail) 20 = 1 := by
    rw [readU32LE_append_left _ tail (by omega)]; rfl
  have hu40 : readU64LE (mkEhdr mach shoff shnum shstrndx ++ tail) 40 = shoff.toNat := by
    rw [readU64LE_append_left _ tail (by omega), hread_shoff]
  have hu52 : readU16LE (mkEhdr mach shoff shnum shstrndx ++ tail) 52 = 64 := by
    rw [readU16LE_append_left _ tail (by omega)]; rfl
  have hu58 : readU16LE (mkEhdr mach shoff shnum shstrndx ++ tail) 58 = 64 := by
    rw [readU16LE_append_left _ tail (by omega)]; rfl
  have hu60 : readU16LE (mkEhdr mach shoff shnum shstrndx ++ tail) 60 = shnum := by
    rw [readU16LE_append_left _ tail (by omega), hread_shnum]
  have hu62 : readU16LE (mkEhdr mach shoff shnum shstrndx ++ tail) 62 = shstrndx := by
    rw [readU16LE_append_left _ tail (by omega), hread_shstr]
  have hlt64 : ¬ (64 + tail.size < 64) := by omega
  have hne0 : (shnum == 0) = false := beq_false_of_ne (by omega)
  have hge : ¬ (shstrndx ≥ shnum) := by omega
  have hgt : ¬ (shoff.toNat + shnum * 64 > 64 + tail.size) := by omega
  unfold readEhdr
  rw [hsz, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hu16, hu20, hu40, hu52, hu58, hu60, hu62]
  cases mach with
  | aarch64 =>
    have hu18 : readU16LE (mkEhdr .aarch64 shoff shnum shstrndx ++ tail) 18 = 183 := by
      rw [readU16LE_append_left _ tail (by omega)]; rfl
    rw [hu18]
    simp [parseElfMach, hlt64, hne0, hge, hgt]
  | x86_64 =>
    have hu18 : readU16LE (mkEhdr .x86_64 shoff shnum shstrndx ++ tail) 18 = 62 := by
      rw [readU16LE_append_left _ tail (by omega)]; rfl
    rw [hu18]
    simp [parseElfMach, hlt64, hne0, hge, hgt]

private theorem parseElfMach_spec (m : Nat) (mach : ElfMach) (h : parseElfMach m = .ok mach) :
    (mach = .x86_64 ∧ m = 62) ∨ (mach = .aarch64 ∧ m = 183) := by
  unfold parseElfMach at h
  by_cases h62 : m = 62
  · simp only [h62, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
    exact .inl ⟨h.symm, h62⟩
  · have h62f : (m == 62) = false := beq_false_of_ne h62
    simp only [h62f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h183 : m = 183
    · simp only [h183, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
      exact .inr ⟨h.symm, h183⟩
    · have h183f : (m == 183) = false := beq_false_of_ne h183
      simp [h183f] at h

private theorem ite_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {x : α} (h : (if c then .error e else k) = .ok x) :
    ¬ c ∧ k = .ok x := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

/-- Soundness specification of `readEhdr`: every accepted buffer has valid ELF64 `ET_REL`
magic, class, endianness, version, machine code, sizes, and in-bounds section header table. -/
public theorem readEhdr_spec (bytes : ByteArray) (ehdr : Elf64Ehdr)
    (h : readEhdr bytes = .ok ehdr) :
    64 ≤ bytes.size ∧
    byteAt bytes 0 = 0x7f ∧ byteAt bytes 1 = 0x45 ∧
    byteAt bytes 2 = 0x4c ∧ byteAt bytes 3 = 0x46 ∧
    byteAt bytes 4 = 2 ∧ byteAt bytes 5 = 1 ∧ byteAt bytes 6 = 1 ∧
    readU16LE bytes 16 = 1 ∧
    ((ehdr.mach = .x86_64 ∧ readU16LE bytes 18 = 62) ∨
     (ehdr.mach = .aarch64 ∧ readU16LE bytes 18 = 183)) ∧
    readU32LE bytes 20 = 1 ∧
    readU16LE bytes 52 = 64 ∧ readU16LE bytes 58 = 64 ∧
    0 < ehdr.shnum ∧ ehdr.shstrndx < ehdr.shnum ∧
    ehdr.shoff + ehdr.shnum * 64 ≤ bytes.size := by
  unfold readEhdr at h
  rcases ite_err_ok h with ⟨hsz, h⟩
  rcases ite_err_ok h with ⟨hmag, h⟩
  rcases ite_err_ok h with ⟨hb4, h⟩
  rcases ite_err_ok h with ⟨hb5, h⟩
  rcases ite_err_ok h with ⟨hb6, h⟩
  rcases ite_err_ok h with ⟨hty, h⟩
  cases hm : parseElfMach (readU16LE bytes 18) with
  | error _ => rw [hm] at h; cases h
  | ok mach =>
    rw [hm] at h; dsimp only at h
    rcases ite_err_ok h with ⟨hv, h⟩
    rcases ite_err_ok h with ⟨heh, h⟩
    rcases ite_err_ok h with ⟨hsh, h⟩
    rcases ite_err_ok h with ⟨hsn, h⟩
    rcases ite_err_ok h with ⟨hss, h⟩
    rcases ite_err_ok h with ⟨hbo, h⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hmag' : byteAt bytes 0 = 0x7f ∧ byteAt bytes 1 = 0x45 ∧
        byteAt bytes 2 = 0x4c ∧ byteAt bytes 3 = 0x46 := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hmag
      exact ⟨hmag.1.1.1, hmag.1.1.2, hmag.1.2, hmag.2⟩
    have hb4' : byteAt bytes 4 = 2 := by simpa [bne_iff_ne] using hb4
    have hb5' : byteAt bytes 5 = 1 := by simpa [bne_iff_ne] using hb5
    have hb6' : byteAt bytes 6 = 1 := by simpa [bne_iff_ne] using hb6
    have hty' : readU16LE bytes 16 = 1 := by simpa [bne_iff_ne] using hty
    have hv' : readU32LE bytes 20 = 1 := by simpa [bne_iff_ne] using hv
    have heh' : readU16LE bytes 52 = 64 := by simpa [bne_iff_ne] using heh
    have hsh' : readU16LE bytes 58 = 64 := by simpa [bne_iff_ne] using hsh
    have hsn' : 0 < readU16LE bytes 60 := by
      have hne : readU16LE bytes 60 ≠ 0 := by simpa [beq_iff_eq] using hsn
      omega
    exact ⟨by omega, hmag'.1, hmag'.2.1, hmag'.2.2.1, hmag'.2.2.2,
      hb4', hb5', hb6', hty', parseElfMach_spec _ _ hm, hv', heh', hsh',
      hsn', by dsimp only; omega, by dsimp only; omega⟩

private theorem readShdrsAux_size (bytes : ByteArray) (shoff idx : Nat)
    (acc : Array Elf64Shdr) :
    ∀ k, (readShdrsAux bytes shoff idx acc k).size = acc.size + k
  | 0 => by simp [readShdrsAux]
  | k + 1 => by
    simp only [readShdrsAux]
    rw [readShdrsAux_size bytes shoff (idx + 1) _ k, Array.size_push]
    omega

/-- Soundness of `readShdrs`: returns exactly `ehdr.shnum` section headers with `SHT_NULL` at 0. -/
public theorem readShdrs_spec (bytes : ByteArray) (ehdr : Elf64Ehdr) (shdrs : Array Elf64Shdr)
    (h : readShdrs bytes ehdr = .ok shdrs) :
    shdrs.size = ehdr.shnum ∧ 0 < shdrs.size ∧
    ∃ (h0 : 0 < shdrs.size), shdrs[0].shType = 0 := by
  unfold readShdrs at h
  split at h; · cases h
  next h0 =>
    split at h; · cases h
    next _ =>
      dsimp only at h
      split at h
      next hpos =>
        split at h; · cases h
        next hty =>
          simp only [Except.ok.injEq] at h
          subst h
          have hsz : (readShdrsAux bytes ehdr.shoff 0 (Array.mkEmpty ehdr.shnum) ehdr.shnum).size =
              ehdr.shnum := by
            rw [readShdrsAux_size, show (Array.mkEmpty ehdr.shnum : Array Elf64Shdr).size = 0
              from rfl, Nat.zero_add]
          have hty' :
              (readShdrsAux bytes ehdr.shoff 0 (Array.mkEmpty ehdr.shnum) ehdr.shnum)[0].shType =
                0 := by
            simpa [bne_iff_ne] using hty
          exact ⟨hsz, hpos, hpos, hty'⟩
      · cases h

private theorem stepSymEntry_spec (bytes : ByteArray) (symOff symShInfo : Nat)
    (strOff strSize textIdx textSize idx : Nat)
    (symsAcc : List ParsedElfSym) (mapAcc : List ElfMapSym) (undefAcc : List String)
    (symsAcc' : List ParsedElfSym) (mapAcc' : List ElfMapSym) (undefAcc' : List String)
    (hinv : ∀ s ∈ symsAcc, !s.name.isEmpty = true ∧ s.textOff ≤ textSize)
    (h : stepSymEntry bytes symOff symShInfo strOff strSize textIdx textSize idx
        symsAcc mapAcc undefAcc = .ok (symsAcc', mapAcc', undefAcc')) :
    ∀ s ∈ symsAcc', !s.name.isEmpty = true ∧ s.textOff ≤ textSize := by
  unfold stepSymEntry at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    exact hinv
  · cases hc : readCString bytes strOff strSize (readU32LE bytes (symOff + idx * 24)) with
    | error _ => rw [hc] at h; cases h
    | ok name =>
      rw [hc] at h; dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _⟩
        exact hinv
      · split at h
        · split at h; · cases h
          next hne =>
            split at h; · cases h
            next hle =>
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                exact hinv
              · split at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _⟩
                  intro s hs
                  rcases List.mem_cons.mp hs with rfl | htail
                  · have hne' : name.isEmpty = false := Bool.eq_false_iff.mpr hne
                    exact ⟨by simp [hne'], by dsimp only; omega⟩
                  · exact hinv s htail
                · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _, _⟩
          exact hinv

private theorem readSymTabAux_spec (bytes : ByteArray) (symOff symShInfo : Nat)
    (strOff strSize textIdx textSize : Nat) :
    ∀ rem idx symsAcc mapAcc undefAcc res,
      (∀ s ∈ symsAcc, !s.name.isEmpty = true ∧ s.textOff ≤ textSize) →
      readSymTabAux bytes symOff symShInfo strOff strSize textIdx textSize idx
        symsAcc mapAcc undefAcc rem = .ok res →
      ∀ s ∈ res.syms, !s.name.isEmpty = true ∧ s.textOff ≤ textSize
  | 0, _, symsAcc, _, _, res, hinv, h => by
    simp only [readSymTabAux, Except.ok.injEq] at h
    subst h
    intro s hs
    exact hinv s (List.mem_reverse.mp hs)
  | k + 1, idx, symsAcc, mapAcc, undefAcc, res, hinv, h => by
    unfold readSymTabAux at h
    cases hs : stepSymEntry bytes symOff symShInfo strOff strSize textIdx textSize idx
        symsAcc mapAcc undefAcc with
    | error _ => rw [hs] at h; cases h
    | ok triple =>
      rw [hs] at h
      rcases triple with ⟨symsAcc', mapAcc', undefAcc'⟩
      dsimp only at h
      have hinv' := stepSymEntry_spec bytes symOff symShInfo strOff strSize textIdx textSize idx
        symsAcc mapAcc undefAcc symsAcc' mapAcc' undefAcc' hinv hs
      exact readSymTabAux_spec bytes symOff symShInfo strOff strSize textIdx textSize
        k (idx + 1) symsAcc' mapAcc' undefAcc' res hinv' h

private theorem validateTextRelocSection_spec (bytesSize : Nat) (sh : Elf64Shdr) (cnt : Nat)
    (h : validateTextRelocSection bytesSize sh = .ok cnt) :
    sh.shOffset + sh.shSize ≤ bytesSize ∧
    ((sh.shType = 4 ∧ sh.shEntSize = 24 ∧ sh.shSize % 24 = 0 ∧ cnt = sh.shSize / 24) ∨
     (sh.shType = 9 ∧ sh.shEntSize = 16 ∧ sh.shSize % 16 = 0 ∧ cnt = sh.shSize / 16)) := by
  unfold validateTextRelocSection at h
  split at h; · cases h
  next hbo =>
    split at h
    next ht4 =>
      have ht4' : sh.shType = 4 := by simpa [beq_iff_eq] using ht4
      split at h; · cases h
      next he =>
        split at h; · cases h
        next hm =>
          simp only [Except.ok.injEq] at h
          exact ⟨by omega, .inl ⟨ht4', by simpa [bne_iff_ne] using he,
            by simpa [bne_iff_ne] using hm, h.symm⟩⟩
    next _ =>
      split at h
      next ht9 =>
        have ht9' : sh.shType = 9 := by simpa [beq_iff_eq] using ht9
        split at h; · cases h
        next he =>
          split at h; · cases h
          next hm =>
            simp only [Except.ok.injEq] at h
            exact ⟨by omega, .inr ⟨ht9', by simpa [bne_iff_ne] using he,
              by simpa [bne_iff_ne] using hm, h.symm⟩⟩
      · cases h

private theorem countTextRelocsAux_ge (bytesSize textIdx : Nat)
    (shdrs : Array Elf64Shdr) (names : Array String) :
    ∀ rem idx acc total,
      countTextRelocsAux bytesSize textIdx shdrs names idx acc rem = .ok total →
      acc ≤ total
  | 0, _, acc, total, h => by
    simp only [countTextRelocsAux, Except.ok.injEq] at h; omega
  | k + 1, idx, acc, total, h => by
    unfold countTextRelocsAux at h
    split at h
    · split at h
      · dsimp only at h
        split at h
        · cases hv : validateTextRelocSection bytesSize _ with
          | error _ => rw [hv] at h; cases h
          | ok cnt =>
            rw [hv] at h
            have hle := countTextRelocsAux_ge bytesSize textIdx shdrs names
              k (idx + 1) (acc + cnt) total h
            omega
        · exact countTextRelocsAux_ge bytesSize textIdx shdrs names k (idx + 1) acc total h
      · cases h
    · cases h

private theorem countTextRelocsAux_zero_empty (bytesSize textIdx : Nat)
    (shdrs : Array Elf64Shdr) (names : Array String) :
    ∀ rem idx acc total,
      countTextRelocsAux bytesSize textIdx shdrs names idx acc rem = .ok total →
      total = 0 →
      ∀ j (hj : j < shdrs.size) (hjn : j < names.size),
        idx ≤ j → j < idx + rem →
        isTextRelocSection textIdx names[j] shdrs[j] = true →
        shdrs[j].shSize = 0
  | 0, _, _, _, _, _, _, _, _, hlo, hhi, _ => by omega
  | k + 1, idx, acc, total, h, htot, j, hj, hjn, hlo, hhi, hrel => by
    unfold countTextRelocsAux at h
    split at h
    · split at h
      · dsimp only at h
        split at h
        next hisRel =>
          cases hv : validateTextRelocSection bytesSize shdrs[idx] with
          | error _ => rw [hv] at h; cases h
          | ok cnt =>
            rw [hv] at h
            have hle := countTextRelocsAux_ge bytesSize textIdx shdrs names
              k (idx + 1) (acc + cnt) total h
            by_cases hjeq : j = idx
            · subst hjeq
              have hvSpec := validateTextRelocSection_spec bytesSize shdrs[j] cnt hv
              rcases hvSpec.2 with ⟨_, _, hmod, hdiv⟩ | ⟨_, _, hmod, hdiv⟩ <;> omega
            · exact countTextRelocsAux_zero_empty bytesSize textIdx shdrs names
                k (idx + 1) (acc + cnt) total h htot j hj hjn (by omega) (by omega) hrel
        next hnotRel =>
          by_cases hjeq : j = idx
          · subst hjeq; exact absurd hrel hnotRel
          · exact countTextRelocsAux_zero_empty bytesSize textIdx shdrs names
              k (idx + 1) acc total h htot j hj hjn (by omega) (by omega) hrel
      · cases h
    · cases h

private theorem readSectionNamesAux_size (bytes : ByteArray) (strOff strSize : Nat)
    (shdrs : Array Elf64Shdr) :
    ∀ rem idx acc names,
      readSectionNamesAux bytes strOff strSize shdrs idx acc rem = .ok names →
      names.size = acc.size + rem
  | 0, _, acc, names, h => by
    simp only [readSectionNamesAux, Except.ok.injEq] at h; subst h; simp
  | k + 1, idx, acc, names, h => by
    unfold readSectionNamesAux at h
    split at h
    · cases hc : readCString bytes strOff strSize shdrs[idx].shName with
      | error _ => rw [hc] at h; cases h
      | ok nm =>
        rw [hc] at h
        have hsz := readSectionNamesAux_size bytes strOff strSize shdrs k (idx + 1)
          (acc.push nm) names h
        rw [Array.size_push] at hsz; omega
    · cases h

private theorem size_extract_of_le (bs : ByteArray) {b e : Nat} (hbe : b ≤ e) (he : e ≤ bs.size) :
    (bs.extract b e).size = e - b := by
  rw [ByteArray.size_extract]; omega

private theorem readSymTab_syms_wf (bytes : ByteArray) (symSh strSh : Elf64Shdr)
    (textIdx textSize : Nat) (symTab : ParsedSymTab)
    (h : readSymTab bytes symSh strSh textIdx textSize = .ok symTab) :
    ∀ s ∈ symTab.syms, !s.name.isEmpty = true ∧ s.textOff ≤ textSize := by
  unfold readSymTab at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  exact readSymTabAux_spec bytes symSh.shOffset symSh.shInfo strSh.shOffset strSh.shSize
    textIdx textSize _ 1 [] [] [] symTab (fun _ hx => by cases hx) h

/-- Soundness specification of `readObj`: ties every accepted `ParsedElfObj` directly to a
validated ELF64 header, section header table, exact `.text` slice, symbol offset invariants,
and empty-relocation guarantee whenever `obj.relocCount = 0`. -/
public theorem readObj_spec (bytes : ByteArray) (obj : ParsedElfObj)
    (h : readObj bytes = .ok obj) :
    ∃ (ehdr : Elf64Ehdr) (shdrs : Array Elf64Shdr) (names : Array String)
      (textIdx : Nat) (htx : textIdx < shdrs.size),
      readEhdr bytes = .ok ehdr ∧
      readShdrs bytes ehdr = .ok shdrs ∧
      names.size = shdrs.size ∧
      obj.mach = ehdr.mach ∧
      shdrs[textIdx].shType = 1 ∧
      shdrs[textIdx].shOffset + shdrs[textIdx].shSize ≤ bytes.size ∧
      obj.text = bytes.extract shdrs[textIdx].shOffset
        (shdrs[textIdx].shOffset + shdrs[textIdx].shSize) ∧
      obj.text.size = shdrs[textIdx].shSize ∧
      (∀ s ∈ obj.syms, !s.name.isEmpty = true ∧ s.textOff ≤ obj.text.size) ∧
      (obj.relocCount = 0 →
        ∀ j (hj : j < shdrs.size) (hjn : j < names.size),
          isTextRelocSection textIdx names[j] shdrs[j] = true →
          shdrs[j].shSize = 0) := by
  unfold readObj at h
  cases he : readEhdr bytes with
  | error _ => rw [he] at h; cases h
  | ok ehdr =>
    rw [he] at h; dsimp only at h
    cases hs : readShdrs bytes ehdr with
    | error _ => rw [hs] at h; cases h
    | ok shdrs =>
      rw [hs] at h; dsimp only at h
      split at h
      · split at h; · cases h
        split at h; · cases h
        cases hnm : readSectionNamesAux bytes _ _ shdrs 0 _ shdrs.size with
        | error _ => rw [hnm] at h; cases h
        | ok names =>
          rw [hnm] at h; dsimp only at h
          have hnmSz : names.size = shdrs.size := by
            have h0 := readSectionNamesAux_size bytes _ _ shdrs shdrs.size 0 _ names hnm
            simpa using h0
          cases hti : findUniqueSectionAux names ".text" 0 none names.size with
          | error _ => rw [hti] at h; cases h
          | ok textIdx? =>
            rw [hti] at h
            cases textIdx? with
            | none => cases h
            | some textIdx =>
              dsimp only at h
              split at h
              next htx =>
                split at h; · cases h
                next htxTy =>
                  split at h; · cases h
                  next htxBo =>
                    cases hro : readOptionalRodata bytes shdrs names with
                    | error _ => rw [hro] at h; cases h
                    | ok roBytes =>
                      rw [hro] at h
                      cases hrc : countTextRelocsAux bytes.size textIdx shdrs names 0 0
                          shdrs.size with
                      | error _ => rw [hrc] at h; cases h
                      | ok relocCount =>
                        rw [hrc] at h
                        cases hsi : findUniqueSectionAux names ".symtab" 0 none names.size with
                        | error _ => rw [hsi] at h; cases h
                        | ok symIdx? =>
                          rw [hsi] at h
                          cases symIdx? with
                          | none => cases h
                          | some symIdx =>
                            dsimp only at h
                            split at h
                            · split at h
                              · cases hst : readSymTab bytes _ _ textIdx _ with
                                | error _ => rw [hst] at h; cases h
                                | ok symTab =>
                                  rw [hst] at h
                                  simp only [Except.ok.injEq] at h
                                  subst h
                                  have htyEq : shdrs[textIdx].shType = 1 := by
                                    simpa [bne_iff_ne] using htxTy
                                  have hboLe : shdrs[textIdx].shOffset +
                                      shdrs[textIdx].shSize ≤ bytes.size := by omega
                                  have htxSz : (bytes.extract shdrs[textIdx].shOffset
                                      (shdrs[textIdx].shOffset + shdrs[textIdx].shSize)).size =
                                      shdrs[textIdx].shSize := by
                                    have h0 := size_extract_of_le bytes
                                      (b := shdrs[textIdx].shOffset)
                                      (e := shdrs[textIdx].shOffset + shdrs[textIdx].shSize)
                                      (by omega) hboLe
                                    omega
                                  have hsymWf := readSymTab_syms_wf bytes _ _ textIdx _ symTab hst
                                  refine ⟨ehdr, shdrs, names, textIdx, htx, rfl, hs, hnmSz,
                                    rfl, htyEq, hboLe, rfl, htxSz, hsymWf, ?_⟩
                                  intro hrc0 j hj hjn hrel
                                  exact countTextRelocsAux_zero_empty bytes.size textIdx
                                    shdrs names shdrs.size 0 0 relocCount hrc hrc0
                                    j hj hjn (Nat.zero_le _) (by omega) hrel
                              · cases h
                            · cases h
              · cases h
      · cases h

/-- Soundness specification of `readText`: returns the exact `.text` bytes and defined symbols
from a validated ELF64 object with `0` `.text` relocations and `0` undefined symbols. -/
public theorem readText_spec (bytes : ByteArray) (text : ByteArray) (syms : List ParsedElfSym)
    (h : readText bytes = .ok (text, syms)) :
    ∃ obj, readObj bytes = .ok obj ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      text = obj.text ∧ syms = obj.syms := by
  unfold readText at h
  cases ho : readObj bytes with
  | error _ => rw [ho] at h; cases h
  | ok obj =>
    rw [ho] at h; dsimp only at h
    split at h; · cases h
    next hrc =>
      split at h; · cases h
      next hu =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        have hrc0 : obj.relocCount = 0 := by simpa [bne_iff_ne] using hrc
        have hu0 : obj.undefSyms = [] := by
          cases hlist : obj.undefSyms with
          | nil => rfl
          | cons _ _ => simp [hlist] at hu
        exact ⟨obj, rfl, hrc0, hu0, h.1.symm, h.2.symm⟩

end LeanQbe.T.Asm
