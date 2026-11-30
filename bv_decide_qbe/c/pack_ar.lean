import LeanQbe.T.Asm.Ar

set_option autoImplicit false

private def readU16LE (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat ||| ((b.get! (off + 1)).toNat <<< 8)

private def readU32LE (b : ByteArray) (off : Nat) : Nat :=
  readU16LE b off ||| (readU16LE b (off + 2) <<< 16)

private def readU64LE (b : ByteArray) (off : Nat) : Nat :=
  readU32LE b off ||| (readU32LE b (off + 4) <<< 32)

private def readCString (b : ByteArray) (off : Nat) (limit : Nat) : String := Id.run do
  let mut i := off
  while i < limit && b.get! i != 0 do
    i := i + 1
  String.fromUTF8! (b.extract off i)

/-- Extract defined global/weak symbol names from a little-endian ELF64 `ET_REL` object. -/
private def extractElf64DefinedGlobalSyms (label : String) (b : ByteArray) :
    Except String (List String) := do
  if b.size < 64 then
    throw s!"{label}: file too small for ELF64 header ({b.size} B)"
  if b.get! 0 != 0x7f || b.get! 1 != 0x45 || b.get! 2 != 0x4c || b.get! 3 != 0x46 then
    throw s!"{label}: bad ELF magic"
  if b.get! 4 != 2 || b.get! 5 != 1 then
    throw s!"{label}: expected 64-bit little-endian ELF"
  let shoff := readU64LE b 40
  let shentsize := readU16LE b 58
  let shnum := readU16LE b 60
  if shentsize < 64 || shoff + shnum * shentsize > b.size then
    throw s!"{label}: invalid section header table"
  let mut out : Array String := #[]
  for i in [:shnum] do
    let sh := shoff + i * shentsize
    let shType := readU32LE b (sh + 4)
    if shType == 2 then -- SHT_SYMTAB
      let symOff := readU64LE b (sh + 24)
      let symSize := readU64LE b (sh + 32)
      let strIdx := readU32LE b (sh + 40)
      let entSize := readU64LE b (sh + 56)
      if entSize < 24 || symOff + symSize > b.size || strIdx >= shnum then
        throw s!"{label}: invalid SHT_SYMTAB section"
      let strSh := shoff + strIdx * shentsize
      let strOff := readU64LE b (strSh + 24)
      let strSize := readU64LE b (strSh + 32)
      if strOff + strSize > b.size then
        throw s!"{label}: invalid linked SHT_STRTAB section"
      let nSyms := symSize / entSize
      for j in [:nSyms] do
        let e := symOff + j * entSize
        let stName := readU32LE b e
        let stInfo := (b.get! (e + 4)).toNat
        let stShndx := readU16LE b (e + 6)
        let stBind := stInfo >>> 4
        if (stBind == 1 || stBind == 2) && stShndx != 0 && stName != 0 then
          if strOff + stName >= strOff + strSize then
            throw s!"{label}: st_name out of bounds"
          out := out.push (readCString b (strOff + stName) (strOff + strSize))
  pure out.toList

private def parseMemberSpec (spec : String) : IO (String × System.FilePath) := do
  match spec.splitOn "=" with
  | [name, path] =>
    if name.isEmpty || name.utf8ByteSize > 15 then
      throw (IO.userError s!"pack_ar: member name '{name}' must be 1..15 UTF-8 bytes")
    pure (name, System.FilePath.mk path)
  | _ =>
    throw (IO.userError s!"pack_ar: expected <memberName>=<objPath>, got '{spec}'")

def main (args : List String) : IO Unit := do
  let outPath :: memberSpecs := args
    | throw (IO.userError "usage: pack_ar.lean <out.a> <name1>=<obj1> [<name2>=<obj2> ...]")
  if memberSpecs.isEmpty then
    throw (IO.userError "pack_ar: expected at least one <name>=<obj> member")
  let mut members : Array (String × ByteArray) := #[]
  let mut syms : Array (String × Nat) := #[]
  let mut idx := 0
  for spec in memberSpecs do
    let (name, path) ← parseMemberSpec spec
    let bytes ← IO.FS.readBinFile path
    let defSyms ← match extractElf64DefinedGlobalSyms name bytes with
      | .ok ds => pure ds
      | .error e => throw (IO.userError e)
    members := members.push (name, bytes)
    for s in defSyms do
      syms := syms.push (s, idx)
    idx := idx + 1
  let arBytes := LeanQbe.T.Asm.writeAr members.toList syms.toList
  IO.FS.writeBinFile outPath arBytes
