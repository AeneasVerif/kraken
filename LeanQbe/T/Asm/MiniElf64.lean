module

public import LeanQbe.T.Asm.CodeBlob

/-!
# Minimal Single-Symbol ELF64 `ET_REL` Wrapper (`MiniElf64`)

Wraps a relocation-free `CodeBlob` (entry at byte offset `0`) into a minimal valid little-endian
ELF64 `.o` file for AOT/CLI parity (`TEXTREL = 0`, `.note.GNU-stack` `RW`, 0 relocations, 0
`.rodata`). Sections: `[0] NULL`, `[1] .text`, `[2] .note.GNU-stack`, `[3] .symtab`,
`[4] .strtab`, `[5] .shstrtab`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Asm

private def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf.push (UInt8.ofNat (v &&& 0xff)) |>.push (UInt8.ofNat ((v >>> 8) &&& 0xff))

private def pushU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  (List.range 4).foldl (fun b k => b.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xff))) buf

private def pushU64NatLE (buf : ByteArray) (v : Nat) : ByteArray :=
  (List.range 8).foldl (fun b k => b.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xff))) buf

private def padTo8 (buf : ByteArray) : ByteArray :=
  let rem := buf.size % 8
  if rem == 0 then buf
  else (List.range (8 - rem)).foldl (fun b _ => b.push 0) buf

private def pushSym (buf : ByteArray) (nameOff info other shndx val sz : Nat) : ByteArray :=
  buf
    |> (pushU32LE · nameOff)
    |>.push (UInt8.ofNat info)
    |>.push (UInt8.ofNat other)
    |> (pushU16LE · shndx)
    |> (pushU64NatLE · val)
    |> (pushU64NatLE · sz)

private def pushShdr (buf : ByteArray) (nm ty flg off sz link info align esz : Nat) :
    ByteArray :=
  buf
    |> (pushU32LE · nm)
    |> (pushU32LE · ty)
    |> (pushU64NatLE · flg)
    |> (pushU64NatLE · 0)
    |> (pushU64NatLE · off)
    |> (pushU64NatLE · sz)
    |> (pushU32LE · link)
    |> (pushU32LE · info)
    |> (pushU64NatLE · align)
    |> (pushU64NatLE · esz)

private def pushEhdr (mach shoff shnum shstrndx : Nat) : ByteArray :=
  let ident : Array UInt8 := #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let b := ident.foldl ByteArray.push .empty
  b
    |> (pushU16LE · 1)         -- ET_REL
    |> (pushU16LE · mach)      -- EM_X86_64 (62) / EM_AARCH64 (183)
    |> (pushU32LE · 1)         -- EV_CURRENT
    |> (pushU64NatLE · 0)      -- e_entry
    |> (pushU64NatLE · 0)      -- e_phoff
    |> (pushU64NatLE · shoff)  -- e_shoff
    |> (pushU32LE · 0)         -- e_flags
    |> (pushU16LE · 64)        -- e_ehsize
    |> (pushU16LE · 0)         -- e_phentsize
    |> (pushU16LE · 0)         -- e_phnum
    |> (pushU16LE · 64)        -- e_shentsize
    |> (pushU16LE · shnum)     -- e_shnum
    |> (pushU16LE · shstrndx)  -- e_shstrndx

/-- Wrap a relocation-free `CodeBlob` in a minimal single-symbol ELF64 `ET_REL` `.o` image
exporting `symName` (`STT_FUNC`, `STB_GLOBAL`) at `.text` offset `0`. -/
def serializeMiniElf64 (blob : CodeBlob) (symName : String)
    (textAlign : Nat := 16) : Except String ByteArray := do
  if symName.isEmpty then
    throw "MiniElf64: empty symbol name"
  let symUtf8 := symName.toUTF8
  if symUtf8.toList.contains 0 then
    throw "MiniElf64: NUL byte in symbol name"
  let strtab := (ByteArray.empty.push 0 ++ symUtf8).push 0
  let shNames := [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"]
  let (shOffs, shstrtab) := shNames.foldl
    (fun (acc : List Nat × ByteArray) nm =>
      let off := acc.2.size
      (acc.1 ++ [off], (acc.2 ++ nm.toUTF8).push 0))
    ([], ByteArray.empty.push 0)
  let nmText := shOffs.getD 0 0
  let nmNote := shOffs.getD 1 0
  let nmSym := shOffs.getD 2 0
  let nmStr := shOffs.getD 3 0
  let nmShstr := shOffs.getD 4 0
  let isA64 := blob.arch == .aarch64
  let (strtab, xOff) :=
    if isA64 then
      let off := strtab.size
      ((strtab ++ "$x".toUTF8).push 0, off)
    else (strtab, 0)
  let symBytes0 := pushSym .empty 0 0 0 0 0 0
  let (symBytes, symShInfo) :=
    if isA64 then (pushSym symBytes0 xOff 0 0 1 0 0, 2)
    else (symBytes0, 1)
  let symBytes := pushSym symBytes 1 0x12 0 1 0 blob.bytes.size
  let textOff := 64
  let body := blob.bytes
  let noteOff := textOff + body.size
  let body := padTo8 body
  let symOff := textOff + body.size
  let body := body ++ symBytes
  let strOff := textOff + body.size
  let body := body ++ strtab
  let shstrOff := textOff + body.size
  let body := padTo8 (body ++ shstrtab)
  let shoff := textOff + body.size
  let shdrs := ByteArray.empty
    |> (pushShdr · 0 0 0 0 0 0 0 0 0)
    |> (pushShdr · nmText 1 6 textOff blob.bytes.size 0 0 (max 1 textAlign) 0)
    |> (pushShdr · nmNote 1 0 noteOff 0 0 0 1 0)
    |> (pushShdr · nmSym 2 0 symOff symBytes.size 4 symShInfo 8 24)
    |> (pushShdr · nmStr 3 0 strOff strtab.size 0 0 1 0)
    |> (pushShdr · nmShstr 3 0 shstrOff shstrtab.size 0 0 1 0)
  let ehdr := pushEhdr blob.arch.elfMachine shoff 6 5
  pure (ehdr ++ body ++ shdrs)

end LeanQbe.T.Asm
