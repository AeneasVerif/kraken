module

/-!
# Deterministic POSIX Static Archive (`.a`) Writer (`Ar`)

Pure-Lean deterministic POSIX/SysV `ar` writer (`!<arch>\n` magic, 60-byte ASCII member headers
with mode `"644"`, `uid/gid/mtime = 0`, `'\n'` even-byte padding, and optional `/` big-endian
symbol index matching `llvm-ar rcs` byte-for-byte).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Asm

private def pushU32BE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf
    |>.push (UInt8.ofNat ((v >>> 24) &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 16) &&& 0xff))
    |>.push (UInt8.ofNat ((v >>> 8) &&& 0xff))
    |>.push (UInt8.ofNat (v &&& 0xff))

private def padRightAscii (s : String) (w : Nat) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity w
  for i in [:w] do
    out := out.push (if i < b.size then b[i]! else 0x20)
  return out

private def mkArHeader (name : String) (mode : String) (size : Nat) : ByteArray :=
  padRightAscii name 16
    ++ padRightAscii "0" 12
    ++ padRightAscii "0" 6
    ++ padRightAscii "0" 6
    ++ padRightAscii mode 8
    ++ padRightAscii (toString size) 10
    ++ "`\n".toUTF8

/-- Serialize `(name, bytes)` members and optional `(sym, memberIdx)` index entries into a
deterministic POSIX `.a` archive (`mode = "644"`, `uid/gid/mtime = 0`, even-byte padded).
Matches `llvm-ar rcs` for standard member names (`name.utf8ByteSize <= 15`). -/
def writeAr (members : List (String × ByteArray))
    (syms : List (String × Nat) := []) : ByteArray := Id.run do
  let mut out := "!<arch>\n".toUTF8
  let symBodyRaw :=
    if syms.isEmpty then 0
    else 4 + 4 * syms.length + syms.foldl (fun acc (s, _) => acc + s.utf8ByteSize + 1) 0
  let symPad := symBodyRaw % 2
  let symBodySize := symBodyRaw + symPad
  let symEntrySize := if syms.isEmpty then 0 else 60 + symBodySize
  let mut offsets : Array Nat := #[]
  let mut curOff := 8 + symEntrySize
  for (_, data) in members do
    offsets := offsets.push curOff
    curOff := curOff + 60 + data.size + (data.size % 2)
  if !syms.isEmpty then
    out := out ++ mkArHeader "/" "0" symBodySize
    out := pushU32BE out syms.length
    for (_, mIdx) in syms do
      out := pushU32BE out (offsets.getD mIdx 0)
    for (sym, _) in syms do
      out := (out ++ sym.toUTF8).push 0
    if symPad == 1 then
      out := out.push 0
  for (name, data) in members do
    out := out ++ mkArHeader (name ++ "/") "644" data.size
    out := out ++ data
    if data.size % 2 == 1 then
      out := out.push 0x0a
  return out

/-- Convenience helper packaging a single `.o` object and its exported symbol names into a
deterministic single-member `.a` archive with a `/` symbol index. -/
def writeSingleObjAr (memberName : String) (objBytes : ByteArray)
    (exportSyms : List String) : ByteArray :=
  writeAr [(memberName, objBytes)] (exportSyms.map (·, 0))

-- Unit guards: magic, header width, mode "644", even-byte padding, and `/` symbol index.
#guard (writeAr []).extract 0 8 == "!<arch>\n".toUTF8
#guard (writeAr [("a.o", ByteArray.mk #[1, 2, 3])]).size == 8 + 60 + 3 + 1
#guard ((writeAr [("a.o", ByteArray.mk #[1, 2, 3])]).extract 68 72) ==
  ByteArray.mk #[1, 2, 3, 0x0a]
#guard ((writeAr [("a.o", ByteArray.mk #[1, 2])]).extract 48 56) ==
  "644     ".toUTF8
#guard
  let ar := writeSingleObjAr "a.o" (ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46]) ["foo"]
  -- "/" header (60) + body (4 count + 4 off + 4 "foo\0" = 12) => member starts at 8 + 72 = 80
  ar.size == 8 + 60 + 12 + 60 + 4 &&
    ar.extract 8 24 == "/               ".toUTF8 &&
    ar.extract 68 76 == ByteArray.mk #[0, 0, 0, 1, 0, 0, 0, 80] &&
    ar.extract 76 80 == "foo".toUTF8.push 0
#guard
  -- Odd symtab body ("lq_inc\0" -> 4+4+7=15) pads header size to 16 with 0x00
  let ar := writeSingleObjAr "a.o" (ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46]) ["lq_inc"]
  ar.size == 8 + 60 + 16 + 60 + 4 &&
    ar.extract 56 66 == "16        ".toUTF8 &&
    ar.extract 83 84 == ByteArray.mk #[0]

end LeanQbe.T.Asm
