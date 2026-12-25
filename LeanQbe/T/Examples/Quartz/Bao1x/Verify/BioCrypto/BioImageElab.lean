/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
public meta import Lean.Elab.Command

/-!
# Build-Time `clang` RV32IMC Image Elaborator (`BioCrypto.BioImageElab`)

Provides `bio_crypto_image! [(symOrder := elf)] <name> "<source.S>" <peakStackBytes> "<sha256>"`:
1. Invokes `clang --target=riscv32-unknown-elf -march=rv32imc -mno-relax -I <fwDir> -c <src>.S`
   into a unique temporary `.o` file (always cleaned up on exit).
2. Parses the ELF32 object directly in Lean (`.text`, `.rodata`, `.symtab`, `.strtab`,
   `.rela.text`) and resolves all RV32IMC relocations into flat linked bytes.
3. Verifies the exact FIPS 180-4 SHA-256 digest of the linked image against `<sha256>`.
4. Partitions `.text` into instruction-aligned `BioTextRegion` chunks (`.exec` <= 64 halfwords,
   `.haltTrap`, `.inlinePool safeGcdE0Words`) and `.rodata` into 64-word chunks, and emits a pure
   kernel `@[expose] public def <name> : BioCryptoImage := ...` via `addDecl` (`0` `IO`/meta in
   the generated kernel term).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

public section

/-- Elaborate a Baochip-1x BIO RV32IMC `.S` firmware file via `clang` into a pure kernel
`@[expose] public def <name> : BioCryptoImage`, verifying its linked binary SHA-256 digest. -/
syntax (name := bioCryptoImageCmd)
  "bio_crypto_image! " ("(" &"symOrder" " := " ident ") ")? ident str num str : command

end

meta section

open Lean Elab Command

private def bioFwDir : System.FilePath :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519"

/-! ## 1. Little-Endian `ByteArray` Helpers -/

private def readU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  bs[off]!.toUInt16 ||| (bs[off + 1]!.toUInt16 <<< 8)

private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  bs[off]!.toUInt32 |||
  (bs[off + 1]!.toUInt32 <<< 8) |||
  (bs[off + 2]!.toUInt32 <<< 16) |||
  (bs[off + 3]!.toUInt32 <<< 24)

private def readI32LE (bs : ByteArray) (off : Nat) : Int :=
  let u := (readU32LE bs off).toNat
  if u >= 0x80000000 then (u : Int) - 0x100000000 else (u : Int)

private def writeU16LE (bs : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  let bs := bs.set! off (v &&& 0xFF).toUInt8
  bs.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8

private def writeU32LE (bs : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let bs := bs.set! off (v &&& 0xFF).toUInt8
  let bs := bs.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let bs := bs.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
  bs.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8

private def readCString (bs : ByteArray) (off : Nat) : String := Id.run do
  let mut i := off
  while i < bs.size && bs[i]! != 0 do
    i := i + 1
  return String.fromUTF8! (bs.extract off i)

private def intToU32 (x : Int) : UInt32 :=
  UInt32.ofNat (Int.emod x 0x100000000).toNat

/-! ## 2. Pure Lean FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  (bs[off]!.toUInt32 <<< 24) |||
  (bs[off + 1]!.toUInt32 <<< 16) |||
  (bs[off + 2]!.toUInt32 <<< 8) |||
  bs[off + 3]!.toUInt32

private def hexChar (n : UInt32) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + n.toNat - 10)

private def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let rem := (msg.size + 1) % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  let mut pad := ByteArray.emptyWithCapacity (msg.size + 1 + zeros + 8)
  pad := pad ++ msg
  pad := pad.push 0x80
  for _ in [:zeros] do
    pad := pad.push 0
  for k in [:8] do
    pad := pad.push ((bitLen >>> ((7 - k) * 8).toUInt64) &&& 0xFF).toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w : Array UInt32 := Array.replicate 64 0
  let nBlocks := pad.size / 64
  for blk in [:nBlocks] do
    let base := blk * 64
    for i in [:16] do
      w := w.set! i (readU32BE pad (base + i * 4))
    for i in [16:64] do
      let x := w[i - 15]!
      let y := w[i - 2]!
      let s0 := (rotr32 x 7) ^^^ (rotr32 x 18) ^^^ (x >>> 3)
      let s1 := (rotr32 y 17) ^^^ (rotr32 y 19) ^^^ (y >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + S1 + ch + sha256K[i]! + w[i]!
      let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := S0 + maj
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  let mut out := ""
  for word in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    for shift in #[28, 24, 20, 16, 12, 8, 4, 0] do
      out := out.push (hexChar ((word >>> shift) &&& 0xF))
  return out

/-! ## 3. ELF32 Parser & RV32IMC Relocation Resolver -/

private structure ElfShdr where
  nameOff : Nat
  offset  : Nat
  size    : Nat
  deriving Inhabited

private structure ParsedBioElf where
  text       : ByteArray
  rodata     : ByteArray
  padBytes   : Nat
  rodataBase : Nat
  imageBytes : ByteArray
  symbols    : Array (String × Nat)

private def parseAndLinkBioElf (srcName : String) (data : ByteArray) :
    Except String ParsedBioElf := do
  if data.size < 52 then
    throw s!"{srcName}: ELF object too short ({data.size} B)"
  if data[0]! != 0x7f || data[1]! != 0x45 || data[2]! != 0x4c || data[3]! != 0x46 then
    throw s!"{srcName}: invalid ELF magic"
  if data[4]! != 1 || data[5]! != 1 then
    throw s!"{srcName}: expected ELF32 little-endian object"
  let shoff := (readU32LE data 32).toNat
  let shentsize := (readU16LE data 46).toNat
  let shnum := (readU16LE data 48).toNat
  let shstrndx := (readU16LE data 50).toNat
  if shstrndx >= shnum || shoff + shnum * shentsize > data.size then
    throw s!"{srcName}: truncated ELF section header table"
  let mut sections : Array ElfShdr := Array.mkEmpty shnum
  for i in [:shnum] do
    let b := shoff + i * shentsize
    sections := sections.push {
      nameOff := (readU32LE data b).toNat
      offset := (readU32LE data (b + 16)).toNat
      size := (readU32LE data (b + 20)).toNat
    }
  let shstrOff := sections[shstrndx]!.offset
  let findSec (target : String) : Option (Nat × ElfShdr) := Id.run do
    for i in [:sections.size] do
      let sh := sections[i]!
      if readCString data (shstrOff + sh.nameOff) == target then
        return some (i, sh)
    return none
  let some (_, textSh) := findSec ".text" | throw s!"{srcName}: missing .text section"
  let some (_, symSh) := findSec ".symtab" | throw s!"{srcName}: missing .symtab section"
  let some (_, strSh) := findSec ".strtab" | throw s!"{srcName}: missing .strtab section"
  let mut text := data.extract textSh.offset (textSh.offset + textSh.size)
  let codeEnd := text.size
  let (rodata, rodataIdx, rodataBase, padBytes) :=
    match findSec ".rodata" with
    | some (idx, roSh) =>
      if roSh.size > 0 then
        let ro := data.extract roSh.offset (roSh.offset + roSh.size)
        let roBase := ((codeEnd + 3) / 4) * 4
        (ro, some idx, roBase, roBase - codeEnd)
      else (ByteArray.empty, none, 0, 0)
    | none => (ByteArray.empty, none, 0, 0)
  let nSyms := symSh.size / 16
  let mut symAddrs : Array Nat := Array.mkEmpty nSyms
  let mut symList : Array (String × Nat) := #[]
  for i in [:nSyms] do
    let b := symSh.offset + i * 16
    let sn := (readU32LE data b).toNat
    let sv := (readU32LE data (b + 4)).toNat
    let sx := (readU16LE data (b + 14)).toNat
    let nm := readCString data (strSh.offset + sn)
    let addr := sv + if rodataIdx == some sx then rodataBase else 0
    symAddrs := symAddrs.push addr
    if !nm.isEmpty && !nm.startsWith "$" && !nm.startsWith ".L" then
      match symList.findIdx? (fun p => p.1 == nm) with
      | some idx => symList := symList.set! idx (nm, addr)
      | none => symList := symList.push (nm, addr)
  if let some (_, relaSh) := findSec ".rela.text" then
    let nRela := relaSh.size / 12
    for i in [:nRela] do
      let b := relaSh.offset + i * 12
      let rOff := (readU32LE data b).toNat
      let rInfo := (readU32LE data (b + 4)).toNat
      let rAdd := readI32LE data (b + 8)
      let rType := rInfo &&& 0xFF
      let rSym := rInfo >>> 8
      if rSym >= symAddrs.size then
        throw s!"{srcName}: relocation symbol index {rSym} out of range"
      let target : Int := (symAddrs[rSym]! : Int) + rAdd
      let d : Int := target - (rOff : Int)
      let dU := intToU32 d
      let tU := intToU32 target
      match rType with
      | 19 =>
        let hi20 : UInt32 := ((dU + 0x800) >>> 12) &&& (0xFFFFF : UInt32)
        let lo12 : UInt32 := dU &&& (0xFFF : UInt32)
        let i0 := readU32LE text rOff
        let i1 := readU32LE text (rOff + 4)
        text := writeU32LE text rOff ((i0 &&& (0xFFF : UInt32)) ||| (hi20 <<< 12))
        text := writeU32LE text (rOff + 4) ((i1 &&& (0xFFFFF : UInt32)) ||| (lo12 <<< 20))
      | 17 =>
        let imm : UInt32 :=
          (((dU >>> 20) &&& 1) <<< 31) |||
          (((dU >>> 1) &&& 0x3FF) <<< 21) |||
          (((dU >>> 11) &&& 1) <<< 20) |||
          (((dU >>> 12) &&& 0xFF) <<< 12)
        let insn := readU32LE text rOff
        text := writeU32LE text rOff ((insn &&& (0xFFF : UInt32)) ||| imm)
      | 16 =>
        let imm : UInt32 :=
          (((dU >>> 12) &&& 1) <<< 31) |||
          (((dU >>> 5) &&& 0x3F) <<< 25) |||
          (((dU >>> 1) &&& 0xF) <<< 8) |||
          (((dU >>> 11) &&& 1) <<< 7)
        let insn := readU32LE text rOff
        text := writeU32LE text rOff ((insn &&& (0x01FFF07F : UInt32)) ||| imm)
      | 45 =>
        let imm : UInt16 := (
          (((dU >>> 11) &&& 1) <<< 12) |||
          (((dU >>> 4) &&& 1) <<< 11) |||
          (((dU >>> 8) &&& 3) <<< 9) |||
          (((dU >>> 10) &&& 1) <<< 8) |||
          (((dU >>> 6) &&& 1) <<< 7) |||
          (((dU >>> 7) &&& 1) <<< 6) |||
          (((dU >>> 1) &&& 7) <<< 3) |||
          (((dU >>> 5) &&& 1) <<< 2)).toUInt16
        let insn := readU16LE text rOff
        text := writeU16LE text rOff ((insn &&& (0xE003 : UInt16)) ||| imm)
      | 44 =>
        let imm : UInt16 := (
          (((dU >>> 8) &&& 1) <<< 12) |||
          (((dU >>> 3) &&& 3) <<< 10) |||
          (((dU >>> 6) &&& 3) <<< 5) |||
          (((dU >>> 1) &&& 3) <<< 3) |||
          (((dU >>> 5) &&& 1) <<< 2)).toUInt16
        let insn := readU16LE text rOff
        text := writeU16LE text rOff ((insn &&& (0xE383 : UInt16)) ||| imm)
      | 26 =>
        let hi20 : UInt32 := ((tU + 0x800) >>> 12) &&& (0xFFFFF : UInt32)
        let insn := readU32LE text rOff
        text := writeU32LE text rOff ((insn &&& (0xFFF : UInt32)) ||| (hi20 <<< 12))
      | 27 =>
        let lo12 : UInt32 := tU &&& (0xFFF : UInt32)
        let insn := readU32LE text rOff
        text := writeU32LE text rOff ((insn &&& (0xFFFFF : UInt32)) ||| (lo12 <<< 20))
      | 43 | 51 => pure ()
      | other => throw s!"{srcName}: unhandled RISC-V relocation type {other} at {rOff}"
  let mut img := text
  for _ in [:padBytes] do
    img := img.push 0
  img := img ++ rodata
  while img.size % 4 != 0 do
    img := img.push 0
  return { text, rodata, padBytes, rodataBase, imageBytes := img, symbols := symList }

/-! ## 4. Text Region & Rodata Partitioning -/

private def safeGcdE0Halfwords : Array UInt16 := #[
  0x2099, 0x7502, 0x9e23, 0xa0f9, 0x2595, 0x1d13, 0x8f3f, 0xa8c6,
  0x5242, 0x05ac, 0x8938, 0x6c6c, 0x0615, 0x4177, 0x08b2, 0x2765
]

private inductive ParsedRegion where
  | exec (chunks : Array (Array UInt16))
  | haltTrap (count : Nat)
  | inlinePoolE0

private def matchesE0At (hws : Array UInt16) (i : Nat) : Bool := Id.run do
  if i + 16 > hws.size then
    return false
  for k in [:16] do
    if hws[i + k]! != safeGcdE0Halfwords[k]! then
      return false
  return true

private def partitionTextRegions (text : ByteArray) : Array ParsedRegion := Id.run do
  let n := text.size / 2
  let mut hws : Array UInt16 := Array.mkEmpty n
  for i in [:n] do
    hws := hws.push (readU16LE text (2 * i))
  let mut regions : Array ParsedRegion := #[]
  let mut curChunks : Array (Array UInt16) := #[]
  let mut curChunk : Array UInt16 := #[]
  let mut i := 0
  while i < n do
    if matchesE0At hws i then
      if !curChunk.isEmpty then
        curChunks := curChunks.push curChunk
        curChunk := #[]
      if !curChunks.isEmpty then
        regions := regions.push (.exec curChunks)
        curChunks := #[]
      regions := regions.push .inlinePoolE0
      i := i + 16
    else if hws[i]! == 0 then
      if !curChunk.isEmpty then
        curChunks := curChunks.push curChunk
        curChunk := #[]
      if !curChunks.isEmpty then
        regions := regions.push (.exec curChunks)
        curChunks := #[]
      let mut cnt := 0
      while i < n && hws[i]! == 0 do
        cnt := cnt + 1
        i := i + 1
      regions := regions.push (.haltTrap cnt)
    else
      let step := if (hws[i]! &&& 3) == 3 && i + 2 <= n then 2 else 1
      if curChunk.size + step > 64 then
        curChunks := curChunks.push curChunk
        curChunk := #[]
      for k in [:step] do
        curChunk := curChunk.push hws[i + k]!
      i := i + step
  if !curChunk.isEmpty then
    curChunks := curChunks.push curChunk
  if !curChunks.isEmpty then
    regions := regions.push (.exec curChunks)
  return regions

private def partitionRodataChunks (rodata : ByteArray) : Array (Array UInt32) := Id.run do
  let n := rodata.size / 4
  if n == 0 then
    return #[]
  let mut chunks : Array (Array UInt32) := #[]
  let mut i := 0
  while i < n do
    let lim := min (i + 64) n
    let mut ch : Array UInt32 := Array.mkEmpty (lim - i)
    for j in [i:lim] do
      ch := ch.push (readU32LE rodata (4 * j))
    chunks := chunks.push ch
    i := lim
  return chunks

/-! ## 5. Kernel `Expr` Builders & Command Elaborator -/

private def mkListExpr (elemTy : Expr) (elems : Array Expr) : Expr :=
  let consC := mkApp (mkConst ``List.cons [.zero]) elemTy
  let nilE := mkApp (mkConst ``List.nil [.zero]) elemTy
  elems.foldr (fun e acc => mkApp2 consC e acc) nilE

private def mkBioImageExpr (imgName : String) (regions : Array ParsedRegion)
    (roChunks : Array (Array UInt32)) (textBytes padBytes rodataBytes rodataBase
    imageBytes peakStackBytes : Nat) (binSha256 : String)
    (symbols : Array (String × Nat)) : Expr :=
  let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16)
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let listBv16Ty := mkApp (mkConst ``List [.zero]) bv16Ty
  let listBv32Ty := mkApp (mkConst ``List [.zero]) bv32Ty
  let regTy := mkConst ``BioTextRegion
  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let symTy := mkApp2 (mkConst ``Prod [.zero, .zero]) strTy natTy
  let mkBv16 (hw : UInt16) : Expr :=
    mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit hw.toNat)
  let mkBv32 (w : UInt32) : Expr :=
    mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit w.toNat)
  let regExprs := regions.map fun
    | .exec chunks =>
      let chunkExprs := chunks.map fun ch => mkListExpr bv16Ty (ch.map mkBv16)
      mkApp (mkConst ``BioTextRegion.exec) (mkListExpr listBv16Ty chunkExprs)
    | .haltTrap cnt =>
      mkApp (mkConst ``BioTextRegion.haltTrap) (mkNatLit cnt)
    | .inlinePoolE0 =>
      mkApp (mkConst ``BioTextRegion.inlinePool) (mkConst ``safeGcdE0Words)
  let roExprs := roChunks.map fun ch => mkListExpr bv32Ty (ch.map mkBv32)
  let symExprs := symbols.map fun (nm, addr) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) strTy natTy (mkStrLit nm) (mkNatLit addr)
  mkAppN (mkConst ``BioCryptoImage.mk) #[
    mkStrLit imgName,
    mkListExpr regTy regExprs,
    mkListExpr listBv32Ty roExprs,
    mkNatLit textBytes,
    mkNatLit padBytes,
    mkNatLit rodataBytes,
    mkNatLit rodataBase,
    mkNatLit imageBytes,
    mkNatLit peakStackBytes,
    mkStrLit binSha256,
    mkListExpr symTy symExprs
  ]

private def compileBioAsmToElf (imgName srcName : String) : IO ByteArray := do
  let srcPath := bioFwDir / srcName
  if !(← srcPath.pathExists) then
    throw <| IO.userError s!"bio_crypto_image!: missing firmware source {srcPath}"
  let nonce ← IO.monoNanosNow
  let objPath : System.FilePath := s!"/tmp/leanqbe_bio_{imgName}_{nonce}.o"
  let cleanup : IO Unit := do
    try IO.FS.removeFile objPath catch _ => pure ()
  try
    let out ← IO.Process.output {
      cmd := "clang"
      args := #[
        "--target=riscv32-unknown-elf",
        "-march=rv32imc",
        "-mno-relax",
        "-I", bioFwDir.toString,
        "-c", srcPath.toString,
        "-o", objPath.toString
      ]
    }
    if out.exitCode != 0 then
      throw <| IO.userError
        s!"bio_crypto_image!: clang failed on {srcName} (exit {out.exitCode}):\n{out.stderr}"
    IO.FS.readBinFile objPath
  finally
    cleanup

@[command_elab bioCryptoImageCmd]
public def elabBioCryptoImage : CommandElab := fun stx => do
  let `(bioCryptoImageCmd|
      bio_crypto_image! $[(symOrder := $ordId?:ident)]? $nameId:ident
        $srcLit:str $stkLit:num $shaLit:str) := stx
    | throwUnsupportedSyntax
  let keepElfOrder ← match ordId?.map (·.getId.toString) with
    | none | some "sorted" => pure false
    | some "elf" => pure true
    | some other =>
      throwError "bio_crypto_image!: unsupported symOrder '{other}' (expected 'sorted' or 'elf')"
  let imgName := nameId.getId.toString
  let srcName := srcLit.getString
  let peakStackBytes := stkLit.getNat
  let expectedSha := shaLit.getString
  let objBytes ← liftIO <| compileBioAsmToElf imgName srcName
  let parsed ← match parseAndLinkBioElf srcName objBytes with
    | .ok p => pure p
    | .error err => throwError "bio_crypto_image!: {err}"
  if parsed.text.size % 2 != 0 then
    throwError "bio_crypto_image!: {srcName} .text size {parsed.text.size} is odd"
  if parsed.rodata.size % 4 != 0 then
    throwError "bio_crypto_image!: {srcName} .rodata size {parsed.rodata.size} not 4-byte aligned"
  let gotSha := sha256Hex parsed.imageBytes
  if gotSha != expectedSha then
    throwError m!"bio_crypto_image!: SHA-256 mismatch for {imgName} ({srcName}):\n" ++
      m!"  got:      {gotSha}\n  expected: {expectedSha}"
  let regions := partitionTextRegions parsed.text
  let roChunks := partitionRodataChunks parsed.rodata
  let symbols :=
    if keepElfOrder then parsed.symbols
    else parsed.symbols.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 < b.1)
  let valExpr := mkBioImageExpr imgName regions roChunks
    parsed.text.size parsed.padBytes parsed.rodata.size parsed.rodataBase
    parsed.imageBytes.size peakStackBytes gotSha symbols
  let fullName := (← getCurrNamespace) ++ nameId.getId
  liftCoreM do
    let decl : Declaration := .defnDecl {
      name := fullName
      levelParams := []
      type := mkConst ``BioCryptoImage
      value := valExpr
      hints := .regular (getMaxHeight (← getEnv) valExpr + 1)
      safety := .safe
    }
    withExporting do
      addDecl decl (forceExpose := true)
      compileDecl decl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
