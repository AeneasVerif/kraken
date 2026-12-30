/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
public meta import Lean.Elab.Command
public meta import Kraken.RISCV.GasAssembler

/-!
# Build-Time Pure-Lean RV32IMC Image Elaborator (`BioCrypto.BioImageElab`)

Provides `bio_crypto_image! [(symOrder := elf)] <name> "<source.S>" <peakStackBytes> "<sha256>"`:
1. Assembles `<src>.S` in-process using the pure-Lean `Kraken.RISCV.GasAssembler` (built on the
   kernel-verified `encode16` / `encode32` codecs — no `clang`, no temp `.o` files, no ELF parser).
2. Verifies the exact FIPS 180-4 SHA-256 digest of the linked image against `<sha256>`.
3. Partitions `.text` into instruction-aligned `BioTextRegion` chunks (`.exec` <= 64 halfwords,
   `.haltTrap`, `.inlinePool safeGcdE0Words`) and `.rodata` into 64-word chunks, and emits a pure
   kernel `@[expose] public def <name> : BioCryptoImage := ...` via `addDecl` (`0` `IO`/meta and
   `0` Kraken types in the generated kernel term).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

public section

/-- Elaborate a Baochip-1x BIO RV32IMC `.S` firmware file in-process via
`Kraken.RISCV.GasAssembler` into a pure kernel `@[expose] public def <name> : BioCryptoImage`,
verifying its linked binary SHA-256 digest. -/
syntax (name := bioCryptoImageCmd)
  "bio_crypto_image! " ("(" &"symOrder" " := " ident ") ")? ident str num str : command

/-- Elaborate a Baochip-1x BIO NIST P-256 RV32IMC `.S` firmware file in-process via
`Kraken.RISCV.GasAssembler.assembleFileWithDirs` into a pure kernel
`@[expose] public def <name> : BioCryptoImage`, verifying its linked binary SHA-256 digest. -/
syntax (name := bioP256ImageCmd)
  "bio_p256_image! " ("(" &"symOrder" " := " ident ") ")? ident str num str : command

/-- Optional modifier for `bio_pqc_image!`. -/
declare_syntax_cat bioPqcOpt
syntax "(" &"defs" " := " "[" str,* "]" ")" : bioPqcOpt
syntax "(" &"rodataSplit" " := " num ")" : bioPqcOpt
syntax "(" &"symOrder" " := " ident ")" : bioPqcOpt

/-- Elaborate a Baochip-1x BIO PQC (ML-KEM / ML-DSA) RV32IMC `.S` firmware file in-process via
`Kraken.RISCV.GasAssembler.assembleSource` into a pure kernel
`@[expose] public def <name> : BioCryptoImage`, verifying its linked binary SHA-256 digest. -/
syntax (name := bioPqcImageCmd)
  "bio_pqc_image! " bioPqcOpt* ident str num str : command

end

meta section

open Lean Elab Command

private def bioFwDir : System.FilePath :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519"

private def bioP256FwDir : System.FilePath :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P256"

private def bioPqcFwDir : System.FilePath :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Pqc"

/-! ## 1. Little-Endian `ByteArray` Helpers -/

private def readU16LE (bs : ByteArray) (off : Nat) : UInt16 :=
  bs[off]!.toUInt16 ||| (bs[off + 1]!.toUInt16 <<< 8)

private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  bs[off]!.toUInt32 |||
  (bs[off + 1]!.toUInt32 <<< 8) |||
  (bs[off + 2]!.toUInt32 <<< 16) |||
  (bs[off + 3]!.toUInt32 <<< 24)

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

/-! ## 3. Text Region & Rodata Partitioning -/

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

private def partitionTextRegions (text : ByteArray) (checkE0 : Bool := true) :
    Array ParsedRegion := Id.run do
  let n := text.size / 2
  let mut hws : Array UInt16 := Array.mkEmpty n
  for i in [:n] do
    hws := hws.push (readU16LE text (2 * i))
  let mut regions : Array ParsedRegion := #[]
  let mut curChunks : Array (Array UInt16) := #[]
  let mut curChunk : Array UInt16 := #[]
  let mut i := 0
  while i < n do
    if checkE0 && matchesE0At hws i then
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

/-! ## 4. Kernel `Expr` Builders & Command Elaborator -/

private def mkListExpr (elemTy : Expr) (elems : Array Expr) : Expr :=
  let consC := mkApp (mkConst ``List.cons [.zero]) elemTy
  let nilE := mkApp (mkConst ``List.nil [.zero]) elemTy
  elems.foldr (fun e acc => mkApp2 consC e acc) nilE

private def packHalfwordsNat (hws : Array UInt16) : Nat :=
  hws.foldr (fun hw acc => acc * 65536 + hw.toNat) 0

private def packHalfwordChunksNat (chunks : Array (Array UInt16)) : Nat × Nat :=
  chunks.foldr (fun ch (lensAcc, dataAcc) =>
    (lensAcc * 256 + ch.size, dataAcc * (65536 ^ ch.size) + packHalfwordsNat ch)) (0, 0)

private def packWords32Nat (ws : Array UInt32) : Nat :=
  ws.foldr (fun w acc => acc * 4294967296 + w.toNat) 0

private def packWord32ChunksNat (chunks : Array (Array UInt32)) : Nat × Nat :=
  chunks.foldr (fun ch (lensAcc, dataAcc) =>
    (lensAcc * 256 + ch.size, dataAcc * (4294967296 ^ ch.size) + packWords32Nat ch)) (0, 0)

private def mkBioImageExpr (imgName : String) (regions : Array ParsedRegion)
    (roChunks : Array (Array UInt32)) (textBytes padBytes rodataBytes rodataBase
    imageBytes peakStackBytes : Nat) (binSha256 : String)
    (symbols : Array (String × Nat)) : Expr :=
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let listBv32Ty := mkApp (mkConst ``List [.zero]) bv32Ty
  let regTy := mkConst ``BioTextRegion
  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let symTy := mkApp2 (mkConst ``Prod [.zero, .zero]) strTy natTy
  let regExprs := regions.map fun
    | .exec chunks =>
      let (lens, data) := packHalfwordChunksNat chunks
      mkApp (mkConst ``BioTextRegion.exec)
        (mkApp3 (mkConst ``unpackHalfwordChunks)
          (mkNatLit chunks.size) (mkNatLit lens) (mkNatLit data))
    | .haltTrap cnt =>
      mkApp (mkConst ``BioTextRegion.haltTrap) (mkNatLit cnt)
    | .inlinePoolE0 =>
      mkApp (mkConst ``BioTextRegion.inlinePool) (mkConst ``safeGcdE0Words)
  let roExpr :=
    if roChunks.isEmpty then
      mkListExpr listBv32Ty #[]
    else
      let (lens, data) := packWord32ChunksNat roChunks
      mkApp3 (mkConst ``unpackWord32Chunks)
        (mkNatLit roChunks.size) (mkNatLit lens) (mkNatLit data)
  let symExprs := symbols.map fun (nm, addr) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) strTy natTy (mkStrLit nm) (mkNatLit addr)
  mkAppN (mkConst ``BioCryptoImage.mk) #[
    mkStrLit imgName,
    mkListExpr regTy regExprs,
    roExpr,
    mkNatLit textBytes,
    mkNatLit padBytes,
    mkNatLit rodataBytes,
    mkNatLit rodataBase,
    mkNatLit imageBytes,
    mkNatLit peakStackBytes,
    mkStrLit binSha256,
    mkListExpr symTy symExprs
  ]

private def padTo4 (bs : ByteArray) : ByteArray := Id.run do
  let mut out := bs
  while out.size % 4 != 0 do
    out := out.push 0
  return out

private def emitBioImageDecl (nameId : Ident) (assembled : Kraken.RISCV.GasAssembler.AssembledImage)
    (peakStackBytes : Nat) (gotSha : String) (keepElfOrder checkE0 : Bool) : CommandElabM Unit := do
  let imgName := nameId.getId.toString
  let regions := partitionTextRegions assembled.textBytes checkE0
  let roChunks := partitionRodataChunks (padTo4 assembled.rodataBytes)
  let symbols :=
    if keepElfOrder then assembled.elfSymbols.toArray
    else assembled.symbols.toArray.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 < b.1)
  let valExpr := mkBioImageExpr imgName regions roChunks
    assembled.textBytes.size assembled.padBytes assembled.rodataBytes.size assembled.rodataBase
    assembled.imageBytes.size peakStackBytes gotSha symbols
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
  let srcPath := bioFwDir / srcName
  if !(← liftIO srcPath.pathExists) then
    throwError "bio_crypto_image!: missing firmware source {srcPath}"
  let res ← liftIO (Kraken.RISCV.GasAssembler.assembleFile srcPath (some bioFwDir))
  let assembled ← match res with
    | .ok img => pure img
    | .error err => throwError "bio_crypto_image!: {srcName}: {err}"
  if assembled.textBytes.size % 2 != 0 then
    throwError "bio_crypto_image!: {srcName} .text size {assembled.textBytes.size} is odd"
  if assembled.rodataBytes.size % 4 != 0 then
    throwError
      "bio_crypto_image!: {srcName} .rodata size {assembled.rodataBytes.size} not 4-byte aligned"
  let gotSha := sha256Hex assembled.imageBytes
  if gotSha != expectedSha then
    throwError m!"bio_crypto_image!: SHA-256 mismatch for {imgName} ({srcName}):\n" ++
      m!"  got:      {gotSha}\n  expected: {expectedSha}"
  emitBioImageDecl nameId assembled peakStackBytes gotSha keepElfOrder true

@[command_elab bioP256ImageCmd]
public def elabBioP256Image : CommandElab := fun stx => do
  let `(bioP256ImageCmd|
      bio_p256_image! $[(symOrder := $ordId?:ident)]? $nameId:ident
        $srcLit:str $stkLit:num $shaLit:str) := stx
    | throwUnsupportedSyntax
  let keepElfOrder ← match ordId?.map (·.getId.toString) with
    | none | some "sorted" => pure false
    | some "elf" => pure true
    | some other =>
      throwError "bio_p256_image!: unsupported symOrder '{other}' (expected 'sorted' or 'elf')"
  let imgName := nameId.getId.toString
  let srcName := srcLit.getString
  let peakStackBytes := stkLit.getNat
  let expectedSha := shaLit.getString
  let srcPath := bioP256FwDir / System.FilePath.mk srcName
  if !(← liftIO srcPath.pathExists) then
    throwError "bio_p256_image!: missing firmware source {srcPath}"
  let parent := srcPath.parent.getD bioP256FwDir
  let incDirs := [parent, bioP256FwDir, bioP256FwDir / "exp_comba_mul"]
  let res ← liftIO (Kraken.RISCV.GasAssembler.assembleFileWithDirs srcPath incDirs 4)
  let assembled ← match res with
    | .ok img => pure img
    | .error err => throwError "bio_p256_image!: {srcName}: {err}"
  if assembled.textBytes.size % 2 != 0 then
    throwError "bio_p256_image!: {srcName} .text size {assembled.textBytes.size} is odd"
  if assembled.rodataBytes.size % 2 != 0 then
    throwError
      "bio_p256_image!: {srcName} .rodata size {assembled.rodataBytes.size} is odd"
  let gotSha := sha256Hex assembled.imageBytes
  if gotSha != expectedSha then
    throwError m!"bio_p256_image!: SHA-256 mismatch for {imgName} ({srcName}):\n" ++
      m!"  got:      {gotSha}\n  expected: {expectedSha}"
  emitBioImageDecl nameId assembled peakStackBytes gotSha keepElfOrder false

@[command_elab bioPqcImageCmd]
public def elabBioPqcImage : CommandElab := fun stx => do
  let `(bioPqcImageCmd|
      bio_pqc_image! $opts:bioPqcOpt* $nameId:ident $srcLit:str $stkLit:num $shaLit:str) := stx
    | throwUnsupportedSyntax
  let mut keepElfOrder := false
  let mut defsList : List (String × String) := []
  let mut splitOff? : Option Nat := none
  for opt in opts do
    match opt with
    | `(bioPqcOpt| (defs := [$defLits,*])) =>
      defsList := defsList ++ (defLits.getElems.toList.map fun s => (s.getString, "1"))
    | `(bioPqcOpt| (rodataSplit := $sLit:num)) =>
      splitOff? := some sLit.getNat
    | `(bioPqcOpt| (symOrder := $ordId:ident)) =>
      match ordId.getId.toString with
      | "sorted" => keepElfOrder := false
      | "elf" => keepElfOrder := true
      | other =>
        throwError "bio_pqc_image!: unsupported symOrder '{other}' (expected 'sorted' or 'elf')"
    | _ => throwUnsupportedSyntax
  let imgName := nameId.getId.toString
  let srcName := srcLit.getString
  let peakStackBytes := stkLit.getNat
  let expectedSha := shaLit.getString
  let srcPath := bioPqcFwDir / System.FilePath.mk srcName
  if !(← liftIO srcPath.pathExists) then
    throwError "bio_pqc_image!: missing firmware source {srcPath}"
  let src ← liftIO (IO.FS.readFile srcPath)
  let assembled0 ← match Kraken.RISCV.GasAssembler.assembleSource src [] 4 defsList with
    | .ok img => pure img
    | .error err => throwError "bio_pqc_image!: {srcName}: {err}"
  let gotSha := sha256Hex assembled0.imageBytes
  if gotSha != expectedSha then
    throwError m!"bio_pqc_image!: SHA-256 mismatch for {imgName} ({srcName}):\n" ++
      m!"  got:      {gotSha}\n  expected: {expectedSha}"
  let assembled ← match splitOff? with
    | none => pure assembled0
    | some off =>
      if !assembled0.rodataBytes.isEmpty then
        throwError "bio_pqc_image!: {srcName}: rodataSplit used with non-empty .rodata"
      if off % 4 != 0 || off > assembled0.textBytes.size ||
          (assembled0.textBytes.size - off) % 4 != 0 then
        throwError "bio_pqc_image!: {srcName}: invalid rodataSplit {off}"
      pure {
        assembled0 with
        textBytes := assembled0.textBytes.extract 0 off
        padBytes := 0
        rodataBytes := assembled0.textBytes.extract off assembled0.textBytes.size
        rodataBase := off
      }
  if assembled.textBytes.size % 2 != 0 then
    throwError "bio_pqc_image!: {srcName} .text size {assembled.textBytes.size} is odd"
  if assembled.rodataBytes.size % 4 != 0 then
    throwError
      "bio_pqc_image!: {srcName} .rodata size {assembled.rodataBytes.size} not 4-byte aligned"
  emitBioImageDecl nameId assembled peakStackBytes gotSha keepElfOrder false

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
