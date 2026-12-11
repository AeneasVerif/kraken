/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
import LeanQbe.T.Examples.Crypto.Sha256.Spec

/-!
# Baochip-1x BIO Netlist Fail-Closed Loader (`BioNetlistLocate`)

Tier-1, architecture-independent `IO` loader for the external Baochip-1x BIO (`bio_bdma`)
gate-level netlist (`bio_netlist_redacted.v`) and its four non-public companions
(`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`).

## Lookup order
1. If `BAOCHIP_BIO_NETLIST_DIR` is set and non-empty, read from `$BAOCHIP_BIO_NETLIST_DIR/<name>`.
2. Otherwise, fall back to the repository path under
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/<name>` (probing both `../LeanQbe/...` from
   `tier1/` and `LeanQbe/...` from the repository root, matching `Sha256Attest.locateNetlistAsset`).

## Fail-closed invariants
- `readBioNetlist` refuses the checked-in one-line placeholder with an actionable error explaining
  that the file is the placeholder and directing the caller to set `BAOCHIP_BIO_NETLIST_DIR`.
- Both `readBioNetlist` and `readBioCompanion` enforce exact byte size and (unless `checkSha :=
  false` on `readBioNetlist`) exact SHA-256 digest against the Tier-0 pins in `BioArtifacts`.
- SHA-256 is computed in-process in pure Lean (`sha256ByteArray`) reusing the FIPS 180-4 round
  constants (`KList`) and IV (`H0`) from `LeanQbe.T.Examples.Crypto.Sha256.Spec`, with zero
  external CLI dependencies. This runtime check is an operational fail-closed integrity guard
  (not a kernel proof term); Layer-0 / Layer-6 formal digest theorems should additionally attest
  the loaded bytes via `Sha256Attest.attestSha256File` (verified x86-64 `sha256HashProc`).
-/

set_option autoImplicit false

namespace BioNetlistLocate

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts

/-! ## 1. Pure-Lean Streaming FIPS 180-4 SHA-256 over `ByteArray` -/

private def sha256KArr : Array UInt32 :=
  (LeanQbe.T.Examples.Crypto.Sha256.KList.map fun w => w.toNat.toUInt32).toArray

private def sha256H0Arr : Array UInt32 :=
  (LeanQbe.T.Examples.Crypto.Sha256.H0.toWords.map fun w => w.toNat.toUInt32).toArray

@[inline] private def rotr32 (x k : UInt32) : UInt32 :=
  (x >>> k) ||| (x <<< (32 - k))

@[inline] private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  ((bs.get! off).toUInt32 <<< 24) |||
  ((bs.get! (off + 1)).toUInt32 <<< 16) |||
  ((bs.get! (off + 2)).toUInt32 <<< 8) |||
  (bs.get! (off + 3)).toUInt32

private def compressBlock (st : Array UInt32) (wBuf : Array UInt32) (src : ByteArray)
    (off : Nat) : Array UInt32 × Array UInt32 := Id.run do
  let kArr := sha256KArr
  let mut w := wBuf
  for i in [0:16] do
    w := w.set! i (readBE32 src (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let w2 := w[i - 2]!
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := st[0]!
  let mut b := st[1]!
  let mut c := st[2]!
  let mut d := st[3]!
  let mut e := st[4]!
  let mut f := st[5]!
  let mut g := st[6]!
  let mut h := st[7]!
  for i in [0:64] do
    let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + bigS1 + ch + kArr[i]! + w[i]!
    let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := bigS0 + maj
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  let st' := #[
    st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d,
    st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h
  ]
  return (st', w)

private def pushBE32 (out : ByteArray) (w : UInt32) : ByteArray :=
  let out := out.push ((w >>> 24) &&& 0xff).toUInt8
  let out := out.push ((w >>> 16) &&& 0xff).toUInt8
  let out := out.push ((w >>> 8) &&& 0xff).toUInt8
  out.push (w &&& 0xff).toUInt8

private def byteToHex2 (b : UInt8) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

public section

/-- Compute the 32-byte FIPS 180-4 SHA-256 digest of `data` in pure Lean (streaming 64-byte blocks,
zero full-buffer copy, reusing `Sha256.H0` and `Sha256.KList`). -/
def sha256ByteArray (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let fullBlocks := n / 64
  let rem := n % 64
  let mut st := sha256H0Arr
  let mut wBuf : Array UInt32 := Array.replicate 64 0
  for blk in [0:fullBlocks] do
    let (st', w') := compressBlock st wBuf data (blk * 64)
    st := st'
    wBuf := w'
  let tailBlocks := if rem < 56 then 1 else 2
  let tailLen := tailBlocks * 64
  let mut tail := ByteArray.mk (Array.replicate tailLen 0)
  let baseOff := fullBlocks * 64
  for i in [0:rem] do
    tail := tail.set! i (data.get! (baseOff + i))
  tail := tail.set! rem 0x80
  let bitLen : UInt64 := n.toUInt64 * 8
  let lenOff := tailLen - 8
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    tail := tail.set! (lenOff + i) ((bitLen >>> shift) &&& 0xff).toUInt8
  for tb in [0:tailBlocks] do
    let (st', w') := compressBlock st wBuf tail (tb * 64)
    st := st'
    wBuf := w'
  let mut digest := ByteArray.emptyWithCapacity 32
  for i in [0:8] do
    digest := pushBE32 digest st[i]!
  return digest

/-- Format a `ByteArray` as lowercase hexadecimal. -/
def bytesToHex (ba : ByteArray) : String :=
  String.join (ba.toList.map byteToHex2)

/-- Compute the 64-character lowercase hexadecimal SHA-256 digest of `data`. -/
def sha256Hex (data : ByteArray) : String :=
  bytesToHex (sha256ByteArray data)

/-! ## 2. Path Resolution -/

/-- Read `BAOCHIP_BIO_NETLIST_DIR` from the environment (`none` if unset or empty). -/
def bioExternalDir : IO (Option System.FilePath) := do
  match ← IO.getEnv bioEnvDirVar with
  | some s =>
    if s.isEmpty then return none else return some (System.FilePath.mk s)
  | none => return none

/-- Probe repository-relative paths under `Bio/Netlist/` (supporting both `tier1/` and repo-root
working directories, matching `Sha256Attest.locateNetlistAsset`). -/
def locateBioRepoAsset (fileName : String) : IO (Option System.FilePath) := do
  let rel := s!"{bioNetlistRepoDirRelPath}/{fileName}"
  let cands : List System.FilePath :=
    [ System.FilePath.mk s!"../{rel}"
    , System.FilePath.mk rel ]
  for p in cands do
    if ← p.pathExists then return some p
  return none

/-- Resolve the BIO gate-level netlist path: `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v`
when `BAOCHIP_BIO_NETLIST_DIR` is set, otherwise the in-repo path
`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v`. -/
def bioNetlistPath : IO System.FilePath := do
  if let some dir ← bioExternalDir then
    return dir / bioNetlistFileName
  if let some p ← locateBioRepoAsset bioNetlistFileName then
    return p
  return System.FilePath.mk bioNetlistRepoRelPath

/-- Resolve a non-public BIO companion file path (fails closed on unknown companion names). -/
def bioCompanionPath (name : String) : IO System.FilePath := do
  let some _ := lookupBioCompanionPin name
    | let valid := String.intercalate ", " (bioCompanionPins.map (·.name))
      throw <| IO.userError
        s!"BioNetlistLocate: unknown BIO companion `{name}` (expected one of: {valid})"
  if let some dir ← bioExternalDir then
    return dir / name
  if let some p ← locateBioRepoAsset name then
    return p
  return System.FilePath.mk s!"{bioNetlistRepoDirRelPath}/{name}"

/-! ## 3. Fail-Closed Validation & Readers -/

/-- Pure fail-closed validation of candidate BIO netlist bytes against placeholder detection,
expected byte size, and (when `checkSha = true`) pinned SHA-256. -/
def validateBioNetlistBytes (sourceLabel : String) (bytes : ByteArray)
    (checkSha : Bool := true) : Except String ByteArray := do
  if isPlaceholderBytes bytes then
    .error <|
      s!"BioNetlistLocate: `{sourceLabel}` is the placeholder, not the BIO netlist; " ++
      s!"set {bioEnvDirVar}=<dir containing {bioNetlistFileName} and its 4 companions> " ++
      s!"(expected {bioNetlistSize} bytes, sha256 {bioNetlistSha256}); " ++
      s!"see {bioNetlistRepoDirRelPath}/README.md. NEVER commit the real netlist."
  if bytes.size != bioNetlistSize then
    .error <|
      s!"BioNetlistLocate: `{sourceLabel}` has unexpected size {bytes.size} bytes " ++
      s!"(expected {bioNetlistSize} bytes for {bioNetlistFileName}; " ++
      s!"set {bioEnvDirVar} to the real netlist directory)"
  if checkSha then
    let got := sha256Hex bytes
    if got != bioNetlistSha256 then
      .error <|
        s!"BioNetlistLocate: `{sourceLabel}` SHA-256 mismatch: got {got}, " ++
        s!"expected {bioNetlistSha256}"
  .ok bytes

/-- Pure fail-closed validation of a non-public BIO companion file against its `BioArtifactPin`. -/
def validateBioCompanionBytes (pin : BioArtifactPin) (sourceLabel : String) (bytes : ByteArray)
    (checkSha : Bool := true) : Except String ByteArray := do
  if isPlaceholderBytes bytes then
    .error <|
      s!"BioNetlistLocate: `{sourceLabel}` contains a placeholder marker instead of " ++
      s!"companion `{pin.name}`; set {bioEnvDirVar}."
  if bytes.size != pin.byteSize then
    .error <|
      s!"BioNetlistLocate: companion `{pin.name}` at `{sourceLabel}` has unexpected size " ++
      s!"{bytes.size} bytes (expected {pin.byteSize} bytes)"
  if checkSha then
    let got := sha256Hex bytes
    if got != pin.sha256Hex then
      .error <|
        s!"BioNetlistLocate: companion `{pin.name}` at `{sourceLabel}` SHA-256 mismatch: " ++
        s!"got {got}, expected {pin.sha256Hex}"
  .ok bytes

/-- Read and validate the Baochip-1x BIO gate-level netlist (`bio_netlist_redacted.v`).
Fails closed with an actionable error on a missing file, the checked-in placeholder, a wrong
byte size, or (when `checkSha := true`) a SHA-256 mismatch. -/
def readBioNetlist (checkSha : Bool := true) : IO ByteArray := do
  let path ← bioNetlistPath
  unless ← path.pathExists do
    throw <| IO.userError <|
      s!"BioNetlistLocate: `{path}` does not exist; set {bioEnvDirVar}=<dir containing " ++
      s!"{bioNetlistFileName} and its 4 companions> (expected {bioNetlistSize} bytes, " ++
      s!"sha256 {bioNetlistSha256})"
  let bytes ← IO.FS.readBinFile path
  IO.ofExcept (validateBioNetlistBytes path.toString bytes checkSha)

/-- Read and validate one of the four non-public BIO companion files (`stdcells_rtl.v`,
`mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`). Always checks exact byte size
and pinned SHA-256. -/
def readBioCompanion (name : String) : IO ByteArray := do
  let some pin := lookupBioCompanionPin name
    | let valid := String.intercalate ", " (bioCompanionPins.map (·.name))
      throw <| IO.userError
        s!"BioNetlistLocate: unknown BIO companion `{name}` (expected one of: {valid})"
  let path ← bioCompanionPath name
  unless ← path.pathExists do
    throw <| IO.userError <|
      s!"BioNetlistLocate: non-public companion `{name}` not found at `{path}`; " ++
      s!"set {bioEnvDirVar}=<dir containing {bioNetlistFileName} and its 4 companions> " ++
      s!"(expected {pin.byteSize} bytes, sha256 {pin.sha256Hex})"
  let bytes ← IO.FS.readBinFile path
  IO.ofExcept (validateBioCompanionBytes pin path.toString bytes true)

end

end BioNetlistLocate

namespace Bao1xBioNetlist
public section
export BioNetlistLocate (
  sha256ByteArray
  bytesToHex
  sha256Hex
  bioExternalDir
  locateBioRepoAsset
  bioNetlistPath
  bioCompanionPath
  validateBioNetlistBytes
  validateBioCompanionBytes
  readBioNetlist
  readBioCompanion
)
end
end Bao1xBioNetlist
