module

public import LeanQbeNative

/-!
# Runtime Procedure Adapter for `LeanQbeNative` (`LeanQbeNative.Run` / `LeanQbe.NativeRun`)

Zero-extern, `Init`-plus-`LeanQbeNative`-only adapter bridging portable image descriptors
(`ImageDesc`, matching `LeanQbe.T.Native.CodeImage`) and procedure descriptors (`ProcDesc`,
matching `LeanQbe.T.Native.VerifiedProc`) to `LeanQbe.Native.Code.load` and `Code.run`.

- **Zero `@[extern]`, zero `unsafe`, zero `axiom`:** all OS syscalls stay strictly inside
  `LeanQbeNative` (untouched at `<= 40` C lines).
- **Zero root-package collision:** lives under top-level module root `LeanQbeNative.*` while
  keeping `namespace LeanQbe.NativeRun`.
- **Compact hex image decoding:** `hexEncode`, `hexDecode?`, `hexDecode`, and `ImageDesc.ofHex`
  match `LeanQbe.T.Native.VerifiedImage` byte-for-byte.
- **Safe arena dispatch:** `mkCallBufs`, `LoadedImage`, `LoadedProc`, and `runNative` build
  fresh page-aligned input + zero-filled work buffers and dispatch via `Code.run` so
  `Result.read` can never escape the mapped arena.
-/

set_option autoImplicit false

public section

namespace LeanQbe.NativeRun

open LeanQbe.Native

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"native_run: {msg}")

/-! ## 1. Compact Hex Byte Codec -/

/-- Lowercase hexadecimal character for a 4-bit nibble (`n % 16`). -/
def hexNibble (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Decode a single ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`). -/
def hexDigitVal? (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else if 65 ≤ v && v ≤ 70 then some (v - 55)
  else none

/-- Encode `bs` as a compact lowercase hexadecimal string (2 chars per byte). -/
def hexEncode (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [:bs.size] do
    let b := (bs.get! i).toNat
    chars := chars.push (hexNibble (b / 16))
    chars := chars.push (hexNibble (b % 16))
  return String.ofList chars.toList

/-- Checked hexadecimal decoder: returns `none` on odd length or any non-hex character. -/
def hexDecode? (s : String) : Option ByteArray :=
  let rec go (cs : List Char) (acc : ByteArray) : Option ByteArray :=
    match cs with
    | [] => some acc
    | [_] => none
    | hi :: lo :: rest =>
      match hexDigitVal? hi, hexDigitVal? lo with
      | some h, some l => go rest (acc.push (UInt8.ofNat (h * 16 + l)))
      | _, _ => none
  go s.toList (ByteArray.emptyWithCapacity (s.length / 2))

/-- Total hexadecimal decoder: returns `ByteArray.empty` when `s` is invalid hex. -/
def hexDecode (s : String) : ByteArray :=
  (hexDecode? s).getD ByteArray.empty

/-! ## 2. Portable Runtime Image & Procedure Descriptors -/

/-- Runtime mirror of `LeanQbe.T.Native.CodeImage` (OS-neutral, digest-free). -/
structure ImageDesc where
  arch : Arch
  text : ByteArray
  entries : List (String × Nat)
  deriving Inhabited

/-- Look up the byte offset of an exported symbol in `img.entries`. -/
def ImageDesc.entry? (img : ImageDesc) (name : String) : Option Nat :=
  (img.entries.find? (fun p => p.1 == name)).map Prod.snd

/-- Construct an `ImageDesc` from a compact hex literal string. -/
def ImageDesc.ofHex (arch : Arch) (hex : String) (entries : List (String × Nat)) : ImageDesc :=
  { arch, text := hexDecode hex, entries }

/-- Checked constructor from a hex string; fails with `none` if `hex` is malformed. -/
def ImageDesc.ofHex? (arch : Arch) (hex : String) (entries : List (String × Nat)) :
    Option ImageDesc :=
  (hexDecode? hex).map fun text => { arch, text, entries }

private def entryNamesNodup : List (String × Nat) → Bool
  | [] => true
  | (nm, _) :: rest => !(rest.any fun p => p.1 == nm) && entryNamesNodup rest

/-- Structural well-formedness check matching `LeanQbe.T.Native.CodeImage.checkValid`:
non-empty `.text` under `2^63`, every entry offset strictly in bounds, and distinct names. -/
def ImageDesc.checkValid (img : ImageDesc) : Bool :=
  !img.text.isEmpty &&
  img.text.size < 2 ^ 63 &&
  img.entries.all (fun p => p.2 < img.text.size) &&
  entryNamesNodup img.entries

/-- Check that `abi` uses at most 6 register arguments and only valid buffer indices. -/
def abiWellFormed (abi : Array Arg) (numBufs : Nat) : Bool :=
  abi.size ≤ 6 &&
  abi.all fun
    | .imm _ => true
    | .ptr i => i < numBufs
    | .len i => i < numBufs

/-- Build arena `Buf` descriptors: initialized input buffers followed by zeroed scratch buffers. -/
def mkCallBufs (inputs : Array ByteArray) (work : Array Nat := #[]) : Array Buf :=
  (inputs.map fun bs => { init := bs }) ++ (work.map fun n => { zeros := n })

/-! ## 3. Loaded Images, Loaded Procedures, & `runNative` -/

/-- A validated, W^X-loaded executable image paired with its symbol table. -/
structure LoadedImage where
  image : ImageDesc
  code : Code

/-- Validate `img` and load its machine-code bytes into read-execute memory via `Code.load`. -/
def ImageDesc.load (img : ImageDesc) : IO LoadedImage := do
  unless img.checkValid do
    fail "invalid code image (empty text, out-of-bounds entry, or duplicate entry names)"
  let code ← Code.load img.arch img.text
  return { image := img, code }

/-- Resolve a named entry point to its byte offset inside `li.image.text`. -/
def LoadedImage.entryOffset (li : LoadedImage) (entry : String) : IO Nat := do
  match li.image.entry? entry with
  | some off => return off
  | none => fail s!"entry point '{entry}' not found"

/-- Scoped call to named `entry` on a loaded image. Prefer `runEntry` unless dependent reads
inside the arena lifetime are required. -/
def LoadedImage.callEntry {α : Type} (li : LoadedImage) (entry : String)
    (bufs : Array Buf) (args : Array Arg) (k : Result → IO α) : IO α := do
  let off ← li.entryOffset entry
  li.code.call off bufs args k

/-- Execute named `entry` on a loaded image, copying out `reads` before unmapping the arena. -/
def LoadedImage.runEntry (li : LoadedImage) (entry : String)
    (bufs : Array Buf) (args : Array Arg)
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult := do
  let off ← li.entryOffset entry
  li.code.run off bufs args reads

/-- Runtime procedure descriptor mirroring `LeanQbe.T.Native.VerifiedProc`:
a position-independent image, an entry symbol, its C ABI argument layout, and optional
default zero-filled work buffer sizes appended after the input buffers. -/
structure ProcDesc where
  image : ImageDesc
  entry : String
  abi : Array Arg
  defaultWork : Array Nat := #[]
  deriving Inhabited

/-- A `ProcDesc` whose code blob has been loaded once and whose entry offset is resolved. -/
structure LoadedProc where
  desc : ProcDesc
  code : Code
  entryOff : Nat

/-- Validate `p.image`, resolve `p.entry`, and map the code blob once into RX memory. -/
def ProcDesc.load (p : ProcDesc) : IO LoadedProc := do
  let li ← p.image.load
  let entryOff ← li.entryOffset p.entry
  return { desc := p, code := li.code, entryOff }

/-- Run a loaded procedure on `inputs` plus zero-filled `work` scratch buffers, copying out
any requested `(bufIdx, offset, len)` slices before unmapping the call arena. -/
def LoadedProc.run (lp : LoadedProc) (inputs : Array ByteArray)
    (work : Array Nat := lp.desc.defaultWork)
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult := do
  let bufs := mkCallBufs inputs work
  unless abiWellFormed lp.desc.abi bufs.size do
    fail s!"ABI requires out-of-range buffer index or >6 args (bufs={bufs.size})"
  lp.code.run lp.entryOff bufs lp.desc.abi reads

/-- Run a loaded procedure and return only its 64-bit return register (`rax`/`x0`). -/
def LoadedProc.runRc (lp : LoadedProc) (inputs : Array ByteArray)
    (work : Array Nat := lp.desc.defaultWork) : IO UInt64 := do
  return (← lp.run inputs work).rc

/-- Convenience one-shot load-and-run for a `ProcDesc`. For repeated calls, call
`ProcDesc.load` once and reuse the resulting `LoadedProc`. -/
def ProcDesc.runOnce (p : ProcDesc) (inputs : Array ByteArray)
    (work : Array Nat := p.defaultWork)
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult := do
  let lp ← p.load
  lp.run inputs work reads

/-- Convenience one-shot runner bridging `(img, entry, abi, inputs, work, reads)` directly
to `Code.load` + `Code.run`. -/
def runNative (img : ImageDesc) (entry : String) (abi : Array Arg)
    (inputs : Array ByteArray) (work : Array Nat := #[])
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult :=
  ProcDesc.runOnce { image := img, entry, abi, defaultWork := work } inputs work reads

end LeanQbe.NativeRun

end
