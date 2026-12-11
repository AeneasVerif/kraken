/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageDataTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageDataLo
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageDataHi

/-!
# Exact Pinned Baochip-1x `bao1x-boot0.img` Binary Image (`v0.10.0`, `5397e1b4`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageData`)

Strictly `<= std3` exact binary embedding of the official Baochip-1x `boot0` ROM image
(`bao1x-boot0.img`, `93,296` bytes, load address `0x6000_0000`, `xous-core` tag `v0.10.0`
commit `5397e1b488c081566cef2c0e597e05426f67c1c3`):
- Source: `https://ci.betrusted.io/releases/latest/baochip/bootloader/bao1x-boot0.img`
- SHA-256: `c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f`
- MD5: `33df6f9f2b4eabd569a125895f8bc1fa` (matching `sums.txt`)
- UF2 payload (`bao1x-boot0.uf2`, SHA-256 `a3e6f367...`) loads verbatim at
  `0x6000_0000..0x6001_6c70`.

Stored as a depth-5 4-way radix tree (`1024` leaves × `128` bytes = `131,072` bytes; `729` non-zero
leaves) sharded across `Boot0ImageDataLo` (`boot0Bank00..05`) and `Boot0ImageDataHi`
(`boot0Bank06..11`) so every byte/halfword/word lookup reduces in just 5 steps inside Lean's C++
kernel with minimal `.olean` footprint.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- Exact byte length of `bao1x-boot0.img` (`93,296` = `0x16c70` bytes). -/
def bao1xBoot0Size : Nat := 93296

/-- Pinned SHA-256 hex digest of `bao1x-boot0.img` (`v0.10.0`, `5397e1b4`). -/
abbrev sha256HexBao1xBoot0 : String :=
  "c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f"

/-- Pinned SHA-256 hex digest of `bao1x-boot0.uf2` (`v0.10.0`, `5397e1b4`). -/
abbrev sha256HexBao1xBoot0Uf2 : String :=
  "a3e6f3677e669d1e1c1e1e8d61e02d6580e99b1aa320dc8d64d50602b1433613"

def boot0Bank12 : ChunkTree4 := .zero
def boot0Bank13 : ChunkTree4 := .zero
def boot0Bank14 : ChunkTree4 := .zero
def boot0Bank15 : ChunkTree4 := .zero

/-- Root depth-5 4-way radix tree storing all `93,296` bytes of `bao1x-boot0.img`. -/
def boot0ChunkTree : ChunkTree4 :=
  .node4
    (.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03)
    (.node4 boot0Bank04 boot0Bank05 boot0Bank06 boot0Bank07)
    (.node4 boot0Bank08 boot0Bank09 boot0Bank10 boot0Bank11)
    (.node4 boot0Bank12 boot0Bank13 boot0Bank14 boot0Bank15)

/-- Fast O(5) kernel byte lookup at byte offset `off` in `bao1x-boot0.img` (`0` out of bounds). -/
def boot0ByteAt (off : Nat) : UInt8 :=
  if off < bao1xBoot0Size then
    let chunk := boot0ChunkTree.get 5 (off >>> 7)
    UInt8.ofNat ((chunk >>> ((off &&& 127) <<< 3)) &&& 0xFF)
  else
    0

/-- Build a `ByteArray` of length `n` from a byte lookup function `f`. -/
def mkBytesOfFn (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin n => f i.val)

theorem mkBytesOfFn_size (n : Nat) (f : Nat → UInt8) : (mkBytesOfFn n f).size = n := by
  simp [mkBytesOfFn, ByteArray.size, Array.size_ofFn]

theorem mkBytesOfFn_getElem (n : Nat) (f : Nat → UInt8) (i : Nat)
    (hi : i < (mkBytesOfFn n f).size) :
    (mkBytesOfFn n f)[i]'hi = f i := by
  have hi' : i < n := by simpa [mkBytesOfFn_size] using hi
  change (Array.ofFn fun j : Fin n => f j.val)[i]'(by simpa using hi') = f i
  exact Array.getElem_ofFn (by simpa using hi')

/-- Canonical `ByteArray` of the exact `93,296`-byte `bao1x-boot0.img` binary. -/
def bao1xBoot0Bytes : ByteArray :=
  mkBytesOfFn bao1xBoot0Size boot0ByteAt

theorem bao1xBoot0Bytes_size : bao1xBoot0Bytes.size = 93296 :=
  mkBytesOfFn_size bao1xBoot0Size boot0ByteAt

theorem bao1xBoot0Bytes_get (i : Nat) (hi : i < bao1xBoot0Bytes.size) :
    bao1xBoot0Bytes.get i hi = boot0ByteAt i := by
  have hi' : i < (mkBytesOfFn bao1xBoot0Size boot0ByteAt).size := hi
  exact mkBytesOfFn_getElem bao1xBoot0Size boot0ByteAt i hi'

/-- Fast O(5) little-endian 16-bit halfword read directly from `bao1x-boot0.img`. -/
def boot0U16At (off : Nat) : BitVec 16 :=
  (boot0ByteAt (off + 1)).toBitVec ++ (boot0ByteAt off).toBitVec

/-- Fast O(5) little-endian 32-bit word read directly from `bao1x-boot0.img`. -/
def boot0U32At (off : Nat) : BitVec 32 :=
  (boot0ByteAt (off + 3)).toBitVec ++
    ((boot0ByteAt (off + 2)).toBitVec ++
      ((boot0ByteAt (off + 1)).toBitVec ++ (boot0ByteAt off).toBitVec))

-- Spot-check exact binary words at entry (0x0000), StaticsInRom (0x0300), _start (0x0400),
-- jump_to (0x6a68), and final byte (93295) directly in Lean's C++ kernel:
theorem boot0_spot_checks :
    boot0U32At 0x0000 = 0x3000006f#32 ∧
    boot0U32At 0x0300 = 0x1000006f#32 ∧
    boot0U32At 0x0400 = 0x61200537#32 ∧
    boot0U16At 0x6a68 = 0x8282#16 ∧
    boot0ByteAt 93295 = 0x60 ∧
    boot0ByteAt 93296 = 0x00 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
