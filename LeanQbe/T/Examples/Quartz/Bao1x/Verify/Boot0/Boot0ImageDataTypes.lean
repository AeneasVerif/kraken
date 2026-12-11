/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Radix-Tree Types & Pure-GMP Chunk Packer for `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageDataTypes`)

Zero-import core definitions shared across `Boot0ImageDataLo`, `Boot0ImageDataHi`, and
`Boot0ImageData`:
- `ChunkTree4`: depth-5 4-way radix tree of 128-byte (1024-bit) little-endian `Nat` chunks,
- `ChunkTree4.get`: O(depth) kernel lookup,
- `boot0MkChunk1024`: packs four 256-bit (`<= 66`-char hex literal) words into one 1024-bit
  little-endian chunk using pure-GMP `*` and `+` so every bank file stays strictly `<= 100` cols.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- 4-way radix tree of 128-byte (1024-bit) little-endian `Nat` chunks. -/
inductive ChunkTree4 where
  | zero
  | leaf (val : Nat)
  | node4 (c0 c1 c2 c3 : ChunkTree4)
  deriving Repr, DecidableEq

/-- O(depth) kernel lookup of chunk `idx` (`0..4^depth - 1`) in a `ChunkTree4`. -/
def ChunkTree4.get : Nat → ChunkTree4 → Nat → Nat
  | _, .zero, _ => 0
  | _, .leaf v, _ => v
  | 0, .node4 c0 _ _ _, _ => ChunkTree4.get 0 c0 0
  | d + 1, .node4 c0 c1 c2 c3, idx =>
    let q := (idx >>> (2 * d)) &&& 3
    if q == 0 then ChunkTree4.get d c0 idx
    else if q == 1 then ChunkTree4.get d c1 idx
    else if q == 2 then ChunkTree4.get d c2 idx
    else ChunkTree4.get d c3 idx

/-- Immediate `2 ^ 256` literal (`67` chars) for O(1) pure-GMP chunk packing. -/
abbrev boot0Pow2_256 : Nat :=
  0x10000000000000000000000000000000000000000000000000000000000000000

/-- Pack four 256-bit words `(w3, w2, w1, w0)` (MSB `w3` .. LSB `w0`) into one 1024-bit
(`128`-byte) little-endian chunk using pure-GMP multiplication and addition. -/
def boot0MkChunk1024 (w3 w2 w1 w0 : Nat) : Nat :=
  (((w3 * boot0Pow2_256 + w2) * boot0Pow2_256 + w1) * boot0Pow2_256) + w0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
