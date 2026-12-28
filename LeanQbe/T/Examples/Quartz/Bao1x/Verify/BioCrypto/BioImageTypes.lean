/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Baochip-1x BIO Crypto Firmware Image Types (`BioCrypto.BioImageTypes`)

Zero-import canonical data types (`BioTextRegion`, `BioCryptoImage`) and pure projection helpers
for Baochip-1x BIO Curve25519 firmware images.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- Typed `.text` region partitioning executable instructions from intentional BIO halt traps
(`0x0000#16`) and inline constant pools (`e0 = 2^-590 mod p`). -/
inductive BioTextRegion where
  | exec (chunks : List (List (BitVec 16)))
  | haltTrap (count : Nat)
  | inlinePool (words : List (BitVec 32))
  deriving Repr, DecidableEq

/-- Exact 8-word constant `e0 = 2^-590 mod (2^255 - 19)` used by SafeGCD inline pools. -/
def safeGcdE0Words : List (BitVec 32) :=
  [ 0x75022099#32, 0xa0f99e23#32, 0x1d132595#32, 0xa8c68f3f#32
  , 0x05ac5242#32, 0x6c6c8938#32, 0x41770615#32, 0x276508b2#32 ]

/-- Expand one 32-bit word into its two little-endian 16-bit halfwords. -/
def word32ToHalfwords (w : BitVec 32) : List (BitVec 16) :=
  [w.extractLsb' 0 16, w.extractLsb' 16 16]

/-- Unpack `n` little-endian 16-bit halfwords from a packed `Nat` literal (LSB-first). -/
def unpackHalfwords : Nat → Nat → List (BitVec 16)
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 16 v :: unpackHalfwords n (v / 65536)

/-- Unpack `k` halfword chunks whose lengths (each `< 256`) are packed 8 bits/entry LSB-first in
`lens` and whose halfwords are concatenated LSB-first in `data`. -/
def unpackHalfwordChunks : Nat → Nat → Nat → List (List (BitVec 16))
  | 0, _, _ => []
  | k + 1, lens, data =>
    let len := lens % 256
    let base := 65536 ^ len
    unpackHalfwords len (data % base) :: unpackHalfwordChunks k (lens / 256) (data / base)

/-- Unpack `n` little-endian 32-bit words from a packed `Nat` literal (LSB-first). -/
def unpackWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 32 v :: unpackWords32 n (v / 4294967296)

/-- Unpack `k` 32-bit word chunks whose lengths (each `< 256`) are packed 8 bits/entry LSB-first in
`lens` and whose words are concatenated LSB-first in `data`. -/
def unpackWord32Chunks : Nat → Nat → Nat → List (List (BitVec 32))
  | 0, _, _ => []
  | k + 1, lens, data =>
    let len := lens % 256
    let base := 4294967296 ^ len
    unpackWords32 len (data % base) :: unpackWord32Chunks k (lens / 256) (data / base)

/-- Flatten a `BioTextRegion` back into its exact little-endian `.text` halfword stream. -/
def BioTextRegion.toHalfwords : BioTextRegion → List (BitVec 16)
  | .exec chunks => chunks.flatten
  | .haltTrap n => List.replicate n 0x0000#16
  | .inlinePool ws => (ws.map word32ToHalfwords).flatten

/-- Flatten all regions of a binary into its exact linked `.text` halfword stream. -/
def regionsToHalfwords (rs : List BioTextRegion) : List (BitVec 16) :=
  (rs.map BioTextRegion.toHalfwords).flatten

/-- Extract all executable instruction chunks (excluding `haltTrap` and `inlinePool`). -/
def regionsExecChunks (rs : List BioTextRegion) : List (List (BitVec 16)) :=
  (rs.map fun
    | .exec chunks => chunks
    | .haltTrap _ => []
    | .inlinePool _ => []).flatten

/-- Canonical linked image metadata and payload for one Baochip-1x BIO crypto core. -/
structure BioCryptoImage where
  name           : String
  textRegions    : List BioTextRegion
  rodataChunks   : List (List (BitVec 32))
  textBytes      : Nat
  padBytes       : Nat
  rodataBytes    : Nat
  rodataBase     : Nat
  imageBytes     : Nat
  peakStackBytes : Nat
  binSha256      : String
  symbols        : List (String × Nat)
  deriving Repr, DecidableEq

/-- Exact linked `.text` halfword stream (`textHalfwords.length * 2 = textBytes`). -/
def BioCryptoImage.textHalfwords (img : BioCryptoImage) : List (BitVec 16) :=
  regionsToHalfwords img.textRegions

/-- Executable `.text` instruction chunks. -/
def BioCryptoImage.execChunks (img : BioCryptoImage) : List (List (BitVec 16)) :=
  regionsExecChunks img.textRegions

/-- Executable `.text` halfword stream (`= textHalfwords` for trap-free, pool-free cores). -/
def BioCryptoImage.execHalfwords (img : BioCryptoImage) : List (BitVec 16) :=
  img.execChunks.flatten

/-- Exact linked `.rodata` 32-bit word stream (`rodataWords.length * 4 = rodataBytes`). -/
def BioCryptoImage.rodataWords (img : BioCryptoImage) : List (BitVec 32) :=
  img.rodataChunks.flatten

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
