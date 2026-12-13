/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.WTree
public import LeanQbe.T.Examples.Arisca.Proofs.CertBridge

/-!
# Concrete ARiSCA Non-Vacuity Witness Inputs (`Arisca.Proofs.FullNvInput`)

Pure byte-buffer and `WSlab` inputs shared by `scripts/GenNvCert.lean --target arisca`,
`Arisca.Proofs.FullNvCert`, and `Arisca.Proofs.FullNv`:
- Rejecting witness (`ariscaNvPayload` at `0x1000#64`, `nvArtBytes = [0,0,0,0]`, `4,118 B`).
- Accepting `2×2`-bit unsigned multiplier witness (`nvMul2Payload` at `0x10000#64`,
  `nvMul2AigBytes` `48 B` + `nvMul2ArtBytes` `248 B` + `16,000 B` scratch).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.FullNv

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge

/-- Encode a little-endian 32-bit word into `4` bytes. -/
@[expose] public def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Concrete `2x2`-bit unsigned multiplier binary AIGER (`aig 14 4 0 4 10`, `48` bytes). -/
@[expose] public def nvMul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

/-- Concrete valid ART v1.5 certificate (`62` 32-bit words, `spec = 0` unsigned multiplier). -/
@[expose] public def nvMul2ArtWords : List UInt32 :=
  [ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
  , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
  , 0, 1, 2, 3, 8, 18, 22, 20
  , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
  , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
  , 22, 18, 14, 12, 10, 8 ]

/-- Byte encoding of `nvMul2ArtWords` (`248` bytes). -/
@[expose] public def nvMul2ArtBytes : List UInt8 := nvMul2ArtWords.flatMap u32BytesLE

/-- Concrete `Mem 64` base pointer for `nvMul2AigBytes` (`0x10000#64`, disjoint from stack). -/
@[expose] public def nvMul2AigPtr : BitVec 64 := 0x10000#64

/-- Concrete length of `nvMul2AigBytes` (`48` bytes). -/
@[expose] public def nvMul2AigLen : BitVec 64 := 48#64

/-- Concrete `Mem 64` pointer for `nvMul2ArtBytes` (`0x10030#64`). -/
@[expose] public def nvMul2ArtPtr : BitVec 64 := 0x10030#64

/-- Concrete length of `nvMul2ArtBytes` (`248` bytes). -/
@[expose] public def nvMul2ArtLen : BitVec 64 := 248#64

/-- Concrete `Mem 64` pointer for the `16,000`-byte scratch workspace (`0x10128#64`). -/
@[expose] public def nvMul2WorkPtr : BitVec 64 := 0x10128#64

/-- Concrete scratch workspace capacity (`16,000` bytes). -/
@[expose] public def nvMul2WorkCap : BitVec 64 := 16000#64

/-- Concrete `16,296`-byte contiguous slab payload (`nvMul2AigBytes ++ nvMul2ArtBytes ++ zeros`). -/
@[expose] public def nvMul2Payload : List UInt8 :=
  nvMul2AigBytes ++ nvMul2ArtBytes ++ List.replicate 16000 (0 : UInt8)

/-- `nvMul2ArtBytes` certifies unsigned multiplication (`spec = 0`). -/
private theorem nvMul2Art_spec0 : wordAt nvMul2ArtBytes 2 = 0 := rfl

/-- Exact byte length of `nvMul2AigBytes` (`48` bytes). -/
public theorem nvMul2AigBytes_length : nvMul2AigBytes.length = 48 := rfl

/-- Exact byte length of `nvMul2ArtBytes` (`248` bytes). -/
public theorem nvMul2ArtBytes_length : nvMul2ArtBytes.length = 248 := by
  simp only [nvMul2ArtBytes, List.length_flatMap, u32BytesLE, List.length_cons, List.length_nil]
  decide

/-- Exact byte length of `nvMul2Payload` (`16,296` bytes). -/
public theorem nvMul2Payload_length : nvMul2Payload.length = 16296 := by
  dsimp only [nvMul2Payload]
  rw [List.length_append, List.length_append, List.length_replicate,
    nvMul2AigBytes_length, nvMul2ArtBytes_length]

/-- Initial `NvKit.WSlab` for rejecting witness (`ariscaNvPayload` at `0x1000#64`, `4,118 B`). -/
@[expose] public def nvRejectInitSlab : WSlab :=
  WSlab.ofBytes ariscaNvAigPtr 4 4118 (nvAigBytes ++ nvArtBytes)

/-- Initial `NvKit.WSlab` for the `2×2` unsigned multiplier accepting witness (`16,296 B`). -/
@[expose] public def nvMul2InitSlab : WSlab :=
  WSlab.ofBytes nvMul2AigPtr 4 16296 (nvMul2AigBytes ++ nvMul2ArtBytes)

public theorem nvRejectInitSlab_rel :
    nvRejectInitSlab.Rel (ariscaNvPayload.At ariscaNvAigPtr) := by
  have h := WSlab.ofBytes_rel ariscaNvAigPtr 4 4118 (nvAigBytes ++ nvArtBytes)
    (by decide) (by decide) (by decide)
  simpa only [nvRejectInitSlab, ariscaNvPayload, show (nvAigBytes ++ nvArtBytes).length = 22
    from rfl, show 4118 - 22 = 0x1000 from rfl] using h

public theorem nvMul2InitSlab_rel :
    nvMul2InitSlab.Rel (nvMul2Payload.At nvMul2AigPtr) := by
  have hl : (nvMul2AigBytes ++ nvMul2ArtBytes).length = 296 := by
    rw [List.length_append, nvMul2AigBytes_length, nvMul2ArtBytes_length]
  have h := WSlab.ofBytes_rel nvMul2AigPtr 4 16296 (nvMul2AigBytes ++ nvMul2ArtBytes)
    (by rw [hl]; decide) (by decide) (by decide)
  simpa only [nvMul2InitSlab, nvMul2Payload, hl, show 16296 - 296 = 16000 from rfl] using h

end LeanQbe.T.Examples.Arisca.Proofs.FullNv
