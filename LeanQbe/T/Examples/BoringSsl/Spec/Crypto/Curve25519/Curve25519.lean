/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL Ed25519 (`Spec.Crypto.Curve25519.Curve25519`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `5` C++0 functions in `Src/Crypto/Curve25519/Curve25519.lean` (upstream
`crypto/curve25519/curve25519.cc`):
- `asymLoadU64LeSpec` (`asym_load_u64_le`): 8-byte little-endian load (`BytesReadable`)
- `bsslEd25519ScalarIsCanonicalSpec` (`bssl_ed25519_scalar_is_canonical`): exact RFC 8032 §5.1.7
  `ed25519ScalarIsCanonical` (`s < L`) with `BytesReadable` support
- `asymSha5123PartSpec` (`asym_sha512_3part`): 3-part streaming SHA-512 with stack scrub
- `bsslEd25519VerifySpec` (`bssl_ed25519_verify`): null / non-canonical rejection + exact iff
  `Spec.ed25519VerifySpec` over RAM inputs (matching `bsslCryptoBaseEnv`)
- `bsslEd25519SignSpec` (`bssl_ed25519_sign`): null rejection + exact RFC 8032 §5.1.6
  `Spec.ed25519SignSpec` into `region outPtr 64` with 10-buffer stack scrub
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Helper Memory Predicate -/

/-- `48`-byte array of `3` contiguous `CRYPTO_IVEC` entries (`(d0, l0)`, `(d1, l1)`, `(d2, l2)`).
-/
def Ivec3Mem (p d0 l0 d1 l1 d2 l2 : BitVec 64) : Mem 64 → Prop :=
  cell64 p d0 ⋆ cell64 (p + 8#64) l0 ⋆
  cell64 (p + 16#64) d1 ⋆ cell64 (p + 24#64) l1 ⋆
  cell64 (p + 32#64) d2 ⋆ cell64 (p + 40#64) l2

/-- Read-only byte slice readable from mutable RAM `m` (permits arbitrary aliasing; required by
RAM-only `bsslCryptoBaseEnv` callees `SHA512_Update` and `ed25519_*_bytes`). -/
def MemBytesReadable (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∃ R, (Eq (bs.At p) ⋆ R) m

/-! ## 2. Canonical Curve25519 / Ed25519 Function Specifications (`5` functions) -/

/-- Specification of `asym_load_u64_le(p)` (`crypto/internal.h:CRYPTO_load_u64_le`):
reads `8` bytes from RAM or `.rodata` (`BytesReadable`) without mutating memory and returns
`BitVec.ofNat 64 (Ed25519.leBytesToNat bs)`. -/
def asymLoadU64LeSpec (ro : RoState) : Spec [i64] [i64] :=
  fun (p, ()) m Q _ =>
    ∃ (bs : List UInt8),
      bs.length = 8 ∧ BytesReadable ro m p bs ∧
      Q (BitVec.ofNat 64 (Ed25519.leBytesToNat bs), ()) m

/-- Specification of `bssl_ed25519_scalar_is_canonical(s32)` (`curve25519.cc`):
reads `32` bytes from RAM or `.rodata` (`BytesReadable`) without mutating memory and returns
`1#32` iff `ed25519ScalarIsCanonical s32 = true` (i.e. `leBytesToNat s32 < Ed25519.edL`), else
`0#32`. -/
def bsslEd25519ScalarIsCanonicalSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (s32 : List UInt8),
      s32.length = 32 ∧ BytesReadable ro m sPtr s32 ∧
      Q (if ed25519ScalarIsCanonical s32 then 1#32 else 0#32, ()) m

/-- Specification of `asym_sha512_3part(out64, vecs)`:
hashes the concatenation `b0 ++ b1 ++ b2` described by `Ivec3Mem vecsPtr`, writes exact
`Sha512.Spec.sha512 (b0 ++ b1 ++ b2)` into uninitialized `region outPtr 64`, unconditionally
scrubs stack `out_loc`/`k512`/`w128`/`sha_ctx`, and returns `1#32`. Supports arbitrary aliasing
among read inputs (including `outPtr`, since `outPtr` is written only after hashing). -/
def asymSha5123PartSpec (_ro : RoState) : Spec [i64, i64] [i32] :=
  fun (outPtr, vecsPtr, ()) m Q _ =>
    ∃ (d0 d1 d2 : BitVec 64) (b0 b1 b2 : List UInt8) (R : Mem 64 → Prop),
      b0.length < 2 ^ 64 ∧ b1.length < 2 ^ 64 ∧ b2.length < 2 ^ 64 ∧
      (region outPtr 64 ⋆ R) m ∧
      (∃ Rv, (Ivec3Mem vecsPtr d0 (BitVec.ofNat 64 b0.length)
        d1 (BitVec.ofNat 64 b1.length) d2 (BitVec.ofNat 64 b2.length) ⋆ Rv) m) ∧
      (b0.length > 0 → MemBytesReadable m d0 b0) ∧
      (b1.length > 0 → MemBytesReadable m d1 b1) ∧
      (b2.length > 0 → MemBytesReadable m d2 b2) ∧
      ∀ m', (Eq ((Sha512.Spec.sha512 (b0 ++ b1 ++ b2)).At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_ed25519_verify(pub32, msg, msg_len, sig64)` (`curve25519.cc`):
- Fails closed with `0#32` and untouched memory on null `pub32`, null `sig64`, or
  `msg_len ≠ 0 ∧ msg = 0` (zero memory ownership required on null paths).
- Otherwise reads `pub32`, `sig64`, and (when `msg_len ≠ 0`) `msg` via `MemBytesReadable` (RAM,
  aliasing permitted), returning `1#32` iff RFC 8032 §5.1.7 `ed25519VerifySpec pubBs msgBs
  sigBs = true` (rejecting non-canonical `S ≥ L` and invalid point encodings) with `m` untouched.
-/
def bsslEd25519VerifySpec (_ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (pubPtr, msgPtr, msgLen, sigPtr, ()) m Q _ =>
    if pubPtr = 0#64 ∨ sigPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then
      Q (0#32, ()) m
    else
      ∃ (pubBs msgBs sigBs : List UInt8),
        pubBs.length = 32 ∧ sigBs.length = 64 ∧ msgBs.length = msgLen.toNat ∧
        MemBytesReadable m pubPtr pubBs ∧
        MemBytesReadable m sigPtr sigBs ∧
        (msgLen ≠ 0#64 → MemBytesReadable m msgPtr msgBs) ∧
        Q (if ed25519VerifySpec pubBs msgBs sigBs then 1#32 else 0#32, ()) m

/-- Specification of `bssl_ed25519_sign(priv_seed32, msg, msg_len, out_sig64)` (`curve25519.cc`):
- Fails closed with `0#32` and untouched memory on null `priv_seed32`, null `out_sig64`, or
  `msg_len ≠ 0 ∧ msg = 0` (zero memory ownership required on null paths).
- Otherwise reads `priv_seed32` and (when `msg_len ≠ 0`) `msg` via `MemBytesReadable` (RAM,
  aliasing permitted), writes exact RFC 8032 §5.1.6 `ed25519SignSpec seedBs msgBs = some sigBs`
  (`R || S`) into uninitialized `region outPtr 64`, scrubs all 10 secret stack buffers, and returns
  `1#32`. -/
def bsslEd25519SignSpec (_ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (seedPtr, msgPtr, msgLen, outPtr, ()) m Q _ =>
    if seedPtr = 0#64 ∨ outPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then
      Q (0#32, ()) m
    else
      ∃ (seedBs msgBs sigBs : List UInt8) (R : Mem 64 → Prop),
        seedBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧
        ed25519SignSpec seedBs msgBs = some sigBs ∧
        (region outPtr 64 ⋆ R) m ∧
        MemBytesReadable m seedPtr seedBs ∧
        (msgLen ≠ 0#64 → MemBytesReadable m msgPtr msgBs) ∧
        ∀ m', (Eq (sigBs.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Canonical `SpecEntry` Table (`Src/Crypto/Curve25519/Curve25519.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `5` functions in `Src.Crypto.Curve25519.Curve25519`
1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"asym_load_u64_le", [i64], [i64], asymLoadU64LeSpec ro, true⟩
  , ⟨"bssl_ed25519_scalar_is_canonical", [i64], [i32], bsslEd25519ScalarIsCanonicalSpec ro, true⟩
  , ⟨"asym_sha512_3part", [i64, i64], [i32], asymSha5123PartSpec ro, true⟩
  , ⟨"bssl_ed25519_verify", [i64, i64, i64, i64], [i32], bsslEd25519VerifySpec ro, true⟩
  , ⟨"bssl_ed25519_sign", [i64, i64, i64, i64], [i32], bsslEd25519SignSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
