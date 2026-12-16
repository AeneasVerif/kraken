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
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Core

/-!
# Canonical Specifications for BoringSSL Memory & Constant-Time Helpers (`Spec.Crypto.Mem`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `6` functions in `Src/Crypto/Mem.lean` (`crypto/mem.cc`, `crypto/internal.h`):
- `bsslMemcpyU8Spec` (`bssl_memcpy_u8`): unified zero-len, self-alias, disjoint RAM, & `.rodata`
- `bsslMemzeroU8Spec` (`bssl_memzero_u8`): arbitrary `region dst n`, incl. `n = 0`
- `bsslCtMemeqSpec` (`bssl_ct_memeq`): `BytesReadable` RAM/`.rodata`, aliasing & `n = 0`, `1 ↔ a=b`
- `bsslCtZeroMaskSpec` (`bssl_ct_zero_mask`): branchless wipe iff `keep = 0`, else preserve
- `bsslStoreU16BeSpec` (`bssl_store_u16_be`): exact `encodeU16BE` into `region p 2`
- `bsslStoreU64BeSpec` (`bssl_store_u64_be`): exact `encodeU64BE` into `region p 8`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec

/-! ## 1. Pure Big-Endian Helper -/

/-- Big-endian 8-byte (`uint64_t`) wire encoding (definitionally equal to
`Crypto.CbsCbb.encodeU64BE`). -/
def encodeU64BE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat ((v / 72057594037927936) % 256),
    UInt8.ofNat ((v / 281474976710656) % 256),
    UInt8.ofNat ((v / 1099511627776) % 256),
    UInt8.ofNat ((v / 4294967296) % 256),
    UInt8.ofNat ((v / 16777216) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat (v % 256) ]

/-! ## 2. Canonical Function Specifications (`6` functions) -/

/-- Unified specification of `bssl_memcpy_u8(dst, src, n)` subsuming:
1. Zero-length copy (`n = 0`, even with null/unmapped `dst` or `src`), leaving `m` unchanged.
2. Exact self-alias (`dst = src` on any mapped `region dst n`), leaving `m` unchanged.
3. Disjoint copy from either mutable RAM (readable from frame `R`, including sub-slices of larger
   structs) or `.rodata` (`m.inter ro.mem = ∅` and readable from `ro.mem`) into arbitrary
   uninitialized `region dst n`. -/
def bsslMemcpyU8Spec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    (n = 0#64 ∧ Q () m) ∨
    (dst = src ∧ (region dst n.toNat ⋆ fun _ => True) m ∧ Q () m) ∨
    (∃ (srcBs : List UInt8) (R : Mem 64 → Prop), srcBs.length = n.toNat ∧
      (region dst n.toNat ⋆ R) m ∧
      ((∀ mr, R mr → ∃ R', (Eq (srcBs.At src) ⋆ R') mr) ∨
       (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (srcBs.At src) ⋆ R_ro) ro.mem)) ∧
      ∀ m', (Eq (srcBs.At dst) ⋆ R) m' → Q () m')

/-- Specification of `bssl_memzero_u8(dst, n)`: overwrites arbitrary `region dst n` (including
`n = 0` with arbitrary/null `dst`) with exact `List.replicate n.toNat 0`, preserving frame `R`. -/
def bsslMemzeroU8Spec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region dst n.toNat ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate n.toNat (0 : UInt8)).At dst) ⋆ R) m' → Q () m'

/-- Specification of `bssl_ct_memeq(a, b, n)`: constant-time byte-slice equality returning `1#64`
iff `xs = ys` and `0#64` iff `xs ≠ ys`, without mutating memory. Both operands may reside in
mutable RAM or disjoint `.rodata` (`BytesReadable`), and may freely alias (incl. `a = b`, `n = 0`).
-/
def bsslCtMemeqSpec (ro : RoState) : Spec [i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, n, ()) m Q _ =>
    ∃ (xs ys : List UInt8), xs.length = n.toNat ∧ ys.length = n.toNat ∧
      BytesReadable ro m aPtr xs ∧ BytesReadable ro m bPtr ys ∧
      Q (if xs = ys then 1#64 else 0#64, ()) m

/-- Specification of `bssl_ct_zero_mask(buf, n, keep)`: branchlessly zeroes `buf[0..n)` iff
`keep = 0#64` and preserves `buf[0..n)` iff `keep ≠ 0#64`, preserving frame `R` (covers `n = 0`
and arbitrary `keep : BitVec 64`). -/
def bsslCtZeroMaskSpec : Spec [i64, i64, i64] [] :=
  fun (bufPtr, n, keep, ()) m Q _ =>
    ∃ (buf : List UInt8) (R : Mem 64 → Prop), buf.length = n.toNat ∧
      (Eq (buf.At bufPtr) ⋆ R) m ∧
      ∀ m', (Eq ((if keep = 0#64 then List.replicate n.toNat (0 : UInt8) else buf).At bufPtr) ⋆
        R) m' → Q () m'

/-- Specification of `bssl_store_u16_be(p, v)`: writes the 2 big-endian bytes
`encodeU16BE v.toNat` into arbitrary mapped `region p 2`, preserving frame `R`. -/
def bsslStoreU16BeSpec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((encodeU16BE v.toNat).At p) ⋆ R) m' → Q () m'

/-- Specification of `bssl_store_u64_be(p, v)`: writes the 8 big-endian bytes
`encodeU64BE v.toNat` into arbitrary mapped `region p 8`, preserving frame `R`. -/
def bsslStoreU64BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 8 ⋆ R) m ∧
      ∀ m', (Eq ((encodeU64BE v.toNat).At p) ⋆ R) m' → Q () m'

/-! ## 3. Canonical `SpecEntry` Table (`Src/Crypto/Mem.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `6` functions in `Src.Crypto.Mem` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_memcpy_u8", [i64, i64, i64], [], bsslMemcpyU8Spec ro, true⟩
  , ⟨"bssl_memzero_u8", [i64, i64], [], bsslMemzeroU8Spec, true⟩
  , ⟨"bssl_ct_memeq", [i64, i64, i64], [i64], bsslCtMemeqSpec ro, true⟩
  , ⟨"bssl_ct_zero_mask", [i64, i64, i64], [], bsslCtZeroMaskSpec, true⟩
  , ⟨"bssl_store_u16_be", [i64, i16], [], bsslStoreU16BeSpec, true⟩
  , ⟨"bssl_store_u64_be", [i64, i64], [], bsslStoreU64BeSpec, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
