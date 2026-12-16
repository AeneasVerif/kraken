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
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL `CBS` Reader (`Spec.Crypto.Bytestring.Cbs`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `8` functions in `Src/Crypto/Bytestring/Cbs.lean` (`crypto/bytestring/cbs.cc`):
- `bsslCbsInitSpec` (`bssl_cbs_init`)
- `bsslCbsGetU8Spec` (`bssl_cbs_get_u8`)
- `bsslCbsGetU16Spec` (`bssl_cbs_get_u16`)
- `bsslCbsGetU24Spec` (`bssl_cbs_get_u24`)
- `bsslCbsGetBytesSpec` (`bssl_cbs_get_bytes`)
- `bsslCbsGetU8LenPrefixedSpec` (`bssl_cbs_get_u8_len_prefixed`)
- `bsslCbsGetU16LenPrefixedSpec` (`bssl_cbs_get_u16_len_prefixed`)
- `bsslCbsGetU24LenPrefixedSpec` (`bssl_cbs_get_u24_len_prefixed`)

All `get_u*` specs gate `outPtr` and `BytesReadable ro m cbs.data bs` strictly on branches that
actually access them, support both RAM and `.rodata` backing buffers, refine `Ref.CbsSpec.*`,
and preserve `cbs` atomically (`m` unchanged) on every failure path.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Core `CBS` Initialization & Scalar / Slice Readers (`5` functions) -/

/-- Specification of `bssl_cbs_init(cbs, data, len)`: initializes arbitrary mapped 16-byte `CBS`
storage at `cbsPtr` with `{ data := dataPtr, len := len }` without dereferencing `dataPtr`. -/
def bsslCbsInitSpec : Spec [i64, i64, i64] [] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region cbsPtr 16 ⋆ R) m ∧
      ∀ m', (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ R) m' → Q () m'

/-- Specification of `bssl_cbs_get_u8(cbs, out)`:
- When `cbs.len < 1`: returns `0#32` without touching `out` or `cbs->data` (leaves `m` unchanged).
- When `1 ≤ cbs.len`: reads `bs` via `BytesReadable` (RAM or `.rodata`), writes the decoded byte
  from `(CbsSpec.init bs).getU8` into `region outPtr 1`, and advances `cbs` by `1`. -/
def bsslCbsGetU8Spec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS),
      if cbs.len.toNat < 1 then
        (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
      else
        ∃ (bs : List UInt8) (R : Mem 64 → Prop),
          bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
          (Eq (cbs.At cbsPtr) ⋆ region outPtr 1 ⋆ R) m ∧
          match (CbsSpec.init bs).getU8 with
          | some (v, _) =>
            ∀ m',
              (Eq (({ data := cbs.data + 1#64, len := cbs.len - 1#64 } : CBS).At cbsPtr) ⋆
                cell (t := i8) outPtr v.toBitVec ⋆ R) m' →
              Q (1#32, ()) m'
          | none => False

/-- Specification of `bssl_cbs_get_u16(cbs, out)`:
- When `cbs.len < 2`: returns `0#32` without touching `out` or `cbs->data` (leaves `m` unchanged).
- When `2 ≤ cbs.len`: reads `bs` via `BytesReadable` (RAM or `.rodata`), writes the big-endian
  `UInt16` from `(CbsSpec.init bs).getU16` into `region outPtr 2`, and advances `cbs` by `2`. -/
def bsslCbsGetU16Spec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS),
      if cbs.len.toNat < 2 then
        (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
      else
        ∃ (bs : List UInt8) (R : Mem 64 → Prop),
          bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
          (Eq (cbs.At cbsPtr) ⋆ region outPtr 2 ⋆ R) m ∧
          match (CbsSpec.init bs).getU16 with
          | some (v, _) =>
            ∀ m',
              (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
                cell (t := i16) outPtr v.toBitVec ⋆ R) m' →
              Q (1#32, ()) m'
          | none => False

/-- Specification of `bssl_cbs_get_u24(cbs, out)`:
- When `cbs.len < 3`: returns `0#32` without touching `out` or `cbs->data` (leaves `m` unchanged).
- When `3 ≤ cbs.len`: reads `bs` via `BytesReadable` (RAM or `.rodata`), writes the big-endian
  24-bit `UInt32` from `(CbsSpec.init bs).getU24` into `region outPtr 4`, and advances `cbs` by `3`.
-/
def bsslCbsGetU24Spec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS),
      if cbs.len.toNat < 3 then
        (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
      else
        ∃ (bs : List UInt8) (R : Mem 64 → Prop),
          bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
          (Eq (cbs.At cbsPtr) ⋆ region outPtr 4 ⋆ R) m ∧
          match (CbsSpec.init bs).getU24 with
          | some (v, _) =>
            ∀ m',
              (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
                cell (t := i32) outPtr v.toBitVec ⋆ R) m' →
              Q (1#32, ()) m'
          | none => False

/-- Specification of `bssl_cbs_get_bytes(cbs, out, n)`: never dereferences `cbs->data`!
- When `cbs.len < n`: returns `0#32` without touching `out` (leaves `m` unchanged).
- When `n ≤ cbs.len`: writes `{ data := cbs.data, len := n }` into `region outPtr 16` and
  advances `cbs` to `{ data := cbs.data + n, len := cbs.len - n }`, refining `CbsSpec.getBytes`. -/
def bsslCbsGetBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, n, ()) m Q _ =>
    ∃ (cbs : CBS),
      if cbs.len.toNat < n.toNat then
        (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
      else
        ∃ (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m ∧
          ∀ m',
            (Eq (({ data := cbs.data + n, len := cbs.len - n } : CBS).At cbsPtr) ⋆
              Eq (({ data := cbs.data, len := n } : CBS).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-! ## 2. Atomic Length-Prefixed Readers (`3` functions) -/

/-- Parametric specification for `bssl_cbs_get_u{8,16,24}_len_prefixed(cbs, out)` with `k`-byte
big-endian length prefix (`k ∈ {1, 2, 3}`) and pure parser `parse : CbsSpec → Option _`:
- Rejects `cbs = 0 ∨ out = 0` without touching memory (`Q (0#32, ()) m`).
- Rejects `cbs.len < k` without touching `out` or `cbs->data` (`Q (0#32, ()) m`).
- On payload truncation (`parse = none`), restores `cbs` atomically (`m` unchanged) without
  touching `out`.
- On success (`parse = some (sub, rest)`), writes `sub` into `region outPtr 16` and advances `cbs`
  to `rest`, refining `Ref.CbsSpec.getU{8,16,24}LenPrefixed`. -/
def bsslCbsGetLenPrefixedSpec (ro : RoState) (k : Nat)
    (parse : CbsSpec → Option (CbsSpec × CbsSpec)) : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    if cbsPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else ∃ (cbs : CBS),
      if cbs.len.toNat < k then
        (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
      else
        ∃ (bs : List UInt8),
          bs.length = cbs.len.toNat ∧ BytesReadable ro m cbs.data bs ∧
          match parse (CbsSpec.init bs) with
          | none => (∃ R, (Eq (cbs.At cbsPtr) ⋆ R) m) ∧ Q (0#32, ()) m
          | some (sub, rest) =>
            ∃ (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m ∧
              let k64 := BitVec.ofNat 64 k
              let subLen64 := BitVec.ofNat 64 sub.len
              let cbs' : CBS :=
                { data := cbs.data + k64 + subLen64, len := BitVec.ofNat 64 rest.len }
              let out' : CBS := { data := cbs.data + k64, len := subLen64 }
              ∀ m', (Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) m' →
                Q (1#32, ()) m'

/-- Specification of `bssl_cbs_get_u8_len_prefixed(cbs, out)` refining
`Ref.CbsSpec.getU8LenPrefixed` with atomic rollback on truncation. -/
def bsslCbsGetU8LenPrefixedSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  bsslCbsGetLenPrefixedSpec ro 1 CbsSpec.getU8LenPrefixed

/-- Specification of `bssl_cbs_get_u16_len_prefixed(cbs, out)` refining
`Ref.CbsSpec.getU16LenPrefixed` with atomic rollback on truncation. -/
def bsslCbsGetU16LenPrefixedSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  bsslCbsGetLenPrefixedSpec ro 2 CbsSpec.getU16LenPrefixed

/-- Specification of `bssl_cbs_get_u24_len_prefixed(cbs, out)` refining
`Ref.CbsSpec.getU24LenPrefixed` with atomic rollback on truncation. -/
def bsslCbsGetU24LenPrefixedSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  bsslCbsGetLenPrefixedSpec ro 3 CbsSpec.getU24LenPrefixed

/-! ## 3. Canonical `SpecEntry` Table (`Src/Crypto/Bytestring/Cbs.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `8` functions in `Src.Crypto.Bytestring.Cbs` 1-to-1.
-/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_cbs_init", [i64, i64, i64], [], bsslCbsInitSpec, true⟩
  , ⟨"bssl_cbs_get_u8", [i64, i64], [i32], bsslCbsGetU8Spec ro, true⟩
  , ⟨"bssl_cbs_get_u16", [i64, i64], [i32], bsslCbsGetU16Spec ro, true⟩
  , ⟨"bssl_cbs_get_u24", [i64, i64], [i32], bsslCbsGetU24Spec ro, true⟩
  , ⟨"bssl_cbs_get_bytes", [i64, i64, i64], [i32], bsslCbsGetBytesSpec, true⟩
  , ⟨"bssl_cbs_get_u8_len_prefixed", [i64, i64], [i32], bsslCbsGetU8LenPrefixedSpec ro, true⟩
  , ⟨"bssl_cbs_get_u16_len_prefixed", [i64, i64], [i32], bsslCbsGetU16LenPrefixedSpec ro, true⟩
  , ⟨"bssl_cbs_get_u24_len_prefixed", [i64, i64], [i32], bsslCbsGetU24LenPrefixedSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
