/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

/-!
# Formal Read-Only Separation-Logic Specs & `EnvPinned` Model (`Accel/Hook/Spec`)

Specifies:
1. **Strictly Read-Only Separation-Logic Predicates (`m_rc == 0` Persistent-Safe)**:
   - `packLkHdr` accepts ANY 32-bit `m_rc` (including `m_rc == 0` persistent, ST `> 0`, and
     MT/sticky `< 0` objects), and read-only snapshot predicates (`RoCell64`, `RoCell32`,
     `RoCell8`, `RoBytes`, `RoArray64`, `RoMpz`, `RoNat`, `RoString`) over a fixed upstream
     memory snapshot `m_ro : Mem 64` guarantee exact preservation (`Eq m_ro`) even under
     arbitrary DAG sharing!
2. **All `14` `Hook/Codec` Read-Only `WP` Function Specifications (`XPost := False`)**:
   - `lkRoIsScalarSpec`, `lkRoIsPtrSpec`, `lkRoObjTagSpec`, `lkRoCtorNumObjsSpec`,
     `lkRoCtorGetSpec`, `lkRoCtorGetU8Spec`, `lkRoCtorGetU64Spec`, `lkRoMpzValidSpec`,
     `lkRoNatToU64Spec`, `lkRoNatEqSpec`, `lkRoStringEqSpec`, `lkRoTopSentinelRemSpec`,
     `lkRoSizedBytesLenSpec`, `lkRoSizedBytesCopySpec`.
   - Plus `lkRoNameHashSpec`, `lkRoExprDataSpec`, `lkRoExprIsGroundSpec`, `lkRoExtractNatLitSpec`.
3. **Pure `NON_GROUND_MASK` & `EnvPinned` Tamper-Rejection Model**:
   - Exact bit-field decomposition of `LK_EXPR_NON_GROUND_MASK = 0xFFFFFF0000000000#64`.
   - Pure `HookConstInfo` / `HookPinKind` / `HookEnvModel` capturing `ConstMap` lookup order,
     unforced `Thunk` fail-closed semantics, `EvalFuelFree.fuelAcc` `thmInfo`-or-safe-`axStubInfo`
     pinning, and strict `.value` + `.type` + metadata pinning.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

@[expose] public section

/-! ## 1. Read-Only Separation-Logic Heap Predicates (`m_rc == 0` Persistent-Safe) -/

/-- Pack an 8-byte `LkHookObj` header with arbitrary 32-bit `m_rc` (`0` = persistent, `> 0` = ST,
`< 0` = MT/sticky), `cs_sz`, `num_objs` (`m_other`), and `tag`. -/
def packLkHdr (rc : BitVec 32) (csSz : BitVec 16) (other tag : BitVec 8) : BitVec 64 :=
  rc.setWidth 64 |||
  (csSz.setWidth 64 <<< (32 : BitVec 64)) |||
  (other.setWidth 64 <<< (48 : BitVec 64)) |||
  (tag.setWidth 64 <<< (56 : BitVec 64))

/-- Read-only 24-byte `LkHookMpz` cell at `p` (header + `mp_alloc`, signed `mp_size`, `mp_d`). -/
def lkMpzCell (p : BitVec 64) (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32)
    (mpD : BitVec 64) : Mem 64 → Prop :=
  cell64 p hdr ⋆
  cell (t := i32) (p + 8#64) mpAlloc ⋆
  cell (t := i32) (p + 12#64) mpSize ⋆
  cell64 (p + 16#64) mpD

/-- Extract `m_tag` (bits `56..63`) from an 8-byte `LkHookObj` header word. -/
def hdrTag (hdr : BitVec 64) : BitVec 32 :=
  ((hdr >>> (56 : BitVec 64)) &&& 255#64).setWidth 32

/-- Extract `m_other` (`num_objs`, bits `48..55`) from an 8-byte `LkHookObj` header word. -/
def hdrNumObjs (hdr : BitVec 64) : BitVec 32 :=
  ((hdr >>> (48 : BitVec 64)) &&& 255#64).setWidth 32

/-- Exact `LK_EXPR_NON_GROUND_MASK` constant (`bits 40..63`). -/
def lkNonGroundMask : BitVec 64 := 0xFFFFFF0000000000#64

/-- Pure bit-level groundness predicate on 64-bit `Expr.Data`. -/
def exprDataIsGround (d : BitVec 64) : Bool :=
  (d &&& lkNonGroundMask) == 0#64

/-- Pure extraction of `Expr.Data` flags (`bits 40..43`) and `looseBVarRange` (`bits 44..63`). -/
def exprDataHasFVar (d : BitVec 64) : Bool := ((d >>> (40 : BitVec 64)) &&& 1#64) != 0#64
def exprDataHasExprMVar (d : BitVec 64) : Bool := ((d >>> (41 : BitVec 64)) &&& 1#64) != 0#64
def exprDataHasLevelMVar (d : BitVec 64) : Bool := ((d >>> (42 : BitVec 64)) &&& 1#64) != 0#64
def exprDataHasLevelParam (d : BitVec 64) : Bool := ((d >>> (43 : BitVec 64)) &&& 1#64) != 0#64
def exprDataLooseBVarRange (d : BitVec 64) : Nat := (d >>> (44 : BitVec 64)).toNat

/-! ## 2. Shared Read-Only Snapshot Primitives (`Eq m_ro`, DAG-Sharing Safe) -/

/-- Read-only 64-bit word at `p` inside fixed snapshot `m_ro`. -/
def RoCell64 (m_ro : Mem 64) (p v : BitVec 64) : Prop :=
  ∃ R, (cell64 p v ⋆ R) m_ro

/-- Read-only 32-bit word at `p` inside fixed snapshot `m_ro`. -/
def RoCell32 (m_ro : Mem 64) (p : BitVec 64) (v : BitVec 32) : Prop :=
  ∃ R, (cell (t := i32) p v ⋆ R) m_ro

/-- Read-only byte at `p` inside fixed snapshot `m_ro`. -/
def RoCell8 (m_ro : Mem 64) (p : BitVec 64) (b : BitVec 8) : Prop :=
  ∃ R, (cell (t := i8) p b ⋆ R) m_ro

/-- Read-only byte slice `bs` at `p` inside fixed snapshot `m_ro`. -/
def RoBytes (m_ro : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∃ R, (Eq (bs.At p) ⋆ R) m_ro

/-- Read-only `u64` array `ws` at `p` inside fixed snapshot `m_ro`. -/
def RoArray64 (m_ro : Mem 64) (p : BitVec 64) (ws : List (BitVec 64)) : Prop :=
  ∃ R, (array64 p ws ⋆ R) m_ro

/-- Read-only 24-byte `LkHookMpz` struct at `p` inside fixed snapshot `m_ro`. -/
def RoMpz (m_ro : Mem 64) (p hdr : BitVec 64) (mpAlloc mpSize : BitVec 32)
    (mpD : BitVec 64) : Prop :=
  ∃ R, (lkMpzCell p hdr mpAlloc mpSize mpD ⋆ R) m_ro

/-- Pure top-limb sentinel byte position (`0..7`) matching `lk_ro_top_sentinel_rem`. -/
def topSentinelRemAux (top : BitVec 64) : Nat → Option Nat
  | 0 => if top == 1#64 then some 0 else none
  | k + 1 =>
    let hi := top >>> (BitVec.ofNat 64 ((k + 1) * 8))
    if hi != 0#64 then
      if hi == 1#64 then some (k + 1) else none
    else
      topSentinelRemAux top k

/-- Pure top-limb sentinel decoder (`none` if `top == 0` or leading nonzero byte `≠ 1`). -/
def topSentinelRem? (top : BitVec 64) : Option Nat :=
  if top == 0#64 then none else topSentinelRemAux top 7

/-- Canonical read-only Lean `Nat` inside `m_ro` (tagged scalar `< 2^63` or canonical `LkHookMpz`
with arbitrary `m_rc`, `mp_size > 0`, `mp_alloc >= mp_size`, `mp_d != 0`, nonzero top limb, and
value `>= 2^63`). -/
def RoNat (m_ro : Mem 64) (o : BitVec 64) (n : Nat) : Prop :=
  ((o &&& 1#64) = 1#64 ∧ n = (o >>> (1 : BitVec 64)).toNat) ∨
  (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)),
    o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
    hdrTag hdr = 250#32 ∧
    mpSize.sle 0#32 = false ∧
    mpAlloc.slt mpSize = false ∧
    mpD ≠ 0#64 ∧
    limbs.length = mpSize.toNat ∧
    limbs.length * 8 < 2 ^ 64 ∧
    limbs.getLast? ≠ some 0#64 ∧
    (limbs.length = 1 → (limbs[0]?.getD 0#64).ule 0x7FFFFFFFFFFFFFFF#64 = false) ∧
    RoMpz m_ro o hdr mpAlloc mpSize mpD ∧
    RoArray64 m_ro mpD limbs ∧
    n = limbsVal limbs)

/-- Read-only Lean `String` (`LK_H_TAG_STRING = 249`, `m_size = bs.length`, bytes `bs` at `o + 32`)
inside `m_ro` with arbitrary `m_rc`. -/
def RoString (m_ro : Mem 64) (o : BitVec 64) (bs : List UInt8) : Prop :=
  ∃ (hdr : BitVec 64),
    o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
    hdrTag hdr = 249#32 ∧
    bs.length < 2 ^ 64 ∧
    RoCell64 m_ro o hdr ∧
    RoCell64 m_ro (o + 8#64) (BitVec.ofNat 64 bs.length) ∧
    RoBytes m_ro (o + 32#64) bs

/-! ## 3. Strictly Read-Only `Codec` & Base `WP` Function Specifications (`XPost := False`) -/

/-- `lk_ro_is_scalar(o)`: pure tagged-scalar predicate, zero memory access. -/
def lkRoIsScalarSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    Q (if (o &&& 1#64) == 1#64 then 1#32 else 0#32, ()) m

/-- `lk_ro_is_ptr(o)`: pure non-null heap-pointer predicate, zero memory access. -/
def lkRoIsPtrSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    Q (if o != 0#64 && (o &&& 1#64) == 0#64 then 1#32 else 0#32, ()) m

/-- `lk_ro_obj_tag(o)`: strictly read-only on scalar, NULL, or ANY heap object (`m' = m`). -/
def lkRoObjTagSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ((o &&& 1#64) = 1#64 ∧ Q ((o >>> (1 : BitVec 64)).setWidth 32, ()) m) ∨
    (o = 0#64 ∧ Q (255#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ (cell64 o hdr ⋆ R) m ∧ Q (hdrTag hdr, ()) m)

/-- `lk_ro_ctor_num_objs(o)`: strictly read-only `m_other` read (`m' = m`). -/
def lkRoCtorNumObjsSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ((o = 0#64 ∨ (o &&& 1#64) = 1#64) ∧ Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ (cell64 o hdr ⋆ R) m ∧ Q (hdrNumObjs hdr, ()) m)

/-- `lk_ro_ctor_get(o, i)`: strictly read-only object-field load (`m' = m`). -/
def lkRoCtorGetSpec : Spec [i64, i32] [i64] :=
  fun (o, i, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + (i.setWidth 64 <<< (3 : BitVec 64))) v ⋆ R) m ∧ Q (v, ()) m

/-- `lk_ro_ctor_get_u8(o, off)`: strictly read-only scalar byte load (`m' = m`). -/
def lkRoCtorGetU8Spec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (b : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 8#64 + off.setWidth 64) b ⋆ R) m ∧ Q (b.setWidth 32, ()) m

/-- `lk_ro_ctor_get_u64(o, off)`: strictly read-only scalar `u64` load (`m' = m`). -/
def lkRoCtorGetU64Spec : Spec [i64, i32] [i64] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v, ()) m

/-- `lk_ro_mpz_valid(o)`: strictly read-only validation of signed `LkHookMpz` (`m' = m`). -/
def lkRoMpzValidSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ((o = 0#64 ∨ (o &&& 1#64) = 1#64) ∧ Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ (cell64 o hdr ⋆ R) m ∧
      hdrTag hdr ≠ 250#32 ∧ Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc mpSize mpD ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧
      (mpSize.sle 0#32 = true ∨ mpAlloc.slt mpSize = true ∨ mpD = 0#64) ∧
      Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD top : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc mpSize mpD ⋆
        cell64 (mpD + ((mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64))) top ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧
      mpSize.sle 0#32 = false ∧
      mpAlloc.slt mpSize = false ∧
      mpD ≠ 0#64 ∧
      Q (if top == 0#64 then 0#32 else 1#32, ()) m) ∨
    (∃ (m_ro : Mem 64) (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD top : BitVec 64)
        (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (Eq m_ro ⋆ R) m ∧
      RoMpz m_ro o hdr mpAlloc mpSize mpD ∧
      RoCell64 m_ro (mpD + ((mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64))) top ∧
      hdrTag hdr = 250#32 ∧
      mpSize.sle 0#32 = false ∧
      mpAlloc.slt mpSize = false ∧
      mpD ≠ 0#64 ∧
      Q (if top == 0#64 then 0#32 else 1#32, ()) m)

/-- `lk_ro_nat_to_u64(o, out)`: strictly read-only on `o`; writes ONLY `*out` on success.
Supports scalar, canonical 1-limb MPZ, multi-limb (`mp_size ≠ 1`) rejection, and arbitrary `RoNat`
over fixed `m_ro`. -/
def lkRoNatToU64Spec : Spec [i64, i64] [i32] :=
  fun (o, outPtr, ()) m Q _ =>
    (∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (o &&& 1#64) = 1#64 ∧
      (cell64 outPtr old ⋆ R) m ∧
      ∀ m', (cell64 outPtr (o >>> (1 : BitVec 64)) ⋆ R) m' → Q (1#32, ()) m') ∨
    (∃ (hdr : BitVec 64) (mpAlloc : BitVec 32) (mpD v old : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc 1#32 mpD ⋆ cell64 mpD v ⋆ cell64 outPtr old ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧
      mpAlloc.slt 1#32 = false ∧
      mpD ≠ 0#64 ∧
      v ≠ 0#64 ∧
      (if v.ule 0x7FFFFFFFFFFFFFFF#64 then
        Q (0#32, ()) m
       else
        ∀ m', (lkMpzCell o hdr mpAlloc 1#32 mpD ⋆ cell64 mpD v ⋆ cell64 outPtr v ⋆ R) m' →
          Q (1#32, ()) m')) ∨
    (∃ (m_ro : Mem 64) (n : Nat) (old : BitVec 64) (R : Mem 64 → Prop),
      RoNat m_ro o n ∧
      (Eq m_ro ⋆ cell64 outPtr old ⋆ R) m ∧
      (n < u64Mod → ∀ m', (Eq m_ro ⋆ cell64 outPtr (BitVec.ofNat 64 n) ⋆ R) m' → Q (1#32, ()) m') ∧
      (u64Mod ≤ n → Q (0#32, ()) m))

/-- `lk_ro_nat_eq(a, b)`: strictly read-only exact `Nat` equality over `m_ro` (`m' = m`). -/
def lkRoNatEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (na nb : Nat) (R : Mem 64 → Prop),
      RoNat m_ro a na ∧ RoNat m_ro b nb ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if na == nb then 1#32 else 0#32, ()) m

/-- `lk_ro_string_eq(a, b)`: strictly read-only exact `String` equality over `m_ro` (`m' = m`). -/
def lkRoStringEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (bsa bsb : List UInt8) (R : Mem 64 → Prop),
      RoString m_ro a bsa ∧ RoString m_ro b bsb ∧
      (Eq m_ro ⋆ R) m ∧
      Q (if bsa == bsb then 1#32 else 0#32, ()) m

/-- `lk_ro_top_sentinel_rem(top, out_rem)`: locates the `1` sentinel byte in `top`, writing `*out`
only on success. -/
def lkRoTopSentinelRemSpec : Spec [i64, i64] [i32] :=
  fun (top, outPtr, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 outPtr old ⋆ R) m ∧
      match topSentinelRem? top with
      | none => Q (0#32, ()) m
      | some rem =>
        ∀ m', (cell64 outPtr (BitVec.ofNat 64 rem) ⋆ R) m' → Q (1#32, ()) m'

/-- `lk_ro_sized_bytes_len(o, out_len)`: strictly read-only on `m_ro`; returns `1#32` with exact
`sizedBytesLen? n = some blen` (`blen < maxArenaLen`) written to `*out_len`, or fails closed to
`0#32` while preserving `Eq m_ro`. -/
def lkRoSizedBytesLenSpec : Spec [i64, i64] [i32] :=
  fun (o, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (n : Nat) (old : BitVec 64) (R : Mem 64 → Prop),
      RoNat m_ro o n ∧
      (Eq m_ro ⋆ cell64 outPtr old ⋆ R) m ∧
      (∀ (blen : Nat) (m' : Mem 64),
        sizedBytesLen? n = some blen →
        blen < maxArenaLen →
        (Eq m_ro ⋆ cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) m' →
        Q (1#32, ()) m') ∧
      (∀ (v' : BitVec 64) (m' : Mem 64),
        (Eq m_ro ⋆ cell64 outPtr v' ⋆ R) m' →
        Q (0#32, ()) m')

/-- `lk_ro_sized_bytes_copy(o, dst, cap, out_len)`: strictly read-only on `m_ro`; on `1#32`, writes
`copiedBs` into `dst[0..blen)` with exact `encodeBytesU8 copiedBs = n` and `*out_len = blen`. -/
def lkRoSizedBytesCopySpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (o, dstPtr, cap, outPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (n : Nat) (dstBs : List UInt8) (old : BitVec 64) (R : Mem 64 → Prop),
      RoNat m_ro o n ∧
      dstBs.length = cap.toNat ∧
      (Eq m_ro ⋆ Eq (dstBs.At dstPtr) ⋆ cell64 outPtr old ⋆ R) m ∧
      (∀ (copiedBs tailBs : List UInt8) (m' : Mem 64),
        copiedBs.length + tailBs.length = cap.toNat →
        copiedBs.length < maxArenaLen →
        encodeBytesU8 copiedBs = n →
        (Eq m_ro ⋆ Eq ((copiedBs ++ tailBs).At dstPtr) ⋆
          cell64 outPtr (BitVec.ofNat 64 copiedBs.length) ⋆ R) m' →
        Q (1#32, ()) m') ∧
      (∀ (v' : BitVec 64) (m' : Mem 64),
        (Eq m_ro ⋆ Eq (dstBs.At dstPtr) ⋆ cell64 outPtr v' ⋆ R) m' →
        Q (0#32, ()) m')

/-- `lk_ro_name_hash(n)`: strictly read-only `Name` hash lookup (`m' = m`). -/
def lkRoNameHashSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    (n = 1#64 ∧ Q (1723#64, ()) m) ∨
    (n ≠ 1#64 ∧ (n = 0#64 ∨ (n &&& 1#64) = 1#64) ∧ Q (0#64, ()) m) ∨
    (∃ (h : BitVec 64) (R : Mem 64 → Prop),
      n ≠ 0#64 ∧ (n &&& 1#64) = 0#64 ∧ (cell64 (n + 24#64) h ⋆ R) m ∧ Q (h, ()) m)

/-- `lk_ro_expr_data(o)`: strictly read-only `Expr.Data` load (`m' = m`). -/
def lkRoExprDataSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr d : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (cell64 o hdr ⋆
        cell64 (o + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R) m ∧
      Q (d, ()) m

/-- `lk_ro_expr_is_ground(o)`: strictly read-only cache-invariant groundness check (`m' = m`). -/
def lkRoExprIsGroundSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ((o = 0#64 ∨ (o &&& 1#64) = 1#64) ∧ Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ (cell64 o hdr ⋆ R) m ∧
      (11#32).ult (hdrTag hdr) = true ∧ Q (0#32, ()) m) ∨
    (∃ (hdr d : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (cell64 o hdr ⋆
        cell64 (o + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R) m ∧
      (11#32).ult (hdrTag hdr) = false ∧
      Q (if exprDataIsGround d then 1#32 else 0#32, ()) m)

/-- `lk_ro_extract_nat_lit(expr_o, out_nat)`: strictly read-only on `expr_o`/`lit`; writes ONLY
`*out_nat` on `Expr.lit (.natVal n)` match, leaving `expr_o` & `lit` identically unmodified. -/
def lkRoExtractNatLitSpec : Spec [i64, i64] [i32] :=
  fun (e, outPtr, ()) m Q _ =>
    ((e = 0#64 ∨ (e &&& 1#64) = 1#64) ∧ Q (0#32, ()) m) ∨
    (∃ (hdr : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧ (cell64 e hdr ⋆ R) m ∧
      hdrTag hdr ≠ 9#32 ∧ Q (0#32, ()) m) ∨
    (∃ (eHdr lit : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      (lit = 0#64 ∨ (lit &&& 1#64) = 1#64) ∧
      (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆ R) m ∧
      hdrTag eHdr = 9#32 ∧ Q (0#32, ()) m) ∨
    (∃ (eHdr lit lHdr : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      lit ≠ 0#64 ∧ (lit &&& 1#64) = 0#64 ∧
      (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lHdr ⋆ R) m ∧
      hdrTag eHdr = 9#32 ∧ hdrTag lHdr ≠ 0#32 ∧ Q (0#32, ()) m) ∨
    (∃ (eHdr lit lHdr natObj old : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      lit ≠ 0#64 ∧ (lit &&& 1#64) = 0#64 ∧
      (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆
        cell64 lit lHdr ⋆ cell64 (lit + 8#64) natObj ⋆ cell64 outPtr old ⋆ R) m ∧
      hdrTag eHdr = 9#32 ∧
      hdrTag lHdr = 0#32 ∧
      ∀ m', (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆
              cell64 lit lHdr ⋆ cell64 (lit + 8#64) natObj ⋆ cell64 outPtr natObj ⋆ R) m' →
        Q (1#32, ()) m') ∨
    (∃ (m_ro : Mem 64) (eHdr lit : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      (lit = 0#64 ∨ (lit &&& 1#64) = 1#64) ∧
      RoCell64 m_ro e eHdr ∧ RoCell64 m_ro (e + 8#64) lit ∧
      hdrTag eHdr = 9#32 ∧ (Eq m_ro ⋆ R) m ∧ Q (0#32, ()) m) ∨
    (∃ (m_ro : Mem 64) (eHdr lit lHdr : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      lit ≠ 0#64 ∧ (lit &&& 1#64) = 0#64 ∧
      RoCell64 m_ro e eHdr ∧ RoCell64 m_ro (e + 8#64) lit ∧ RoCell64 m_ro lit lHdr ∧
      hdrTag eHdr = 9#32 ∧ hdrTag lHdr ≠ 0#32 ∧ (Eq m_ro ⋆ R) m ∧ Q (0#32, ()) m) ∨
    (∃ (m_ro : Mem 64) (eHdr lit lHdr natObj old : BitVec 64) (R : Mem 64 → Prop),
      e ≠ 0#64 ∧ (e &&& 1#64) = 0#64 ∧
      lit ≠ 0#64 ∧ (lit &&& 1#64) = 0#64 ∧
      RoCell64 m_ro e eHdr ∧ RoCell64 m_ro (e + 8#64) lit ∧
      RoCell64 m_ro lit lHdr ∧ RoCell64 m_ro (lit + 8#64) natObj ∧
      hdrTag eHdr = 9#32 ∧ hdrTag lHdr = 0#32 ∧
      (Eq m_ro ⋆ cell64 outPtr old ⋆ R) m ∧
      ∀ m', (Eq m_ro ⋆ cell64 outPtr natObj ⋆ R) m' → Q (1#32, ()) m')

/-! ## 4. Pure `EnvPinned` Tamper-Rejection Model & `Kernel_accel ⊆ Kernel_0` -/

/-- Pure model of a `ConstantVal` header (`name`, `levelParams`, `type`). -/
structure HookConstVal where
  name : String
  levelParams : List String
  typeHash : Nat
  deriving DecidableEq

/-- Pure model of a `RecursorRule` (`ctor`, `nfields`, `rhs`). -/
structure HookRecRule where
  ctor : String
  nfields : Nat
  rhsHash : Nat
  deriving DecidableEq

/-- Pure model of Lean `4.37.0` `DefinitionSafety` (`unsafe=0, safe=1, partial=2`). -/
inductive HookDefSafety where
  | unsafe_
  | safe
  | partial_
  deriving DecidableEq

/-- Pure model of Lean `4.37.0` `ConstantInfo` constructors (`0..7`). -/
inductive HookConstInfo where
  | axStubInfo (cval : HookConstVal) (isUnsafe : Bool)
  | defnInfo (cval : HookConstVal) (valHash : Nat) (safety : HookDefSafety) (all : List String)
  | thmInfo (cval : HookConstVal) (valHash : Nat) (all : List String)
  | opaqueInfo (cval : HookConstVal) (isUnsafe : Bool)
  | quotInfo (cval : HookConstVal)
  | inductInfo (cval : HookConstVal) (numParams numIndices numNested : Nat)
      (all ctors : List String) (isRec isUnsafe isRefl : Bool)
  | ctorInfo (cval : HookConstVal) (induct : String) (cidx numParams numFields : Nat)
      (isUnsafe : Bool)
  | recInfo (cval : HookConstVal) (all : List String)
      (numParams numIndices numMotives numMinors : Nat)
      (rules : List HookRecRule) (k isUnsafe : Bool)
  deriving DecidableEq

/-- Pin policy matching `LK_PIN_KIND_*` (`0..4`). -/
inductive HookPinKind where
  | thmOrStub
  | defn
  | induct
  | ctor
  | rec_
  deriving DecidableEq

/-- One `EnvPinned` table entry. -/
structure HookPinSpec where
  name : String
  expected : HookConstInfo
  kind : HookPinKind
  deriving DecidableEq

/-- Pure model of `ImportedTree` read-only lookup (`unforcedThunk` fails closed to `none`). -/
inductive HookImportedResult where
  | found (ci : HookConstInfo)
  | missing
  | unforcedThunk
  deriving DecidableEq

/-- Pure model of `Kernel.Environment` (`localMap` overrides `importedLookup`). -/
structure HookEnvModel where
  localMap : String → Option HookConstInfo
  importedLookup : String → HookImportedResult

/-- Exact read-only lookup model: local `PHashMap` FIRST, then imported `ImportedTree`
(failing closed to `none` on unforced `Thunk`). -/
def hookEnvFindPure (env : HookEnvModel) (name : String) : Option HookConstInfo :=
  match env.localMap name with
  | some ci => some ci
  | none =>
    match env.importedLookup name with
    | .found ci => some ci
    | .missing => none
    | .unforcedThunk => none

/-- Exact `EnvPinned` entry predicate matching `lk_ro_check_pin_entry`. -/
def checkPinEntryPure (got exp : HookConstInfo) (kind : HookPinKind) : Bool :=
  match kind with
  | .thmOrStub =>
    match got, exp with
    | .thmInfo gcv _ _, .thmInfo ecv _ _ => gcv == ecv
    | .axStubInfo gcv false, .thmInfo ecv _ _ => gcv == ecv
    | .thmInfo gcv _ _, .axStubInfo ecv false => gcv == ecv
    | .axStubInfo gcv false, .axStubInfo ecv false => gcv == ecv
    | _, _ => false
  | .defn =>
    match got, exp with
    | .defnInfo gcv gv .safe gall, .defnInfo ecv ev .safe eall =>
      gcv == ecv && gv == ev && gall == eall
    | _, _ => false
  | .induct =>
    match got, exp with
    | .inductInfo gcv gp gi gn gall gct grec false grefl,
      .inductInfo ecv ep ei en eall ect erec false erefl =>
      gcv == ecv && gp == ep && gi == ei && gn == en &&
      gall == eall && gct == ect && grec == erec && grefl == erefl
    | _, _ => false
  | .ctor =>
    match got, exp with
    | .ctorInfo gcv gind gcidx gp gf false, .ctorInfo ecv eind ecidx ep ef false =>
      gcv == ecv && gind == eind && gcidx == ecidx && gp == ep && gf == ef
    | _, _ => false
  | .rec_ =>
    match got, exp with
    | .recInfo gcv gall gp gi gm gmin gr gk false,
      .recInfo ecv eall ep ei em emin er ek false =>
      gcv == ecv && gall == eall && gp == ep && gi == ei &&
      gm == em && gmin == emin && gr == er && gk == ek
    | _, _ => false

/-- Whole-table `EnvPinned` check matching `lk_ro_verify_env_pinned`. -/
def verifyEnvPinnedPure (env : HookEnvModel) (table : List HookPinSpec) : Bool :=
  table.all fun entry =>
    match hookEnvFindPure env entry.name with
    | none => false
    | some got => checkPinEntryPure got entry.expected entry.kind

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
