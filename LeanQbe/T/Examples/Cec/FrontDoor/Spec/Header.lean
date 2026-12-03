/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core

/-!
# Low-Level Primitives Specifications (`Cec/FrontDoor/Spec/Header.lean`)

Pure FrameCalc V2 contracts for `fd_rd32`, `fd_wr32`, `fd_rd32_at`, `fd_pch`, `fd_pnum`,
and `fd_pvarint` (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

/-- Contract for `fd_rd32(p)`. -/
@[expose] public def fdRd32Spec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      4 ≤ bs.length ∧
      (bytesMem p bs ⋆ R) m ∧
      Q ((fdRd32At bs 0).toBitVec, ()) m

/-- Contract for `fd_wr32(p, v)`: writes 4 LE bytes `u32LE v.toNat` at `p`. -/
@[expose] public def fdWr32Spec : Spec [i64, i32] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 4 ∧
      (bytesMem p bs ⋆ R) m ∧
      ∀ m', (bytesMem p (u32LE v.toNat) ⋆ R) m' → Q () m'

/-- Contract for `fd_rd32_at(b, n, pos)`. -/
@[expose] public def fdRd32AtSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (b, n, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (v : BitVec 32),
        (ok = true ↔ ∃ w nextPos,
          rd32LE (bs.take n.toNat) pos.toNat = some (w, nextPos) ∧
          v = w.toBitVec) →
        (ok = false → rd32LE (bs.take n.toNat) pos.toNat = none) →
        Q (ok, v, ()) m)

/-- Contract for `fd_pch(b, n, pos, c)`. -/
@[expose] public def fdPchSpec : Spec [i64, i64, i64, i8] [.bool, i64] :=
  fun (b, n, pos, c, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64),
        (ok = true → parseCh (bs.take n.toNat) pos.toNat (UInt8.ofBitVec c) = some pos'.toNat) →
        (ok = false → parseCh (bs.take n.toNat) pos.toNat (UInt8.ofBitVec c) = none) →
        Q (ok, pos', ()) m)

/-- Contract for `fd_pnum(b, n, pos)`. -/
@[expose] public def fdPnumSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (b, n, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (v : BitVec 32),
        (ok = true →
          parseDec (bs.take n.toNat) pos.toNat = some (UInt32.ofBitVec v, pos'.toNat)) →
        (ok = false → parseDec (bs.take n.toNat) pos.toNat = none) →
        Q (ok, pos', v, ()) m)

/-- Contract for `fd_pvarint(b, n, pos)`. -/
@[expose] public def fdPvarintSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (b, n, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (v : BitVec 32),
        (ok = true →
          parseVarint (bs.take n.toNat) pos.toNat = some (UInt32.ofBitVec v, pos'.toNat)) →
        (ok = false → parseVarint (bs.take n.toNat) pos.toNat = none) →
        Q (ok, pos', v, ()) m)

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
