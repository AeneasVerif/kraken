/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# AIGER 1.9 Pure Header & Property Parser Contracts (`Cec/FrontDoor19/Spec/Header.lean`)

Pure FrameCalc V2 contracts for `fd19_hdr_tail`, `fd19_hdr_field`, `fd19_skip_lits`,
`fd19_sum_sizes`, and `fd19_latch_rst` (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

/-- Map `LatchReset` to C0 32-bit reset class (`0`/`1`/`2`). -/
@[expose] public def fd19RstClass : LatchReset → BitVec 32
  | .zero => 0#32
  | .one => 1#32
  | .undef => 2#32

/-- Pure one-latch step matching `parseLatchesAux` when `idx < total`. -/
@[expose] public def parseOneLatch (bs : List UInt8) (I M idx pos : Nat) :
    Option (UInt32 × LatchReset × Nat) :=
  match parseDec bs pos with
  | none => none
  | some (nxt, pos1) =>
    if 2 * M + 1 < nxt.toNat then none
    else if h : pos1 < bs.length then
      let b := bs[pos1]
      if b == 10 then some (nxt, .zero, pos1 + 1)
      else if b == 32 then
        match parseDec bs (pos1 + 1) with
        | none => none
        | some (rst, pos2) =>
          match parseCh bs pos2 10 with
          | none => none
          | some pos3 =>
            if rst == 0 then some (nxt, .zero, pos3)
            else if rst == 1 then some (nxt, .one, pos3)
            else if rst.toNat == 2 * (I + 1 + idx) then some (nxt, .undef, pos3)
            else none
      else none
    else none

/-- Contract for `fd19_hdr_tail(b, n, pos, target)`. -/
@[expose] public def fd19HdrTailSpec : Spec [i64, i64, i64, i32] [.bool, i64, i32] :=
  fun (b, n, pos, target, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (val : BitVec 32) m',
        (ok = true →
          ∃ fields,
            parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] = some (fields, pos'.toNat) ∧
            val.toNat = fields.getD target.toNat 0) →
        (ok = false →
          parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] = none) →
        (bytesMem b bs ⋆ R) m' →
        Q (ok, pos', val, ()) m')

/-- Contract for `fd19_hdr_field(b, n, target)`. -/
@[expose] public def fd19HdrFieldSpec : Spec [i64, i64, i32] [.bool, i64, i32] :=
  fun (b, n, target, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (val : BitVec 32) m',
        (ok = true →
          ∃ M I L O A p13 fields,
            parseAigerHdrPrefix (bs.take n.toNat) = some (M, I, L, O, A, p13) ∧
            parseHdr19Tail (bs.take n.toNat) p13 4 [] = some (fields, pos'.toNat) ∧
            val.toNat = fields.getD target.toNat 0) →
        (ok = false →
          ∀ M I L O A p13,
            parseAigerHdrPrefix (bs.take n.toNat) = some (M, I, L, O, A, p13) →
            parseHdr19Tail (bs.take n.toNat) p13 4 [] = none) →
        (bytesMem b bs ⋆ R) m' →
        Q (ok, pos', val, ()) m')

/-- Contract for `fd19_skip_lits(b, n, p, cnt, maxlit)`. -/
@[expose] public def fd19SkipLitsSpec : Spec [i64, i64, i64, i64, i32] [.bool, i64] :=
  fun (b, n, pos, cnt, maxlit, ()) m Q _ =>
    ∃ (bs : List UInt8) (M : Nat) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      M ≤ fdAigerMaxMNat ∧
      maxlit.toNat = 2 * M + 1 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) m',
        (ok = true →
          ∃ arr,
            parseLitSecAux (bs.take n.toNat) M cnt.toNat pos.toNat #[] =
              some (arr, pos'.toNat)) →
        (bytesMem b bs ⋆ R) m' →
        Q (ok, pos', ()) m')

/-- Contract for `fd19_sum_sizes(b, n, p, cnt)`. -/
@[expose] public def fd19SumSizesSpec : Spec [i64, i64, i64, i32] [.bool, i64, i64] :=
  fun (b, n, pos, cnt, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (sum : BitVec 64) m',
        (ok = true →
          ∃ sizes,
            parseJusticeSizesAux (bs.take n.toNat) cnt.toNat pos.toNat #[] =
              some (sizes, pos'.toNat) ∧
            sum.toNat = sizes.foldl (· + ·) 0) →
        (bytesMem b bs ⋆ R) m' →
        Q (ok, pos', sum, ()) m')

/-- Contract for `fd19_latch_rst(b, n, p, I, idx, maxlit)`. -/
@[expose] public def fd19LatchRstSpec :
    Spec [i64, i64, i64, i32, i32, i32] [.bool, i64, i32] :=
  fun (b, n, pos, vI, idx, maxlit, ()) m Q _ =>
    ∃ (bs : List UInt8) (M : Nat) (R : Mem 64 → Prop),
      n.toNat ≤ bs.length ∧
      b.toNat + n.toNat < 2 ^ 64 ∧
      M ≤ fdAigerMaxMNat ∧
      maxlit.toNat = 2 * M + 1 ∧
      vI.toNat + 1 + idx.toNat < 2 ^ 31 ∧
      (bytesMem b bs ⋆ R) m ∧
      (∀ (ok : Bool) (pos' : BitVec 64) (cls : BitVec 32) m',
        (ok = true →
          ∃ nxt r,
            parseOneLatch (bs.take n.toNat) vI.toNat M idx.toNat pos.toNat =
              some (nxt, r, pos'.toNat) ∧
            cls = fd19RstClass r) →
        (bytesMem b bs ⋆ R) m' →
        Q (ok, pos', cls, ()) m')

end LeanQbe.T.Examples.Cec.FrontDoor19.Spec
