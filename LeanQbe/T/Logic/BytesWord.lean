/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
meta import LeanQbe.T.Logic.FrameCalc.Registry

/-!
# Canonical LE/BE Multi-Byte Word Codecs, `bswap`, & Store Fusion (`LeanQbe.T.Logic.BytesWord`)

Shared pure-kernel (`<= std3`, zero `public meta import`, zero recursive `@[expose] public def`
realizations) byte/word codec and `FrameCalc.Std.Bytes` store/load fusion toolkit:

1. **LE & BE `u16` / `u24` / `u32` / `u64` Byte-Slice <-> `BitVec` / `UInt*` Pack & Unpack**:
   * `byteOf`, `packU{16,24,32,64}{LE,BE}`, `u{16,24,32,64}ToBytes{LE,BE}`,
     `readU{16,24,32,64}{LE,BE}`, `writeU{16,24,32,64}{LE,BE}` with round-trip, length, and
     read-over-write (`self` / disjoint `ne`) theorems, plus `Int.toBytes` / `Int.ofBytes` bridges.
2. **`bswap16` / `bswap32` / `bswap64` Bridges**:
   * Involutivity, LE <-> BE pack/read/serialize equivalence, byte reversal, and C0 shift-mask
     normal forms.
3. **`bytesToWords32/64` <-> `wordsToBytes32/64` (LE & BE)**:
   * Non-recursive `(List.range ...).map` / `List.flatMap` word-slice views with round-trip,
     indexing, update, and `array` / `array64` <-> `bytes` separation-logic bridges.
4. **`FrameCalc.Std.Bytes` Multi-Byte Store/Load Fusion**:
   * One-shot collapse of sequential 1-byte stores and direct `i16`/`i32`/`i64` cell stores.
-/

set_option autoImplicit false

namespace LeanQbe.T.BytesWord

open LeanQbe.T
open LeanQbe.T.FC.Index64

/-! ## 1. Non-Recursive LE/BE `u16` / `u24` / `u32` / `u64` Pack, Unpack, & Slice Definitions -/

@[expose] public def byteOf {w : Nat} (v : BitVec w) (k : Nat) : UInt8 :=
  UInt8.ofBitVec ((v >>> (8 * k)).setWidth 8)
@[expose] public def u8Bv (w : Nat) (b : UInt8) : BitVec w :=
  b.toBitVec.setWidth w
@[expose] public def packU16LE (b0 b1 : UInt8) : BitVec 16 :=
  u8Bv 16 b0 ||| (u8Bv 16 b1 <<< 8)
@[expose] public def packU16BE (b0 b1 : UInt8) : BitVec 16 :=
  (u8Bv 16 b0 <<< 8) ||| u8Bv 16 b1
@[expose] public def packU24LE (b0 b1 b2 : UInt8) : BitVec 24 :=
  u8Bv 24 b0 ||| (u8Bv 24 b1 <<< 8) ||| (u8Bv 24 b2 <<< 16)
@[expose] public def packU24BE (b0 b1 b2 : UInt8) : BitVec 24 :=
  (u8Bv 24 b0 <<< 16) ||| (u8Bv 24 b1 <<< 8) ||| u8Bv 24 b2
@[expose] public def packU32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  u8Bv 32 b0 ||| (u8Bv 32 b1 <<< 8) ||| (u8Bv 32 b2 <<< 16) ||| (u8Bv 32 b3 <<< 24)
@[expose] public def packU32BE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (u8Bv 32 b0 <<< 24) ||| (u8Bv 32 b1 <<< 16) ||| (u8Bv 32 b2 <<< 8) ||| u8Bv 32 b3
@[expose] public def packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  u8Bv 64 b0 ||| (u8Bv 64 b1 <<< 8) ||| (u8Bv 64 b2 <<< 16) ||| (u8Bv 64 b3 <<< 24) |||
  (u8Bv 64 b4 <<< 32) ||| (u8Bv 64 b5 <<< 40) ||| (u8Bv 64 b6 <<< 48) ||| (u8Bv 64 b7 <<< 56)
@[expose] public def packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  (u8Bv 64 b0 <<< 56) ||| (u8Bv 64 b1 <<< 48) ||| (u8Bv 64 b2 <<< 40) ||| (u8Bv 64 b3 <<< 32) |||
  (u8Bv 64 b4 <<< 24) ||| (u8Bv 64 b5 <<< 16) ||| (u8Bv 64 b6 <<< 8) ||| u8Bv 64 b7
@[expose] public def packUInt16LE (b0 b1 : UInt8) : UInt16 := UInt16.ofBitVec (packU16LE b0 b1)
@[expose] public def packUInt16BE (b0 b1 : UInt8) : UInt16 := UInt16.ofBitVec (packU16BE b0 b1)
@[expose] public def packUInt32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofBitVec (packU32LE b0 b1 b2 b3)
@[expose] public def packUInt32BE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofBitVec (packU32BE b0 b1 b2 b3)
@[expose] public def packUInt64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofBitVec (packU64LE b0 b1 b2 b3 b4 b5 b6 b7)
@[expose] public def packUInt64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofBitVec (packU64BE b0 b1 b2 b3 b4 b5 b6 b7)
@[expose] public def u16ToBytesLE (v : BitVec 16) : List UInt8 := [byteOf v 0, byteOf v 1]
@[expose] public def u16ToBytesBE (v : BitVec 16) : List UInt8 := [byteOf v 1, byteOf v 0]
@[expose] public def u24ToBytesLE (v : BitVec 24) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2]
@[expose] public def u24ToBytesBE (v : BitVec 24) : List UInt8 :=
  [byteOf v 2, byteOf v 1, byteOf v 0]
@[expose] public def u32ToBytesLE (v : BitVec 32) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3]
@[expose] public def u32ToBytesBE (v : BitVec 32) : List UInt8 :=
  [byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0]
@[expose] public def u64ToBytesLE (v : BitVec 64) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3,
   byteOf v 4, byteOf v 5, byteOf v 6, byteOf v 7]
@[expose] public def u64ToBytesBE (v : BitVec 64) : List UInt8 :=
  [byteOf v 7, byteOf v 6, byteOf v 5, byteOf v 4,
   byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0]
@[expose] public def readU16LE (bs : List UInt8) (off : Nat) : BitVec 16 :=
  packU16LE (bs.getD off 0) (bs.getD (off + 1) 0)
@[expose] public def readU16BE (bs : List UInt8) (off : Nat) : BitVec 16 :=
  packU16BE (bs.getD off 0) (bs.getD (off + 1) 0)
@[expose] public def readU24LE (bs : List UInt8) (off : Nat) : BitVec 24 :=
  packU24LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)
@[expose] public def readU24BE (bs : List UInt8) (off : Nat) : BitVec 24 :=
  packU24BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)
@[expose] public def readU32LE (bs : List UInt8) (off : Nat) : BitVec 32 :=
  packU32LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
@[expose] public def readU32BE (bs : List UInt8) (off : Nat) : BitVec 32 :=
  packU32BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
@[expose] public def readU64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  packU64LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)
@[expose] public def readU64BE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  packU64BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)
@[expose] public def writeU16LE (bs : List UInt8) (off : Nat) (v : BitVec 16) : List UInt8 :=
  (bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)
@[expose] public def writeU16BE (bs : List UInt8) (off : Nat) (v : BitVec 16) : List UInt8 :=
  (bs.set off (byteOf v 1)).set (off + 1) (byteOf v 0)
@[expose] public def writeU24LE (bs : List UInt8) (off : Nat) (v : BitVec 24) : List UInt8 :=
  ((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set (off + 2) (byteOf v 2)
@[expose] public def writeU24BE (bs : List UInt8) (off : Nat) (v : BitVec 24) : List UInt8 :=
  ((bs.set off (byteOf v 2)).set (off + 1) (byteOf v 1)).set (off + 2) (byteOf v 0)
@[expose] public def writeU32LE (bs : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  (((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set
    (off + 2) (byteOf v 2)).set (off + 3) (byteOf v 3)
@[expose] public def writeU32BE (bs : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  (((bs.set off (byteOf v 3)).set (off + 1) (byteOf v 2)).set
    (off + 2) (byteOf v 1)).set (off + 3) (byteOf v 0)
@[expose] public def writeU64LE (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  (((((((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set
    (off + 2) (byteOf v 2)).set (off + 3) (byteOf v 3)).set
    (off + 4) (byteOf v 4)).set (off + 5) (byteOf v 5)).set
    (off + 6) (byteOf v 6)).set (off + 7) (byteOf v 7)
@[expose] public def writeU64BE (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  (((((((bs.set off (byteOf v 7)).set (off + 1) (byteOf v 6)).set
    (off + 2) (byteOf v 5)).set (off + 3) (byteOf v 4)).set
    (off + 4) (byteOf v 3)).set (off + 5) (byteOf v 2)).set
    (off + 6) (byteOf v 1)).set (off + 7) (byteOf v 0)

@[expose] public def bswap16 (w : BitVec 16) : BitVec 16 :=
  packU16BE (byteOf w 0) (byteOf w 1)
@[expose] public def bswap32 (w : BitVec 32) : BitVec 32 :=
  packU32BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
@[expose] public def bswap64 (w : BitVec 64) : BitVec 64 :=
  packU64BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
    (byteOf w 4) (byteOf w 5) (byteOf w 6) (byteOf w 7)
@[expose] public def bytesToWords32 (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length / 4)).map fun i => readU32LE bs (4 * i)
@[expose] public def wordsToBytes32 (ws : List (BitVec 32)) : List UInt8 :=
  ws.flatMap u32ToBytesLE
@[expose] public def bytesToWords32BE (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length / 4)).map fun i => readU32BE bs (4 * i)
@[expose] public def wordsToBytes32BE (ws : List (BitVec 32)) : List UInt8 :=
  ws.flatMap u32ToBytesBE
@[expose] public def bytesToWords64 (bs : List UInt8) : List (BitVec 64) :=
  (List.range (bs.length / 8)).map fun i => readU64LE bs (8 * i)
@[expose] public def wordsToBytes64 (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap u64ToBytesLE
@[expose] public def bytesToWords64BE (bs : List UInt8) : List (BitVec 64) :=
  (List.range (bs.length / 8)).map fun i => readU64BE bs (8 * i)
@[expose] public def wordsToBytes64BE (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap u64ToBytesBE

/-! ## 2. Pack / Unpack Round-Trip & `byteOf` Algebra -/

public section

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_abs (k : Nat) {q : Nat} (h : q + k < k) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left k q) h
private theorem lt_of_add_le0 {off n len : Nat} (h : off + n ≤ len)
    (hn : decide (0 < n) = true) : off < len :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true hn)) h
private theorem lt_of_add_le {off k n len : Nat} (h : off + n ≤ len)
    (hk : decide (k < n) = true) : off + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true hk) off) h
private theorem mul_div_eq {n k : Nat} (h : n % k = 0) : k * (n / k) = n := by
  have h1 := Nat.div_add_mod n k; rw [h, Nat.add_zero] at h1; exact h1
private theorem mul_add_le_of_div_lt {i n k : Nat} (h : i < n / k) : k * i + k ≤ n :=
  Nat.le_trans (Nat.mul_succ k i ▸ Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)) (Nat.mul_div_le n k)
private theorem div_lt_of_add_le {off k m : Nat} (hmod : off % k = 0)
    (hk : decide (0 < k) = true) (hbnd : off + k ≤ k * m) : off / k < m := by
  have h1 : k * (off / k + 1) ≤ k * m := by rw [Nat.mul_succ, mul_div_eq hmod]; exact hbnd
  exact Nat.le_of_mul_le_mul_left h1 (d_true hk)
private theorem mul_succ_ge (k i : Nat) : k ≤ k * (i + 1) :=
  Nat.mul_succ k i ▸ Nat.le_add_left k (k * i)
private theorem mul_succ_sub (k i : Nat) : k * (i + 1) - k = k * i := by
  rw [Nat.mul_succ, Nat.add_sub_cancel]
private theorem mul_succ_add_sub (k i : Nat) : k * (i + 1) + k - k = k * i + k := by
  rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm k k, ← Nat.add_assoc, Nat.add_sub_cancel]
private theorem disj_ne {off1 off2 n a b : Nat} (hd : off1 + n ≤ off2 ∨ off2 + n ≤ off1)
    (ha : decide (a < n) = true) (hb : decide (b < n) = true) : off1 + a ≠ off2 + b := by
  rcases hd with h | h
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true ha) _)
      (Nat.le_trans h (Nat.le_add_right _ _)))
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true hb) _)
      (Nat.le_trans h (Nat.le_add_right _ _)))
private theorem disj_ne0 {off1 off2 n b : Nat} (hd : off1 + n ≤ off2 ∨ off2 + n ≤ off1)
    (hn : decide (0 < n) = true) (hb : decide (b < n) = true) : off1 ≠ off2 + b := by
  simpa only [Nat.add_zero] using disj_ne (a := 0) hd hn hb
@[simp, scoped grind =]
theorem byteOf_toBitVec {w : Nat} (v : BitVec w) (k : Nat) :
    (byteOf v k).toBitVec = (v >>> (8 * k)).setWidth 8 :=
  UInt8.toBitVec_ofBitVec _
theorem byteOf_eq_ofNat {w : Nat} (v : BitVec w) (k : Nat) :
    byteOf v k = UInt8.ofNat ((v.toNat >>> (8 * k)) % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [byteOf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

private theorem byteOf_getLsbD_bw {w : Nat} (x : BitVec w) (k i : Nat) (hi : i < 8) :
    (byteOf x k).toBitVec.getLsbD i = x.getLsbD (8 * k + i) := by
  simp only [byteOf_toBitVec, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, Nat.add_comm]
private theorem div8_eq_iff (j k : Nat) : j / 8 = k ↔ 8 * k ≤ j ∧ j < 8 * k + 8 := by
  constructor
  · intro h
    have hm := Nat.div_add_mod j 8; rw [h] at hm
    exact ⟨hm ▸ Nat.le_add_right (8 * k) (j % 8),
      hm ▸ Nat.add_lt_add_left (Nat.mod_lt j (d_true (p := 0 < 8) rfl)) (8 * k)⟩
  · rintro ⟨h1, h2⟩
    have hlt : j - 8 * k < 8 := Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm (8 * k) 8 ▸ h2)
    have hEq : j = 8 * k + (j - 8 * k) := (Nat.add_sub_of_le h1).symm
    rw [hEq, Nat.mul_add_div (d_true (p := 0 < 8) rfl), Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem sub_mul8_of_div8 {j k : Nat} (h : j / 8 = k) : j - 8 * k = j % 8 := by
  have hm := Nat.div_add_mod j 8; rw [h] at hm
  conv => lhs; rw [← hm]
  exact Nat.add_sub_cancel_left (8 * k) (j % 8)
private theorem u8Bv_shl8_getLsbD {w : Nat} (b : UInt8) (k j : Nat) (hj : j < w) :
    (u8Bv w b <<< (8 * k)).getLsbD j =
      if j / 8 = k then b.toBitVec.getLsbD (j % 8) else false := by
  dsimp only [u8Bv]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
  by_cases hq : j / 8 = k
  · have ⟨hlo, _⟩ := (div8_eq_iff j k).mp hq
    have hsub : j - 8 * k = j % 8 := sub_mul8_of_div8 hq
    have hnl : ¬(j < 8 * k) := Nat.not_lt_of_ge hlo
    have hltw : j % 8 < w := hsub ▸ Nat.lt_of_le_of_lt (Nat.sub_le j (8 * k)) hj
    simp only [hq, hnl, hsub, hltw, ↓reduceIte, decide_false, Bool.not_false, decide_true,
      Bool.true_and]
  · simp only [hq, ↓reduceIte]
    by_cases hlt : j < 8 * k
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
    · have hge : 8 * k ≤ j := Nat.le_of_not_lt hlt
      have h8 : 8 ≤ j - 8 * k := by
        have hnot : ¬(j < 8 * k + 8) := fun hlt2 => hq ((div8_eq_iff j k).mpr ⟨hge, hlt2⟩)
        exact Nat.le_sub_of_add_le (Nat.add_comm 8 (8 * k) ▸ Nat.le_of_not_lt hnot)
      simp only [BitVec.getLsbD_of_ge _ _ h8, Bool.and_false]

private theorem u8Bv_getLsbD_div {w : Nat} (b : UInt8) (j : Nat) (hj : j < w) :
    (u8Bv w b).getLsbD j = if j / 8 = 0 then b.toBitVec.getLsbD (j % 8) else false := by
  simpa only [Nat.mul_zero, BitVec.shiftLeft_zero] using u8Bv_shl8_getLsbD (w := w) b 0 j hj
private theorem or2_sel {q : Nat} (hq : q < 2) (f0 f1 : Bool) :
    ((if q = 0 then f0 else false) || (if q = 1 then f1 else false)) = [f0, f1].getD q false := by
  rcases q with _ | _ | _
  · cases f0 <;> rfl
  · cases f1 <;> rfl
  · exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
private theorem or3_sel {q : Nat} (hq : q < 3) (f0 f1 f2 : Bool) :
    ((if q = 0 then f0 else false) || (if q = 1 then f1 else false) ||
      (if q = 2 then f2 else false)) = [f0, f1, f2].getD q false := by
  rcases q with _ | _ | _ | _
  · cases f0 <;> rfl
  · cases f1 <;> rfl
  · cases f2 <;> rfl
  · exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
private theorem or4_sel {q : Nat} (hq : q < 4) (f0 f1 f2 f3 : Bool) :
    ((if q = 0 then f0 else false) || (if q = 1 then f1 else false) ||
      (if q = 2 then f2 else false) || (if q = 3 then f3 else false)) =
      [f0, f1, f2, f3].getD q false := by
  rcases q with _ | _ | _ | _ | _
  · cases f0 <;> rfl
  · cases f1 <;> rfl
  · cases f2 <;> rfl
  · cases f3 <;> rfl
  · exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
private theorem or8_sel {q : Nat} (hq : q < 8) (f0 f1 f2 f3 f4 f5 f6 f7 : Bool) :
    ((if q = 0 then f0 else false) || (if q = 1 then f1 else false) ||
      (if q = 2 then f2 else false) || (if q = 3 then f3 else false) ||
      (if q = 4 then f4 else false) || (if q = 5 then f5 else false) ||
      (if q = 6 then f6 else false) || (if q = 7 then f7 else false)) =
      [f0, f1, f2, f3, f4, f5, f6, f7].getD q false := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases f0 <;> rfl
  · cases f1 <;> rfl
  · cases f2 <;> rfl
  · cases f3 <;> rfl
  · cases f4 <;> rfl
  · cases f5 <;> rfl
  · cases f6 <;> rfl
  · cases f7 <;> rfl
  · exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 8 _))
private theorem or_rev3 {w : Nat} (a b c : BitVec w) : (a ||| b ||| c) = (c ||| b ||| a) := by
  rw [BitVec.or_comm (a ||| b) c, BitVec.or_comm a b, BitVec.or_assoc]
private theorem or_rev4 {w : Nat} (a b c d : BitVec w) :
    (a ||| b ||| c ||| d) = (d ||| c ||| b ||| a) := by
  rw [BitVec.or_comm _ d, or_rev3 a b c, ← BitVec.or_assoc, ← BitVec.or_assoc]
private theorem or_rev8 {w : Nat} (a b c d e f g h : BitVec w) :
    (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) =
      (h ||| g ||| f ||| e ||| d ||| c ||| b ||| a) := by
  have h1 : (a ||| b ||| c ||| d) ||| (e ||| f ||| g ||| h) =
      (h ||| g ||| f ||| e) ||| (d ||| c ||| b ||| a) := by
    rw [BitVec.or_comm, or_rev4 e f g h, or_rev4 a b c d]
  simpa only [BitVec.or_assoc] using h1
private theorem packU16BE_eq_LE (b0 b1 : UInt8) : packU16BE b0 b1 = packU16LE b1 b0 :=
  BitVec.or_comm _ _
private theorem packU24BE_eq_LE (b0 b1 b2 : UInt8) : packU24BE b0 b1 b2 = packU24LE b2 b1 b0 :=
  or_rev3 _ _ _
private theorem packU32BE_eq_LE (b0 b1 b2 b3 : UInt8) :
    packU32BE b0 b1 b2 b3 = packU32LE b3 b2 b1 b0 := or_rev4 _ _ _ _
private theorem packU64BE_eq_LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    packU64BE b0 b1 b2 b3 b4 b5 b6 b7 = packU64LE b7 b6 b5 b4 b3 b2 b1 b0 :=
  or_rev8 _ _ _ _ _ _ _ _
private theorem packU16LE_getLsbD (b0 b1 : UInt8) (j : Nat) (hj : j < 16) :
    (packU16LE b0 b1).getLsbD j = ([b0, b1].getD (j / 8) 0).toBitVec.getLsbD (j % 8) := by
  change (u8Bv 16 b0 ||| (u8Bv 16 b1 <<< (8 * 1))).getLsbD j = _
  rw [BitVec.getLsbD_or, u8Bv_getLsbD_div _ j hj, u8Bv_shl8_getLsbD _ 1 j hj,
    or2_sel (Nat.div_lt_of_lt_mul hj)]
  rcases hq : j / 8 with _ | _ | _ <;>
    first | rfl | exact (lt_abs 2 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

private theorem packU24LE_getLsbD (b0 b1 b2 : UInt8) (j : Nat) (hj : j < 24) :
    (packU24LE b0 b1 b2).getLsbD j = ([b0, b1, b2].getD (j / 8) 0).toBitVec.getLsbD (j % 8) := by
  change (u8Bv 24 b0 ||| (u8Bv 24 b1 <<< (8 * 1)) ||| (u8Bv 24 b2 <<< (8 * 2))).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, u8Bv_getLsbD_div _ j hj,
    u8Bv_shl8_getLsbD _ 1 j hj, u8Bv_shl8_getLsbD _ 2 j hj, or3_sel (Nat.div_lt_of_lt_mul hj)]
  rcases hq : j / 8 with _ | _ | _ | _ <;>
    first | rfl | exact (lt_abs 3 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

private theorem packU32LE_getLsbD (b0 b1 b2 b3 : UInt8) (j : Nat) (hj : j < 32) :
    (packU32LE b0 b1 b2 b3).getLsbD j =
      ([b0, b1, b2, b3].getD (j / 8) 0).toBitVec.getLsbD (j % 8) := by
  change (u8Bv 32 b0 ||| (u8Bv 32 b1 <<< (8 * 1)) |||
    (u8Bv 32 b2 <<< (8 * 2)) ||| (u8Bv 32 b3 <<< (8 * 3))).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, u8Bv_getLsbD_div _ j hj,
    u8Bv_shl8_getLsbD _ 1 j hj, u8Bv_shl8_getLsbD _ 2 j hj, u8Bv_shl8_getLsbD _ 3 j hj,
    or4_sel (Nat.div_lt_of_lt_mul hj)]
  rcases hq : j / 8 with _ | _ | _ | _ | _ <;>
    first | rfl | exact (lt_abs 4 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

private theorem packU64LE_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (j : Nat) (hj : j < 64) :
    (packU64LE b0 b1 b2 b3 b4 b5 b6 b7).getLsbD j =
      ([b0, b1, b2, b3, b4, b5, b6, b7].getD (j / 8) 0).toBitVec.getLsbD (j % 8) := by
  change (u8Bv 64 b0 ||| (u8Bv 64 b1 <<< (8 * 1)) ||| (u8Bv 64 b2 <<< (8 * 2)) |||
    (u8Bv 64 b3 <<< (8 * 3)) ||| (u8Bv 64 b4 <<< (8 * 4)) ||| (u8Bv 64 b5 <<< (8 * 5)) |||
    (u8Bv 64 b6 <<< (8 * 6)) ||| (u8Bv 64 b7 <<< (8 * 7))).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, u8Bv_getLsbD_div _ j hj,
    u8Bv_shl8_getLsbD _ 1 j hj, u8Bv_shl8_getLsbD _ 2 j hj, u8Bv_shl8_getLsbD _ 3 j hj,
    u8Bv_shl8_getLsbD _ 4 j hj, u8Bv_shl8_getLsbD _ 5 j hj, u8Bv_shl8_getLsbD _ 6 j hj,
    u8Bv_shl8_getLsbD _ 7 j hj, or8_sel (Nat.div_lt_of_lt_mul hj)]
  rcases hq : j / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | exact (lt_abs 8 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

private theorem getD_byteOf2 {v : BitVec 16} {q : Nat} (hq : q < 2) :
    [byteOf v 0, byteOf v 1].getD q 0 = byteOf v q := by
  rcases q with _ | _ | _ <;> first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
private theorem getD_byteOf3 {v : BitVec 24} {q : Nat} (hq : q < 3) :
    [byteOf v 0, byteOf v 1, byteOf v 2].getD q 0 = byteOf v q := by
  rcases q with _ | _ | _ | _ <;>
    first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
private theorem getD_byteOf4 {v : BitVec 32} {q : Nat} (hq : q < 4) :
    [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3].getD q 0 = byteOf v q := by
  rcases q with _ | _ | _ | _ | _ <;>
    first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
private theorem getD_byteOf8 {v : BitVec 64} {q : Nat} (hq : q < 8) :
    [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3,
     byteOf v 4, byteOf v 5, byteOf v 6, byteOf v 7].getD q 0 = byteOf v q := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 8 _))
private theorem getD_byteOf2_be {v : BitVec 16} {q : Nat} (hq : q < 2) :
    [byteOf v 1, byteOf v 0].getD q 0 = byteOf v (1 - q) := by
  rcases q with _ | _ | _ <;> first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
private theorem getD_byteOf4_be {v : BitVec 32} {q : Nat} (hq : q < 4) :
    [byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0].getD q 0 = byteOf v (3 - q) := by
  rcases q with _ | _ | _ | _ | _ <;>
    first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
private theorem getD_byteOf8_be {v : BitVec 64} {q : Nat} (hq : q < 8) :
    [byteOf v 7, byteOf v 6, byteOf v 5, byteOf v 4,
     byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0].getD q 0 = byteOf v (7 - q) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | exact absurd hq (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

private theorem byteOf_of_getLsbD {w : Nat} (v : BitVec w) (bs : List UInt8) (k : Nat)
    (hget : ∀ j < w, v.getLsbD j = (bs.getD (j / 8) 0).toBitVec.getLsbD (j % 8))
    (hk : decide (8 * k + 8 ≤ w) = true) : byteOf v k = bs.getD k 0 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : 8 * k + i < w :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (8 * k)) (d_true hk)
  rw [byteOf_getLsbD_bw v k i hi, hget (8 * k + i) hlt,
    Nat.mul_add_div (d_true (p := 0 < 8) rfl), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem u8_ff_getLsbD (i : Nat) (hi : i < 8) :
    (0xFF : UInt8).toBitVec.getLsbD i = true := by
  change (BitVec.allOnes 8).getLsbD i = true
  rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
private theorem shl_mask_getLsbD {w : Nat} (v : BitVec w) (src dst j : Nat) (hj : j < w)
    (hsd : src ≤ dst) :
    ((v &&& (u8Bv w 0xFF <<< (8 * src))) <<< (8 * (dst - src))).getLsbD j =
      if j / 8 = dst then v.getLsbD (8 * src + j % 8) else false := by
  have hs : 8 * (dst - src) = 8 * dst - 8 * src := Nat.mul_sub_left_distrib 8 dst src
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases hq : j / 8 = dst
  · have ⟨hlo, _⟩ := (div8_eq_iff j dst).mp hq
    have hle : 8 * (dst - src) ≤ j :=
      Nat.le_trans (hs ▸ Nat.sub_le (8 * dst) (8 * src)) hlo
    have hnl : ¬(j < 8 * (dst - src)) := Nat.not_lt_of_ge hle
    have hltw : j - 8 * (dst - src) < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
    have hsub : j - 8 * (dst - src) = 8 * src + j % 8 := by
      have hm := Nat.div_add_mod j 8; rw [hq] at hm
      have h1 : 8 * dst = 8 * (dst - src) + 8 * src := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hsd]
      conv => lhs; rw [← hm, h1, Nat.add_assoc]
      exact Nat.add_sub_cancel_left _ _
    have hdiv : (8 * src + j % 8) / 8 = src := by
      rw [Nat.mul_add_div (d_true (p := 0 < 8) rfl),
        Nat.div_eq_of_lt (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Nat.add_zero]
    have hmod : (8 * src + j % 8) % 8 = j % 8 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt j (d_true (p := 0 < 8) rfl))]
    simp only [hq, hnl, hsub, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_and, u8Bv_shl8_getLsbD _ src _ (hsub ▸ hltw), hdiv, hmod,
      u8_ff_getLsbD _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Bool.and_true]
  · simp only [hq, ↓reduceIte]
    by_cases hlt : j < 8 * (dst - src)
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
    · have hle : 8 * (dst - src) ≤ j := Nat.le_of_not_lt hlt
      have hltw : j - 8 * (dst - src) < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
      have hne : (j - 8 * (dst - src)) / 8 ≠ src := by
        intro heq
        have ⟨a, b⟩ := (div8_eq_iff (j - 8 * (dst - src)) src).mp heq
        have h1 : 8 * (dst - src) + 8 * src = 8 * dst := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hsd]
        have hj1 : 8 * dst ≤ j := by
          rw [← h1, ← Nat.add_sub_of_le hle]; exact Nat.add_le_add_left a _
        have hj2 : j < 8 * dst + 8 := by
          rw [← h1, Nat.add_assoc, ← Nat.add_sub_of_le hle]; exact Nat.add_lt_add_left b _
        exact hq ((div8_eq_iff j dst).mpr ⟨hj1, hj2⟩)
      simp only [hlt, decide_false, Bool.not_false, BitVec.getLsbD_and,
        u8Bv_shl8_getLsbD _ src _ hltw, hne, ↓reduceIte, Bool.and_false]

private theorem shr_mask_getLsbD {w : Nat} (v : BitVec w) (src dst j : Nat) (hj : j < w)
    (hds : dst ≤ src) :
    ((v >>> (8 * (src - dst))) &&& (u8Bv w 0xFF <<< (8 * dst))).getLsbD j =
      if j / 8 = dst then v.getLsbD (8 * src + j % 8) else false := by
  rw [BitVec.getLsbD_and, u8Bv_shl8_getLsbD _ dst j hj]
  by_cases hq : j / 8 = dst
  · have hadd : 8 * (src - dst) + j = 8 * src + j % 8 := by
      have hm := Nat.div_add_mod j 8; rw [hq] at hm
      conv => lhs; rw [← hm, ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hds]
    simp only [hq, ↓reduceIte, u8_ff_getLsbD _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)),
      Bool.and_true, BitVec.getLsbD_ushiftRight, hadd]
  · simp only [hq, ↓reduceIte, Bool.and_false]

private theorem shr_top_getLsbD {n : Nat} (v : BitVec (8 * (n + 1))) (j : Nat) :
    (v >>> (8 * n)).getLsbD j = if j / 8 = 0 then v.getLsbD (8 * n + j % 8) else false := by
  rw [BitVec.getLsbD_ushiftRight]
  by_cases hq : j / 8 = 0
  · have hj8 : j < 8 := ((div8_eq_iff j 0).mp hq).2
    simp only [hq, ↓reduceIte, Nat.mod_eq_of_lt hj8]
  · have hge : 8 ≤ j := by
      by_cases h8 : j < 8
      · exact absurd (Nat.div_eq_of_lt h8) hq
      · exact Nat.le_of_not_lt h8
    have hge' : 8 * (n + 1) ≤ 8 * n + j := Nat.mul_succ 8 n ▸ Nat.add_le_add_left hge (8 * n)
    simp only [hq, ↓reduceIte, BitVec.getLsbD_of_ge _ _ hge']

@[simp,
  scoped grind hom] theorem u16ToBytesLE_length (v : BitVec 16) : (u16ToBytesLE v).length = 2 := rfl
@[simp,
  scoped grind hom] theorem u16ToBytesBE_length (v : BitVec 16) : (u16ToBytesBE v).length = 2 := rfl
@[simp,
  scoped grind hom] theorem u24ToBytesLE_length (v : BitVec 24) : (u24ToBytesLE v).length = 3 := rfl
@[simp,
  scoped grind hom] theorem u24ToBytesBE_length (v : BitVec 24) : (u24ToBytesBE v).length = 3 := rfl
@[simp,
  scoped grind hom] theorem u32ToBytesLE_length (v : BitVec 32) : (u32ToBytesLE v).length = 4 := rfl
@[simp,
  scoped grind hom] theorem u32ToBytesBE_length (v : BitVec 32) : (u32ToBytesBE v).length = 4 := rfl
@[simp,
  scoped grind hom] theorem u64ToBytesLE_length (v : BitVec 64) : (u64ToBytesLE v).length = 8 := rfl
@[simp,
  scoped grind hom] theorem u64ToBytesBE_length (v : BitVec 64) : (u64ToBytesBE v).length = 8 := rfl
@[simp, scoped grind hom] theorem writeU16LE_length (bs : List UInt8) (off : Nat) (v : BitVec 16) :
    (writeU16LE bs off v).length = bs.length := by simp [writeU16LE]
@[simp, scoped grind hom] theorem writeU16BE_length (bs : List UInt8) (off : Nat) (v : BitVec 16) :
    (writeU16BE bs off v).length = bs.length := by simp [writeU16BE]
@[simp, scoped grind hom] theorem writeU24LE_length (bs : List UInt8) (off : Nat) (v : BitVec 24) :
    (writeU24LE bs off v).length = bs.length := by simp [writeU24LE]
@[simp, scoped grind hom] theorem writeU24BE_length (bs : List UInt8) (off : Nat) (v : BitVec 24) :
    (writeU24BE bs off v).length = bs.length := by simp [writeU24BE]
@[simp, scoped grind hom] theorem writeU32LE_length (bs : List UInt8) (off : Nat) (v : BitVec 32) :
    (writeU32LE bs off v).length = bs.length := by simp [writeU32LE]
@[simp, scoped grind hom] theorem writeU32BE_length (bs : List UInt8) (off : Nat) (v : BitVec 32) :
    (writeU32BE bs off v).length = bs.length := by simp [writeU32BE]
@[simp, scoped grind hom] theorem writeU64LE_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64LE bs off v).length = bs.length := by simp [writeU64LE]
@[simp, scoped grind hom] theorem writeU64BE_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64BE bs off v).length = bs.length := by simp [writeU64BE]
theorem packU16LE_byteOf (v : BitVec 16) : packU16LE (byteOf v 0) (byteOf v 1) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [packU16LE_getLsbD _ _ j hj, getD_byteOf2 (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Nat.div_add_mod]
theorem packU16BE_byteOf (v : BitVec 16) : packU16BE (byteOf v 1) (byteOf v 0) = v :=
  (packU16BE_eq_LE _ _).trans (packU16LE_byteOf v)
theorem byteOf_packU16LE (b0 b1 : UInt8) :
    byteOf (packU16LE b0 b1) 0 = b0 ∧ byteOf (packU16LE b0 b1) 1 = b1 :=
  ⟨byteOf_of_getLsbD _ [b0, b1] 0 (packU16LE_getLsbD b0 b1) rfl,
   byteOf_of_getLsbD _ [b0, b1] 1 (packU16LE_getLsbD b0 b1) rfl⟩
theorem byteOf_packU16BE (b0 b1 : UInt8) :
    byteOf (packU16BE b0 b1) 1 = b0 ∧ byteOf (packU16BE b0 b1) 0 = b1 := by
  rw [packU16BE_eq_LE]; exact (byteOf_packU16LE b1 b0).symm
theorem packU24LE_byteOf (v : BitVec 24) :
    packU24LE (byteOf v 0) (byteOf v 1) (byteOf v 2) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [packU24LE_getLsbD _ _ _ j hj, getD_byteOf3 (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Nat.div_add_mod]

theorem packU24BE_byteOf (v : BitVec 24) :
    packU24BE (byteOf v 2) (byteOf v 1) (byteOf v 0) = v :=
  (packU24BE_eq_LE _ _ _).trans (packU24LE_byteOf v)
theorem byteOf_packU24LE (b0 b1 b2 : UInt8) :
    byteOf (packU24LE b0 b1 b2) 0 = b0 ∧
    byteOf (packU24LE b0 b1 b2) 1 = b1 ∧
    byteOf (packU24LE b0 b1 b2) 2 = b2 :=
  ⟨byteOf_of_getLsbD _ [b0, b1, b2] 0 (packU24LE_getLsbD b0 b1 b2) rfl,
   byteOf_of_getLsbD _ [b0, b1, b2] 1 (packU24LE_getLsbD b0 b1 b2) rfl,
   byteOf_of_getLsbD _ [b0, b1, b2] 2 (packU24LE_getLsbD b0 b1 b2) rfl⟩

theorem byteOf_packU24BE (b0 b1 b2 : UInt8) :
    byteOf (packU24BE b0 b1 b2) 2 = b0 ∧
    byteOf (packU24BE b0 b1 b2) 1 = b1 ∧
    byteOf (packU24BE b0 b1 b2) 0 = b2 := by
  rw [packU24BE_eq_LE]; obtain ⟨h0, h1, h2⟩ := byteOf_packU24LE b2 b1 b0; exact ⟨h2, h1, h0⟩

theorem packU32LE_byteOf (v : BitVec 32) :
    packU32LE (byteOf v 0) (byteOf v 1) (byteOf v 2) (byteOf v 3) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [packU32LE_getLsbD _ _ _ _ j hj, getD_byteOf4 (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Nat.div_add_mod]

theorem packU32BE_byteOf (v : BitVec 32) :
    packU32BE (byteOf v 3) (byteOf v 2) (byteOf v 1) (byteOf v 0) = v :=
  (packU32BE_eq_LE _ _ _ _).trans (packU32LE_byteOf v)
theorem byteOf_packU32LE (b0 b1 b2 b3 : UInt8) :
    byteOf (packU32LE b0 b1 b2 b3) 0 = b0 ∧
    byteOf (packU32LE b0 b1 b2 b3) 1 = b1 ∧
    byteOf (packU32LE b0 b1 b2 b3) 2 = b2 ∧
    byteOf (packU32LE b0 b1 b2 b3) 3 = b3 :=
  ⟨byteOf_of_getLsbD _ [b0, b1, b2, b3] 0 (packU32LE_getLsbD b0 b1 b2 b3) rfl,
   byteOf_of_getLsbD _ [b0, b1, b2, b3] 1 (packU32LE_getLsbD b0 b1 b2 b3) rfl,
   byteOf_of_getLsbD _ [b0, b1, b2, b3] 2 (packU32LE_getLsbD b0 b1 b2 b3) rfl,
   byteOf_of_getLsbD _ [b0, b1, b2, b3] 3 (packU32LE_getLsbD b0 b1 b2 b3) rfl⟩

theorem byteOf_packU32BE (b0 b1 b2 b3 : UInt8) :
    byteOf (packU32BE b0 b1 b2 b3) 3 = b0 ∧
    byteOf (packU32BE b0 b1 b2 b3) 2 = b1 ∧
    byteOf (packU32BE b0 b1 b2 b3) 1 = b2 ∧
    byteOf (packU32BE b0 b1 b2 b3) 0 = b3 := by
  rw [packU32BE_eq_LE]; obtain ⟨h0, h1, h2, h3⟩ := byteOf_packU32LE b3 b2 b1 b0
  exact ⟨h3, h2, h1, h0⟩

theorem packU64LE_byteOf (v : BitVec 64) :
    packU64LE (byteOf v 0) (byteOf v 1) (byteOf v 2) (byteOf v 3)
      (byteOf v 4) (byteOf v 5) (byteOf v 6) (byteOf v 7) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj, getD_byteOf8 (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl)), Nat.div_add_mod]

theorem packU64BE_byteOf (v : BitVec 64) :
    packU64BE (byteOf v 7) (byteOf v 6) (byteOf v 5) (byteOf v 4)
      (byteOf v 3) (byteOf v 2) (byteOf v 1) (byteOf v 0) = v :=
  (packU64BE_eq_LE _ _ _ _ _ _ _ _).trans (packU64LE_byteOf v)
theorem byteOf_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 :=
  let h := packU64LE_getLsbD b0 b1 b2 b3 b4 b5 b6 b7
  let bs := [b0, b1, b2, b3, b4, b5, b6, b7]
  ⟨byteOf_of_getLsbD _ bs 0 h rfl, byteOf_of_getLsbD _ bs 1 h rfl,
   byteOf_of_getLsbD _ bs 2 h rfl, byteOf_of_getLsbD _ bs 3 h rfl,
   byteOf_of_getLsbD _ bs 4 h rfl, byteOf_of_getLsbD _ bs 5 h rfl,
   byteOf_of_getLsbD _ bs 6 h rfl, byteOf_of_getLsbD _ bs 7 h rfl⟩

theorem byteOf_packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 7 = b0 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 6 = b1 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 5 = b2 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 4 = b3 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 3 = b4 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 2 = b5 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 1 = b6 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 0 = b7 := by
  rw [packU64BE_eq_LE]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := byteOf_packU64LE b7 b6 b5 b4 b3 b2 b1 b0
  exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩

@[simp, scoped grind =] theorem readU16LE_u16ToBytesLE (v : BitVec 16) :
    readU16LE (u16ToBytesLE v) 0 = v := packU16LE_byteOf v
@[simp, scoped grind =] theorem readU16BE_u16ToBytesBE (v : BitVec 16) :
    readU16BE (u16ToBytesBE v) 0 = v := packU16BE_byteOf v
@[simp, scoped grind =] theorem readU24LE_u24ToBytesLE (v : BitVec 24) :
    readU24LE (u24ToBytesLE v) 0 = v := packU24LE_byteOf v
@[simp, scoped grind =] theorem readU24BE_u24ToBytesBE (v : BitVec 24) :
    readU24BE (u24ToBytesBE v) 0 = v := packU24BE_byteOf v
@[simp, scoped grind =] theorem readU32LE_u32ToBytesLE (v : BitVec 32) :
    readU32LE (u32ToBytesLE v) 0 = v := packU32LE_byteOf v
@[simp, scoped grind =] theorem readU32BE_u32ToBytesBE (v : BitVec 32) :
    readU32BE (u32ToBytesBE v) 0 = v := packU32BE_byteOf v
@[simp, scoped grind =] theorem readU64LE_u64ToBytesLE (v : BitVec 64) :
    readU64LE (u64ToBytesLE v) 0 = v := packU64LE_byteOf v
@[simp, scoped grind =] theorem readU64BE_u64ToBytesBE (v : BitVec 64) :
    readU64BE (u64ToBytesBE v) 0 = v := packU64BE_byteOf v

/-! ## 3. `bswap16` / `bswap32` / `bswap64` Involutivity, LE <-> BE, & Shift-Mask Forms -/

theorem bswap16_packU16LE (b0 b1 : UInt8) : bswap16 (packU16LE b0 b1) = packU16BE b0 b1 := by
  obtain ⟨h0, h1⟩ := byteOf_packU16LE b0 b1; simp only [bswap16, h0, h1]
theorem bswap16_packU16BE (b0 b1 : UInt8) : bswap16 (packU16BE b0 b1) = packU16LE b0 b1 := by
  obtain ⟨h1, h0⟩ := byteOf_packU16BE b0 b1; unfold bswap16; rw [h0, h1]; exact BitVec.or_comm _ _
theorem bswap32_packU32LE (b0 b1 b2 b3 : UInt8) :
    bswap32 (packU32LE b0 b1 b2 b3) = packU32BE b0 b1 b2 b3 := by
  obtain ⟨h0, h1, h2, h3⟩ := byteOf_packU32LE b0 b1 b2 b3; simp only [bswap32, h0, h1, h2, h3]
theorem bswap32_packU32BE (b0 b1 b2 b3 : UInt8) :
    bswap32 (packU32BE b0 b1 b2 b3) = packU32LE b0 b1 b2 b3 := by
  obtain ⟨h3, h2, h1, h0⟩ := byteOf_packU32BE b0 b1 b2 b3
  unfold bswap32; rw [h0, h1, h2, h3]; exact packU32BE_eq_LE b3 b2 b1 b0
theorem bswap64_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswap64 (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) = packU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := byteOf_packU64LE b0 b1 b2 b3 b4 b5 b6 b7
  simp only [bswap64, h0, h1, h2, h3, h4, h5, h6, h7]
theorem bswap64_packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswap64 (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) = packU64LE b0 b1 b2 b3 b4 b5 b6 b7 := by
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ := byteOf_packU64BE b0 b1 b2 b3 b4 b5 b6 b7
  unfold bswap64; rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact packU64BE_eq_LE b7 b6 b5 b4 b3 b2 b1 b0
@[simp, scoped grind =]
theorem bswap16_bswap16 (w : BitVec 16) : bswap16 (bswap16 w) = w := by
  conv => lhs; arg 1; unfold bswap16
  rw [bswap16_packU16BE, packU16LE_byteOf]
@[simp, scoped grind =]
theorem bswap32_bswap32 (w : BitVec 32) : bswap32 (bswap32 w) = w := by
  conv => lhs; arg 1; unfold bswap32
  rw [bswap32_packU32BE, packU32LE_byteOf]
@[simp, scoped grind =]
theorem bswap64_bswap64 (w : BitVec 64) : bswap64 (bswap64 w) = w := by
  conv => lhs; arg 1; unfold bswap64
  rw [bswap64_packU64BE, packU64LE_byteOf]
theorem readU16BE_eq_bswap16_readU16LE (bs : List UInt8) (off : Nat) :
    readU16BE bs off = bswap16 (readU16LE bs off) := (bswap16_packU16LE _ _).symm
theorem readU32BE_eq_bswap32_readU32LE (bs : List UInt8) (off : Nat) :
    readU32BE bs off = bswap32 (readU32LE bs off) := (bswap32_packU32LE _ _ _ _).symm
theorem readU64BE_eq_bswap64_readU64LE (bs : List UInt8) (off : Nat) :
    readU64BE bs off = bswap64 (readU64LE bs off) := (bswap64_packU64LE _ _ _ _ _ _ _ _).symm
theorem u32ToBytesBE_eq_u32ToBytesLE_bswap32 (w : BitVec 32) :
    u32ToBytesBE w = u32ToBytesLE (bswap32 w) := by
  obtain ⟨h3, h2, h1, h0⟩ := byteOf_packU32BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
  simp only [u32ToBytesBE, u32ToBytesLE, bswap32, h0, h1, h2, h3]
theorem u64ToBytesBE_eq_u64ToBytesLE_bswap64 (w : BitVec 64) :
    u64ToBytesBE w = u64ToBytesLE (bswap64 w) := by
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ :=
    byteOf_packU64BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
      (byteOf w 4) (byteOf w 5) (byteOf w 6) (byteOf w 7)
  simp only [u64ToBytesBE, u64ToBytesLE, bswap64, h0, h1, h2, h3, h4, h5, h6, h7]
theorem u32ToBytesBE_eq_reverse (w : BitVec 32) : u32ToBytesBE w = (u32ToBytesLE w).reverse := rfl
theorem u64ToBytesBE_eq_reverse (w : BitVec 64) : u64ToBytesBE w = (u64ToBytesLE w).reverse := rfl
theorem bswap16_eq_shifts (w : BitVec 16) :
    ((w &&& 0x00FF#16) <<< 8) ||| (w >>> 8) = bswap16 w := by
  rw [BitVec.or_comm, bswap16, packU16BE_eq_LE]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hr := Nat.mod_lt j (d_true (p := 0 < 8) rfl)
  change ((w >>> (8 * 1)) ||| ((w &&& (u8Bv 16 0xFF <<< (8 * 0))) <<< (8 * (1 - 0)))).getLsbD j = _
  rw [BitVec.getLsbD_or, shr_top_getLsbD (n := 1) w j, shl_mask_getLsbD w 0 1 j hj (d_true rfl),
    or2_sel (Nat.div_lt_of_lt_mul hj), packU16LE_getLsbD _ _ j hj,
    getD_byteOf2_be (Nat.div_lt_of_lt_mul hj), byteOf_getLsbD_bw _ _ _ hr]
  rcases hq : j / 8 with _ | _ | _ <;>
    first | rfl | exact (lt_abs 2 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

theorem bswap32_eq_shifts (w : BitVec 32) :
    ((w &&& 0x000000FF#32) <<< 24) ||| ((w &&& 0x0000FF00#32) <<< 8) |||
      ((w >>> 8) &&& 0x0000FF00#32) ||| (w >>> 24) = bswap32 w := by
  rw [or_rev4, bswap32, packU32BE_eq_LE]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hr := Nat.mod_lt j (d_true (p := 0 < 8) rfl)
  change ((w >>> (8 * 3)) ||| ((w >>> (8 * (2 - 1))) &&& (u8Bv 32 0xFF <<< (8 * 1))) |||
    ((w &&& (u8Bv 32 0xFF <<< (8 * 1))) <<< (8 * (2 - 1))) |||
    ((w &&& (u8Bv 32 0xFF <<< (8 * 0))) <<< (8 * (3 - 0)))).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    shr_top_getLsbD (n := 3) w j, shr_mask_getLsbD w 2 1 j hj (d_true rfl),
    shl_mask_getLsbD w 1 2 j hj (d_true rfl), shl_mask_getLsbD w 0 3 j hj (d_true rfl),
    or4_sel (Nat.div_lt_of_lt_mul hj), packU32LE_getLsbD _ _ _ _ j hj,
    getD_byteOf4_be (Nat.div_lt_of_lt_mul hj), byteOf_getLsbD_bw _ _ _ hr]
  rcases hq : j / 8 with _ | _ | _ | _ | _ <;>
    first | rfl | exact (lt_abs 4 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

theorem bswap64_eq_shifts (w : BitVec 64) :
    ((w &&& 0x00000000000000FF#64) <<< 56) |||
      ((w &&& 0x000000000000FF00#64) <<< 40) |||
      ((w &&& 0x0000000000FF0000#64) <<< 24) |||
      ((w &&& 0x00000000FF000000#64) <<< 8) |||
      ((w >>> 8) &&& 0x00000000FF000000#64) |||
      ((w >>> 24) &&& 0x0000000000FF0000#64) |||
      ((w >>> 40) &&& 0x000000000000FF00#64) |||
      (w >>> 56) = bswap64 w := by
  rw [or_rev8, bswap64, packU64BE_eq_LE]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hr := Nat.mod_lt j (d_true (p := 0 < 8) rfl)
  change ((w >>> (8 * 7)) |||
    ((w >>> (8 * (6 - 1))) &&& (u8Bv 64 0xFF <<< (8 * 1))) |||
    ((w >>> (8 * (5 - 2))) &&& (u8Bv 64 0xFF <<< (8 * 2))) |||
    ((w >>> (8 * (4 - 3))) &&& (u8Bv 64 0xFF <<< (8 * 3))) |||
    ((w &&& (u8Bv 64 0xFF <<< (8 * 3))) <<< (8 * (4 - 3))) |||
    ((w &&& (u8Bv 64 0xFF <<< (8 * 2))) <<< (8 * (5 - 2))) |||
    ((w &&& (u8Bv 64 0xFF <<< (8 * 1))) <<< (8 * (6 - 1))) |||
    ((w &&& (u8Bv 64 0xFF <<< (8 * 0))) <<< (8 * (7 - 0)))).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    shr_top_getLsbD (n := 7) w j, shr_mask_getLsbD w 6 1 j hj (d_true rfl),
    shr_mask_getLsbD w 5 2 j hj (d_true rfl), shr_mask_getLsbD w 4 3 j hj (d_true rfl),
    shl_mask_getLsbD w 3 4 j hj (d_true rfl), shl_mask_getLsbD w 2 5 j hj (d_true rfl),
    shl_mask_getLsbD w 1 6 j hj (d_true rfl), shl_mask_getLsbD w 0 7 j hj (d_true rfl),
    or8_sel (Nat.div_lt_of_lt_mul hj), packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj,
    getD_byteOf8_be (Nat.div_lt_of_lt_mul hj), byteOf_getLsbD_bw _ _ _ hr]
  rcases hq : j / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | exact (lt_abs 8 (hq ▸ Nat.div_lt_of_lt_mul hj)).elim

/-! ## 4. Read-Over-Write, Slice Round-Trips, & `Int.toBytes` / `FrameCalc.Std.Bytes` Bridges -/

theorem readU16LE_drop (bs : List UInt8) (off k : Nat) :
    readU16LE (bs.drop off) k = readU16LE bs (off + k) := by
  simp only [readU16LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU16BE_drop (bs : List UInt8) (off k : Nat) :
    readU16BE (bs.drop off) k = readU16BE bs (off + k) := by
  simp only [readU16BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU24LE_drop (bs : List UInt8) (off k : Nat) :
    readU24LE (bs.drop off) k = readU24LE bs (off + k) := by
  simp only [readU24LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU24BE_drop (bs : List UInt8) (off k : Nat) :
    readU24BE (bs.drop off) k = readU24BE bs (off + k) := by
  simp only [readU24BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU32LE_drop (bs : List UInt8) (off k : Nat) :
    readU32LE (bs.drop off) k = readU32LE bs (off + k) := by
  simp only [readU32LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU32BE_drop (bs : List UInt8) (off k : Nat) :
    readU32BE (bs.drop off) k = readU32BE bs (off + k) := by
  simp only [readU32BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU64LE_drop (bs : List UInt8) (off k : Nat) :
    readU64LE (bs.drop off) k = readU64LE bs (off + k) := by
  simp only [readU64LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
theorem readU64BE_drop (bs : List UInt8) (off k : Nat) :
    readU64BE (bs.drop off) k = readU64BE bs (off + k) := by
  simp only [readU64BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]
private theorem list_splice_cons {α : Type _} (bs : List α) (off m : Nat) (x : α) (xs : List α)
    (h : off + (m + 1) ≤ bs.length) :
    bs.take off ++ (x :: xs) ++ bs.drop (off + (m + 1)) =
      (bs.set off x).take (off + 1) ++ xs ++ (bs.set off x).drop (off + 1 + m) := by
  have hlt : off < bs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h
  have hset := (list_take_cons_drop_eq_set bs off x hlt).symm
  have hlen : (bs.take off ++ [x]).length = off + 1 := by
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hlt)]; rfl
  have htk : (bs.set off x).take (off + 1) = bs.take off ++ [x] := by
    rw [hset, List.take_append_of_le_length (Nat.le_of_eq hlen.symm), ← hlen, List.take_length]
  have hdr : (bs.set off x).drop (off + 1 + m) = bs.drop (off + 1 + m) := by
    rw [hset, List.drop_append, List.drop_of_length_le (hlen ▸ Nat.le_add_right (off + 1) m),
      List.nil_append, hlen, Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm]
  rw [htk, hdr, List.append_assoc (bs.take off) [x] xs, List.singleton_append,
    Nat.add_comm m 1, ← Nat.add_assoc]

private theorem list_take_2_drop_eq_set2 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 : α) (hbnd : off + 2 ≤ bs.length) :
    bs.take off ++ [x0, x1] ++ bs.drop (off + 2) = (bs.set off x0).set (off + 1) x1 := by
  rw [list_splice_cons bs off 1 x0 [x1] hbnd]
  exact list_take_cons_drop_eq_set _ _ _ (by rw [List.length_set]; exact lt_of_add_le hbnd rfl)
private theorem list_take_3_drop_eq_set3 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 : α) (hbnd : off + 3 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2] ++ bs.drop (off + 3) =
      ((bs.set off x0).set (off + 1) x1).set (off + 2) x2 := by
  rw [list_splice_cons bs off 2 x0 [x1, x2] hbnd]
  exact list_take_2_drop_eq_set2 _ _ _ _ (by rw [List.length_set, Nat.add_assoc]; exact hbnd)
private theorem list_take_4_drop_eq_set4 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 x3 : α) (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2, x3] ++ bs.drop (off + 4) =
      (((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3 := by
  rw [list_splice_cons bs off 3 x0 [x1, x2, x3] hbnd]
  exact list_take_3_drop_eq_set3 _ _ _ _ _ (by rw [List.length_set, Nat.add_assoc]; exact hbnd)
private theorem list_take_8_drop_eq_set8 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 x3 x4 x5 x6 x7 : α) (hbnd : off + 8 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2, x3, x4, x5, x6, x7] ++ bs.drop (off + 8) =
      (((((((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3).set
        (off + 4) x4).set (off + 5) x5).set (off + 6) x6).set (off + 7) x7 := by
  have h1 : off + 1 + 7 ≤ (bs.set off x0).length := by
    rw [List.length_set, Nat.add_assoc]; exact hbnd
  have h2 : off + 2 + 6 ≤ ((bs.set off x0).set (off + 1) x1).length := by
    rw [List.length_set, List.length_set, Nat.add_assoc]; exact hbnd
  have h3 : off + 3 + 5 ≤ (((bs.set off x0).set (off + 1) x1).set (off + 2) x2).length := by
    rw [List.length_set, List.length_set, List.length_set, Nat.add_assoc]; exact hbnd
  have h4 : off + 4 + 4 ≤
      ((((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3).length := by
    simp only [List.length_set]; rw [Nat.add_assoc]; exact hbnd
  rw [list_splice_cons bs off 7 x0 _ hbnd, list_splice_cons _ (off + 1) 6 x1 _ h1,
    list_splice_cons _ (off + 2) 5 x2 _ h2, list_splice_cons _ (off + 3) 4 x3 _ h3]
  exact list_take_4_drop_eq_set4 _ (off + 4) x4 x5 x6 x7 h4
private theorem take_drop_splice {α : Type _} (bs chunk : List α) (off k : Nat)
    (hc : chunk.length = k) (hbnd : off + k ≤ bs.length) :
    ((bs.take off ++ chunk ++ bs.drop (off + k)).drop off).take k = chunk := by
  have h1 : (bs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right off k) hbnd)
  rw [List.append_assoc, List.drop_append, h1, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (Nat.le_of_eq h1), List.nil_append,
    List.take_append_of_le_length (Nat.le_of_eq hc.symm), ← hc, List.take_length]
private theorem read_fixed_of_take_eq {bs : List UInt8} {off : Nat} {chunk : List UInt8}
    {k : Nat} (_hk : chunk.length = k) (ht : (bs.drop off).take k = chunk)
    (j : Nat) (hj : j < k) : bs.getD (off + j) 0 = chunk.getD j 0 := by
  have h1 : ((bs.drop off).take k).getD j 0 = chunk.getD j 0 := congrArg (·.getD j 0) ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    ← List.getD_eq_getElem?_getD, LeanQbe.T.FC.getD_drop] at h1
  exact h1

private theorem readU16LE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 2)
    (ht : (bs.drop off).take 2 = chunk) : readU16LE bs off = readU16LE chunk 0 := by
  have g := read_fixed_of_take_eq hc ht; have g0 := g 0 (d_true rfl); simp only [Nat.add_zero] at g0
  unfold readU16LE; rw [g0, g 1 (d_true rfl)]
private theorem readU16BE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 2)
    (ht : (bs.drop off).take 2 = chunk) : readU16BE bs off = readU16BE chunk 0 := by
  rw [readU16BE_eq_bswap16_readU16LE, readU16BE_eq_bswap16_readU16LE, readU16LE_of_take hc ht]
private theorem readU24LE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 3)
    (ht : (bs.drop off).take 3 = chunk) : readU24LE bs off = readU24LE chunk 0 := by
  have g := read_fixed_of_take_eq hc ht; have g0 := g 0 (d_true rfl); simp only [Nat.add_zero] at g0
  unfold readU24LE; rw [g0, g 1 (d_true rfl), g 2 (d_true rfl)]
private theorem readU24BE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 3)
    (ht : (bs.drop off).take 3 = chunk) : readU24BE bs off = readU24BE chunk 0 := by
  have g := read_fixed_of_take_eq hc ht; have g0 := g 0 (d_true rfl); simp only [Nat.add_zero] at g0
  unfold readU24BE; rw [g0, g 1 (d_true rfl), g 2 (d_true rfl)]
private theorem readU32LE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 4)
    (ht : (bs.drop off).take 4 = chunk) : readU32LE bs off = readU32LE chunk 0 := by
  have g := read_fixed_of_take_eq hc ht; have g0 := g 0 (d_true rfl); simp only [Nat.add_zero] at g0
  unfold readU32LE; rw [g0, g 1 (d_true rfl), g 2 (d_true rfl), g 3 (d_true rfl)]
private theorem readU32BE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 4)
    (ht : (bs.drop off).take 4 = chunk) : readU32BE bs off = readU32BE chunk 0 := by
  rw [readU32BE_eq_bswap32_readU32LE, readU32BE_eq_bswap32_readU32LE, readU32LE_of_take hc ht]
private theorem readU64LE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 8)
    (ht : (bs.drop off).take 8 = chunk) : readU64LE bs off = readU64LE chunk 0 := by
  have g := read_fixed_of_take_eq hc ht; have g0 := g 0 (d_true rfl); simp only [Nat.add_zero] at g0
  unfold readU64LE; rw [g0, g 1 (d_true rfl), g 2 (d_true rfl), g 3 (d_true rfl),
    g 4 (d_true rfl), g 5 (d_true rfl), g 6 (d_true rfl), g 7 (d_true rfl)]
private theorem readU64BE_of_take {bs chunk : List UInt8} {off : Nat} (hc : chunk.length = 8)
    (ht : (bs.drop off).take 8 = chunk) : readU64BE bs off = readU64BE chunk 0 := by
  rw [readU64BE_eq_bswap64_readU64LE, readU64BE_eq_bswap64_readU64LE, readU64LE_of_take hc ht]
@[scoped grind =]
theorem readU16LE_writeU16LE_self (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) : readU16LE (writeU16LE bs off v) off = v := by
  have ht := take_drop_splice bs (u16ToBytesLE v) off 2 rfl hbnd
  dsimp only [u16ToBytesLE] at ht; rw [list_take_2_drop_eq_set2 bs off _ _ hbnd] at ht
  exact (readU16LE_of_take rfl ht).trans (readU16LE_u16ToBytesLE v)
@[scoped grind =]
theorem readU16BE_writeU16BE_self (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) : readU16BE (writeU16BE bs off v) off = v := by
  have ht := take_drop_splice bs (u16ToBytesBE v) off 2 rfl hbnd
  dsimp only [u16ToBytesBE] at ht; rw [list_take_2_drop_eq_set2 bs off _ _ hbnd] at ht
  exact (readU16BE_of_take rfl ht).trans (readU16BE_u16ToBytesBE v)
@[scoped grind =]
theorem readU24LE_writeU24LE_self (bs : List UInt8) (off : Nat) (v : BitVec 24)
    (hbnd : off + 3 ≤ bs.length) : readU24LE (writeU24LE bs off v) off = v := by
  have ht := take_drop_splice bs (u24ToBytesLE v) off 3 rfl hbnd
  dsimp only [u24ToBytesLE] at ht; rw [list_take_3_drop_eq_set3 bs off _ _ _ hbnd] at ht
  exact (readU24LE_of_take rfl ht).trans (readU24LE_u24ToBytesLE v)
@[scoped grind =]
theorem readU24BE_writeU24BE_self (bs : List UInt8) (off : Nat) (v : BitVec 24)
    (hbnd : off + 3 ≤ bs.length) : readU24BE (writeU24BE bs off v) off = v := by
  have ht := take_drop_splice bs (u24ToBytesBE v) off 3 rfl hbnd
  dsimp only [u24ToBytesBE] at ht; rw [list_take_3_drop_eq_set3 bs off _ _ _ hbnd] at ht
  exact (readU24BE_of_take rfl ht).trans (readU24BE_u24ToBytesBE v)
@[scoped grind =]
theorem readU32LE_writeU32LE_self (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) : readU32LE (writeU32LE bs off v) off = v := by
  have ht := take_drop_splice bs (u32ToBytesLE v) off 4 rfl hbnd
  dsimp only [u32ToBytesLE] at ht; rw [list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd] at ht
  exact (readU32LE_of_take rfl ht).trans (readU32LE_u32ToBytesLE v)
@[scoped grind =]
theorem readU32BE_writeU32BE_self (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) : readU32BE (writeU32BE bs off v) off = v := by
  have ht := take_drop_splice bs (u32ToBytesBE v) off 4 rfl hbnd
  dsimp only [u32ToBytesBE] at ht; rw [list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd] at ht
  exact (readU32BE_of_take rfl ht).trans (readU32BE_u32ToBytesBE v)
theorem readU32LE_writeU32LE_disjoint (bs : List UInt8) {off1 off2 : Nat} (v : BitVec 32)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    readU32LE (writeU32LE bs off1 v) off2 = readU32LE bs off2 := by
  have step (k : Nat) (hk : decide (k < 4) = true) :
      (writeU32LE bs off1 v).getD (off2 + k) 0 = bs.getD (off2 + k) 0 := by
    unfold writeU32LE
    rw [FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 3) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 2) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 1) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne0 hdisj rfl hk)]
  have s0 := step 0 rfl; simp only [Nat.add_zero] at s0
  unfold readU32LE; rw [s0, step 1 rfl, step 2 rfl, step 3 rfl]
@[scoped grind =]
theorem readU64LE_writeU64LE_self (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) : readU64LE (writeU64LE bs off v) off = v := by
  have ht := take_drop_splice bs (u64ToBytesLE v) off 8 rfl hbnd
  dsimp only [u64ToBytesLE] at ht; rw [list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd] at ht
  exact (readU64LE_of_take rfl ht).trans (readU64LE_u64ToBytesLE v)
@[scoped grind =]
theorem readU64BE_writeU64BE_self (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) : readU64BE (writeU64BE bs off v) off = v := by
  have ht := take_drop_splice bs (u64ToBytesBE v) off 8 rfl hbnd
  dsimp only [u64ToBytesBE] at ht; rw [list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd] at ht
  exact (readU64BE_of_take rfl ht).trans (readU64BE_u64ToBytesBE v)
theorem readU64LE_writeU64LE_disjoint (bs : List UInt8) {off1 off2 : Nat} (v : BitVec 64)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64LE (writeU64LE bs off1 v) off2 = readU64LE bs off2 := by
  have step (k : Nat) (hk : decide (k < 8) = true) :
      (writeU64LE bs off1 v).getD (off2 + k) 0 = bs.getD (off2 + k) 0 := by
    unfold writeU64LE
    rw [FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 7) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 6) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 5) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 4) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 3) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 2) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne hdisj (a := 1) rfl hk),
      FC.Index64.list_getD_set_ne _ _ _ (disj_ne0 hdisj rfl hk)]
  have s0 := step 0 rfl; simp only [Nat.add_zero] at s0
  unfold readU64LE
  rw [s0, step 1 rfl, step 2 rfl, step 3 rfl, step 4 rfl, step 5 rfl, step 6 rfl, step 7 rfl]

private theorem drop_take_succ_getD (bs : List UInt8) (off k : Nat) (h : off < bs.length) :
    (bs.drop off).take (k + 1) = bs.getD off 0 :: (bs.drop (off + 1)).take k := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, list_getD_eq_getElem bs 0 h]
private theorem drop_take_2_getD (bs : List UInt8) (off : Nat) (h : off + 2 ≤ bs.length) :
    (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
  rw [drop_take_succ_getD _ _ 1 (lt_of_add_le0 h rfl),
    drop_take_succ_getD _ _ 0 (lt_of_add_le h (k := 1) rfl), List.take_zero]
private theorem drop_take_3_getD (bs : List UInt8) (off : Nat) (h : off + 3 ≤ bs.length) :
    (bs.drop off).take 3 = [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
  rw [drop_take_succ_getD _ _ 2 (lt_of_add_le0 h rfl),
    drop_take_2_getD _ (off + 1) (Nat.add_assoc off 1 2 ▸ h)]
private theorem drop_take_4_getD (bs : List UInt8) (off : Nat) (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0] := by
  rw [drop_take_succ_getD _ _ 3 (lt_of_add_le0 h rfl),
    drop_take_3_getD _ (off + 1) (Nat.add_assoc off 1 3 ▸ h)]
private theorem drop_take_8_getD (bs : List UInt8) (off : Nat) (h : off + 8 ≤ bs.length) :
    (bs.drop off).take 8 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0,
       bs.getD (off + 4) 0, bs.getD (off + 5) 0, bs.getD (off + 6) 0, bs.getD (off + 7) 0] := by
  rw [drop_take_succ_getD _ _ 7 (lt_of_add_le0 h rfl),
    drop_take_succ_getD _ _ 6 (lt_of_add_le h (k := 1) rfl),
    drop_take_succ_getD _ _ 5 (lt_of_add_le h (k := 2) rfl),
    drop_take_succ_getD _ _ 4 (lt_of_add_le h (k := 3) rfl),
    drop_take_4_getD _ (off + 4) (Nat.add_assoc off 4 4 ▸ h)]

theorem u16ToBytesLE_readU16LE {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    u16ToBytesLE (readU16LE bs off) = (bs.drop off).take 2 := by
  rw [drop_take_2_getD bs off h]; unfold readU16LE u16ToBytesLE
  obtain ⟨e0, e1⟩ := byteOf_packU16LE (bs.getD off 0) (bs.getD (off + 1) 0); rw [e0, e1]
theorem u16ToBytesBE_readU16BE {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    u16ToBytesBE (readU16BE bs off) = (bs.drop off).take 2 := by
  rw [drop_take_2_getD bs off h]; unfold readU16BE u16ToBytesBE
  obtain ⟨e1, e0⟩ := byteOf_packU16BE (bs.getD off 0) (bs.getD (off + 1) 0); rw [e1, e0]
theorem u24ToBytesLE_readU24LE {bs : List UInt8} {off : Nat} (h : off + 3 ≤ bs.length) :
    u24ToBytesLE (readU24LE bs off) = (bs.drop off).take 3 := by
  rw [drop_take_3_getD bs off h]; unfold readU24LE u24ToBytesLE
  obtain ⟨e0, e1, e2⟩ := byteOf_packU24LE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0)
  rw [e0, e1, e2]
theorem u24ToBytesBE_readU24BE {bs : List UInt8} {off : Nat} (h : off + 3 ≤ bs.length) :
    u24ToBytesBE (readU24BE bs off) = (bs.drop off).take 3 := by
  rw [drop_take_3_getD bs off h]; unfold readU24BE u24ToBytesBE
  obtain ⟨e2, e1, e0⟩ := byteOf_packU24BE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0)
  rw [e2, e1, e0]
theorem u32ToBytesLE_readU32LE {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    u32ToBytesLE (readU32LE bs off) = (bs.drop off).take 4 := by
  rw [drop_take_4_getD bs off h]; unfold readU32LE u32ToBytesLE
  obtain ⟨e0, e1, e2, e3⟩ := byteOf_packU32LE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
  rw [e0, e1, e2, e3]

theorem u32ToBytesBE_readU32BE {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    u32ToBytesBE (readU32BE bs off) = (bs.drop off).take 4 := by
  rw [drop_take_4_getD bs off h]; unfold readU32BE u32ToBytesBE
  obtain ⟨e3, e2, e1, e0⟩ := byteOf_packU32BE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
  rw [e3, e2, e1, e0]
theorem u64ToBytesLE_readU64LE {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    u64ToBytesLE (readU64LE bs off) = (bs.drop off).take 8 := by
  rw [drop_take_8_getD bs off h]; unfold readU64LE u64ToBytesLE
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := byteOf_packU64LE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0) (bs.getD (off + 3) 0) (bs.getD (off + 4) 0) (bs.getD (off + 5) 0)
    (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
theorem u64ToBytesBE_readU64BE {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    u64ToBytesBE (readU64BE bs off) = (bs.drop off).take 8 := by
  rw [drop_take_8_getD bs off h]; unfold readU64BE u64ToBytesBE
  obtain ⟨e7, e6, e5, e4, e3, e2, e1, e0⟩ := byteOf_packU64BE (bs.getD off 0) (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0) (bs.getD (off + 3) 0) (bs.getD (off + 4) 0) (bs.getD (off + 5) 0)
    (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)
  rw [e7, e6, e5, e4, e3, e2, e1, e0]

private theorem toBytes_bv_eq_toNat (n : Nat) (x : BitVec (8 * n)) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  rw [← Int.toBytes_emod n x.toInt, ← Int.toBytes_emod n (x.toNat : Int)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpow : (↑(2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := Int.natCast_pow 2 (8 * n)
  by_cases hmsb : x.msb = true
  · simp only [hmsb, ↓reduceIte]
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte]

private theorem toBytes_nat_succ (k n : Nat) :
    Int.toBytes (k + 1) (n : Int) =
      UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
  simp only [Int.toBytes, Int.take]
  have hmod : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by
    change ((n : Int) % ((256 : Nat) : Int)).toNat = n % 256
    rw [← Int.natCast_emod, Int.toNat_natCast]
  have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := (Int.natCast_ediv n 256).symm
  rw [hmod, hdiv]

theorem int_toBytes2_eq_u16ToBytesLE (v : BitVec 16) :
    Int.toBytes 2 v.toInt = u16ToBytesLE v := by
  rw [toBytes_bv_eq_toNat 2 v, toBytes_nat_succ 1, toBytes_nat_succ 0]
  simp only [Int.toBytes, u16ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

theorem int_toBytes4_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 v.toInt = u32ToBytesLE v := by
  rw [FC.BytesU32.toBytes4_bv32]
  simp only [u32ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero, Nat.shiftRight_zero]
theorem int_toBytes8_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = u64ToBytesLE v := by
  rw [toBytes_bv_eq_toNat 8 v]
  rw [toBytes_nat_succ 7, toBytes_nat_succ 6, toBytes_nat_succ 5, toBytes_nat_succ 4,
    toBytes_nat_succ 3, toBytes_nat_succ 2, toBytes_nat_succ 1, toBytes_nat_succ 0]
  simp only [Int.toBytes, u64ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.div_div_eq_div_mul]

theorem int_toBytes2_toNat_eq_u16ToBytesLE (v : BitVec 16) :
    Int.toBytes 2 (v.toNat : Int) = u16ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 2 v, int_toBytes2_eq_u16ToBytesLE]
theorem int_toBytes4_toNat_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 (v.toNat : Int) = u32ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 4 v, int_toBytes4_eq_u32ToBytesLE]
theorem int_toBytes8_toNat_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 (v.toNat : Int) = u64ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 8 v, int_toBytes8_eq_u64ToBytesLE]
private theorem u8Bv_eq_ofNat {w : Nat} (b : UInt8) : u8Bv w b = BitVec.ofNat w b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  simp [u8Bv, BitVec.toNat_setWidth]
@[scoped grind =]
theorem ofInt16_ofBytes_take2 (bs : List UInt8) (off : Nat) (h : off + 2 ≤ bs.length) :
    BitVec.ofInt 16 (Int.ofBytes ((bs.drop off).take 2)) = readU16LE bs off := by
  rw [drop_take_2_getD bs off h, bv16_ofInt_ofBytes]; unfold readU16LE packU16LE
  simp only [u8Bv_eq_ofNat]
@[scoped grind =]
theorem ofInt32_ofBytes_take4 (bs : List UInt8) (off : Nat) (h : off + 4 ≤ bs.length) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) = readU32LE bs off := by
  rw [drop_take_4_getD bs off h, bv32_ofInt_ofBytes]; unfold readU32LE packU32LE
  simp only [u8Bv_eq_ofNat]
@[scoped grind =]
theorem ofInt64_ofBytes_take8 (bs : List UInt8) (off : Nat) (h : off + 8 ≤ bs.length) :
    BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8)) = readU64LE bs off := by
  rw [drop_take_8_getD bs off h, bv64_ofInt_ofBytes]; unfold readU64LE packU64LE
  simp only [u8Bv_eq_ofNat]
theorem readU32LE_mul4_eq_u32AtBytes (bs : List UInt8) (wordIdx : Nat) :
    readU32LE bs (4 * wordIdx) = BitVec.ofNat 32 (FC.BytesU32.u32AtBytes bs wordIdx) := by
  unfold readU32LE packU32LE
  have hpack := FC.BytesU32.u32OfBytesLE_pack (bs.getD (4 * wordIdx) 0)
    (bs.getD (4 * wordIdx + 1) 0) (bs.getD (4 * wordIdx + 2) 0) (bs.getD (4 * wordIdx + 3) 0)
  have hb (b : UInt8) : u8Bv 32 b = (BitVec.ofNat 8 b.toNat).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [u8Bv, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt b.toNat_lt]
  rw [hb, hb, hb, hb, hpack]
  rfl

theorem writeU32LE_mul4_eq_writeU32Bytes (bs : List UInt8) (wordIdx : Nat) (v : BitVec 32) :
    writeU32LE bs (4 * wordIdx) v = FC.BytesU32.writeU32Bytes bs wordIdx v := by
  simp only [writeU32LE, FC.BytesU32.writeU32Bytes, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_zero]

/-! ## 5. `bytesToWords32/64` <-> `wordsToBytes32/64` Round-Trip, Indexing, & `array` Bridges -/

@[simp, scoped grind hom] theorem bytesToWords32_length (bs : List UInt8) :
    (bytesToWords32 bs).length = bs.length / 4 := by simp [bytesToWords32]
@[simp, scoped grind hom] theorem bytesToWords32BE_length (bs : List UInt8) :
    (bytesToWords32BE bs).length = bs.length / 4 := by simp [bytesToWords32BE]
@[simp, scoped grind hom] theorem bytesToWords64_length (bs : List UInt8) :
    (bytesToWords64 bs).length = bs.length / 8 := by simp [bytesToWords64]
@[simp, scoped grind hom] theorem bytesToWords64BE_length (bs : List UInt8) :
    (bytesToWords64BE bs).length = bs.length / 8 := by simp [bytesToWords64BE]
private theorem flatMap_fixed_length {α β : Type _} (f : α → List β) (k : Nat)
    (hfk : ∀ x, (f x).length = k) (ws : List α) : (ws.flatMap f).length = k * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, hfk w, ih, Nat.mul_succ,
      Nat.add_comm]

@[simp, scoped grind hom] theorem wordsToBytes32_length (ws : List (BitVec 32)) :
    (wordsToBytes32 ws).length = 4 * ws.length :=
  flatMap_fixed_length u32ToBytesLE 4 u32ToBytesLE_length ws
@[simp, scoped grind hom] theorem wordsToBytes32BE_length (ws : List (BitVec 32)) :
    (wordsToBytes32BE ws).length = 4 * ws.length :=
  flatMap_fixed_length u32ToBytesBE 4 u32ToBytesBE_length ws
@[simp, scoped grind hom] theorem wordsToBytes64_length (ws : List (BitVec 64)) :
    (wordsToBytes64 ws).length = 8 * ws.length :=
  flatMap_fixed_length u64ToBytesLE 8 u64ToBytesLE_length ws
@[simp, scoped grind hom] theorem wordsToBytes64BE_length (ws : List (BitVec 64)) :
    (wordsToBytes64BE ws).length = 8 * ws.length :=
  flatMap_fixed_length u64ToBytesBE 8 u64ToBytesBE_length ws
@[simp, scoped grind =] theorem getElem_bytesToWords32 (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords32 bs).length) : (bytesToWords32 bs)[i] = readU32LE bs (4 * i) := by
  simp [bytesToWords32]
@[simp, scoped grind =] theorem getElem_bytesToWords32BE (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords32BE bs).length) : (bytesToWords32BE bs)[i] = readU32BE bs (4 * i) := by
  simp [bytesToWords32BE]
@[simp, scoped grind =] theorem getElem_bytesToWords64 (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords64 bs).length) : (bytesToWords64 bs)[i] = readU64LE bs (8 * i) := by
  simp [bytesToWords64]
@[simp, scoped grind =] theorem getElem_bytesToWords64BE (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords64BE bs).length) : (bytesToWords64BE bs)[i] = readU64BE bs (8 * i) := by
  simp [bytesToWords64BE]
private theorem list_flatMap_congr {α β : Type _} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem drop_flatMap_fixed {α β : Type _} (f : α → List β) (k : Nat)
    (hfk : ∀ x, (f x).length = k) (ws : List α) (i : Nat) (hi : i < ws.length) :
    ((ws.flatMap f).drop (k * i)).take k = f ws[i] := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hfk]; exact Nat.le_refl k), ← hfk w,
        List.take_length]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.drop_append, List.drop_of_length_le (hfk w ▸ mul_succ_ge k i'), List.nil_append,
        hfk w, mul_succ_sub k i']
      exact ih i' (Nat.lt_of_succ_lt_succ hi)

@[simp, scoped grind =] theorem readU32LE_wordsToBytes32 (ws : List (BitVec 32)) {i : Nat}
    (hi : i < ws.length) : readU32LE (wordsToBytes32 ws) (4 * i) = ws[i] :=
  (readU32LE_of_take rfl (drop_flatMap_fixed u32ToBytesLE 4 u32ToBytesLE_length ws i hi)).trans
    (readU32LE_u32ToBytesLE ws[i])
@[simp, scoped grind =] theorem readU32BE_wordsToBytes32BE (ws : List (BitVec 32)) {i : Nat}
    (hi : i < ws.length) : readU32BE (wordsToBytes32BE ws) (4 * i) = ws[i] :=
  (readU32BE_of_take rfl (drop_flatMap_fixed u32ToBytesBE 4 u32ToBytesBE_length ws i hi)).trans
    (readU32BE_u32ToBytesBE ws[i])
@[simp, scoped grind =] theorem readU64LE_wordsToBytes64 (ws : List (BitVec 64)) {i : Nat}
    (hi : i < ws.length) : readU64LE (wordsToBytes64 ws) (8 * i) = ws[i] :=
  (readU64LE_of_take rfl (drop_flatMap_fixed u64ToBytesLE 8 u64ToBytesLE_length ws i hi)).trans
    (readU64LE_u64ToBytesLE ws[i])
@[simp, scoped grind =] theorem readU64BE_wordsToBytes64BE (ws : List (BitVec 64)) {i : Nat}
    (hi : i < ws.length) : readU64BE (wordsToBytes64BE ws) (8 * i) = ws[i] :=
  (readU64BE_of_take rfl (drop_flatMap_fixed u64ToBytesBE 8 u64ToBytesBE_length ws i hi)).trans
    (readU64BE_u64ToBytesBE ws[i])
@[simp, scoped grind =] theorem bytesToWords32_wordsToBytes32 (ws : List (BitVec 32)) :
    bytesToWords32 (wordsToBytes32 ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (d_true (p := 0 < 4) rfl)]
  · intro i _ h2; rw [getElem_bytesToWords32, readU32LE_wordsToBytes32 ws h2]
@[simp, scoped grind =] theorem bytesToWords32BE_wordsToBytes32BE (ws : List (BitVec 32)) :
    bytesToWords32BE (wordsToBytes32BE ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (d_true (p := 0 < 4) rfl)]
  · intro i _ h2; rw [getElem_bytesToWords32BE, readU32BE_wordsToBytes32BE ws h2]
@[simp, scoped grind =] theorem bytesToWords64_wordsToBytes64 (ws : List (BitVec 64)) :
    bytesToWords64 (wordsToBytes64 ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (d_true (p := 0 < 8) rfl)]
  · intro i _ h2; rw [getElem_bytesToWords64, readU64LE_wordsToBytes64 ws h2]
@[simp, scoped grind =] theorem bytesToWords64BE_wordsToBytes64BE (ws : List (BitVec 64)) :
    bytesToWords64BE (wordsToBytes64BE ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (d_true (p := 0 < 8) rfl)]
  · intro i _ h2; rw [getElem_bytesToWords64BE, readU64BE_wordsToBytes64BE ws h2]

private theorem flatMap_range_chunks {bs : List UInt8} (k n : Nat) (_hk : 0 < k)
    (hlen : bs.length = k * n) :
    (List.range n).flatMap (fun i => (bs.drop (k * i)).take k) = bs := by
  induction n generalizing bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this; rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, Nat.mul_zero, List.drop_zero,
      List.flatMap_map]
    have hstep : (fun x => (bs.drop (k * (x + 1))).take k) =
        fun x => ((bs.drop k).drop (k * x)).take k := by
      funext x; rw [List.drop_drop, Nat.mul_succ, Nat.add_comm]
    rw [hstep, ih (bs := bs.drop k) (by rw [List.length_drop, hlen, mul_succ_sub]),
      List.take_append_drop]

private theorem mul_disj_of_ne {k i j : Nat} (hne : j ≠ i) :
    k * i + k ≤ k * j ∨ k * j + k ≤ k * i := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inr (Nat.mul_succ k j ▸ Nat.mul_le_mul_left k (Nat.succ_le_of_lt h))
  · exact Or.inl (Nat.mul_succ k i ▸ Nat.mul_le_mul_left k (Nat.succ_le_of_lt h))

theorem wordsToBytes32_bytesToWords32 {bs : List UInt8} (hmod : bs.length % 4 = 0) :
    wordsToBytes32 (bytesToWords32 bs) = bs := by
  have hlen : bs.length = 4 * (bs.length / 4) := (mul_div_eq hmod).symm
  unfold wordsToBytes32 bytesToWords32; rw [List.flatMap_map]
  rw [list_flatMap_congr (g := fun i => (bs.drop (4 * i)).take 4)
    (fun i hi => u32ToBytesLE_readU32LE (mul_add_le_of_div_lt (List.mem_range.mp hi)))]
  exact flatMap_range_chunks 4 (bs.length / 4) (d_true rfl) hlen

theorem wordsToBytes32BE_bytesToWords32BE {bs : List UInt8} (hmod : bs.length % 4 = 0) :
    wordsToBytes32BE (bytesToWords32BE bs) = bs := by
  have hlen : bs.length = 4 * (bs.length / 4) := (mul_div_eq hmod).symm
  unfold wordsToBytes32BE bytesToWords32BE; rw [List.flatMap_map]
  rw [list_flatMap_congr (g := fun i => (bs.drop (4 * i)).take 4)
    (fun i hi => u32ToBytesBE_readU32BE (mul_add_le_of_div_lt (List.mem_range.mp hi)))]
  exact flatMap_range_chunks 4 (bs.length / 4) (d_true rfl) hlen

theorem wordsToBytes64_bytesToWords64 {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    wordsToBytes64 (bytesToWords64 bs) = bs := by
  have hlen : bs.length = 8 * (bs.length / 8) := (mul_div_eq hmod).symm
  unfold wordsToBytes64 bytesToWords64; rw [List.flatMap_map]
  rw [list_flatMap_congr (g := fun i => (bs.drop (8 * i)).take 8)
    (fun i hi => u64ToBytesLE_readU64LE (mul_add_le_of_div_lt (List.mem_range.mp hi)))]
  exact flatMap_range_chunks 8 (bs.length / 8) (d_true rfl) hlen

theorem wordsToBytes64BE_bytesToWords64BE {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    wordsToBytes64BE (bytesToWords64BE bs) = bs := by
  have hlen : bs.length = 8 * (bs.length / 8) := (mul_div_eq hmod).symm
  unfold wordsToBytes64BE bytesToWords64BE; rw [List.flatMap_map]
  rw [list_flatMap_congr (g := fun i => (bs.drop (8 * i)).take 8)
    (fun i hi => u64ToBytesBE_readU64BE (mul_add_le_of_div_lt (List.mem_range.mp hi)))]
  exact flatMap_range_chunks 8 (bs.length / 8) (d_true rfl) hlen

theorem bytesToWords32_writeU32LE (bs : List UInt8) (idx : Nat) (v : BitVec 32)
    (hidx : idx < bs.length / 4) :
    bytesToWords32 (writeU32LE bs (4 * idx) v) = (bytesToWords32 bs).set idx v := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [getElem_bytesToWords32]
    by_cases hji : j = idx
    · subst hji
      rw [List.getElem_set_self, readU32LE_writeU32LE_self _ _ _ (mul_add_le_of_div_lt hidx)]
    · rw [List.getElem_set_ne (Ne.symm hji),
        readU32LE_writeU32LE_disjoint _ _ (mul_disj_of_ne hji), getElem_bytesToWords32]

theorem bytesToWords64_writeU64LE (bs : List UInt8) (idx : Nat) (v : BitVec 64)
    (hidx : idx < bs.length / 8) :
    bytesToWords64 (writeU64LE bs (8 * idx) v) = (bytesToWords64 bs).set idx v := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [getElem_bytesToWords64]
    by_cases hji : j = idx
    · subst hji
      rw [List.getElem_set_self, readU64LE_writeU64LE_self _ _ _ (mul_add_le_of_div_lt hidx)]
    · rw [List.getElem_set_ne (Ne.symm hji),
        readU64LE_writeU64LE_disjoint _ _ (mul_disj_of_ne hji), getElem_bytesToWords64]

theorem array64_eq_bytes_wordsToBytes64 (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = bytes p (wordsToBytes64 ws) := by
  rw [array64_eq_word8Array, word8Array_eq p ws h]
  have hfn : bytesN 8 ws = wordsToBytes64 ws := by
    unfold bytesN wordsToBytes64
    apply list_flatMap_congr
    intro w _
    exact int_toBytes8_toNat_eq_u64ToBytesLE w
  rw [hfn]
  rfl

/-! ## 6. `FrameCalc.Std.Bytes` Multi-Byte Store & Cell Fusion Helpers -/

private theorem toBytes1_byteOf {w : Nat} (v : BitVec w) (k : Nat) :
    Int.toBytes 1 (BitVec.setWidth 8 (v >>> (8 * k))).toInt = [byteOf v k] := by
  let x : BitVec 8 := BitVec.setWidth 8 (v >>> (8 * k))
  have htb : Int.toBytes 1 x.toInt = Int.toBytes 1 (x.toNat : Int) := toBytes_bv_eq_toNat 1 x
  have hxn : x.toNat = (byteOf v k).toNat := by simp [x, byteOf, UInt8.toNat_ofBitVec]
  change Int.toBytes 1 x.toInt = [byteOf v k]
  rw [htb, hxn]; exact toBytes_u8 (byteOf v k)

theorem bytes_store_i16_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 2 v.toInt ++ bs.drop (off + 2)) :
    pk = writeU16LE bs off v := by
  rw [hpk, int_toBytes2_eq_u16ToBytesLE]; exact list_take_2_drop_eq_set2 bs off _ _ hbnd

theorem bytes_store_i32_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 4 v.toInt ++ bs.drop (off + 4)) :
    pk = writeU32LE bs off v := by
  rw [hpk, int_toBytes4_eq_u32ToBytesLE]; exact list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd

theorem bytes_store_i64_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 8 v.toInt ++ bs.drop (off + 8)) :
    pk = writeU64LE bs off v := by
  rw [hpk, int_toBytes8_eq_u64ToBytesLE]
  exact list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd

theorem bytes_store_i32_bswap_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 4 (bswap32 v).toInt ++ bs.drop (off + 4)) :
    pk = writeU32BE bs off v := by
  rw [hpk, int_toBytes4_eq_u32ToBytesLE, ← u32ToBytesBE_eq_u32ToBytesLE_bswap32]
  exact list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd

theorem bytes_store_i64_bswap_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 8 (bswap64 v).toInt ++ bs.drop (off + 8)) :
    pk = writeU64BE bs off v := by
  rw [hpk, int_toBytes8_eq_u64ToBytesLE, ← u64ToBytesBE_eq_u64ToBytesLE_bswap64]
  exact list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd

private theorem store1_step {w : Nat} {bs pk : List UInt8} {off k : Nat} {v : BitVec w}
    (h : pk = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> (8 * k))).toInt ++
      bs.drop (off + 1)) (hlt : off < bs.length) : pk = bs.set off (byteOf v k) := by
  rw [h, toBytes1_byteOf v k, list_take_cons_drop_eq_set _ _ _ hlt]
private theorem store1_step0 {w : Nat} {bs pk : List UInt8} {off : Nat} {v : BitVec w}
    (h : pk = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      bs.drop (off + 1)) (hlt : off < bs.length) : pk = bs.set off (byteOf v 0) :=
  store1_step (k := 0) (by simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using h) hlt
theorem bytes_store_u16_be_chain {bs pk1 pk2 : List UInt8} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk1.drop (off + 2)) :
    pk2 = writeU16BE bs off v := by
  have hp1 := store1_step (k := 1) h1 (lt_of_add_le0 hbnd rfl)
  have hp2 := store1_step0 h2 (by rw [hp1, List.length_set]; exact lt_of_add_le hbnd rfl)
  rw [hp2, hp1]; rfl

theorem bytes_store_u24_be_chain {bs pk1 pk2 pk3 : List UInt8} {off : Nat} {v : BitVec 24}
    (hbnd : off + 3 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk2.drop (off + 3)) :
    pk3 = writeU24BE bs off v := by
  have hp1 := store1_step (k := 2) h1 (lt_of_add_le0 hbnd rfl)
  have hp2 := store1_step (k := 1) h2 (by rw [hp1, List.length_set]; exact lt_of_add_le hbnd rfl)
  have hp3 := store1_step0 h3
    (by rw [hp2, hp1, List.length_set, List.length_set]; exact lt_of_add_le hbnd rfl)
  rw [hp3, hp2, hp1]; rfl

theorem bytes_store_u32_be_chain {bs pk1 pk2 pk3 pk4 : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 24)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk3.drop (off + 4)) :
    pk4 = writeU32BE bs off v := by
  have hp1 := store1_step (k := 3) h1 (lt_of_add_le0 hbnd rfl)
  have hp2 := store1_step (k := 2) h2 (by rw [hp1, List.length_set]; exact lt_of_add_le hbnd rfl)
  have hp3 := store1_step (k := 1) h3
    (by rw [hp2, hp1, List.length_set, List.length_set]; exact lt_of_add_le hbnd rfl)
  have hp4 := store1_step0 h4 (by
    rw [hp3, hp2, hp1, List.length_set, List.length_set, List.length_set]
    exact lt_of_add_le hbnd rfl)
  rw [hp4, hp3, hp2, hp1]; rfl

theorem bytes_store_u32_le_chain {bs pk1 pk2 pk3 pk4 : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++ bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 24)).toInt ++
      pk3.drop (off + 4)) :
    pk4 = writeU32LE bs off v := by
  have hp1 := store1_step0 h1 (lt_of_add_le0 hbnd rfl)
  have hp2 := store1_step (k := 1) h2 (by rw [hp1, List.length_set]; exact lt_of_add_le hbnd rfl)
  have hp3 := store1_step (k := 2) h3
    (by rw [hp2, hp1, List.length_set, List.length_set]; exact lt_of_add_le hbnd rfl)
  have hp4 := store1_step (k := 3) h4 (by
    rw [hp3, hp2, hp1, List.length_set, List.length_set, List.length_set]
    exact lt_of_add_le hbnd rfl)
  rw [hp4, hp3, hp2, hp1]; rfl

/-! ## 7. Native `C0Stepper` / `BytesTactics` Codec, `bswapBits`, & `wordsToBytes` Bridges -/

@[framecalc norm]
theorem word8Array_eq_array64 (a : BitVec 64) (xs : List (BitVec 64)) :
    LeanQbe.Bedrock2.Test.word8Array a xs = array64 a xs :=
  (array64_eq_word8Array a xs).symm
theorem u16ToBytesBE_eq_u16ToBytesLE_bswap16 (w : BitVec 16) :
    u16ToBytesBE w = u16ToBytesLE (bswap16 w) := by
  obtain ⟨h1, h0⟩ := byteOf_packU16BE (byteOf w 0) (byteOf w 1)
  simp only [u16ToBytesBE, u16ToBytesLE, bswap16, h0, h1]
private theorem bswapBits_go_getLsbD_bw {w : Nat} (x : BitVec w) :
    ∀ (n j : Nat), j < 8 * n →
      (bswapBits.go x n).getLsbD j = x.getLsbD (8 * (n - 1 - j / 8) + j % 8) := by
  intro n; induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, Nat.add_sub_cancel, Nat.sub_zero]
    · have hge : 8 ≤ j := Nat.le_of_not_lt h8
      have hlt : j - 8 < 8 * n :=
        Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (8 * n) 8 ▸ Nat.mul_succ 8 n ▸ hj)
      have hj_eq : j = j - 8 + 8 := (Nat.sub_add_cancel hge).symm
      have hdiv : j / 8 = (j - 8) / 8 + 1 := by
        conv => lhs; rw [hj_eq]
        exact Nat.add_div_right (j - 8) (d_true (p := 0 < 8) rfl)
      have hmod : j % 8 = (j - 8) % 8 := by
        conv => lhs; rw [hj_eq]
        exact Nat.add_mod_right (j - 8) 8
      have hsub : n + 1 - 1 - j / 8 = n - 1 - (j - 8) / 8 := by
        rw [Nat.add_sub_cancel, hdiv, ← Nat.sub_sub, Nat.sub_right_comm]
      simp only [h8, ↓reduceIte, ih (j - 8) hlt, hmod, hsub]

@[scoped grind hom]
theorem bswapBits16_eq_bswap16 (w : BitVec 16) : bswapBits w = bswap16 w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits_go_getLsbD_bw w 2 j hj, bswap16, packU16BE_eq_LE, packU16LE_getLsbD _ _ j hj,
    getD_byteOf2_be (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl))]

@[scoped grind hom]
theorem bswapBits32_eq_bswap32 (w : BitVec 32) : bswapBits w = bswap32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits_go_getLsbD_bw w 4 j hj, bswap32, packU32BE_eq_LE, packU32LE_getLsbD _ _ _ _ j hj,
    getD_byteOf4_be (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl))]

@[scoped grind hom]
theorem bswapBits64_eq_bswap64 (w : BitVec 64) : bswapBits w = bswap64 w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits_go_getLsbD_bw w 8 j hj, bswap64, packU64BE_eq_LE,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj, getD_byteOf8_be (Nat.div_lt_of_lt_mul hj),
    byteOf_getLsbD_bw _ _ _ (Nat.mod_lt j (d_true (p := 0 < 8) rfl))]

/-! ### Unconditional `[scoped grind hom]` LE slice decode bridges -/

@[scoped grind hom]
theorem ofInt16_ofBytes_take2_zero_eq (bs : List UInt8) :
    BitVec.ofInt 16 (Int.ofBytes (bs.take 2)) = readU16LE bs 0 := by
  unfold readU16LE packU16LE
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;>
    simp only [List.take_nil, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_none,
      Option.getD_some, u8Bv_eq_ofNat]
  · rfl
  · simp [Int.ofBytes, BitVec.ofInt_natCast]
  · exact bv16_ofInt_ofBytes b0 b1

@[scoped grind hom]
theorem ofInt16_ofBytes_take2_eq (bs : List UInt8) (off : Nat) :
    BitVec.ofInt 16 (Int.ofBytes ((bs.drop off).take 2)) = readU16LE bs off := by
  rw [ofInt16_ofBytes_take2_zero_eq (bs.drop off), readU16LE_drop, Nat.add_zero]
@[scoped grind hom]
theorem ofInt32_ofBytes_take4_zero_eq (bs : List UInt8) :
    BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) = readU32LE bs 0 := by
  rw [FC.BytesU32.ofInt32_ofBytes_take4_zero_eq, ← readU32LE_mul4_eq_u32AtBytes bs 0]
@[scoped grind hom]
theorem ofInt32_ofBytes_take4_eq (bs : List UInt8) (off : Nat) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) = readU32LE bs off := by
  rw [ofInt32_ofBytes_take4_zero_eq (bs.drop off), readU32LE_drop, Nat.add_zero]
private theorem ofInt64_ofBytes_append_zeros (bs : List UInt8) (n : Nat) :
    Int.ofBytes (bs ++ List.replicate n 0) = Int.ofBytes bs := by
  induction bs with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, Int.ofBytes_cons, ih]; rfl
  | cons b rest ih =>
    rw [List.cons_append, Int.ofBytes_cons, Int.ofBytes_cons, ih]

@[scoped grind hom]
theorem ofInt64_ofBytes_take8_zero_eq (bs : List UInt8) :
    BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) = readU64LE bs 0 := by
  have hpad : BitVec.ofInt 64 (Int.ofBytes ((bs ++ List.replicate 8 0).take 8)) =
      BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) := by
    by_cases h8 : 8 ≤ bs.length
    · rw [List.take_append_of_le_length h8]
    · rw [List.take_append, List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge h8)),
        List.take_replicate, Nat.min_eq_left (Nat.sub_le 8 bs.length), ofInt64_ofBytes_append_zeros]
  have hget : ∀ k < 8, (bs ++ List.replicate 8 0).getD k 0 = bs.getD k 0 := by
    intro k hk
    by_cases hlt : k < bs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : bs.length ≤ k := Nat.le_of_not_lt hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        List.getElem?_replicate, Nat.lt_of_le_of_lt (Nat.sub_le k bs.length) hk, ↓reduceIte,
        Option.getD_some, List.getElem?_eq_none hge, Option.getD_none]
  rw [← hpad]
  have h8 : 0 + 8 ≤ (bs ++ List.replicate 8 0).length := by simp
  have hmain := ofInt64_ofBytes_take8 (bs ++ List.replicate 8 0) 0 h8
  simp only [List.drop_zero] at hmain
  rw [hmain]; unfold readU64LE
  rw [hget 0 (d_true rfl), hget 1 (d_true rfl), hget 2 (d_true rfl), hget 3 (d_true rfl),
    hget 4 (d_true rfl), hget 5 (d_true rfl), hget 6 (d_true rfl), hget 7 (d_true rfl)]

@[scoped grind hom]
theorem ofInt64_ofBytes_take8_eq (bs : List UInt8) (off : Nat) :
    BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8)) = readU64LE bs off := by
  rw [ofInt64_ofBytes_take8_zero_eq (bs.drop off), readU64LE_drop, Nat.add_zero]

/-! ### Direct `loadVal` lemmas for `C0StepperTactics.stepLoad` -/

theorem loadVal_bytes_u16ToBytesLE {m : Mem 64} {a : BitVec 64} {v : BitVec 16}
    {R : Mem 64 → Prop} (h : (bytes a (u16ToBytesLE v) ⋆ R) m) : loadVal m i16 a = some v := by
  rw [← int_toBytes2_eq_u16ToBytesLE] at h
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (n := 16) h FC.C0Stepper.ty_bytes_le_u64_2
theorem loadVal_bytes_u16ToBytesBE {m : Mem 64} {a : BitVec 64} {v : BitVec 16}
    {R : Mem 64 → Prop} (h : (bytes a (u16ToBytesBE v) ⋆ R) m) :
    loadVal m i16 a = some (bswap16 v) :=
  loadVal_bytes_u16ToBytesLE (u16ToBytesBE_eq_u16ToBytesLE_bswap16 v ▸ h)
theorem loadVal_bytes_u32ToBytesLE {m : Mem 64} {a : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} (h : (bytes a (u32ToBytesLE v) ⋆ R) m) : loadVal m i32 a = some v := by
  rw [← int_toBytes4_eq_u32ToBytesLE] at h
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (n := 32) h FC.C0Stepper.ty_bytes_le_u64_4
theorem loadVal_bytes_u32ToBytesBE {m : Mem 64} {a : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} (h : (bytes a (u32ToBytesBE v) ⋆ R) m) :
    loadVal m i32 a = some (bswap32 v) :=
  loadVal_bytes_u32ToBytesLE (u32ToBytesBE_eq_u32ToBytesLE_bswap32 v ▸ h)
theorem loadVal_bytes_u64ToBytesLE {m : Mem 64} {a : BitVec 64} {v : BitVec 64}
    {R : Mem 64 → Prop} (h : (bytes a (u64ToBytesLE v) ⋆ R) m) : loadVal m i64 a = some v := by
  rw [← int_toBytes8_eq_u64ToBytesLE] at h
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (n := 64) h FC.C0Stepper.ty_bytes_le_u64_8
theorem loadVal_bytes_u64ToBytesBE {m : Mem 64} {a : BitVec 64} {v : BitVec 64}
    {R : Mem 64 → Prop} (h : (bytes a (u64ToBytesBE v) ⋆ R) m) :
    loadVal m i64 a = some (bswap64 v) :=
  loadVal_bytes_u64ToBytesLE (u64ToBytesBE_eq_u64ToBytesLE_bswap64 v ▸ h)
theorem loadVal_bytes_readU16LE {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} (h : (bytes a ((bs.drop off).take 2) ⋆ R) m)
    (hl : ((bs.drop off).take 2).length = 2) : loadVal m i16 a = some (readU16LE bs off) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 16) h hl FC.C0Stepper.ty_bytes_le_u64_2,
    ofInt16_ofBytes_take2_eq]
theorem loadVal_bytes_readU16LE_zero {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a (bs.take 2) ⋆ R) m)
    (hl : (bs.take 2).length = 2) : loadVal m i16 a = some (readU16LE bs 0) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 16) h hl FC.C0Stepper.ty_bytes_le_u64_2,
    ofInt16_ofBytes_take2_zero_eq]
theorem loadVal_bytes_readU32LE {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} (h : (bytes a ((bs.drop off).take 4) ⋆ R) m)
    (hl : ((bs.drop off).take 4).length = 4) : loadVal m i32 a = some (readU32LE bs off) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 32) h hl FC.C0Stepper.ty_bytes_le_u64_4,
    ofInt32_ofBytes_take4_eq]
theorem loadVal_bytes_readU32LE_zero {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a (bs.take 4) ⋆ R) m)
    (hl : (bs.take 4).length = 4) : loadVal m i32 a = some (readU32LE bs 0) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 32) h hl FC.C0Stepper.ty_bytes_le_u64_4,
    ofInt32_ofBytes_take4_zero_eq]
theorem loadVal_bytes_readU64LE {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} (h : (bytes a ((bs.drop off).take 8) ⋆ R) m)
    (hl : ((bs.drop off).take 8).length = 8) : loadVal m i64 a = some (readU64LE bs off) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 64) h hl FC.C0Stepper.ty_bytes_le_u64_8,
    ofInt64_ofBytes_take8_eq]
theorem loadVal_bytes_readU64LE_zero {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (bytes a (bs.take 8) ⋆ R) m)
    (hl : (bs.take 8).length = 8) : loadVal m i64 a = some (readU64LE bs 0) := by
  rw [FC.C0Stepper.loadVal_bits_of_bytes (n := 64) h hl FC.C0Stepper.ty_bytes_le_u64_8,
    ofInt64_ofBytes_take8_zero_eq]

/-! ### Direct `bytes` store-collapse equalities for `BytesTactics` (`framecalc.bytesWord`) -/

private theorem int_toBytes1_bv8 (v : BitVec 8) : Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  rw [toBytes_bv_eq_toNat 1 v,
    show v.toNat = (UInt8.ofBitVec v).toNat by simp [UInt8.toNat_ofBitVec]]
  exact toBytes_u8 (UInt8.ofBitVec v)
theorem replace_toBytes1_eq_set (bs : List UInt8) (off : Nat) (v : BitVec 8)
    (hbnd : off + 1 ≤ bs.length) :
    bs.take off ++ Int.toBytes 1 v.toInt ++ bs.drop (off + 1) = bs.set off (UInt8.ofBitVec v) := by
  rw [int_toBytes1_bv8]; exact list_take_cons_drop_eq_set bs off _ (lt_of_add_le0 hbnd rfl)
theorem prefix_toBytes1_eq_set (bs : List UInt8) (v : BitVec 8) (hbnd : 1 ≤ bs.length) :
    Int.toBytes 1 v.toInt ++ bs.drop 1 = bs.set 0 (UInt8.ofBitVec v) := by
  simpa using replace_toBytes1_eq_set bs 0 v hbnd
theorem replace_toBytes2_eq_writeU16LE (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) :
    bs.take off ++ Int.toBytes 2 v.toInt ++ bs.drop (off + 2) = writeU16LE bs off v :=
  bytes_store_i16_cell hbnd rfl
theorem prefix_toBytes2_eq_writeU16LE (bs : List UInt8) (v : BitVec 16) (hbnd : 2 ≤ bs.length) :
    Int.toBytes 2 v.toInt ++ bs.drop 2 = writeU16LE bs 0 v := by
  simpa using replace_toBytes2_eq_writeU16LE bs 0 v hbnd
theorem replace_toBytes4_eq_writeU32LE (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ Int.toBytes 4 v.toInt ++ bs.drop (off + 4) = writeU32LE bs off v :=
  bytes_store_i32_cell hbnd rfl
theorem prefix_toBytes4_eq_writeU32LE (bs : List UInt8) (v : BitVec 32) (hbnd : 4 ≤ bs.length) :
    Int.toBytes 4 v.toInt ++ bs.drop 4 = writeU32LE bs 0 v := by
  simpa using replace_toBytes4_eq_writeU32LE bs 0 v hbnd
theorem replace_toBytes8_eq_writeU64LE (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) :
    bs.take off ++ Int.toBytes 8 v.toInt ++ bs.drop (off + 8) = writeU64LE bs off v :=
  bytes_store_i64_cell hbnd rfl
theorem prefix_toBytes8_eq_writeU64LE (bs : List UInt8) (v : BitVec 64) (hbnd : 8 ≤ bs.length) :
    Int.toBytes 8 v.toInt ++ bs.drop 8 = writeU64LE bs 0 v := by
  simpa using replace_toBytes8_eq_writeU64LE bs 0 v hbnd
theorem replace_toBytes2_bswap16_eq_writeU16BE (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) :
    bs.take off ++ Int.toBytes 2 (bswap16 v).toInt ++ bs.drop (off + 2) = writeU16BE bs off v := by
  rw [int_toBytes2_eq_u16ToBytesLE, ← u16ToBytesBE_eq_u16ToBytesLE_bswap16]
  exact list_take_2_drop_eq_set2 bs off _ _ hbnd
theorem prefix_toBytes2_bswap16_eq_writeU16BE (bs : List UInt8) (v : BitVec 16)
    (hbnd : 2 ≤ bs.length) : Int.toBytes 2 (bswap16 v).toInt ++ bs.drop 2 = writeU16BE bs 0 v := by
  simpa using replace_toBytes2_bswap16_eq_writeU16BE bs 0 v hbnd
theorem replace_toBytes2_bswapBits_eq_writeU16BE (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) :
    bs.take off ++ Int.toBytes 2 (bswapBits v).toInt ++ bs.drop (off + 2) =
      writeU16BE bs off v := by
  rw [bswapBits16_eq_bswap16]; exact replace_toBytes2_bswap16_eq_writeU16BE bs off v hbnd
theorem prefix_toBytes2_bswapBits_eq_writeU16BE (bs : List UInt8) (v : BitVec 16)
    (hbnd : 2 ≤ bs.length) :
    Int.toBytes 2 (bswapBits v).toInt ++ bs.drop 2 = writeU16BE bs 0 v := by
  simpa using replace_toBytes2_bswapBits_eq_writeU16BE bs 0 v hbnd
theorem replace_toBytes4_bswap32_eq_writeU32BE (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ Int.toBytes 4 (bswap32 v).toInt ++ bs.drop (off + 4) = writeU32BE bs off v :=
  bytes_store_i32_bswap_cell hbnd rfl
theorem prefix_toBytes4_bswap32_eq_writeU32BE (bs : List UInt8) (v : BitVec 32)
    (hbnd : 4 ≤ bs.length) : Int.toBytes 4 (bswap32 v).toInt ++ bs.drop 4 = writeU32BE bs 0 v := by
  simpa using replace_toBytes4_bswap32_eq_writeU32BE bs 0 v hbnd
theorem replace_toBytes4_bswapBits_eq_writeU32BE (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ Int.toBytes 4 (bswapBits v).toInt ++ bs.drop (off + 4) =
      writeU32BE bs off v := by
  rw [bswapBits32_eq_bswap32]; exact replace_toBytes4_bswap32_eq_writeU32BE bs off v hbnd
theorem prefix_toBytes4_bswapBits_eq_writeU32BE (bs : List UInt8) (v : BitVec 32)
    (hbnd : 4 ≤ bs.length) :
    Int.toBytes 4 (bswapBits v).toInt ++ bs.drop 4 = writeU32BE bs 0 v := by
  simpa using replace_toBytes4_bswapBits_eq_writeU32BE bs 0 v hbnd
theorem replace_toBytes8_bswap64_eq_writeU64BE (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) :
    bs.take off ++ Int.toBytes 8 (bswap64 v).toInt ++ bs.drop (off + 8) = writeU64BE bs off v :=
  bytes_store_i64_bswap_cell hbnd rfl
theorem prefix_toBytes8_bswap64_eq_writeU64BE (bs : List UInt8) (v : BitVec 64)
    (hbnd : 8 ≤ bs.length) : Int.toBytes 8 (bswap64 v).toInt ++ bs.drop 8 = writeU64BE bs 0 v := by
  simpa using replace_toBytes8_bswap64_eq_writeU64BE bs 0 v hbnd
theorem replace_toBytes8_bswapBits_eq_writeU64BE (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) :
    bs.take off ++ Int.toBytes 8 (bswapBits v).toInt ++ bs.drop (off + 8) =
      writeU64BE bs off v := by
  rw [bswapBits64_eq_bswap64]; exact replace_toBytes8_bswap64_eq_writeU64BE bs off v hbnd
theorem prefix_toBytes8_bswapBits_eq_writeU64BE (bs : List UInt8) (v : BitVec 64)
    (hbnd : 8 ≤ bs.length) :
    Int.toBytes 8 (bswapBits v).toInt ++ bs.drop 8 = writeU64BE bs 0 v := by
  simpa using replace_toBytes8_bswapBits_eq_writeU64BE bs 0 v hbnd

/-! ### `wordsToBytes{32,64}{,BE}` word-stride slice & replace equalities -/

private theorem replace_flatMap_fixed {α β : Type _} (f : α → List β) (k : Nat)
    (hfk : ∀ x, (f x).length = k) (ws : List α) (i : Nat) (v : α) (hi : i < ws.length) :
    (ws.flatMap f).take (k * i) ++ f v ++ (ws.flatMap f).drop (k * i + k) =
      (ws.set i v).flatMap f := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.take_zero, List.nil_append, List.flatMap_cons,
        List.set_cons_zero]
      rw [List.drop_append, List.drop_of_length_le (by rw [hfk]; exact Nat.le_refl _),
        List.nil_append, hfk w, Nat.sub_self, List.drop_zero]
    | succ i' =>
      simp only [List.flatMap_cons, List.set_cons_succ, List.length_cons] at hi ⊢
      have hlen : (f w).length ≤ k * (i' + 1) := hfk w ▸ mul_succ_ge k i'
      have hsub1 : k * (i' + 1) - (f w).length = k * i' := hfk w ▸ mul_succ_sub k i'
      have hsub2 : k * (i' + 1) + k - (f w).length = k * i' + k := hfk w ▸ mul_succ_add_sub k i'
      rw [List.take_append, List.take_of_length_le hlen, hsub1, List.drop_append,
        List.drop_of_length_le (Nat.le_trans hlen (Nat.le_add_right _ k)),
        List.nil_append, hsub2, List.append_assoc, List.append_assoc,
        ← List.append_assoc ((rest.flatMap f).take (k * i')), ih i' (Nat.lt_of_succ_lt_succ hi)]

theorem wordsToBytes32_slice_eq (ws : List (BitVec 32)) (off : Nat) (hmod : off % 4 = 0)
    (hbnd : off + 4 ≤ (wordsToBytes32 ws).length) :
    ((wordsToBytes32 ws).drop off).take 4 = u32ToBytesLE (ws.getD (off / 4) 0#32) := by
  have hi : off / 4 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes32_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [list_getD_eq_getElem ws 0#32 hi]
  exact drop_flatMap_fixed u32ToBytesLE 4 u32ToBytesLE_length ws (off / 4) hi
theorem wordsToBytes32_prefix_eq (ws : List (BitVec 32))
    (hbnd : 4 ≤ (wordsToBytes32 ws).length) :
    (wordsToBytes32 ws).take 4 = u32ToBytesLE (ws.getD 0 0#32) := by
  simpa using wordsToBytes32_slice_eq ws 0 rfl hbnd
theorem wordsToBytes32BE_slice_eq (ws : List (BitVec 32)) (off : Nat) (hmod : off % 4 = 0)
    (hbnd : off + 4 ≤ (wordsToBytes32BE ws).length) :
    ((wordsToBytes32BE ws).drop off).take 4 = u32ToBytesBE (ws.getD (off / 4) 0#32) := by
  have hi : off / 4 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes32BE_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [list_getD_eq_getElem ws 0#32 hi]
  exact drop_flatMap_fixed u32ToBytesBE 4 u32ToBytesBE_length ws (off / 4) hi
theorem wordsToBytes32BE_prefix_eq (ws : List (BitVec 32))
    (hbnd : 4 ≤ (wordsToBytes32BE ws).length) :
    (wordsToBytes32BE ws).take 4 = u32ToBytesBE (ws.getD 0 0#32) := by
  simpa using wordsToBytes32BE_slice_eq ws 0 rfl hbnd
theorem wordsToBytes64_slice_eq (ws : List (BitVec 64)) (off : Nat) (hmod : off % 8 = 0)
    (hbnd : off + 8 ≤ (wordsToBytes64 ws).length) :
    ((wordsToBytes64 ws).drop off).take 8 = u64ToBytesLE (ws.getD (off / 8) 0#64) := by
  have hi : off / 8 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes64_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [list_getD_eq_getElem ws 0#64 hi]
  exact drop_flatMap_fixed u64ToBytesLE 8 u64ToBytesLE_length ws (off / 8) hi
theorem wordsToBytes64_prefix_eq (ws : List (BitVec 64))
    (hbnd : 8 ≤ (wordsToBytes64 ws).length) :
    (wordsToBytes64 ws).take 8 = u64ToBytesLE (ws.getD 0 0#64) := by
  simpa using wordsToBytes64_slice_eq ws 0 rfl hbnd
theorem wordsToBytes64BE_slice_eq (ws : List (BitVec 64)) (off : Nat) (hmod : off % 8 = 0)
    (hbnd : off + 8 ≤ (wordsToBytes64BE ws).length) :
    ((wordsToBytes64BE ws).drop off).take 8 = u64ToBytesBE (ws.getD (off / 8) 0#64) := by
  have hi : off / 8 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes64BE_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [list_getD_eq_getElem ws 0#64 hi]
  exact drop_flatMap_fixed u64ToBytesBE 8 u64ToBytesBE_length ws (off / 8) hi
theorem wordsToBytes64BE_prefix_eq (ws : List (BitVec 64))
    (hbnd : 8 ≤ (wordsToBytes64BE ws).length) :
    (wordsToBytes64BE ws).take 8 = u64ToBytesBE (ws.getD 0 0#64) := by
  simpa using wordsToBytes64BE_slice_eq ws 0 rfl hbnd
theorem wordsToBytes32_replace_eq (ws : List (BitVec 32)) (off : Nat) (v : BitVec 32)
    (hmod : off % 4 = 0) (hbnd : off + 4 ≤ (wordsToBytes32 ws).length) :
    (wordsToBytes32 ws).take off ++ Int.toBytes 4 v.toInt ++ (wordsToBytes32 ws).drop (off + 4) =
      wordsToBytes32 (ws.set (off / 4) v) := by
  have hi : off / 4 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes32_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [int_toBytes4_eq_u32ToBytesLE]
  exact replace_flatMap_fixed u32ToBytesLE 4 u32ToBytesLE_length ws (off / 4) v hi
theorem wordsToBytes32_prefix_replace_eq (ws : List (BitVec 32)) (v : BitVec 32)
    (hbnd : 4 ≤ (wordsToBytes32 ws).length) :
    Int.toBytes 4 v.toInt ++ (wordsToBytes32 ws).drop 4 = wordsToBytes32 (ws.set 0 v) := by
  simpa using wordsToBytes32_replace_eq ws 0 v rfl hbnd
theorem wordsToBytes32BE_replace_eq (ws : List (BitVec 32)) (off : Nat) (v : BitVec 32)
    (hmod : off % 4 = 0) (hbnd : off + 4 ≤ (wordsToBytes32BE ws).length) :
    (wordsToBytes32BE ws).take off ++ Int.toBytes 4 v.toInt ++
        (wordsToBytes32BE ws).drop (off + 4) =
      wordsToBytes32BE (ws.set (off / 4) (bswap32 v)) := by
  have hi : off / 4 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes32BE_length ws ▸ hbnd)
  have hbytes : Int.toBytes 4 v.toInt = u32ToBytesBE (bswap32 v) := by
    rw [int_toBytes4_eq_u32ToBytesLE, u32ToBytesBE_eq_u32ToBytesLE_bswap32, bswap32_bswap32]
  conv => lhs; rw [← mul_div_eq hmod, hbytes]
  exact replace_flatMap_fixed u32ToBytesBE 4 u32ToBytesBE_length ws (off / 4) (bswap32 v) hi
theorem wordsToBytes32BE_prefix_replace_eq (ws : List (BitVec 32)) (v : BitVec 32)
    (hbnd : 4 ≤ (wordsToBytes32BE ws).length) :
    Int.toBytes 4 v.toInt ++ (wordsToBytes32BE ws).drop 4 =
      wordsToBytes32BE (ws.set 0 (bswap32 v)) := by
  simpa using wordsToBytes32BE_replace_eq ws 0 v rfl hbnd
theorem wordsToBytes64_replace_eq (ws : List (BitVec 64)) (off : Nat) (v : BitVec 64)
    (hmod : off % 8 = 0) (hbnd : off + 8 ≤ (wordsToBytes64 ws).length) :
    (wordsToBytes64 ws).take off ++ Int.toBytes 8 v.toInt ++ (wordsToBytes64 ws).drop (off + 8) =
      wordsToBytes64 (ws.set (off / 8) v) := by
  have hi : off / 8 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes64_length ws ▸ hbnd)
  conv => lhs; rw [← mul_div_eq hmod]
  rw [int_toBytes8_eq_u64ToBytesLE]
  exact replace_flatMap_fixed u64ToBytesLE 8 u64ToBytesLE_length ws (off / 8) v hi
theorem wordsToBytes64_prefix_replace_eq (ws : List (BitVec 64)) (v : BitVec 64)
    (hbnd : 8 ≤ (wordsToBytes64 ws).length) :
    Int.toBytes 8 v.toInt ++ (wordsToBytes64 ws).drop 8 = wordsToBytes64 (ws.set 0 v) := by
  simpa using wordsToBytes64_replace_eq ws 0 v rfl hbnd
theorem wordsToBytes64BE_replace_eq (ws : List (BitVec 64)) (off : Nat) (v : BitVec 64)
    (hmod : off % 8 = 0) (hbnd : off + 8 ≤ (wordsToBytes64BE ws).length) :
    (wordsToBytes64BE ws).take off ++ Int.toBytes 8 v.toInt ++
        (wordsToBytes64BE ws).drop (off + 8) =
      wordsToBytes64BE (ws.set (off / 8) (bswap64 v)) := by
  have hi : off / 8 < ws.length := div_lt_of_add_le hmod rfl (wordsToBytes64BE_length ws ▸ hbnd)
  have hbytes : Int.toBytes 8 v.toInt = u64ToBytesBE (bswap64 v) := by
    rw [int_toBytes8_eq_u64ToBytesLE, u64ToBytesBE_eq_u64ToBytesLE_bswap64, bswap64_bswap64]
  conv => lhs; rw [← mul_div_eq hmod, hbytes]
  exact replace_flatMap_fixed u64ToBytesBE 8 u64ToBytesBE_length ws (off / 8) (bswap64 v) hi
theorem wordsToBytes64BE_prefix_replace_eq (ws : List (BitVec 64)) (v : BitVec 64)
    (hbnd : 8 ≤ (wordsToBytes64BE ws).length) :
    Int.toBytes 8 v.toInt ++ (wordsToBytes64BE ws).drop 8 =
      wordsToBytes64BE (ws.set 0 (bswap64 v)) := by
  simpa using wordsToBytes64BE_replace_eq ws 0 v rfl hbnd

end

end LeanQbe.T.BytesWord
