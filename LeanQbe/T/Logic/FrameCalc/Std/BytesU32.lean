/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.Bytes

/-!
# `framecalc` standard module: `BytesU32`

Pure kernel (`<= std3`) little-endian 32-bit word (`u32`) load/store combinators over raw `bytes`
buffers (`List UInt8`):
* `u32OfBytesLE`, `u32AtBytes`, `writeU32Bytes` with length and read-over-write (`self` / `ne`)
  lemmas.
* 1-byte load & 4-byte shift-OR pack bridge (`ofInt8_ofBytes_take1`, `u32OfBytesLE_pack`,
  `ofInt32_ofBytes_take4`).
* 1-byte shift-mask store bridge (`toBytes1_bv8_u32_shift`) and one-shot collapse of 4 sequential
  byte stores (`bytes_store_u32_chain`, `bytes_store_u32_chain_bv`) as well as direct 4-byte `i32`
  cell stores (`toBytes4_bv32`, `bytes_store_u32_i32cell`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.BytesU32

open LeanQbe.T
open LeanQbe.T.FC.Index64

/-! ## 1. Little-Endian `u32` View & Update Definitions -/

@[expose] public def u32OfBytesLE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))

@[expose] public def u32AtBytes (bs : List UInt8) (wordIdx : Nat) : Nat :=
  u32OfBytesLE (bs.getD (4 * wordIdx) 0) (bs.getD (4 * wordIdx + 1) 0)
    (bs.getD (4 * wordIdx + 2) 0) (bs.getD (4 * wordIdx + 3) 0)

@[expose] public def writeU32Bytes (bs : List UInt8) (wordIdx : Nat) (v : BitVec 32) : List UInt8 :=
  (((bs.set (4 * wordIdx) (UInt8.ofNat (v.toNat % 256))).set
      (4 * wordIdx + 1) (UInt8.ofNat ((v.toNat >>> 8) % 256))).set
      (4 * wordIdx + 2) (UInt8.ofNat ((v.toNat >>> 16) % 256))).set
      (4 * wordIdx + 3) (UInt8.ofNat ((v.toNat >>> 24) % 256))

@[scoped grind hom_pred]
public theorem u32OfBytesLE_lt (b0 b1 b2 b3 : UInt8) :
    u32OfBytesLE b0 b1 b2 b3 < 2 ^ 32 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  unfold u32OfBytesLE
  omega

@[scoped grind hom_pred]
public theorem u32AtBytes_lt (bs : List UInt8) (wordIdx : Nat) :
    u32AtBytes bs wordIdx < 2 ^ 32 :=
  u32OfBytesLE_lt _ _ _ _

/-! ## 2. Load & Bitwise Pack Bridges -/

public theorem ofInt8_ofBytes_take1 (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop k).take 1)) = BitVec.ofNat 8 (bs[k]'hk).toNat := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.take_succ_cons, List.take_zero, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    Int.zero_mul, Int.zero_add]
  exact BitVec.ofInt_natCast 8 (bs[k]'hk).toNat

private theorem testBit_eq_div_mod (x i : Nat) :
    x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases (by omega : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem testBit_add_mul_two_pow {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = (a.testBit i || (decide (k ≤ i) && b.testBit (i - k))) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2i_pos : 0 < 2 ^ i := Nat.two_pow_pos i
  simp only [testBit_eq_div_mod]
  by_cases hik : k ≤ i
  · have hlt_false : a / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hik))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hik]
    have hdiv1 : (a + 2 ^ k * b) / 2 ^ k = b := by
      rw [Nat.mul_comm (2 ^ k) b, Nat.add_mul_div_right _ _ h2k_pos, Nat.div_eq_of_lt ha,
        Nat.zero_add]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]
    simp [hik, hlt_false, hdiv]
  · have hlt : i < k := by omega
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      have hk_eq : k = i + (1 + (k - i - 1)) := by omega
      conv => lhs; rw [hk_eq]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b) := by
      have hmul : 2 ^ k * b = (2 * (2 ^ (k - i - 1) * b)) * 2 ^ i := by
        rw [hpow]; ac_rfl
      rw [hmul, Nat.add_mul_div_right _ _ h2i_pos]
    have hmod : (a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b)) % 2 = (a / 2 ^ i) % 2 := by
      omega
    simp [hik, hdiv, hmod]

private theorem bv32_or_shl_ofNat {a b k : Nat} (ha : a < 2 ^ k) :
    BitVec.ofNat 32 a ||| (BitVec.ofNat 32 b <<< k) = BitVec.ofNat 32 (a + 2 ^ k * b) := by
  ext i hi
  rw [BitVec.getElem_or, BitVec.getElem_shiftLeft]
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [testBit_add_mul_two_pow ha i]
  by_cases hik : i < k
  · have hle : ¬ (k ≤ i) := by omega
    simp [hik, hle]
  · have hle : k ≤ i := by omega
    have hsub : i - k < 32 := by omega
    simp [hik, hle, hsub]

private theorem setWidth32_ofNat8_u8 (b : UInt8) :
    (BitVec.ofNat 8 b.toNat).setWidth 32 = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

public theorem u32OfBytesLE_pack (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)) =
    BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  rw [setWidth32_ofNat8_u8 b0, setWidth32_ofNat8_u8 b1,
    setWidth32_ofNat8_u8 b2, setWidth32_ofNat8_u8 b3]
  rw [bv32_or_shl_ofNat (k := 8) (by omega)]
  rw [bv32_or_shl_ofNat (k := 16) (by omega)]
  rw [bv32_or_shl_ofNat (k := 24) (by omega)]
  congr 1
  unfold u32OfBytesLE
  omega

public theorem u32OfBytesLE_pack_bv (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< 8#32) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< 16#32) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< 24#32) =
    BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  simp only [BitVec.shiftLeft_eq', show (8#32).toNat = 8 from rfl,
    show (16#32).toNat = 16 from rfl, show (24#32).toNat = 24 from rfl]
  exact u32OfBytesLE_pack b0 b1 b2 b3

@[scoped grind =]
public theorem ofInt32_ofBytes_take4 (bs : List UInt8) (wordIdx : Nat)
    (hbnd : 4 * wordIdx + 4 ≤ bs.length) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * wordIdx)).take 4)) =
      BitVec.ofNat 32 (u32AtBytes bs wordIdx) := by
  have h0 : 4 * wordIdx < bs.length := by omega
  have h1 : 4 * wordIdx + 1 < bs.length := by omega
  have h2 : 4 * wordIdx + 2 < bs.length := by omega
  have h3 : 4 * wordIdx + 3 < bs.length := by omega
  have hd0 : bs.drop (4 * wordIdx) = bs[4 * wordIdx] :: bs.drop (4 * wordIdx + 1) :=
    List.drop_eq_getElem_cons h0
  have hd1 : bs.drop (4 * wordIdx + 1) = bs[4 * wordIdx + 1] :: bs.drop (4 * wordIdx + 2) :=
    List.drop_eq_getElem_cons h1
  have hd2 : bs.drop (4 * wordIdx + 2) = bs[4 * wordIdx + 2] :: bs.drop (4 * wordIdx + 3) :=
    List.drop_eq_getElem_cons h2
  have hd3 : bs.drop (4 * wordIdx + 3) = bs[4 * wordIdx + 3] :: bs.drop (4 * wordIdx + 4) :=
    List.drop_eq_getElem_cons h3
  rw [hd0, List.take_succ_cons, hd1, List.take_succ_cons,
    hd2, List.take_succ_cons, hd3, List.take_succ_cons, List.take_zero]
  unfold u32AtBytes u32OfBytesLE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3]
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil]
  have heq :
      (((0 * 256 + (bs[4 * wordIdx + 3].toNat : Int)) * 256 + bs[4 * wordIdx + 2].toNat) * 256 +
          bs[4 * wordIdx + 1].toNat) * 256 + bs[4 * wordIdx].toNat =
      ((bs[4 * wordIdx].toNat + 256 * (bs[4 * wordIdx + 1].toNat +
        256 * (bs[4 * wordIdx + 2].toNat + 256 * bs[4 * wordIdx + 3].toNat)) : Nat) : Int) := by
    omega
  rw [heq]
  exact BitVec.ofInt_natCast 32 _

@[scoped grind hom]
public theorem ofInt32_ofBytes_take4_zero_eq (bs : List UInt8) :
    BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) = BitVec.ofNat 32 (u32AtBytes bs 0) := by
  unfold u32AtBytes u32OfBytesLE
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
    simp only [Nat.mul_zero, Nat.zero_add, List.take_nil, List.take_succ_cons, List.take_zero,
      List.getD_eq_getElem?_getD, List.getElem?_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_none, Option.getD_some,
      Int.ofBytes, List.foldr_cons, List.foldr_nil]
  · rfl
  · have h : (((0 : Int) * 256 + b0.toNat) : Int) = ((b0.toNat + 256 * 0 : Nat) : Int) := by
      omega
    rw [h]; exact BitVec.ofInt_natCast 32 _
  · have h : (((0 : Int) * 256 + b1.toNat) * 256 + b0.toNat) =
        ((b0.toNat + 256 * (b1.toNat + 256 * 0) : Nat) : Int) := by omega
    rw [h]; exact BitVec.ofInt_natCast 32 _
  · have h : ((((0 : Int) * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat) =
        ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * 0)) : Nat) : Int) := by omega
    rw [h]; exact BitVec.ofInt_natCast 32 _
  · have h : (((((0 : Int) * 256 + b3.toNat) * 256 + b2.toNat) * 256 + b1.toNat) * 256 +
        b0.toNat) =
        ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
      omega
    rw [h]; exact BitVec.ofInt_natCast 32 _

@[scoped grind hom]
public theorem ofInt32_ofBytes_take4_eq (bs : List UInt8) (wordIdx : Nat) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * wordIdx)).take 4)) =
      BitVec.ofNat 32 (u32AtBytes bs wordIdx) := by
  rw [ofInt32_ofBytes_take4_zero_eq (bs.drop (4 * wordIdx))]
  unfold u32AtBytes
  simp only [Nat.mul_zero, Nat.zero_add, LeanQbe.T.FC.getD_drop, Nat.add_zero]

@[scoped grind hom]
public theorem toNat_ofInt32_ofBytes_take4_zero_eq (bs : List UInt8) :
    (BitVec.ofInt 32 (Int.ofBytes (bs.take 4))).toNat = u32AtBytes bs 0 := by
  rw [ofInt32_ofBytes_take4_zero_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs 0)]

@[scoped grind hom]
public theorem toNat_ofInt32_ofBytes_take4_eq (bs : List UInt8) (wordIdx : Nat) :
    (BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * wordIdx)).take 4))).toNat =
      u32AtBytes bs wordIdx := by
  rw [ofInt32_ofBytes_take4_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs wordIdx)]

@[scoped grind hom]
public theorem u32AtBytes_drop_mul4 (bs : List UInt8) (i j : Nat) :
    u32AtBytes (bs.drop (4 * i)) j = u32AtBytes bs (i + j) := by
  unfold u32AtBytes
  simp only [LeanQbe.T.FC.getD_drop, Nat.mul_add, ← Nat.add_assoc]

@[scoped grind hom]
public theorem u32AtBytes_drop_mul4_zero (bs : List UInt8) (i : Nat) :
    u32AtBytes (bs.drop (4 * i)) 0 = u32AtBytes bs i := by
  simpa using u32AtBytes_drop_mul4 bs i 0

/-! ## 3. Store & Read-Over-Write Bridges -/

private theorem toBytes_bv_eq_toNat (n : Nat) (x : BitVec (8 * n)) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  rw [← Int.toBytes_emod n x.toInt, ← Int.toBytes_emod n (x.toNat : Int)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hx := x.isLt
  have hpow : (↑(2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := Int.natCast_pow 2 (8 * n)
  by_cases hmsb : x.msb = true
  · simp only [hmsb, ↓reduceIte]
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte]

public theorem toBytes1_bv8_u32_shift (v : BitVec 32) (s : Nat) :
    Int.toBytes 1 (BitVec.setWidth 8 ((v >>> s) &&& 255#32)).toInt =
      [UInt8.ofNat ((v.toNat >>> s) % 256)] := by
  let x : BitVec 8 := BitVec.setWidth 8 ((v >>> s) &&& 255#32)
  let b : UInt8 := UInt8.ofNat ((v.toNat >>> s) % 256)
  have htb : Int.toBytes 1 x.toInt = Int.toBytes 1 (x.toNat : Int) :=
    toBytes_bv_eq_toNat 1 x
  have hxn : x.toNat = b.toNat := by
    simp only [x, b, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      UInt8.toNat_ofNat']
    have hand : (v.toNat >>> s) &&& (255#32).toNat = (v.toNat >>> s) % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (v.toNat >>> s) 8
    rw [hand]
  change Int.toBytes 1 x.toInt = [b]
  rw [htb, hxn]
  exact toBytes_u8 b

public theorem toBytes1_bv8_u32_mask (v : BitVec 32) :
    Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#32)).toInt =
      [UInt8.ofNat (v.toNat % 256)] := by
  simpa using toBytes1_bv8_u32_shift v 0

public theorem toBytes4_bv32 (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [UInt8.ofNat (v.toNat % 256),
       UInt8.ofNat ((v.toNat >>> 8) % 256),
       UInt8.ofNat ((v.toNat >>> 16) % 256),
       UInt8.ofNat ((v.toNat >>> 24) % 256)] := by
  have htb : Int.toBytes 4 v.toInt = Int.toBytes 4 (v.toNat : Int) :=
    toBytes_bv_eq_toNat 4 v
  rw [htb]
  have hstep (k : Nat) (n : Nat) :
      Int.toBytes (k + 1) (n : Int) =
        UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
    simp only [Int.toBytes, Int.take]
    have hmod : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by omega
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
    rw [hmod, hdiv]
  rw [hstep 3, hstep 2, hstep 1, hstep 0]
  simp only [Int.toBytes, Nat.shiftRight_eq_div_pow]
  have hd1 : v.toNat / 2 ^ 8 = v.toNat / 256 := rfl
  have hd2 : v.toNat / 2 ^ 16 = v.toNat / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  have hd3 : v.toNat / 2 ^ 24 = v.toNat / 256 / 256 / 256 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [hd1, hd2, hd3]

@[simp, scoped grind hom]
public theorem writeU32Bytes_length (bs : List UInt8) (idx : Nat) (v : BitVec 32) :
    (writeU32Bytes bs idx v).length = bs.length := by
  simp [writeU32Bytes]

public theorem u32AtBytes_write_self (bs : List UInt8) (idx : Nat) (v : BitVec 32)
    (hbnd : 4 * idx + 4 ≤ bs.length) :
    u32AtBytes (writeU32Bytes bs idx v) idx = v.toNat := by
  unfold u32AtBytes writeU32Bytes u32OfBytesLE
  have h0 : 4 * idx < bs.length := by omega
  have h1 : 4 * idx + 1 < bs.length := by omega
  have h2 : 4 * idx + 2 < bs.length := by omega
  have h3 : 4 * idx + 3 < bs.length := by omega
  rw [Index64.list_getD_set_ne _ _ _ (by omega), Index64.list_getD_set_ne _ _ _ (by omega),
    Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ h0]
  rw [Index64.list_getD_set_ne _ _ _ (by omega), Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp [h1])]
  rw [Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp [h2])]
  rw [list_getD_set_self _ _ _ _ (by simp [h3])]
  have hv := v.isLt
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

public theorem u32AtBytes_write_ne (bs : List UInt8) {idx j : Nat} (v : BitVec 32)
    (hne : j ≠ idx) :
    u32AtBytes (writeU32Bytes bs idx v) j = u32AtBytes bs j := by
  unfold u32AtBytes writeU32Bytes
  have step (k : Nat) (hk : k < 4) :
      ((((bs.set (4 * idx) (UInt8.ofNat (v.toNat % 256))).set
          (4 * idx + 1) (UInt8.ofNat ((v.toNat >>> 8) % 256))).set
          (4 * idx + 2) (UInt8.ofNat ((v.toNat >>> 16) % 256))).set
          (4 * idx + 3) (UInt8.ofNat ((v.toNat >>> 24) % 256))).getD (4 * j + k) 0 =
        bs.getD (4 * j + k) 0 := by
    rw [Index64.list_getD_set_ne _ _ _ (by omega), Index64.list_getD_set_ne _ _ _ (by omega),
      Index64.list_getD_set_ne _ _ _ (by omega), Index64.list_getD_set_ne _ _ _ (by omega)]
  have s0 := step 0 (by omega)
  simp only [Nat.add_zero] at s0
  rw [s0, step 1 (by omega), step 2 (by omega), step 3 (by omega)]

/-- One-shot collapse of the 4 sequential `pk1..pk4` byte-store equations emitted by `fsteps_nogrp`
into `pk4 = writeU32Bytes bs wordIdx v`. -/
public theorem bytes_store_u32_chain
    {bs pk1 pk2 pk3 pk4 : List UInt8} {off wordIdx : Nat} {v : BitVec 32}
    (hoff : off = 4 * wordIdx) (hbnd : 4 * wordIdx + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++
      Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#32)).toInt ++ bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (8 : Nat)) &&& 255#32)).toInt ++ pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (16 : Nat)) &&& 255#32)).toInt ++ pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (24 : Nat)) &&& 255#32)).toInt ++
        pk3.drop (off + 4)) :
    pk4 = writeU32Bytes bs wordIdx v := by
  subst hoff
  have hp1 : pk1 = bs.set (4 * wordIdx) (UInt8.ofNat (v.toNat % 256)) := by
    rw [h1, toBytes1_bv8_u32_mask, list_take_cons_drop_eq_set _ _ _ (by omega)]
  have hp2 : pk2 = pk1.set (4 * wordIdx + 1) (UInt8.ofNat ((v.toNat >>> 8) % 256)) := by
    rw [h2, toBytes1_bv8_u32_shift, list_take_cons_drop_eq_set _ _ _ (by simp [hp1]; omega)]
  have hp3 : pk3 = pk2.set (4 * wordIdx + 2) (UInt8.ofNat ((v.toNat >>> 16) % 256)) := by
    rw [h3, toBytes1_bv8_u32_shift, list_take_cons_drop_eq_set _ _ _ (by simp [hp2, hp1]; omega)]
  have hp4 : pk4 = pk3.set (4 * wordIdx + 3) (UInt8.ofNat ((v.toNat >>> 24) % 256)) := by
    rw [h4, toBytes1_bv8_u32_shift,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp3, hp2, hp1]; omega)]
  rw [hp4, hp3, hp2, hp1]
  rfl

/-- `BitVec 32`-shift variant (`8#32`, `16#32`, `24#32`) of `bytes_store_u32_chain`. -/
public theorem bytes_store_u32_chain_bv
    {bs pk1 pk2 pk3 pk4 : List UInt8} {off wordIdx : Nat} {v : BitVec 32}
    (hoff : off = 4 * wordIdx) (hbnd : 4 * wordIdx + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++
      Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#32)).toInt ++ bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> 8#32) &&& 255#32)).toInt ++ pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> 16#32) &&& 255#32)).toInt ++ pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> 24#32) &&& 255#32)).toInt ++ pk3.drop (off + 4)) :
    pk4 = writeU32Bytes bs wordIdx v := by
  simp only [BitVec.ushiftRight_eq', show (8#32).toNat = 8 from rfl,
    show (16#32).toNat = 16 from rfl, show (24#32).toNat = 24 from rfl] at h2 h3 h4
  exact bytes_store_u32_chain hoff hbnd h1 h2 h3 h4

private theorem list_take_four_drop_eq_set4 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 x3 : α) (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2, x3] ++ bs.drop (off + 4) =
      (((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3 := by
  induction bs generalizing off with
  | nil => simp at hbnd
  | cons b rest ih =>
    cases off with
    | zero =>
      rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩ <;> simp at hbnd
      rfl
    | succ off' =>
      simp only [List.length_cons] at hbnd
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (b :: ·) (ih off' (by omega))

/-- Companion collapse lemma for direct 4-byte `i32` cell stores into `bytes` buffers. -/
public theorem bytes_store_u32_i32cell
    {bs pk : List UInt8} {off wordIdx : Nat} {v : BitVec 32}
    (hoff : off = 4 * wordIdx) (hbnd : 4 * wordIdx + 4 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 4 v.toInt ++ bs.drop (off + 4)) :
    pk = writeU32Bytes bs wordIdx v := by
  subst hoff
  rw [hpk, toBytes4_bv32, list_take_four_drop_eq_set4 _ _ _ _ _ _ hbnd]
  rfl

attribute [scoped grind =] u32AtBytes_write_self u32AtBytes_write_ne

end LeanQbe.T.FC.BytesU32

namespace LeanQbe.T.FC

attribute [scoped grind hom_pred]
  BytesU32.u32OfBytesLE_lt
  BytesU32.u32AtBytes_lt

attribute [scoped grind hom]
  BytesU32.writeU32Bytes_length
  BytesU32.ofInt32_ofBytes_take4_zero_eq
  BytesU32.ofInt32_ofBytes_take4_eq
  BytesU32.toNat_ofInt32_ofBytes_take4_zero_eq
  BytesU32.toNat_ofInt32_ofBytes_take4_eq
  BytesU32.u32AtBytes_drop_mul4
  BytesU32.u32AtBytes_drop_mul4_zero

attribute [scoped grind =]
  BytesU32.ofInt32_ofBytes_take4
  BytesU32.u32AtBytes_write_self
  BytesU32.u32AtBytes_write_ne

end LeanQbe.T.FC
