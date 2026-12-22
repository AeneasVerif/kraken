/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Bao1x Boot0 General `memcpy` Loops & Bit-Packing Helpers (`0x6001_3df4`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemcpyBase`)

Strictly `<= std3`, pure-M2 (no `Bao1xMmioMemLayout` / `InSramSpan` required in the core loops!)
loop lemmas, bit-packing identities, and a `bao1xMmioMemLayout_of_sram_replace` bridge used by
`Boot0Ed25519VerifyRawPrepMemcpy`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open Std.ExtHashMap (sep_assoc sep_comm sep_comm_l)

public section

/-! ## 1. Little-Endian `pack4` Shift-and-Combine Identities (`r ∈ {1, 2, 3}`) -/

@[expose] def pack4 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8) |||
  (b2.toBitVec.zeroExtend 32 <<< 16) ||| (b3.toBitVec.zeroExtend 32 <<< 24)

theorem u8_zext_trunc_id_vr (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.zeroExtend 32).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq; change (b.toBitVec.setWidth 32).setWidth 8 = b.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Nat.lt_trans hi (by decide : 8 < 32)]

private theorem bv32_getLsbD_ge32 (x : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    x.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem bv32_mask_getLsbD {m k : Nat} (hk : k < 32) :
    (BitVec.ofNat 32 (2 ^ m - 1)).getLsbD k = decide (k < m) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem nat_mul_add_lt {a b B M : Nat} (ha : a < M) (hb : b < B) :
    a + b * M < B * M := by
  calc a + b * M < M + b * M := Nat.add_lt_add_right ha _
    _ = (b + 1) * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ B * M := Nat.mul_le_mul_right M hb

private theorem nat_sub_lt8 {i k : Nat} (hge : k ≤ i) (hlt : i < k + 8) : i - k < 8 :=
  Nat.sub_lt_left_of_lt_add hge hlt

private theorem nat_not_sub_lt8 {i k : Nat} (hge : k + 8 ≤ i) : ¬(i - k < 8) :=
  Nat.not_lt.mpr (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hge))

private theorem lt32_quad {i : Nat} (hi : i < 32) {P : Prop}
    (h0 : i < 8 → P) (h1 : 8 ≤ i → i < 16 → P)
    (h2 : 16 ≤ i → i < 24 → P) (h3 : 24 ≤ i → i < 32 → P) : P :=
  if ha : i < 8 then h0 ha
  else if hb : i < 16 then h1 (Nat.le_of_not_lt ha) hb
  else if hc : i < 24 then h2 (Nat.le_of_not_lt hb) hc
  else h3 (Nat.le_of_not_lt hc) hi

private theorem nat_mul4_add_div4 (k r : Nat) (hr : r < 4) : (4 * k + r) / 4 = k := by
  rw [Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem nat_mul4_add_mod4 (k r : Nat) (hr : r < 4) : (4 * k + r) % 4 = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem leBytesToWord_eq_pack4 (bs : Nat → UInt8) (k : Nat) :
    leBytesToWord bs k = pack4 (bs (4 * k)) (bs (4 * k + 1)) (bs (4 * k + 2)) (bs (4 * k + 3)) := by
  unfold leBytesToWord pack4
  have hOr : ∀ (x y : BitVec 32), x &&& y = 0#32 → x.toNat + y.toNat < 2 ^ 32 →
      (x ||| y).toNat = x.toNat + y.toNat := fun x y hZ hLt => by
    rw [← BitVec.add_eq_or_of_and_eq_zero x y hZ, BitVec.toNat_add, Nat.mod_eq_of_lt hLt]
  have hz : ∀ u : UInt8, (u.toBitVec.zeroExtend 32).toNat = u.toNat := fun u => by
    change (u.toBitVec.setWidth 32).toNat = u.toBitVec.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
  have hsh : ∀ (u : UInt8) (s : Nat), s ≤ 24 →
      ((u.toBitVec.zeroExtend 32) <<< s).toNat = u.toNat * 2 ^ s := fun u s hs => by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    have hPow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right u.toNat_lt (Nat.two_pow_pos s))
      (Nat.mul_le_mul_left 256 hPow))
  have hD1 : (bs (4 * k)).toBitVec.zeroExtend 32 &&&
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 8
    · simp only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [h, decide_false, Bool.false_and]
  have hD2 : ((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) &&&
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 16
    · simp only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hge := Nat.le_of_not_lt h
      have h8 : ¬(i < 8) := Nat.not_lt.mpr (Nat.le_trans (by decide) hge)
      have hs8 : ¬(i - 8 < 8) := nat_not_sub_lt8 hge
      simp only [h8, hs8, decide_false, Bool.false_and, Bool.and_false, Bool.or_self]
  have hD3 : (((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16)) &&&
      ((bs (4 * k + 3)).toBitVec.zeroExtend 32 <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 24
    · simp only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hge := Nat.le_of_not_lt h
      have h8 : ¬(i < 8) := Nat.not_lt.mpr (Nat.le_trans (by decide) hge)
      have hs8 : ¬(i - 8 < 8) := nat_not_sub_lt8 (Nat.le_trans (by decide) hge)
      have hs16 : ¬(i - 16 < 8) := nat_not_sub_lt8 hge
      simp only [h8, hs8, hs16, decide_false, Bool.false_and, Bool.and_false, Bool.or_self]
  have h01 : (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 < 65536 :=
    nat_mul_add_lt (bs (4 * k)).toNat_lt (bs (4 * k + 1)).toNat_lt
  have h012 : (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 +
      (bs (4 * k + 2)).toNat * 65536 < 16777216 :=
    nat_mul_add_lt h01 (bs (4 * k + 2)).toNat_lt
  have h0123 : (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 +
      (bs (4 * k + 2)).toNat * 65536 + (bs (4 * k + 3)).toNat * 16777216 < 2 ^ 32 :=
    nat_mul_add_lt h012 (bs (4 * k + 3)).toNat_lt
  have he1 : ((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 := by
    rw [hOr _ _ hD1 (by rw [hz, hsh _ 8 (by decide)]; exact Nat.lt_trans h01 (by decide)),
        hz, hsh _ 8 (by decide)]
  have he2 : (((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16)).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 + (bs (4 * k + 2)).toNat * 65536 := by
    rw [hOr _ _ hD2 (by rw [he1, hsh _ 16 (by decide)]; exact Nat.lt_trans h012 (by decide)),
        he1, hsh _ 16 (by decide)]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0123]
  rw [hOr _ _ hD3 (by rw [he2, hsh _ 24 (by decide)]; exact h0123), he2, hsh _ 24 (by decide)]

private theorem pack4_getLsbD_0 (b0 b1 b2 b3 : UInt8) {i : Nat} (h8 : i < 8) :
    (pack4 b0 b1 b2 b3).getLsbD i = b0.toBitVec.getLsbD i := by
  have h16 : i < 16 := Nat.lt_trans h8 (by decide)
  have h24 : i < 24 := Nat.lt_trans h8 (by decide)
  unfold pack4
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD,
    h8, h16, h24, decide_true, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.or_false]

private theorem pack4_getLsbD_1 (b0 b1 b2 b3 : UInt8) {i : Nat} (hge : 8 ≤ i) (h16 : i < 16) :
    (pack4 b0 b1 b2 b3).getLsbD i = b1.toBitVec.getLsbD (i - 8) := by
  have h8 : ¬(i < 8) := Nat.not_lt.mpr hge
  have h24 : i < 24 := Nat.lt_trans h16 (by decide)
  have h32 : i < 32 := Nat.lt_trans h16 (by decide)
  have hs : i - 8 < 8 := nat_sub_lt8 hge h16
  unfold pack4
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD,
    h8, h16, h24, h32, hs, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false]

private theorem pack4_getLsbD_2 (b0 b1 b2 b3 : UInt8) {i : Nat} (hge : 16 ≤ i) (h24 : i < 24) :
    (pack4 b0 b1 b2 b3).getLsbD i = b2.toBitVec.getLsbD (i - 16) := by
  have h8 : ¬(i < 8) := Nat.not_lt.mpr (Nat.le_trans (by decide) hge)
  have h16 : ¬(i < 16) := Nat.not_lt.mpr hge
  have h32 : i < 32 := Nat.lt_trans h24 (by decide)
  have hs8 : ¬(i - 8 < 8) := nat_not_sub_lt8 hge
  have hs16 : i - 16 < 8 := nat_sub_lt8 hge h24
  unfold pack4
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD,
    h8, h16, h24, h32, hs8, hs16, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false]

private theorem pack4_getLsbD_3 (b0 b1 b2 b3 : UInt8) {i : Nat} (hge : 24 ≤ i) (h32 : i < 32) :
    (pack4 b0 b1 b2 b3).getLsbD i = b3.toBitVec.getLsbD (i - 24) := by
  have h8 : ¬(i < 8) := Nat.not_lt.mpr (Nat.le_trans (by decide) hge)
  have h16 : ¬(i < 16) := Nat.not_lt.mpr (Nat.le_trans (by decide) hge)
  have h24 : ¬(i < 24) := Nat.not_lt.mpr hge
  have hs8 : ¬(i - 8 < 8) := nat_not_sub_lt8 (Nat.le_trans (by decide) hge)
  have hs16 : ¬(i - 16 < 8) := nat_not_sub_lt8 hge
  have hs24 : i - 24 < 8 := nat_sub_lt8 hge h32
  unfold pack4
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD,
    h8, h16, h24, h32, hs8, hs16, hs24, decide_true, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or]

theorem pack4_shift1 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 8) ||| ((pack4 c0 c1 c2 c3) <<< 24) =
      pack4 a1 a2 a3 c0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 8).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (8 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft]
  refine lt32_quad hi (fun h8 => ?_) (fun h8 h16 => ?_) (fun h16 h24 => ?_) (fun h24 h32 => ?_)
  · rw [pack4_getLsbD_1 _ _ _ _ (Nat.le_add_right 8 i) (Nat.add_lt_add_left h8 8),
        pack4_getLsbD_0 _ _ _ _ h8, Nat.add_sub_cancel_left]
    simp only [Nat.lt_trans h8 (by decide : 8 < 24), decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [pack4_getLsbD_2 _ _ _ _ (Nat.add_le_add_left h8 8) (Nat.add_lt_add_left h16 8),
        pack4_getLsbD_1 _ _ _ _ h8 h16, show 8 + i - 16 = i - 8 from Nat.add_sub_add_left 8 i 8]
    simp only [Nat.lt_trans h16 (by decide : 16 < 24), decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [pack4_getLsbD_3 _ _ _ _ (Nat.add_le_add_left h16 8) (Nat.add_lt_add_left h24 8),
        pack4_getLsbD_2 _ _ _ _ h16 h24, show 8 + i - 24 = i - 16 from Nat.add_sub_add_left 8 i 16]
    simp only [h24, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left h24 8),
        pack4_getLsbD_3 _ _ _ _ h24 h32,
        pack4_getLsbD_0 _ _ _ _ (nat_sub_lt8 h24 h32)]
    simp only [Nat.not_lt.mpr h24, h32, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]

theorem pack4_shift2 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 16) ||| ((pack4 c0 c1 c2 c3) <<< 16) =
      pack4 a2 a3 c0 c1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 16).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (16 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft]
  refine lt32_quad hi (fun h8 => ?_) (fun h8 h16 => ?_) (fun h16 h24 => ?_) (fun h24 h32 => ?_)
  · rw [pack4_getLsbD_2 _ _ _ _ (Nat.le_add_right 16 i) (Nat.add_lt_add_left h8 16),
        pack4_getLsbD_0 _ _ _ _ h8, Nat.add_sub_cancel_left]
    simp only [Nat.lt_trans h8 (by decide : 8 < 16), decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [pack4_getLsbD_3 _ _ _ _ (Nat.add_le_add_left h8 16) (Nat.add_lt_add_left h16 16),
        pack4_getLsbD_1 _ _ _ _ h8 h16, show 16 + i - 24 = i - 8 from Nat.add_sub_add_left 16 i 8]
    simp only [h16, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left h16 16),
        pack4_getLsbD_2 _ _ _ _ h16 h24,
        pack4_getLsbD_0 _ _ _ _ (nat_sub_lt8 h16 h24)]
    simp only [Nat.not_lt.mpr h16, hi, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]
  · have hge16 : 16 ≤ i := Nat.le_trans (by decide) h24
    have hge8 : 8 ≤ i - 16 := Nat.le_sub_of_add_le h24
    have hlt16 : i - 16 < 16 := Nat.sub_lt_left_of_lt_add hge16 h32
    rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left hge16 16),
        pack4_getLsbD_3 _ _ _ _ h24 h32,
        pack4_getLsbD_1 _ _ _ _ hge8 hlt16,
        show i - 16 - 8 = i - 24 from (Nat.sub_add_eq i 16 8).symm]
    simp only [Nat.not_lt.mpr hge16, h32, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]

theorem pack4_shift3 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 24) ||| ((pack4 c0 c1 c2 c3) <<< 8) =
      pack4 a3 c0 c1 c2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 24).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (24 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft]
  refine lt32_quad hi (fun h8 => ?_) (fun h8 h16 => ?_) (fun h16 h24 => ?_) (fun h24 h32 => ?_)
  · rw [pack4_getLsbD_3 _ _ _ _ (Nat.le_add_right 24 i) (Nat.add_lt_add_left h8 24),
        pack4_getLsbD_0 _ _ _ _ h8, Nat.add_sub_cancel_left]
    simp only [h8, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left h8 24),
        pack4_getLsbD_1 _ _ _ _ h8 h16,
        pack4_getLsbD_0 _ _ _ _ (nat_sub_lt8 h8 h16)]
    simp only [Nat.not_lt.mpr h8, hi, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]
  · have hge8 : 8 ≤ i := Nat.le_trans (by decide) h16
    have hs8 : 8 ≤ i - 8 := Nat.le_sub_of_add_le h16
    have hs16 : i - 8 < 16 := Nat.sub_lt_left_of_lt_add hge8 h24
    rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left hge8 24),
        pack4_getLsbD_2 _ _ _ _ h16 h24,
        pack4_getLsbD_1 _ _ _ _ hs8 hs16,
        show i - 8 - 8 = i - 16 from (Nat.sub_add_eq i 8 8).symm]
    simp only [Nat.not_lt.mpr hge8, hi, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]
  · have hge8 : 8 ≤ i := Nat.le_trans (by decide) h24
    have hs16 : 16 ≤ i - 8 := Nat.le_sub_of_add_le h24
    have hs24 : i - 8 < 24 := Nat.sub_lt_left_of_lt_add hge8 h32
    rw [bv32_getLsbD_ge32 _ (Nat.add_le_add_left hge8 24),
        pack4_getLsbD_3 _ _ _ _ h24 h32,
        pack4_getLsbD_2 _ _ _ _ hs16 hs24,
        show i - 8 - 16 = i - 24 from (Nat.sub_add_eq i 8 16).symm]
    simp only [Nat.not_lt.mpr hge8, h32, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]

theorem pack4_zero_or_eq (b0 b1 b2 : UInt8) :
    ((b1.toBitVec.zeroExtend 32 <<< 8) |||
      ((b2.toBitVec.zeroExtend 32 <<< 16) ||| b0.toBitVec.zeroExtend 32)) =
      pack4 b0 b1 b2 0 := by
  unfold pack4
  have h0 : (0 : UInt8).toBitVec.zeroExtend 32 <<< 24 = 0#32 := by decide
  rw [h0, BitVec.or_zero, BitVec.or_comm (b0.toBitVec.zeroExtend 32), BitVec.or_assoc,
      BitVec.or_comm (b0.toBitVec.zeroExtend 32)]

theorem pack4_r2_or_eq (b0 b1 : UInt8) :
    ((b1.toBitVec.zeroExtend 32 <<< 8) ||| (0#32 ||| b0.toBitVec.zeroExtend 32)) =
      pack4 b0 b1 0 0 := by
  have h0 : (0 : UInt8).toBitVec.zeroExtend 32 <<< 16 = 0#32 := by decide
  rw [← pack4_zero_or_eq b0 b1 0, h0]

theorem pack4_r1_or_eq (b0 : UInt8) :
    (0#32 ||| (0#32 ||| b0.toBitVec.zeroExtend 32)) = pack4 b0 0 0 0 := by
  have h1 : (0 : UInt8).toBitVec.zeroExtend 32 <<< 8 = 0#32 := by decide
  have h2 : (0 : UInt8).toBitVec.zeroExtend 32 <<< 16 = 0#32 := by decide
  rw [← pack4_zero_or_eq b0 0 0, h1, h2]

private theorem wordBytes_zext_eq (w : Nat → BitVec 32) (n : Nat) :
    (wordBytes w n).toBitVec.zeroExtend 32 =
      (w (n / 4)).ushiftRight (8 * (n % 4)) &&& 0xff#32 := by
  have h := wordBytes_shr_and w (n / 4)
  have hEq : wordBytes w n = wordBytes w (4 * (n / 4) + n % 4) :=
    congrArg (wordBytes w) (Nat.div_add_mod n 4).symm
  have hZ0 : ∀ x : BitVec 32, x.ushiftRight 0 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    change (x >>> 0).getLsbD i = x.getLsbD i
    rw [BitVec.getLsbD_ushiftRight, Nat.zero_add]
  match hm : n % 4 with
  | 0 => rw [hm] at hEq; rw [hEq, h.1, show 8 * 0 = 0 from rfl, hZ0]
  | 1 => rw [hm] at hEq; rw [hEq, h.2.1]
  | 2 => rw [hm] at hEq; rw [hEq, h.2.2.1]
  | 3 =>
    rw [hm] at hEq; rw [hEq, h.2.2.2, show 8 * 3 = 24 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, show (0xff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) from rfl,
        bv32_mask_getLsbD hj]
    by_cases h8 : j < 8
    · simp only [h8, decide_true, Bool.and_true]
    · simp only [h8, decide_false, Bool.and_false]
      change ((w (n / 4)) >>> 24).getLsbD j = false
      rw [BitVec.getLsbD_ushiftRight]
      exact bv32_getLsbD_ge32 _ (Nat.add_le_add_left (Nat.le_of_not_lt h8) 24)
  | k + 4 =>
    have h4 := Nat.mod_lt n (by decide : 0 < 4)
    rw [hm] at h4
    exact absurd h4 (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem wordBytes_getLsbD (w : Nat → BitVec 32) (n j : Nat) (hj : j < 8) :
    (wordBytes w n).toBitVec.getLsbD j = (w (n / 4)).getLsbD (8 * (n % 4) + j) := by
  have h := congrArg (fun x : BitVec 32 => x.getLsbD j) (wordBytes_zext_eq w n)
  have hff : (0xff#32 : BitVec 32).getLsbD j = true := by
    rw [show (0xff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) from rfl,
        bv32_mask_getLsbD (Nat.lt_trans hj (by decide)), decide_eq_true hj]
  rw [u8_zext32_getLsbD, BitVec.getLsbD_and, hff, Bool.and_true] at h
  simp only [hj, decide_true, Bool.true_and] at h
  rw [h]; exact BitVec.getLsbD_ushiftRight _ _ _

theorem pack4_wordBytes_eq (w : Nat → BitVec 32) (k : Nat) :
    pack4 (wordBytes w (4 * k)) (wordBytes w (4 * k + 1))
      (wordBytes w (4 * k + 2)) (wordBytes w (4 * k + 3)) = w k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  refine lt32_quad hi (fun h8 => ?_) (fun h8 h16 => ?_) (fun h16 h24 => ?_) (fun h24 h32 => ?_)
  · rw [pack4_getLsbD_0 _ _ _ _ h8, wordBytes_getLsbD _ _ _ h8,
        Nat.mul_div_right k (by decide), Nat.mul_mod_right, Nat.mul_zero, Nat.zero_add]
  · rw [pack4_getLsbD_1 _ _ _ _ h8 h16, wordBytes_getLsbD _ _ _ (nat_sub_lt8 h8 h16),
        nat_mul4_add_div4 k 1 (by decide), nat_mul4_add_mod4 k 1 (by decide),
        Nat.mul_one, Nat.add_sub_of_le h8]
  · rw [pack4_getLsbD_2 _ _ _ _ h16 h24, wordBytes_getLsbD _ _ _ (nat_sub_lt8 h16 h24),
        nat_mul4_add_div4 k 2 (by decide), nat_mul4_add_mod4 k 2 (by decide),
        Nat.add_sub_of_le h16]
  · rw [pack4_getLsbD_3 _ _ _ _ h24 h32, wordBytes_getLsbD _ _ _ (nat_sub_lt8 h24 h32),
        nat_mul4_add_div4 k 3 (by decide), nat_mul4_add_mod4 k 3 (by decide),
        Nat.add_sub_of_le h24]

theorem pack4_ushr24 (b0 b1 b2 b3 : UInt8) :
    (pack4 b0 b1 b2 b3).ushiftRight 24 = b3.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [show ((pack4 b0 b1 b2 b3).ushiftRight 24).getLsbD i =
        (pack4 b0 b1 b2 b3).getLsbD (24 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      u8_zext32_getLsbD]
  by_cases h8 : i < 8
  · rw [pack4_getLsbD_3 b0 b1 b2 b3 (Nat.le_add_right 24 i) (Nat.add_lt_add_left h8 24),
        Nat.add_sub_cancel_left]
    simp only [h8, decide_true, Bool.true_and]
  · simp only [h8, decide_false, Bool.false_and]
    exact bv32_getLsbD_ge32 _ (Nat.add_le_add_left (Nat.le_of_not_lt h8) 24)

theorem pack4_and_m24_of_word (w : BitVec 32) (b3 : UInt8) :
    (pack4 (wordBytes (fun _ => w) 1) (wordBytes (fun _ => w) 2)
      (wordBytes (fun _ => w) 3) b3 &&& 0x00ffffff#32) = w.ushiftRight 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and,
      show (0x00ffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 24 - 1) from rfl,
      bv32_mask_getLsbD hi,
      show (w.ushiftRight 8).getLsbD i = w.getLsbD (8 + i) from BitVec.getLsbD_ushiftRight _ _ _]
  refine lt32_quad hi (fun h8 => ?_) (fun h8 h16 => ?_) (fun h16 h24 => ?_) (fun h24 _ => ?_)
  · simp only [Nat.lt_trans h8 (by decide : 8 < 24), decide_true, Bool.and_true]
    rw [pack4_getLsbD_0 _ _ _ _ h8, wordBytes_getLsbD _ _ _ h8]
  · simp only [Nat.lt_trans h16 (by decide : 16 < 24), decide_true, Bool.and_true]
    rw [pack4_getLsbD_1 _ _ _ _ h8 h16, wordBytes_getLsbD _ _ _ (nat_sub_lt8 h8 h16),
        show 8 * (2 % 4) + (i - 8) = 8 + i from by
          rw [show 8 * (2 % 4) = 8 + 8 from rfl, Nat.add_assoc, Nat.add_sub_of_le h8]]
  · simp only [h24, decide_true, Bool.and_true]
    rw [pack4_getLsbD_2 _ _ _ _ h16 h24, wordBytes_getLsbD _ _ _ (nat_sub_lt8 h16 h24),
        show 8 * (3 % 4) + (i - 16) = 8 + i from by
          rw [show 8 * (3 % 4) = 8 + 16 from rfl, Nat.add_assoc, Nat.add_sub_of_le h16]]
  · simp only [Nat.not_lt.mpr h24, decide_false, Bool.and_false]
    exact (bv32_getLsbD_ge32 w (Nat.add_le_add_left h24 8)).symm

theorem shifted3Words_wordBytes_eq {origW stageW : Nat → BitVec 32}
    (hSh : Shifted3Words origW stageW) :
    ∀ i < 40, wordBytes stageW (3 + i) = wordBytes origW i := by
  intro i hi
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [wordBytes_getLsbD stageW (3 + i) j hj, wordBytes_getLsbD origW i j hj]
  by_cases hi0 : i = 0
  · subst hi0
    have hBit := congrArg (fun x : BitVec 32 => x.getLsbD j) hSh.1
    have hff : (0xff#32 : BitVec 32).getLsbD j = true := by
      rw [show (0xff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) from rfl,
          bv32_mask_getLsbD (Nat.lt_trans hj (by decide)), decide_eq_true hj]
    rw [show ((stageW 0).ushiftRight 24).getLsbD j = (stageW 0).getLsbD (24 + j) from
          BitVec.getLsbD_ushiftRight _ _ _,
        BitVec.getLsbD_and, hff, Bool.and_true] at hBit
    rw [show (3 + 0) / 4 = 0 from rfl, show (3 + 0) % 4 = 3 from rfl,
        show 0 % 4 = 0 from rfl, Nat.mul_zero, Nat.zero_add]
    exact hBit
  · have hqr : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
    have hq10 : i / 4 < 10 := Nat.div_lt_of_lt_mul hi
    cases hr : i % 4 with
    | zero =>
      rw [hr, Nat.add_zero] at hqr
      have hqPos : 0 < i / 4 := by
        cases hq : i / 4 with
        | zero => rw [hq, Nat.mul_zero] at hqr; exact absurd hqr.symm hi0
        | succ _ => exact Nat.succ_pos _
      let q' := i / 4 - 1
      have hqEq : q' + 1 = i / 4 := Nat.sub_add_cancel hqPos
      have hq'9 : q' < 9 := by
        have h : q' + 1 < 9 + 1 := by rw [hqEq]; exact hq10
        exact Nat.lt_of_succ_lt_succ h
      have h3i : 3 + i = 4 * (i / 4) + 3 := by
        calc 3 + i = 3 + 4 * (i / 4) := by rw [hqr]
          _ = 4 * (i / 4) + 3 := Nat.add_comm _ _
      rw [h3i, nat_mul4_add_div4 _ 3 (by decide), nat_mul4_add_mod4 _ 3 (by decide),
          ← hqEq, hSh.2.1 q' hq'9, BitVec.getLsbD_or,
          show ((origW q').ushiftRight 8).getLsbD _ = (origW q').getLsbD (8 + _) from
            BitVec.getLsbD_ushiftRight _ _ _,
          BitVec.getLsbD_shiftLeft,
          bv32_getLsbD_ge32 _ (show 32 ≤ 8 + (24 + j) from by
            rw [← Nat.add_assoc]; exact Nat.le_add_right 32 j)]
      simp only [Nat.add_lt_add_left hj 24, Nat.not_lt.mpr (Nat.le_add_right 24 j),
        Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_false, Bool.true_and,
        Bool.false_or, Nat.mul_zero, Nat.zero_add]
    | succ r' =>
      have hr'3 : r' < 3 := by
        have h4 := Nat.mod_lt i (by decide : 0 < 4)
        rw [hr] at h4; exact Nat.lt_of_succ_lt_succ h4
      have h3i : 3 + i = 4 * (i / 4 + 1) + r' := by
        calc 3 + i = 3 + (4 * (i / 4) + (r' + 1)) := by rw [← hr, hqr]
          _ = 4 * (i / 4) + (3 + 1) + r' := by ac_rfl
          _ = 4 * (i / 4 + 1) + r' := by rw [Nat.mul_succ]
      have hB24 : 8 * r' + j < 24 := by
        have h1 : 8 * r' ≤ 16 := Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ hr'3)
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (8 * r')) (Nat.add_le_add_right h1 8)
      have hIdx : 8 + (8 * r' + j) = 8 * (r' + 1) + j := by
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm 8]
      rw [h3i, nat_mul4_add_div4 _ r' (Nat.lt_trans hr'3 (by decide)),
          nat_mul4_add_mod4 _ r' (Nat.lt_trans hr'3 (by decide))]
      by_cases hq9 : i / 4 < 9
      · rw [hSh.2.1 (i / 4) hq9, BitVec.getLsbD_or,
            show ((origW (i / 4)).ushiftRight 8).getLsbD _ = (origW (i / 4)).getLsbD (8 + _) from
              BitVec.getLsbD_ushiftRight _ _ _,
            BitVec.getLsbD_shiftLeft, hIdx]
        simp only [hB24, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      · have hq9Eq : i / 4 = 9 :=
          Nat.le_antisymm (Nat.le_of_lt_succ hq10) (Nat.le_of_not_lt hq9)
        rw [hq9Eq]
        have hBit := congrArg (fun x : BitVec 32 => x.getLsbD (8 * r' + j)) hSh.2.2
        have hm24 : (0x00ffffff#32 : BitVec 32).getLsbD (8 * r' + j) = true := by
          rw [show (0x00ffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 24 - 1) from rfl,
              bv32_mask_getLsbD (Nat.lt_trans hB24 (by decide)), decide_eq_true hB24]
        rw [BitVec.getLsbD_and, hm24, Bool.and_true] at hBit
        rw [hBit, show ((origW 9).ushiftRight 8).getLsbD _ = (origW 9).getLsbD (8 + _) from
          BitVec.getLsbD_ushiftRight _ _ _, hIdx]

/-! ## 2. `McSnap` Full Caller/Temp Snapshot Runner -/

structure McSnap where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  t2 : BitVec 32
  t3 : BitVec 32
  t4 : BitVec 32
  t5 : BitVec 32
  t6 : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  cal : CalleeRegs

@[expose] def mcSnapOf (cs : CryptoSymStateV2) : McSnap :=
  { a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval, a2 := (cs.regs.get .a2).eval,
    a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval, a5 := (cs.regs.get .a5).eval,
    a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval, t0 := (cs.regs.get .t0).eval,
    t1 := (cs.regs.get .t1).eval, t2 := (cs.regs.get .t2).eval, t3 := (cs.regs.get .t3).eval,
    t4 := (cs.regs.get .t4).eval, t5 := (cs.regs.get .t5).eval, t6 := (cs.regs.get .t6).eval,
    ra := (cs.regs.get .ra).eval, sp := (cs.regs.get .sp).eval, cal := getCalleeRegs cs.regs }

@[expose] def rfMcSnap (rf : RegFile 32) : McSnap :=
  { a0 := rf.X10, a1 := rf.X11, a2 := rf.X12, a3 := rf.X13, a4 := rf.X14, a5 := rf.X15,
    a6 := rf.X16, a7 := rf.X17, t0 := rf.X5, t1 := rf.X6, t2 := rf.X7, t3 := rf.X28,
    t4 := rf.X29, t5 := rf.X30, t6 := rf.X31, ra := rf.X1, sp := rf.X2, cal := rfCalleeRegs rf }

private theorem mcSnap_eq_of_agrees {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    {exp : McSnap} (hR : cr.agrees m rf) (hEq : mcSnapOf ⟨0#32, cr, m⟩ = exp) :
    rfMcSnap rf = exp := by
  cases exp; unfold rfMcSnap
  have hC := calleeRegs_rf_eq hR (congrArg McSnap.cal hEq)
  have h0 := (hR .a0).1.trans (congrArg McSnap.a0 hEq)
  have h1 := (hR .a1).1.trans (congrArg McSnap.a1 hEq)
  have h2 := (hR .a2).1.trans (congrArg McSnap.a2 hEq)
  have h3 := (hR .a3).1.trans (congrArg McSnap.a3 hEq)
  have h4 := (hR .a4).1.trans (congrArg McSnap.a4 hEq)
  have h5 := (hR .a5).1.trans (congrArg McSnap.a5 hEq)
  have h6 := (hR .a6).1.trans (congrArg McSnap.a6 hEq)
  have h7 := (hR .a7).1.trans (congrArg McSnap.a7 hEq)
  have ht0 := (hR .t0).1.trans (congrArg McSnap.t0 hEq)
  have ht1 := (hR .t1).1.trans (congrArg McSnap.t1 hEq)
  have ht2 := (hR .t2).1.trans (congrArg McSnap.t2 hEq)
  have ht3 := (hR .t3).1.trans (congrArg McSnap.t3 hEq)
  have ht4 := (hR .t4).1.trans (congrArg McSnap.t4 hEq)
  have ht5 := (hR .t5).1.trans (congrArg McSnap.t5 hEq)
  have ht6 := (hR .t6).1.trans (congrArg McSnap.t6 hEq)
  have hra := (hR .ra).1.trans (congrArg McSnap.ra hEq)
  have hsp := (hR .sp).1.trans (congrArg McSnap.sp hEq)
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 hra hsp
  change McSnap.mk (rf.get .a0) (rf.get .a1) (rf.get .a2) (rf.get .a3) (rf.get .a4) (rf.get .a5)
    (rf.get .a6) (rf.get .a7) (rf.get .t0) (rf.get .t1) (rf.get .t2) (rf.get .t3) (rf.get .t4)
    (rf.get .t5) (rf.get .t6) (rf.get .ra) (rf.get .sp) (rfCalleeRegs rf) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7, ht0, ht1, ht2, ht3, ht4, ht5, ht6, hra, hsp, hC]

theorem symV2_mc_alu (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {st0 : MmioState 32}
    (pc1 : BitVec 32) (exp : McSnap) (hPc : st0.mach.pc = pc64 pc0)
    (hRun : (cryptoSymTraceV2 tr
      ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
       ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, mcSnapOf cs)) =
      some (pc1, ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ s1.mach.data.dmem = st0.mach.data.dmem ∧
      rfMcSnap s1.mach.data.regs = exp := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
      ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq; simp only [Prod.mk.injEq] at hEq
    rcases cryptoSymTraceV2_sound env tr
      (cs := ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
        ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (st := st0) hChk
      ⟨hPc, mkCryptoRegsV2_agrees _ _ _ (fun _ h => by cases h),
       emptyMemV2_matches st0.mach.data.dmem⟩ hT with ⟨s1, hB, hL, hP, hR, hM⟩
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), emptyMemV2_unmatch (hEq.2.1 ▸ hM),
      mcSnap_eq_of_agrees hR hEq.2.2⟩

theorem symV2_mc_mem (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m0 m1 : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (pc1 : BitVec 32) (exp : McSnap)
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st0.mach.data.regs)
    (hM : m0.Matches frame st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map
        (fun cs => (cs.pc, cs.mem, mcSnapOf cs)) = some (pc1, m1, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ m1.Matches frame s1.mach.data.dmem ∧
      rfMcSnap s1.mach.data.regs = exp := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq; simp only [Prod.mk.injEq] at hEq
    rcases cryptoSymTraceV2_sound env tr (cs := ⟨pc0, cr0, m0⟩) (frame := frame) (st := st0)
      hChk ⟨hPc, hAg, hM⟩ hT with ⟨s1, hB, hL, hP, hR, hMe⟩
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), hEq.2.1 ▸ hMe,
      mcSnap_eq_of_agrees hR hEq.2.2⟩

theorem symV2_alu_snap_pure (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {st0 : MmioState 32}
    (pc1 : BitVec 32) (exp : AluSnap) (hPc : st0.mach.pc = pc64 pc0)
    (hRun : (cryptoSymTraceV2 tr
      ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
       ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, aluSnapOf cs)) =
      some (pc1, ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ s1.mach.data.dmem = st0.mach.data.dmem ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
      ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq; simp only [Prod.mk.injEq] at hEq
    rcases cryptoSymTraceV2_sound env tr
      (cs := ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
        ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (st := st0) hChk
      ⟨hPc, mkCryptoRegsV2_agrees _ _ _ (fun _ h => by cases h),
       emptyMemV2_matches st0.mach.data.dmem⟩ hT with ⟨s1, hB, hL, hP, hR, hM⟩
    have hE := hEq.2.2
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), emptyMemV2_unmatch (hEq.2.1 ▸ hM),
      (hR .a0).1.trans (congrArg AluSnap.a0 hE), (hR .a1).1.trans (congrArg AluSnap.a1 hE),
      (hR .a2).1.trans (congrArg AluSnap.a2 hE), (hR .a3).1.trans (congrArg AluSnap.a3 hE),
      (hR .a4).1.trans (congrArg AluSnap.a4 hE), (hR .a5).1.trans (congrArg AluSnap.a5 hE),
      (hR .a6).1.trans (congrArg AluSnap.a6 hE), (hR .a7).1.trans (congrArg AluSnap.a7 hE),
      (hR .t6).1.trans (congrArg AluSnap.t6 hE), (hR .ra).1.trans (congrArg AluSnap.ra hE),
      (hR .sp).1.trans (congrArg AluSnap.sp hE), calleeRegs_rf_eq hR (congrArg AluSnap.cal hE)⟩

theorem symV2_mk1_snap_pure (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {r0 r1 : CryptoRegionV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (pc1 : BitVec 32) (exp : AluSnap)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨r0, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hV : r0.Valid) (hM : st0.mach.data.dmem =⋆ r0.asSep ⋆ frame)
    (hRun : (cryptoSymTraceV2 tr
      ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, aluSnapOf cs)) =
      some (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ (s1.mach.data.dmem =⋆ r1.asSep ⋆ frame) ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq; simp only [Prod.mk.injEq] at hEq
    rcases cryptoSymTraceV2_sound env tr
      (cs := ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (frame := frame) (st := st0) hChk
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩ hT with ⟨s1, hB, hL, hP, hR, hMe⟩
    have hE := hEq.2.2
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1),
      (cryptoMemV2_mk1_unmatch (hEq.2.1 ▸ hMe)).2,
      (hR .a0).1.trans (congrArg AluSnap.a0 hE), (hR .a1).1.trans (congrArg AluSnap.a1 hE),
      (hR .a2).1.trans (congrArg AluSnap.a2 hE), (hR .a3).1.trans (congrArg AluSnap.a3 hE),
      (hR .a4).1.trans (congrArg AluSnap.a4 hE), (hR .a5).1.trans (congrArg AluSnap.a5 hE),
      (hR .a6).1.trans (congrArg AluSnap.a6 hE), (hR .a7).1.trans (congrArg AluSnap.a7 hE),
      (hR .t6).1.trans (congrArg AluSnap.t6 hE), (hR .ra).1.trans (congrArg AluSnap.ra hE),
      (hR .sp).1.trans (congrArg AluSnap.sp hE), calleeRegs_rf_eq hR (congrArg AluSnap.cal hE)⟩

/-! ## 2b. `Bao1xMmioMemLayout` SRAM-Replacement Bridge -/

private theorem list_at_get?_outside_sram {bs : List UInt8} {base k : BitVec 32}
    (hSr : InSramSpan base bs.length)
    (hOut : k.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ k.toNat) :
    (bs.At base)[k]? = none := by
  have hNW := inSramSpan_noWrap hSr
  rw [get?_At bs base k
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left bs.length base.toNat) hNW))]
  apply List.getElem?_eq_none
  apply Nat.le_of_not_lt
  intro hlt
  have hEq : base + BitVec.ofNat 32 (k - base).toNat = k := by
    rw [show BitVec.ofNat 32 (k - base).toNat = k - base from
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt),
      BitVec.add_comm, BitVec.sub_add_cancel]
  have hTo := congrArg BitVec.toNat hEq
  rw [bv32_add_ofNat_toNat_vr (Nat.lt_trans (Nat.add_lt_add_left hlt base.toNat) hNW)] at hTo
  rcases hOut with hLo | hHi
  · exact Nat.not_lt.mpr (Nat.le_trans hSr.1 (hTo ▸ Nat.le_add_right base.toNat _)) hLo
  · exact Nat.not_le.mpr
      (Nat.lt_of_lt_of_le (hTo ▸ Nat.add_lt_add_left hlt base.toNat) hSr.2) hHi

private theorem sram_disj_m0_m1_mc {a : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ a.toNat) (hHi : a.toNat < SRAM_TOP.toNat)
    (hAp : boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) : False := by
  have hTop4 : a.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm 16 (2 ^ 28) ▸ a.isLt))]
    change a.toNat / 2 ^ 28 = 6
    have hGe : 6 ≤ a.toNat / 2 ^ 28 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 28)).mpr
        (Nat.le_trans (by decide : 6 * 2 ^ 28 ≤ SRAM_BASE.toNat) hLo)
    have hLt : a.toNat / 2 ^ 28 < 7 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 28)).mpr
        (Nat.lt_of_lt_of_le hHi (by decide : SRAM_TOP.toNat ≤ 7 * 2 ^ 28))
    exact Nat.le_antisymm (Nat.le_of_lt_succ hLt) hGe
  unfold boot0Aperture at hAp
  rw [hTop4] at hAp
  rcases hAp with h | h <;> cases h

private theorem bao1xMmioMemLayout_of_eq_outside_sram {m0 m1 : Mem 32}
    (hLay : Bao1xMmioMemLayout m0)
    (hOut : ∀ k : BitVec 32, (k.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ k.toNat) →
      m1.get? k = m0.get? k) : Bao1xMmioMemLayout m1 := by
  have hRom : ∀ (off w : Nat), off + w ≤ bao1xBoot0Size →
      Mem.loadInt m1 (BOOT0_START + BitVec.ofNat 32 off) w =
      Mem.loadInt m0 (BOOT0_START + BitVec.ofNat 32 off) w := by
    intro off w hBnd
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
        LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
    congr 1; congr 1; apply List.map_congr_left; intro j hj
    have hOffJ : off + j < bao1xBoot0Size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hj) off) hBnd
    have hLtSr : BOOT0_START.toNat + (off + j) < SRAM_BASE.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOffJ _) (by decide)
    apply hOut; left
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        bv32_add_ofNat_toNat_vr (Nat.lt_trans hLtSr (by decide))]
    exact hLtSr
  refine ⟨fun a hAp wBytes hw => ?_,
    fun off h => (hRom off 1 h).trans (hLay.2.1 off h),
    fun off h => (hRom off 2 h).trans (hLay.2.2.1 off h),
    fun off h => (hRom off 4 h).trans (hLay.2.2.2 off h)⟩
  have h1 := hLay.1 a hAp 1 (by decide)
  have hGetNone : m0.get? a = none := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h1
    cases hg : m0.get? a with | none => rfl | some _ => rw [hg] at h1; cases h1
  have hNotSram : a.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ a.toNat := by
    by_cases hLo : SRAM_BASE.toNat ≤ a.toNat
    · by_cases hHi : a.toNat < SRAM_TOP.toNat
      · exact False.elim (sram_disj_m0_m1_mc hLo hHi hAp)
      · exact Or.inr (Nat.le_of_not_lt hHi)
    · exact Or.inl (Nat.lt_of_not_ge hLo)
  have hGetNone1 : m1.get? a = none := (hOut a hNotSram).trans hGetNone
  cases wBytes with
  | zero => exact absurd hw (Nat.lt_irrefl 0)
  | succ _ =>
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hGetNone1]; rfl

theorem bao1xMmioMemLayout_of_sram_replace
    {m0 m1 : Mem 32} {spBase dst : BitVec 32} {n : Nat}
    {sp0 sp1 : Nat → BitVec 32} {dst0 dst1 : Nat → UInt8} {rest : Mem 32}
    (hLay : Bao1xMmioMemLayout m0)
    (hSpSr : InSramSpan spBase 16) (hDstSr : InSramSpan dst n)
    (hM0 : m0 =⋆ (CryptoRegionV2.word spBase 4 sp0).asSep ⋆
      (CryptoRegionV2.byte dst n dst0).asSep ⋆ Eq rest)
    (hM1 : m1 =⋆ (CryptoRegionV2.word spBase 4 sp1).asSep ⋆
      (CryptoRegionV2.byte dst n dst1).asSep ⋆ Eq rest) :
    Bao1xMmioMemLayout m1 := by
  rw [LeanQbe.T.sep_iff] at hM0 hM1
  rcases hM0 with ⟨m0L, m0R, hU0, _, hL0, hR0⟩
  rcases hM1 with ⟨m1L, m1R, hU1, _, hL1, hR1⟩
  rw [LeanQbe.T.sep_iff] at hL0 hL1
  rcases hL0 with ⟨mSp0, mDst0, hUL0, _, hSp0, hDst0⟩
  rcases hL1 with ⟨mSp1, mDst1, hUL1, _, hSp1, hDst1⟩
  subst hU0; subst hU1; subst hUL0; subst hUL1; subst hR0; subst hR1
  have hSpLen : ∀ w : Nat → BitVec 32, (CryptoRegionV2.word spBase 4 w).toBytes.length = 16 := by
    intro w; unfold CryptoRegionV2.toBytes; dsimp only
    rw [List.length_flatMap, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, Int.toBytes_length, List.sum_cons, List.sum_nil]; rfl
  have hDstLen : ∀ b : Nat → UInt8, (CryptoRegionV2.byte dst n b).toBytes.length = n := by
    intro b; unfold CryptoRegionV2.toBytes; simp only [List.length_map, List.length_range]
  apply bao1xMmioMemLayout_of_eq_outside_sram hLay
  intro k hOut
  dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.base] at hSp0 hDst0 hSp1 hDst1
  subst hSp0; subst hDst0; subst hSp1; subst hDst1
  have h0s : ((CryptoRegionV2.word spBase 4 sp0).toBytes.At spBase)[k]? = none :=
    list_at_get?_outside_sram (by rw [hSpLen]; exact hSpSr) hOut
  have h1s : ((CryptoRegionV2.word spBase 4 sp1).toBytes.At spBase)[k]? = none :=
    list_at_get?_outside_sram (by rw [hSpLen]; exact hSpSr) hOut
  have h0d : ((CryptoRegionV2.byte dst n dst0).toBytes.At dst)[k]? = none :=
    list_at_get?_outside_sram (by rw [hDstLen]; exact hDstSr) hOut
  have h1d : ((CryptoRegionV2.byte dst n dst1).toBytes.At dst)[k]? = none :=
    list_at_get?_outside_sram (by rw [hDstLen]; exact hDstSr) hOut
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, h0s, h1s, h0d, h1d, Option.none_or]

/-! ## 3. Shared Pure-M2 `memcpy` Loops (`head`, `tail`, `word`, `unaligned`) -/

private abbrev GmTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_gm_hlbu : GmTrace := [(0x60013e88#32, 4, .LBU .a7 ⟨.a5, .int64 0⟩)]
private noncomputable def tr_gm_hdec : GmTrace := [(0x60013e8c#32, 2, .ADDI .a4 .a4 (.int64 (-1)))]
private noncomputable def tr_gm_hsb : GmTrace := [(0x60013e8e#32, 4, .SB .a7 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_gm_hinc : GmTrace := [
  (0x60013e92#32, 2, .ADDI .a3 .a3 (.int64 1)), (0x60013e94#32, 2, .ADDI .a5 .a5 (.int64 1))]

private noncomputable def tr_gm_tlbu : GmTrace := [(0x60013ede#32, 4, .LBU .a4 ⟨.a1, .int64 0⟩)]
private noncomputable def tr_gm_tdec : GmTrace := [(0x60013ee2#32, 2, .ADDI .a2 .a2 (.int64 (-1)))]
private noncomputable def tr_gm_tsb : GmTrace := [(0x60013ee4#32, 4, .SB .a4 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_gm_tinc : GmTrace := [
  (0x60013ee8#32, 2, .ADDI .a3 .a3 (.int64 1)), (0x60013eea#32, 2, .ADDI .a1 .a1 (.int64 1))]

private noncomputable def tr_gm_wlw : GmTrace := [(0x60013eb4#32, 2, .LW .a5 ⟨.a2, .int64 0⟩)]
private noncomputable def tr_gm_wsw : GmTrace := [(0x60013eb6#32, 4, .SW .a5 ⟨.t6, .int64 0⟩)]
private noncomputable def tr_gm_winc : GmTrace := [
  (0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))]

private noncomputable def tr_gm_ulw : GmTrace := [(0x60013f2e#32, 4, .LW .t0 ⟨.t5, .int64 4⟩)]
private noncomputable def tr_gm_ualu1 : GmTrace := [
  (0x60013f32#32, 4, .ADDI .t2 .t5 (.int64 4)), (0x60013f36#32, 4, .SRL .a1 .t4 .a6),
  (0x60013f3a#32, 4, .ADDI .t1 .t6 (.int64 4)), (0x60013f3e#32, 4, .SLL .a5 .t0 .t3),
  (0x60013f42#32, 2, .OR .a1 .a1 .a5), (0x60013f44#32, 4, .ADDI .a5 .t6 (.int64 8))]
private noncomputable def tr_gm_usw : GmTrace := [(0x60013f48#32, 4, .SW .a1 ⟨.t6, .int64 0⟩)]
private noncomputable def tr_gm_ualu2 : GmTrace := [
  (0x60013f4c#32, 2, .ADD .t6 .x0 .t1), (0x60013f4e#32, 2, .ADD .t5 .x0 .t2),
  (0x60013f50#32, 2, .ADD .t4 .x0 .t0)]

private theorem chk_gm_lp1 :
    boot0CheckTrace tr_gm_hlbu ∧ boot0CheckTrace tr_gm_hdec ∧ boot0CheckTrace tr_gm_hsb ∧
    boot0CheckTrace tr_gm_hinc ∧ boot0CheckTrace tr_gm_tlbu ∧ boot0CheckTrace tr_gm_tdec ∧
    boot0CheckTrace tr_gm_tsb ∧ boot0CheckTrace tr_gm_tinc := by decide

private theorem chk_gm_lp2 :
    boot0CheckTrace tr_gm_wlw ∧ boot0CheckTrace tr_gm_wsw ∧ boot0CheckTrace tr_gm_winc ∧
    boot0CheckTrace tr_gm_ulw ∧ boot0CheckTrace tr_gm_ualu1 ∧ boot0CheckTrace tr_gm_usw ∧
    boot0CheckTrace tr_gm_ualu2 ∧
    boot0FetchDecode 0x60013e96#32 = some (2, ⟨.BNE .a4 .x0 (.int64 (-14))⟩) ∧
    boot0FetchDecode 0x60013eec#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-14))⟩) ∧
    boot0FetchDecode 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) ∧
    boot0FetchDecode 0x60013f52#32 = some (4, ⟨.BLTU .a5 .a3 (.int64 (-36))⟩) := by decide

private theorem i64_zero_mc : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl

private theorem withVal1_eq {α : Type} (x : RVal) (f : BitVec 32 → Option α) :
    withVal1 x f = f x.eval := by
  cases x <;> rfl

private theorem sep_swap12 {A B C : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ A ⋆ B ⋆ C) : m =⋆ B ⋆ (A ⋆ C) :=
  (sep_comm_l A B C) ▸ (sep_assoc A B C) ▸ h

private theorem sep_unassoc {A B C : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ A ⋆ B ⋆ C) : m =⋆ A ⋆ (B ⋆ C) :=
  (sep_assoc A B C) ▸ h

private theorem sep_reassoc {A B C : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ A ⋆ (B ⋆ C)) : m =⋆ A ⋆ B ⋆ C :=
  (sep_assoc A B C).symm ▸ h

private theorem mkCryptoRegsV2_get1 (rf : RegFile 32) (r : Reg) (v : RVal) (hNe : r ≠ .x0) :
    (mkCryptoRegsV2 rf [(r, v)]).get r = v := by
  change ((mkCryptoRegsV2 rf []).set r v).get r = v
  rw [CryptoRegsV2.get_set, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hNe⟩)]

private theorem mcSnap_rf {s1 s2 : MmioState 32} (hR : s2.mach.data.regs = s1.mach.data.regs) :
    rfMcSnap s2.mach.data.regs = rfMcSnap s1.mach.data.regs := by rw [hR]

private theorem cal_of_ne {rf1 rf2 : RegFile 32} {rd : Reg}
    (hNe : ∀ r : Reg, r ≠ rd → rf1.get r = rf2.get r)
    (hNotCal : ∀ r ∈ rvCalleeSaved, r ≠ rd) :
    rfCalleeRegs rf1 = rfCalleeRegs rf2 := by
  unfold rfCalleeRegs
  change CalleeRegs.mk (rf1.get .s0) (rf1.get .s1) (rf1.get .s2) (rf1.get .s3)
    (rf1.get .s4) (rf1.get .s5) (rf1.get .s6) (rf1.get .s7)
    (rf1.get .s8) (rf1.get .s9) (rf1.get .s10) (rf1.get .s11) = _
  have hM : ∀ {a : Reg} {l : List Reg}, (∀ r ∈ a :: l, r ≠ rd) →
      rf1.get a = rf2.get a ∧ (∀ r ∈ l, r ≠ rd) :=
    fun hall => ⟨hNe _ (hall _ (List.Mem.head _)), fun r hr => hall r (List.Mem.tail _ hr)⟩
  rcases hM hNotCal with ⟨h0, hNotCal⟩; rcases hM hNotCal with ⟨h1, hNotCal⟩
  rcases hM hNotCal with ⟨h2, hNotCal⟩; rcases hM hNotCal with ⟨h3, hNotCal⟩
  rcases hM hNotCal with ⟨h4, hNotCal⟩; rcases hM hNotCal with ⟨h5, hNotCal⟩
  rcases hM hNotCal with ⟨h6, hNotCal⟩; rcases hM hNotCal with ⟨h7, hNotCal⟩
  rcases hM hNotCal with ⟨h8, hNotCal⟩; rcases hM hNotCal with ⟨h9, hNotCal⟩
  rcases hM hNotCal with ⟨h10, hNotCal⟩; rcases hM hNotCal with ⟨h11, _⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; rfl

private theorem nat_sub_eq_succ {m i : Nat} (hi : i < m) : m - i = m - (i + 1) + 1 := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]

private theorem bv32_bne_zero_of_pos {k : Nat} (hp : 0 < k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]; intro heq
  have h0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mod_eq_of_lt hlt] at h0
  exact Nat.ne_of_gt hp h0

private theorem nat_lt_succ_of_ne {j i : Nat} (hne : j ≠ i) : j < i + 1 ↔ j < i :=
  ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne,
   fun h => Nat.lt_trans h (Nat.lt_succ_self i)⟩

private theorem nat_mul4_add4_le {i n : Nat} (h : i < n) : 4 * i + 4 ≤ 4 * n := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 h

private theorem nat_add_mul4_lt {a i n : Nat} (h : a + 4 * n < 2 ^ 32) (hi : i ≤ n) :
    a + 4 * i < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hi) a) h

private theorem nat_add_mul4_lt_iff {a x y : Nat} : a + 4 * x < a + 4 * y ↔ x < y :=
  ⟨fun h => Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h),
   fun h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) a⟩

/-- Helper: 1-region pure byte load from `r0` (no SRAM or `Bao1xMmioMemLayout` required!). -/
private theorem symV2_load_pure_byte (env : MmioEnv 32) {sz : Nat} {rd breg : Reg}
    {pc base : BitVec 32}
    {n : Nat} {bs : Nat → UInt8} {off : BitVec 32} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hDec : boot0CheckTrace [(pc, sz, .LBU rd ⟨breg, .int64 0⟩)])
    (hNe : breg ≠ .x0) (hRd : rd ≠ .x0)
    (hPc : st.mach.pc = pc64 pc) (hReg : st.mach.data.regs.get breg = base + off)
    (hNW : base.toNat + n ≤ 2 ^ 32) (hBnd : off.toNat < n)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base n bs).asSep ⋆ fr) :
    ∃ s1, Boot0Steps env 1 st s1 ∧ s1.mmioLog = st.mmioLog ∧
      s1.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ s1.mach.data.dmem = st.mach.data.dmem ∧
      s1.mach.data.regs.get rd = (bs off.toNat).toBitVec.zeroExtend 32 ∧
      (∀ r : Reg, r ≠ rd → s1.mach.data.regs.get r = st.mach.data.regs.get r) := by
  rw [LeanQbe.T.sep_iff] at hMem
  rcases hMem with ⟨mR, mF, hEqM, hDisj, hRm, _⟩
  let m0 : CryptoMemV2 := ⟨.byte base n bs, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(breg, .ptr 0 base off)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hNe, hReg, rfl⟩
  have hG : r0.get breg = .ptr 0 base off := mkCryptoRegsV2_get1 _ breg (.ptr 0 base off) hNe
  have hLbu := symV2_lbu0_byte sz rd breg pc base 0 n bs off r0 m0 hG rfl hBnd
  have hRun : cryptoSymTraceV2 [(pc, sz, .LBU rd ⟨breg, .int64 0⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz,
        r0.set rd (.val ((bs off.toNat).toBitVec.zeroExtend 32)), m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hLbu]; rfl
  have hM0 : m0.Matches (Eq mF) st.mach.data.dmem :=
    cryptoMemV2_mk1_matches hNW ((LeanQbe.T.sep_iff ..).mpr ⟨mR, mF, hEqM, hDisj, hRm, rfl⟩)
  rcases cryptoSymTraceV2_sound env [(pc, sz, .LBU rd ⟨breg, .int64 0⟩)]
    (cs := ⟨pc, r0, m0⟩) (frame := Eq mF) (st := st) hDec
    ⟨hPc, hAg, hM0⟩ hRun with ⟨s1, hB1, hL1, hP1, hR1, hM1⟩
  have hM1' := (cryptoMemV2_mk1_unmatch hM1).2
  rw [LeanQbe.T.sep_iff] at hM1'
  rcases hM1' with ⟨mR', mF', hEqM', _, hRm', hFm'⟩
  have hD1 : s1.mach.data.dmem = st.mach.data.dmem := by
    rw [← hEqM', ← hEqM, ← hRm', ← hRm, ← hFm']
  refine ⟨s1, hB1, hL1, hP1, hD1, ?_, ?_⟩
  · have h1 := (hR1 rd).1
    rw [CryptoRegsV2.get_set, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hRd⟩)] at h1; exact h1
  · intro r hne; have h1 := (hR1 r).1; rw [CryptoRegsV2.get_set] at h1
    simp only [hne.symm, false_and, ↓reduceIte] at h1; exact h1.trans (hAg r).1.symm

/-- Helper: 1-region pure word load from `r0` (no SRAM or `Bao1xMmioMemLayout` required!). -/
private theorem symV2_load_pure_word (env : MmioEnv 32) {sz : Nat} {rd breg : Reg} {imm : Int64}
    {pc base : BitVec 32} {nW : Nat} {ws : Nat → BitVec 32} {off : BitVec 32}
    {fr : Mem 32 → Prop} {st : MmioState 32}
    (hDec : boot0CheckTrace [(pc, sz, .LW rd ⟨breg, .int64 imm⟩)]) (hNe : breg ≠ .x0)
    (hRd : rd ≠ .x0) (hPc : st.mach.pc = pc64 pc) (hReg : st.mach.data.regs.get breg = base + off)
    (hV : (CryptoRegionV2.word base nW ws).Valid)
    (hAl : (off + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hBnd : (off + imm.toBitVec.setWidth 32).toNat + 4 ≤ 4 * nW)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word base nW ws).asSep ⋆ fr) :
    ∃ s1, Boot0Steps env 1 st s1 ∧ s1.mmioLog = st.mmioLog ∧
      s1.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ s1.mach.data.dmem = st.mach.data.dmem ∧
      s1.mach.data.regs.get rd = ws ((off + imm.toBitVec.setWidth 32).toNat / 4) ∧
      (∀ r : Reg, r ≠ rd → s1.mach.data.regs.get r = st.mach.data.regs.get r) := by
  rw [LeanQbe.T.sep_iff] at hMem
  rcases hMem with ⟨mR, mF, hEqM, hDisj, hRm, _⟩
  let m0 : CryptoMemV2 := ⟨.word base nW ws, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(breg, .ptr 0 base off)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hNe, hReg, rfl⟩
  have hG : r0.get breg = .ptr 0 base off := mkCryptoRegsV2_get1 _ breg (.ptr 0 base off) hNe
  have hLw : cryptoSymOpV2 sz (.LW rd ⟨breg, .int64 imm⟩) ⟨pc, r0, m0⟩ =
      some ⟨pc + BitVec.ofNat 32 sz,
        r0.set rd (.val (ws ((off + imm.toBitVec.setWidth 32).toNat / 4))), m0⟩ := by
    unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
    have hm : m0.get 0 = some (.word base nW ws) := rfl
    simp only [hG, hm, hAl, beq_self_eq_true, Bool.true_and, Nat.ble_eq.mpr hBnd, ↓reduceIte,
      CryptoRegsV2.withSet_eq]
  have hRun : cryptoSymTraceV2 [(pc, sz, .LW rd ⟨breg, .int64 imm⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz,
        r0.set rd (.val (ws ((off + imm.toBitVec.setWidth 32).toNat / 4))), m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hLw]; rfl
  have hM0 : m0.Matches (Eq mF) st.mach.data.dmem :=
    cryptoMemV2_mk1_matches hV ((LeanQbe.T.sep_iff ..).mpr ⟨mR, mF, hEqM, hDisj, hRm, rfl⟩)
  rcases cryptoSymTraceV2_sound env [(pc, sz, .LW rd ⟨breg, .int64 imm⟩)]
    (cs := ⟨pc, r0, m0⟩) (frame := Eq mF) (st := st) hDec
    ⟨hPc, hAg, hM0⟩ hRun with ⟨s1, hB1, hL1, hP1, hR1, hM1⟩
  have hM1' := (cryptoMemV2_mk1_unmatch hM1).2
  rw [LeanQbe.T.sep_iff] at hM1'
  rcases hM1' with ⟨mR', mF', hEqM', _, hRm', hFm'⟩
  have hD1 : s1.mach.data.dmem = st.mach.data.dmem := by
    rw [← hEqM', ← hEqM, ← hRm', ← hRm, ← hFm']
  refine ⟨s1, hB1, hL1, hP1, hD1, ?_, ?_⟩
  · have h1 := (hR1 rd).1
    rw [CryptoRegsV2.get_set, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hRd⟩)] at h1; exact h1
  · intro r hne; have h1 := (hR1 r).1; rw [CryptoRegsV2.get_set] at h1
    simp only [hne.symm, false_and, ↓reduceIte] at h1; exact h1.trans (hAg r).1.symm

/-- Helper: 1-region pure byte store (`SB rs2, 0(breg)`). -/
private theorem symV2_store_pure_byte (env : MmioEnv 32) {sz : Nat} {rs2 breg : Reg}
    {pc base v : BitVec 32} {n : Nat} {bs : Nat → UInt8} {off : BitVec 32}
    {fr : Mem 32 → Prop} {st : MmioState 32}
    (hDec : boot0CheckTrace [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]) (hNe : breg ≠ .x0)
    (hPc : st.mach.pc = pc64 pc) (hReg : st.mach.data.regs.get breg = base + off)
    (hVal : st.mach.data.regs.get rs2 = v) (hNW : base.toNat + n ≤ 2 ^ 32) (hBnd : off.toNat < n)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base n bs).asSep ⋆ fr) :
    ∃ s1, Boot0Steps env 1 st s1 ∧ s1.mmioLog = st.mmioLog ∧
      s1.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ s1.mach.data.regs = st.mach.data.regs ∧
      (s1.mach.data.dmem =⋆ (CryptoRegionV2.byte base n
        (fun j => if j == off.toNat then UInt8.ofBitVec (v.setWidth 8) else bs j)).asSep ⋆ fr) := by
  let m0 : CryptoMemV2 := ⟨.byte base n bs, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(breg, .ptr 0 base off)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hNe, hReg, rfl⟩
  have hG : r0.get breg = .ptr 0 base off := mkCryptoRegsV2_get1 _ breg (.ptr 0 base off) hNe
  let wB : Nat → UInt8 := fun j =>
    if j == off.toNat then UInt8.ofBitVec ((r0.get rs2).eval.setWidth 8) else bs j
  have hRun : cryptoSymTraceV2 [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.byte base n wB)⟩ := by
    have hm : m0.get 0 = some (.byte base n bs) := rfl
    have hOp : cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨pc, r0, m0⟩ =
        some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.byte base n wB)⟩ := by
      unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
      simp only [hG, hm, i64_zero_mc, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte,
        withVal1_eq, CryptoMemV2.withSet_eq, wB]
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches hNW hMem
  rcases cryptoSymTraceV2_sound env [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]
    (cs := ⟨pc, r0, m0⟩) (frame := fr) (st := st) hDec
    ⟨hPc, hAg, hM0⟩ hRun with ⟨s1, hB1, hL1, hP1, hR1, hM1⟩
  have hEv : (r0.get rs2).eval = v := ((hAg rs2).1).symm.trans hVal
  have hRfEq : s1.mach.data.regs = st.mach.data.regs := by
    apply RegFile.ext; intro r; exact (hR1 r).1.trans (hAg r).1.symm
  refine ⟨s1, hB1, hL1, hP1, hRfEq, ?_⟩
  have hU := (cryptoMemV2_mk1_unmatch hM1).2; dsimp only [wB] at hU; rw [hEv] at hU; exact hU

/-- Helper: 1-region SRAM byte store (`SB rs2, 0(breg)`), retained for `SegA3a`. -/
theorem symV2_store_sram_byte (env : MmioEnv 32) {sz : Nat} {rs2 breg : Reg}
    {pc base v : BitVec 32} {n : Nat} {bs : Nat → UInt8} {off : BitVec 32}
    {fr : Mem 32 → Prop} {st : MmioState 32}
    (hDec : boot0CheckTrace [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]) (hNe : breg ≠ .x0)
    (hPc : st.mach.pc = pc64 pc) (hReg : st.mach.data.regs.get breg = base + off)
    (hVal : st.mach.data.regs.get rs2 = v) (hSr : InSramSpan base n) (hBnd : off.toNat < n)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base n bs).asSep ⋆ fr) :
    ∃ s1, Boot0Steps env 1 st s1 ∧ s1.mmioLog = st.mmioLog ∧
      s1.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ s1.mach.data.regs = st.mach.data.regs ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      (s1.mach.data.dmem =⋆ (CryptoRegionV2.byte base n
        (fun j => if j == off.toNat then UInt8.ofBitVec (v.setWidth 8) else bs j)).asSep ⋆ fr) := by
  let m0 : CryptoMemV2 := ⟨.byte base n bs, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(breg, .ptr 0 base off)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hNe, hReg, rfl⟩
  have hG : r0.get breg = .ptr 0 base off := mkCryptoRegsV2_get1 _ breg (.ptr 0 base off) hNe
  let wB : Nat → UInt8 := fun j =>
    if j == off.toNat then UInt8.ofBitVec ((r0.get rs2).eval.setWidth 8) else bs j
  have hRun : cryptoSymTraceV2W (fun t => t == 0) [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.byte base n wB)⟩ := by
    have hm : m0.get 0 = some (.byte base n bs) := rfl
    have hOp : cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨pc, r0, m0⟩ =
        some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.byte base n wB)⟩ := by
      unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
      simp only [hG, hm, i64_zero_mc, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte,
        withVal1_eq, CryptoMemV2.withSet_eq, wB]
    change (if (pc == pc) &&
      (match r0.get breg with | .ptr t _ _ => t == 0 | .val _ => false) then
      match cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨pc, r0, m0⟩ with
      | some cs' => some cs' | none => none else none) = _
    simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, hG, hOp]
  have hNW : base.toNat + n ≤ 2 ^ 32 := Nat.le_of_lt (inSramSpan_noWrap hSr)
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches hNW hMem
  have hSr0 : m0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
  rcases cryptoSymTraceV2W_sound env (fun t => t == 0) [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)]
    (cs := ⟨pc, r0, m0⟩) (frame := fr) (st := st) hDec
    ⟨hPc, hAg, hM0⟩ hSr0 hLay hRun with ⟨s1, hB1, hL1, ⟨hP1, hR1, hM1⟩, _, hLy1, _⟩
  have hEv : (r0.get rs2).eval = v := ((hAg rs2).1).symm.trans hVal
  have hRfEq : s1.mach.data.regs = st.mach.data.regs := by
    apply RegFile.ext; intro r; exact (hR1 r).1.trans (hAg r).1.symm
  refine ⟨s1, hB1, hL1, hP1, hRfEq, hLy1, ?_⟩
  have hU := (cryptoMemV2_mk1_unmatch hM1).2; dsimp only [wB] at hU; rw [hEv] at hU; exact hU

/-- Helper: 1-region pure word store (`SW rs2, 0(breg)`). -/
theorem symV2_store_pure_word (env : MmioEnv 32) {sz : Nat} {rs2 breg : Reg}
    {pc base v : BitVec 32} {nW : Nat} {ws : Nat → BitVec 32} {off : BitVec 32}
    {fr : Mem 32 → Prop} {st : MmioState 32}
    (hDec : boot0CheckTrace [(pc, sz, .SW rs2 ⟨breg, .int64 0⟩)]) (hNe : breg ≠ .x0)
    (hPc : st.mach.pc = pc64 pc) (hReg : st.mach.data.regs.get breg = base + off)
    (hVal : st.mach.data.regs.get rs2 = v) (hBaseAl : base.toNat % 4 = 0)
    (hNW : base.toNat + 4 * nW ≤ 2 ^ 32) (hAl : off.toNat % 4 = 0) (hBnd : off.toNat + 4 ≤ 4 * nW)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word base nW ws).asSep ⋆ fr) :
    ∃ s1, Boot0Steps env 1 st s1 ∧ s1.mmioLog = st.mmioLog ∧
      s1.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ s1.mach.data.regs = st.mach.data.regs ∧
      (s1.mach.data.dmem =⋆ (CryptoRegionV2.word base nW
        (fun j => if j == off.toNat / 4 then v else ws j)).asSep ⋆ fr) := by
  let m0 : CryptoMemV2 := ⟨.word base nW ws, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(breg, .ptr 0 base off)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hNe, hReg, rfl⟩
  have hG : r0.get breg = .ptr 0 base off := mkCryptoRegsV2_get1 _ breg (.ptr 0 base off) hNe
  let wW : Nat → BitVec 32 := fun j => if j == off.toNat / 4 then (r0.get rs2).eval else ws j
  have hRun : cryptoSymTraceV2 [(pc, sz, .SW rs2 ⟨breg, .int64 0⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.word base nW wW)⟩ := by
    have hm : m0.get 0 = some (.word base nW ws) := rfl
    have hOp : cryptoSymOpV2 sz (.SW rs2 ⟨breg, .int64 0⟩) ⟨pc, r0, m0⟩ =
        some ⟨pc + BitVec.ofNat 32 sz, r0, m0.set 0 (.word base nW wW)⟩ := by
      unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
      simp only [hG, hm, i64_zero_mc, BitVec.add_zero, hAl, beq_self_eq_true, Bool.true_and,
        Nat.ble_eq.mpr hBnd, ↓reduceIte, withVal1_eq, CryptoMemV2.withSet_eq, wW]
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches ⟨hBaseAl, hNW⟩ hMem
  rcases cryptoSymTraceV2_sound env [(pc, sz, .SW rs2 ⟨breg, .int64 0⟩)]
    (cs := ⟨pc, r0, m0⟩) (frame := fr) (st := st) hDec
    ⟨hPc, hAg, hM0⟩ hRun with ⟨s1, hB1, hL1, hP1, hR1, hM1⟩
  have hEv : (r0.get rs2).eval = v := ((hAg rs2).1).symm.trans hVal
  have hRfEq : s1.mach.data.regs = st.mach.data.regs := by
    apply RegFile.ext; intro r; exact (hR1 r).1.trans (hAg r).1.symm
  refine ⟨s1, hB1, hL1, hP1, hRfEq, ?_⟩
  have hU := (cryptoMemV2_mk1_unmatch hM1).2; dsimp only [wW] at hU; rw [hEv] at hU; exact hU

/-- Loop 1: `memcpy` head byte-copy loop (`0x6001_3e88..0x6001_3e96`, `m > 0` bytes). -/
theorem gmc_head_loop (env : MmioEnv 32) {dst src : BitVec 32} {m : Nat}
    {dst0 srcB : Nat → UInt8} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hPos : 0 < m) (hDstNW : dst.toNat + m < 2 ^ 32) (hSrcNW : src.toNat + m ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 0x60013e88#32)
    (hA3 : st.mach.data.regs.get .a3 = dst)
    (hA4 : st.mach.data.regs.get .a4 = BitVec.ofNat 32 m)
    (hA5 : st.mach.data.regs.get .a5 = src)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte dst m dst0).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e98#32 ∧
      st'.mach.data.regs.get .a1 = st.mach.data.regs.get .a1 ∧
      st'.mach.data.regs.get .a2 = st.mach.data.regs.get .a2 ∧
      st'.mach.data.regs.get .a6 = st.mach.data.regs.get .a6 ∧
      st'.mach.data.regs.get .t6 = st.mach.data.regs.get .t6 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m srcB).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr) := by
  have hL1 := chk_gm_lp1; have hL2 := chk_gm_lp2; let rf0 := st.mach.data.regs
  have hmLt : m < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left m dst.toNat) hDstNW
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then srcB j else dst0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013e88#32 else 0x60013e98#32) ∧
    s.mach.data.regs.get .a1 = rf0.get .a1 ∧ s.mach.data.regs.get .a2 = rf0.get .a2 ∧
    s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i ∧
    s.mach.data.regs.get .a4 = BitVec.ofNat 32 (m - i) ∧
    s.mach.data.regs.get .a5 = src + BitVec.ofNat 32 i ∧
    s.mach.data.regs.get .a6 = rf0.get .a6 ∧ s.mach.data.regs.get .t6 = rf0.get .t6 ∧
    s.mach.data.regs.get .ra = rf0.get .ra ∧ s.mach.data.regs.get .sp = rf0.get .sp ∧
    rfCalleeRegs s.mach.data.regs = rfCalleeRegs rf0 ∧
    (s.mach.data.dmem =⋆
      (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, h4, h5, h6, ht6, hRa, hSp, hCal, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    have hiNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi hmLt)
    let frS := (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ fr
    rcases symV2_load_pure_byte env (rd := .a7) (breg := .a5) (base := src) (n := m) (bs := srcB)
        (off := BitVec.ofNat 32 i) (fr := frS) hL1.1 (by decide) (by decide) hP h5 hSrcNW
        (by rw [hiNat]; exact hi) (sep_swap12 hM) with ⟨s1, hB1, hL1', hP1, hD1, hA7_1, hNe1⟩
    let rf1 := s1.mach.data.regs
    rcases symV2_mc_alu env tr_gm_hdec hL1.2.1 0x60013e8e#32
        { rfMcSnap rf1 with a4 := rf1.X14 + (-1 : Int64).toBitVec.setWidth 32 } hP1 rfl
      with ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩
    have hA4_2 : s2.mach.data.regs.get .a4 = BitVec.ofNat 32 (m - (i + 1)) := by
      have h := congrArg McSnap.a4 hSn2; dsimp only [rfMcSnap] at h
      change s2.mach.data.regs.get .a4 = rf1.get .a4 + _ at h
      rw [h, hNe1 .a4 (by decide), h4, nat_sub_eq_succ hi]
      exact bv32_add_neg1_succ (m - (i + 1))
    have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i :=
      (congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)
    have hA7_2 : s2.mach.data.regs.get .a7 = (srcB i).toBitVec.zeroExtend 32 :=
      (congrArg McSnap.a7 hSn2).trans (hA7_1.trans (by rw [hiNat]))
    let frD := (CryptoRegionV2.byte src m srcB).asSep ⋆ fr
    rcases symV2_store_pure_byte env (rs2 := .a7) (breg := .a3) (base := dst) (n := m)
        (bs := curB i) (off := BitVec.ofNat 32 i) (fr := frD) hL1.2.2.1 (by decide) hP2 hA3_2
        hA7_2 (Nat.le_of_lt hDstNW) (by rw [hiNat]; exact hi)
        (by rw [hD2, hD1]; exact sep_unassoc hM) with ⟨s3, hB3, hL3', hP3, hR3, hM3⟩
    let rf3 := s3.mach.data.regs
    rcases symV2_mc_alu env tr_gm_hinc hL1.2.2.2.1 0x60013e96#32
        { rfMcSnap rf3 with a3 := rf3.X13 + 1#32, a5 := rf3.X15 + 1#32 } hP3 rfl
      with ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩
    rcases boot0Step_bne env hP4 hL2.2.2.2.2.2.2.2.1 (by decide) with ⟨s5, hS5, hL5, hP5, hR5, hD5⟩
    have hA4_4 : s4.mach.data.regs.get .a4 = BitVec.ofNat 32 (m - (i + 1)) :=
      (congrArg McSnap.a4 hSn4).trans (by dsimp only [rf3]; rw [hR3]; exact hA4_2)
    have hA3_4 : s4.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (i + 1) := by
      have h := congrArg McSnap.a3 hSn4; change s4.mach.data.regs.get .a3 = rf3.get .a3 + 1#32 at h
      rw [h]; dsimp only [rf3]; rw [hR3, hA3_2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA5_4 : s4.mach.data.regs.get .a5 = src + BitVec.ofNat 32 (i + 1) := by
      have h := congrArg McSnap.a5 hSn4; change s4.mach.data.regs.get .a5 = rf3.get .a5 + 1#32 at h
      have h5_2 : s2.mach.data.regs.get .a5 = src + BitVec.ofNat 32 i :=
        (congrArg McSnap.a5 hSn2).trans ((hNe1 .a5 (by decide)).trans h5)
      rw [h]; dsimp only [rf3]; rw [hR3, h5_2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hP5' : s5.mach.pc = pc64 (if i + 1 < m then 0x60013e88#32 else 0x60013e98#32) := by
      rw [hP5, hA4_4, show s4.mach.data.regs.get .x0 = 0#32 from rfl]
      by_cases hlt : i + 1 < m
      · have hNe := bv32_bne_zero_of_pos (Nat.sub_pos_of_lt hlt)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmLt)
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m (curB (i + 1))).asSep ⋆
        (CryptoRegionV2.byte src m srcB).asSep ⋆ fr := by
      rw [hD5, hD4]
      rw [byteRegionV2_congr dst m _ (curB (i + 1)) (fun j _ => by
        rw [hiNat, u8_zext_trunc_id_vr]; dsimp only [curB]
        by_cases hj : j = i
        · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
        · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne hj, ↓reduceIte])] at hM3
      exact sep_reassoc hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5),
      hi, hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))), hP5',
      get_eq_of_rf hR5 ((congrArg McSnap.a1 hSn4).trans
        ((congrArg McSnap.a1 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a1 hSn2).trans ((hNe1 .a1 (by decide)).trans h1)))),
      get_eq_of_rf hR5 ((congrArg McSnap.a2 hSn4).trans
        ((congrArg McSnap.a2 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a2 hSn2).trans ((hNe1 .a2 (by decide)).trans h2)))),
      get_eq_of_rf hR5 hA3_4, get_eq_of_rf hR5 hA4_4, get_eq_of_rf hR5 hA5_4,
      get_eq_of_rf hR5 ((congrArg McSnap.a6 hSn4).trans
        ((congrArg McSnap.a6 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a6 hSn2).trans ((hNe1 .a6 (by decide)).trans h6)))),
      get_eq_of_rf hR5 ((congrArg McSnap.t6 hSn4).trans
        ((congrArg McSnap.t6 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.t6 hSn2).trans ((hNe1 .t6 (by decide)).trans ht6)))),
      get_eq_of_rf hR5 ((congrArg McSnap.ra hSn4).trans
        ((congrArg McSnap.ra (mcSnap_rf hR3)).trans
          ((congrArg McSnap.ra hSn2).trans ((hNe1 .ra (by decide)).trans hRa)))),
      get_eq_of_rf hR5 ((congrArg McSnap.sp hSn4).trans
        ((congrArg McSnap.sp (mcSnap_rf hR3)).trans
          ((congrArg McSnap.sp hSn2).trans ((hNe1 .sp (by decide)).trans hSp)))),
      cal_eq_of_rf hR5 hCal4, hM5⟩
  rcases boot0Loop_iter_vr hStep m 0 st (by rw [Nat.zero_add]; exact Nat.le_refl m)
      ⟨Nat.zero_le m, rfl, by simp only [hPos, ↓reduceIte, hPc], rfl, rfl,
       by rw [hA3]; exact (BitVec.add_zero _).symm, hA4,
       by rw [hA5]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, rfl, rfl, by
         rw [byteRegionV2_congr dst m (curB 0) dst0 (fun j _ => by
           dsimp only [curB]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, h1, h2, _, _, _, h6, ht6, hRa, hSp, hCal, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr dst m (curB m) srcB (fun j hj => by
    dsimp only [curB]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h1, h2, h6, ht6, hRa, hSp, hCal, hME⟩

/-- Loop 2: `memcpy` tail / `< 16` byte-copy loop (`0x6001_3ede..0x6001_3eec`, `m > 0` bytes). -/
theorem gmc_tail_loop (env : MmioEnv 32) {dst src : BitVec 32} {m : Nat}
    {dst0 srcB : Nat → UInt8} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hPos : 0 < m) (hDstNW : dst.toNat + m < 2 ^ 32) (hSrcNW : src.toNat + m ≤ 2 ^ 32)
    (hPc : st.mach.pc = pc64 0x60013ede#32)
    (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 m)
    (hA3 : st.mach.data.regs.get .a3 = dst)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte dst m dst0).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013eee#32 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m srcB).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr) := by
  have hL1 := chk_gm_lp1; have hL2 := chk_gm_lp2; let rf0 := st.mach.data.regs
  have hmLt : m < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left m dst.toNat) hDstNW
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then srcB j else dst0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013ede#32 else 0x60013eee#32) ∧
    s.mach.data.regs.get .a1 = src + BitVec.ofNat 32 i ∧
    s.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - i) ∧
    s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i ∧
    s.mach.data.regs.get .ra = rf0.get .ra ∧ s.mach.data.regs.get .sp = rf0.get .sp ∧
    rfCalleeRegs s.mach.data.regs = rfCalleeRegs rf0 ∧
    (s.mach.data.dmem =⋆
      (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ (CryptoRegionV2.byte src m srcB).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, hRa, hSp, hCal, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    have hiNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi hmLt)
    let frS := (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ fr
    rcases symV2_load_pure_byte env (rd := .a4) (breg := .a1) (base := src) (n := m) (bs := srcB)
        (off := BitVec.ofNat 32 i) (fr := frS) hL1.2.2.2.2.1 (by decide) (by decide) hP h1 hSrcNW
        (by rw [hiNat]; exact hi) (sep_swap12 hM) with ⟨s1, hB1, hL1', hP1, hD1, hA4_1, hNe1⟩
    let rf1 := s1.mach.data.regs
    rcases symV2_mc_alu env tr_gm_tdec hL1.2.2.2.2.2.1 0x60013ee4#32
        { rfMcSnap rf1 with a2 := rf1.X12 + (-1 : Int64).toBitVec.setWidth 32 } hP1 rfl
      with ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩
    have hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - (i + 1)) := by
      have h := congrArg McSnap.a2 hSn2; change s2.mach.data.regs.get .a2 = rf1.get .a2 + _ at h
      rw [h, hNe1 .a2 (by decide), h2, nat_sub_eq_succ hi]
      exact bv32_add_neg1_succ (m - (i + 1))
    have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i :=
      (congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)
    have hA4_2 : s2.mach.data.regs.get .a4 = (srcB i).toBitVec.zeroExtend 32 :=
      (congrArg McSnap.a4 hSn2).trans (hA4_1.trans (by rw [hiNat]))
    let frD := (CryptoRegionV2.byte src m srcB).asSep ⋆ fr
    rcases symV2_store_pure_byte env (rs2 := .a4) (breg := .a3) (base := dst) (n := m)
        (bs := curB i) (off := BitVec.ofNat 32 i) (fr := frD) hL1.2.2.2.2.2.2.1 (by decide) hP2
        hA3_2 hA4_2 (Nat.le_of_lt hDstNW) (by rw [hiNat]; exact hi)
        (by rw [hD2, hD1]; exact sep_unassoc hM) with ⟨s3, hB3, hL3', hP3, hR3, hM3⟩
    let rf3 := s3.mach.data.regs
    rcases symV2_mc_alu env tr_gm_tinc hL1.2.2.2.2.2.2.2 0x60013eec#32
        { rfMcSnap rf3 with a3 := rf3.X13 + 1#32, a1 := rf3.X11 + 1#32 } hP3 rfl
      with ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩
    rcases boot0Step_bne env hP4 hL2.2.2.2.2.2.2.2.2.1 (by decide)
      with ⟨s5, hS5, hL5, hP5, hR5, hD5⟩
    have hA2_4 : s4.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - (i + 1)) :=
      (congrArg McSnap.a2 hSn4).trans (by dsimp only [rf3]; rw [hR3]; exact hA2_2)
    have hA3_4 : s4.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (i + 1) := by
      have h := congrArg McSnap.a3 hSn4; change s4.mach.data.regs.get .a3 = rf3.get .a3 + 1#32 at h
      rw [h]; dsimp only [rf3]; rw [hR3, hA3_2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA1_4 : s4.mach.data.regs.get .a1 = src + BitVec.ofNat 32 (i + 1) := by
      have h := congrArg McSnap.a1 hSn4; change s4.mach.data.regs.get .a1 = rf3.get .a1 + 1#32 at h
      have h1_2 : s2.mach.data.regs.get .a1 = src + BitVec.ofNat 32 i :=
        (congrArg McSnap.a1 hSn2).trans ((hNe1 .a1 (by decide)).trans h1)
      rw [h]; dsimp only [rf3]; rw [hR3, h1_2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hP5' : s5.mach.pc = pc64 (if i + 1 < m then 0x60013ede#32 else 0x60013eee#32) := by
      rw [hP5, hA2_4, show s4.mach.data.regs.get .x0 = 0#32 from rfl]
      by_cases hlt : i + 1 < m
      · have hNe := bv32_bne_zero_of_pos (Nat.sub_pos_of_lt hlt)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmLt)
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m (curB (i + 1))).asSep ⋆
        (CryptoRegionV2.byte src m srcB).asSep ⋆ fr := by
      rw [hD5, hD4]
      rw [byteRegionV2_congr dst m _ (curB (i + 1)) (fun j _ => by
        rw [hiNat, u8_zext_trunc_id_vr]; dsimp only [curB]
        by_cases hj : j = i
        · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
        · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne hj, ↓reduceIte])] at hM3
      exact sep_reassoc hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5),
      hi, hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))), hP5',
      get_eq_of_rf hR5 hA1_4, get_eq_of_rf hR5 hA2_4, get_eq_of_rf hR5 hA3_4,
      get_eq_of_rf hR5 ((congrArg McSnap.ra hSn4).trans
        ((congrArg McSnap.ra (mcSnap_rf hR3)).trans
          ((congrArg McSnap.ra hSn2).trans ((hNe1 .ra (by decide)).trans hRa)))),
      get_eq_of_rf hR5 ((congrArg McSnap.sp hSn4).trans
        ((congrArg McSnap.sp (mcSnap_rf hR3)).trans
          ((congrArg McSnap.sp hSn2).trans ((hNe1 .sp (by decide)).trans hSp)))),
      cal_eq_of_rf hR5 hCal4, hM5⟩
  rcases boot0Loop_iter_vr hStep m 0 st (by rw [Nat.zero_add]; exact Nat.le_refl m)
      ⟨Nat.zero_le m, rfl, by simp only [hPos, ↓reduceIte, hPc],
       by rw [hA1]; exact (BitVec.add_zero _).symm,
       hA2, by rw [hA3]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, by
         rw [byteRegionV2_congr dst m (curB 0) dst0 (fun j _ => by
           dsimp only [curB]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, _, _, _, hRa, hSp, hCal, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr dst m (curB m) srcB (fun j hj => by
    dsimp only [curB]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, hRa, hSp, hCal, hME⟩

/-- Loop 3: `memcpy` aligned word-copy loop (`0x6001_3eb4..0x6001_3ebe`, `nW > 0` words). -/
theorem gmc_word_loop (env : MmioEnv 32) {dst src : BitVec 32} {nW : Nat}
    {dst0 srcW : Nat → BitVec 32} {fr : Mem 32 → Prop} {st : MmioState 32}
    (hPos : 0 < nW) (hDstAl : dst.toNat % 4 = 0) (hDstNW : dst.toNat + 4 * nW < 2 ^ 32)
    (hSrcV : (CryptoRegionV2.word src nW srcW).Valid)
    (hPc : st.mach.pc = pc64 0x60013eb4#32)
    (hA2 : st.mach.data.regs.get .a2 = src)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hT6 : st.mach.data.regs.get .t6 = dst)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word dst nW dst0).asSep ⋆ (CryptoRegionV2.word src nW srcW).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013ec2#32 ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = st.mach.data.regs.get .a4 ∧
      st'.mach.data.regs.get .a7 = st.mach.data.regs.get .a7 ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nW srcW).asSep ⋆
        (CryptoRegionV2.word src nW srcW).asSep ⋆ fr) := by
  have hL2 := chk_gm_lp2; let rf0 := st.mach.data.regs
  have h4nLt : 4 * nW < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ dst.toNat) hDstNW
  let endP := dst + BitVec.ofNat 32 (4 * nW)
  let curW (i : Nat) : Nat → BitVec 32 := fun j => if j < i then srcW j else dst0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ nW ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < nW then 0x60013eb4#32 else 0x60013ec2#32) ∧
    s.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a3 = endP ∧ s.mach.data.regs.get .a4 = rf0.get .a4 ∧
    s.mach.data.regs.get .a7 = rf0.get .a7 ∧
    s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .ra = rf0.get .ra ∧ s.mach.data.regs.get .sp = rf0.get .sp ∧
    rfCalleeRegs s.mach.data.regs = rfCalleeRegs rf0 ∧
    (s.mach.data.dmem =⋆
      (CryptoRegionV2.word dst nW (curW i)).asSep ⋆ (CryptoRegionV2.word src nW srcW).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < nW → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h2, h3, h4, h7, ht6, hRa, hSp, hCal, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    have hiNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide)) h4nLt)
    have hi0 : (BitVec.ofNat 32 (4 * i) + (0 : Int64).toBitVec.setWidth 32).toNat = 4 * i := by
      rw [i64_zero_mc, BitVec.add_zero, hiNat]
    let frS := (CryptoRegionV2.word dst nW (curW i)).asSep ⋆ fr
    rcases symV2_load_pure_word env (rd := .a5) (breg := .a2) (imm := 0) (base := src) (nW := nW)
        (ws := srcW) (off := BitVec.ofNat 32 (4 * i)) (fr := frS) hL2.1 (by decide) (by decide)
        hP h2 hSrcV (by rw [hi0]; exact Nat.mul_mod_right 4 i)
        (by rw [hi0]; exact nat_mul4_add4_le hi)
        (sep_swap12 hM) with ⟨s1, hB1, hL1', hP1, hD1, hA5_1, hNe1⟩
    rw [hi0, Nat.mul_div_right i (by decide)] at hA5_1
    let frD := (CryptoRegionV2.word src nW srcW).asSep ⋆ fr
    rcases symV2_store_pure_word env (rs2 := .a5) (breg := .t6) (base := dst) (nW := nW)
        (ws := curW i) (off := BitVec.ofNat 32 (4 * i)) (fr := frD) hL2.2.1 (by decide) hP1
        ((hNe1 .t6 (by decide)).trans ht6) hA5_1 hDstAl (Nat.le_of_lt hDstNW)
        (by rw [hiNat]; exact Nat.mul_mod_right 4 i) (by rw [hiNat]; exact nat_mul4_add4_le hi)
        (by rw [hD1]; exact sep_unassoc hM) with ⟨s2, hB2, hL2', hP2, hR2, hM2⟩
    let rf2 := s2.mach.data.regs
    rcases symV2_mc_alu env tr_gm_winc hL2.2.2.1 0x60013ebe#32
        { rfMcSnap rf2 with t6 := rf2.X31 + 4#32, a2 := rf2.X12 + 4#32 } hP2 rfl
      with ⟨s3, hB3, hL3', hP3, hD3, hSn3⟩
    rcases boot0Step_bltu env hP3 hL2.2.2.2.2.2.2.2.2.2.1 (by decide)
      with ⟨s4, hS4, hL4', hP4, hR4, hD4⟩
    have hT6_3 : s3.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h := congrArg McSnap.t6 hSn3; change s3.mach.data.regs.get .t6 = rf2.get .t6 + 4#32 at h
      rw [h]; dsimp only [rf2]; rw [hR2, hNe1 .t6 (by decide), ht6, BitVec.add_assoc,
        show BitVec.ofNat 32 (4 * i) + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) by
          rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA2_3 : s3.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h := congrArg McSnap.a2 hSn3; change s3.mach.data.regs.get .a2 = rf2.get .a2 + 4#32 at h
      rw [h]; dsimp only [rf2]; rw [hR2, hNe1 .a2 (by decide), h2, BitVec.add_assoc,
        show BitVec.ofNat 32 (4 * i) + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) by
          rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA3_3 : s3.mach.data.regs.get .a3 = endP :=
      (congrArg McSnap.a3 hSn3).trans (get_eq_of_rf hR2 ((hNe1 .a3 (by decide)).trans h3))
    have hUlt : (s3.mach.data.regs.get .t6).ult (s3.mach.data.regs.get .a3) =
        decide (i + 1 < nW) := by
      rw [hT6_3, hA3_3, BitVec.ult_eq_decide,
          bv32_add_ofNat_toNat_vr (nat_add_mul4_lt hDstNW hi),
          bv32_add_ofNat_toNat_vr hDstNW]
      by_cases hlt : i + 1 < nW
      · rw [decide_eq_true (nat_add_mul4_lt_iff.mpr hlt), decide_eq_true hlt]
      · rw [decide_eq_false (fun h => hlt (nat_add_mul4_lt_iff.mp h)), decide_eq_false hlt]
    have hM4 : s4.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nW (curW (i + 1))).asSep ⋆
        (CryptoRegionV2.word src nW srcW).asSep ⋆ fr := by
      rw [hD4, hD3]
      rw [wordRegionV2_congr dst nW _ (curW (i + 1)) (fun j _ => by
        rw [hiNat, Nat.mul_div_right i (by decide)]; dsimp only [curW]
        by_cases hj : j = i
        · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
        · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne hj, ↓reduceIte])] at hM2
      exact sep_reassoc hM2
    have hCal3 : rfCalleeRegs s3.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn3).trans (cal_eq_of_rf hR2 ((cal_of_ne hNe1 (by decide)).trans hCal))
    refine ⟨_, s4, ((hB1.trans hB2).trans hB3).trans (boot0Steps_one hS4), hi,
      hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL))),
      by rw [hP4, hUlt]; by_cases hlt : i + 1 < nW <;> simp only [hlt, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte] <;> rfl,
      get_eq_of_rf hR4 hA2_3, get_eq_of_rf hR4 hA3_3,
      get_eq_of_rf hR4 ((congrArg McSnap.a4 hSn3).trans
        (get_eq_of_rf hR2 ((hNe1 .a4 (by decide)).trans h4))),
      get_eq_of_rf hR4 ((congrArg McSnap.a7 hSn3).trans
        (get_eq_of_rf hR2 ((hNe1 .a7 (by decide)).trans h7))),
      get_eq_of_rf hR4 hT6_3,
      get_eq_of_rf hR4 ((congrArg McSnap.ra hSn3).trans
        (get_eq_of_rf hR2 ((hNe1 .ra (by decide)).trans hRa))),
      get_eq_of_rf hR4 ((congrArg McSnap.sp hSn3).trans
        (get_eq_of_rf hR2 ((hNe1 .sp (by decide)).trans hSp))),
      cal_eq_of_rf hR4 hCal3, hM4⟩
  rcases boot0Loop_iter_vr hStep nW 0 st (by rw [Nat.zero_add]; exact Nat.le_refl nW)
      ⟨Nat.zero_le nW, rfl, by simp only [hPos, ↓reduceIte, hPc],
       by rw [hA2]; exact (BitVec.add_zero _).symm,
       hA3, rfl, rfl, by rw [hT6]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, by
         rw [wordRegionV2_congr dst nW (curW 0) dst0 (fun j _ => by
           dsimp only [curW]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, _, h3, h4, h7, _, hRa, hSp, hCal, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [wordRegionV2_congr dst nW (curW nW) srcW (fun j hj => by
    dsimp only [curW]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h3, h4, h7, hRa, hSp, hCal, hME⟩

/-- Loop 4: `memcpy` unaligned shift-and-combine loop (`0x6001_3f2e..0x6001_3f52`). -/
theorem gmc_unaligned_wloop (env : MmioEnv 32) {dst srcAl : BitVec 32} {nW : Nat}
    {dst0 srcAlW : Nat → BitVec 32} {fr : Mem 32 → Prop} {st : MmioState 32}
    (shR shL : Nat) (initT4 : BitVec 32)
    (hGe2 : 2 ≤ nW) (hShR : shR < 32) (hShL : shL < 32)
    (hDstAl : dst.toNat % 4 = 0) (hDstNW : dst.toNat + 4 * nW < 2 ^ 32)
    (hSrcV : (CryptoRegionV2.word srcAl (nW - 1) srcAlW).Valid)
    (hPc : st.mach.pc = pc64 0x60013f2e#32)
    (hA3 : st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW))
    (hA6 : st.mach.data.regs.get .a6 = BitVec.ofNat 32 shR)
    (hT3 : st.mach.data.regs.get .t3 = BitVec.ofNat 32 shL)
    (hT4 : st.mach.data.regs.get .t4 = initT4)
    (hT5 : st.mach.data.regs.get .t5 = srcAl + (-4#32))
    (hT6 : st.mach.data.regs.get .t6 = dst)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word dst nW dst0).asSep ⋆
      (CryptoRegionV2.word srcAl (nW - 1) srcAlW).asSep ⋆ fr) :
    let nIter := nW - 1
    let prevW (j : Nat) : BitVec 32 := match j with | 0 => initT4 | k + 1 => srcAlW k
    let outW (j : Nat) : BitVec 32 :=
      if j < nIter then (prevW j).ushiftRight shR ||| (srcAlW j <<< shL) else dst0 j
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f56#32 ∧
      st'.mach.data.regs.get .a2 = st.mach.data.regs.get .a2 ∧
      st'.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .a4 = st.mach.data.regs.get .a4 ∧
      st'.mach.data.regs.get .a6 = BitVec.ofNat 32 shR ∧
      st'.mach.data.regs.get .a7 = st.mach.data.regs.get .a7 ∧
      st'.mach.data.regs.get .t0 = srcAlW (nIter - 1) ∧
      st'.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * nIter) ∧
      st'.mach.data.regs.get .t2 = srcAl + BitVec.ofNat 32 (4 * (nIter - 1)) ∧
      st'.mach.data.regs.get .ra = st.mach.data.regs.get .ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = rfCalleeRegs st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nW outW).asSep ⋆
        (CryptoRegionV2.word srcAl (nW - 1) srcAlW).asSep ⋆ fr) := by
  intro nIter prevW outW
  have hL2 := chk_gm_lp2; let rf0 := st.mach.data.regs
  have h4nLt : 4 * nW < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ dst.toNat) hDstNW
  have hnIterPos : 0 < nIter := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hGe2)
  have hnIterEq : nIter + 1 = nW := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hGe2)
  let endP := dst + BitVec.ofNat 32 (4 * nW)
  let curW (i : Nat) : Nat → BitVec 32 :=
    fun j => if j < i then (prevW j).ushiftRight shR ||| (srcAlW j <<< shL) else dst0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ nIter ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < nIter then 0x60013f2e#32 else 0x60013f56#32) ∧
    s.mach.data.regs.get .a2 = rf0.get .a2 ∧ s.mach.data.regs.get .a3 = endP ∧
    s.mach.data.regs.get .a4 = rf0.get .a4 ∧ s.mach.data.regs.get .a6 = BitVec.ofNat 32 shR ∧
    s.mach.data.regs.get .a7 = rf0.get .a7 ∧ s.mach.data.regs.get .t3 = BitVec.ofNat 32 shL ∧
    s.mach.data.regs.get .t4 = prevW i ∧
    s.mach.data.regs.get .t5 = srcAl + (BitVec.ofNat 32 (4 * i) + (-4#32)) ∧
    s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
    (0 < i → s.mach.data.regs.get .t0 = srcAlW (i - 1) ∧
             s.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * i) ∧
             s.mach.data.regs.get .t2 = srcAl + BitVec.ofNat 32 (4 * (i - 1))) ∧
    s.mach.data.regs.get .ra = rf0.get .ra ∧ s.mach.data.regs.get .sp = rf0.get .sp ∧
    rfCalleeRegs s.mach.data.regs = rfCalleeRegs rf0 ∧
    (s.mach.data.dmem =⋆
      (CryptoRegionV2.word dst nW (curW i)).asSep ⋆
      (CryptoRegionV2.word srcAl nIter srcAlW).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < nIter → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h2, h3, h4, h6, h7, ht3, ht4, ht5, ht6, _, hRa, hSp, hCal, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    have hiNW : i < nW := Nat.lt_of_lt_of_le hi (Nat.sub_le nW 1)
    have hOffEq : (BitVec.ofNat 32 (4 * i) + (-4#32)) + (4 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (4 * i) := by
      rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, BitVec.add_assoc,
          show (-4#32 : BitVec 32) + 4#32 = 0#32 from rfl, BitVec.add_zero]
    have hiNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hiNW (by decide)) h4nLt)
    let frS := (CryptoRegionV2.word dst nW (curW i)).asSep ⋆ fr
    rcases symV2_load_pure_word env (rd := .t0) (breg := .t5) (imm := 4) (base := srcAl)
        (nW := nIter) (ws := srcAlW) (off := BitVec.ofNat 32 (4 * i) + (-4#32)) (fr := frS)
        hL2.2.2.2.1 (by decide) (by decide) hP ht5 hSrcV
        (by rw [hOffEq, hiNat]; exact Nat.mul_mod_right 4 i)
        (by rw [hOffEq, hiNat]; exact nat_mul4_add4_le hi) (sep_swap12 hM)
      with ⟨s1, hB1, hL1', hP1, hD1, hT0_1, hNe1⟩
    rw [hOffEq, hiNat, Nat.mul_div_right i (by decide)] at hT0_1
    let rf1 := s1.mach.data.regs
    rcases symV2_mc_alu env tr_gm_ualu1 hL2.2.2.2.2.1 0x60013f48#32
        { rfMcSnap rf1 with
          t2 := rf1.X30 + 4#32, t1 := rf1.X31 + 4#32,
          a1 := (rf1.X29.ushiftRight (rf1.X16.toNat % 32)) ||| (rf1.X5 <<< (rf1.X28.toNat % 32)),
          a5 := rf1.X31 + 8#32 } hP1 rfl
      with ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩
    have hA1_2 : s2.mach.data.regs.get .a1 =
        (prevW i).ushiftRight shR ||| (srcAlW i <<< shL) := by
      have h := congrArg McSnap.a1 hSn2
      change s2.mach.data.regs.get .a1 =
        (rf1.get .t4).ushiftRight ((rf1.get .a6).toNat % 32) |||
        (rf1.get .t0 <<< ((rf1.get .t3).toNat % 32)) at h
      rw [h, hNe1 .t4 (by decide), ht4, hNe1 .a6 (by decide), h6, hT0_1,
          hNe1 .t3 (by decide), ht3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hShR (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans hShL (by decide)),
          Nat.mod_eq_of_lt hShR, Nat.mod_eq_of_lt hShL]
    have hT6_2 : s2.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) :=
      (congrArg McSnap.t6 hSn2).trans ((hNe1 .t6 (by decide)).trans ht6)
    have hT2_2 : s2.mach.data.regs.get .t2 = srcAl + BitVec.ofNat 32 (4 * i) := by
      have h := congrArg McSnap.t2 hSn2; change s2.mach.data.regs.get .t2 = rf1.get .t5 + 4#32 at h
      rw [h, hNe1 .t5 (by decide), ht5, BitVec.add_assoc, BitVec.add_assoc,
          show (-4#32 : BitVec 32) + 4#32 = 0#32 from rfl, BitVec.add_zero]
    have hT1_2 : s2.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h := congrArg McSnap.t1 hSn2; change s2.mach.data.regs.get .t1 = rf1.get .t6 + 4#32 at h
      rw [h, hNe1 .t6 (by decide), ht6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA5_2 : s2.mach.data.regs.get .a5 = dst + BitVec.ofNat 32 (4 * (i + 2)) := by
      have h := congrArg McSnap.a5 hSn2; change s2.mach.data.regs.get .a5 = rf1.get .t6 + 8#32 at h
      rw [h, hNe1 .t6 (by decide), ht6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 8#32 =
        BitVec.ofNat 32 (4 * (i + 2)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    let frD := (CryptoRegionV2.word srcAl nIter srcAlW).asSep ⋆ fr
    rcases symV2_store_pure_word env (rs2 := .a1) (breg := .t6) (base := dst) (nW := nW)
        (ws := curW i) (off := BitVec.ofNat 32 (4 * i)) (fr := frD) hL2.2.2.2.2.2.1 (by decide)
        hP2 hT6_2 hA1_2 hDstAl (Nat.le_of_lt hDstNW)
        (by rw [hiNat]; exact Nat.mul_mod_right 4 i) (by rw [hiNat]; exact nat_mul4_add4_le hiNW)
        (by rw [hD2, hD1]; exact sep_unassoc hM) with ⟨s3, hB3, hL3', hP3, hR3, hM3⟩
    let rf3 := s3.mach.data.regs
    rcases symV2_mc_alu env tr_gm_ualu2 hL2.2.2.2.2.2.2.1 0x60013f52#32
        { rfMcSnap rf3 with t6 := 0#32 + rf3.X6, t5 := 0#32 + rf3.X7, t4 := 0#32 + rf3.X5 }
        hP3 rfl with ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩
    rcases boot0Step_bltu env hP4 hL2.2.2.2.2.2.2.2.2.2.2 (by decide)
      with ⟨s5, hS5, hL5, hP5, hR5, hD5⟩
    have hA5_4 : s4.mach.data.regs.get .a5 = dst + BitVec.ofNat 32 (4 * (i + 2)) :=
      (congrArg McSnap.a5 hSn4).trans (by dsimp only [rf3]; rw [hR3]; exact hA5_2)
    have hA3_4 : s4.mach.data.regs.get .a3 = endP :=
      (congrArg McSnap.a3 hSn4).trans ((congrArg McSnap.a3 (mcSnap_rf hR3)).trans
        ((congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)))
    have hUlt : (s4.mach.data.regs.get .a5).ult (s4.mach.data.regs.get .a3) =
        decide (i + 1 < nIter) := by
      have hi2Le : i + 2 ≤ nW := hnIterEq ▸ Nat.succ_le_succ hi
      rw [hA5_4, hA3_4, BitVec.ult_eq_decide,
          bv32_add_ofNat_toNat_vr (nat_add_mul4_lt hDstNW hi2Le),
          bv32_add_ofNat_toNat_vr hDstNW]
      by_cases hlt : i + 1 < nIter
      · have h2lt : i + 2 < nW := hnIterEq ▸ Nat.succ_lt_succ hlt
        rw [decide_eq_true (nat_add_mul4_lt_iff.mpr h2lt), decide_eq_true hlt]
      · have hNot : ¬(i + 2 < nW) :=
          fun h => hlt (Nat.lt_of_succ_lt_succ (by rwa [← hnIterEq] at h))
        rw [decide_eq_false (fun h => hNot (nat_add_mul4_lt_iff.mp h)), decide_eq_false hlt]
    have hT5_4 : s4.mach.data.regs.get .t5 = srcAl + (BitVec.ofNat 32 (4 * (i + 1)) + (-4#32)) := by
      have h := congrArg McSnap.t5 hSn4; change s4.mach.data.regs.get .t5 = 0#32 + rf3.get .t2 at h
      rw [h, BitVec.zero_add]; dsimp only [rf3]; rw [hR3, hT2_2]
      exact congrArg (srcAl + ·) (by
        rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
            show BitVec.ofNat 32 (4 * 1) + (-4#32) = 0#32 from rfl, BitVec.add_zero])
    have hT6_4 : s4.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h := congrArg McSnap.t6 hSn4; change s4.mach.data.regs.get .t6 = 0#32 + rf3.get .t1 at h
      rw [h, BitVec.zero_add]; dsimp only [rf3]; rw [hR3]; exact hT1_2
    have hT4_4 : s4.mach.data.regs.get .t4 = prevW (i + 1) := by
      have h := congrArg McSnap.t4 hSn4; change s4.mach.data.regs.get .t4 = 0#32 + rf3.get .t0 at h
      rw [h, BitVec.zero_add]; dsimp only [rf3]; rw [hR3]
      exact (congrArg McSnap.t0 hSn2).trans hT0_1
    have hT0_4 : s4.mach.data.regs.get .t0 = srcAlW i :=
      (congrArg McSnap.t0 hSn4).trans ((congrArg McSnap.t0 (mcSnap_rf hR3)).trans
        ((congrArg McSnap.t0 hSn2).trans hT0_1))
    have hT1_4 : s4.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (i + 1)) :=
      (congrArg McSnap.t1 hSn4).trans (get_eq_of_rf hR3 hT1_2)
    have hT2_4 : s4.mach.data.regs.get .t2 = srcAl + BitVec.ofNat 32 (4 * i) :=
      (congrArg McSnap.t2 hSn4).trans (get_eq_of_rf hR3 hT2_2)
    have hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nW (curW (i + 1))).asSep ⋆
        (CryptoRegionV2.word srcAl nIter srcAlW).asSep ⋆ fr := by
      rw [hD5, hD4]
      rw [wordRegionV2_congr dst nW _ (curW (i + 1)) (fun j _ => by
        rw [hiNat, Nat.mul_div_right i (by decide)]; dsimp only [curW]
        by_cases hj : j = i
        · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
        · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne hj, ↓reduceIte])] at hM3
      exact sep_reassoc hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5), hi,
      hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))),
      by rw [hP5, hUlt]; by_cases hlt : i + 1 < nIter <;> simp only [hlt, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte] <;> rfl,
      get_eq_of_rf hR5 ((congrArg McSnap.a2 hSn4).trans
        ((congrArg McSnap.a2 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a2 hSn2).trans ((hNe1 .a2 (by decide)).trans h2)))),
      get_eq_of_rf hR5 hA3_4,
      get_eq_of_rf hR5 ((congrArg McSnap.a4 hSn4).trans
        ((congrArg McSnap.a4 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a4 hSn2).trans ((hNe1 .a4 (by decide)).trans h4)))),
      get_eq_of_rf hR5 ((congrArg McSnap.a6 hSn4).trans
        ((congrArg McSnap.a6 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a6 hSn2).trans ((hNe1 .a6 (by decide)).trans h6)))),
      get_eq_of_rf hR5 ((congrArg McSnap.a7 hSn4).trans
        ((congrArg McSnap.a7 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.a7 hSn2).trans ((hNe1 .a7 (by decide)).trans h7)))),
      get_eq_of_rf hR5 ((congrArg McSnap.t3 hSn4).trans
        ((congrArg McSnap.t3 (mcSnap_rf hR3)).trans
          ((congrArg McSnap.t3 hSn2).trans ((hNe1 .t3 (by decide)).trans ht3)))),
      get_eq_of_rf hR5 hT4_4, get_eq_of_rf hR5 hT5_4, get_eq_of_rf hR5 hT6_4,
      fun _ => ⟨get_eq_of_rf hR5 hT0_4, get_eq_of_rf hR5 hT1_4, get_eq_of_rf hR5 hT2_4⟩,
      get_eq_of_rf hR5 ((congrArg McSnap.ra hSn4).trans
        ((congrArg McSnap.ra (mcSnap_rf hR3)).trans
          ((congrArg McSnap.ra hSn2).trans ((hNe1 .ra (by decide)).trans hRa)))),
      get_eq_of_rf hR5 ((congrArg McSnap.sp hSn4).trans
        ((congrArg McSnap.sp (mcSnap_rf hR3)).trans
          ((congrArg McSnap.sp hSn2).trans ((hNe1 .sp (by decide)).trans hSp)))),
      cal_eq_of_rf hR5 hCal4, hM5⟩
  rcases boot0Loop_iter_vr hStep nIter 0 st (by rw [Nat.zero_add]; exact Nat.le_refl nIter)
      ⟨Nat.zero_le nIter, rfl, by simp only [hnIterPos, ↓reduceIte, hPc], rfl, hA3, rfl, hA6, rfl,
       hT3, hT4, by rw [hT5, BitVec.zero_add], by rw [hT6]; exact (BitVec.add_zero _).symm,
       fun h => absurd h (Nat.lt_irrefl 0), rfl, rfl, rfl, by
         rw [wordRegionV2_congr dst nW (curW 0) dst0 (fun j _ => by
           dsimp only [curW]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩
    with ⟨k, sEnd, hB, _, hL, hP, h2, h3, h4, h6, h7, _, _, _, _, hT012, hRa, hSp, hCal, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hT012 hME
  rcases hT012 hnIterPos with ⟨hT0E, hT1E, hT2E⟩
  exact ⟨k, sEnd, hB, hL, hP, h2, h3, h4, h6, h7, hT0E, hT1E, hT2E, hRa, hSp, hCal, hME⟩

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
