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

public section

/-! ## 1. Little-Endian `pack4` Shift-and-Combine Identities (`r ∈ {1, 2, 3}`) -/

@[expose] def pack4 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8) |||
  (b2.toBitVec.zeroExtend 32 <<< 16) ||| (b3.toBitVec.zeroExtend 32 <<< 24)

theorem u8_zext_trunc_id_vr (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.zeroExtend 32).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq; change (b.toBitVec.setWidth 32).setWidth 8 = b.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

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
    have hu := u.toNat_lt
    have hPow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hMul := Nat.mul_le_mul_left u.toNat hPow
    exact Nat.mod_eq_of_lt (by omega)
  have hD1 : (bs (4 * k)).toBitVec.zeroExtend 32 &&&
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 8 <;> simp [h]
  have hD2 : ((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) &&&
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 16 <;> simp [h, show ¬(i < 16) → ¬(i < 8) by omega,
      show ¬(i < 16) → ¬(i - 8 < 8) by omega]
  have hD3 : (((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16)) &&&
      ((bs (4 * k + 3)).toBitVec.zeroExtend 32 <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 24 <;> simp [h, show ¬(i < 24) → ¬(i < 8) by omega,
      show ¬(i < 24) → ¬(i - 8 < 8) by omega, show ¬(i < 24) → ¬(i - 16 < 8) by omega]
  have h0 := (bs (4 * k)).toNat_lt; have h1 := (bs (4 * k + 1)).toNat_lt
  have h2 := (bs (4 * k + 2)).toNat_lt; have h3 := (bs (4 * k + 3)).toNat_lt
  have he1 : ((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 := by
    rw [hOr _ _ hD1 (by rw [hz, hsh _ 8 (by decide)]; omega), hz, hsh _ 8 (by decide)]
  have he2 : (((bs (4 * k)).toBitVec.zeroExtend 32 |||
      ((bs (4 * k + 1)).toBitVec.zeroExtend 32 <<< 8)) |||
      ((bs (4 * k + 2)).toBitVec.zeroExtend 32 <<< 16)).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 256 + (bs (4 * k + 2)).toNat * 65536 := by
    rw [hOr _ _ hD2 (by rw [he1, hsh _ 16 (by decide)]; omega), he1, hsh _ 16 (by decide)]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hOr _ _ hD3 (by rw [he2, hsh _ 24 (by decide)]; omega), he2, hsh _ 24 (by decide)]

private theorem pack4_getLsbD (b0 b1 b2 b3 : UInt8) (i : Nat) (hi : i < 32) :
    (pack4 b0 b1 b2 b3).getLsbD i =
      if i < 8 then b0.toBitVec.getLsbD i
      else if i < 16 then b1.toBitVec.getLsbD (i - 8)
      else if i < 24 then b2.toBitVec.getLsbD (i - 16)
      else b3.toBitVec.getLsbD (i - 24) := by
  unfold pack4
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, hi, decide_true,
             Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega]

theorem pack4_shift1 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 8) ||| ((pack4 c0 c1 c2 c3) <<< 24) =
      pack4 a1 a2 a3 c0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 8).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (8 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft, pack4_getLsbD a1 a2 a3 c0 i hi]
  by_cases h8 : i < 8
  · rw [pack4_getLsbD a0 a1 a2 a3 (8 + i) (by omega)]
    simp [h8, show i < 24 by omega, show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega]
  · by_cases h16 : i < 16
    · rw [pack4_getLsbD a0 a1 a2 a3 (8 + i) (by omega)]
      simp [h8, h16, show i < 24 by omega, show ¬(8 + i < 8) by omega,
            show ¬(8 + i < 16) by omega, show 8 + i < 24 by omega, show 8 + i - 16 = i - 8 by omega]
    · by_cases h24 : i < 24
      · rw [pack4_getLsbD a0 a1 a2 a3 (8 + i) (by omega)]
        simp [h8, h16, h24, show ¬(8 + i < 8) by omega, show ¬(8 + i < 16) by omega,
              show ¬(8 + i < 24) by omega, show 8 + i - 24 = i - 16 by omega]
      · have hGe : (pack4 a0 a1 a2 a3).getLsbD (8 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hGe, pack4_getLsbD c0 c1 c2 c3 (i - 24) (by omega)]
        simp [h8, h16, h24, hi, show i - 24 < 8 by omega]

theorem pack4_shift2 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 16) ||| ((pack4 c0 c1 c2 c3) <<< 16) =
      pack4 a2 a3 c0 c1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 16).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (16 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft, pack4_getLsbD a2 a3 c0 c1 i hi]
  by_cases h8 : i < 8
  · rw [pack4_getLsbD a0 a1 a2 a3 (16 + i) (by omega)]
    simp [h8, show i < 16 by omega, show ¬(16 + i < 8) by omega,
          show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega]
  · by_cases h16 : i < 16
    · rw [pack4_getLsbD a0 a1 a2 a3 (16 + i) (by omega)]
      simp [h8, h16, show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega,
            show ¬(16 + i < 24) by omega, show 16 + i - 24 = i - 8 by omega]
    · have hGe : (pack4 a0 a1 a2 a3).getLsbD (16 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hGe, pack4_getLsbD c0 c1 c2 c3 (i - 16) (by omega)]
      by_cases h24 : i < 24
      · simp [h8, h16, h24, hi, show i - 16 < 8 by omega]
      · simp [h8, h16, h24, hi, show ¬(i - 16 < 8) by omega, show i - 16 < 16 by omega,
              show i - 16 - 8 = i - 24 by omega]

theorem pack4_shift3 (a0 a1 a2 a3 c0 c1 c2 c3 : UInt8) :
    ((pack4 a0 a1 a2 a3).ushiftRight 24) ||| ((pack4 c0 c1 c2 c3) <<< 8) =
      pack4 a3 c0 c1 c2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, show ((pack4 a0 a1 a2 a3).ushiftRight 24).getLsbD i =
        (pack4 a0 a1 a2 a3).getLsbD (24 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      BitVec.getLsbD_shiftLeft, pack4_getLsbD a3 c0 c1 c2 i hi]
  by_cases h8 : i < 8
  · rw [pack4_getLsbD a0 a1 a2 a3 (24 + i) (by omega)]
    simp [h8, show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
          show ¬(24 + i < 24) by omega]
  · have hGe : (pack4 a0 a1 a2 a3).getLsbD (24 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hGe, pack4_getLsbD c0 c1 c2 c3 (i - 8) (by omega)]
    by_cases h16 : i < 16
    · simp [h8, h16, hi, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, hi, show ¬(i - 8 < 8) by omega, show i - 8 < 16 by omega,
              show i - 8 - 8 = i - 16 by omega]
      · simp [h8, h16, h24, hi, show ¬(i - 8 < 8) by omega, show ¬(i - 8 < 16) by omega,
              show i - 8 < 24 by omega, show i - 8 - 16 = i - 24 by omega]

theorem pack4_zero_or_eq (b0 b1 b2 : UInt8) :
    ((b1.toBitVec.zeroExtend 32 <<< 8) |||
      ((b2.toBitVec.zeroExtend 32 <<< 16) ||| b0.toBitVec.zeroExtend 32)) =
      pack4 b0 b1 b2 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack4_getLsbD b0 b1 b2 0 i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, hi, decide_true,
             Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega]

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
  have hEq : wordBytes w n = wordBytes w (4 * (n / 4) + n % 4) := congrArg (wordBytes w) (by omega)
  have hZ0 : ∀ x : BitVec 32, x.ushiftRight 0 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (x >>> 0).getLsbD i = x.getLsbD i; simp
  match hm : n % 4 with
  | 0 => rw [hm] at hEq; rw [hEq, h.1, show 8 * 0 = 0 from rfl, hZ0]
  | 1 => rw [hm] at hEq; rw [hEq, h.2.1]
  | 2 => rw [hm] at hEq; rw [hEq, h.2.2.1]
  | 3 =>
    rw [hm] at hEq; rw [hEq, h.2.2.2, show 8 * 3 = 24 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hff : ∀ k < 32, (0xff#32 : BitVec 32).getLsbD k = decide (k < 8) := by decide
    rw [BitVec.getLsbD_and, hff j hj]
    by_cases h8 : j < 8
    · simp [h8]
    · simp only [h8, decide_false, Bool.and_false]
      change ((w (n / 4)) >>> 24).getLsbD j = false
      rw [BitVec.getLsbD_ushiftRight]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  | _ + 4 => omega

private theorem wordBytes_getLsbD (w : Nat → BitVec 32) (n j : Nat) (hj : j < 8) :
    (wordBytes w n).toBitVec.getLsbD j = (w (n / 4)).getLsbD (8 * (n % 4) + j) := by
  have h := congrArg (fun x : BitVec 32 => x.getLsbD j) (wordBytes_zext_eq w n)
  have hff : (0xff#32 : BitVec 32).getLsbD j = true := by
    have : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true := by decide
    exact this j hj
  rw [u8_zext32_getLsbD, BitVec.getLsbD_and, hff, Bool.and_true] at h
  simp only [hj, decide_true, Bool.true_and] at h
  rw [h]; exact BitVec.getLsbD_ushiftRight _ _ _

theorem pack4_wordBytes_eq (w : Nat → BitVec 32) (k : Nat) :
    pack4 (wordBytes w (4 * k)) (wordBytes w (4 * k + 1))
      (wordBytes w (4 * k + 2)) (wordBytes w (4 * k + 3)) = w k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack4_getLsbD _ _ _ _ i hi]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, wordBytes_getLsbD _ _ _ h8]
    rw [show (4 * k) / 4 = k by omega, show (4 * k) % 4 = 0 by omega]; simp
  · by_cases h16 : i < 16
    · simp only [h8, h16, ↓reduceIte, wordBytes_getLsbD _ _ _ (by omega : i - 8 < 8)]
      rw [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
          show 8 * 1 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [h8, h16, h24, ↓reduceIte, wordBytes_getLsbD _ _ _ (by omega : i - 16 < 8)]
        rw [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega,
            show 8 * 2 + (i - 16) = i by omega]
      · simp only [h8, h16, h24, ↓reduceIte, wordBytes_getLsbD _ _ _ (by omega : i - 24 < 8)]
        rw [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega,
            show 8 * 3 + (i - 24) = i by omega]

theorem pack4_ushr24 (b0 b1 b2 b3 : UInt8) :
    (pack4 b0 b1 b2 b3).ushiftRight 24 = b3.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show ((pack4 b0 b1 b2 b3).ushiftRight 24).getLsbD i =
        (pack4 b0 b1 b2 b3).getLsbD (24 + i) from BitVec.getLsbD_ushiftRight _ _ _,
      u8_zext32_getLsbD]
  by_cases h8 : i < 8
  · rw [pack4_getLsbD b0 b1 b2 b3 (24 + i) (by omega)]
    simp [h8, show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
          show ¬(24 + i < 24) by omega]
  · simp only [h8, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pack4_and_m24_of_word (w : BitVec 32) (b3 : UInt8) :
    (pack4 (wordBytes (fun _ => w) 1) (wordBytes (fun _ => w) 2)
      (wordBytes (fun _ => w) 3) b3 &&& 0x00ffffff#32) = w.ushiftRight 8 := by
  have hM24 : ∀ j < 32, (0x00ffffff#32 : BitVec 32).getLsbD j = decide (j < 24) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, hM24 i hi,
      show (w.ushiftRight 8).getLsbD i = w.getLsbD (8 + i) from BitVec.getLsbD_ushiftRight _ _ _]
  by_cases h24 : i < 24
  · simp only [h24, decide_true, Bool.and_true]
    rw [pack4_getLsbD _ _ _ _ i hi]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte, wordBytes_getLsbD _ _ _ h8]
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte, wordBytes_getLsbD _ _ _ (by omega : i - 8 < 8)]
        rw [show 8 * (2 % 4) + (i - 8) = 8 + i by omega]
      · simp only [h8, h16, h24, ↓reduceIte, wordBytes_getLsbD _ _ _ (by omega : i - 16 < 8)]
        rw [show 8 * (3 % 4) + (i - 16) = 8 + i by omega]
  · simp only [h24, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem shifted3Words_wordBytes_eq {origW stageW : Nat → BitVec 32}
    (hSh : Shifted3Words origW stageW) :
    ∀ i < 40, wordBytes stageW (3 + i) = wordBytes origW i := by
  intro i hi
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [wordBytes_getLsbD stageW (3 + i) j hj, wordBytes_getLsbD origW i j hj]
  by_cases hi0 : i = 0
  · subst hi0
    have hBit := congrArg (fun x : BitVec 32 => x.getLsbD j) hSh.1
    have hff : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true := by decide
    rw [show ((stageW 0).ushiftRight 24).getLsbD j = (stageW 0).getLsbD (24 + j) from
          BitVec.getLsbD_ushiftRight _ _ _,
        BitVec.getLsbD_and, hff j hj, Bool.and_true] at hBit
    rw [show (3 + 0) / 4 = 0 from rfl, show (3 + 0) % 4 = 3 from rfl,
        show 0 % 4 = 0 from rfl, show 8 * 0 + j = j by omega]
    exact hBit
  · by_cases hi37 : i < 37
    · have hk : (3 + i) / 4 = (i - 1) / 4 + 1 := by omega
      rw [hk, hSh.2.1 _ (by omega), BitVec.getLsbD_or,
          show ((origW ((i - 1) / 4)).ushiftRight 8).getLsbD _ =
            (origW ((i - 1) / 4)).getLsbD (8 + _) from BitVec.getLsbD_ushiftRight _ _ _,
          BitVec.getLsbD_shiftLeft]
      by_cases hm0 : i % 4 = 0
      · have h1 : (3 + i) % 4 = 3 := by omega
        have h2 : (i - 1) / 4 + 1 = i / 4 := by omega
        have hGe : (origW ((i - 1) / 4)).getLsbD (8 + (8 * 3 + j)) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, h2, hm0, hGe]
        simp [show 8 * 3 + j < 32 by omega, show ¬(8 * 3 + j < 24) by omega,
          show 8 * 3 + j - 24 = j by omega]
      · have h1 : (3 + i) % 4 = i % 4 - 1 := by omega
        have h2 : (i - 1) / 4 = i / 4 := by omega
        rw [h1, h2, show 8 + (8 * (i % 4 - 1) + j) = 8 * (i % 4) + j by omega]
        simp [show 8 * (i % 4 - 1) + j < 24 by omega]
    · have hk10 : (3 + i) / 4 = 10 := by omega
      have hq9 : i / 4 = 9 := by omega
      have hRm : (3 + i) % 4 = i % 4 - 1 := by omega
      have hM24 : ∀ k < 24, (0x00ffffff#32 : BitVec 32).getLsbD k = true := by decide
      rw [hk10, hq9, hRm]
      have hBit := congrArg (fun x : BitVec 32 => x.getLsbD (8 * (i % 4 - 1) + j)) hSh.2.2
      rw [BitVec.getLsbD_and, hM24 _ (by omega), Bool.and_true] at hBit
      rw [hBit, show ((origW 9).ushiftRight 8).getLsbD _ = (origW 9).getLsbD (8 + _) from
        BitVec.getLsbD_ushiftRight _ _ _,
        show 8 + (8 * (i % 4 - 1) + j) = 8 * (i % 4) + j by omega]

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

private theorem mEmpty_matches_mc (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep]
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

private theorem mEmpty_unmatch_mc {dmem dmem' : Mem 32}
    (h : (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem') :
    dmem' = dmem := by
  have h1 := h.2.2.2.2.2.2; dsimp only [CryptoMemV2.asSep, CryptoRegionV2.asSep] at h1
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at h1; exact h1.symm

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
    obtain ⟨s1, hB, hL, hP, hR, hM⟩ := cryptoSymTraceV2_sound env tr hChk
      ⟨hPc, mkCryptoRegsV2_agrees _ _ _ (by simp), mEmpty_matches_mc st0.mach.data.dmem⟩ hT
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), mEmpty_unmatch_mc (hEq.2.1 ▸ hM),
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
    obtain ⟨s1, hB, hL, hP, hR, hMe⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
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
    obtain ⟨s1, hB, hL, hP, hR, hM⟩ := cryptoSymTraceV2_sound env tr hChk
      ⟨hPc, mkCryptoRegsV2_agrees _ _ _ (by simp), mEmpty_matches_mc st0.mach.data.dmem⟩ hT
    have hE := hEq.2.2
    exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), mEmpty_unmatch_mc (hEq.2.1 ▸ hM),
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
    obtain ⟨s1, hB, hL, hP, hR, hMe⟩ := cryptoSymTraceV2_sound env tr hChk
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩ hT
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
  rw [get?_At bs base k (by omega)]
  apply List.getElem?_eq_none
  by_cases hlt : (k - base).toNat < bs.length
  · exfalso
    have hEq : base + BitVec.ofNat 32 (k - base).toNat = k := by
      rw [show BitVec.ofNat 32 (k - base).toNat = k - base from
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt),
        BitVec.add_comm, BitVec.sub_add_cancel]
    have hTo := congrArg BitVec.toNat hEq
    rw [bv32_add_ofNat_toNat_vr (by omega)] at hTo
    have := hSr.1; have := hSr.2; omega
  · omega

private theorem sram_disj_m0_m1_mc {a : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ a.toNat) (hHi : a.toNat < SRAM_TOP.toNat)
    (hAp : boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) : False := by
  have hSB : SRAM_BASE.toNat = 0x61000000 := rfl
  have hST : SRAM_TOP.toNat = 0x61200000 := rfl
  have hTop4 : a.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by have := a.isLt; omega))
          (by decide : 16 ≤ 2 ^ 4))]
    change a.toNat / 2 ^ 28 = 6; omega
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
    have hj' := List.mem_range.mp hj
    have hSz : bao1xBoot0Size = 93296 := rfl
    have hBs : BOOT0_START.toNat = 0x60000000 := rfl
    have hSrB : SRAM_BASE.toNat = 0x61000000 := rfl
    apply hOut; left
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat_vr (by omega)]; omega
  refine ⟨fun a hAp wBytes hw => ?_, fun off h => (hRom off 1 (by omega)).trans (hLay.2.1 off h),
    fun off h => (hRom off 2 h).trans (hLay.2.2.1 off h),
    fun off h => (hRom off 4 h).trans (hLay.2.2.2 off h)⟩
  have h1 := hLay.1 a hAp 1 (by decide)
  have hGetNone : m0.get? a = none := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h1
    cases hg : m0.get? a with | none => rfl | some _ => rw [hg] at h1; simp at h1
  have hNotSram : a.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ a.toNat := by
    by_cases hLo : SRAM_BASE.toNat ≤ a.toNat
    · by_cases hHi : a.toNat < SRAM_TOP.toNat
      · exact False.elim (sram_disj_m0_m1_mc hLo hHi hAp)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hGetNone1 : m1.get? a = none := (hOut a hNotSram).trans hGetNone
  cases wBytes with
  | zero => omega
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
    intro b; unfold CryptoRegionV2.toBytes; simp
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

private theorem cregs_withSet_mc {α : Type} (cr : CryptoRegsV2) (r : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet r v k = k (cr.set r v) := by
  have hrq : ∀ {β} (q : RQuad) (i : Nat) (v : RVal) (f : RQuad → β),
      q.withSet i v f = f (q.set i v) := fun q i v f => by
    cases q; match i with | 0 | 1 | 2 | _ + 3 => rfl
  have hrb : ∀ {β} (b : RBank16) (i : Nat) (v : RVal) (f : RBank16 → β),
      b.withSet i v f = f (b.set i v) := fun b i v f => by
    cases b; dsimp only [RBank16.withSet, RBank16.set]
    split; · rw [hrq, hrq]; rfl
    · split; · rw [hrq, hrq]; rfl
      · split <;> (rw [hrq, hrq]; rfl)
  dsimp only [CryptoRegsV2.withSet, CryptoRegsV2.set]
  split; · rfl
  · cases cr; split <;> (rw [hrb, hrb]; rfl)

private theorem cmem_withSet_mc {α : Type} (m : CryptoMemV2) (tag : Nat) (r : CryptoRegionV2)
    (k : CryptoMemV2 → α) : m.withSet tag r k = k (m.set tag r) := by
  cases m; match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem mkCryptoRegsV2_get1 (rf : RegFile 32) (r : Reg) (v : RVal) (hNe : r ≠ .x0) :
    (mkCryptoRegsV2 rf [(r, v)]).get r = v := by
  change ((mkCryptoRegsV2 rf []).set r v).get r = v
  rw [CryptoRegsV2.get_set]; simp [hNe]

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
  rw [hNe .s0 (hNotCal .s0 (by simp [rvCalleeSaved])),
      hNe .s1 (hNotCal .s1 (by simp [rvCalleeSaved])),
      hNe .s2 (hNotCal .s2 (by simp [rvCalleeSaved])),
      hNe .s3 (hNotCal .s3 (by simp [rvCalleeSaved])),
      hNe .s4 (hNotCal .s4 (by simp [rvCalleeSaved])),
      hNe .s5 (hNotCal .s5 (by simp [rvCalleeSaved])),
      hNe .s6 (hNotCal .s6 (by simp [rvCalleeSaved])),
      hNe .s7 (hNotCal .s7 (by simp [rvCalleeSaved])),
      hNe .s8 (hNotCal .s8 (by simp [rvCalleeSaved])),
      hNe .s9 (hNotCal .s9 (by simp [rvCalleeSaved])),
      hNe .s10 (hNotCal .s10 (by simp [rvCalleeSaved])),
      hNe .s11 (hNotCal .s11 (by simp [rvCalleeSaved]))]; rfl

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
  have hLbu := symV2_lbu0_byte_vr sz rd breg pc base 0 n bs off r0 m0 hG rfl hBnd
  have hRun : cryptoSymTraceV2 [(pc, sz, .LBU rd ⟨breg, .int64 0⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz,
        r0.set rd (.val ((bs off.toNat).toBitVec.zeroExtend 32)), m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hLbu]; rfl
  have hM0 : m0.Matches (Eq mF) st.mach.data.dmem :=
    cryptoMemV2_mk1_matches hNW ((LeanQbe.T.sep_iff ..).mpr ⟨mR, mF, hEqM, hDisj, hRm, rfl⟩)
  obtain ⟨s1, hB1, hL1, hP1, hR1, hM1⟩ :=
    cryptoSymTraceV2_sound env [(pc, sz, .LBU rd ⟨breg, .int64 0⟩)] hDec ⟨hPc, hAg, hM0⟩ hRun
  have hM1' := (cryptoMemV2_mk1_unmatch hM1).2
  rw [LeanQbe.T.sep_iff] at hM1'
  obtain ⟨mR', mF', hEqM', _, hRm', hFm'⟩ := hM1'
  have hD1 : s1.mach.data.dmem = st.mach.data.dmem := by
    rw [← hEqM', ← hEqM, ← hRm', ← hRm, ← hFm']
  refine ⟨s1, hB1, hL1, hP1, hD1, ?_, ?_⟩
  · have h1 := (hR1 rd).1; rw [CryptoRegsV2.get_set] at h1
    split at h1
    · exact h1
    · exact False.elim (‹¬(rd = rd ∧ rd ≠ .x0)› ⟨rfl, hRd⟩)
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
               cregs_withSet_mc]
  have hRun : cryptoSymTraceV2 [(pc, sz, .LW rd ⟨breg, .int64 imm⟩)]
      ⟨pc, r0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz,
        r0.set rd (.val (ws ((off + imm.toBitVec.setWidth 32).toNat / 4))), m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hLw]; rfl
  have hM0 : m0.Matches (Eq mF) st.mach.data.dmem :=
    cryptoMemV2_mk1_matches hV ((LeanQbe.T.sep_iff ..).mpr ⟨mR, mF, hEqM, hDisj, hRm, rfl⟩)
  obtain ⟨s1, hB1, hL1, hP1, hR1, hM1⟩ :=
    cryptoSymTraceV2_sound env [(pc, sz, .LW rd ⟨breg, .int64 imm⟩)] hDec ⟨hPc, hAg, hM0⟩ hRun
  have hM1' := (cryptoMemV2_mk1_unmatch hM1).2
  rw [LeanQbe.T.sep_iff] at hM1'
  obtain ⟨mR', mF', hEqM', _, hRm', hFm'⟩ := hM1'
  have hD1 : s1.mach.data.dmem = st.mach.data.dmem := by
    rw [← hEqM', ← hEqM, ← hRm', ← hRm, ← hFm']
  refine ⟨s1, hB1, hL1, hP1, hD1, ?_, ?_⟩
  · have h1 := (hR1 rd).1; rw [CryptoRegsV2.get_set] at h1
    split at h1
    · exact h1
    · exact False.elim (‹¬(rd = rd ∧ rd ≠ .x0)› ⟨rfl, hRd⟩)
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
      simp only [hG, hm, i64_zero_mc, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte]
      cases hr2 : r0.get rs2 <;> simp [withVal1, wB, hr2, RVal.eval, cmem_withSet_mc]
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches hNW hMem
  obtain ⟨s1, hB1, hL1, hP1, hR1, hM1⟩ :=
    cryptoSymTraceV2_sound env [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)] hDec ⟨hPc, hAg, hM0⟩ hRun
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
      simp only [hG, hm, i64_zero_mc, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte]
      cases hr2 : r0.get rs2 <;> simp [withVal1, wB, hr2, RVal.eval, cmem_withSet_mc]
    change (if (pc == pc) &&
      (match r0.get breg with | .ptr t _ _ => t == 0 | .val _ => false) then
      match cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨pc, r0, m0⟩ with
      | some cs' => some cs' | none => none else none) = _
    simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, hG, hOp]
  have hNW : base.toNat + n ≤ 2 ^ 32 := Nat.le_of_lt (inSramSpan_noWrap hSr)
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches hNW hMem
  have hSr0 : m0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
  obtain ⟨s1, hB1, hL1, ⟨hP1, hR1, hM1⟩, _, hLy1, _⟩ :=
    cryptoSymTraceV2W_sound env (fun t => t == 0) [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)] hDec
      ⟨hPc, hAg, hM0⟩ hSr0 hLay hRun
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
                 Nat.ble_eq.mpr hBnd, ↓reduceIte]
      cases hr2 : r0.get rs2 <;> simp [withVal1, wW, hr2, RVal.eval, cmem_withSet_mc]
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  have hM0 : m0.Matches fr st.mach.data.dmem := cryptoMemV2_mk1_matches ⟨hBaseAl, hNW⟩ hMem
  obtain ⟨s1, hB1, hL1, hP1, hR1, hM1⟩ :=
    cryptoSymTraceV2_sound env [(pc, sz, .SW rs2 ⟨breg, .int64 0⟩)] hDec ⟨hPc, hAg, hM0⟩ hRun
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
    have hiNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    let frS := (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ fr
    obtain ⟨s1, hB1, hL1', hP1, hD1, hA7_1, hNe1⟩ :=
      symV2_load_pure_byte env (rd := .a7) (breg := .a5) (base := src) (n := m) (bs := srcB)
        (off := BitVec.ofNat 32 i) (fr := frS) hL1.1 (by decide) (by decide) hP h5 hSrcNW
        (by omega) (sep_rw (by dsimp only [frS]; ac_rfl) hM)
    let rf1 := s1.mach.data.regs
    obtain ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩ :=
      symV2_mc_alu env tr_gm_hdec hL1.2.1 0x60013e8e#32
        { rfMcSnap rf1 with a4 := rf1.X14 + (-1 : Int64).toBitVec.setWidth 32 } hP1 rfl
    have hA4_2 : s2.mach.data.regs.get .a4 = BitVec.ofNat 32 (m - (i + 1)) := by
      have h := congrArg McSnap.a4 hSn2; dsimp only [rfMcSnap] at h
      change s2.mach.data.regs.get .a4 = rf1.get .a4 + _ at h
      rw [h, hNe1 .a4 (by decide), h4]
      have hm1 : m - i = m - (i + 1) + 1 := by omega
      rw [hm1]; exact bv32_add_neg1_succ (m - (i + 1))
    have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i :=
      (congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)
    have hA7_2 : s2.mach.data.regs.get .a7 = (srcB i).toBitVec.zeroExtend 32 :=
      (congrArg McSnap.a7 hSn2).trans (hA7_1.trans (by rw [hiNat]))
    let frD := (CryptoRegionV2.byte src m srcB).asSep ⋆ fr
    obtain ⟨s3, hB3, hL3', hP3, hR3, hM3⟩ :=
      symV2_store_pure_byte env (rs2 := .a7) (breg := .a3) (base := dst) (n := m) (bs := curB i)
        (off := BitVec.ofNat 32 i) (fr := frD) hL1.2.2.1 (by decide) hP2 hA3_2 hA7_2
        (Nat.le_of_lt hDstNW) (by omega)
        (by rw [hD2, hD1]; exact sep_rw (by dsimp only [frD]; ac_rfl) hM)
    let rf3 := s3.mach.data.regs
    obtain ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩ :=
      symV2_mc_alu env tr_gm_hinc hL1.2.2.2.1 0x60013e96#32
        { rfMcSnap rf3 with a3 := rf3.X13 + 1#32, a5 := rf3.X15 + 1#32 } hP3 rfl
    obtain ⟨s5, hS5, hL5, hP5, hR5, hD5⟩ :=
      boot0Step_bne env hP4 hL2.2.2.2.2.2.2.2.1 (by decide)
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
      · have hNe : (BitVec.ofNat 32 (m - (i + 1)) != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega : m - (i + 1) < 2 ^ 32)] at this; omega
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := by omega
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m (curB (i + 1))).asSep ⋆
        (CryptoRegionV2.byte src m srcB).asSep ⋆ fr := by
      rw [hD5, hD4]
      rw [byteRegionV2_congr dst m _ (curB (i + 1)) (fun j _ => by
        rw [hiNat, u8_zext_trunc_id_vr]; dsimp only [curB]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, show j < i + 1 ↔ j < i by omega])] at hM3
      exact sep_rw (by dsimp only [frD]; ac_rfl) hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5),
      by omega, hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))), hP5',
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
  obtain ⟨k, sEnd, hB, _, hL, hP, h1, h2, _, _, _, h6, ht6, hRa, hSp, hCal, hME⟩ :=
    boot0Loop_iter_vr hStep m 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], rfl, rfl,
       by rw [hA3]; exact (BitVec.add_zero _).symm, hA4,
       by rw [hA5]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, rfl, rfl, by
         rw [byteRegionV2_congr dst m (curB 0) dst0 (fun j _ => by dsimp only [curB]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr dst m (curB m) srcB (fun j hj => by dsimp only [curB]; simp [hj])] at hME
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
    have hiNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    let frS := (CryptoRegionV2.byte dst m (curB i)).asSep ⋆ fr
    obtain ⟨s1, hB1, hL1', hP1, hD1, hA4_1, hNe1⟩ :=
      symV2_load_pure_byte env (rd := .a4) (breg := .a1) (base := src) (n := m) (bs := srcB)
        (off := BitVec.ofNat 32 i) (fr := frS) hL1.2.2.2.2.1 (by decide) (by decide) hP h1 hSrcNW
        (by omega) (sep_rw (by dsimp only [frS]; ac_rfl) hM)
    let rf1 := s1.mach.data.regs
    obtain ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩ :=
      symV2_mc_alu env tr_gm_tdec hL1.2.2.2.2.2.1 0x60013ee4#32
        { rfMcSnap rf1 with a2 := rf1.X12 + (-1 : Int64).toBitVec.setWidth 32 } hP1 rfl
    have hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - (i + 1)) := by
      have h := congrArg McSnap.a2 hSn2; change s2.mach.data.regs.get .a2 = rf1.get .a2 + _ at h
      rw [h, hNe1 .a2 (by decide), h2]
      have hm1 : m - i = m - (i + 1) + 1 := by omega
      rw [hm1]; exact bv32_add_neg1_succ (m - (i + 1))
    have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 i :=
      (congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)
    have hA4_2 : s2.mach.data.regs.get .a4 = (srcB i).toBitVec.zeroExtend 32 :=
      (congrArg McSnap.a4 hSn2).trans (hA4_1.trans (by rw [hiNat]))
    let frD := (CryptoRegionV2.byte src m srcB).asSep ⋆ fr
    obtain ⟨s3, hB3, hL3', hP3, hR3, hM3⟩ :=
      symV2_store_pure_byte env (rs2 := .a4) (breg := .a3) (base := dst) (n := m) (bs := curB i)
        (off := BitVec.ofNat 32 i) (fr := frD) hL1.2.2.2.2.2.2.1 (by decide) hP2 hA3_2 hA4_2
        (Nat.le_of_lt hDstNW) (by omega)
        (by rw [hD2, hD1]; exact sep_rw (by dsimp only [frD]; ac_rfl) hM)
    let rf3 := s3.mach.data.regs
    obtain ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩ :=
      symV2_mc_alu env tr_gm_tinc hL1.2.2.2.2.2.2.2 0x60013eec#32
        { rfMcSnap rf3 with a3 := rf3.X13 + 1#32, a1 := rf3.X11 + 1#32 } hP3 rfl
    obtain ⟨s5, hS5, hL5, hP5, hR5, hD5⟩ :=
      boot0Step_bne env hP4 hL2.2.2.2.2.2.2.2.2.1 (by decide)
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
      · have hNe : (BitVec.ofNat 32 (m - (i + 1)) != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega : m - (i + 1) < 2 ^ 32)] at this; omega
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := by omega
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM5 : s5.mach.data.dmem =⋆
        (CryptoRegionV2.byte dst m (curB (i + 1))).asSep ⋆
        (CryptoRegionV2.byte src m srcB).asSep ⋆ fr := by
      rw [hD5, hD4]
      rw [byteRegionV2_congr dst m _ (curB (i + 1)) (fun j _ => by
        rw [hiNat, u8_zext_trunc_id_vr]; dsimp only [curB]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, show j < i + 1 ↔ j < i by omega])] at hM3
      exact sep_rw (by dsimp only [frD]; ac_rfl) hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5),
      by omega, hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))), hP5',
      get_eq_of_rf hR5 hA1_4, get_eq_of_rf hR5 hA2_4, get_eq_of_rf hR5 hA3_4,
      get_eq_of_rf hR5 ((congrArg McSnap.ra hSn4).trans
        ((congrArg McSnap.ra (mcSnap_rf hR3)).trans
          ((congrArg McSnap.ra hSn2).trans ((hNe1 .ra (by decide)).trans hRa)))),
      get_eq_of_rf hR5 ((congrArg McSnap.sp hSn4).trans
        ((congrArg McSnap.sp (mcSnap_rf hR3)).trans
          ((congrArg McSnap.sp hSn2).trans ((hNe1 .sp (by decide)).trans hSp)))),
      cal_eq_of_rf hR5 hCal4, hM5⟩
  obtain ⟨k, sEnd, hB, _, hL, hP, _, _, _, hRa, hSp, hCal, hME⟩ :=
    boot0Loop_iter_vr hStep m 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], by rw [hA1]; exact (BitVec.add_zero _).symm,
       hA2, by rw [hA3]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, by
         rw [byteRegionV2_congr dst m (curB 0) dst0 (fun j _ => by dsimp only [curB]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr dst m (curB m) srcB (fun j hj => by dsimp only [curB]; simp [hj])] at hME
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
    have hiNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i := Nat.mod_eq_of_lt (by omega)
    have hi0 : (BitVec.ofNat 32 (4 * i) + (0 : Int64).toBitVec.setWidth 32).toNat = 4 * i := by
      rw [i64_zero_mc, BitVec.add_zero, hiNat]
    let frS := (CryptoRegionV2.word dst nW (curW i)).asSep ⋆ fr
    obtain ⟨s1, hB1, hL1', hP1, hD1, hA5_1, hNe1⟩ :=
      symV2_load_pure_word env (rd := .a5) (breg := .a2) (imm := 0) (base := src) (nW := nW)
        (ws := srcW) (off := BitVec.ofNat 32 (4 * i)) (fr := frS) hL2.1 (by decide) (by decide)
        hP h2 hSrcV (by omega) (by omega) (sep_rw (by dsimp only [frS]; ac_rfl) hM)
    rw [hi0, show 4 * i / 4 = i by omega] at hA5_1
    let frD := (CryptoRegionV2.word src nW srcW).asSep ⋆ fr
    obtain ⟨s2, hB2, hL2', hP2, hR2, hM2⟩ :=
      symV2_store_pure_word env (rs2 := .a5) (breg := .t6) (base := dst) (nW := nW) (ws := curW i)
        (off := BitVec.ofNat 32 (4 * i)) (fr := frD) hL2.2.1 (by decide) hP1
        ((hNe1 .t6 (by decide)).trans ht6) hA5_1 hDstAl (Nat.le_of_lt hDstNW) (by omega) (by omega)
        (by rw [hD1]; exact sep_rw (by dsimp only [frD]; ac_rfl) hM)
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3', hP3, hD3, hSn3⟩ :=
      symV2_mc_alu env tr_gm_winc hL2.2.2.1 0x60013ebe#32
        { rfMcSnap rf2 with t6 := rf2.X31 + 4#32, a2 := rf2.X12 + 4#32 } hP2 rfl
    obtain ⟨s4, hS4, hL4', hP4, hR4, hD4⟩ :=
      boot0Step_bltu env hP3 hL2.2.2.2.2.2.2.2.2.2.1 (by decide)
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
      rw [hT6_3, hA3_3, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr (by omega),
          bv32_add_ofNat_toNat_vr (by omega)]
      by_cases hlt : i + 1 < nW
      · simp [hlt, show dst.toNat + 4 * (i + 1) < dst.toNat + 4 * nW by omega]
      · simp [hlt, show ¬(dst.toNat + 4 * (i + 1) < dst.toNat + 4 * nW) by omega]
    have hM4 : s4.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nW (curW (i + 1))).asSep ⋆
        (CryptoRegionV2.word src nW srcW).asSep ⋆ fr := by
      rw [hD4, hD3]
      rw [wordRegionV2_congr dst nW _ (curW (i + 1)) (fun j _ => by
        rw [hiNat, show 4 * i / 4 = i by omega]; dsimp only [curW]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, show j < i + 1 ↔ j < i by omega])] at hM2
      exact sep_rw (by dsimp only [frD]; ac_rfl) hM2
    have hCal3 : rfCalleeRegs s3.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn3).trans (cal_eq_of_rf hR2 ((cal_of_ne hNe1 (by decide)).trans hCal))
    refine ⟨_, s4, ((hB1.trans hB2).trans hB3).trans (boot0Steps_one hS4), by omega,
      hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL))),
      by rw [hP4, hUlt]; by_cases hlt : i + 1 < nW <;> simp [hlt] <;> rfl,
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
  obtain ⟨k, sEnd, hB, _, hL, hP, _, h3, h4, h7, _, hRa, hSp, hCal, hME⟩ :=
    boot0Loop_iter_vr hStep nW 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], by rw [hA2]; exact (BitVec.add_zero _).symm,
       hA3, rfl, rfl, by rw [hT6]; exact (BitVec.add_zero _).symm, rfl, rfl, rfl, by
         rw [wordRegionV2_congr dst nW (curW 0) dst0 (fun j _ => by dsimp only [curW]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [wordRegionV2_congr dst nW (curW nW) srcW (fun j hj => by dsimp only [curW]; simp [hj])] at hME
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
    have hOffEq : (BitVec.ofNat 32 (4 * i) + (-4#32)) + (4 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (4 * i) := by
      rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, BitVec.add_assoc]; simp
    have hiNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i := Nat.mod_eq_of_lt (by omega)
    let frS := (CryptoRegionV2.word dst nW (curW i)).asSep ⋆ fr
    obtain ⟨s1, hB1, hL1', hP1, hD1, hT0_1, hNe1⟩ :=
      symV2_load_pure_word env (rd := .t0) (breg := .t5) (imm := 4) (base := srcAl) (nW := nIter)
        (ws := srcAlW) (off := BitVec.ofNat 32 (4 * i) + (-4#32)) (fr := frS) hL2.2.2.2.1
        (by decide) (by decide) hP ht5 hSrcV (by rw [hOffEq, hiNat]; omega)
        (by rw [hOffEq, hiNat]; omega) (sep_rw (by dsimp only [frS]; ac_rfl) hM)
    rw [hOffEq, hiNat, show 4 * i / 4 = i by omega] at hT0_1
    let rf1 := s1.mach.data.regs
    obtain ⟨s2, hB2, hL2', hP2, hD2, hSn2⟩ :=
      symV2_mc_alu env tr_gm_ualu1 hL2.2.2.2.2.1 0x60013f48#32
        { rfMcSnap rf1 with
          t2 := rf1.X30 + 4#32, t1 := rf1.X31 + 4#32,
          a1 := (rf1.X29.ushiftRight (rf1.X16.toNat % 32)) ||| (rf1.X5 <<< (rf1.X28.toNat % 32)),
          a5 := rf1.X31 + 8#32 } hP1 rfl
    have hA1_2 : s2.mach.data.regs.get .a1 = (prevW i).ushiftRight shR ||| (srcAlW i <<< shL) := by
      have h := congrArg McSnap.a1 hSn2
      change s2.mach.data.regs.get .a1 =
        (rf1.get .t4).ushiftRight ((rf1.get .a6).toNat % 32) |||
        (rf1.get .t0 <<< ((rf1.get .t3).toNat % 32)) at h
      rw [h, hNe1 .t4 (by decide), ht4, hNe1 .a6 (by decide), h6, hT0_1,
          hNe1 .t3 (by decide), ht3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : shR < 2 ^ 32), Nat.mod_eq_of_lt (by omega : shL < 2 ^ 32),
          Nat.mod_eq_of_lt hShR, Nat.mod_eq_of_lt hShL]
    have hT6_2 : s2.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) :=
      (congrArg McSnap.t6 hSn2).trans ((hNe1 .t6 (by decide)).trans ht6)
    have hT2_2 : s2.mach.data.regs.get .t2 = srcAl + BitVec.ofNat 32 (4 * i) := by
      have h := congrArg McSnap.t2 hSn2; change s2.mach.data.regs.get .t2 = rf1.get .t5 + 4#32 at h
      rw [h, hNe1 .t5 (by decide), ht5, BitVec.add_assoc, BitVec.add_assoc]; simp
    have hT1_2 : s2.mach.data.regs.get .t1 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h := congrArg McSnap.t1 hSn2; change s2.mach.data.regs.get .t1 = rf1.get .t6 + 4#32 at h
      rw [h, hNe1 .t6 (by decide), ht6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA5_2 : s2.mach.data.regs.get .a5 = dst + BitVec.ofNat 32 (4 * (i + 2)) := by
      have h := congrArg McSnap.a5 hSn2; change s2.mach.data.regs.get .a5 = rf1.get .t6 + 8#32 at h
      rw [h, hNe1 .t6 (by decide), ht6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 8#32 =
        BitVec.ofNat 32 (4 * (i + 2)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    let frD := (CryptoRegionV2.word srcAl nIter srcAlW).asSep ⋆ fr
    obtain ⟨s3, hB3, hL3', hP3, hR3, hM3⟩ :=
      symV2_store_pure_word env (rs2 := .a1) (breg := .t6) (base := dst) (nW := nW) (ws := curW i)
        (off := BitVec.ofNat 32 (4 * i)) (fr := frD) hL2.2.2.2.2.2.1 (by decide) hP2 hT6_2 hA1_2
        hDstAl (Nat.le_of_lt hDstNW) (by omega) (by omega)
        (by rw [hD2, hD1]; exact sep_rw (by dsimp only [frD]; ac_rfl) hM)
    let rf3 := s3.mach.data.regs
    obtain ⟨s4, hB4, hL4', hP4, hD4, hSn4⟩ :=
      symV2_mc_alu env tr_gm_ualu2 hL2.2.2.2.2.2.2.1 0x60013f52#32
        { rfMcSnap rf3 with t6 := 0#32 + rf3.X6, t5 := 0#32 + rf3.X7, t4 := 0#32 + rf3.X5 }
        hP3 rfl
    obtain ⟨s5, hS5, hL5, hP5, hR5, hD5⟩ :=
      boot0Step_bltu env hP4 hL2.2.2.2.2.2.2.2.2.2.2 (by decide)
    have hA5_4 : s4.mach.data.regs.get .a5 = dst + BitVec.ofNat 32 (4 * (i + 2)) :=
      (congrArg McSnap.a5 hSn4).trans (by dsimp only [rf3]; rw [hR3]; exact hA5_2)
    have hA3_4 : s4.mach.data.regs.get .a3 = endP :=
      (congrArg McSnap.a3 hSn4).trans ((congrArg McSnap.a3 (mcSnap_rf hR3)).trans
        ((congrArg McSnap.a3 hSn2).trans ((hNe1 .a3 (by decide)).trans h3)))
    have hUlt : (s4.mach.data.regs.get .a5).ult (s4.mach.data.regs.get .a3) =
        decide (i + 1 < nIter) := by
      rw [hA5_4, hA3_4, BitVec.ult_eq_decide]
      rw [bv32_add_ofNat_toNat_vr (by omega), bv32_add_ofNat_toNat_vr (by omega)]
      by_cases hlt : i + 1 < nIter
      · simp [hlt, show dst.toNat + 4 * (i + 2) < dst.toNat + 4 * nW by omega]
      · simp [hlt, show ¬(dst.toNat + 4 * (i + 2) < dst.toNat + 4 * nW) by omega]
    have hT5_4 : s4.mach.data.regs.get .t5 = srcAl + (BitVec.ofNat 32 (4 * (i + 1)) + (-4#32)) := by
      have h := congrArg McSnap.t5 hSn4; change s4.mach.data.regs.get .t5 = 0#32 + rf3.get .t2 at h
      rw [h, BitVec.zero_add]; dsimp only [rf3]; rw [hR3, hT2_2]
      exact congrArg (srcAl + ·) (by
        rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
            show BitVec.ofNat 32 (4 * 1) + (-4#32) = 0#32 by decide, BitVec.add_zero])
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
        rw [hiNat, show 4 * i / 4 = i by omega]; dsimp only [curW]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, show j < i + 1 ↔ j < i by omega])] at hM3
      exact sep_rw (by dsimp only [frD]; ac_rfl) hM3
    have hCal4 : rfCalleeRegs s4.mach.data.regs = rfCalleeRegs rf0 :=
      (congrArg McSnap.cal hSn4).trans (cal_eq_of_rf hR3 ((congrArg McSnap.cal hSn2).trans
        ((cal_of_ne hNe1 (by decide)).trans hCal)))
    refine ⟨_, s5, (((hB1.trans hB2).trans hB3).trans hB4).trans (boot0Steps_one hS5), by omega,
      hL5.trans (hL4'.trans (hL3'.trans (hL2'.trans (hL1'.trans hL)))),
      by rw [hP5, hUlt]; by_cases hlt : i + 1 < nIter <;> simp [hlt] <;> rfl,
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
  obtain ⟨k, sEnd, hB, _, hL, hP, h2, h3, h4, h6, h7, _, _, _, _, hT012, hRa, hSp, hCal, hME⟩ :=
    boot0Loop_iter_vr hStep nIter 0 st (by omega)
      ⟨by omega, rfl, by simp [show 0 < nIter by omega, hPc], rfl, hA3, rfl, hA6, rfl, hT3,
       hT4, by rw [hT5, BitVec.zero_add], by rw [hT6]; exact (BitVec.add_zero _).symm,
       fun h => by omega, rfl, rfl, rfl, by
         rw [wordRegionV2_congr dst nW (curW 0) dst0 (fun j _ => by dsimp only [curW]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hT012 hME
  obtain ⟨hT0E, hT1E, hT2E⟩ := hT012 (by omega)
  exact ⟨k, sEnd, hB, hL, hP, h2, h3, h4, h6, h7, hT0E, hT1E, hT2E, hRa, hSp, hCal, hME⟩

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
