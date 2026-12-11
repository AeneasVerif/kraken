/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers

/-!
# Unaligned 40-Byte `memcpy` (`0x6001_3df4`) Round-Trip Proofs for `decompress`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519UnalignedMemcpy`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code proofs over `Boot0Steps` on `bao1x-boot0.img` covering the two
unaligned 40-byte `memcpy` calls in `CompressedEdwardsY::decompress` (`0x6001_15d8`, `0x6001_15e8`):
1. Single-step RV32I `.LH` (`0x6001_3f6c`) and `.SH` (`0x6001_3f72`) lemmas over `Boot0Step`.
2. Shared shift-and-combine word loop (`mc_unaligned_loop`, `0x6001_3f2e..0x6001_3f52`).
3. `bao1xBoot0_memcpy_unaligned_40_to3` (`dst = dstBase + 3`, `src = srcBase`, `len = 40`):
   produces an 11-word staging buffer satisfying `Shifted3Words srcW stageW`.
4. `bao1xBoot0_memcpy_unaligned_40_from3` (`dst = dstBase`, `src = srcBase + 3`, `len = 40`):
   given `Shifted3Words origW stageW`, restores exact `origW` at `dstBase`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

/-! ## 1. `Shifted3Words` Invariant & Little-Endian Byte/Word Identities -/

/-- Exact 11-word shifted-by-3 staging layout created by `memcpy(dstBase + 3, srcBase, 40)`. -/
@[expose] public def Shifted3Words (orig stage : Nat → BitVec 32) : Prop :=
  (stage 0).ushiftRight 24 = (orig 0 &&& 0xff#32) ∧
  (∀ k < 9, stage (k + 1) = (orig k).ushiftRight 8 ||| (orig (k + 1) <<< 24)) ∧
  (stage 10 &&& 0x00ffffff#32) = (orig 9).ushiftRight 8

private theorem bv32_ff_lt8 : ∀ i < 8, (0xff#32 : BitVec 32).getLsbD i = true := by decide
private theorem bv32_ff_ge8 : ∀ i < 32, ¬(i < 8) → (0xff#32 : BitVec 32).getLsbD i = false := by
  decide
private theorem bv32_m24_lt24 : ∀ i < 24, (0x00ffffff#32 : BitVec 32).getLsbD i = true := by decide
private theorem bv32_m24_ge24 :
    ∀ i < 32, ¬(i < 24) → (0x00ffffff#32 : BitVec 32).getLsbD i = false := by decide

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) hi))

private theorem getLsbD_ushr (x : BitVec 32) (k i : Nat) :
    (x.ushiftRight k).getLsbD i = x.getLsbD (k + i) := by
  change (x >>> k).getLsbD i = x.getLsbD (k + i)
  rw [BitVec.getLsbD_ushiftRight]

public theorem u8_zext32_getLsbD (b : UInt8) (i : Nat) :
    (b.toBitVec.zeroExtend 32).getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  change (b.toBitVec.setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · simp [h8, bv_getLsbD_of_ge b.toBitVec (Nat.le_of_not_lt h8)]

private theorem ofInt_ofBytes4_eq_or (b0 b1 b2 b3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      (b0.toBitVec.zeroExtend 32) ||| ((b1.toBitVec.zeroExtend 32) <<< 8) |||
      ((b2.toBitVec.zeroExtend 32) <<< 16) ||| ((b3.toBitVec.zeroExtend 32) <<< 24) := by
  have hOf : Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 : Nat) : Int) := by
    change (((0 * 256 + (b3.toNat : Int)) * 256 + (b2.toNat : Int)) * 256 +
      (b1.toNat : Int)) * 256 + (b0.toNat : Int) = _
    omega
  apply BitVec.eq_of_toNat_eq
  rw [hOf, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)]
  have hOr : ∀ (x y : BitVec 32), x &&& y = 0#32 → x.toNat + y.toNat < 2 ^ 32 →
      (x ||| y).toNat = x.toNat + y.toNat := fun x y hZ hLt => by
    rw [← BitVec.add_eq_or_of_and_eq_zero x y hZ, BitVec.toNat_add, Nat.mod_eq_of_lt hLt]
  have hz : ∀ u : UInt8, (u.toBitVec.zeroExtend 32).toNat = u.toNat := fun u => by
    change (u.toBitVec.setWidth 32).toNat = u.toBitVec.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
  have hsh : ∀ (u : UInt8) (s : Nat), s ≤ 24 →
      ((u.toBitVec.zeroExtend 32) <<< s).toNat = u.toNat * 2 ^ s := fun u s hs => by
    rw [BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq]
    have hpow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hs
    have h1 := Nat.mul_le_mul_left u.toNat hpow
    have := u.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
  have hDisj1 : b0.toBitVec.zeroExtend 32 &&& (b1.toBitVec.zeroExtend 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 8 <;> simp [h]
  have hDisj2 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) &&&
      (b2.toBitVec.zeroExtend 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 16 <;> simp [h, show ¬(i < 16) → ¬(i < 8) by omega,
      show ¬(i < 16) → ¬(i - 8 < 8) by omega]
  have hDisj3 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)) &&& (b3.toBitVec.zeroExtend 32 <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 24 <;> simp [h, show ¬(i < 24) → ¬(i < 8) by omega,
      show ¬(i < 24) → ¬(i - 8 < 8) by omega, show ¬(i < 24) → ¬(i - 16 < 8) by omega]
  have he1 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 := by
    rw [hOr _ _ hDisj1 (by rw [hz, hsh b1 8 (by decide)]; omega), hz, hsh b1 8 (by decide)]
  have he2 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 := by
    rw [hOr _ _ hDisj2 (by rw [he1, hsh b2 16 (by decide)]; omega), he1, hsh b2 16 (by decide)]
  rw [hOr _ _ hDisj3 (by rw [he2, hsh b3 24 (by decide)]; omega), he2, hsh b3 24 (by decide)]

private theorem wordBytes_unpack (w : Nat → BitVec 32) (k : Nat) :
    let v (r : Nat) := (wordBytes w (4 * k + r)).toBitVec.zeroExtend 32
    w k = v 0 ||| (v 1 <<< 8) ||| (v 2 <<< 16) ||| (v 3 <<< 24) := by
  intro v
  have h := bytesWord_wordBytes w k; unfold bytesWord at h
  rw [show 4 * k = 4 * k + 0 from (Nat.add_zero _).symm] at h
  rw [← h]; exact ofInt_ofBytes4_eq_or _ _ _ _

public theorem wordBytes_shr_and (w : Nat → BitVec 32) (k : Nat) :
    (wordBytes w (4 * k + 0)).toBitVec.zeroExtend 32 = w k &&& 0xff#32 ∧
    (wordBytes w (4 * k + 1)).toBitVec.zeroExtend 32 = (w k).ushiftRight 8 &&& 0xff#32 ∧
    (wordBytes w (4 * k + 2)).toBitVec.zeroExtend 32 = (w k).ushiftRight 16 &&& 0xff#32 ∧
    (wordBytes w (4 * k + 3)).toBitVec.zeroExtend 32 = (w k).ushiftRight 24 := by
  have hU := wordBytes_unpack w k; dsimp only at hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true]
      simp only [show i < 8 from h8, show i < 16 by omega, show i < 24 by omega,
                 decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD]
      simp only [show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega,
                 show 8 + i - 8 = i by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega,
                 show i < 8 from h8, decide_true, decide_false, Bool.not_false, Bool.not_true,
                 Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD, u8_zext32_getLsbD]
      simp only [show ¬(16 + i < 8) by omega, show 16 + i < 32 by omega,
                 show ¬(16 + i - 8 < 8) by omega, show 16 + i - 16 = i by omega,
                 show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega, show i < 8 from h8,
                 decide_true, decide_false, Bool.not_false, Bool.not_true,
                 Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
                 Bool.false_or, Bool.or_false]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, u8_zext32_getLsbD]
      simp only [h8, decide_false, Bool.false_and]
  · rw [hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · rw [u8_zext32_getLsbD, u8_zext32_getLsbD, u8_zext32_getLsbD, u8_zext32_getLsbD,
          u8_zext32_getLsbD]
      simp only [show ¬(24 + i < 8) by omega, show 24 + i < 32 by omega,
                 show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 16 < 8) by omega,
                 show 24 + i - 24 = i by omega, show ¬(24 + i < 16) by omega,
                 show ¬(24 + i < 24) by omega, show i < 8 from h8,
                 decide_true, decide_false, Bool.not_false, Bool.false_and, Bool.and_false,
                 Bool.true_and, Bool.and_true, Bool.false_or]
    · rw [u8_zext32_getLsbD, bv_getLsbD_of_ge _ (by omega : 32 ≤ 24 + i),
          show decide (24 + i < 32) = false from decide_eq_false (by omega)]
      simp only [h8, decide_false, Bool.false_and, Bool.or_false]

public theorem bytesWord_0_b1_b2_b3_shr8 (w : Nat → BitVec 32) :
    let bs : Nat → UInt8 := fun j =>
      match j with
      | 0 => 0 | 1 => wordBytes w 1 | 2 => wordBytes w 2 | _ => wordBytes w 3
    (bytesWord bs 0).ushiftRight 8 = (w 0).ushiftRight 8 := by
  intro bs
  have hW : bytesWord bs 0 =
      (0 : UInt8).toBitVec.zeroExtend 32 ||| ((wordBytes w 1).toBitVec.zeroExtend 32 <<< 8) |||
      ((wordBytes w 2).toBitVec.zeroExtend 32 <<< 16) |||
      ((wordBytes w 3).toBitVec.zeroExtend 32 <<< 24) := ofInt_ofBytes4_eq_or _ _ _ _
  have hU := wordBytes_unpack w 0; dsimp only at hU
  rw [hW, hU]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ushr, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      u8_zext32_getLsbD 0, u8_zext32_getLsbD (wordBytes w 0)]
  simp only [show ¬(8 + i < 8) by omega, decide_false, Bool.false_and]

public theorem bytesWord_b0_top (o0 o1 o2 : UInt8) (orig0 : BitVec 32) :
    let b0 := (Int.toBytes 4 orig0.toInt).getD 0 0
    (BitVec.ofInt 32 (Int.ofBytes [o0, o1, o2, b0])).ushiftRight 24 = (orig0 &&& 0xff#32) := by
  intro b0
  have hb0 : b0.toBitVec.zeroExtend 32 = orig0 &&& 0xff#32 :=
    (wordBytes_shr_and (fun _ => orig0) 0).1
  rw [ofInt_ofBytes4_eq_or]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h8 : i < 8
  · rw [u8_zext32_getLsbD o0, u8_zext32_getLsbD o1, u8_zext32_getLsbD o2, hb0]
    simp only [show 24 + i < 32 by omega, show ¬(24 + i < 8) by omega,
               show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 16 < 8) by omega,
               show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega,
               show 24 + i - 24 = i by omega, decide_true, decide_false, Bool.not_false,
               Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or]
  · rw [BitVec.getLsbD_and, bv32_ff_ge8 i hi h8, Bool.and_false,
        bv_getLsbD_of_ge _ (by omega : 32 ≤ 24 + i),
        show decide (24 + i < 32) = false from decide_eq_false (by omega)]
    simp only [Bool.false_and, Bool.or_false]

public theorem bytesWord_tail3_and24 (orig9 : BitVec 32) (o3 : UInt8) :
    let bs := Int.toBytes 4 orig9.toInt
    (BitVec.ofInt 32 (Int.ofBytes [bs.getD 1 0, bs.getD 2 0, bs.getD 3 0, o3]) &&& 0x00ffffff#32) =
      orig9.ushiftRight 8 := by
  intro bs
  have hS := wordBytes_shr_and (fun _ => orig9) 0
  have hb1 : (bs.getD 1 0).toBitVec.zeroExtend 32 = orig9.ushiftRight 8 &&& 0xff#32 := hS.2.1
  have hb2 : (bs.getD 2 0).toBitVec.zeroExtend 32 = orig9.ushiftRight 16 &&& 0xff#32 := hS.2.2.1
  have hb3 : (bs.getD 3 0).toBitVec.zeroExtend 32 = orig9.ushiftRight 24 := hS.2.2.2
  rw [ofInt_ofBytes4_eq_or, hb1, hb2, hb3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, getLsbD_ushr, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_ushr, getLsbD_ushr, getLsbD_ushr]
  by_cases h24 : i < 24
  · rw [bv32_m24_lt24 i h24, Bool.and_true]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8]
      simp only [show i < 8 from h8, show i < 16 by omega, show i < 24 from h24, hi,
                 decide_true, Bool.not_true, Bool.and_true, Bool.true_and, Bool.false_and,
                 Bool.or_false]
    · by_cases h16 : i < 16
      · rw [bv32_ff_ge8 i hi h8, bv32_ff_lt8 (i - 8) (by omega), show 16 + (i - 8) = 8 + i by omega]
        simp only [show ¬(i < 8) from h8, show i < 16 from h16, show i < 24 from h24, hi,
                   decide_true, decide_false, Bool.not_false, Bool.not_true,
                   Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
                   Bool.false_or, Bool.or_false]
      · rw [bv32_ff_ge8 i hi h8, bv32_ff_ge8 (i - 8) (by omega) (by omega),
            show 24 + (i - 16) = 8 + i by omega]
        simp only [show ¬(i < 8) from h8, show ¬(i < 16) from h16, show i < 24 from h24, hi,
                   decide_true, decide_false, Bool.not_false, Bool.not_true,
                   Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · rw [bv32_m24_ge24 i hi h24, Bool.and_false, bv_getLsbD_of_ge orig9 (by omega : 32 ≤ 8 + i)]

public theorem unshift3_word_eq (a b : BitVec 32) :
    ((a &&& 0xff#32) ||| ((a.ushiftRight 8 ||| (b <<< 24)) <<< 8)) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
      getLsbD_ushr, BitVec.getLsbD_shiftLeft]
  by_cases h8 : i < 8
  · rw [bv32_ff_lt8 i h8]
    simp only [h8, hi, decide_true, Bool.not_true, Bool.and_true, Bool.true_and, Bool.false_and,
               Bool.or_false]
  · rw [bv32_ff_ge8 i hi h8, show 8 + (i - 8) = i by omega]
    simp only [h8, hi, show i - 8 < 24 by omega, decide_true, decide_false, Bool.not_false,
               Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and,
               Bool.false_or, Bool.or_false]

public theorem unshift3_mid_eq (prev cur nxt : BitVec 32) :
    (((prev.ushiftRight 8 ||| (cur <<< 24)).ushiftRight 24) |||
      ((cur.ushiftRight 8 ||| (nxt <<< 24)) <<< 8)) = cur := by
  have h1 : (prev.ushiftRight 8 ||| (cur <<< 24)).ushiftRight 24 = cur &&& 0xff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_ushr, BitVec.getLsbD_or, getLsbD_ushr, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    by_cases h8 : i < 8
    · rw [bv32_ff_lt8 i h8, Bool.and_true, bv_getLsbD_of_ge prev (by omega : 32 ≤ 8 + (24 + i)),
          show 24 + i - 24 = i by omega]
      simp only [show 24 + i < 32 by omega, show ¬(24 + i < 24) by omega, decide_true, decide_false,
                 Bool.not_false, Bool.true_and, Bool.false_or]
    · rw [bv32_ff_ge8 i hi h8, Bool.and_false, bv_getLsbD_of_ge prev (by omega : 32 ≤ 8 + (24 + i)),
          show decide (24 + i < 32) = false from decide_eq_false (by omega)]
      simp only [Bool.false_and, Bool.or_false]
  rw [h1]; exact unshift3_word_eq cur nxt

public theorem unshift3_last_eq (prev last stage10 : BitVec 32)
    (hS10 : (stage10 &&& 0x00ffffff#32) = last.ushiftRight 8) :
    let b0 := ((Int.toBytes 4 stage10.toInt).getD 0 0).toBitVec.zeroExtend 32
    let b1 := ((Int.toBytes 4 stage10.toInt).getD 1 0).toBitVec.zeroExtend 32
    let b2 := ((Int.toBytes 4 stage10.toInt).getD 2 0).toBitVec.zeroExtend 32
    ((prev.ushiftRight 8 ||| (last <<< 24)).ushiftRight 24) |||
      (((b1 <<< 8) ||| ((b2 <<< 16) ||| b0)) <<< 8) = last := by
  intro b0 b1 b2
  have hS := wordBytes_shr_and (fun _ => stage10) 0
  have hb0 : b0 = stage10 &&& 0xff#32 := hS.1
  have hb1 : b1 = stage10.ushiftRight 8 &&& 0xff#32 := hS.2.1
  have hb2 : b2 = stage10.ushiftRight 16 &&& 0xff#32 := hS.2.2.1
  have hComb : (b1 <<< 8) ||| ((b2 <<< 16) ||| b0) = stage10 &&& 0x00ffffff#32 := by
    rw [hb0, hb1, hb2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_ushr, getLsbD_ushr]
    by_cases h24 : i < 24
    · rw [bv32_m24_lt24 i h24, Bool.and_true]
      by_cases h8 : i < 8
      · rw [bv32_ff_lt8 i h8]
        simp only [h8, hi, show i < 16 by omega, decide_true, Bool.not_true, Bool.true_and,
                   Bool.false_and, Bool.and_true, Bool.false_or]
      · by_cases h16 : i < 16
        · rw [bv32_ff_ge8 i hi h8, bv32_ff_lt8 (i - 8) (by omega), show 8 + (i - 8) = i by omega]
          simp only [h8, h16, hi, decide_true, decide_false, Bool.not_false, Bool.not_true,
                     Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.or_false]
        · rw [bv32_ff_ge8 i hi h8, bv32_ff_ge8 (i - 8) (by omega) (by omega),
              bv32_ff_lt8 (i - 16) (by omega), show 16 + (i - 16) = i by omega]
          simp only [h8, h16, hi, decide_true, decide_false, Bool.not_false,
                     Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
    · rw [bv32_m24_ge24 i hi h24, Bool.and_false, bv32_ff_ge8 i hi (by omega),
          bv32_ff_ge8 (i - 8) (by omega) (by omega), bv32_ff_ge8 (i - 16) (by omega) (by omega)]
      simp only [Bool.and_false, Bool.or_false]
  rw [hComb, hS10]
  have h0 : ((last.ushiftRight 8 ||| (0#32 <<< 24)) <<< 8) = last.ushiftRight 8 <<< 8 := by simp
  rw [← h0]; exact unshift3_mid_eq prev last 0#32

public theorem bv32_and_ff_shl24 (x : BitVec 32) : (x &&& 0xff#32) <<< 24 = x <<< 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases h24 : 24 ≤ i
  · rw [bv32_ff_lt8 (i - 24) (by omega), Bool.and_true]
  · simp only [hi, show i < 24 by omega, decide_true, Bool.not_true, Bool.true_and, Bool.false_and]

public theorem aligned4_neg_add3_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (0#32 - (b + 3#32)) &&& 3#32 = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_add,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

public theorem aligned4_neg_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (0#32 - b) &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

public theorem aligned4_add1_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (b + 1#32) &&& 3#32 = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (3#32 : BitVec 32).toNat = 3 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

public theorem aligned4_add3_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (b + 3#32) &&& 3#32 = 3#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

public theorem aligned4_add_odd_and1 {b c : BitVec 32}
    (h4 : b.toNat % 4 = 0) (hc : c.toNat % 2 = 1) : (b + c) &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; have hcl := c.isLt; omega

public theorem aligned4_or_lt4 {b c : BitVec 32}
    (h4 : b.toNat % 4 = 0) (hc : c.toNat < 4) : (b ||| c) = b + c := by
  have hAnd : b &&& c = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · have hB : b.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [Nat.testBit_zero]; simp [show b.toNat % 2 = 0 by omega]
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp [show b.toNat / 2 % 2 = 0 by omega]
      simp [hB]
    · have hC : c.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have hPow : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hPow)
      simp [hC]
  exact (BitVec.add_eq_or_of_and_eq_zero b c hAnd).symm


/-! ## 2. Single-Step RV32I `.LH` (`0x6001_3f6c`) and `.SH` (`0x6001_3f72`) Lemmas -/

private theorem pc64_add_nat_u (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

private theorem pcInImage_of_dec_u {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : boot0FetchDecode pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold boot0FetchDecode fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond; exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

private theorem require_access_evalMmio_u (env : MmioEnv 32)
    (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32))
    (access : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32)
    {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio bao1xCfg.priv env orig tick log (access span ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio bao1xCfg.priv env orig tick log
        (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem boot0_mc_lh_3f6c :
    boot0FetchDecode 0x60013f6c#32 = some (4, ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩) := by decide

private theorem boot0_mc_sh_3f72 :
    boot0FetchDecode 0x60013f72#32 = some (4, ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩) := by decide

private theorem isAligned_W16_true (addr : BitVec 32) (h2 : addr.toNat % 2 = 0) :
    isAligned .W16 addr = true := by
  unfold isAligned; dsimp only; rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h2]

private theorem eval_lh_ok (env : MmioEnv 32) {addr : BitVec 32} {b0 b1 : UInt8}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)} {uCause : Nat}
    (hPc : stIn.pc = pc64 0x60013f6c#32)
    (hAddr : stIn.data.regs.get .a5 + (0 : Int64).toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W16 addr = true)
    (hLoad : Mem.loadInt stIn.data.dmem addr 2 = some (Int.ofBytes [b0, b1])) :
    let v32 := (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32
    evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn 4 ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩ .done) uCause =
      some (⟨{ stIn.data with regs := stIn.data.regs.set .a5 v32 },
        pc64 0x60013f70#32⟩, log) := by
  intro v32
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.load MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
              MemWidth.bytes, MemWidth.bits, bao1xCfg]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio_u env stIn tick log .require_read_access (fun _ _ => rfl), hLoad]
  dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_u]; rfl

private theorem boot0Step_lh_gen (img : ByteArray) (env : MmioEnv 32) {st : MmioState 32}
    {addr : BitVec 32} {b0 b1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f6c#32)
    (hInImg : pcInImage BOOT0_START img.size (pc64 0x60013f6c#32))
    (hStepB : ∀ d : MachineData 32, stepB bao1xCfg img BOOT0_START ⟨d, pc64 0x60013f6c#32⟩ .done =
      execDecoded bao1xCfg ⟨d, pc64 0x60013f6c#32⟩ 4 ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩ .done)
    (hA5 : st.mach.data.regs.get .a5 = addr) (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([b0, b1].At addr)) ⋆ rest) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f70#32 ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set .a5
        ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32) := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  let v32 : BitVec 32 := (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn 4 ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hAddr : stIn.data.regs.get .a5 + (0 : Int64).toBitVec.setWidth 32 = addr := by
    dsimp only [stIn]; rw [hA5]; exact BitVec.add_zero addr
  have hLoad := Mem.loadInt_sep [b0, b1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hEv := fun uCause => eval_lh_ok env (stIn := stIn) (tick := st.tick) (log := st.mmioLog)
    (uCause := uCause) hPc hAddr (isAligned_W16_true addr hAl) hLoad
  exact ⟨{ mach := ⟨{ stIn.data with regs := stIn.data.regs.set .a5 v32 }, pc64 0x60013f70#32⟩,
           mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
         rfl, rfl, rfl, rfl⟩

public theorem boot0Step_lh_3f6c (env : MmioEnv 32) {st : MmioState 32}
    {addr : BitVec 32} {b0 b1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f6c#32)
    (hA5 : st.mach.data.regs.get .a5 = addr) (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([b0, b1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f70#32 ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set .a5
        ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32) :=
  boot0Step_lh_gen bao1xBoot0Bytes env hPc (pcInImage_of_dec_u boot0_mc_lh_3f6c)
    (stepB_of_boot0FetchDecode boot0_mc_lh_3f6c) hA5 hAl hMem

private theorem eval_sh_ok (env : MmioEnv 32) {addr val : BitVec 32} {o0 o1 : UInt8}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)} {uCause : Nat}
    (hPc : stIn.pc = pc64 0x60013f72#32)
    (hAddr : stIn.data.regs.get .a6 + (0 : Int64).toBitVec.setWidth 32 = addr)
    (hA5 : stIn.data.regs.get .a5 = val) (hAl : isAligned .W16 addr = true)
    (hLoad : Mem.loadInt stIn.data.dmem addr 2 = some (Int.ofBytes [o0, o1])) :
    let m' := Mem.storeInt stIn.data.dmem addr 2 (val.setWidth 16).toInt
    evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn 4 ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩ .done) uCause =
      some (⟨{ stIn.data with dmem := m' }, pc64 0x60013f76#32⟩, log) := by
  intro m'
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, MemWidth.bytes, bao1xCfg]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio_u env stIn tick log .require_write_access (fun _ _ => rfl),
      hLoad, hA5]
  dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_u]; rfl

private theorem boot0Step_sh_gen (img : ByteArray) (env : MmioEnv 32) {st : MmioState 32}
    {addr val : BitVec 32} {o0 o1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f72#32)
    (hInImg : pcInImage BOOT0_START img.size (pc64 0x60013f72#32))
    (hStepB : ∀ d : MachineData 32, stepB bao1xCfg img BOOT0_START ⟨d, pc64 0x60013f72#32⟩ .done =
      execDecoded bao1xCfg ⟨d, pc64 0x60013f72#32⟩ 4 ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩ .done)
    (hA6 : st.mach.data.regs.get .a6 = addr) (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([o0, o1].At addr)) ⋆ rest) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs = st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (Eq ((Int.toBytes 2 (val.setWidth 16).toInt).At addr)) ⋆ rest) := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  let m' := Mem.storeInt st.mach.data.dmem addr 2 (val.setWidth 16).toInt
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn 4 ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hAddr : stIn.data.regs.get .a6 + (0 : Int64).toBitVec.setWidth 32 = addr := by
    dsimp only [stIn]; rw [hA6]; exact BitVec.add_zero addr
  have hLoad := Mem.loadInt_sep [o0, o1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hSt := Mem.storeInt_sep addr 2 [o0, o1] rest st.mach.data.dmem ⟨hMem, rfl⟩
    (val.setWidth 16).toInt
  have hEv := fun uCause => eval_sh_ok env (stIn := stIn) (tick := st.tick) (log := st.mmioLog)
    (uCause := uCause) hPc hAddr hA5 (isAligned_W16_true addr hAl) hLoad
  exact ⟨{ mach := ⟨{ stIn.data with dmem := m' }, pc64 0x60013f76#32⟩,
           mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
         rfl, rfl, rfl, hSt⟩

public theorem boot0Step_sh_3f72 (env : MmioEnv 32) {st : MmioState 32}
    {addr val : BitVec 32} {o0 o1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f72#32)
    (hA6 : st.mach.data.regs.get .a6 = addr) (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([o0, o1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs = st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (Eq ((Int.toBytes 2 (val.setWidth 16).toInt).At addr)) ⋆ rest) :=
  boot0Step_sh_gen bao1xBoot0Bytes env hPc (pcInImage_of_dec_u boot0_mc_sh_3f72)
    (stepB_of_boot0FetchDecode boot0_mc_sh_3f72) hA6 hA5 hAl hMem

public theorem toBytes2_signExt_ofBytes (b0 b1 : UInt8) :
    Int.toBytes 2 ((((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16).toInt) =
      [b0, b1] := by
  have hW : ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16 =
      BitVec.ofInt 16 (Int.ofBytes [b0, b1]) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 32 by omega]
  rw [hW, BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 [b0, b1] rfl

public theorem byte4_split_2_2 (base : BitVec 32) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base 4 bs).asSep =
      (Eq ([bs 0, bs 1].At base)) ⋆ (Eq ([bs 2, bs 3].At (base + 2#32))) := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil]
  have hLen : [bs 0, bs 1].length + [bs 2, bs 3].length ≤ 2 ^ 32 := by simp
  exact Mem.At_append_sep [bs 0, bs 1] [bs 2, bs 3] base hLen


/-! ## 3. Machine-Code Traces, `McCkpt` Runner, & Shared Word Loop (`0x6001_3f2e..3f52`) -/

private abbrev McTrace := List (BitVec 32 × Nat × Operation)
private noncomputable def tr_mc_lbody_lw : McTrace :=
  [(0x60013f2e#32, 4, .LW .t0 ⟨.t5, (.int64 4)⟩)]
private noncomputable def tr_mc_lbody_alu1 : McTrace := [
  (0x60013f32#32, 4, .ADDI .t2 .t5 (.int64 4)), (0x60013f36#32, 4, .SRL .a1 .t4 .a6),
  (0x60013f3a#32, 4, .ADDI .t1 .t6 (.int64 4)), (0x60013f3e#32, 4, .SLL .a5 .t0 .t3),
  (0x60013f42#32, 2, .OR .a1 .a1 .a5), (0x60013f44#32, 4, .ADDI .a5 .t6 (.int64 8))]
private noncomputable def tr_mc_lbody_sw : McTrace :=
  [(0x60013f48#32, 4, .SW .a1 ⟨.t6, (.int64 0)⟩)]
private noncomputable def tr_mc_lbody_alu2 : McTrace := [
  (0x60013f4c#32, 2, .ADD .t6 .x0 .t1), (0x60013f4e#32, 2, .ADD .t5 .x0 .t2),
  (0x60013f50#32, 2, .ADD .t4 .x0 .t0)]
private theorem chk_mc_lbody_lw : boot0CheckTrace tr_mc_lbody_lw := by decide
private theorem chk_mc_lbody_alu1 : boot0CheckTrace tr_mc_lbody_alu1 := by decide
private theorem chk_mc_lbody_sw : boot0CheckTrace tr_mc_lbody_sw := by decide
private theorem chk_mc_lbody_alu2 : boot0CheckTrace tr_mc_lbody_alu2 := by decide
private theorem dec_br_3f52 :
    boot0FetchDecode 0x60013f52#32 = some (4, ⟨.BLTU .a5 .a3 (.int64 (-36))⟩) := by decide

public theorem run_mc_exact (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m0 : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st0.mach.data.regs)
    (hM : m0.Matches frame st0.mach.data.dmem)
    (pc1 : BitVec 32) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map (fun s => (s.pc, s.mem)) = some (pc1, m1)) :
    ∃ cs1 st1, cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ = some cs1 ∧
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ cs1.regs.agrees m1 st1.mach.data.regs ∧
      m1.Matches frame st1.mach.data.dmem := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun; injection hRun with hEq
    have hP : cs1.pc = pc1 := congrArg Prod.fst hEq
    have hMe : cs1.mem = m1 := congrArg Prod.snd hEq
    obtain ⟨st1, hB, hL, hPc1, hR1, hM1⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
    rw [hMe] at hR1 hM1
    exact ⟨cs1, st1, rfl, hB, hL, hPc1.trans (congrArg pc64 hP), hR1, hM1⟩

public theorem evAg {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hEq : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hEq

private theorem cal12_of_agrees_h {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) :
    cal12OfRf rf = ⟨(cr.get .s0).eval, (cr.get .s1).eval, (cr.get .s2).eval, (cr.get .s3).eval,
      (cr.get .s4).eval, (cr.get .s5).eval, (cr.get .s6).eval, (cr.get .s7).eval,
      (cr.get .s8).eval, (cr.get .s9).eval, (cr.get .s10).eval, (cr.get .s11).eval⟩ :=
  CurveCal12.ext (h .s0).1 (h .s1).1 (h .s2).1 (h .s3).1 (h .s4).1 (h .s5).1
    (h .s6).1 (h .s7).1 (h .s8).1 (h .s9).1 (h .s10).1 (h .s11).1

public theorem c12Ag {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) {c : CurveCal12}
    (hEq : CurveCal12.mk (cr.get .s0).eval (cr.get .s1).eval (cr.get .s2).eval (cr.get .s3).eval
      (cr.get .s4).eval (cr.get .s5).eval (cr.get .s6).eval (cr.get .s7).eval
      (cr.get .s8).eval (cr.get .s9).eval (cr.get .s10).eval (cr.get .s11).eval = c) :
    cal12OfRf rf = c := (cal12_of_agrees_h h).trans hEq

public theorem word1_valid_add {base : BitVec 32} (off : Nat) (w : Nat → BitVec 32)
    (hAl : base.toNat % 4 = 0) (hOffAl : off % 4 = 0) (hWrap : base.toNat + off + 4 ≤ 2 ^ 32) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 off) 1 w).Valid := by
  dsimp only [CryptoRegionV2.Valid]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 32)]
  exact ⟨by omega, by omega⟩

public theorem byte4_valid_add {base : BitVec 32} (off : Nat) (bs : Nat → UInt8)
    (hWrap : base.toNat + off + 4 ≤ 2 ^ 32) :
    (CryptoRegionV2.byte (base + BitVec.ofNat 32 off) 4 bs).Valid := by
  dsimp only [CryptoRegionV2.Valid]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 32)]
  omega

/-- Flat `CryptoRegsV2` with overrides for the loop body (zero nested `.set` layers!). -/
private def flatLoopRegs (rf : RegFile 32)
    (vT0 vT1 vT2 vA1 vA5 vA6 vT3 vT4 vT5 vT6 : RVal) : CryptoRegsV2 :=
  { lo := { q0 := ⟨.val 0#32, .val rf.X1, .val rf.X2, .val rf.X3⟩,
            q1 := ⟨.val rf.X4, vT0, vT1, vT2⟩,
            q2 := ⟨.val rf.X8, .val rf.X9, .val rf.X10, vA1⟩,
            q3 := ⟨.val rf.X12, .val rf.X13, .val rf.X14, vA5⟩ },
    hi := { q0 := ⟨vA6, .val rf.X17, .val rf.X18, .val rf.X19⟩,
            q1 := ⟨.val rf.X20, .val rf.X21, .val rf.X22, .val rf.X23⟩,
            q2 := ⟨.val rf.X24, .val rf.X25, .val rf.X26, .val rf.X27⟩,
            q3 := ⟨vT3, vT4, vT5, vT6⟩ } }

/-- Symbolic ALU phase `0x6001_3f32..0x6001_3f48` for concrete `(8, 24)` or `(24, 8)`. -/
private theorem mc_lbody_alu1_step (env : MmioEnv 32) (frame : Mem 32 → Prop)
    (dstBase srcBase off prev w1 : BitVec 32) (ms : CryptoMemV2)
    (shR shL : Nat) (hSh : (shR = 8 ∧ shL = 24) ∨ (shR = 24 ∧ shL = 8))
    (s1 : MmioState 32) (hPc1 : s1.mach.pc = pc64 0x60013f32#32)
    (hT0 : s1.mach.data.regs.get .t0 = w1) (hT6 : s1.mach.data.regs.get .t6 = dstBase + off)
    (hT5 : s1.mach.data.regs.get .t5 = (srcBase + 4#32) + (off - 4#32))
    (hT4 : s1.mach.data.regs.get .t4 = prev) (hA6 : s1.mach.data.regs.get .a6 = BitVec.ofNat 32 shR)
    (hT3 : s1.mach.data.regs.get .t3 = BitVec.ofNat 32 shL)
    (hM1 : ms.Matches frame s1.mach.data.dmem) :
    let outVal := prev.ushiftRight shR ||| (w1 <<< shL)
    ∃ s2, Boot0Steps env 6 s1 s2 ∧ s2.mmioLog = s1.mmioLog ∧
      s2.mach.pc = pc64 0x60013f48#32 ∧ ms.Matches frame s2.mach.data.dmem ∧
      s2.mach.data.regs.get .ra = s1.mach.data.regs.get .ra ∧
      s2.mach.data.regs.get .sp = s1.mach.data.regs.get .sp ∧
      s2.mach.data.regs.get .a0 = s1.mach.data.regs.get .a0 ∧
      s2.mach.data.regs.get .a2 = s1.mach.data.regs.get .a2 ∧
      s2.mach.data.regs.get .a3 = s1.mach.data.regs.get .a3 ∧
      s2.mach.data.regs.get .a4 = s1.mach.data.regs.get .a4 ∧
      s2.mach.data.regs.get .a6 = BitVec.ofNat 32 shR ∧
      s2.mach.data.regs.get .a7 = s1.mach.data.regs.get .a7 ∧
      s2.mach.data.regs.get .t3 = BitVec.ofNat 32 shL ∧
      cal12OfRf s2.mach.data.regs = cal12OfRf s1.mach.data.regs ∧
      s2.mach.data.regs.get .a1 = outVal ∧
      s2.mach.data.regs.get .a5 = (dstBase + off) + 8#32 ∧
      s2.mach.data.regs.get .t1 = (dstBase + off) + 4#32 ∧
      s2.mach.data.regs.get .t2 = ((srcBase + 4#32) + (off - 4#32)) + 4#32 ∧
      s2.mach.data.regs.get .t0 = w1 ∧ s2.mach.data.regs.get .t6 = dstBase + off := by
  intro outVal
  let rf1 := s1.mach.data.regs
  have hGo : ∀ (a b : Nat), s1.mach.data.regs.get .a6 = BitVec.ofNat 32 a →
      s1.mach.data.regs.get .t3 = BitVec.ofNat 32 b →
      (let r1 := flatLoopRegs rf1 (.val w1) (.val rf1.X6) (.val rf1.X7) (.val rf1.X11)
         (.val rf1.X15) (.val (BitVec.ofNat 32 a)) (.val (BitVec.ofNat 32 b)) (.val prev)
         (.val ((srcBase + 4#32) + (off - 4#32))) (.val (dstBase + off))
       let r2 := flatLoopRegs rf1 (.val w1) (.val ((dstBase + off) + 4#32))
         (.val (((srcBase + 4#32) + (off - 4#32)) + 4#32))
         (.val (prev.ushiftRight a ||| (w1 <<< b))) (.val ((dstBase + off) + 8#32))
         (.val (BitVec.ofNat 32 a)) (.val (BitVec.ofNat 32 b)) (.val prev)
         (.val ((srcBase + 4#32) + (off - 4#32))) (.val (dstBase + off))
       cryptoSymTraceV2 tr_mc_lbody_alu1 ⟨0x60013f32#32, r1, ms⟩ =
         some ⟨0x60013f48#32, r2, ms⟩) →
      ∃ s2, Boot0Steps env 6 s1 s2 ∧ s2.mmioLog = s1.mmioLog ∧
        s2.mach.pc = pc64 0x60013f48#32 ∧ ms.Matches frame s2.mach.data.dmem ∧
        s2.mach.data.regs.get .ra = rf1.get .ra ∧ s2.mach.data.regs.get .sp = rf1.get .sp ∧
        s2.mach.data.regs.get .a0 = rf1.get .a0 ∧ s2.mach.data.regs.get .a2 = rf1.get .a2 ∧
        s2.mach.data.regs.get .a3 = rf1.get .a3 ∧ s2.mach.data.regs.get .a4 = rf1.get .a4 ∧
        s2.mach.data.regs.get .a6 = BitVec.ofNat 32 a ∧ s2.mach.data.regs.get .a7 = rf1.get .a7 ∧
        s2.mach.data.regs.get .t3 = BitVec.ofNat 32 b ∧
        cal12OfRf s2.mach.data.regs = cal12OfRf rf1 ∧
        s2.mach.data.regs.get .a1 = (prev.ushiftRight a ||| (w1 <<< b)) ∧
        s2.mach.data.regs.get .a5 = (dstBase + off) + 8#32 ∧
        s2.mach.data.regs.get .t1 = (dstBase + off) + 4#32 ∧
        s2.mach.data.regs.get .t2 = ((srcBase + 4#32) + (off - 4#32)) + 4#32 ∧
        s2.mach.data.regs.get .t0 = w1 ∧ s2.mach.data.regs.get .t6 = dstBase + off := by
    intro a b ha6 ht3 hRun
    have hAg1 : (flatLoopRegs rf1 (.val w1) (.val rf1.X6) (.val rf1.X7) (.val rf1.X11)
        (.val rf1.X15) (.val (BitVec.ofNat 32 a)) (.val (BitVec.ofNat 32 b)) (.val prev)
        (.val ((srcBase + 4#32) + (off - 4#32))) (.val (dstBase + off))).agrees ms rf1 := by
      intro r; cases r <;> (first
        | exact ⟨rfl, trivial⟩ | exact ⟨hT0, trivial⟩ | exact ⟨hT6, trivial⟩
        | exact ⟨hT5, trivial⟩ | exact ⟨hT4, trivial⟩ | exact ⟨ha6, trivial⟩
        | exact ⟨ht3, trivial⟩)
    obtain ⟨s2, hB2, hL2, hPc2, hR2, hM2⟩ :=
      cryptoSymTraceV2_sound env tr_mc_lbody_alu1 chk_mc_lbody_alu1 ⟨hPc1, hAg1, hM1⟩ hRun
    exact ⟨s2, hB2, hL2, hPc2, hM2, (hR2 .ra).1, (hR2 .sp).1, (hR2 .a0).1, (hR2 .a2).1,
      (hR2 .a3).1, (hR2 .a4).1, (hR2 .a6).1, (hR2 .a7).1, (hR2 .t3).1, cal12_of_agrees_h hR2,
      (hR2 .a1).1, (hR2 .a5).1, (hR2 .t1).1, (hR2 .t2).1, (hR2 .t0).1, (hR2 .t6).1⟩
  rcases hSh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hGo 8 24 hA6 hT3 rfl
  · exact hGo 24 8 hA6 hT3 rfl

/-- Single loop iteration of `0x6001_3f2e..0x6001_3f52`. -/
private theorem mc_lbody_step (env : MmioEnv 32)
    (frame : Mem 32 → Prop) (dstBase srcBase : BitVec 32)
    (count shR shL i : Nat) (hi : i < count)
    (hSh : (shR = 8 ∧ shL = 24) ∨ (shR = 24 ∧ shL = 8))
    (curW srcW : Nat → BitVec 32) (prev : BitVec 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 4 * (count + 1) < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 4 * (count + 1) < 2 ^ 32)
    (s : MmioState 32) (hPcs : s.mach.pc = pc64 0x60013f2e#32)
    (hT6 : s.mach.data.regs.get .t6 = dstBase + BitVec.ofNat 32 (4 * i))
    (hT5 : s.mach.data.regs.get .t5 = srcBase + BitVec.ofNat 32 (4 * i))
    (hT4 : s.mach.data.regs.get .t4 = prev)
    (hA6 : s.mach.data.regs.get .a6 = BitVec.ofNat 32 shR)
    (hT3 : s.mach.data.regs.get .t3 = BitVec.ofNat 32 shL)
    (hMems : s.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase count curW).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) count (fun j => srcW (j + 1))).asSep ⋆ frame) :
    let outVal := prev.ushiftRight shR ||| (srcW (i + 1) <<< shL)
    let curW' := fun j => if j == i then outVal else curW j
    ∃ sa, Boot0Steps env 11 s sa ∧ sa.mmioLog = s.mmioLog ∧
      sa.mach.pc = pc64 0x60013f52#32 ∧
      sa.mach.data.regs.get .ra = s.mach.data.regs.get .ra ∧
      sa.mach.data.regs.get .sp = s.mach.data.regs.get .sp ∧
      sa.mach.data.regs.get .a0 = s.mach.data.regs.get .a0 ∧
      sa.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 ∧
      sa.mach.data.regs.get .a3 = s.mach.data.regs.get .a3 ∧
      sa.mach.data.regs.get .a4 = s.mach.data.regs.get .a4 ∧
      sa.mach.data.regs.get .a5 = dstBase + BitVec.ofNat 32 (4 * (i + 2)) ∧
      sa.mach.data.regs.get .a6 = BitVec.ofNat 32 shR ∧
      sa.mach.data.regs.get .a7 = s.mach.data.regs.get .a7 ∧
      sa.mach.data.regs.get .t3 = BitVec.ofNat 32 shL ∧
      cal12OfRf sa.mach.data.regs = cal12OfRf s.mach.data.regs ∧
      sa.mach.data.regs.get .t0 = srcW (i + 1) ∧
      sa.mach.data.regs.get .t1 = dstBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      sa.mach.data.regs.get .t2 = srcBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      sa.mach.data.regs.get .t4 = srcW (i + 1) ∧
      sa.mach.data.regs.get .t5 = srcBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      sa.mach.data.regs.get .t6 = dstBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      (sa.mach.data.dmem =⋆
        (CryptoRegionV2.word dstBase count curW').asSep ⋆
        (CryptoRegionV2.word (srcBase + 4#32) count (fun j => srcW (j + 1))).asSep ⋆ frame) := by
  intro outVal curW'
  let off := BitVec.ofNat 32 (4 * i)
  have hOffNat : off.toNat = 4 * i := by
    dsimp only [off]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hSubAdd : (off - 4#32) + 4#32 = off := BitVec.sub_add_cancel off 4#32
  have hT5Ptr : srcBase + off = (srcBase + 4#32) + (off - 4#32) := by
    rw [BitVec.add_assoc, BitVec.add_comm 4#32, hSubAdd]
  have hSrc4 : (srcBase + 4#32).toNat = srcBase.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hVSrc : (CryptoRegionV2.word (srcBase + 4#32) count (fun j => srcW (j + 1))).Valid :=
    ⟨by rw [hSrc4]; omega, by rw [hSrc4]; omega⟩
  let ms : CryptoMemV2 :=
    ⟨.word dstBase count curW, .word (srcBase + 4#32) count (fun j => srcW (j + 1)),
     .empty, .empty, .empty, .empty⟩
  let rfs := s.mach.data.regs
  let rs := flatLoopRegs rfs (.val rfs.X5) (.val rfs.X6) (.val rfs.X7) (.val rfs.X11)
    (.val rfs.X15) (.val (BitVec.ofNat 32 shR)) (.val (BitVec.ofNat 32 shL)) (.val prev)
    (.ptr 1 (srcBase + 4#32) (off - 4#32)) (.ptr 0 dstBase off)
  let rs1 := flatLoopRegs rfs (.val (srcW (i + 1))) (.val rfs.X6) (.val rfs.X7) (.val rfs.X11)
    (.val rfs.X15) (.val (BitVec.ofNat 32 shR)) (.val (BitVec.ofNat 32 shL)) (.val prev)
    (.ptr 1 (srcBase + 4#32) (off - 4#32)) (.ptr 0 dstBase off)
  have hAgs : rs.agrees ms rfs := by
    intro r; cases r <;> (first
      | exact ⟨rfl, trivial⟩ | exact ⟨hT6, rfl⟩ | exact ⟨hT5.trans hT5Ptr, rfl⟩
      | exact ⟨hT4, trivial⟩ | exact ⟨hA6, trivial⟩ | exact ⟨hT3, trivial⟩)
  have hCond1 : ((((off - 4#32) + 4#32).toNat % 4 == 0) &&
      Nat.ble (((off - 4#32) + 4#32).toNat + 4) (4 * count)) = true := by
    rw [hSubAdd, hOffNat, show (4 * i) % 4 = 0 by omega, beq_self_eq_true, Bool.true_and,
        Nat.ble_eq]; omega
  have hCond2 : (((off + 0#32).toNat % 4 == 0) &&
      Nat.ble ((off + 0#32).toNat + 4) (4 * count)) = true := by
    rw [BitVec.add_zero, hOffNat, show (4 * i) % 4 = 0 by omega, beq_self_eq_true, Bool.true_and,
        Nat.ble_eq]; omega
  have hStep4 : off + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) := by
    dsimp only [off]; rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 32) (by omega)
  have hStep8 : off + 8#32 = BitVec.ofNat 32 (4 * (i + 2)) := by
    dsimp only [off]; rw [show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 32) (by omega)
  have hDiv : ((off - 4#32) + 4#32).toNat / 4 = i := by rw [hSubAdd, hOffNat]; omega
  have hDiv2 : (off + 0#32).toNat / 4 = i := by rw [BitVec.add_zero, hOffNat]; omega
  have hRunLw : cryptoSymTraceV2 tr_mc_lbody_lw ⟨0x60013f2e#32, rs, ms⟩ =
      some ⟨0x60013f32#32, rs1, ms⟩ := by
    have h1 : cryptoSymOpV2 4 (.LW .t0 ⟨.t5, (.int64 4)⟩) ⟨0x60013f2e#32, rs, ms⟩ =
        some ⟨0x60013f32#32, rs1, ms⟩ := by
      unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only
      have hGt5 : rs.get .t5 = .ptr 1 (srcBase + 4#32) (off - 4#32) := rfl
      have hGm1 : ms.get 1 = some (.word (srcBase + 4#32) count (fun j => srcW (j + 1))) := rfl
      rw [hGt5]; dsimp only; rw [hGm1]; dsimp only
      rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hCond1, ite_eq_left rfl, hDiv]
      rfl
    unfold tr_mc_lbody_lw; exact symV2_cons rfl h1 rfl
  have hVDst : (CryptoRegionV2.word dstBase count curW).Valid := ⟨hDstAl, by omega⟩
  obtain ⟨s1, hB1, hL1, hPc1, hR1, hM1⟩ := cryptoSymTraceV2_sound env tr_mc_lbody_lw
    chk_mc_lbody_lw ⟨hPcs, hAgs, cryptoMemV2_mk2_matches hVDst hVSrc hMems⟩ hRunLw
  obtain ⟨s2, hB2, hL2, hPc2, hM2, hRa2, hSp2, hA0_2, hA2_2, hA3_2, hA4_2, hA6_2, hA7_2,
    hT3_2, hCal2, hS2A1, hS2A5, hS2T1, hS2T2, hS2T0, hS2T6⟩ :=
    mc_lbody_alu1_step env frame dstBase srcBase off prev (srcW (i + 1)) ms shR shL hSh
      s1 hPc1 (hR1 .t0).1 (hR1 .t6).1 (hR1 .t5).1 (hR1 .t4).1 (hR1 .a6).1 (hR1 .t3).1 hM1
  rw [BitVec.add_assoc, hSubAdd] at hS2T2
  rw [BitVec.add_assoc] at hS2A5 hS2T1
  let rf2 := s2.mach.data.regs
  let r2f := flatLoopRegs rf2 (.val (srcW (i + 1))) (.val (dstBase + (off + 4#32)))
    (.val ((srcBase + 4#32) + off)) (.val outVal) (.val rf2.X15)
    (.val rf2.X16) (.val rf2.X28) (.val rf2.X29) (.val rf2.X30) (.ptr 0 dstBase off)
  let r4f := flatLoopRegs rf2 (.val (srcW (i + 1))) (.val (dstBase + (off + 4#32)))
    (.val ((srcBase + 4#32) + off)) (.val outVal) (.val rf2.X15)
    (.val rf2.X16) (.val rf2.X28) (.val (0#32 + srcW (i + 1)))
    (.val (0#32 + ((srcBase + 4#32) + off))) (.val (0#32 + (dstBase + (off + 4#32))))
  have hAg2 : r2f.agrees ms rf2 := by
    intro r; cases r <;> (first
      | exact ⟨rfl, trivial⟩ | exact ⟨hS2T6, rfl⟩ | exact ⟨hS2A1, trivial⟩
      | exact ⟨hS2T1, trivial⟩ | exact ⟨hS2T2, trivial⟩ | exact ⟨hS2T0, trivial⟩)
  let ms' : CryptoMemV2 :=
    ⟨.word dstBase count curW', .word (srcBase + 4#32) count (fun j => srcW (j + 1)),
     .empty, .empty, .empty, .empty⟩
  have hRunSw : cryptoSymTraceV2 tr_mc_lbody_sw ⟨0x60013f48#32, r2f, ms⟩ =
      some ⟨0x60013f4c#32, r2f, ms'⟩ := by
    have h1 : cryptoSymOpV2 4 (.SW .a1 ⟨.t6, (.int64 0)⟩) ⟨0x60013f48#32, r2f, ms⟩ =
        some ⟨0x60013f4c#32, r2f, ms'⟩ := by
      unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only
      have hGt6 : r2f.get .t6 = .ptr 0 dstBase off := rfl
      have hGa1 : r2f.get .a1 = .val outVal := rfl
      have hGm0 : ms.get 0 = some (.word dstBase count curW) := rfl
      rw [hGt6]; dsimp only; rw [hGm0]; dsimp only
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, hCond2, ite_eq_left rfl, hDiv2,
          hGa1]; dsimp only [withVal1]; rfl
    unfold tr_mc_lbody_sw; exact symV2_cons rfl h1 rfl
  obtain ⟨s3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    cryptoSymTraceV2_sound env tr_mc_lbody_sw chk_mc_lbody_sw ⟨hPc2, hAg2, hM2⟩ hRunSw
  have hRun4 : cryptoSymTraceV2 tr_mc_lbody_alu2 ⟨0x60013f4c#32, r2f, ms'⟩ =
      some ⟨0x60013f52#32, r4f, ms'⟩ := rfl
  obtain ⟨sa, hB4, hL4, hPca, hRega, hMema⟩ :=
    cryptoSymTraceV2_sound env tr_mc_lbody_alu2 chk_mc_lbody_alu2 ⟨hPc3, hR3, hM3⟩ hRun4
  have hSrcStep : (srcBase + 4#32) + off = srcBase + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, BitVec.add_comm 4#32 off, hStep4]
  refine ⟨sa, ((hB1.trans hB2).trans hB3).trans hB4, hL4.trans (hL3.trans (hL2.trans hL1)), hPca,
    ((hRega .ra).1).trans (hRa2.trans (hR1 .ra).1),
    ((hRega .sp).1).trans (hSp2.trans (hR1 .sp).1),
    ((hRega .a0).1).trans (hA0_2.trans (hR1 .a0).1),
    ((hRega .a2).1).trans (hA2_2.trans (hR1 .a2).1),
    ((hRega .a3).1).trans (hA3_2.trans (hR1 .a3).1),
    ((hRega .a4).1).trans (hA4_2.trans (hR1 .a4).1),
    ((hRega .a5).1).trans (hS2A5.trans (by rw [hStep8])),
    ((hRega .a6).1).trans hA6_2,
    ((hRega .a7).1).trans (hA7_2.trans (hR1 .a7).1),
    ((hRega .t3).1).trans hT3_2,
    (cal12_of_agrees_h hRega).trans (hCal2.trans (cal12_of_agrees_h hR1)),
    (hRega .t0).1,
    ((hRega .t1).1).trans (by
      change dstBase + (off + 4#32) = _; rw [hStep4]),
    ((hRega .t2).1).trans hSrcStep,
    ((hRega .t4).1).trans (BitVec.zero_add _),
    ((hRega .t5).1).trans ((BitVec.zero_add _).trans hSrcStep),
    ((hRega .t6).1).trans ((BitVec.zero_add _).trans (by
      change dstBase + (off + 4#32) = _; rw [hStep4])),
    (cryptoMemV2_mk2_unmatch hMema).2.2⟩

/-- Shared `count`-iteration shift-and-combine word loop (`0x6001_3f2e..0x6001_3f52`). -/
public theorem mc_unaligned_loop (env : MmioEnv 32)
    (frame : Mem 32 → Prop) (dstBase srcBase : BitVec 32)
    (count shR shL : Nat) (hCntPos : 0 < count)
    (hSh : (shR = 8 ∧ shL = 24) ∨ (shR = 24 ∧ shL = 8))
    (dstInit srcW : Nat → BitVec 32) (t4Init : BitVec 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstWrap : dstBase.toNat + 4 * (count + 1) < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcWrap : srcBase.toNat + 4 * (count + 1) < 2 ^ 32)
    (st0 : MmioState 32)
    (hPc0 : st0.mach.pc = pc64 0x60013f2e#32)
    (hT6 : st0.mach.data.regs.get .t6 = dstBase)
    (hT5 : st0.mach.data.regs.get .t5 = srcBase)
    (hT4 : st0.mach.data.regs.get .t4 = t4Init)
    (hA6 : st0.mach.data.regs.get .a6 = BitVec.ofNat 32 shR)
    (hT3 : st0.mach.data.regs.get .t3 = BitVec.ofNat 32 shL)
    (hA3 : st0.mach.data.regs.get .a3 = dstBase + BitVec.ofNat 32 (4 * (count + 1)))
    (hMem0 : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word dstBase count dstInit).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) count (fun i => srcW (i + 1))).asSep ⋆ frame) :
    let rf0 := st0.mach.data.regs
    let outW : Nat → BitVec 32 := fun i =>
      (if i = 0 then t4Init else srcW i).ushiftRight shR ||| (srcW (i + 1) <<< shL)
    ∃ (k : Nat) (st1 : MmioState 32),
      Boot0Steps env k st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x60013f56#32 ∧
      st1.mach.data.regs.get .ra = rf0.get .ra ∧ st1.mach.data.regs.get .sp = rf0.get .sp ∧
      st1.mach.data.regs.get .a0 = rf0.get .a0 ∧ st1.mach.data.regs.get .a2 = rf0.get .a2 ∧
      st1.mach.data.regs.get .a3 = rf0.get .a3 ∧ st1.mach.data.regs.get .a4 = rf0.get .a4 ∧
      st1.mach.data.regs.get .a6 = rf0.get .a6 ∧ st1.mach.data.regs.get .a7 = rf0.get .a7 ∧
      cal12OfRf st1.mach.data.regs = cal12OfRf rf0 ∧
      st1.mach.data.regs.get .t0 = srcW count ∧
      st1.mach.data.regs.get .t1 = dstBase + BitVec.ofNat 32 (4 * count) ∧
      st1.mach.data.regs.get .t2 = srcBase + BitVec.ofNat 32 (4 * count) ∧
      (st1.mach.data.dmem =⋆
        (CryptoRegionV2.word dstBase count outW).asSep ⋆
        (CryptoRegionV2.word (srcBase + 4#32) count (fun i => srcW (i + 1))).asSep ⋆ frame) := by
  intro rf0 outW
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ count ∧ s.mach.pc = pc64 (if i < count then 0x60013f2e#32 else 0x60013f56#32) ∧
    s.mach.data.regs.get .ra = rf0.get .ra ∧ s.mach.data.regs.get .sp = rf0.get .sp ∧
    s.mach.data.regs.get .a0 = rf0.get .a0 ∧ s.mach.data.regs.get .a2 = rf0.get .a2 ∧
    s.mach.data.regs.get .a3 = dstBase + BitVec.ofNat 32 (4 * (count + 1)) ∧
    s.mach.data.regs.get .a4 = rf0.get .a4 ∧
    s.mach.data.regs.get .a6 = BitVec.ofNat 32 shR ∧ s.mach.data.regs.get .a7 = rf0.get .a7 ∧
    s.mach.data.regs.get .t3 = BitVec.ofNat 32 shL ∧
    cal12OfRf s.mach.data.regs = cal12OfRf rf0 ∧
    s.mach.data.regs.get .t6 = dstBase + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .t5 = srcBase + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .t4 = (if i = 0 then t4Init else srcW i) ∧
    (0 < i → s.mach.data.regs.get .t0 = srcW i ∧
      s.mach.data.regs.get .t1 = dstBase + BitVec.ofNat 32 (4 * i) ∧
      s.mach.data.regs.get .t2 = srcBase + BitVec.ofNat 32 (4 * i)) ∧
    ∃ curW : Nat → BitVec 32, (∀ j < i, curW j = outW j) ∧
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.word dstBase count curW).asSep ⋆
        (CryptoRegionV2.word (srcBase + 4#32) count (fun j => srcW (j + 1))).asSep ⋆ frame)
  have hStep : ∀ i s, Inv i s → i < count →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hPcs, hRas, hSps, hA0s, hA2s, hA3s, hA4s, hA6s, hA7s, hT3s, hCals,
      hT6s, hT5s, hT4s, _, curW, hCur, hMems⟩ hi
    simp only [hi, ↓reduceIte] at hPcs
    obtain ⟨sa, hBa, hLa, hPca, hRa1, hSp1, hA0_1, hA2_1, hA3_1, hA4_1, hA5_1, hA6_1, hA7_1,
      hT3_1, hCal1, hT0_1, hT1_1, hT2_1, hT4_1, hT5_1, hT6_1, hMema⟩ :=
      mc_lbody_step env frame dstBase srcBase count shR shL i hi hSh curW srcW
        (if i = 0 then t4Init else srcW i) hDstAl hDstWrap hSrcAl hSrcWrap
        s hPcs hT6s hT5s hT4s hA6s hT3s hMems
    obtain ⟨sb, hSb, hLb, hPcb, hRb, hDb⟩ := boot0Step_bltu env hPca dec_br_3f52 (by decide)
    have hBr : (sa.mach.data.regs.get .a5).ult (sa.mach.data.regs.get .a3) =
        decide (i + 1 < count) := by
      rw [hA5_1, hA3_1.trans hA3s, BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hlt : i + 1 < count <;>
        simp [hlt, show (dstBase.toNat + 4 * (i + 2) < dstBase.toNat + 4 * (count + 1)) ↔
          i + 1 < count by omega]
    rw [hBr] at hPcb
    have hPcb' : sb.mach.pc =
        pc64 (if i + 1 < count then 0x60013f2e#32 else 0x60013f56#32) := by
      by_cases hlt : i + 1 < count <;> simp [hlt] at hPcb ⊢ <;> exact hPcb
    refine ⟨12, sb, hBa.trans (boot0Steps_one hSb), hLb.trans hLa, by omega, hPcb',
      by rw [hRb]; exact hRa1.trans hRas, by rw [hRb]; exact hSp1.trans hSps,
      by rw [hRb]; exact hA0_1.trans hA0s, by rw [hRb]; exact hA2_1.trans hA2s,
      by rw [hRb]; exact hA3_1.trans hA3s, by rw [hRb]; exact hA4_1.trans hA4s,
      by rw [hRb]; exact hA6_1, by rw [hRb]; exact hA7_1.trans hA7s,
      by rw [hRb]; exact hT3_1, by rw [hRb]; exact hCal1.trans hCals,
      by rw [hRb]; exact hT6_1, by rw [hRb]; exact hT5_1,
      by rw [hRb]; simp [hT4_1],
      fun _ => ⟨by rw [hRb]; exact hT0_1, by rw [hRb]; exact hT1_1, by rw [hRb]; exact hT2_1⟩,
      fun j => if j == i then outW i else curW j, ?_, by rw [hDb]; exact hMema⟩
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]; exact hCur j (by omega)
  have hInv0 : Inv 0 st0 := by
    refine ⟨by omega, by simp [hCntPos, hPc0], rfl, rfl, rfl, rfl, hA3, rfl, hA6, rfl, hT3, rfl,
      by rw [show 4 * 0 = 0 from rfl, BitVec.add_zero]; exact hT6,
      by rw [show 4 * 0 = 0 from rfl, BitVec.add_zero]; exact hT5,
      by simp [hT4], fun h => absurd h (by omega), dstInit, fun _ h => absurd h (by omega), hMem0⟩
  obtain ⟨k, st1, hB, hL, _, hPc1, hRa1, hSp1, hA0_1, hA2_1, hA3_1, hA4_1, hA6_1, hA7_1, _,
    hCal1, _, _, _, hT012, curW, hCur, hM1⟩ :=
    boot0Steps_loop_bdd count Inv hStep count 0 st0 (by omega) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPc1
  simp only [Nat.zero_add] at hCur hT012
  obtain ⟨hT0, hT1, hT2⟩ := hT012 hCntPos
  refine ⟨k, st1, hB, hL, hPc1, hRa1, hSp1, hA0_1, hA2_1, hA3_1.trans hA3.symm, hA4_1,
    hA6_1.trans hA6.symm, hA7_1, hCal1, hT0, hT1, hT2, ?_⟩
  rw [← wordRegionV2_congr dstBase count curW outW hCur]; exact hM1


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
