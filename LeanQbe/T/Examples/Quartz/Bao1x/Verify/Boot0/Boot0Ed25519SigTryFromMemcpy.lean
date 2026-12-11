/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveBase

/-!
# Phase-2B Tier 2D (Part 5): Unaligned 64-Byte `memcpy(dst+1, src, 64)` & Byte/Word Helpers
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromMemcpy`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` building blocks for `InternalSignature::try_from` (`0x6001_1c42`):
1. Exact byte/word bit-level identities (`highBit_lt128_eq`, `ct_eq_byte_eq`,
   `unpack4_eq_bytesWord`, `wordBytes_shift24_or_shl8`, `wordBytes_final64_eq`,
   `cryptoMemV2_eq_v1_wbw`).
2. Complete machine-code proof `bao1xBoot0_memcpy_unaligned_64_to1` of
   `memcpy(dstBase + 1, srcBase, 64)` at `0x6001_3df4` over `Boot0Steps` on `bao1x-boot0.img`
   (reusing `mc_unaligned_loop`), preserving `sp`, all 12 `rvCalleeSaved`, `dstInit 0`, `srcW`,
   and exact `frame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 0. Self-Contained Byte/Word & Unaligned Loop Helpers (Zero Sibling Clashes) -/

/-- Little-endian byte `i` of a 32-bit word array `w`. -/
@[expose] def stfWordBytes (w : Nat → BitVec 32) (i : Nat) : UInt8 :=
  (Int.toBytes 4 (w (i / 4)).toInt).getD (i % 4) 0

/-- Little-endian 32-bit word `i` of a byte array `bs`. -/
@[expose] def stfBytesWord (bs : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (Int.ofBytes [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)])

private theorem int_toBytes4_getD (x : BitVec 32) :
    Int.toBytes 4 x.toInt =
      [(Int.toBytes 4 x.toInt).getD 0 0, (Int.toBytes 4 x.toInt).getD 1 0,
       (Int.toBytes 4 x.toInt).getD 2 0, (Int.toBytes 4 x.toInt).getD 3 0] := rfl

private theorem flatMap_toBytes4_eq_map (w : Nat → BitVec 32) :
    ∀ n : Nat,
      (List.range n).flatMap (fun i => Int.toBytes 4 (w i).toInt) =
        (List.range (4 * n)).map (stfWordBytes w) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, show 4 * (m + 1) = 4 * m + 4 by omega,
        List.range_add, List.map_append]
    congr 1
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, stfWordBytes]
    have h0 : (4 * m + 0) / 4 = m ∧ (4 * m + 0) % 4 = 0 := by omega
    have h1 : (4 * m + 1) / 4 = m ∧ (4 * m + 1) % 4 = 1 := by omega
    have h2 : (4 * m + 2) / 4 = m ∧ (4 * m + 2) % 4 = 2 := by omega
    have h3 : (4 * m + 3) / 4 = m ∧ (4 * m + 3) % 4 = 3 := by omega
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    exact int_toBytes4_getD (w m)

theorem stfWordRegionV2_eq_byteRegionV2 (base : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base n w).asSep =
      (CryptoRegionV2.byte base (4 * n) (stfWordBytes w)).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At base)) (flatMap_toBytes4_eq_map w n)

private theorem flatMap_bytesWord_eq_map (bs : Nat → UInt8) :
    ∀ n : Nat,
      (List.range n).flatMap (fun i => Int.toBytes 4 (stfBytesWord bs i).toInt) =
        (List.range (4 * n)).map bs := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, show 4 * (m + 1) = 4 * m + 4 by omega,
        List.range_add, List.map_append]
    congr 1
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    unfold stfBytesWord; rw [BitVec.toInt_ofInt]
    exact Int.toBytes_bmod_ofBytes 4 _ rfl

theorem stfByteRegionV2_eq_wordRegionV2 (base : BitVec 32) (n : Nat) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base (4 * n) bs).asSep =
      (CryptoRegionV2.word base n (stfBytesWord bs)).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun l : List UInt8 => Eq (l.At base)) (flatMap_bytesWord_eq_map bs n).symm

private theorem stfBytesWord_wordBytes (w : Nat → BitVec 32) (i : Nat) :
    stfBytesWord (stfWordBytes w) i = w i := by
  unfold stfBytesWord stfWordBytes
  have h0 : (4 * i) / 4 = i ∧ (4 * i) % 4 = 0 := by omega
  have h1 : (4 * i + 1) / 4 = i ∧ (4 * i + 1) % 4 = 1 := by omega
  have h2 : (4 * i + 2) / 4 = i ∧ (4 * i + 2) % 4 = 2 := by omega
  have h3 : (4 * i + 3) / 4 = i ∧ (4 * i + 3) % 4 = 3 := by omega
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ← int_toBytes4_getD (w i)]
  exact BitVec.ofInt_ofBytes_toBytes 32 4 rfl (w i)

private theorem bv32_ff_lt8 : ∀ i < 8, (0xff#32 : BitVec 32).getLsbD i = true := by decide
private theorem bv32_ff_ge8 : ∀ i < 32, ¬(i < 8) → (0xff#32 : BitVec 32).getLsbD i = false := by
  decide
private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) hi))

private theorem getLsbD_ushr (x : BitVec 32) (k i : Nat) :
    (x.ushiftRight k).getLsbD i = x.getLsbD (k + i) := by
  change (x >>> k).getLsbD i = x.getLsbD (k + i)
  rw [BitVec.getLsbD_ushiftRight]

private theorem u8_zext32_getLsbD (b : UInt8) (i : Nat) :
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
    let v (r : Nat) := (stfWordBytes w (4 * k + r)).toBitVec.zeroExtend 32
    w k = v 0 ||| (v 1 <<< 8) ||| (v 2 <<< 16) ||| (v 3 <<< 24) := by
  intro v
  have h := stfBytesWord_wordBytes w k; unfold stfBytesWord at h
  rw [show 4 * k = 4 * k + 0 from (Nat.add_zero _).symm] at h
  rw [← h]; exact ofInt_ofBytes4_eq_or _ _ _ _

private theorem wordBytes_shr_and (w : Nat → BitVec 32) (k : Nat) :
    (stfWordBytes w (4 * k + 0)).toBitVec.zeroExtend 32 = w k &&& 0xff#32 ∧
    (stfWordBytes w (4 * k + 1)).toBitVec.zeroExtend 32 = (w k).ushiftRight 8 &&& 0xff#32 ∧
    (stfWordBytes w (4 * k + 2)).toBitVec.zeroExtend 32 = (w k).ushiftRight 16 &&& 0xff#32 ∧
    (stfWordBytes w (4 * k + 3)).toBitVec.zeroExtend 32 = (w k).ushiftRight 24 := by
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

private theorem aligned4_add3_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (b + 3#32) &&& 3#32 = 3#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

private theorem aligned4_add_odd_and1 {b c : BitVec 32}
    (h4 : b.toNat % 4 = 0) (hc : c.toNat % 2 = 1) : (b + c) &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; have hcl := c.isLt; omega

private theorem aligned4_or_lt4 {b c : BitVec 32}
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

theorem stfRunMcExact (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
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

theorem stfEvAg {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hEq : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hEq

private theorem cal12_of_agrees_h {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) :
    cal12OfRf rf = ⟨(cr.get .s0).eval, (cr.get .s1).eval, (cr.get .s2).eval, (cr.get .s3).eval,
      (cr.get .s4).eval, (cr.get .s5).eval, (cr.get .s6).eval, (cr.get .s7).eval,
      (cr.get .s8).eval, (cr.get .s9).eval, (cr.get .s10).eval, (cr.get .s11).eval⟩ :=
  CurveCal12.ext (h .s0).1 (h .s1).1 (h .s2).1 (h .s3).1 (h .s4).1 (h .s5).1
    (h .s6).1 (h .s7).1 (h .s8).1 (h .s9).1 (h .s10).1 (h .s11).1

theorem stfC12Ag {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) {c : CurveCal12}
    (hEq : CurveCal12.mk (cr.get .s0).eval (cr.get .s1).eval (cr.get .s2).eval (cr.get .s3).eval
      (cr.get .s4).eval (cr.get .s5).eval (cr.get .s6).eval (cr.get .s7).eval
      (cr.get .s8).eval (cr.get .s9).eval (cr.get .s10).eval (cr.get .s11).eval = c) :
    cal12OfRf rf = c := (cal12_of_agrees_h h).trans hEq

private theorem word1_valid_add {base : BitVec 32} (off : Nat) (w : Nat → BitVec 32)
    (hAl : base.toNat % 4 = 0) (hOffAl : off % 4 = 0) (hWrap : base.toNat + off + 4 ≤ 2 ^ 32) :
    (CryptoRegionV2.word (base + BitVec.ofNat 32 off) 1 w).Valid := by
  dsimp only [CryptoRegionV2.Valid]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 32)]
  exact ⟨by omega, by omega⟩

private theorem byte4_valid_add {base : BitVec 32} (off : Nat) (bs : Nat → UInt8)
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
private theorem mc_unaligned_loop (env : MmioEnv 32)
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

/-! ## 1. Pure Byte, Word, `ct_eq`, High-Bit, Unpack, & V1↔V2 Memory Helpers -/

theorem u8_zext_trunc_id_stf (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.zeroExtend 32).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq; change ((b.toBitVec.setWidth 32).setWidth 8) = b.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem highBit_lt128_eq (b : UInt8) :
    ((if (b.toBitVec.signExtend 32).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if b.toNat < 128 then 1#32 else 0#32 := by
  rcases b with ⟨v⟩
  change ((if (v.signExtend 32).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
    if v.toNat < 128 then 1#32 else 0#32
  revert v; decide

private theorem ct_eq_bv8 (x : BitVec 8) :
    let d := x.zeroExtend 32
    ((if (((d ||| (0#32 - d)) <<< 24).sshiftRight 24).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if x = 0#8 then 1#32 else 0#32 := by
  revert x; decide

theorem ct_eq_byte_eq (b1 b2 : UInt8) :
    let d := b1.toBitVec.zeroExtend 32 ^^^ b2.toBitVec.zeroExtend 32
    ((if (((d ||| (0#32 - d)) <<< 24).sshiftRight 24).slt 0#32 then 1#32 else 0#32) ^^^ 1#32) =
      if b1 = b2 then 1#32 else 0#32 := by
  intro d
  have hD : d = (b1.toBitVec ^^^ b2.toBitVec).zeroExtend 32 := by
    dsimp only [d]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((b1.toBitVec.setWidth 32) ^^^ (b2.toBitVec.setWidth 32)).getLsbD i =
      ((b1.toBitVec ^^^ b2.toBitVec).setWidth 32).getLsbD i
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [hD, ct_eq_bv8 (b1.toBitVec ^^^ b2.toBitVec)]
  by_cases hEq : b1 = b2
  · subst hEq; simp
  · have hNe : (b1.toBitVec ^^^ b2.toBitVec) ≠ 0#8 := by
      intro hz; apply hEq; apply UInt8.eq_of_toBitVec_eq
      have h1 : b1.toBitVec ^^^ (b1.toBitVec ^^^ b2.toBitVec) = b1.toBitVec ^^^ 0#8 :=
        congrArg (b1.toBitVec ^^^ ·) hz
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at h1
      exact h1.symm
    simp [hEq, hNe]

theorem unpack4_eq_bytesWord (b0 b1 b2 b3 : UInt8) :
    ((((0#32 ||| (b0.toBitVec.zeroExtend 32 <<< 0)) |||
       (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)) |||
     (b3.toBitVec.zeroExtend 32 <<< 24)) =
      BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) := by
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
    have h1' := Nat.mul_le_mul_left u.toNat hpow
    have := u.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
  have h0z : (0#32 ||| (b0.toBitVec.zeroExtend 32 <<< 0)) = b0.toBitVec.zeroExtend 32 := by simp
  rw [h0z]
  have hD1 : b0.toBitVec.zeroExtend 32 &&& (b1.toBitVec.zeroExtend 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 8 <;> simp [h]
  have hD2 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) &&&
      (b2.toBitVec.zeroExtend 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 16 <;> simp [h, show ¬(i < 16) → ¬(i < 8) by omega,
      show ¬(i < 16) → ¬(i - 8 < 8) by omega]
  have hD3 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)) &&& (b3.toBitVec.zeroExtend 32 <<< 24) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               u8_zext32_getLsbD, BitVec.getLsbD_zero]
    by_cases h : i < 24 <;> simp [h, show ¬(i < 24) → ¬(i < 8) by omega,
      show ¬(i < 24) → ¬(i - 8 < 8) by omega, show ¬(i < 24) → ¬(i - 16 < 8) by omega]
  have he1 : (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 := by
    rw [hOr _ _ hD1 (by rw [hz, hsh b1 8 (by decide)]; omega), hz, hsh b1 8 (by decide)]
  have he2 : ((b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8)) |||
      (b2.toBitVec.zeroExtend 32 <<< 16)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 := by
    rw [hOr _ _ hD2 (by rw [he1, hsh b2 16 (by decide)]; omega), he1, hsh b2 16 (by decide)]
  rw [hOr _ _ hD3 (by rw [he2, hsh b3 24 (by decide)]; omega), he2, hsh b3 24 (by decide)]

theorem bytesWord_toNat_eq (bs : Nat → UInt8) (k : Nat) :
    (stfBytesWord bs k).toNat =
      (bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 2 ^ 8 +
      (bs (4 * k + 2)).toNat * 2 ^ 16 + (bs (4 * k + 3)).toNat * 2 ^ 24 := by
  unfold stfBytesWord
  have hOf : Int.ofBytes [bs (4 * k), bs (4 * k + 1), bs (4 * k + 2), bs (4 * k + 3)] =
      (((bs (4 * k)).toNat + (bs (4 * k + 1)).toNat * 2 ^ 8 +
        (bs (4 * k + 2)).toNat * 2 ^ 16 + (bs (4 * k + 3)).toNat * 2 ^ 24 : Nat) : Int) := by
    change (((0 * 256 + ((bs (4 * k + 3)).toNat : Int)) * 256 +
      ((bs (4 * k + 2)).toNat : Int)) * 256 + ((bs (4 * k + 1)).toNat : Int)) * 256 +
      ((bs (4 * k)).toNat : Int) = _
    omega
  rw [hOf, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have h0 := (bs (4 * k)).toNat_lt; have h1 := (bs (4 * k + 1)).toNat_lt
  have h2 := (bs (4 * k + 2)).toNat_lt; have h3 := (bs (4 * k + 3)).toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

theorem leBytesToNat_32_eq_words8 (bs : Nat → UInt8) :
    leBytesToNat ((List.range 32).map bs) =
      (stfBytesWord bs 0).toNat + (stfBytesWord bs 1).toNat * 2 ^ 32 +
      (stfBytesWord bs 2).toNat * 2 ^ 64 + (stfBytesWord bs 3).toNat * 2 ^ 96 +
      (stfBytesWord bs 4).toNat * 2 ^ 128 + (stfBytesWord bs 5).toNat * 2 ^ 160 +
      (stfBytesWord bs 6).toNat * 2 ^ 192 + (stfBytesWord bs 7).toNat * 2 ^ 224 := by
  have hStep : ∀ (b0 b1 b2 b3 : UInt8) (rest : List UInt8),
      leBytesToNat (b0 :: b1 :: b2 :: b3 :: rest) =
        (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) +
          leBytesToNat rest * 2 ^ 32 := by
    intro b0 b1 b2 b3 rest; simp only [leBytesToNat]
    have h1 : 256 = 2 ^ 8 := rfl
    omega
  have hR32 : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hR32]
  simp only [List.map_cons, List.map_nil, hStep]
  rw [show leBytesToNat [] = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  have hD : ∀ (a b c : Nat), (a + b * 2 ^ 32) * 2 ^ c = a * 2 ^ c + b * 2 ^ (32 + c) := by
    intro a b c; rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  have hD1 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 32 = a * 2 ^ 32 + b * 2 ^ 64 := hD a b 32
  have hD2 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 64 = a * 2 ^ 64 + b * 2 ^ 96 := hD a b 64
  have hD3 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 96 = a * 2 ^ 96 + b * 2 ^ 128 := hD a b 96
  have hD4 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 128 = a * 2 ^ 128 + b * 2 ^ 160 := hD a b 128
  have hD5 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 160 = a * 2 ^ 160 + b * 2 ^ 192 := hD a b 160
  have hD6 (a b : Nat) : (a + b * 2 ^ 32) * 2 ^ 192 = a * 2 ^ 192 + b * 2 ^ 224 := hD a b 192
  rw [hD1, hD2, hD3, hD4, hD5, hD6]
  simp only [bytesWord_toNat_eq]
  ac_rfl

theorem cryptoMemV2_eq_v1_wbw {b0 b1 b2 : BitVec 32} {n0 n1 n2 : Nat}
    {w0 : Nat → BitVec 32} {bs1 : Nat → UInt8} {w2 : Nat → BitVec 32}
    {frame : Mem 32 → Prop} {dmem : Mem 32} :
    (CryptoMem.mk (.word b0 n0 w0) (.byte b1 n1 bs1) (.word b2 n2 w2)).Matches frame dmem ↔
      (CryptoMemV2.mk (.word b0 n0 w0) (.byte b1 n1 bs1) (.word b2 n2 w2)
        .empty .empty .empty).Matches frame dmem := by
  unfold CryptoMem.Matches CryptoMemV2.Matches CryptoMemV2.asSep
    CryptoRegion.Valid CryptoRegionV2.Valid CryptoRegion.asSep CryptoRegionV2.asSep
    CryptoRegion.toBytes CryptoRegionV2.toBytes CryptoRegion.base CryptoRegionV2.base
  simp only [Std.ExtHashMap.sep_emp, true_and]

private theorem u8_eq_of_zext32_eq {a b : UInt8}
    (h : a.toBitVec.zeroExtend 32 = b.toBitVec.zeroExtend 32) : a = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  rw [u8_zext32_getLsbD, u8_zext32_getLsbD] at h1; simpa [hi] using h1

private theorem getLsbD_ushr32 (x : BitVec 32) (k i : Nat) :
    (x.ushiftRight k).getLsbD i = x.getLsbD (k + i) := by
  change (x >>> k).getLsbD i = x.getLsbD (k + i); rw [BitVec.getLsbD_ushiftRight]

theorem wordBytes_shift24_or_shl8 (a b : BitVec 32) :
    let w : Nat → BitVec 32 := fun _ => a.ushiftRight 24 ||| (b <<< 8)
    stfWordBytes w 0 = stfWordBytes (fun _ => a) 3 ∧
    stfWordBytes w 1 = stfWordBytes (fun _ => b) 0 ∧
    stfWordBytes w 2 = stfWordBytes (fun _ => b) 1 ∧
    stfWordBytes w 3 = stfWordBytes (fun _ => b) 2 := by
  intro w
  have hw := wordBytes_shr_and w 0
  have ha := wordBytes_shr_and (fun _ => a) 0
  have hb := wordBytes_shr_and (fun _ => b) 0
  have hff8 : ∀ i < 8, (0xff#32 : BitVec 32).getLsbD i = true := by decide
  have hffge : ∀ i < 32, ¬(i < 8) → (0xff#32 : BitVec 32).getLsbD i = false := by decide
  refine ⟨u8_eq_of_zext32_eq ?_, u8_eq_of_zext32_eq ?_, u8_eq_of_zext32_eq ?_,
    u8_eq_of_zext32_eq ?_⟩
  · rw [hw.1, ha.2.2.2]; dsimp only [w]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_ushr32, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · simp [h8, hff8 i h8]
    · simp [hffge i hi h8]
      have hge32 : 32 ≤ 24 + i := by omega
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt
        (Nat.pow_le_pow_right (by decide) hge32))
  · rw [hw.2.1, hb.1]; dsimp only [w]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr32, BitVec.getLsbD_or, getLsbD_ushr32,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    by_cases h8 : i < 8
    · have hge32 : 32 ≤ 24 + (8 + i) := by omega
      have ha0 : a.getLsbD (24 + (8 + i)) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt
          (Nat.pow_le_pow_right (by decide) hge32))
      simp [hff8 i h8, ha0, show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega]
    · simp [hffge i hi h8]
  · rw [hw.2.2.1, hb.2.1]; dsimp only [w]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_ushr32, BitVec.getLsbD_or, getLsbD_ushr32,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, getLsbD_ushr32]
    by_cases h8 : i < 8
    · have hge32 : 32 ≤ 24 + (16 + i) := by omega
      have ha0 : a.getLsbD (24 + (16 + i)) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt
          (Nat.pow_le_pow_right (by decide) hge32))
      simp [hff8 i h8, ha0, show 16 + i < 32 by omega, show ¬(16 + i < 8) by omega,
        show 16 + i - 8 = 8 + i by omega]
    · simp [hffge i hi h8]
  · rw [hw.2.2.2, hb.2.2.1]; dsimp only [w]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_ushr32, BitVec.getLsbD_or, getLsbD_ushr32, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_and, getLsbD_ushr32]
    by_cases h8 : i < 8
    · have hge32 : 32 ≤ 24 + (24 + i) := by omega
      have ha0 : a.getLsbD (24 + (24 + i)) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt
          (Nat.pow_le_pow_right (by decide) hge32))
      simp [hff8 i h8, ha0, show 24 + i < 32 by omega, show ¬(24 + i < 8) by omega,
        show 24 + i - 8 = 16 + i by omega]
    · have hge1 : 32 ≤ 24 + (24 + i) := by omega
      have ha0 : a.getLsbD (24 + (24 + i)) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt
          (Nat.pow_le_pow_right (by decide) hge1))
      simp [hffge i hi h8, ha0, show ¬(24 + i < 32) by omega]

theorem wordBytes_final64_eq (w14 w15 : BitVec 32) :
    let b0 := stfWordBytes (fun _ => w15) 0
    let b1 := stfWordBytes (fun _ => w15) 1
    let b2 := stfWordBytes (fun _ => w15) 2
    w14.ushiftRight 24 |||
      ((((b1.toBitVec.zeroExtend 32 <<< 8) |||
        ((b2.toBitVec.zeroExtend 32 <<< 16) ||| b0.toBitVec.zeroExtend 32)) <<< 8)) =
      w14.ushiftRight 24 ||| (w15 <<< 8) := by
  intro b0 b1 b2; congr 1
  have hb := wordBytes_shr_and (fun _ => w15) 0
  have hff8 : ∀ i < 8, (0xff#32 : BitVec 32).getLsbD i = true := by decide
  have hffge : ∀ i < 32, ¬(i < 8) → (0xff#32 : BitVec 32).getLsbD i = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h8 : i < 8
  · simp [h8]
  · simp only [hi, h8, decide_true, decide_false, Bool.not_false, Bool.true_and]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    dsimp only [b0, b1, b2]
    rw [hb.1, hb.2.1, hb.2.2.1]
    simp only [BitVec.getLsbD_and, getLsbD_ushr32]
    by_cases h16 : i < 16
    · simp [show i - 8 < 8 by omega, show i - 8 < 16 by omega, hff8 (i - 8) (by omega)]
    · by_cases h24 : i < 24
      · simp [show ¬(i - 8 < 8) by omega, show i - 8 < 16 by omega, show i - 8 < 32 by omega,
          hff8 (i - 8 - 8) (by omega), show 8 + (i - 8 - 8) = i - 8 by omega]
        intro h _; exact h
      · simp [show ¬(i - 8 < 8) by omega, show ¬(i - 8 < 16) by omega, show i - 8 < 32 by omega,
          hff8 (i - 8 - 16) (by omega), hffge (i - 8 - 8) (by omega) (by omega),
          show 16 + (i - 8 - 16) = i - 8 by omega]
        intro h _; exact h

theorem aligned4_neg_add1_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (0#32 - (b + 1#32)) &&& 3#32 = 3#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_add,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (3#32 : BitVec 32).toNat = 3 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

/-! ## 2. Unaligned `memcpy(dstBase + 1, srcBase, 64)` (`0x6001_3df4`, ZERO `.LH`/`.SH`) -/

private abbrev M64Tr := List (BitVec 32 × Nat × Operation)
private noncomputable def tr_m64_entry : M64Tr := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0x0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116)),
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_m64_al : M64Tr := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_m64_h1 : M64Tr := [
  (0x60013e82#32, 2, .ADD .a4 .x0 .a6), (0x60013e84#32, 2, .ADD .a3 .x0 .a0),
  (0x60013e86#32, 2, .ADD .a5 .x0 .a1), (0x60013e88#32, 4, .LBU .a7 ⟨.a5, (.int64 0)⟩),
  (0x60013e8c#32, 2, .ADDI .a4 .a4 (.int64 (-1))), (0x60013e8e#32, 4, .SB .a7 ⟨.a3, (.int64 0)⟩),
  (0x60013e92#32, 2, .ADDI .a3 .a3 (.int64 1)), (0x60013e94#32, 2, .ADDI .a5 .a5 (.int64 1))]
private noncomputable def tr_m64_hb : M64Tr := [
  (0x60013e88#32, 4, .LBU .a7 ⟨.a5, (.int64 0)⟩),
  (0x60013e8c#32, 2, .ADDI .a4 .a4 (.int64 (-1))), (0x60013e8e#32, 4, .SB .a7 ⟨.a3, (.int64 0)⟩),
  (0x60013e92#32, 2, .ADDI .a3 .a3 (.int64 1)), (0x60013e94#32, 2, .ADDI .a5 .a5 (.int64 1))]
private noncomputable def tr_m64_mid : M64Tr := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_m64_u01 : M64Tr := [
  (0x60013ef4#32, 2, .ADDI .a6 .x0 (.int64 0)), (0x60013ef6#32, 2, .ADDI .a5 .x0 (.int64 4)),
  (0x60013ef8#32, 2, .SW .x0 ⟨.sp, (.int64 8)⟩), (0x60013efa#32, 4, .SUB .t2 .a5 .a2),
  (0x60013efe#32, 4, .ADDI .t0 .sp (.int64 8)), (0x60013f02#32, 4, .ANDI .t1 .t2 (.int64 1)),
  (0x60013f06#32, 4, .OR .t0 .t0 .a2)]
private noncomputable def tr_m64_u2 : M64Tr := [
  (0x60013f58#32, 4, .LBU .a5 ⟨.s0, (.int64 0)⟩), (0x60013f5c#32, 4, .SB .a5 ⟨.t0, (.int64 0)⟩),
  (0x60013f60#32, 2, .ADDI .a6 .x0 (.int64 1)), (0x60013f62#32, 4, .ANDI .a5 .t2 (.int64 2))]
private noncomputable def tr_m64_u4 : M64Tr := [
  (0x60013f14#32, 2, .LW .t4 ⟨.sp, (.int64 8)⟩), (0x60013f16#32, 4, .SLLI .a6 .a2 3),
  (0x60013f1a#32, 4, .ADDI .a5 .t6 (.int64 4)), (0x60013f1e#32, 4, .SUB .t5 .s0 .a2)]
private noncomputable def tr_m64_lpre : M64Tr := [
  (0x60013f26#32, 4, .SUB .a5 .x0 .a6), (0x60013f2a#32, 4, .ANDI .t3 .a5 (.int64 24))]
private noncomputable def tr_m64_f0 : M64Tr := [
  (0x60013f56#32, 2, .JAL .x0 (.int64 56)), (0x60013f8e#32, 4, .SB .x0 ⟨.sp, (.int64 4)⟩),
  (0x60013f92#32, 2, .ADDI .a5 .x0 (.int64 1)), (0x60013f94#32, 4, .SB .x0 ⟨.sp, (.int64 2)⟩)]
private noncomputable def tr_m64_f1 : M64Tr := [
  (0x60013fa6#32, 4, .LBU .a5 ⟨.t2, (.int64 4)⟩), (0x60013faa#32, 4, .LBU .t3 ⟨.t2, (.int64 5)⟩),
  (0x60013fae#32, 2, .ADDI .t4 .x0 (.int64 2)), (0x60013fb0#32, 4, .SB .a5 ⟨.sp, (.int64 4)⟩),
  (0x60013fb4#32, 2, .SLLI .t3 .t3 8), (0x60013fb6#32, 4, .ADDI .a2 .sp (.int64 2)),
  (0x60013fba#32, 4, .ANDI .a1 .s0 (.int64 1))]
private noncomputable def tr_m64_f2 : M64Tr := [
  (0x60013fc4#32, 2, .ADD .t2 .t2 .t4), (0x60013fc6#32, 4, .LBU .a1 ⟨.t2, (.int64 4)⟩),
  (0x60013fca#32, 4, .SB .a1 ⟨.a2, (.int64 0)⟩), (0x60013fce#32, 4, .LBU .a2 ⟨.sp, (.int64 2)⟩),
  (0x60013fd2#32, 4, .LBU .a5 ⟨.sp, (.int64 4)⟩), (0x60013fd6#32, 2, .SLLI .a2 .a2 16),
  (0x60013fd8#32, 2, .OR .a2 .a2 .a5), (0x60013fda#32, 4, .SRL .a1 .t0 .a6),
  (0x60013fde#32, 4, .SUB .a5 .x0 .a6), (0x60013fe2#32, 4, .OR .a2 .t3 .a2),
  (0x60013fe6#32, 2, .ANDI .a5 .a5 (.int64 24)), (0x60013fe8#32, 4, .SLL .a2 .a2 .a5),
  (0x60013fec#32, 2, .OR .a1 .a1 .a2), (0x60013fee#32, 4, .SW .a1 ⟨.t1, (.int64 0)⟩),
  (0x60013ff2#32, 4, .ADD .a1 .s0 .a4), (0x60013ff6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013ffa#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_m64_tb : M64Tr := [
  (0x60013ede#32, 4, .LBU .a4 ⟨.a1, (.int64 0)⟩), (0x60013ee2#32, 2, .ADDI .a2 .a2 (.int64 (-1))),
  (0x60013ee4#32, 4, .SB .a4 ⟨.a3, (.int64 0)⟩), (0x60013ee8#32, 2, .ADDI .a3 .a3 (.int64 1)),
  (0x60013eea#32, 2, .ADDI .a1 .a1 (.int64 1))]
private noncomputable def tr_m64_epi : M64Tr := [
  (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩), (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_m64_entry : boot0CheckTrace tr_m64_entry := by decide
private theorem chk_m64_al : boot0CheckTrace tr_m64_al := by decide
private theorem chk_m64_h1 : boot0CheckTrace tr_m64_h1 := by decide
private theorem chk_m64_hb : boot0CheckTrace tr_m64_hb := by decide
private theorem chk_m64_mid : boot0CheckTrace tr_m64_mid := by decide
private theorem chk_m64_u01 : boot0CheckTrace tr_m64_u01 := by decide
private theorem chk_m64_u2 : boot0CheckTrace tr_m64_u2 := by decide
private theorem chk_m64_u4 : boot0CheckTrace tr_m64_u4 := by decide
private theorem chk_m64_lpre : boot0CheckTrace tr_m64_lpre := by decide
private theorem chk_m64_f0 : boot0CheckTrace tr_m64_f0 := by decide
private theorem chk_m64_f1 : boot0CheckTrace tr_m64_f1 := by decide
private theorem chk_m64_f2 : boot0CheckTrace tr_m64_f2 := by decide
private theorem chk_m64_tb : boot0CheckTrace tr_m64_tb := by decide
private theorem chk_m64_epi : boot0CheckTrace tr_m64_epi := by decide

private abbrev fd := boot0FetchDecode
private theorem dm64_3e6e : fd 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) := by decide
private theorem dm64_3e7e : fd 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) := by decide
private theorem dm64_3e96 : fd 0x60013e96#32 = some (2, ⟨.BNE .a4 .x0 (.int64 (-14))⟩) := by decide
private theorem dm64_3eac : fd 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) := by decide
private theorem dm64_3f0a : fd 0x60013f0a#32 = some (4, ⟨.BNE .t1 .x0 (.int64 78)⟩) := by decide
private theorem dm64_3f66 : fd 0x60013f66#32 = some (2, ⟨.BEQ .a5 .x0 (.int64 (-82))⟩) := by decide
private theorem dm64_3f22 : fd 0x60013f22#32 = some (4, ⟨.BGEU .a5 .a3 (.int64 102)⟩) := by decide
private theorem dm64_3f98 : fd 0x60013f98#32 = some (4, ⟨.BNE .a2 .a5 (.int64 14)⟩) := by decide
private theorem dm64_3fbe : fd 0x60013fbe#32 = some (2, ⟨.BNE .a1 .x0 (.int64 6)⟩) := by decide
private theorem dm64_3ffe :
    fd 0x60013ffe#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 (-288))⟩) := by decide
private theorem dm64_3eec : fd 0x60013eec#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-14))⟩) := by decide
private theorem dm64_ret : fd 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem sep_ac_m64 {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

private theorem c12S0_m64 {c1 c2 : CurveCal12} (s0' : BitVec 32) (h : c1 = c2) :
    CurveCal12.mk s0' c1.s1 c1.s2 c1.s3 c1.s4 c1.s5 c1.s6 c1.s7 c1.s8 c1.s9 c1.s10 c1.s11 =
    ⟨s0', c2.s1, c2.s2, c2.s3, c2.s4, c2.s5, c2.s6, c2.s7, c2.s8, c2.s9, c2.s10, c2.s11⟩ := by
  subst h; rfl

private theorem sp4_split_m64 (spBase : BitVec 32) (stackW : Nat → BitVec 32) :
    (CryptoRegionV2.word spBase 4 stackW).asSep =
      (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep := by
  rw [wordRegionV2_split_at spBase 2 2 stackW (by decide),
      wordRegionV2_split_at (spBase + BitVec.ofNat 32 (4 * 2)) 1 1
        (fun i => stackW (2 + i)) (by decide)]
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
      show spBase + 8#32 + BitVec.ofNat 32 (4 * 1) = spBase + 12#32 by rw [BitVec.add_assoc]; rfl,
      stfWordRegionV2_eq_byteRegionV2 spBase 2 stackW,
      show (fun i => stackW (2 + (1 + i))) = fun i => stackW (3 + i) from
        funext fun i => by congr 1; omega]
  ac_rfl

private theorem word0_to_byte4_zero_m64 (b : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word b 1 (fun j => if j == 0 then 0#32 else w j)).asSep =
      (CryptoRegionV2.byte b 4 (fun _ => 0)).asSep := by
  rw [wordRegionV2_congr _ 1 _ (fun _ => 0#32) (fun j hj => by
    have : j = 0 := by omega
    subst this; rfl), stfWordRegionV2_eq_byteRegionV2]; rfl

private theorem glue2_m64 {b : BitVec 32} {n1 n2 : Nat} (w1 w2 : Nat → BitVec 32)
    (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word b n1 w1).asSep ⋆
        (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word b (n1 + n2) w).asSep := by
  refine ⟨fun i => if i < n1 then w1 i else w2 (i - n1), ?_⟩
  rw [wordRegionV2_split_at b n1 n2 _ hSz]
  congr 1
  · exact wordRegionV2_congr b n1 _ _ (fun i hi => by simp [hi])
  · exact wordRegionV2_congr _ n2 _ _ (fun i _ => by simp [show ¬(n1 + i < n1) by omega])

private theorem mc64_to1_pre (env : MmioEnv 32) (st : MmioState 32) (frMain : Mem 32 → Prop)
    (spBase dstBase srcBase ra : BitVec 32) (stackW srcW : Nat → BitVec 32)
    (dstInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 1#32)
    (hA1 : st.mach.data.regs.get .a1 = srcBase) (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpW : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstW : dstBase.toNat + 65 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcW : srcBase.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).asSep ⋆
      (CryptoRegionV2.byte dstBase 4 dstInit).asSep ⋆
      (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).asSep ⋆ frMain) :
    let rf0 := st.mach.data.regs
    let dst0 : Nat → UInt8 := fun j =>
      if j == 3 then stfWordBytes srcW 2 else if j == 2 then stfWordBytes srcW 1
      else if j == 1 then stfWordBytes srcW 0 else dstInit j
    let spB8 : Nat → UInt8 := fun j => if j == 3 then stfWordBytes srcW 3 else 0
    ∃ (k : Nat) (stL : MmioState 32),
      Boot0Steps env k st stL ∧ stL.mmioLog = st.mmioLog ∧ stL.mach.pc = pc64 0x60013f2e#32 ∧
      stL.mach.data.regs.get .ra = ra ∧ stL.mach.data.regs.get .sp = spBase ∧
      stL.mach.data.regs.get .a2 = 3#32 ∧ stL.mach.data.regs.get .a3 = dstBase + 64#32 ∧
      stL.mach.data.regs.get .a4 = 60#32 ∧ stL.mach.data.regs.get .a6 = 24#32 ∧
      stL.mach.data.regs.get .a7 = 61#32 ∧ stL.mach.data.regs.get .t3 = 8#32 ∧
      stL.mach.data.regs.get .t4 = stfBytesWord spB8 0 ∧
      stL.mach.data.regs.get .t5 = srcBase ∧ stL.mach.data.regs.get .t6 = dstBase + 4#32 ∧
      cal12OfRf stL.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
        rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ ∧
      (stL.mach.data.dmem =⋆
        (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => stfBytesWord spB8 0)).asSep ⋆
        (CryptoRegionV2.word (spBase + 12#32) 1
          (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep ⋆
        (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).asSep ⋆
        (CryptoRegionV2.byte dstBase 4 dst0).asSep ⋆
        (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).asSep ⋆ frMain) := by
  intro rf0 dst0 spB8
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pSp8 := (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).asSep
  let pDst0 := (CryptoRegionV2.byte dstBase 4 dstInit).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).asSep
  have hVSp12 : (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  have hVSp8 : (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).Valid :=
    word1_valid_add 8 _ hSpAl (by decide) (by omega)
  have hVDst0 : (CryptoRegionV2.byte dstBase 4 dstInit).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hVSrc0 : (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  -- 1. entry..3e6e + BLTU(not taken) + al..3e7e + BGEU(not taken)
  let m0 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun i => stackW (3 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 :=
    ⟨.word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 (spBase + 12#32) 4#32), (.a0, .val (dstBase + 1#32)),
     (.a1, .val srcBase), (.a2, .val 64#32), (.ra, .val ra), (.s0, .val (rf0.get .s0))]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ := stfRunMcExact env tr_m64_entry chk_m64_entry
    hPc hAg0 (cryptoMemV2_mk1_matches (frame := pSp8 ⋆ pSpB8 ⋆ pDst0 ⋆ pSrc0 ⋆ frMain) hVSp12
      (sep_ac_m64 (by dsimp only [pSp8, pSpB8, pDst0, pSrc0]; ac_rfl) hMem)) 0x60013e6e#32 m1 rfl
  have hEq1 := Option.some.inj hT1
  obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_bltu env hPc1 dm64_3e6e (by decide)
  have hBr2 : (st1.mach.data.regs.get .a2).ult (st1.mach.data.regs.get .a3) = false := by
    rw [stfEvAg hR1 .a2 (by rw [← hEq1]; try rfl), stfEvAg hR1 .a3 (by rw [← hEq1]; try rfl)]; rfl
  simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hPc2
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hM3⟩ :=
    stfRunMcExact env tr_m64_al chk_m64_al hPc2 (by rw [hR2]; exact hR1) (by rw [hD2]; exact hM1)
      0x60013e7e#32 m1 (by rw [← hEq1]; try rfl)
  rw [← hEq1] at hT3; have hEq3 := Option.some.inj hT3
  have hA6_3 : st3.mach.data.regs.get .a6 = 3#32 :=
    (stfEvAg hR3 .a6 (v := (0#32 - (dstBase + 1#32)) &&& 3#32)
      (by rw [← hEq3]; try rfl)).trans (aligned4_neg_add1_and3 hDstAl)
  have hT6_3 : st3.mach.data.regs.get .t6 = dstBase + 4#32 :=
    (stfEvAg hR3 .t6 (v := (dstBase + 1#32) + ((0#32 - (dstBase + 1#32)) &&& 3#32))
      (by rw [← hEq3]; try rfl)).trans (by
        rw [aligned4_neg_add1_and3 hDstAl, BitVec.add_assoc]; rfl)
  have hA0_3 : st3.mach.data.regs.get .a0 = dstBase + 1#32 :=
    stfEvAg hR3 .a0 (by rw [← hEq3]; try rfl)
  have hA1_3 : st3.mach.data.regs.get .a1 = srcBase := stfEvAg hR3 .a1 (by rw [← hEq3]; try rfl)
  have hA2_3 : st3.mach.data.regs.get .a2 = 64#32 := stfEvAg hR3 .a2 (by rw [← hEq3]; try rfl)
  have hRa3 : st3.mach.data.regs.get .ra = ra := stfEvAg hR3 .ra (by rw [← hEq3]; try rfl)
  have hSp3 : st3.mach.data.regs.get .sp = spBase :=
    (stfEvAg hR3 .sp (v := (spBase + 12#32) + (4#32 + (-16#32))) (by rw [← hEq3]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hCal3 : cal12OfRf st3.mach.data.regs = cal12OfRf rf0 :=
    stfC12Ag hR3 (by rw [← hEq3]; try rfl)
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_bgeu env hPc3 dm64_3e7e (by decide)
  have hBr4 : (st3.mach.data.regs.get .a0).ult (st3.mach.data.regs.get .t6) = true := by
    rw [hA0_3, hT6_3, BitVec.ult, BitVec.toNat_add, BitVec.toNat_add,
        show (1#32 : BitVec 32).toNat = 1 from rfl, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc4
  -- 2. 3-byte prefix loop (h1 + BNE + hb + BNE + hb + BNE(fall)) + mid..3eac + BNE(taken)
  let frH := pSp12' ⋆ pSpB8 ⋆ frMain
  let dstB1 : Nat → UInt8 := fun j => if j == 1 then stfWordBytes srcW 0 else dstInit j
  let dstB2 : Nat → UInt8 := fun j => if j == 2 then stfWordBytes srcW 1 else dstB1 j
  let m4 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)), .byte dstBase 4 dstInit,
     .byte srcBase 4 (stfWordBytes srcW), .empty, .empty, .empty⟩
  let m5 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)), .byte dstBase 4 dstB1,
     .byte srcBase 4 (stfWordBytes srcW), .empty, .empty, .empty⟩
  let m6 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)), .byte dstBase 4 dstB2,
     .byte srcBase 4 (stfWordBytes srcW), .empty, .empty, .empty⟩
  let m7 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)), .byte dstBase 4 dst0,
     .byte srcBase 4 (stfWordBytes srcW), .empty, .empty, .empty⟩
  have hM4 : m4.Matches frH st4.mach.data.dmem := by
    rw [hD4]
    exact cryptoMemV2_mk3_matches hVSp8 hVDst0 hVSrc0
      (sep_ac_m64 (by dsimp only [frH, pSp12', pSp8, pSpB8, pDst0, pSrc0]; ac_rfl)
        (cryptoMemV2_mk1_unmatch hM3).2)
  let r4 : CryptoRegsV2 := mkCryptoRegsV2 st4.mach.data.regs
    [(.a0, .ptr 1 dstBase 1#32), (.a1, .ptr 2 srcBase 0#32), (.a2, .val 64#32),
     (.a6, .val 3#32), (.t6, .val (dstBase + 4#32))]
  have hAg4 : r4.agrees m4 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hR4]; exact hA0_3, rfl⟩
    · exact ⟨by simp, by rw [hR4]; exact hA1_3.trans (BitVec.add_zero srcBase).symm, rfl⟩
    · exact ⟨by simp, by rw [hR4]; exact hA2_3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hA6_3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hT6_3, trivial⟩
  obtain ⟨cs5, st5, hT5, hB5, hL5, hPc5, hR5, hM5⟩ := stfRunMcExact env tr_m64_h1 chk_m64_h1
    hPc4 hAg4 hM4 0x60013e96#32 m5 (by
      have hU := u8_zext_trunc_id_stf (stfWordBytes srcW 0)
      dsimp only [tr_m64_h1, m5, m4, r4, dstB1]; rw [← hU]; rfl)
  have hEq5 := Option.some.inj hT5
  obtain ⟨st5b, hS5b, hL5b, hPc5b, hR5b, hD5b⟩ := boot0Step_bne env hPc5 dm64_3e96 (by decide)
  have hBr5b : (st5.mach.data.regs.get .a4 == st5.mach.data.regs.get .x0) = false := by
    rw [stfEvAg hR5 .a4 (by rw [← hEq5]; try rfl), stfEvAg hR5 .x0 (by rw [← hEq5]; try rfl)]; rfl
  simp only [bne, hBr5b, Bool.not_false, ↓reduceIte] at hPc5b
  obtain ⟨cs6, st6, hT6, hB6, hL6, hPc6, hR6, hM6⟩ := stfRunMcExact env tr_m64_hb chk_m64_hb
    hPc5b (by rw [hR5b]; exact hR5) (by rw [hD5b]; exact hM5) 0x60013e96#32 m6 (by
      have hU := u8_zext_trunc_id_stf (stfWordBytes srcW 1)
      rw [← hEq5]; dsimp only [tr_m64_hb, m6, m5, dstB2]; rw [← hU]; rfl)
  rw [← hEq5] at hT6; have hEq6 := Option.some.inj hT6
  obtain ⟨st6b, hS6b, hL6b, hPc6b, hR6b, hD6b⟩ := boot0Step_bne env hPc6 dm64_3e96 (by decide)
  have hBr6b : (st6.mach.data.regs.get .a4 == st6.mach.data.regs.get .x0) = false := by
    rw [stfEvAg hR6 .a4 (by rw [← hEq6]; try rfl), stfEvAg hR6 .x0 (by rw [← hEq6]; try rfl)]; rfl
  simp only [bne, hBr6b, Bool.not_false, ↓reduceIte] at hPc6b
  obtain ⟨cs7, st7, hT7, hB7, hL7, hPc7, hR7, hM7⟩ := stfRunMcExact env tr_m64_hb chk_m64_hb
    hPc6b (by rw [hR6b]; exact hR6) (by rw [hD6b]; exact hM6) 0x60013e96#32 m7 (by
      have hU := u8_zext_trunc_id_stf (stfWordBytes srcW 2)
      rw [← hEq6]; dsimp only [tr_m64_hb, m7, m6, dst0, dstB2, dstB1]; rw [← hU]; rfl)
  rw [← hEq6] at hT7; have hEq7 := Option.some.inj hT7
  obtain ⟨st7b, hS7b, hL7b, hPc7b, hR7b, hD7b⟩ := boot0Step_bne env hPc7 dm64_3e96 (by decide)
  have hBr7b : (st7.mach.data.regs.get .a4 == st7.mach.data.regs.get .x0) = true := by
    rw [stfEvAg hR7 .a4 (by rw [← hEq7]; try rfl), stfEvAg hR7 .x0 (by rw [← hEq7]; try rfl)]; rfl
  simp only [bne, hBr7b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc7b
  obtain ⟨cs8, st8, hT8, hB8, hL8, hPc8, hR8, hM8⟩ := stfRunMcExact env tr_m64_mid chk_m64_mid
    hPc7b (by rw [hR7b]; exact hR7) (by rw [hD7b]; exact hM7) 0x60013eac#32 m7
    (by rw [← hEq7]; try rfl)
  rw [← hEq7] at hT8; have hEq8 := Option.some.inj hT8
  have hA2_8 : st8.mach.data.regs.get .a2 = 3#32 :=
    (stfEvAg hR8 .a2 (v := (srcBase + (0#32 + 3#32)) &&& 3#32) (by rw [← hEq8]; try rfl)).trans
      (by rw [BitVec.zero_add]; exact aligned4_add3_and3 hSrcAl)
  have hS0_8 : st8.mach.data.regs.get .s0 = srcBase + 3#32 :=
    (stfEvAg hR8 .s0 (v := srcBase + (0#32 + 3#32)) (by rw [← hEq8]; try rfl)).trans
      (by rw [BitVec.zero_add])
  have hA3_8 : st8.mach.data.regs.get .a3 = dstBase + 64#32 :=
    (stfEvAg hR8 .a3 (v := (dstBase + 4#32) + 60#32) (by rw [← hEq8]; try rfl)).trans
      (by rw [BitVec.add_assoc]; rfl)
  have hA4_8 : st8.mach.data.regs.get .a4 = 60#32 := stfEvAg hR8 .a4 (by rw [← hEq8]; try rfl)
  have hA7_8 : st8.mach.data.regs.get .a7 = 61#32 := stfEvAg hR8 .a7 (by rw [← hEq8]; try rfl)
  have hT6_8 : st8.mach.data.regs.get .t6 = dstBase + 4#32 :=
    stfEvAg hR8 .t6 (by rw [← hEq8]; try rfl)
  have hSp8 : st8.mach.data.regs.get .sp = spBase :=
    (stfEvAg hR8 .sp (by rw [← hEq8]; try rfl)).trans (by rw [hR4]; exact hSp3)
  have hRa8 : st8.mach.data.regs.get .ra = ra :=
    (stfEvAg hR8 .ra (by rw [← hEq8]; try rfl)).trans (by rw [hR4]; exact hRa3)
  have hCal8 : cal12OfRf st8.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ := by
    have h := stfC12Ag hR8 (by rw [← hEq8]; try rfl)
    rw [BitVec.zero_add] at h; exact h.trans (by rw [hR4]; exact c12S0_m64 (srcBase + 3#32) hCal3)
  obtain ⟨st9, hS9, hL9, hPc9, hR9, hD9⟩ := boot0Step_bne env hPc8 dm64_3eac (by decide)
  have hBr9 : (st8.mach.data.regs.get .a2 == st8.mach.data.regs.get .x0) = false := by
    rw [hA2_8, stfEvAg hR8 .x0 (by rw [← hEq8]; try rfl)]; rfl
  simp only [bne, hBr9, Bool.not_false, ↓reduceIte] at hPc9
  -- 3. u01..3f0a + BNE(taken) + u2..3f66 + BEQ(taken) + u4..3f22 + BGEU(not taken) + lpre
  let m9 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun i => stackW (2 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m10 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun j => if j == 0 then 0#32 else stackW (2 + j)),
     .empty, .empty, .empty, .empty, .empty⟩
  let pDst0' := (CryptoRegionV2.byte dstBase 4 dst0).asSep
  have hM9 : m9.Matches (pDst0' ⋆ pSrc0 ⋆ frH) st9.mach.data.dmem := by
    rw [hD9]
    exact cryptoMemV2_mk1_matches hVSp8
      (sep_ac_m64 (by dsimp only [pDst0', pSrc0]; ac_rfl) (cryptoMemV2_mk3_unmatch hM8).2.2.2)
  let r9 : CryptoRegsV2 := mkCryptoRegsV2 st9.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 3#32)]
  have hAg9 : r9.agrees m9 st9.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, by
        rw [hR9]; exact hSp8.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, by rw [hR9]; exact hA2_8, trivial⟩
  obtain ⟨cs10, st10, hT10, hB10, hL10, hPc10, hR10, hM10⟩ :=
    stfRunMcExact env tr_m64_u01 chk_m64_u01
    hPc9 hAg9 hM9 0x60013f0a#32 m10 rfl
  have hEq10 := Option.some.inj hT10
  obtain ⟨st11, hS11, hL11, hPc11, hR11, hD11⟩ := boot0Step_bne env hPc10 dm64_3f0a (by decide)
  have hBr11 : (st10.mach.data.regs.get .t1 == st10.mach.data.regs.get .x0) = false := by
    rw [stfEvAg hR10 .t1 (by rw [← hEq10]; try rfl),
        stfEvAg hR10 .x0 (by rw [← hEq10]; try rfl)]; rfl
  simp only [bne, hBr11, Bool.not_false, ↓reduceIte] at hPc11
  have hSp8Al : (spBase + 8#32).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega : spBase.toNat + 8 < 2 ^ 32)]; omega
  have hT0_11 : st11.mach.data.regs.get .t0 = (spBase + 8#32) + 3#32 := by
    rw [hR11]
    exact (stfEvAg hR10 .t0 (v := ((spBase + 8#32) + ((-8#32) + 8#32)) ||| 3#32)
      (by rw [← hEq10]; try rfl)).trans (by
        rw [show ((-8#32 : BitVec 32) + 8#32) = 0#32 from rfl, BitVec.add_zero]
        exact aligned4_or_lt4 hSp8Al (by decide))
  have hSp11 : st11.mach.data.regs.get .sp = spBase := by
    rw [hR11]
    exact (stfEvAg hR10 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq10]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp)
  have hCal11 : cal12OfRf st11.mach.data.regs = cal12OfRf st8.mach.data.regs := by
    rw [hR11]; exact (stfC12Ag hR10 (by rw [← hEq10]; try rfl)).trans (congrArg cal12OfRf hR9)
  have hRa11 : st11.mach.data.regs.get .ra = ra := by
    rw [hR11]; exact (stfEvAg hR10 .ra (by rw [← hEq10]; try rfl)).trans (by rw [hR9]; exact hRa8)
  have hA3_11 : st11.mach.data.regs.get .a3 = dstBase + 64#32 := by
    rw [hR11]; exact (stfEvAg hR10 .a3 (by rw [← hEq10]; try rfl)).trans (by rw [hR9]; exact hA3_8)
  have hA4_11 : st11.mach.data.regs.get .a4 = 60#32 := by
    rw [hR11]; exact (stfEvAg hR10 .a4 (by rw [← hEq10]; try rfl)).trans (by rw [hR9]; exact hA4_8)
  have hA7_11 : st11.mach.data.regs.get .a7 = 61#32 := by
    rw [hR11]; exact (stfEvAg hR10 .a7 (by rw [← hEq10]; try rfl)).trans (by rw [hR9]; exact hA7_8)
  have hT6_11 : st11.mach.data.regs.get .t6 = dstBase + 4#32 := by
    rw [hR11]; exact (stfEvAg hR10 .t6 (by rw [← hEq10]; try rfl)).trans (by rw [hR9]; exact hT6_8)
  have hA2_11 : st11.mach.data.regs.get .a2 = 3#32 := by
    rw [hR11]; exact stfEvAg hR10 .a2 (by rw [← hEq10]; try rfl)
  have hT2_11 : st11.mach.data.regs.get .t2 = 1#32 := by
    rw [hR11]; exact stfEvAg hR10 .t2 (by rw [← hEq10]; try rfl)
  let m11 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 (fun _ => 0), .byte srcBase 4 (stfWordBytes srcW),
     .empty, .empty, .empty, .empty⟩
  let m12 : CryptoMemV2 :=
    ⟨.byte (spBase + 8#32) 4 spB8, .byte srcBase 4 (stfWordBytes srcW),
     .empty, .empty, .empty, .empty⟩
  have hM11 : m11.Matches (pDst0' ⋆ frH) st11.mach.data.dmem := by
    rw [hD11]
    have hS := (cryptoMemV2_mk1_unmatch hM10).2
    rw [word0_to_byte4_zero_m64] at hS
    exact cryptoMemV2_mk2_matches (byte4_valid_add 8 _ (by omega)) hVSrc0
      (sep_ac_m64 (by dsimp only [pDst0', pSrc0]; ac_rfl) hS)
  let r11 : CryptoRegsV2 := mkCryptoRegsV2 st11.mach.data.regs
    [(.s0, .ptr 1 srcBase 3#32), (.t0, .ptr 0 (spBase + 8#32) 3#32), (.t2, .val 1#32)]
  have hAg11 : r11.agrees m11 st11.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, (congrArg CurveCal12.s0 hCal11).trans hS0_8, rfl⟩
    · exact ⟨by simp, hT0_11, rfl⟩
    · exact ⟨by simp, hT2_11, trivial⟩
  obtain ⟨cs12, st12, hT12, hB12, hL12, hPc12, hR12, hM12⟩ := stfRunMcExact env tr_m64_u2 chk_m64_u2
    hPc11 hAg11 hM11 0x60013f66#32 m12 (by
      have hU := u8_zext_trunc_id_stf (stfWordBytes srcW 3)
      dsimp only [tr_m64_u2, m12, m11, r11, spB8]; rw [← hU]; rfl)
  have hEq12 := Option.some.inj hT12
  obtain ⟨st13, hS13, hL13, hPc13, hR13, hD13⟩ := boot0Step_beq env hPc12 dm64_3f66 (by decide)
  have hBr13 : (st12.mach.data.regs.get .a5 == st12.mach.data.regs.get .x0) = true := by
    rw [stfEvAg hR12 .a5 (by rw [← hEq12]; try rfl),
        stfEvAg hR12 .x0 (by rw [← hEq12]; try rfl)]; rfl
  simp only [hBr13, ↓reduceIte] at hPc13
  let m13 : CryptoMemV2 :=
    ⟨.word (spBase + 8#32) 1 (fun _ => stfBytesWord spB8 0), .empty, .empty, .empty, .empty, .empty⟩
  let fr13 := pDst0' ⋆ pSrc0 ⋆ frH
  have hM13 : m13.Matches fr13 st13.mach.data.dmem := by
    rw [hD13]; refine cryptoMemV2_mk1_matches ⟨hVSp8.1, hVSp8.2⟩ ?_
    have hS := (cryptoMemV2_mk2_unmatch hM12).2.2
    rw [stfByteRegionV2_eq_wordRegionV2 (spBase + 8#32) 1 spB8,
        wordRegionV2_congr (spBase + 8#32) 1 (stfBytesWord spB8) (fun _ => stfBytesWord spB8 0)
          (fun j hj => by have : j = 0 := (by omega); subst this; rfl)] at hS
    exact sep_ac_m64 (by dsimp only [fr13, pDst0', pSrc0]; ac_rfl) hS
  have hCal13 : cal12OfRf st13.mach.data.regs = ⟨srcBase + 3#32, rf0.X9, rf0.X18, rf0.X19, rf0.X20,
      rf0.X21, rf0.X22, rf0.X23, rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩ := by
    rw [hR13]
    exact (stfC12Ag hR12 (by rw [← hEq12]; try rfl)).trans
      (c12S0_m64 (srcBase + 3#32) (hCal11.trans hCal8))
  have hSp13 : st13.mach.data.regs.get .sp = spBase := by
    rw [hR13]; exact (stfEvAg hR12 .sp (by rw [← hEq12]; try rfl)).trans hSp11
  have hRa13 : st13.mach.data.regs.get .ra = ra := by
    rw [hR13]; exact (stfEvAg hR12 .ra (by rw [← hEq12]; try rfl)).trans hRa11
  have hA2_13 : st13.mach.data.regs.get .a2 = 3#32 := by
    rw [hR13]; exact (stfEvAg hR12 .a2 (by rw [← hEq12]; try rfl)).trans hA2_11
  have hA3_13 : st13.mach.data.regs.get .a3 = dstBase + 64#32 := by
    rw [hR13]; exact (stfEvAg hR12 .a3 (by rw [← hEq12]; try rfl)).trans hA3_11
  have hA4_13 : st13.mach.data.regs.get .a4 = 60#32 := by
    rw [hR13]; exact (stfEvAg hR12 .a4 (by rw [← hEq12]; try rfl)).trans hA4_11
  have hA7_13 : st13.mach.data.regs.get .a7 = 61#32 := by
    rw [hR13]; exact (stfEvAg hR12 .a7 (by rw [← hEq12]; try rfl)).trans hA7_11
  have hT6_13 : st13.mach.data.regs.get .t6 = dstBase + 4#32 := by
    rw [hR13]; exact (stfEvAg hR12 .t6 (by rw [← hEq12]; try rfl)).trans hT6_11
  let r13 : CryptoRegsV2 := mkCryptoRegsV2 st13.mach.data.regs
    [(.sp, .ptr 0 (spBase + 8#32) (-8#32)), (.a2, .val 3#32),
     (.t6, .val (dstBase + 4#32)), (.s0, .val (srcBase + 3#32))]
  have hAg13 : r13.agrees m13 st13.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp13.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA2_13, trivial⟩
    · exact ⟨by simp, hT6_13, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal13, trivial⟩
  obtain ⟨cs14, st14, hT14, hB14, hL14, hPc14, hR14, hM14⟩ :=
    stfRunMcExact env tr_m64_u4 chk_m64_u4 hPc13 hAg13 hM13 0x60013f22#32 m13 rfl
  have hEq14 := Option.some.inj hT14
  obtain ⟨st15, hS15, hL15, hPc15, hR15, hD15⟩ := boot0Step_bgeu env hPc14 dm64_3f22 (by decide)
  have hBr15 : (st14.mach.data.regs.get .a5).ult (st14.mach.data.regs.get .a3) = true := by
    rw [stfEvAg hR14 .a5 (v := (dstBase + 4#32) + 4#32) (by rw [← hEq14]; try rfl),
        stfEvAg hR14 .a3 (v := st13.mach.data.regs.get .a3) (by rw [← hEq14]; try rfl), hA3_13,
        BitVec.add_assoc, show (4#32 + 4#32 : BitVec 32) = 8#32 from rfl, BitVec.ult,
        BitVec.toNat_add, BitVec.toNat_add, show (8#32 : BitVec 32).toNat = 8 from rfl,
        show (64#32 : BitVec 32).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr15, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc15
  obtain ⟨cs16, st16, hT16, hB16, hL16, hPc16, hR16, hM16⟩ :=
    stfRunMcExact env tr_m64_lpre chk_m64_lpre hPc15 (by rw [hR15]; exact hR14)
      (by rw [hD15]; exact hM14) 0x60013f2e#32 m13 (by rw [← hEq14]; try rfl)
  rw [← hEq14] at hT16; have hEq16 := Option.some.inj hT16
  refine ⟨_, st16,
    (((((((((((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans
      hB5).trans (boot0Steps_one hS5b)).trans hB6).trans (boot0Steps_one hS6b)).trans hB7).trans
      (boot0Steps_one hS7b)).trans hB8).trans (boot0Steps_one hS9)).trans hB10).trans
      (boot0Steps_one hS11)).trans hB12).trans (boot0Steps_one hS13)).trans
      (hB14.trans ((boot0Steps_one hS15).trans hB16)),
    by rw [hL16, hL15, hL14, hL13, hL12, hL11, hL10, hL9, hL8, hL7b, hL7, hL6b, hL6, hL5b, hL5,
           hL4, hL3, hL2, hL1],
    hPc16, (stfEvAg hR16 .ra (by rw [← hEq16]; try rfl)).trans hRa13,
    (stfEvAg hR16 .sp (v := (spBase + 8#32) + (-8#32)) (by rw [← hEq16]; try rfl)).trans
      (by rw [BitVec.add_assoc]; simp),
    stfEvAg hR16 .a2 (by rw [← hEq16]; try rfl),
    (stfEvAg hR16 .a3 (by rw [← hEq16]; try rfl)).trans hA3_13,
    (stfEvAg hR16 .a4 (by rw [← hEq16]; try rfl)).trans hA4_13,
    stfEvAg hR16 .a6 (by rw [← hEq16]; try rfl),
    (stfEvAg hR16 .a7 (by rw [← hEq16]; try rfl)).trans hA7_13,
    stfEvAg hR16 .t3 (by rw [← hEq16]; try rfl),
    stfEvAg hR16 .t4 (by rw [← hEq16]; try rfl),
    (stfEvAg hR16 .t5 (v := (srcBase + 3#32) - 3#32) (by rw [← hEq16]; try rfl)).trans
      (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp),
    stfEvAg hR16 .t6 (by rw [← hEq16]; try rfl),
    (stfC12Ag hR16 (by rw [← hEq16]; try rfl)).trans (c12S0_m64 (srcBase + 3#32) hCal13),
    sep_ac_m64 (by dsimp only [fr13, frH, pSp12', pSpB8, pDst0', pSrc0]; ac_rfl)
      (cryptoMemV2_mk1_unmatch hM16).2⟩

/-- **Unaligned `memcpy(dstBase + 1, srcBase, 64)` (`0x6001_3df4`) on `bao1x-boot0.img`:**
Copies exact 64 bytes `stfWordBytes srcW 0..63` into `dstBase[1..64]` while preserving `dstInit 0`,
`sp`, ALL 12 `rvCalleeSaved`, `srcW`, and exact `frame`, with ZERO MMIO events. -/
theorem bao1xBoot0_memcpy_unaligned_64_to1 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dstBase srcBase ra : BitVec 32)
    (stackW srcW : Nat → BitVec 32) (dstInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_MEMCPY) (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dstBase + 1#32)
    (hA1 : st.mach.data.regs.get .a1 = srcBase) (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpW : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dstBase.toNat % 4 = 0) (hDstW : dstBase.toNat + 65 < 2 ^ 32)
    (hSrcAl : srcBase.toNat % 4 = 0) (hSrcW : srcBase.toNat + 64 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.byte dstBase 65 dstInit).asSep ⋆
      (CryptoRegionV2.word srcBase 16 srcW).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32) (dstOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.byte dstBase 65 dstOut).asSep ⋆
        (CryptoRegionV2.word srcBase 16 srcW).asSep ⋆ frame) ∧
      dstOut 0 = dstInit 0 ∧ (∀ i < 64, dstOut (i + 1) = stfWordBytes srcW i) := by
  let rf0 := st.mach.data.regs
  let dstMidW : Nat → BitVec 32 := stfBytesWord (fun i => dstInit (4 + i))
  let dstLastW : Nat → BitVec 32 := stfBytesWord (fun i => dstInit (60 + i))
  have hDstSp : (CryptoRegionV2.byte dstBase 65 dstInit).asSep =
      (CryptoRegionV2.byte dstBase 4 dstInit).asSep ⋆
      (CryptoRegionV2.word (dstBase + 4#32) 14 dstMidW).asSep ⋆
      (CryptoRegionV2.word (dstBase + 60#32) 1 dstLastW).asSep ⋆
      (CryptoRegionV2.byte (dstBase + 64#32) 1 (fun i => dstInit (64 + i))).asSep := by
    rw [byteRegionV2_split_at dstBase 4 61 dstInit (by decide),
        byteRegionV2_split_at (dstBase + BitVec.ofNat 32 4) 56 5 _ (by decide),
        byteRegionV2_split_at (dstBase + BitVec.ofNat 32 4 + BitVec.ofNat 32 56) 4 1 _ (by decide),
        show BitVec.ofNat 32 4 = 4#32 from rfl,
        show dstBase + 4#32 + BitVec.ofNat 32 56 = dstBase + 60#32 by rw [BitVec.add_assoc]; rfl,
        show dstBase + 60#32 + 4#32 = dstBase + 64#32 by rw [BitVec.add_assoc]; rfl,
        stfByteRegionV2_eq_wordRegionV2 (dstBase + 4#32) 14 _,
        stfByteRegionV2_eq_wordRegionV2 (dstBase + 60#32) 1 _,
        byteRegionV2_congr (dstBase + 64#32) 1 _ (fun i => dstInit (64 + i))
          (fun i _ => by congr 1; omega),
        wordRegionV2_congr (dstBase + 60#32) 1 _ dstLastW (fun j _ => by
          unfold dstLastW stfBytesWord; dsimp only
          have h4 : ∀ k, dstInit (4 + (56 + k)) = dstInit (60 + k) := fun k =>
            congrArg dstInit (by omega)
          rw [h4, h4, h4, h4])]
    dsimp only [dstMidW]; simp only [Std.ExtHashMap.sep_assoc]
  have hSrcSp : (CryptoRegionV2.word srcBase 16 srcW).asSep =
      (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).asSep ⋆
      (CryptoRegionV2.word (srcBase + 4#32) 14 (fun i => srcW (i + 1))).asSep ⋆
      (CryptoRegionV2.byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i)))).asSep := by
    rw [wordRegionV2_split_at srcBase 1 15 srcW (by decide),
        wordRegionV2_split_at (srcBase + BitVec.ofNat 32 (4 * 1)) 14 1 _ (by decide),
        show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
        show srcBase + 4#32 + BitVec.ofNat 32 (4 * 14) = srcBase + 60#32 by
          rw [BitVec.add_assoc]; rfl,
        stfWordRegionV2_eq_byteRegionV2 srcBase 1 srcW,
        stfWordRegionV2_eq_byteRegionV2 (srcBase + 60#32) 1 _,
        show (fun i => srcW (1 + i)) = fun i => srcW (i + 1) from
          funext fun i => by congr 1; omega,
        show (fun i => srcW (1 + (14 + i))) = fun i => srcW (15 + i) from
          funext fun i => by congr 1; omega]
    ac_rfl
  let pSpB8 := (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).asSep
  let pSp12' := (CryptoRegionV2.word (spBase + 12#32) 1
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).asSep
  let pDstMid := (CryptoRegionV2.word (dstBase + 4#32) 14 dstMidW).asSep
  let pDstLast := (CryptoRegionV2.word (dstBase + 60#32) 1 dstLastW).asSep
  let pDst64 := (CryptoRegionV2.byte (dstBase + 64#32) 1 (fun i => dstInit (64 + i))).asSep
  let pSrc0 := (CryptoRegionV2.byte srcBase 4 (stfWordBytes srcW)).asSep
  let pSrcMid := (CryptoRegionV2.word (srcBase + 4#32) 14 (fun i => srcW (i + 1))).asSep
  let pSrc15 :=
    (CryptoRegionV2.byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i)))).asSep
  let frMain := pDstMid ⋆ pDstLast ⋆ pDst64 ⋆ pSrcMid ⋆ pSrc15 ⋆ frame
  have hMemPre : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spBase + 12#32) 1 (fun i => stackW (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spBase + 8#32) 1 (fun i => stackW (2 + i))).asSep ⋆
      pSpB8 ⋆ (CryptoRegionV2.byte dstBase 4 dstInit).asSep ⋆ pSrc0 ⋆ frMain := by
    rw [sp4_split_m64, hDstSp, hSrcSp] at hMem
    refine sep_ac_m64 ?_ hMem
    dsimp only [frMain, pSpB8, pDstMid, pDstLast, pDst64, pSrc0, pSrcMid, pSrc15]; ac_rfl
  obtain ⟨kPre, stL, hBPre, hLPre, hPcL, hRaL, hSpL, hA2L, hA3L, hA4L, hA6L, hA7L,
    hT3L, hT4L, hT5L, hT6L, hCalL, hDL⟩ :=
    mc64_to1_pre env st frMain spBase dstBase srcBase ra stackW srcW dstInit
      hPc hSp hA0 hA1 hA2 hRa hSpAl hSpW hDstAl hDstW hSrcAl hSrcW hMemPre
  let dst0 : Nat → UInt8 := fun j =>
    if j == 3 then stfWordBytes srcW 2 else if j == 2 then stfWordBytes srcW 1
    else if j == 1 then stfWordBytes srcW 0 else dstInit j
  let spB8 : Nat → UInt8 := fun j => if j == 3 then stfWordBytes srcW 3 else 0
  let t4Val : BitVec 32 := stfBytesWord spB8 0
  have ht4Shr : t4Val.ushiftRight 24 = (srcW 0).ushiftRight 24 := by
    have h1 := (wordBytes_shr_and (fun _ => t4Val) 0).2.2.2
    have h2 := (wordBytes_shr_and srcW 0).2.2.2
    have h3 : stfWordBytes (fun _ => t4Val) 3 = stfWordBytes srcW 3 := by
      have heq : t4Val = (stfWordBytes srcW 3).toBitVec.zeroExtend 32 <<< 24 := by
        dsimp only [t4Val, stfBytesWord, spB8]
        simpa using (unpack4_eq_bytesWord 0 0 0 (stfWordBytes srcW 3)).symm
      apply u8_eq_of_zext32_eq; rw [h1, h2, heq]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_ushr32, BitVec.getLsbD_shiftLeft, u8_zext32_getLsbD]
      have h2' := congrArg (fun v : BitVec 32 => v.getLsbD i) h2
      rw [u8_zext32_getLsbD] at h2'
      by_cases h8 : i < 8
      · simp [h8, show 24 + i < 32 by omega, show ¬(24 + i < 24) by omega,
          show 24 + i - 24 = i by omega] at h2' ⊢
        exact h2'
      · simp [h8, show ¬(24 + i < 32) by omega] at h2' ⊢
        exact h2'
    rw [← h1, h3, h2]
  have hDst4N : (dstBase + 4#32).toNat = dstBase.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega : dstBase.toNat + 4 < 2 ^ 32)]
  have hDst4Al : (dstBase + 4#32).toNat % 4 = 0 := by rw [hDst4N]; omega
  have hDst4W : (dstBase + 4#32).toNat + 4 * (14 + 1) < 2 ^ 32 := by rw [hDst4N]; omega
  have hA3L' : stL.mach.data.regs.get .a3 = (dstBase + 4#32) + BitVec.ofNat 32 (4 * (14 + 1)) := by
    rw [hA3L, BitVec.add_assoc]; rfl
  let pSp8' := (CryptoRegionV2.word (spBase + 8#32) 1 (fun _ => t4Val)).asSep
  let pDst0' := (CryptoRegionV2.byte dstBase 4 dst0).asSep
  let frLoop := pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pDst0' ⋆ pSrc0 ⋆ pDstLast ⋆ pDst64 ⋆ pSrc15 ⋆ frame
  have hDLL : stL.mach.data.dmem =⋆ pDstMid ⋆ pSrcMid ⋆ frLoop := by
    change stL.mach.data.dmem =⋆ pSp8' ⋆ pSp12' ⋆ pSpB8 ⋆ pDst0' ⋆ pSrc0 ⋆ frMain at hDL
    exact sep_ac_m64 (by dsimp only [frMain, frLoop]; ac_rfl) hDL
  obtain ⟨kLp, st15, hBLp, hLLp, hPc15, hRa15, hSp15, _, hA2_15, hA3_15, hA4_15, hA6_15, hA7_15,
    hCal15, hT0_15, hT1_15, hT2_15, hD15⟩ :=
    mc_unaligned_loop env frLoop (dstBase + 4#32) srcBase 14 24 8 (by decide) (Or.inr ⟨rfl, rfl⟩)
      dstMidW srcW t4Val hDst4Al hDst4W hSrcAl (by omega) stL hPcL hT6L hT5L hT4L hA6L hT3L
      hA3L' hDLL
  let outW : Nat → BitVec 32 := fun i => (srcW i).ushiftRight 24 ||| (srcW (i + 1) <<< 8)
  have hOutEq : ∀ i < 14,
      ((if i = 0 then t4Val else srcW i).ushiftRight 24 ||| (srcW (i + 1) <<< 8)) = outW i := by
    intro i _; dsimp only [outW]; split
    · next h0 => subst h0; rw [ht4Shr]
    · rfl
  rw [wordRegionV2_congr (dstBase + 4#32) 14 _ outW hOutEq] at hD15
  -- Final 15th word (f0 + BNE + f1 + BNE + f2 + BLTU(taken -> 3ede))
  let pDstMid' := (CryptoRegionV2.word (dstBase + 4#32) 14 outW).asSep
  let m15 : CryptoMemV2 :=
    ⟨.byte spBase 8 (stfWordBytes stackW),
     .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (dstBase + 60#32) 1 dstLastW, .empty, .empty, .empty⟩
  let fr15 := pDstMid' ⋆ pSrcMid ⋆ pSp8' ⋆ pSp12' ⋆ pDst0' ⋆ pSrc0 ⋆ pDst64 ⋆ frame
  have hVSpB8 : (CryptoRegionV2.byte spBase 8 (stfWordBytes stackW)).Valid := by
    dsimp only [CryptoRegionV2.Valid]; omega
  have hVSrc15 : (CryptoRegionV2.byte (srcBase + 60#32) 4
      (stfWordBytes (fun i => srcW (15 + i)))).Valid := byte4_valid_add 60 _ (by omega)
  have hVDstLast : (CryptoRegionV2.word (dstBase + 60#32) 1 dstLastW).Valid :=
    word1_valid_add 60 _ hDstAl (by decide) (by omega)
  have hM15 : m15.Matches fr15 st15.mach.data.dmem := by
    refine cryptoMemV2_mk3_matches hVSpB8 hVSrc15 hVDstLast ?_
    change st15.mach.data.dmem =⋆ pDstMid' ⋆ pSrcMid ⋆ frLoop at hD15
    exact sep_ac_m64 (by dsimp only [frLoop, fr15, pSpB8, pSrc15, pDstLast]; ac_rfl) hD15
  have hCal15Eq := hCal15.trans hCalL
  let r15 : CryptoRegsV2 := mkCryptoRegsV2 st15.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a2, .val 3#32), (.s0, .val (srcBase + 3#32)),
     (.t0, .val (srcW 14)), (.t1, .ptr 2 (dstBase + 60#32) 0#32),
     (.t2, .ptr 1 (srcBase + 60#32) (-4#32)), (.a3, .val (dstBase + 64#32)),
     (.a4, .val 60#32), (.a6, .val 24#32), (.a7, .val 61#32)]
  have hAg15 : r15.agrees m15 st15.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hSp15.trans hSpL).trans (BitVec.add_zero spBase).symm, rfl⟩
    · exact ⟨by simp, hA2_15.trans hA2L, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal15Eq, trivial⟩
    · exact ⟨by simp, hT0_15, trivial⟩
    · exact ⟨by simp, hT1_15.trans (by
        dsimp only [RVal.eval]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hT2_15.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, hA3_15.trans hA3L, trivial⟩
    · exact ⟨by simp, hA4_15.trans hA4L, trivial⟩
    · exact ⟨by simp, hA6_15.trans hA6L, trivial⟩
    · exact ⟨by simp, hA7_15.trans hA7L, trivial⟩
  let spB8_16 : Nat → UInt8 := fun j =>
    if j == 2 then 0 else if j == 4 then 0 else stfWordBytes stackW j
  let m16 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_16, .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (dstBase + 60#32) 1 dstLastW, .empty, .empty, .empty⟩
  obtain ⟨cs16, st16, hT16, hB16, hL16, hPc16, hR16, hM16⟩ :=
    stfRunMcExact env tr_m64_f0 chk_m64_f0 hPc15 hAg15 hM15 0x60013f98#32 m16 rfl
  have hEq16 := Option.some.inj hT16
  obtain ⟨st17, hS17, hL17, hPc17, hR17, hD17⟩ := boot0Step_bne env hPc16 dm64_3f98 (by decide)
  have hBr17 : (st16.mach.data.regs.get .a2 == st16.mach.data.regs.get .a5) = false := by
    rw [stfEvAg hR16 .a2 (by rw [← hEq16]; try rfl),
        stfEvAg hR16 .a5 (by rw [← hEq16]; try rfl)]; rfl
  simp only [bne, hBr17, Bool.not_false, ↓reduceIte] at hPc17
  let spB8_18 : Nat → UInt8 := fun j =>
    if j == 4 then stfWordBytes (fun i => srcW (15 + i)) 0 else spB8_16 j
  let m18 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8_18, .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (dstBase + 60#32) 1 dstLastW, .empty, .empty, .empty⟩
  obtain ⟨cs18, st18, hT18, hB18, hL18, hPc18, hR18, hM18⟩ :=
    stfRunMcExact env tr_m64_f1 chk_m64_f1 hPc17 (by rw [hR17]; exact hR16)
      (by rw [hD17]; exact hM16) 0x60013fbe#32 m18 (by
        have hU := u8_zext_trunc_id_stf (stfWordBytes (fun i => srcW (15 + i)) 0)
        rw [← hEq16]; dsimp only [tr_m64_f1, m18, m16, spB8_18]; rw [← hU]; rfl)
  rw [← hEq16] at hT18; have hEq18 := Option.some.inj hT18
  obtain ⟨st19, hS19, hL19, hPc19, hR19, hD19⟩ := boot0Step_bne env hPc18 dm64_3fbe (by decide)
  have hBr19 : (st18.mach.data.regs.get .a1 == st18.mach.data.regs.get .x0) = false := by
    rw [stfEvAg hR18 .a1 (v := (srcBase + 3#32) &&& 1#32) (by rw [← hEq18]; try rfl),
        stfEvAg hR18 .x0 (by rw [← hEq18]; try rfl), aligned4_add_odd_and1 hSrcAl (by decide)]; rfl
  simp only [bne, hBr19, Bool.not_false, ↓reduceIte] at hPc19
  let spB8F : Nat → UInt8 := fun j =>
    if j == 2 then stfWordBytes (fun i => srcW (15 + i)) 2 else spB8_18 j
  let w14Raw : BitVec 32 :=
    (srcW 14).ushiftRight 24 |||
      ((((stfWordBytes (fun i => srcW (15 + i)) 1).toBitVec.zeroExtend 32 <<< 8) |||
        (((stfWordBytes (fun i => srcW (15 + i)) 2).toBitVec.zeroExtend 32 <<< 16) |||
          (stfWordBytes (fun i => srcW (15 + i)) 0).toBitVec.zeroExtend 32)) <<< 8)
  have hW14Eq : w14Raw = outW 14 := by
    have h0 : stfWordBytes (fun i => srcW (15 + i)) 0 = stfWordBytes (fun _ => srcW 15) 0 := rfl
    have h1 : stfWordBytes (fun i => srcW (15 + i)) 1 = stfWordBytes (fun _ => srcW 15) 1 := rfl
    have h2 : stfWordBytes (fun i => srcW (15 + i)) 2 = stfWordBytes (fun _ => srcW 15) 2 := rfl
    dsimp only [w14Raw, outW]; rw [h0, h1, h2]; exact wordBytes_final64_eq (srcW 14) (srcW 15)
  let m20 : CryptoMemV2 :=
    ⟨.byte spBase 8 spB8F, .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (dstBase + 60#32) 1 (fun j => if j == 0 then w14Raw else dstLastW j),
     .empty, .empty, .empty⟩
  obtain ⟨cs20, st20, hT20, hB20, hL20, hPc20, hR20, hM20⟩ :=
    stfRunMcExact env tr_m64_f2 chk_m64_f2 hPc19 (by rw [hR19]; exact hR18)
      (by rw [hD19]; exact hM18) 0x60013ffe#32 m20 (by
        have hU := u8_zext_trunc_id_stf (stfWordBytes (fun i => srcW (15 + i)) 2)
        rw [← hEq18]; dsimp only [tr_m64_f2, m20, m18, spB8F, spB8_18, spB8_16, w14Raw]
        rw [← hU]; rfl)
  rw [← hEq18] at hT20; have hEq20 := Option.some.inj hT20
  obtain ⟨st21, hS21, hL21, hPc21, hR21, hD21⟩ := boot0Step_bltu env hPc20 dm64_3ffe (by decide)
  have hBr21 : (st20.mach.data.regs.get .a3).ult (st20.mach.data.regs.get .a4) = true := by
    rw [stfEvAg hR20 .a3 (v := dstBase + 64#32) (by rw [← hEq20]; try rfl),
        stfEvAg hR20 .a4 (v := (dstBase + 64#32) + (61#32 &&& 3#32)) (by rw [← hEq20]; try rfl),
        show (61#32 &&& 3#32 : BitVec 32) = 1#32 from rfl, BitVec.add_assoc,
        show (64#32 + 1#32 : BitVec 32) = 65#32 from rfl, BitVec.ult, BitVec.toNat_add,
        BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 from rfl,
        show (65#32 : BitVec 32).toNat = 65 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  simp only [hBr21, ↓reduceIte] at hPc21
  -- Tail byte loop (1 iter: src[63] -> dst[64]) + BNE(fall) + epilogue + ret
  let pSpB8F := (CryptoRegionV2.byte spBase 8 spB8F).asSep
  let pDstLast' := (CryptoRegionV2.word (dstBase + 60#32) 1 (fun _ => outW 14)).asSep
  have hVDst64 : (CryptoRegionV2.byte (dstBase + 64#32) 1 (fun i => dstInit (64 + i))).Valid := by
    dsimp only [CryptoRegionV2.Valid]
    rw [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hVSp12' : (CryptoRegionV2.word (spBase + 12#32) 1
      (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j))).Valid :=
    word1_valid_add 12 _ hSpAl (by decide) (by omega)
  let m21 : CryptoMemV2 :=
    ⟨.byte (dstBase + 64#32) 1 (fun i => dstInit (64 + i)),
     .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty⟩
  let dst64' : Nat → UInt8 := fun j =>
    if j == 0 then stfWordBytes (fun i => srcW (15 + i)) 3 else dstInit (64 + j)
  let m22 : CryptoMemV2 :=
    ⟨.byte (dstBase + 64#32) 1 dst64',
     .byte (srcBase + 60#32) 4 (stfWordBytes (fun i => srcW (15 + i))),
     .word (spBase + 12#32) 1 (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)),
     .empty, .empty, .empty⟩
  let fr21 := pSpB8F ⋆ pDstLast' ⋆ pDstMid' ⋆ pSrcMid ⋆ pSp8' ⋆ pDst0' ⋆ pSrc0 ⋆ frame
  have hM21 : m21.Matches fr21 st21.mach.data.dmem := by
    rw [hD21]; have hS := (cryptoMemV2_mk3_unmatch hM20).2.2.2
    rw [wordRegionV2_congr (dstBase + 60#32) 1 _ (fun _ => outW 14)
        (fun j hj => by have : j = 0 := (by omega); subst this; exact hW14Eq)] at hS
    change st20.mach.data.dmem =⋆ pSpB8F ⋆ pSrc15 ⋆ pDstLast' ⋆ fr15 at hS
    exact cryptoMemV2_mk3_matches hVDst64 hVSrc15 hVSp12'
      (sep_ac_m64 (by dsimp only [fr15, fr21, pDst64, pSrc15, pSp12']; ac_rfl) hS)
  let r21 : CryptoRegsV2 := mkCryptoRegsV2 st21.mach.data.regs
    [(.sp, .ptr 2 (spBase + 12#32) (-12#32)),
     (.a1, .ptr 1 (srcBase + 60#32) 3#32), (.a2, .val 1#32),
     (.a3, .ptr 0 (dstBase + 64#32) 0#32)]
  have hAg21 : r21.agrees m21 st21.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by
        rw [hR21]; exact (stfEvAg hR20 .sp (v := spBase + 0#32) (by rw [← hEq20]; try rfl)).trans
          (by dsimp only [RVal.eval]; rw [BitVec.add_zero, BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, by
        rw [hR21]; exact (stfEvAg hR20 .a1 (v := (srcBase + 3#32) + 60#32)
          (by rw [← hEq20]; try rfl)).trans (by
            dsimp only [RVal.eval]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl), rfl⟩
    · exact ⟨by simp, by rw [hR21]; exact (stfEvAg hR20 .a2 (v := 61#32 &&& 3#32)
        (by rw [← hEq20]; try rfl)).trans rfl, trivial⟩
    · exact ⟨by simp, by rw [hR21]; exact (stfEvAg hR20 .a3 (v := dstBase + 64#32)
        (by rw [← hEq20]; try rfl)).trans (BitVec.add_zero _).symm, rfl⟩
  obtain ⟨cs22, st22, hT22, hB22, hL22, hPc22, hR22, hM22⟩ := stfRunMcExact env tr_m64_tb chk_m64_tb
    hPc21 hAg21 hM21 0x60013eec#32 m22 (by
      have hU := u8_zext_trunc_id_stf (stfWordBytes (fun i => srcW (15 + i)) 3)
      dsimp only [tr_m64_tb, m22, m21, r21, dst64']; rw [← hU]; rfl)
  have hEq22 := Option.some.inj hT22
  obtain ⟨st23, hS23, hL23, hPc23, hR23, hD23⟩ := boot0Step_bne env hPc22 dm64_3eec (by decide)
  have hBr23 : (st22.mach.data.regs.get .a2 == st22.mach.data.regs.get .x0) = true := by
    rw [stfEvAg hR22 .a2 (by rw [← hEq22]; try rfl),
        stfEvAg hR22 .x0 (by rw [← hEq22]; try rfl)]; rfl
  simp only [bne, hBr23, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc23
  obtain ⟨cs24, st24, hT24, hB24, hL24, hPc24, hR24, hM24⟩ :=
    stfRunMcExact env tr_m64_epi chk_m64_epi hPc23 (by rw [hR23]; exact hR22)
      (by rw [hD23]; exact hM22) 0x60013ef2#32 m22 (by rw [← hEq22]; try rfl)
  rw [← hEq22] at hT24; have hEq24 := Option.some.inj hT24
  have hRa24 : st24.mach.data.regs.get .ra = ra := by
    rw [stfEvAg hR24 .ra (by rw [← hEq24]; try rfl), hR21]
    exact (stfEvAg hR20 .ra (by rw [← hEq20]; try rfl)).trans (hRa15.trans hRaL)
  obtain ⟨st25, hRet, hL25, hPc25, hR25, hD25⟩ := boot0Step_ret env hPc24 hRa24 hRaAl dm64_ret
  -- Reassemble `sp4` and `byte dstBase 65 dstOut`!
  obtain ⟨stSp3, hGSp3⟩ := glue2_m64 (b := spBase) (n1 := 2) (n2 := 1)
    (stfBytesWord spB8F) (fun _ => t4Val) (by decide)
  obtain ⟨stackW', hGSp4⟩ := glue2_m64 (b := spBase) (n1 := 3) (n2 := 1) stSp3
    (fun j => if j == 0 then rf0.get .s0 else stackW (3 + j)) (by decide)
  let dstOut : Nat → UInt8 := fun i => if i = 0 then dstInit 0 else stfWordBytes srcW (i - 1)
  have hOut15 : (CryptoRegionV2.word (dstBase + 4#32) 15 outW).asSep =
      pDstMid' ⋆ pDstLast' := by
    rw [wordRegionV2_split_at (dstBase + 4#32) 14 1 outW (by decide),
        show dstBase + 4#32 + BitVec.ofNat 32 (4 * 14) = dstBase + 60#32 by
          rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (dstBase + 60#32) 1 (fun i => outW (14 + i)) (fun _ => outW 14)
          (fun j hj => by have : j = 0 := (by omega); subst this; rfl)]
  have hDstRe : (CryptoRegionV2.byte dstBase 65 dstOut).asSep =
      pDst0' ⋆ pDstMid' ⋆ pDstLast' ⋆ (CryptoRegionV2.byte (dstBase + 64#32) 1 dst64').asSep := by
    rw [byteRegionV2_split_at dstBase 4 61 dstOut (by decide),
        byteRegionV2_split_at (dstBase + BitVec.ofNat 32 4) 60 1 _ (by decide),
        show BitVec.ofNat 32 4 = 4#32 from rfl,
        show dstBase + 4#32 + BitVec.ofNat 32 60 = dstBase + 64#32 by rw [BitVec.add_assoc]; rfl]
    have hC0 : (CryptoRegionV2.byte dstBase 4 dstOut).asSep = pDst0' := by
      apply byteRegionV2_congr; intro i hi
      dsimp only [dstOut, dst0]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hC1 : (CryptoRegionV2.byte (dstBase + 4#32) 60 (fun i => dstOut (4 + i))).asSep =
        (CryptoRegionV2.byte (dstBase + 4#32) (4 * 15) (stfWordBytes outW)).asSep := by
      apply byteRegionV2_congr; intro i hi
      dsimp only [dstOut]; rw [ite_eq_right (by omega : ¬(4 + i = 0))]
      have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
      have hSh := wordBytes_shift24_or_shl8 (srcW (i / 4)) (srcW (i / 4 + 1))
      have hW : stfWordBytes outW i = stfWordBytes (fun _ => outW (i / 4)) (i % 4) := by
        unfold stfWordBytes; simp [Nat.mod_eq_of_lt hr]
      rw [hW]
      have hW0 : stfWordBytes srcW (4 + i - 1) =
          if i % 4 = 0 then stfWordBytes (fun _ => srcW (i / 4)) 3
          else stfWordBytes (fun _ => srcW (i / 4 + 1)) (i % 4 - 1) := by
        unfold stfWordBytes
        by_cases hr0 : i % 4 = 0
        · rw [ite_eq_left hr0]
          have hd : (4 + i - 1) / 4 = i / 4 ∧ (4 + i - 1) % 4 = 3 := by omega
          rw [hd.1, hd.2]
        · rw [ite_eq_right hr0]
          have hd : (4 + i - 1) / 4 = i / 4 + 1 ∧ (4 + i - 1) % 4 = i % 4 - 1 := by omega
          rw [hd.1, hd.2]; simp [Nat.mod_eq_of_lt (by omega : i % 4 - 1 < 4)]
      rw [hW0]
      match hrm : i % 4 with
      | 0 => exact hSh.1.symm
      | 1 => exact hSh.2.1.symm
      | 2 => exact hSh.2.2.1.symm
      | 3 => exact hSh.2.2.2.symm
      | _ + 4 => omega
    have hC2 : (CryptoRegionV2.byte (dstBase + 64#32) 1 (fun i => dstOut (4 + (60 + i)))).asSep =
        (CryptoRegionV2.byte (dstBase + 64#32) 1 dst64').asSep := by
      apply byteRegionV2_congr; intro i hi
      have : i = 0 := by omega
      subst this; dsimp only [dstOut, dst64', stfWordBytes]; rfl
    rw [hC0, hC1, hC2, ← stfWordRegionV2_eq_byteRegionV2 (dstBase + 4#32) 15 outW, hOut15]; ac_rfl
  have hD25Final : st25.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
      (CryptoRegionV2.byte dstBase 65 dstOut).asSep ⋆
      (CryptoRegionV2.word srcBase 16 srcW).asSep ⋆ frame := by
    have hS := (cryptoMemV2_mk3_unmatch hM24).2.2.2
    rw [hD25, ← hGSp4, ← hGSp3, ← stfByteRegionV2_eq_wordRegionV2 spBase 2 spB8F, hDstRe, hSrcSp,
        show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
        show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl]
    exact sep_ac_m64 (by dsimp only [fr21, pSpB8F, pSp8', pSp12', pDst0', pDstMid', pDstLast',
      pSrc0, pSrcMid, pSrc15]; ac_rfl) hS
  have hCal25 : cal12OfRf st25.mach.data.regs = cal12OfRf rf0 := by
    rw [hR25]
    have h20 :=
      (stfC12Ag hR20 (by rw [← hEq20]; try rfl)).trans (c12S0_m64 (srcBase + 3#32) hCal15Eq)
    exact (stfC12Ag hR24 (by rw [← hEq24]; try rfl)).trans
      (by rw [hR21]; exact c12S0_m64 (rf0.get .s0) h20)
  refine ⟨_, st25, stackW', dstOut,
    ((((((((hBPre.trans hBLp).trans hB16).trans (boot0Steps_one hS17)).trans hB18).trans
      (boot0Steps_one hS19)).trans hB20).trans (boot0Steps_one hS21)).trans
      ((hB22.trans (boot0Steps_one hS23)).trans (hB24.trans (boot0Steps_one hRet)))),
    by rw [hL25, hL24, hL23, hL22, hL21, hL20, hL19, hL18, hL17, hL16, hLLp, hLPre],
    hPc25,
    by rw [hR25]; exact (stfEvAg hR24 .sp (v := (spBase + 12#32) + (-12#32 + 16#32))
        (by rw [← hEq24]; try rfl)).trans (by rw [BitVec.add_assoc]; rfl),
    curveCalleeRegs_of_cal12_eq hCal25, hD25Final, rfl, fun i _ => by simp [dstOut]⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_unaligned_64_to1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_unaligned_64_to1

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
