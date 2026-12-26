/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Shared 512-to-256 Bit Field Reduction `.Lreduce512` (`X25519_1Bio.FieldReduce`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `.Lreduce512` (`0x0cb0`), shared by `fe_mul` and `fe_sqr`. Given any
16-word 512-bit product (`t[0..11]` on stack `0..44(sp)` and `t[12..15]` in `gp, x27, t1, t0`),
reduces modulo `p25519 = 2^255 - 19` into `0..28(a0)`, pops `sp += 48`, and returns to `ra`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private Helpers & Arithmetic Lemmas -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_12_w32 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
private theorem i64_16_w32 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
private theorem i64_19_w32 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
private theorem i64_20_w32 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
private theorem i64_24_w32 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_32_w32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
private theorem i64_36_w32 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := rfl
private theorem i64_38_w32 : (38 : Int64).toBitVec.setWidth 32 = 38#32 := rfl
private theorem i64_40_w32 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := rfl
private theorem i64_44_w32 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := rfl
private theorem i64_48_w32 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl

private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl

private theorem bv32_srli31_toNat (x : BitVec 32) :
    (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_strip_top_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : ((x <<< 1).ushiftRight 1).toNat = (x <<< 1).toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h2, h1]; omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem readWords_8_eq (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem readWords_12_eq (im : Imem) (b : BitVec 32) :
    readWords im b 12 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10),
       im.readWord ((b + 32#32).extractLsb' 2 10),
       im.readWord ((b + 36#32).extractLsb' 2 10),
       im.readWord ((b + 40#32).extractLsb' 2 10),
       im.readWord ((b + 44#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private def redOut (lo hi cin : BitVec 32) : BitVec 32 :=
  lo + (hi * 38#32 + cin)

private def redCarry (lo hi cin : BitVec 32) : BitVec 32 :=
  let a5 := hi * 38#32 + cin
  let out := lo + a5
  (if a5.ult cin then 1#32 else 0#32) + Kraken.RISCV.rvMulhu hi 38#32 +
    (if out.ult a5 then 1#32 else 0#32)

/-- Top-limb fold identity for `.Lreduce512` (`t7 + 38 * t15`). -/
private theorem red_top_arith (t7 t15 : BitVec 32) :
    let pLo := t15 * 38#32
    let pHi := Kraken.RISCV.rvMulhu t15 38#32
    let a4 := t7 + pLo
    let c0 : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0) <<< 1) + a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    let cInit := top * 19#32
    top.toNat ≤ 77 ∧ cInit.toNat = 19 * top.toNat ∧ a2.toNat < 2 ^ 31 ∧
    a2.toNat + 2 ^ 31 * top.toNat = t7.toNat + 38 * t15.toNat := by
  dsimp only
  have hmul := bv32_mul_mulhu_eq t15 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hmul
  have hc0 := bv32_add_carry_eq t7 (t15 * 38#32)
  have ht15 := t15.isLt
  have hpHiLt : (Kraken.RISCV.rvMulhu t15 38#32).toNat < 38 := by omega
  have hc0Le : (if (t7 + t15 * 38#32).ult (t15 * 38#32) then (1#32 : BitVec 32) else 0#32).toNat ≤
    1 := by
    split <;> decide
  have hhi : (Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32).toNat =
      (Kraken.RISCV.rvMulhu t15 38#32).toNat +
        (if (t7 + t15 * 38#32).ult (t15 * 38#32) then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hsr := bv32_srli31_toNat (t7 + t15 * 38#32)
  have hst := bv32_strip_top_toNat (t7 + t15 * 38#32)
  have ha4Lt := (t7 + t15 * 38#32).isLt
  have htop : (((Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
      (t7 + t15 * 38#32).ushiftRight 31).toNat =
      2 * (Kraken.RISCV.rvMulhu t15 38#32 +
        if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32).toNat +
        (t7 + t15 * 38#32).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsr]; omega
  have hcInit : ((((Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
      (t7 + t15 * 38#32).ushiftRight 31) * 19#32).toNat =
      19 * (((Kraken.RISCV.rvMulhu t15 38#32 +
        if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
        (t7 + t15 * 38#32).ushiftRight 31).toNat := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by omega, hcInit, by omega, ?_⟩
  rw [htop, hhi, hst, ite_bv1_toNat]; omega

/-- Pure abstract-base single-step fold for `.Lreduce512` (instant `omega`, zero Groebner!). -/
private theorem red_step_fold (B o w x k c restW restX restO restTop : Nat)
    (h : o + B * k = w + 38 * x + c)
    (hr : restO + restTop = restW + 38 * restX + k) :
    (o + B * restO) + B * restTop = (w + B * restW) + 38 * (x + B * restX) + c := by
  have h1 : B * restO + B * restTop = B * restW + B * (38 * restX) + B * k := by
    rw [← Nat.mul_add, hr, Nat.mul_add, Nat.mul_add]
  have h2 : B * (38 * restX) = 38 * (B * restX) := by
    rw [← Nat.mul_assoc, Nat.mul_comm B 38, Nat.mul_assoc]
  rw [Nat.mul_add 38]; omega

private theorem red_combine_poly (B H : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 t12 t13 t14 t15 : Nat)
    (o0 o1 o2 o3 o4 o5 o6 o7 a2 top cInit k1 k2 k3 k4 k5 k6 k7 : Nat)
    (hcInit : cInit = 19 * top) (htop : a2 + H * top = w7 + 38 * t15)
    (h0 : o0 + B * k1 = w0 + 38 * w8 + cInit)
    (h1 : o1 + B * k2 = w1 + 38 * w9 + k1)
    (h2 : o2 + B * k3 = w2 + 38 * w10 + k2)
    (h3 : o3 + B * k4 = w3 + 38 * w11 + k3)
    (h4 : o4 + B * k5 = w4 + 38 * t12 + k4)
    (h5 : o5 + B * k6 = w5 + 38 * t13 + k5)
    (h6 : o6 + B * k7 = w6 + 38 * t14 + k6)
    (h7 : o7 = a2 + k7) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * (o4 + B * (o5 + B * (o6 + B * o7))))))) +
      top * (B * (B * (B * (B * (B * (B * (B * H))))))) =
    (w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
      38 * (w8 + B * (w9 + B * (w10 + B * (w11 + B * (t12 + B * (t13 + B * (t14 + B * t15))))))) +
      19 * top := by
  have c7 : o7 + H * top = w7 + 38 * t15 + k7 := by omega
  have c6 := red_step_fold B o6 w6 t14 k7 k6 w7 t15 o7 (H * top) h6 c7
  have c5 := red_step_fold B o5 w5 t13 k6 k5 _ _ _ _ h5 c6
  have c4 := red_step_fold B o4 w4 t12 k5 k4 _ _ _ _ h4 c5
  have c3 := red_step_fold B o3 w3 w11 k4 k3 _ _ _ _ h3 c4
  have c2 := red_step_fold B o2 w2 w10 k3 k2 _ _ _ _ h2 c3
  have c1 := red_step_fold B o1 w1 w9 k2 k1 _ _ _ _ h1 c2
  have c0 := red_step_fold B o0 w0 w8 k1 cInit _ _ _ _ h0 c1
  rw [hcInit] at c0
  have htopEq : B * (B * (B * (B * (B * (B * (B * (H * top))))))) =
      top * (B * (B * (B * (B * (B * (B * (B * H))))))) := by
    rw [Nat.mul_comm top]; simp only [← Nat.mul_assoc]
  rw [htopEq] at c0; exact c0

private theorem red_combine_arith
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 t12 t13 t14 t15 : Nat)
    (o0 o1 o2 o3 o4 o5 o6 o7 a2 top cInit k1 k2 k3 k4 k5 k6 k7 : Nat)
    (hcInit : cInit = 19 * top) (htop : a2 + 2 ^ 31 * top = w7 + 38 * t15)
    (h0 : o0 + 2 ^ 32 * k1 = w0 + 38 * w8 + cInit)
    (h1 : o1 + 2 ^ 32 * k2 = w1 + 38 * w9 + k1)
    (h2 : o2 + 2 ^ 32 * k3 = w2 + 38 * w10 + k2)
    (h3 : o3 + 2 ^ 32 * k4 = w3 + 38 * w11 + k3)
    (h4 : o4 + 2 ^ 32 * k5 = w4 + 38 * t12 + k4)
    (h5 : o5 + 2 ^ 32 * k6 = w5 + 38 * t13 + k5)
    (h6 : o6 + 2 ^ 32 * k7 = w6 + 38 * t14 + k6)
    (h7 : o7 = a2 + k7) :
    (o0 + 2 ^ 32 *
      (o1 + 2 ^ 32 *
        (o2 + 2 ^ 32 * (o3 + 2 ^ 32 * (o4 + 2 ^ 32 * (o5 + 2 ^ 32 * (o6 + 2 ^ 32 * o7))))))) +
      top * (2 ^ 255 - 19) =
    (w0 + 2 ^ 32 *
      (w1 + 2 ^ 32 *
        (w2 + 2 ^ 32 * (w3 + 2 ^ 32 * (w4 + 2 ^ 32 * (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * w7))))))) +
      38 * (w8 + 2 ^ 32 *
        (w9 + 2 ^ 32 *
          (w10 + 2 ^ 32 *
            (w11 + 2 ^ 32 * (t12 + 2 ^ 32 * (t13 + 2 ^ 32 * (t14 + 2 ^ 32 * t15))))))) := by
  have hp := red_combine_poly (2 ^ 32) (2 ^ 31) w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 t12 t13 t14
    t15
    o0 o1 o2 o3 o4 o5 o6 o7 a2 top cInit k1 k2 k3 k4 k5 k6 k7 hcInit htop h0 h1 h2 h3 h4 h5 h6 h7
  have hpow : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 31)))))) =
      (2 ^ 255 - 19) + 19 := by decide
  rw [hpow, Nat.mul_add] at hp
  have hcomm : top * 19 = 19 * top := Nat.mul_comm _ _
  omega

private theorem red_o7_toNat {a2 k7 : BitVec 32} (ha2 : a2.toNat < 2 ^ 31) (hk7 : k7.toNat ≤ 39) :
    (a2 + k7).toNat = a2.toNat + k7.toNat := by
  rw [BitVec.toNat_add]; omega

private theorem red_full_mod (lo hi out top : Nat) (h : out + top * p25519 = lo + 38 * hi) :
    out % p25519 = (lo + 2 ^ 256 * hi) % p25519 := by
  have h256 : 2 ^ 256 = 2 * p25519 + 38 := by decide
  rw [h256, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p25519]
  have h1 : lo + (2 * (hi * p25519) + 38 * hi) = out + (top + 2 * hi) * p25519 := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [h1, Nat.add_mul_mod_self_right]

private theorem red_step_arith (lo hi cin : BitVec 32) :
    (redCarry lo hi cin).toNat ≤ 39 ∧
    (redOut lo hi cin).toNat + 2 ^ 32 * (redCarry lo hi cin).toNat =
      lo.toNat + 38 * hi.toNat + cin.toNat := by
  dsimp only [redOut, redCarry]
  have hmul := bv32_mul_mulhu_eq hi 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hmul
  have hhiLt := hi.isLt
  have hpHiLt : (Kraken.RISCV.rvMulhu hi 38#32).toNat < 38 := by omega
  have hc1 := bv32_add_carry_eq (hi * 38#32) cin
  have hc2 := bv32_add_carry_eq lo (hi * 38#32 + cin)
  have hc1Le : (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hc2Le : (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then
      (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hcout : ((if (hi * 38#32 + cin).ult cin then 1#32 else 0#32) +
    Kraken.RISCV.rvMulhu hi 38#32 +
      if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1#32 else 0#32).toNat =
      (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat +
      (Kraken.RISCV.rvMulhu hi 38#32).toNat +
      (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 +
        cin) then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  refine ⟨by omega, ?_⟩
  rw [hcout, ite_bv1_toNat, ite_bv1_toNat]; omega

/-! ## Decoded Straight-Line Blocks for `.Lreduce512` (`0x0cb0..0x0dac`) -/

private noncomputable def redTop1Ops : List (Nat × MiniOp × Nat) :=
  [(3248, .imm .addi .x8 .x0 38, 4), (3252, .bin .mul .x15 .x5 .x8, 4),
   (3256, .bin .mulhu .x5 .x5 .x8, 4), (3260, .lw .x14 .x2 28, 2),
   (3262, .bin .add .x14 .x14 .x15, 2), (3264, .bin .sltu .x7 .x14 .x15, 4),
   (3268, .bin .add .x5 .x5 .x7, 2), (3270, .imm .slli .x5 .x5 1, 2)]

private noncomputable def redTop2Ops : List (Nat × MiniOp × Nat) :=
  [(3272, .imm .srli .x13 .x14 31, 4), (3276, .imm .slli .x14 .x14 1, 2),
   (3278, .imm .addi .x15 .x0 19, 2), (3280, .bin .add .x5 .x5 .x13, 2),
   (3282, .imm .srli .x14 .x14 1, 2), (3284, .bin .mul .x5 .x5 .x15, 4),
   (3288, .bin .add .x12 .x0 .x14, 2)]

private noncomputable def redS0Ops : List (Nat × MiniOp × Nat) :=
  [(3290, .lw .x13 .x2 32, 2), (3292, .bin .mul .x15 .x13 .x8, 4),
   (3296, .bin .mulhu .x9 .x13 .x8, 4), (3300, .lw .x14 .x2 0, 2),
   (3302, .bin .add .x15 .x15 .x5, 2), (3304, .bin .sltu .x5 .x15 .x5, 4),
   (3308, .bin .add .x14 .x14 .x15, 2), (3310, .sw .x14 .x10 0, 2),
   (3312, .bin .sltu .x15 .x14 .x15, 4), (3316, .bin .add .x5 .x5 .x9, 2),
   (3318, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redS1Ops : List (Nat × MiniOp × Nat) :=
  [(3320, .lw .x13 .x2 36, 2), (3322, .lw .x14 .x2 4, 2),
   (3324, .bin .mul .x15 .x13 .x8, 4), (3328, .bin .mulhu .x9 .x13 .x8, 4),
   (3332, .bin .add .x15 .x15 .x5, 2), (3334, .bin .add .x14 .x14 .x15, 2),
   (3336, .bin .sltu .x5 .x15 .x5, 4), (3340, .bin .sltu .x15 .x14 .x15, 4),
   (3344, .bin .add .x5 .x5 .x9, 2), (3346, .bin .add .x5 .x5 .x15, 2),
   (3348, .sw .x14 .x10 4, 2)]

private noncomputable def redS2Ops : List (Nat × MiniOp × Nat) :=
  [(3350, .lw .x13 .x2 40, 2), (3352, .bin .mul .x15 .x13 .x8, 4),
   (3356, .bin .mulhu .x9 .x13 .x8, 4), (3360, .lw .x14 .x2 8, 2),
   (3362, .bin .add .x15 .x15 .x5, 2), (3364, .bin .sltu .x5 .x15 .x5, 4),
   (3368, .bin .add .x14 .x14 .x15, 2), (3370, .sw .x14 .x10 8, 2),
   (3372, .bin .sltu .x15 .x14 .x15, 4), (3376, .bin .add .x5 .x5 .x9, 2),
   (3378, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redS3Ops : List (Nat × MiniOp × Nat) :=
  [(3380, .lw .x13 .x2 44, 2), (3382, .lw .x14 .x2 12, 2),
   (3384, .bin .mul .x15 .x13 .x8, 4), (3388, .bin .mulhu .x9 .x13 .x8, 4),
   (3392, .bin .add .x15 .x15 .x5, 2), (3394, .bin .add .x14 .x14 .x15, 2),
   (3396, .bin .sltu .x5 .x15 .x5, 4), (3400, .bin .sltu .x15 .x14 .x15, 4),
   (3404, .bin .add .x5 .x5 .x9, 2), (3406, .bin .add .x5 .x5 .x15, 2),
   (3408, .sw .x14 .x10 12, 2)]

private noncomputable def redS4Ops : List (Nat × MiniOp × Nat) :=
  [(3410, .lw .x14 .x2 16, 2), (3412, .bin .mul .x15 .x3 .x8, 4),
   (3416, .bin .mulhu .x9 .x3 .x8, 4), (3420, .bin .add .x15 .x15 .x5, 2),
   (3422, .bin .add .x14 .x14 .x15, 2), (3424, .bin .sltu .x5 .x15 .x5, 4),
   (3428, .bin .sltu .x15 .x14 .x15, 4), (3432, .bin .add .x5 .x5 .x9, 2),
   (3434, .bin .add .x5 .x5 .x15, 2), (3436, .sw .x14 .x10 16, 2)]

private noncomputable def redS5Ops : List (Nat × MiniOp × Nat) :=
  [(3438, .lw .x14 .x2 20, 2), (3440, .bin .mul .x15 .x27 .x8, 4),
   (3444, .bin .mulhu .x9 .x27 .x8, 4), (3448, .bin .add .x15 .x15 .x5, 2),
   (3450, .bin .add .x14 .x14 .x15, 2), (3452, .bin .sltu .x5 .x15 .x5, 4),
   (3456, .bin .sltu .x15 .x14 .x15, 4), (3460, .bin .add .x5 .x5 .x9, 2),
   (3462, .bin .add .x5 .x5 .x15, 2), (3464, .sw .x14 .x10 20, 2)]

private noncomputable def redS6Ops : List (Nat × MiniOp × Nat) :=
  [(3466, .lw .x14 .x2 24, 2), (3468, .bin .mul .x15 .x6 .x8, 4),
   (3472, .bin .mulhu .x9 .x6 .x8, 4), (3476, .bin .add .x15 .x15 .x5, 2),
   (3478, .bin .add .x14 .x14 .x15, 2), (3480, .bin .sltu .x5 .x15 .x5, 4),
   (3484, .bin .sltu .x15 .x14 .x15, 4), (3488, .bin .add .x5 .x5 .x9, 2),
   (3490, .bin .add .x5 .x5 .x15, 2), (3492, .sw .x14 .x10 24, 2)]

private noncomputable def redEpiOps : List (Nat × MiniOp × Nat) :=
  [(3494, .bin .add .x12 .x12 .x5, 2), (3496, .sw .x12 .x10 28, 2),
   (3498, .imm .addi .x2 .x2 48, 2)]

private theorem redTop1_dec : decodeSLBlock 0xcb0 8 = some redTop1Ops := by decide
private theorem redTop2_dec : decodeSLBlock 0xcc8 7 = some redTop2Ops := by decide
private theorem redS0_dec : decodeSLBlock 0xcda 11 = some redS0Ops := by decide
private theorem redS1_dec : decodeSLBlock 0xcf8 11 = some redS1Ops := by decide
private theorem redS2_dec : decodeSLBlock 0xd16 11 = some redS2Ops := by decide
private theorem redS3_dec : decodeSLBlock 0xd34 11 = some redS3Ops := by decide
private theorem redS4_dec : decodeSLBlock 0xd52 10 = some redS4Ops := by decide
private theorem redS5_dec : decodeSLBlock 0xd6e 10 = some redS5Ops := by decide
private theorem redS6_dec : decodeSLBlock 0xd8a 10 = some redS6Ops := by decide
private theorem redEpi_dec : decodeSLBlock 0xda6 3 = some redEpiOps := by decide

@[expose] public section

def reduce512PCs : List (BitVec 32) :=
  [0x0cb0#32, 0x0cb4#32, 0x0cb8#32, 0x0cbc#32, 0x0cbe#32, 0x0cc0#32, 0x0cc4#32, 0x0cc6#32,
   0x0cc8#32, 0x0ccc#32, 0x0cce#32, 0x0cd0#32, 0x0cd2#32, 0x0cd4#32, 0x0cd8#32,
   0x0cda#32, 0x0cdc#32, 0x0ce0#32, 0x0ce4#32, 0x0ce6#32, 0x0ce8#32, 0x0cec#32, 0x0cee#32,
   0x0cf0#32, 0x0cf4#32, 0x0cf6#32,
   0x0cf8#32, 0x0cfa#32, 0x0cfc#32, 0x0d00#32, 0x0d04#32, 0x0d06#32, 0x0d08#32, 0x0d0c#32,
   0x0d10#32, 0x0d12#32, 0x0d14#32,
   0x0d16#32, 0x0d18#32, 0x0d1c#32, 0x0d20#32, 0x0d22#32, 0x0d24#32, 0x0d28#32, 0x0d2a#32,
   0x0d2c#32, 0x0d30#32, 0x0d32#32,
   0x0d34#32, 0x0d36#32, 0x0d38#32, 0x0d3c#32, 0x0d40#32, 0x0d42#32, 0x0d44#32, 0x0d48#32,
   0x0d4c#32, 0x0d4e#32, 0x0d50#32,
   0x0d52#32, 0x0d54#32, 0x0d58#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d64#32, 0x0d68#32,
   0x0d6a#32, 0x0d6c#32,
   0x0d6e#32, 0x0d70#32, 0x0d74#32, 0x0d78#32, 0x0d7a#32, 0x0d7c#32, 0x0d80#32, 0x0d84#32,
   0x0d86#32, 0x0d88#32,
   0x0d8a#32, 0x0d8c#32, 0x0d90#32, 0x0d94#32, 0x0d96#32, 0x0d98#32, 0x0d9c#32, 0x0da0#32,
   0x0da2#32, 0x0da4#32,
   0x0da6#32, 0x0da8#32, 0x0daa#32, 0x0dac#32]

end

/-! ## Compact Per-Step Execution Helpers -/

private theorem red_step_mem_B {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {offLo offHi : Nat} {pcNext : BitVec 32}
    (hdec : decodeSLBlock pc 11 = some ops)
    (hops : ops =
      [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
       (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 (Int64.ofNat offLo), 2),
       (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
       (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 (Int64.ofNat offLo), 2),
       (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
       (pc + 28, .bin .add .x5 .x5 .x15, 2)])
    (hpcN : BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 = pcNext)
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hoffHi : (Int64.ofNat offHi).toBitVec.setWidth 32 = BitVec.ofNat 32 offHi)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : (sp + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (sp + BitVec.ofNat 32 offLo).toNat % 4 = 0)
    (hspHi : (sp + BitVec.ofNat 32 offHi).toNat < 0x1000 ∧
      (sp + BitVec.ofNat 32 offHi).toNat % 4 = 0)
    (hout : 0x0F10 ≤ (out + BitVec.ofNat 32 offLo).toNat ∧
      (out + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (out + BitVec.ofNat 32 offLo).toNat % 4 = 0) :
    let lo := im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)
    ∃ c' o cout,
      let im' := im0.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  subst hops
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
      gm, t13, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre : SLBlockPre
      [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
       (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 (Int64.ofNat offLo), 2),
       (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
       (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 (Int64.ofNat offLo), 2),
       (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
       (pc + 28, .bin .add .x5 .x5 .x15, 2)] cIn shIn := by
    dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [hoffLo, hoffHi]
    exact ⟨hspHi, trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial,
      trivial, trivial⟩
  obtain ⟨hex, hld, hfr, _, _⟩ :=
    bioExecPCs_of_slBlock 11 pc _ cIn shIn hdec hload rfl rfl rfl hpre
  dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get] at hex hld hfr
  simp only [v4_get0, v4_set0, hoffLo, hoffHi] at hex hld hfr
  rw [hpcN] at hex
  have har := red_step_arith (im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
    (im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)) cin
  exact ⟨_, _, _, hex, hld, ⟨rfl, hfr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, har.1, har.2⟩

private theorem red_step_mem_A {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {offLo offHi : Nat} {pcNext : BitVec 32}
    (hdec : decodeSLBlock pc 11 = some ops)
    (hops : ops =
      [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .lw .x14 .x2 (Int64.ofNat offLo), 2),
       (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
       (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
       (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
       (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
       (pc + 28, .sw .x14 .x10 (Int64.ofNat offLo), 2)])
    (hpcN : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 2#32 = pcNext)
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hoffHi : (Int64.ofNat offHi).toBitVec.setWidth 32 = BitVec.ofNat 32 offHi)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : (sp + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (sp + BitVec.ofNat 32 offLo).toNat % 4 = 0)
    (hspHi : (sp + BitVec.ofNat 32 offHi).toNat < 0x1000 ∧
      (sp + BitVec.ofNat 32 offHi).toNat % 4 = 0)
    (hout : 0x0F10 ≤ (out + BitVec.ofNat 32 offLo).toNat ∧
      (out + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (out + BitVec.ofNat 32 offLo).toNat % 4 = 0) :
    let lo := im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)
    ∃ c' o cout,
      let im' := im0.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  subst hops
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
      gm, t13, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre : SLBlockPre
      [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .lw .x14 .x2 (Int64.ofNat offLo), 2),
       (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
       (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
       (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
       (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
       (pc + 28, .sw .x14 .x10 (Int64.ofNat offLo), 2)] cIn shIn := by
    dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [hoffLo, hoffHi]
    exact ⟨hspHi, hspLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      hout, trivial⟩
  obtain ⟨hex, hld, hfr, _, _⟩ :=
    bioExecPCs_of_slBlock 11 pc _ cIn shIn hdec hload rfl rfl rfl hpre
  dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get] at hex hld hfr
  simp only [v4_get0, v4_set0, hoffLo, hoffHi] at hex hld hfr
  rw [hpcN] at hex
  have har := red_step_arith (im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
    (im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)) cin
  exact ⟨_, _, _, hex, hld, ⟨rfl, hfr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, har.1, har.2⟩

private theorem red_step_reg {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {offLo : Nat} {hiReg : Kraken.RISCV.Reg}
    {hiVal : BitVec 32} {pcNext : BitVec 32}
    (hdec : decodeSLBlock pc 10 = some ops)
    (hops : ops =
      [(pc, .lw .x14 .x2 (Int64.ofNat offLo), 2), (pc + 2, .bin .mul .x15 hiReg .x8, 4),
       (pc + 6, .bin .mulhu .x9 hiReg .x8, 4), (pc + 10, .bin .add .x15 .x15 .x5, 2),
       (pc + 12, .bin .add .x14 .x14 .x15, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
       (pc + 18, .bin .sltu .x15 .x14 .x15, 4), (pc + 22, .bin .add .x5 .x5 .x9, 2),
       (pc + 24, .bin .add .x5 .x5 .x15, 2), (pc + 26, .sw .x14 .x10 (Int64.ofNat offLo), 2)])
    (hpcN : BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 +
      2#32 = pcNext)
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hhiReg : (hiReg = .x3 ∧ hiVal = t12) ∨ (hiReg = .x27 ∧ hiVal = t13) ∨
      (hiReg = .x6 ∧ hiVal = t14))
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : (sp + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (sp + BitVec.ofNat 32 offLo).toNat % 4 = 0)
    (hout : 0x0F10 ≤ (out + BitVec.ofNat 32 offLo).toNat ∧
      (out + BitVec.ofNat 32 offLo).toNat < 0x1000 ∧
      (out + BitVec.ofNat 32 offLo).toNat % 4 = 0) :
    let lo := im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    ∃ c' o cout,
      let im' := im0.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧
        o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hiVal.toNat + cin.toNat := by
  subst hops
  rcases hhiReg with ⟨rfl, hval⟩ | ⟨rfl, hval⟩ | ⟨rfl, hval⟩ <;> {
    rw [hval]
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
        gm, t13, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    obtain ⟨hex, hld, hfr, _, _⟩ :=
      bioExecPCs_of_slBlock 10 pc _ cIn shIn hdec hload rfl rfl rfl (by
        dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        rw [hoffLo]
        exact ⟨hspLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hout,
          trivial⟩)
    dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
      evalImmOp, BioRegs.set, BioRegs.get] at hex hld hfr
    simp only [v4_get0, v4_set0, hoffLo] at hex hld hfr
    rw [hpcN] at hex
    have har := red_step_arith (im0.readWord ((sp +
      BitVec.ofNat 32 offLo).extractLsb' 2 10)) hiVal cin
    rw [hval] at har
    exact ⟨_, _, _, hex, hld, ⟨rfl, hfr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, har.1, har.2⟩ }

/-! ## Public Specification of `.Lreduce512` (`0x0cb0`) -/

@[expose] public section

/--
Machine-code specification of `.Lreduce512` (`0x0cb0`), shared by `fe_mul` and `fe_sqr`:
reduces any 16-word 512-bit value (`t[0..11]` at `0..44(sp)` and `t[12..15]` in `gp, x27, t1, t0`)
modulo `p25519 = 2^255 - 19` into `0..28(out)` (disjoint from `[sp, sp+48)`), restores `sp += 48`,
and returns to `ra`.
-/
theorem reduce512_spec {c : BioCoreState} {sh : BioSharedState} {sp out : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0cb0#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F10 ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F10 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' sh',
      BioExecPCs reduce512PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + 48#32 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 8) ∧
      let T16 := readWords (sh.imems.get 0) sp 12 ++
        [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 = limbs32Val T16 % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, t12, x4, t15, t14, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm,
    t13, tr, pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc hsp ha0
  subst tr; subst pw; subst pc0; subst x2; subst x10
  let cIn : BioCoreState :=
    ⟨0x0cb0#32, ⟨x1, sp, t12, x4, t15, t14, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
      gm, t13, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  -- Offsets for sp and out
  have hs0 : (sp + 0#32).toNat = sp.toNat := by simp
  have hs4 : (sp + 4#32).toNat = sp.toNat + 4 := addr_add_toNat (by omega)
  have hs8 : (sp + 8#32).toNat = sp.toNat + 8 := addr_add_toNat (by omega)
  have hs12 : (sp + 12#32).toNat = sp.toNat + 12 := addr_add_toNat (by omega)
  have hs16 : (sp + 16#32).toNat = sp.toNat + 16 := addr_add_toNat (by omega)
  have hs20 : (sp + 20#32).toNat = sp.toNat + 20 := addr_add_toNat (by omega)
  have hs24 : (sp + 24#32).toNat = sp.toNat + 24 := addr_add_toNat (by omega)
  have hs28 : (sp + 28#32).toNat = sp.toNat + 28 := addr_add_toNat (by omega)
  have hs32 : (sp + 32#32).toNat = sp.toNat + 32 := addr_add_toNat (by omega)
  have hs36 : (sp + 36#32).toNat = sp.toNat + 36 := addr_add_toNat (by omega)
  have hs40 : (sp + 40#32).toNat = sp.toNat + 40 := addr_add_toNat (by omega)
  have hs44 : (sp + 44#32).toNat = sp.toNat + 44 := addr_add_toNat (by omega)
  have ho0 : (out + 0#32).toNat = out.toNat := by simp
  have ho4 : (out + 4#32).toNat = out.toNat + 4 := addr_add_toNat (by omega)
  have ho8 : (out + 8#32).toNat = out.toNat + 8 := addr_add_toNat (by omega)
  have ho12 : (out + 12#32).toNat = out.toNat + 12 := addr_add_toNat (by omega)
  have ho16 : (out + 16#32).toNat = out.toNat + 16 := addr_add_toNat (by omega)
  have ho20 : (out + 20#32).toNat = out.toNat + 20 := addr_add_toNat (by omega)
  have ho24 : (out + 24#32).toNat = out.toNat + 24 := addr_add_toNat (by omega)
  have ho28 : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
  -- Name the 12 stack words
  let w0 := im0.readWord ((sp + 0#32).extractLsb' 2 10)
  let w1 := im0.readWord ((sp + 4#32).extractLsb' 2 10)
  let w2 := im0.readWord ((sp + 8#32).extractLsb' 2 10)
  let w3 := im0.readWord ((sp + 12#32).extractLsb' 2 10)
  let w4 := im0.readWord ((sp + 16#32).extractLsb' 2 10)
  let w5 := im0.readWord ((sp + 20#32).extractLsb' 2 10)
  let w6 := im0.readWord ((sp + 24#32).extractLsb' 2 10)
  let w7 := im0.readWord ((sp + 28#32).extractLsb' 2 10)
  let w8 := im0.readWord ((sp + 32#32).extractLsb' 2 10)
  let w9 := im0.readWord ((sp + 36#32).extractLsb' 2 10)
  let w10 := im0.readWord ((sp + 40#32).extractLsb' 2 10)
  let w11 := im0.readWord ((sp + 44#32).extractLsb' 2 10)
  -- Top fold (8 + 7 insns)
  have hpreT1 : SLBlockPre redTop1Ops cIn shIn := by
    dsimp only [cIn, shIn, redTop1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_28_w32]
    exact ⟨trivial, trivial, trivial, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
      trivial⟩
  obtain ⟨hexT1, hldT1, hfrT1, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0cb0 redTop1Ops cIn shIn redTop1_dec hload rfl rfl rfl hpreT1
  dsimp only [cIn, shIn, redTop1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexT1 hldT1 hfrT1
  simp only [v4_get0, i64_38_w32, i64_28_w32, i64_1_nat, BitVec.zero_add] at hexT1 hldT1 hfrT1
  have hpcT1 : ((0x0cb0#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x0cc8#32 := rfl
  rw [hpcT1] at hexT1
  let pLo := t15 * 38#32
  let pHi := Kraken.RISCV.rvMulhu t15 38#32
  let a4 := w7 + pLo
  let c0b : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
  let top := ((pHi + c0b) <<< 1) + a4.ushiftRight 31
  let a2 := (a4 <<< 1).ushiftRight 1
  let cInit := top * 19#32
  let cT1 : BioCoreState :=
    ⟨0x0cc8#32,
      ⟨x1, sp, t12, x4, (pHi + c0b) <<< 1, t14, c0b, 38#32, x9, out, x11, x12, x13, a4, pLo⟩,
      gm, t13, false, none⟩
  obtain ⟨hexT2, hldT2, hfrT2, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0cc8 redTop2Ops cT1 shIn redTop2_dec hldT1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cT1, shIn, redTop2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexT2 hldT2 hfrT2
  simp only [i64_31_nat, i64_1_nat, i64_19_w32, BitVec.zero_add] at hexT2 hldT2 hfrT2
  have hpcT2 : ((0x0cc8#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32) =
    0x0cda#32 := rfl
  rw [hpcT2] at hexT2
  -- Helper: writing to out+k preserves reads from sp+m (by disjointness)
  have hdisjW : ∀ (k m : Nat), k < 32 → k % 4 = 0 → m < 48 → m % 4 = 0 →
      (out + BitVec.ofNat 32 k).extractLsb' 2 10 ≠ (sp + BitVec.ofNat 32 m).extractLsb' 2 10 := by
    intro k m hk hka hm hma heq
    have hspM : (sp + BitVec.ofNat 32 m).toNat = sp.toNat + m := addr_add_toNat (by omega)
    have houtK : (out + BitVec.ofNat 32 k).toNat = out.toNat + k := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hspM, houtK] at this
    omega
  have hdisjOut : ∀ (k1 k2 : Nat), k1 < 32 → k2 < 32 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (out + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (out + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
        by
    intro k1 k2 hk1 hk2 ha1 ha2 hne heq
    have h1 : (out + BitVec.ofNat 32 k1).toNat = out.toNat + k1 := addr_add_toNat (by omega)
    have h2 : (out + BitVec.ofNat 32 k2).toNat = out.toNat + k2 := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h1, h2] at this
    omega
  -- Chain the 7 reduction steps (each returning opaque fresh `o_i, k_{i+1}` -> ZERO term blowup!)
  have hspPre : ∀ k : Nat, k < 48 → k % 4 = 0 →
      (sp + BitVec.ofNat 32 k).toNat < 0x1000 ∧ (sp + BitVec.ofNat 32 k).toNat % 4 = 0 := by
    intro k hk hka; rw [addr_add_toNat (by omega)]; omega
  have hoPre : ∀ k : Nat, k < 32 → k % 4 = 0 →
      0x0F10 ≤ (out + BitVec.ofNat 32 k).toNat ∧ (out + BitVec.ofNat 32 k).toNat < 0x1000 ∧
      (out + BitVec.ofNat 32 k).toNat % 4 = 0 := by
    intro k hk hka; rw [addr_add_toNat (by omega)]; omega
  have hwoIdx : ∀ k : Nat, k < 32 → k % 4 = 0 →
      ((out + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = out.toNat / 4 + k / 4 := by
    intro k hk hka
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega
  have hagStep : ∀ (im : Imem) (k : Nat) (v : BitVec 32), k < 32 → k % 4 = 0 →
      imemAgreeOutside im (im.writeWord ((out + BitVec.ofNat 32 k).extractLsb' 2 10) v)
        (out.toNat / 4) (out.toNat / 4 + 8) := fun im k v hk hka =>
    imemAgreeOutside_writeWord (by rw [hwoIdx k hk hka]; omega) (by rw [hwoIdx k hk hka]; omega) _
  -- Step 0 (RED_B 0)
  obtain ⟨c0s, o0, k1, hexS0, hldS0, hfrS0, hnt0, hnp0, hpc0, hx10, hsp0, ht120, hc0, ht140,
    h380, ha00, ha20, hgm0, ht130, hk1Le, hs0A⟩ :=
    red_step_mem_B (offLo := 0) (offHi := 32) (pcNext := 0x0cf8#32)
      redS0_dec rfl rfl rfl rfl hldT2
      (hspPre 0 (by decide) rfl) (hspPre 32 (by decide) rfl) (hoPre 0 (by decide) rfl)
  let imS0 := im0.writeWord ((out + 0#32).extractLsb' 2 10) o0
  rcases c0s with ⟨p0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g0, e0,
    tr0, pw0⟩
  dsimp only at hnt0 hnp0 hpc0 hx10 hsp0 ht120 hc0 ht140 h380 ha00 ha20 hgm0 ht130
  subst tr0; subst pw0; subst p0; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g0; subst e0
  -- Step 1 (RED_A 1)
  obtain ⟨c1s, o1, k2, hexS1, hldS1, hfrS1, hnt1, hnp1, hpc1, hx11, hsp1, ht121, hc1, ht141,
    h381, ha01, ha21, hgm1, ht131, hk2Le, hs1A⟩ :=
    red_step_mem_A (offLo := 4) (offHi := 36) (pcNext := 0x0d16#32)
      redS1_dec rfl rfl rfl rfl hldS0
      (hspPre 4 (by decide) rfl) (hspPre 36 (by decide) rfl) (hoPre 4 (by decide) rfl)
  have h1lo : imS0.readWord ((sp + 4#32).extractLsb' 2 10) = w1 :=
    WordMem.readWord_writeWord_ne _ (hdisjW 0 4 (by decide) rfl (by decide) rfl) _
  have h1hi : imS0.readWord ((sp + 36#32).extractLsb' 2 10) = w9 :=
    WordMem.readWord_writeWord_ne _ (hdisjW 0 36 (by decide) rfl (by decide) rfl) _
  rw [h1lo, h1hi] at hs1A
  let imS1 := imS0.writeWord ((out + 4#32).extractLsb' 2 10) o1
  rcases c1s with ⟨p1, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g1, e1,
    tr1, pw1⟩
  dsimp only at hnt1 hnp1 hpc1 hx11 hsp1 ht121 hc1 ht141 h381 ha01 ha21 hgm1 ht131
  subst tr1; subst pw1; subst p1; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g1; subst e1
  -- Step 2 (RED_B 2)
  obtain ⟨c2s, o2, k3, hexS2, hldS2, hfrS2, hnt2, hnp2, hpc2, hx12, hsp2, ht122, hc2, ht142,
    h382, ha02, ha22, hgm2, ht132, hk3Le, hs2A⟩ :=
    red_step_mem_B (offLo := 8) (offHi := 40) (pcNext := 0x0d34#32)
      redS2_dec rfl rfl rfl rfl hldS1
      (hspPre 8 (by decide) rfl) (hspPre 40 (by decide) rfl) (hoPre 8 (by decide) rfl)
  have h2lo : imS1.readWord ((sp + 8#32).extractLsb' 2 10) = w2 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 4 8 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 8 (by decide) rfl (by decide) rfl)]
  have h2hi : imS1.readWord ((sp + 40#32).extractLsb' 2 10) = w10 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 4 40 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 40 (by decide) rfl (by decide) rfl)]
  rw [h2lo, h2hi] at hs2A
  let imS2 := imS1.writeWord ((out + 8#32).extractLsb' 2 10) o2
  rcases c2s with ⟨p2, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g2, e2,
    tr2, pw2⟩
  dsimp only at hnt2 hnp2 hpc2 hx12 hsp2 ht122 hc2 ht142 h382 ha02 ha22 hgm2 ht132
  subst tr2; subst pw2; subst p2; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g2; subst e2
  -- Step 3 (RED_A 3)
  obtain ⟨c3s, o3, k4, hexS3, hldS3, hfrS3, hnt3, hnp3, hpc3, hx13, hsp3, ht123, hc3, ht143,
    h383, ha03, ha23, hgm3, ht133, hk4Le, hs3A⟩ :=
    red_step_mem_A (offLo := 12) (offHi := 44) (pcNext := 0x0d52#32)
      redS3_dec rfl rfl rfl rfl hldS2
      (hspPre 12 (by decide) rfl) (hspPre 44 (by decide) rfl) (hoPre 12 (by decide) rfl)
  have h3lo : imS2.readWord ((sp + 12#32).extractLsb' 2 10) = w3 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 8 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 4 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 12 (by decide) rfl (by decide) rfl)]
  have h3hi : imS2.readWord ((sp + 44#32).extractLsb' 2 10) = w11 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 8 44 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 4 44 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 44 (by decide) rfl (by decide) rfl)]
  rw [h3lo, h3hi] at hs3A
  let imS3 := imS2.writeWord ((out + 12#32).extractLsb' 2 10) o3
  rcases c3s with ⟨p3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g3, e3,
    tr3, pw3⟩
  dsimp only at hnt3 hnp3 hpc3 hx13 hsp3 ht123 hc3 ht143 h383 ha03 ha23 hgm3 ht133
  subst tr3; subst pw3; subst p3; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g3; subst e3
  -- Step 4 (RED_STEP_REG 4, gp)
  obtain ⟨c4s, o4, k5, hexS4, hldS4, hfrS4, hnt4, hnp4, hpc4, hx14, hsp4, ht124, hc4, ht144,
    h384, ha04, ha24, hgm4, ht134, hk5Le, hs4A⟩ :=
    red_step_reg (offLo := 16) (hiReg := .x3) (hiVal := t12) (pcNext := 0x0d6e#32)
      redS4_dec rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) hldS3
      (hspPre 16 (by decide) rfl) (hoPre 16 (by decide) rfl)
  have h4lo : imS3.readWord ((sp + 16#32).extractLsb' 2 10) = w4 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 12 16 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 8 16 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 4 16 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 16 (by decide) rfl (by decide) rfl)]
  rw [h4lo] at hs4A
  let imS4 := imS3.writeWord ((out + 16#32).extractLsb' 2 10) o4
  rcases c4s with ⟨p4, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g4, e4,
    tr4, pw4⟩
  dsimp only at hnt4 hnp4 hpc4 hx14 hsp4 ht124 hc4 ht144 h384 ha04 ha24 hgm4 ht134
  subst tr4; subst pw4; subst p4; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g4; subst e4
  -- Step 5 (RED_STEP_REG 5, x27)
  obtain ⟨c5s, o5, k6, hexS5, hldS5, hfrS5, hnt5, hnp5, hpc5, hx15, hsp5, ht125, hc5, ht145,
    h385, ha05, ha25, hgm5, ht135, hk6Le, hs5A⟩ :=
    red_step_reg (offLo := 20) (hiReg := .x27) (hiVal := t13) (pcNext := 0x0d8a#32)
      redS5_dec rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hldS4
      (hspPre 20 (by decide) rfl) (hoPre 20 (by decide) rfl)
  have h5lo : imS4.readWord ((sp + 20#32).extractLsb' 2 10) = w5 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 16 20 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 12 20 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 8 20 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 4 20 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 20 (by decide) rfl (by decide) rfl)]
  rw [h5lo] at hs5A
  let imS5 := imS4.writeWord ((out + 20#32).extractLsb' 2 10) o5
  rcases c5s with ⟨p5, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g5, e5,
    tr5, pw5⟩
  dsimp only at hnt5 hnp5 hpc5 hx15 hsp5 ht125 hc5 ht145 h385 ha05 ha25 hgm5 ht135
  subst tr5; subst pw5; subst p5; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g5; subst e5
  -- Step 6 (RED_STEP_REG 6, t1)
  obtain ⟨c6s, o6, k7, hexS6, hldS6, hfrS6, hnt6, hnp6, hpc6, hx16, hsp6, ht126, hc6, ht146,
    h386, ha06, ha26, hgm6, ht136, hk7Le, hs6A⟩ :=
    red_step_reg (offLo := 24) (hiReg := .x6) (hiVal := t14) (pcNext := 0x0da6#32)
      redS6_dec rfl rfl rfl (Or.inr (Or.inr ⟨rfl, rfl⟩)) hldS5
      (hspPre 24 (by decide) rfl) (hoPre 24 (by decide) rfl)
  have h6lo : imS5.readWord ((sp + 24#32).extractLsb' 2 10) = w6 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjW 20 24 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 16 24 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 12 24 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 8 24 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 4 24 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjW 0 24 (by decide) rfl (by decide) rfl)]
  rw [h6lo] at hs6A
  let imS6 := imS5.writeWord ((out + 24#32).extractLsb' 2 10) o6
  let o7 := a2 + k7
  let imFinal := imS6.writeWord ((out + 28#32).extractLsb' 2 10) o7
  rcases c6s with ⟨p6, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, g6, e6,
    tr6, pw6⟩
  dsimp only at hnt6 hnp6 hpc6 hx16 hsp6 ht126 hc6 ht146 h386 ha06 ha26 hgm6 ht136
  subst tr6; subst pw6; subst p6; subst r1; subst r2; subst r3; subst r5; subst r6; subst r8; subst
    r10; subst r12; subst g6; subst e6
  -- Epilogue (3 insns + ret)
  let cEpi : BioCoreState :=
    ⟨0x0da6#32, ⟨x1, sp, t12, r4, k7, t14, r7, 38#32, r9, out, r11, a2, r13, r14, r15⟩,
      gm, t13, false, none⟩
  let shS6 : BioSharedState := ⟨fs, gp, ev, fe, ⟨imS6, im1, im2, im3⟩, emem, flt, irq⟩
  have hpreEpi : SLBlockPre redEpiOps cEpi shS6 := by
    dsimp only [cEpi, shS6, redEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_28_w32]
    exact ⟨trivial, hoPre 28 (by decide) rfl, trivial, trivial⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 3 0x0da6 redEpiOps cEpi shS6 redEpi_dec hldS6 rfl rfl rfl hpreEpi
  dsimp only [cEpi, shS6, redEpiOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_28_w32, i64_48_w32] at hexEpi hldEpi hfrEpi
  have hpcEpi : ((0x0da6#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x0dac#32 := rfl
  rw [hpcEpi] at hexEpi
  have hexAll :=
    (((((((((hexT1.trans hexT2).trans hexS0).trans hexS1).trans hexS2).trans hexS3).trans
    hexS4).trans hexS5).trans hexS6).trans hexEpi).trans
    (bioExecPCs_ret_at 0x0dac (by decide) hldEpi rfl rfl rfl)
  have hpcEq :
      ((((((((([0x0cb0#32, 0x0cb4#32, 0x0cb8#32, 0x0cbc#32, 0x0cbe#32, 0x0cc0#32, 0x0cc4#32,
        0x0cc6#32] ++
        [0x0cc8#32, 0x0ccc#32, 0x0cce#32, 0x0cd0#32, 0x0cd2#32, 0x0cd4#32, 0x0cd8#32]) ++
        redS0Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS1Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS2Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS3Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS4Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS5Ops.map fun t => BitVec.ofNat 32 t.1) ++
        redS6Ops.map fun t => BitVec.ofNat 32 t.1) ++
        [0x0da6#32, 0x0da8#32, 0x0daa#32]) ++ [0x0dac#32] = reduce512PCs := rfl
  rw [hpcEq] at hexAll
  -- Memory frame
  have hfrAll : BioFullFrame shIn ⟨fs, gp, ev, fe, ⟨imFinal, im1, im2, im3⟩, emem, flt, irq⟩ :=
    ⟨rfl, (((((((hfrT1.trans hfrT2).trans hfrS0.2).trans hfrS1.2).trans hfrS2.2).trans
      hfrS3.2).trans hfrS4.2).trans hfrS5.2).trans (hfrS6.2.trans hfrEpi)⟩
  have hagAll : imemAgreeOutside im0 imFinal (out.toNat / 4) (out.toNat / 4 + 8) :=
    (((((((hagStep _ 0 _ (by decide) rfl).trans (hagStep _ 4 _ (by decide) rfl)).trans
      (hagStep _ 8 _ (by decide) rfl)).trans (hagStep _ 12 _ (by decide) rfl)).trans
      (hagStep _ 16 _ (by decide) rfl)).trans (hagStep _ 20 _ (by decide) rfl)).trans
      (hagStep _ 24 _ (by decide) rfl)).trans (hagStep _ 28 _ (by decide) rfl)
  refine ⟨_, _, hexAll, hldEpi, hfrAll, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, ?_⟩
  -- Read back out[0..7] from imFinal and sp[0..11] from im0
  have hOutList : readWords imFinal out 8 = [o0, o1, o2, o3, o4, o5, o6, o7] := by
    rw [readWords_8_eq]
    have h0 : imFinal.readWord (out.extractLsb' 2 10) = o0 := by
      have h0' : out = out + 0#32 := by simp
      rw [h0',
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 20 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 16 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 0 4 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h1 : imFinal.readWord ((out + 4#32).extractLsb' 2 10) = o1 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 4 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 4 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 4 20 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 4 16 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 4 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 4 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h2 : imFinal.readWord ((out + 8#32).extractLsb' 2 10) = o2 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 8 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 8 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 8 20 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 8 16 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjOut 8 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h3 : imFinal.readWord ((out + 12#32).extractLsb' 2 10) = o3 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 12 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 12 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 12 20 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 12 16 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h4 : imFinal.readWord ((out + 16#32).extractLsb' 2 10) = o4 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 16 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 16 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 16 20 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h5 : imFinal.readWord ((out + 20#32).extractLsb' 2 10) = o5 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 20 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _
          (hdisjOut 20 24 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h6 : imFinal.readWord ((out + 24#32).extractLsb' 2 10) = o6 := by
      rw [WordMem.readWord_writeWord_ne _
        (hdisjOut 24 28 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h7 : imFinal.readWord ((out + 28#32).extractLsb' 2 10) = o7 :=
      WordMem.readWord_writeWord_same _ _ _
    simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  have hSpList : readWords im0 sp 12 = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] := by
    rw [readWords_12_eq]; simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
      BitVec.add_zero]
  -- Modular arithmetic identity!
  have htopA := red_top_arith w7 t15
  have ho7Nat : o7.toNat = a2.toNat + k7.toNat := red_o7_toNat htopA.2.2.1 hk7Le
  dsimp only [v4_get0]
  rw [hOutList, hSpList]
  have hT16_split :
      limbs32Val ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] ++ [t12, t13, t14, t15]) =
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] +
        2 ^ 256 * limbs32Val [w8, w9, w10, w11, t12, t13, t14, t15] := by
    have hcat : [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] ++ [t12, t13, t14, t15] =
        [w0, w1, w2, w3, w4, w5, w6, w7] ++ [w8, w9, w10, w11, t12, t13, t14, t15] := rfl
    rw [hcat, limbs32Val_append]; rfl
  rw [hT16_split]
  have hredEq : limbs32Val [o0, o1, o2, o3, o4, o5, o6, o7] + top.toNat * p25519 =
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] +
        38 * limbs32Val [w8, w9, w10, w11, t12, t13, t14, t15] := by
    have hp : p25519 = 2 ^ 255 - 19 := rfl
    rw [hp]
    simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
    exact red_combine_arith w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat w6.toNat w7.toNat
      w8.toNat w9.toNat w10.toNat w11.toNat t12.toNat t13.toNat t14.toNat t15.toNat
      o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
      a2.toNat top.toNat cInit.toNat k1.toNat k2.toNat k3.toNat k4.toNat k5.toNat k6.toNat k7.toNat
      htopA.2.1 htopA.2.2.2 hs0A hs1A hs2A hs3A hs4A hs5A hs6A ho7Nat
  exact red_full_mod _ _ _ _ hredEq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
