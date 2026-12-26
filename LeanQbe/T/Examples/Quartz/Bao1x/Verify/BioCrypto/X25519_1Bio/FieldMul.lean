/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldReduce
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Field Multiplication `fe_mul` (`X25519_1Bio.FieldMul`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `fe_mul` (`0x0928`): 48-byte-stack 4x-unrolled `MUL_WIN4` schoolbook
multiplication (`a[0..3] * b[0..7]` + `2^128 * a[4..7] * b[0..7]`) falling through into
`.Lreduce512` (`0x0cb0`). Verified unconditionally for arbitrary 8-word `< 2^256` inputs with
arbitrary aliasing among `out`, `a`, and `b`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec, FIFO & `MUL_WIN4` Arithmetic Lemmas -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤
  a.toNat) (hk32 : k < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : 2 ^ 32 - k < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have h : a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_2_w32 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_12_w32 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
private theorem i64_16_w32 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
private theorem i64_20_w32 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
private theorem i64_24_w32 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_32_w32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
private theorem i64_36_w32 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := rfl
private theorem i64_40_w32 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := rfl
private theorem i64_44_w32 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_m32_w32 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := rfl
private theorem i64_m48_w32 : (-48 : Int64).toBitVec.setWidth 32 = 0xffffffd0#32 := rfl

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem readWords_4_eq (im : Imem) (b : BitVec 32) :
    readWords im b 4 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]; rfl
private theorem bv32_m48_p48 (a : BitVec 32) : a + 0xffffffd0#32 + 48#32 = a := by grind
private theorem bv32_p16_p16_m32 (a : BitVec 32) : a + 16#32 + 16#32 + 0xffffffe0#32 = a := by grind

private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_get2 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 2 = c := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl
private theorem v4_set2 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 2 v = Vec4.mk a b v d :=
  rfl

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private def wmacDst (ai bj w cin : BitVec 32) : BitVec 32 :=
  w + (ai * bj + cin)

private def wmacCarry (ai bj w cin : BitVec 32) : BitVec 32 :=
  let a3 := ai * bj + cin
  let w' := w + a3
  Kraken.RISCV.rvMulhu ai bj + (if a3.ult cin then 1#32 else 0#32) +
    (if w'.ult a3 then 1#32 else 0#32)

private theorem wmac_arith (ai bj w cin : BitVec 32) :
    (wmacDst ai bj w cin).toNat + 2 ^ 32 * (wmacCarry ai bj w cin).toNat =
      ai.toNat * bj.toNat + w.toNat + cin.toNat := by
  dsimp only [wmacDst, wmacCarry]
  have hmul := bv32_mul_mulhu_eq ai bj
  have hc1 := bv32_add_carry_eq (ai * bj) cin
  have hc2 := bv32_add_carry_eq w (ai * bj + cin)
  have hai := ai.isLt; have hbj := bj.isLt; have hw := w.isLt; have hcin := cin.isLt
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hcomb : (w + (ai * bj + cin)).toNat +
      2 ^ 32 * ((Kraken.RISCV.rvMulhu ai bj).toNat +
        (if (ai * bj + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat +
        (if (w + (ai * bj + cin)).ult (ai * bj + cin) then (1#32 : BitVec 32) else 0#32).toNat) =
      ai.toNat * bj.toNat + w.toNat + cin.toNat := by
    rw [ite_bv1_toNat, ite_bv1_toNat]; omega
  have hsumLt : (Kraken.RISCV.rvMulhu ai bj).toNat +
      (if (ai * bj + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat +
      (if (w + (ai * bj + cin)).ult (ai * bj + cin) then (1#32 : BitVec 32) else 0#32).toNat <
        2 ^ 32 := by
    omega
  have hcNat : (Kraken.RISCV.rvMulhu ai bj +
      (if (ai * bj + cin).ult cin then 1#32 else 0#32) +
      (if (w + (ai * bj + cin)).ult (ai * bj + cin) then 1#32 else 0#32)).toNat =
      (Kraken.RISCV.rvMulhu ai bj).toNat +
      (if (ai * bj + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat +
      (if (w + (ai * bj + cin)).ult (ai * bj + cin) then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  rw [hcNat]; exact hcomb

private def p1Out (a0 bj w0 : BitVec 32) : BitVec 32 := a0 * bj + w0

private def p1Carry0 (a0 bj w0 : BitVec 32) : BitVec 32 :=
  Kraken.RISCV.rvMulhu a0 bj + (if (a0 * bj + w0).ult w0 then 1#32 else 0#32)

private theorem p1Head_arith (a0 bj w0 : BitVec 32) :
    (p1Out a0 bj w0).toNat + 2 ^ 32 * (p1Carry0 a0 bj w0).toNat = a0.toNat * bj.toNat + w0.toNat :=
      by
  dsimp only [p1Out, p1Carry0]
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 := bv32_add_carry_eq (a0 * bj) w0
  have ha0 := a0.isLt; have hbj := bj.isLt; have hw0 := w0.isLt
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat < 2 ^ 32 := by
    rw [ite_bv1_toNat]; omega
  have hcar : (Kraken.RISCV.rvMulhu a0 bj + if (a0 * bj + w0).ult w0 then 1#32 else 0#32).toNat =
      (Kraken.RISCV.rvMulhu a0 bj).toNat + (if (a0 * bj + w0).ult w0 then 1 else 0) := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, ite_bv1_toNat]
  rw [hcar]; omega

private def p2Out (a0 bj told w0 : BitVec 32) : BitVec 32 := a0 * bj + told + w0

private def p2Carry0 (a0 bj told w0 : BitVec 32) : BitVec 32 :=
  let s1 := a0 * bj + told
  let s2 := s1 + w0
  Kraken.RISCV.rvMulhu a0 bj + (if s1.ult told then 1#32 else 0#32) +
    (if s2.ult w0 then 1#32 else 0#32)

private theorem p2Head_arith (a0 bj told w0 : BitVec 32) :
    (p2Out a0 bj told w0).toNat + 2 ^ 32 * (p2Carry0 a0 bj told w0).toNat =
      a0.toNat * bj.toNat + told.toNat + w0.toNat := by
  dsimp only [p2Out, p2Carry0]
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 := bv32_add_carry_eq (a0 * bj) told
  have hc2 := bv32_add_carry_eq (a0 * bj + told) w0
  have ha0 := a0.isLt; have hbj := bj.isLt; have ht := told.isLt; have hw0 := w0.isLt
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + told).ult told then (1#32 : BitVec 32) else 0#32).toNat +
      (if (a0 * bj + told + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat < 2 ^ 32 := by
    rw [ite_bv1_toNat, ite_bv1_toNat]; omega
  have hcar : (Kraken.RISCV.rvMulhu a0 bj +
      (if (a0 * bj + told).ult told then 1#32 else 0#32) +
      if (a0 * bj + told + w0).ult w0 then 1#32 else 0#32).toNat =
      (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + told).ult told then 1 else 0) +
      (if (a0 * bj + told + w0).ult w0 then 1 else 0) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat]; omega
  rw [hcar]; omega

/-- Pure functional 1-step `P1_STEP`: returns `(outWord, w1', w2', w3', w0')`. -/
private def p1StepFn (a0 a1 a2 a3 bj w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let out := p1Out a0 bj w0
  let c0 := p1Carry0 a0 bj w0
  let w1' := wmacDst a1 bj w1 c0
  let c1 := wmacCarry a1 bj w1 c0
  let w2' := wmacDst a2 bj w2 c1
  let c2 := wmacCarry a2 bj w2 c1
  let w3' := wmacDst a3 bj w3 c2
  let w0' := wmacCarry a3 bj w3 c2
  (out, w1', w2', w3', w0')

private theorem p1Step_combine_poly
  (B a0 a1 a2 a3 bj w0 w1 w2 w3 out c0 w1' c1 w2' c2 w3' w0' : Nat)
    (h0 : out + B * c0 = a0 * bj + w0)
    (h1 : w1' + B * c1 = a1 * bj + w1 + c0)
    (h2 : w2' + B * c2 = a2 * bj + w2 + c1)
    (h3 : w3' + B * w0' = a3 * bj + w3 + c2) :
    out + B * (w1' + B * (w2' + B * (w3' + B * w0'))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * bj + (w0 + B * (w1 + B * (w2 + B * w3))) := by
  have s2 : w2' + B * (w3' + B * w0') = (a2 + B * a3) * bj + (w2 + B * w3) + c1 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hmul : B * (w3' + B * w0') = B * (a3 * bj) + B * w3 + B * c2 := by
      rw [h3, Nat.mul_add, Nat.mul_add]
    rw [hmul]; omega
  have s1 : w1' + B * (w2' + B * (w3' + B * w0')) =
      (a1 + B * (a2 + B * a3)) * bj + (w1 + B * (w2 + B * w3)) + c0 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hmul : B * (w2' + B * (w3' + B * w0')) =
        B * ((a2 + B * a3) * bj) + B * (w2 + B * w3) + B * c1 := by
      rw [s2, Nat.mul_add, Nat.mul_add]
    rw [hmul]; omega
  rw [Nat.add_mul, Nat.mul_assoc]
  have hmul : B * (w1' + B * (w2' + B * (w3' + B * w0'))) =
      B * ((a1 + B * (a2 + B * a3)) * bj) + B * (w1 + B * (w2 + B * w3)) + B * c0 := by
    rw [s1, Nat.mul_add, Nat.mul_add]
  rw [hmul]; omega

private theorem p1StepFn_arith (a0 a1 a2 a3 bj w0 w1 w2 w3 : BitVec 32) :
    let (out, w1', w2', w3', w0') := p1StepFn a0 a1 a2 a3 bj w0 w1 w2 w3
    out.toNat + 2 ^ 32 * limbs32Val [w1', w2', w3', w0'] =
      limbs32Val [a0, a1, a2, a3] * bj.toNat + limbs32Val [w0, w1, w2, w3] := by
  dsimp only [p1StepFn]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  exact p1Step_combine_poly (2 ^ 32) a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat
    w0.toNat w1.toNat w2.toNat w3.toNat _ _ _ _ _ _ _ _
    (p1Head_arith a0 bj w0) (wmac_arith a1 bj w1 _) (wmac_arith a2 bj w2 _) (wmac_arith a3 bj w3 _)

/-- Pure functional 1-step `P2_STEP`: returns `(outWord, w1', w2', w3', w0')`. -/
private def p2StepFn (a0 a1 a2 a3 bj told w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let out := p2Out a0 bj told w0
  let c0 := p2Carry0 a0 bj told w0
  let w1' := wmacDst a1 bj w1 c0
  let c1 := wmacCarry a1 bj w1 c0
  let w2' := wmacDst a2 bj w2 c1
  let c2 := wmacCarry a2 bj w2 c1
  let w3' := wmacDst a3 bj w3 c2
  let w0' := wmacCarry a3 bj w3 c2
  (out, w1', w2', w3', w0')

private theorem p2StepFn_arith (a0 a1 a2 a3 bj told w0 w1 w2 w3 : BitVec 32) :
    let (out, w1', w2', w3', w0') := p2StepFn a0 a1 a2 a3 bj told w0 w1 w2 w3
    out.toNat + 2 ^ 32 * limbs32Val [w1', w2', w3', w0'] =
      limbs32Val [a0, a1, a2, a3] * bj.toNat + told.toNat + limbs32Val [w0, w1, w2, w3] := by
  dsimp only [p2StepFn]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  have h0' : (p2Out a0 bj told w0).toNat + 2 ^ 32 * (p2Carry0 a0 bj told w0).toNat =
      a0.toNat * bj.toNat + (told.toNat + w0.toNat) := by
    have := p2Head_arith a0 bj told w0; omega
  have hp := p1Step_combine_poly (2 ^ 32) a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat
    (told.toNat + w0.toNat) w1.toNat w2.toNat w3.toNat _ _ _ _ _ _ _ _
    h0' (wmac_arith a1 bj w1 _) (wmac_arith a2 bj w2 _) (wmac_arith a3 bj w3 _)
  omega

/-! ## Decoded Straight-Line Blocks for `fe_mul` (`0x0928..0x0cb0`) -/

private noncomputable def mulPro1Ops : List (Nat × MiniOp × Nat) :=
  [(2344, .imm .addi .x2 .x2 (-48), 2), (2346, .fifoPush 2 .x11, 2),
   (2348, .fifoPush 2 .x10, 2), (2350, .fifoPush 2 .x1, 2),
   (2352, .lw .x8 .x11 0, 2), (2354, .lw .x9 .x11 4, 2), (2356, .lw .x3 .x11 8, 4)]

private noncomputable def mulPro2Ops : List (Nat × MiniOp × Nat) :=
  [(2360, .lw .x4 .x11 12, 4), (2364, .imm .addi .x5 .x0 0, 2),
   (2366, .imm .addi .x6 .x0 0, 2), (2368, .imm .addi .x7 .x0 0, 2),
   (2370, .imm .addi .x26 .x0 0, 2), (2372, .bin .add .x11 .x0 .x2, 2),
   (2374, .imm .addi .x10 .x0 2, 2)]

private noncomputable def wmacOps (pc : Nat) (ai wdst cin cout : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 ai .x27, 4), (pc + 4, .bin .mulhu cout ai .x27, 4),
   (pc + 8, .bin .add .x13 .x13 cin, 2), (pc + 10, .bin .add wdst wdst .x13, 2),
   (pc + 12, .bin .sltu .x15 .x13 cin, 4), (pc + 16, .bin .sltu .x13 wdst .x13, 4),
   (pc + 20, .bin .add cout cout .x15, 2), (pc + 22, .bin .add cout cout .x13, 2)]

private noncomputable def p1HeadOps (pc off : Nat) (w0 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat off), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .add .x13 .x13 w0, 2),
   (pc + 14, .sw .x13 .x11 (Int64.ofNat off), 2), (pc + 16, .bin .sltu .x15 .x13 w0, 4),
   (pc + 20, .bin .add .x1 .x1 .x15, 4)]

private noncomputable def p2HeadOps (pc off : Nat) (w0 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat off), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .lw .x14 .x11 (Int64.ofNat off), 2),
   (pc + 14, .bin .add .x13 .x13 .x14, 2), (pc + 16, .bin .sltu .x15 .x13 .x14, 4),
   (pc + 20, .bin .add .x13 .x13 w0, 2), (pc + 22, .sw .x13 .x11 (Int64.ofNat off), 2),
   (pc + 24, .bin .sltu .x14 .x13 w0, 4), (pc + 28, .bin .add .x1 .x1 .x15, 2),
   (pc + 30, .bin .add .x1 .x1 .x14, 2)]

private noncomputable def mulP1IncOps : List (Nat × MiniOp × Nat) :=
  [(2760, .imm .addi .x12 .x12 16, 2), (2762, .imm .addi .x11 .x11 16, 2),
   (2764, .imm .addi .x10 .x10 (-1), 4)]

private noncomputable def mulMid1Ops : List (Nat × MiniOp × Nat) :=
  [(2772, .sw .x5 .x2 32, 2), (2774, .sw .x6 .x2 36, 2),
   (2776, .sw .x7 .x2 40, 2), (2778, .sw .x26 .x2 44, 2),
   (2780, .imm .addi .x12 .x12 (-32), 2), (2782, .fifoPop .x11 2, 2),
   (2784, .lw .x8 .x11 16, 2), (2786, .lw .x9 .x11 20, 2)]

private noncomputable def mulMid2Ops : List (Nat × MiniOp × Nat) :=
  [(2788, .lw .x3 .x11 24, 4), (2792, .lw .x4 .x11 28, 4),
   (2796, .imm .addi .x5 .x0 0, 2), (2798, .imm .addi .x6 .x0 0, 2),
   (2800, .imm .addi .x7 .x0 0, 2), (2802, .imm .addi .x26 .x0 0, 2),
   (2804, .imm .addi .x11 .x2 16, 2), (2806, .imm .addi .x10 .x0 2, 2)]

private noncomputable def mulP2IncOps : List (Nat × MiniOp × Nat) :=
  [(3224, .imm .addi .x12 .x12 16, 2), (3226, .imm .addi .x11 .x11 16, 2),
   (3228, .imm .addi .x10 .x10 (-1), 4)]

private noncomputable def mulEpiOps : List (Nat × MiniOp × Nat) :=
  [(3236, .bin .add .x3 .x0 .x5, 2), (3238, .bin .add .x27 .x0 .x6, 2),
   (3240, .bin .add .x6 .x0 .x7, 2), (3242, .bin .add .x5 .x0 .x26, 2),
   (3244, .fifoPop .x10 2, 2), (3246, .fifoPop .x1 2, 2)]

private theorem mulPro1_dec : decodeSLBlock 0x0928 7 = some mulPro1Ops := by decide
private theorem mulPro2_dec : decodeSLBlock 0x0938 7 = some mulPro2Ops := by decide
private theorem mulP1Inc_dec : decodeSLBlock 0x0ac8 3 = some mulP1IncOps := by decide
private theorem mulMid1_dec : decodeSLBlock 0x0ad4 8 = some mulMid1Ops := by decide
private theorem mulMid2_dec : decodeSLBlock 0x0ae4 8 = some mulMid2Ops := by decide
private theorem mulP2Inc_dec : decodeSLBlock 0x0c98 3 = some mulP2IncOps := by decide
private theorem mulEpi_dec : decodeSLBlock 0x0ca4 6 = some mulEpiOps := by decide

-- Decode certs for all 4 P1_STEP and 4 P2_STEP blocks (32 sub-blocks total, instant by decide!)
private theorem p1_0h_dec : decodeSLBlock 2376 7 = some (p1HeadOps 2376 0 .x5) := by decide
private theorem p1_0w1_dec : decodeSLBlock 2400 8 = some (wmacOps 2400 .x9 .x6 .x1 .x14) := by
  decide
private theorem p1_0w2_dec : decodeSLBlock 2424 8 = some (wmacOps 2424 .x3 .x7 .x14 .x1) := by
  decide
private theorem p1_0w3_dec : decodeSLBlock 2448 8 = some (wmacOps 2448 .x4 .x26 .x1 .x5) := by
  decide
private theorem p1_1h_dec : decodeSLBlock 2472 7 = some (p1HeadOps 2472 4 .x6) := by decide
private theorem p1_1w1_dec : decodeSLBlock 2496 8 = some (wmacOps 2496 .x9 .x7 .x1 .x14) := by
  decide
private theorem p1_1w2_dec : decodeSLBlock 2520 8 = some (wmacOps 2520 .x3 .x26 .x14 .x1) := by
  decide
private theorem p1_1w3_dec : decodeSLBlock 2544 8 = some (wmacOps 2544 .x4 .x5 .x1 .x6) := by decide
private theorem p1_2h_dec : decodeSLBlock 2568 7 = some (p1HeadOps 2568 8 .x7) := by decide
private theorem p1_2w1_dec : decodeSLBlock 2592 8 = some (wmacOps 2592 .x9 .x26 .x1 .x14) := by
  decide
private theorem p1_2w2_dec : decodeSLBlock 2616 8 = some (wmacOps 2616 .x3 .x5 .x14 .x1) := by
  decide
private theorem p1_2w3_dec : decodeSLBlock 2640 8 = some (wmacOps 2640 .x4 .x6 .x1 .x7) := by decide
private theorem p1_3h_dec : decodeSLBlock 2664 7 = some (p1HeadOps 2664 12 .x26) := by decide
private theorem p1_3w1_dec : decodeSLBlock 2688 8 = some (wmacOps 2688 .x9 .x5 .x1 .x14) := by
  decide
private theorem p1_3w2_dec : decodeSLBlock 2712 8 = some (wmacOps 2712 .x3 .x6 .x14 .x1) := by
  decide
private theorem p1_3w3_dec : decodeSLBlock 2736 8 = some (wmacOps 2736 .x4 .x7 .x1 .x26) := by
  decide

private theorem p2_0h_dec : decodeSLBlock 2808 11 = some (p2HeadOps 2808 0 .x5) := by decide
private theorem p2_0w1_dec : decodeSLBlock 2840 8 = some (wmacOps 2840 .x9 .x6 .x1 .x14) := by
  decide
private theorem p2_0w2_dec : decodeSLBlock 2864 8 = some (wmacOps 2864 .x3 .x7 .x14 .x1) := by
  decide
private theorem p2_0w3_dec : decodeSLBlock 2888 8 = some (wmacOps 2888 .x4 .x26 .x1 .x5) := by
  decide
private theorem p2_1h_dec : decodeSLBlock 2912 11 = some (p2HeadOps 2912 4 .x6) := by decide
private theorem p2_1w1_dec : decodeSLBlock 2944 8 = some (wmacOps 2944 .x9 .x7 .x1 .x14) := by
  decide
private theorem p2_1w2_dec : decodeSLBlock 2968 8 = some (wmacOps 2968 .x3 .x26 .x14 .x1) := by
  decide
private theorem p2_1w3_dec : decodeSLBlock 2992 8 = some (wmacOps 2992 .x4 .x5 .x1 .x6) := by decide
private theorem p2_2h_dec : decodeSLBlock 3016 11 = some (p2HeadOps 3016 8 .x7) := by decide
private theorem p2_2w1_dec : decodeSLBlock 3048 8 = some (wmacOps 3048 .x9 .x26 .x1 .x14) := by
  decide
private theorem p2_2w2_dec : decodeSLBlock 3072 8 = some (wmacOps 3072 .x3 .x5 .x14 .x1) := by
  decide
private theorem p2_2w3_dec : decodeSLBlock 3096 8 = some (wmacOps 3096 .x4 .x6 .x1 .x7) := by decide
private theorem p2_3h_dec : decodeSLBlock 3120 11 = some (p2HeadOps 3120 12 .x26) := by decide
private theorem p2_3w1_dec : decodeSLBlock 3152 8 = some (wmacOps 3152 .x9 .x5 .x1 .x14) := by
  decide
private theorem p2_3w2_dec : decodeSLBlock 3176 8 = some (wmacOps 3176 .x3 .x6 .x14 .x1) := by
  decide
private theorem p2_3w3_dec : decodeSLBlock 3200 8 = some (wmacOps 3200 .x4 .x7 .x1 .x26) := by
  decide

@[expose] public section

def p1StepPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
   BitVec.ofNat 32 (pc + 20),
   BitVec.ofNat 32 (pc + 24), BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 32),
   BitVec.ofNat 32 (pc + 34), BitVec.ofNat 32 (pc + 36), BitVec.ofNat 32 (pc + 40),
   BitVec.ofNat 32 (pc + 44), BitVec.ofNat 32 (pc + 46),
   BitVec.ofNat 32 (pc + 48), BitVec.ofNat 32 (pc + 52), BitVec.ofNat 32 (pc + 56),
   BitVec.ofNat 32 (pc + 58), BitVec.ofNat 32 (pc + 60), BitVec.ofNat 32 (pc + 64),
   BitVec.ofNat 32 (pc + 68), BitVec.ofNat 32 (pc + 70),
   BitVec.ofNat 32 (pc + 72), BitVec.ofNat 32 (pc + 76), BitVec.ofNat 32 (pc + 80),
   BitVec.ofNat 32 (pc + 82), BitVec.ofNat 32 (pc + 84), BitVec.ofNat 32 (pc + 88),
   BitVec.ofNat 32 (pc + 92), BitVec.ofNat 32 (pc + 94)]

def p2StepPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
   BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
   BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 30),
   BitVec.ofNat 32 (pc + 32), BitVec.ofNat 32 (pc + 36), BitVec.ofNat 32 (pc + 40),
   BitVec.ofNat 32 (pc + 42), BitVec.ofNat 32 (pc + 44), BitVec.ofNat 32 (pc + 48),
   BitVec.ofNat 32 (pc + 52), BitVec.ofNat 32 (pc + 54),
   BitVec.ofNat 32 (pc + 56), BitVec.ofNat 32 (pc + 60), BitVec.ofNat 32 (pc + 64),
   BitVec.ofNat 32 (pc + 66), BitVec.ofNat 32 (pc + 68), BitVec.ofNat 32 (pc + 72),
   BitVec.ofNat 32 (pc + 76), BitVec.ofNat 32 (pc + 78),
   BitVec.ofNat 32 (pc + 80), BitVec.ofNat 32 (pc + 84), BitVec.ofNat 32 (pc + 88),
   BitVec.ofNat 32 (pc + 90), BitVec.ofNat 32 (pc + 92), BitVec.ofNat 32 (pc + 96),
   BitVec.ofNat 32 (pc + 100), BitVec.ofNat 32 (pc + 102)]

def mulP1IterPCs : List (BitVec 32) :=
  p1StepPCs 2376 ++ p1StepPCs 2472 ++ p1StepPCs 2568 ++ p1StepPCs 2664 ++
  [0x0ac8#32, 0x0aca#32, 0x0acc#32, 0x0ad0#32]

def mulP2IterPCs : List (BitVec 32) :=
  p2StepPCs 2808 ++ p2StepPCs 2912 ++ p2StepPCs 3016 ++ p2StepPCs 3120 ++
  [0x0c98#32, 0x0c9a#32, 0x0c9c#32, 0x0ca0#32]

def feMulPCs : List (BitVec 32) :=
  [0x0928#32, 0x092a#32, 0x092c#32, 0x092e#32, 0x0930#32, 0x0932#32, 0x0934#32,
   0x0938#32, 0x093c#32, 0x093e#32, 0x0940#32, 0x0942#32, 0x0944#32, 0x0946#32] ++
  mulP1IterPCs ++ mulP1IterPCs ++
  [0x0ad4#32, 0x0ad6#32, 0x0ad8#32, 0x0ada#32, 0x0adc#32, 0x0ade#32, 0x0ae0#32, 0x0ae2#32,
   0x0ae4#32, 0x0ae8#32, 0x0aec#32, 0x0aee#32, 0x0af0#32, 0x0af2#32, 0x0af4#32, 0x0af6#32] ++
  mulP2IterPCs ++ mulP2IterPCs ++
  [0x0ca4#32, 0x0ca6#32, 0x0ca8#32, 0x0caa#32, 0x0cac#32, 0x0cae#32] ++
  reduce512PCs

end

/-! ## Generic `P1_STEP` & `P2_STEP` Execution Helpers (4 Register Rotations) -/

private def rotRegs : Fin 4 →
  Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7, .x26)
  | ⟨1, _⟩ => (.x6, .x7, .x26, .x5)
  | ⟨2, _⟩ => (.x7, .x26, .x5, .x6)
  | ⟨3, _⟩ => (.x26, .x5, .x6, .x7)

private def rotVals (t0 t1 t2 x26 : BitVec 32) :
    Fin 4 → BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (t0, t1, t2, x26)
  | ⟨1, _⟩ => (t1, t2, x26, t0)
  | ⟨2, _⟩ => (t2, x26, t0, t1)
  | ⟨3, _⟩ => (x26, t0, t1, t2)

private def unrotVals (w1 w2 w3 w0 : BitVec 32) :
    Fin 4 → BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (w0, w1, w2, w3)
  | ⟨1, _⟩ => (w3, w0, w1, w2)
  | ⟨2, _⟩ => (w2, w3, w0, w1)
  | ⟨3, _⟩ => (w1, w2, w3, w0)

private theorem wmac_step_a1 (rot : Fin 4) {pc : Nat} {pcNext : BitVec 32} {sh : BioSharedState}
    {c0 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 bj : BitVec 32}
    (hdec : decodeSLBlock pc 8 = some (wmacOps pc .x9 (rotRegs rot).2.1 .x1 .x14))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = pcNext)
    (hload : x25519Loaded sh) :
    let (_, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ c' t0' t1' t2' x26' w1' c1v,
      let (_, u1, u2, u3) := rotVals t0' t1' t2' x26' rot
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22)]
        ⟨BitVec.ofNat 32 pc, ⟨c0, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, bj, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧ c'.regs.X10 = cnt ∧ c'.regs.X11 = dstP ∧
        c'.regs.X12 = bP ∧
      c'.regs.X14 = c1v ∧ c'.eventMask = bj ∧
      u1 = w1' ∧ u2 = w2 ∧ u3 = w3 ∧
      w1'.toNat + 2 ^ 32 * c1v.toNat = a1v.toNat * bj.toNat + w1.toNat + c0.toNat := by
  let w1v := (rotVals t0 t1 t2 x26 rot).2.1
  rcases rot with ⟨_ | _ | _ | _ | r, hr⟩
  case succ.succ.succ.succ => omega
  all_goals {
    dsimp only [w1v, rotRegs, rotVals, wmacOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨c0, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
        x26, bj, false, none⟩
    obtain ⟨hex, _, _, _, _⟩ :=
      bioExecPCs_of_slBlock 8 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    dsimp only [cIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hex
    rw [hpcN] at hex
    have har := wmac_arith a1v bj w1v c0
    dsimp only [w1v, rotVals, wmacDst, wmacCarry] at har
    exact ⟨_, _, _, _, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har⟩ }

private theorem wmac_step_a2 (rot : Fin 4) {pc : Nat} {pcNext : BitVec 32} {sh : BioSharedState}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 c1v x15 x26 bj : BitVec 32}
    (hdec : decodeSLBlock pc 8 = some (wmacOps pc .x3 (rotRegs rot).2.2.1 .x14 .x1))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = pcNext)
    (hload : x25519Loaded sh) :
    let (_, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ c' t0' t1' t2' x26' w2' c2v,
      let (_, u1, u2, u3) := rotVals t0' t1' t2' x26' rot
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22)]
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, c1v, x15⟩,
          x26, bj, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = c2v ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧ c'.regs.X10 = cnt ∧ c'.regs.X11 = dstP ∧
        c'.regs.X12 = bP ∧
      c'.eventMask = bj ∧
      u1 = w1 ∧ u2 = w2' ∧ u3 = w3 ∧
      w2'.toNat + 2 ^ 32 * c2v.toNat = a2v.toNat * bj.toNat + w2.toNat + c1v.toNat := by
  let w2v := (rotVals t0 t1 t2 x26 rot).2.2.1
  rcases rot with ⟨_ | _ | _ | _ | r, hr⟩
  case succ.succ.succ.succ => omega
  all_goals {
    dsimp only [w2v, rotRegs, rotVals, wmacOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, c1v, x15⟩,
        x26, bj, false, none⟩
    obtain ⟨hex, _, _, _, _⟩ :=
      bioExecPCs_of_slBlock 8 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    dsimp only [cIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hex
    rw [hpcN] at hex
    have har := wmac_arith a2v bj w2v c1v
    dsimp only [w2v, rotVals, wmacDst, wmacCarry] at har
    exact ⟨_, _, _, _, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har⟩ }

private theorem wmac_step_a3 (rot : Fin 4) {pc : Nat} {pcNext : BitVec 32} {sh : BioSharedState}
    {c2v sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 bj : BitVec 32}
    (hdec : decodeSLBlock pc 8 = some (wmacOps pc .x4 (rotRegs rot).2.2.2 .x1 (rotRegs rot).1))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = pcNext)
    (hload : x25519Loaded sh) :
    let (_, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ c' t0' t1' t2' x26' w3' w0',
      let (u0, u1, u2, u3) := rotVals t0' t1' t2' x26' ⟨(rot.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22)]
        ⟨BitVec.ofNat 32 pc,
          ⟨c2v, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩, x26, bj, false,
            none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧ c'.regs.X10 = cnt ∧ c'.regs.X11 = dstP ∧
        c'.regs.X12 = bP ∧
      u0 = w1 ∧ u1 = w2 ∧ u2 = w3' ∧ u3 = w0' ∧
      w3'.toNat + 2 ^ 32 * w0'.toNat = a3v.toNat * bj.toNat + w3.toNat + c2v.toNat := by
  let w3v := (rotVals t0 t1 t2 x26 rot).2.2.2
  rcases rot with ⟨_ | _ | _ | _ | r, hr⟩
  case succ.succ.succ.succ => omega
  all_goals {
    dsimp only [w3v, rotRegs, rotVals, wmacOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨c2v, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
        x26, bj, false, none⟩
    obtain ⟨hex, _, _, _, _⟩ :=
      bioExecPCs_of_slBlock 8 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    dsimp only [cIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hex
    rw [hpcN] at hex
    have har := wmac_arith a3v bj w3v c2v
    dsimp only [w3v, rotVals, wmacDst, wmacCarry] at har
    exact ⟨_, _, _, _, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har⟩ }

private theorem p1_step_exec (rot : Fin 4) {pc off : Nat} {pcNext : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hdecH : decodeSLBlock pc 7 = some (p1HeadOps pc off (rotRegs rot).1))
    (hdec1 : decodeSLBlock (pc + 24) 8 = some (wmacOps (pc + 24) .x9 (rotRegs rot).2.1 .x1 .x14))
    (hdec2 : decodeSLBlock (pc + 48) 8 = some (wmacOps (pc + 48) .x3 (rotRegs rot).2.2.1 .x14 .x1))
    (hdec3 : decodeSLBlock (pc + 72) 8 =
      some (wmacOps (pc + 72) .x4 (rotRegs rot).2.2.2 .x1 (rotRegs rot).1))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hpc1 : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 24))
    (hpc2 : BitVec.ofNat 32 (pc + 24) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 48))
    (hpc3 : BitVec.ofNat 32 (pc + 48) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 72))
    (hpc4 : BitVec.ofNat 32 (pc + 72) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      pcNext)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hbPre : (bP + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (bP + BitVec.ofNat 32 off).toNat % 4 = 0)
    (hdPre : 0x0F10 ≤ (dstP + BitVec.ofNat 32 off).toNat ∧
      (dstP + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (dstP + BitVec.ofNat 32 off).toNat % 4 = 0) :
    let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
    let (w0, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ c' out t0' t1' t2' x26',
      let im' := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, u2, u3) := rotVals t0' t1' t2' x26' ⟨(rot.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (p1StepPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧ c'.regs.X10 = cnt ∧ c'.regs.X11 = dstP ∧
        c'.regs.X12 = bP ∧
      out.toNat + 2 ^ 32 * limbs32Val [u0, u1, u2, u3] =
        limbs32Val [a0v, a1v, a2v, a3v] * bj.toNat + limbs32Val [w0, w1, w2, w3] := by
  let w0v := (rotVals t0 t1 t2 x26 rot).1
  let w1v := (rotVals t0 t1 t2 x26 rot).2.1
  let w2v := (rotVals t0 t1 t2 x26 rot).2.2.1
  let w3v := (rotVals t0 t1 t2 x26 rot).2.2.2
  let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
  have hhead : ∃ out c0v,
      let imA := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20)]
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨BitVec.ofNat 32 (pc + 24), ⟨c0v, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP,
          out, x14, if out.ult w0v then 1#32 else 0#32⟩, x26, bj, false, none⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioNonFifoFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      out.toNat + 2 ^ 32 * c0v.toNat = a0v.toNat * bj.toNat + w0v.toNat := by
    rcases rot with ⟨_ | _ | _ | _ | r, hr⟩
    case succ.succ.succ.succ => omega
    all_goals {
      dsimp only [w0v, rotRegs, rotVals, p1HeadOps] at hdecH ⊢
      let cIn : BioCoreState :=
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
      let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      obtain ⟨hexH, hldH, hfrH, _, _⟩ :=
        bioExecPCs_of_slBlock 7 pc _ cIn shIn hdecH hload rfl rfl rfl (by
          dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
            evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
          rw [hoff]
          exact ⟨hbPre, trivial, trivial, trivial, hdPre, trivial, trivial, trivial⟩)
      dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexH hldH hfrH
      simp only [v4_get0, v4_set0, hoff] at hexH hldH hfrH
      rw [hpc1] at hexH
      exact ⟨_, _, hexH, hldH, hfrH, p1Head_arith a0v bj _⟩ }
  rcases hhead with ⟨out, c0v, hexH, hldH, hfrH, har0⟩
  obtain ⟨c2, r0a, r1a, r2a, r3a, w1', c1v, hex1, hnt1, hnp1, hpc1', hsp1, ha21, ha31,
    ht01, ht11, ht21, hx261, ha01, ha11, hcnt1, hdp1, hbp1, hx141, hem1, hu1a, hu2a, hu3a, har1⟩ :=
    wmac_step_a1 rot hdec1 hpc2 hldH
  rcases c2 with ⟨p2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2, e2,
    tr2, pw2⟩
  dsimp only at hnt1 hnp1 hpc1' hsp1 ha21 ha31 ht01 ht11 ht21 hx261 ha01 ha11
  dsimp only at hcnt1 hdp1 hbp1 hx141 hem1
  subst tr2 pw2 p2 y2 y3 y4 y5 y6 y7 g2 y8 y9 y10 y11 y12 y14 e2
  obtain ⟨c3, r0b, r1b, r2b, r3b, w2', c2v, hex2, hnt2, hnp2, hpc2', hx12, hsp2, ha22, ha32,
    ht02, ht12, ht22, hx262, ha02, ha12, hcnt2, hdp2, hbp2, hem2, hu1b, hu2b, hu3b, har2⟩ :=
    wmac_step_a2 rot hdec2 hpc3 hldH
  rcases c3 with ⟨p3, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g3, e3,
    tr3, pw3⟩
  dsimp only at hnt2 hnp2 hpc2' hx12 hsp2 ha22 ha32 ht02 ht12 ht22 hx262 ha02 ha12 hcnt2 hdp2 hbp2
  dsimp only at hem2
  subst tr3 pw3 p3 y1 y2 y3 y4 y5 y6 y7 g3 y8 y9 y10 y11 y12 e3
  obtain ⟨c4, r0c, r1c, r2c, r3c, w3', w0', hex3, hnt3, hnp3, hpc3', hsp3, ha23, ha33,
    ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, hu0c, hu1c, hu2c, hu3c, har3⟩ :=
    wmac_step_a3 rot hdec3 hpc4 hldH
  have hexAll := ((hexH.trans hex1).trans hex2).trans hex3
  have hpcEq : ((([BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
      BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
      BitVec.ofNat 32 (pc + 20)] ++
      [BitVec.ofNat 32 (pc + 24), BitVec.ofNat 32 (pc + 24 + 4), BitVec.ofNat 32 (pc + 24 + 8),
       BitVec.ofNat 32 (pc + 24 + 10), BitVec.ofNat 32 (pc + 24 + 12),
         BitVec.ofNat 32 (pc + 24 + 16),
       BitVec.ofNat 32 (pc + 24 + 20), BitVec.ofNat 32 (pc + 24 + 22)]) ++
      [BitVec.ofNat 32 (pc + 48), BitVec.ofNat 32 (pc + 48 + 4), BitVec.ofNat 32 (pc + 48 + 8),
       BitVec.ofNat 32 (pc + 48 + 10), BitVec.ofNat 32 (pc + 48 + 12),
         BitVec.ofNat 32 (pc + 48 + 16),
       BitVec.ofNat 32 (pc + 48 + 20), BitVec.ofNat 32 (pc + 48 + 22)]) ++
      [BitVec.ofNat 32 (pc + 72), BitVec.ofNat 32 (pc + 72 + 4), BitVec.ofNat 32 (pc + 72 + 8),
       BitVec.ofNat 32 (pc + 72 + 10), BitVec.ofNat 32 (pc + 72 + 12),
         BitVec.ofNat 32 (pc + 72 + 16),
       BitVec.ofNat 32 (pc + 72 + 20), BitVec.ofNat 32 (pc + 72 + 22)]) = p1StepPCs pc := by
    simp only [p1StepPCs, List.cons_append, List.nil_append, Nat.add_assoc]
  rw [hpcEq] at hexAll
  rw [hu2a] at har2; rw [hu3b, hu3a] at har3
  refine ⟨c4, out, r0c, r1c, r2c, r3c, hexAll, hldH, ⟨rfl, hfrH⟩, hnt3, hnp3, hpc3',
    hsp3, ha23, ha33, ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, ?_⟩
  rw [hu0c, hu1b, hu1a, hu1c, hu2b, hu2c, hu3c]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  exact p1Step_combine_poly (2 ^ 32) a0v.toNat a1v.toNat a2v.toNat a3v.toNat bj.toNat
    w0v.toNat w1v.toNat w2v.toNat w3v.toNat out.toNat c0v.toNat w1'.toNat c1v.toNat
    w2'.toNat c2v.toNat w3'.toNat w0'.toNat har0 har1 har2 har3

private theorem p2_step_exec (rot : Fin 4) {pc off : Nat} {pcNext : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hdecH : decodeSLBlock pc 11 = some (p2HeadOps pc off (rotRegs rot).1))
    (hdec1 : decodeSLBlock (pc + 32) 8 = some (wmacOps (pc + 32) .x9 (rotRegs rot).2.1 .x1 .x14))
    (hdec2 : decodeSLBlock (pc + 56) 8 = some (wmacOps (pc + 56) .x3 (rotRegs rot).2.2.1 .x14 .x1))
    (hdec3 : decodeSLBlock (pc + 80) 8 =
      some (wmacOps (pc + 80) .x4 (rotRegs rot).2.2.2 .x1 (rotRegs rot).1))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hpc1 : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 = BitVec.ofNat 32 (pc + 32))
    (hpc2 : BitVec.ofNat 32 (pc + 32) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 56))
    (hpc3 : BitVec.ofNat 32 (pc + 56) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 80))
    (hpc4 : BitVec.ofNat 32 (pc + 80) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      pcNext)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hbPre : (bP + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (bP + BitVec.ofNat 32 off).toNat % 4 = 0)
    (hdPre : 0x0F10 ≤ (dstP + BitVec.ofNat 32 off).toNat ∧
      (dstP + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (dstP + BitVec.ofNat 32 off).toNat % 4 = 0) :
    let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
    let told := im0.readWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10)
    let (w0, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ c' out t0' t1' t2' x26',
      let im' := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, u2, u3) := rotVals t0' t1' t2' x26' ⟨(rot.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (p2StepPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧ c'.regs.X10 = cnt ∧ c'.regs.X11 = dstP ∧
        c'.regs.X12 = bP ∧
      out.toNat + 2 ^ 32 * limbs32Val [u0, u1, u2, u3] =
        limbs32Val [a0v, a1v, a2v, a3v] * bj.toNat + told.toNat + limbs32Val [w0, w1, w2, w3] := by
  let w0v := (rotVals t0 t1 t2 x26 rot).1
  let w1v := (rotVals t0 t1 t2 x26 rot).2.1
  let w2v := (rotVals t0 t1 t2 x26 rot).2.2.1
  let w3v := (rotVals t0 t1 t2 x26 rot).2.2.2
  let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
  let told := im0.readWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10)
  have hhead : ∃ out c0v,
      let imA := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
        BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 30)]
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨BitVec.ofNat 32 (pc + 32), ⟨c0v, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP,
          out, if out.ult w0v then 1#32 else 0#32,
            if (a0v * bj + told).ult told then 1#32 else 0#32⟩,
          x26, bj, false, none⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioNonFifoFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      out.toNat + 2 ^ 32 * c0v.toNat = a0v.toNat * bj.toNat + told.toNat + w0v.toNat := by
    rcases rot with ⟨_ | _ | _ | _ | r, hr⟩
    case succ.succ.succ.succ => omega
    all_goals {
      dsimp only [w0v, rotRegs, rotVals, p2HeadOps] at hdecH ⊢
      let cIn : BioCoreState :=
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
      let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      obtain ⟨hexH, hldH, hfrH, _, _⟩ :=
        bioExecPCs_of_slBlock 11 pc _ cIn shIn hdecH hload rfl rfl rfl (by
          dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
            evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
          rw [hoff]
          exact ⟨hbPre, trivial, trivial, ⟨hdPre.2.1, hdPre.2.2⟩, trivial, trivial, trivial,
            hdPre, trivial, trivial, trivial, trivial⟩)
      dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
        evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexH hldH hfrH
      simp only [v4_get0, v4_set0, hoff] at hexH hldH hfrH
      rw [hpc1] at hexH
      exact ⟨_, _, hexH, hldH, hfrH, p2Head_arith a0v bj told _⟩ }
  rcases hhead with ⟨out, c0v, hexH, hldH, hfrH, har0⟩
  obtain ⟨c2, r0a, r1a, r2a, r3a, w1', c1v, hex1, hnt1, hnp1, hpc1', hsp1, ha21, ha31,
    ht01, ht11, ht21, hx261, ha01, ha11, hcnt1, hdp1, hbp1, hx141, hem1, hu1a, hu2a, hu3a, har1⟩ :=
    wmac_step_a1 rot hdec1 hpc2 hldH
  rcases c2 with ⟨p2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2, e2,
    tr2, pw2⟩
  dsimp only at hnt1 hnp1 hpc1' hsp1 ha21 ha31 ht01 ht11 ht21 hx261 ha01 ha11
  dsimp only at hcnt1 hdp1 hbp1 hx141 hem1
  subst tr2 pw2 p2 y2 y3 y4 y5 y6 y7 g2 y8 y9 y10 y11 y12 y14 e2
  obtain ⟨c3, r0b, r1b, r2b, r3b, w2', c2v, hex2, hnt2, hnp2, hpc2', hx12, hsp2, ha22, ha32,
    ht02, ht12, ht22, hx262, ha02, ha12, hcnt2, hdp2, hbp2, hem2, hu1b, hu2b, hu3b, har2⟩ :=
    wmac_step_a2 rot hdec2 hpc3 hldH
  rcases c3 with ⟨p3, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g3, e3,
    tr3, pw3⟩
  dsimp only at hnt2 hnp2 hpc2' hx12 hsp2 ha22 ha32 ht02 ht12 ht22 hx262 ha02 ha12 hcnt2 hdp2 hbp2
  dsimp only at hem2
  subst tr3 pw3 p3 y1 y2 y3 y4 y5 y6 y7 g3 y8 y9 y10 y11 y12 e3
  obtain ⟨c4, r0c, r1c, r2c, r3c, w3', w0', hex3, hnt3, hnp3, hpc3', hsp3, ha23, ha33,
    ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, hu0c, hu1c, hu2c, hu3c, har3⟩ :=
    wmac_step_a3 rot hdec3 hpc4 hldH
  have hexAll := ((hexH.trans hex1).trans hex2).trans hex3
  have hpcEq : ((([BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
      BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
      BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
      BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 30)] ++
      [BitVec.ofNat 32 (pc + 32), BitVec.ofNat 32 (pc + 32 + 4), BitVec.ofNat 32 (pc + 32 + 8),
       BitVec.ofNat 32 (pc + 32 + 10), BitVec.ofNat 32 (pc + 32 + 12),
         BitVec.ofNat 32 (pc + 32 + 16),
       BitVec.ofNat 32 (pc + 32 + 20), BitVec.ofNat 32 (pc + 32 + 22)]) ++
      [BitVec.ofNat 32 (pc + 56), BitVec.ofNat 32 (pc + 56 + 4), BitVec.ofNat 32 (pc + 56 + 8),
       BitVec.ofNat 32 (pc + 56 + 10), BitVec.ofNat 32 (pc + 56 + 12),
         BitVec.ofNat 32 (pc + 56 + 16),
       BitVec.ofNat 32 (pc + 56 + 20), BitVec.ofNat 32 (pc + 56 + 22)]) ++
      [BitVec.ofNat 32 (pc + 80), BitVec.ofNat 32 (pc + 80 + 4), BitVec.ofNat 32 (pc + 80 + 8),
       BitVec.ofNat 32 (pc + 80 + 10), BitVec.ofNat 32 (pc + 80 + 12),
         BitVec.ofNat 32 (pc + 80 + 16),
       BitVec.ofNat 32 (pc + 80 + 20), BitVec.ofNat 32 (pc + 80 + 22)]) = p2StepPCs pc := by
    simp only [p2StepPCs, List.cons_append, List.nil_append, Nat.add_assoc]
  rw [hpcEq] at hexAll
  rw [hu2a] at har2; rw [hu3b, hu3a] at har3
  refine ⟨c4, out, r0c, r1c, r2c, r3c, hexAll, hldH, ⟨rfl, hfrH⟩, hnt3, hnp3, hpc3',
    hsp3, ha23, ha33, ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, ?_⟩
  rw [hu0c, hu1b, hu1a, hu1c, hu2b, hu2c, hu3c]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  have har0' : out.toNat + 2 ^ 32 * c0v.toNat = a0v.toNat * bj.toNat + (told.toNat + w0v.toNat) :=
    by
    rw [← Nat.add_assoc]; exact har0
  have hp := p1Step_combine_poly (2 ^ 32) a0v.toNat a1v.toNat a2v.toNat a3v.toNat bj.toNat
    (told.toNat + w0v.toNat) w1v.toNat w2v.toNat w3v.toNat out.toNat c0v.toNat w1'.toNat c1v.toNat
    w2'.toNat c2v.toNat w3'.toNat w0'.toNat har0' har1 har2 har3
  dsimp only [w0v, w1v, w2v, w3v, bj, told, rotVals] at hp ⊢
  rw [hp]; ac_rfl

/-! ## 4-Word Pass Helpers (`.Lp1_4x` and `.Lp2_4x` Single Iteration) -/

private theorem mul_p1_iter {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32)
    (hdLo : 0x0F10 ≤ dstP.toNat) (hdHi : dstP.toNat + 16 ≤ 0x1000) (hdAl : dstP.toNat % 4 = 0)
    (hbHi : bP.toNat + 16 ≤ 0x1000) (hbAl : bP.toNat % 4 = 0)
    (hdisj : dstP.toNat + 16 ≤ bP.toNat ∨ bP.toNat + 16 ≤ dstP.toNat) :
    ∃ c' im' t0' t1' t2' x26',
      BioExecPCs mulP1IterPCs
        ⟨0x0948#32, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if cnt = 2#32 then 0x0948#32 else 0x0ad4#32) ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧
      c'.regs.X10 = (if cnt = 2#32 then 1#32 else 0#32) ∧
      c'.regs.X11 = dstP + 16#32 ∧ c'.regs.X12 = bP + 16#32 ∧
      imemAgreeOutside im0 im' (dstP.toNat / 4) (dstP.toNat / 4 + 4) ∧
      limbs32Val (readWords im' dstP 4) + 2 ^ 128 * limbs32Val [t0', t1', t2', x26'] =
        limbs32Val [a0v, a1v, a2v, a3v] * limbs32Val (readWords im0 bP 4) +
          limbs32Val [t0, t1, t2, x26] := by
  have hd0 : (dstP + 0#32).toNat = dstP.toNat := by simp
  have hd4 : (dstP + 4#32).toNat = dstP.toNat + 4 := addr_add_toNat (by omega)
  have hd8 : (dstP + 8#32).toNat = dstP.toNat + 8 := addr_add_toNat (by omega)
  have hd12 : (dstP + 12#32).toNat = dstP.toNat + 12 := addr_add_toNat (by omega)
  have hb0 : (bP + 0#32).toNat = bP.toNat := by simp
  have hb4 : (bP + 4#32).toNat = bP.toNat + 4 := addr_add_toNat (by omega)
  have hb8 : (bP + 8#32).toNat = bP.toNat + 8 := addr_add_toNat (by omega)
  have hb12 : (bP + 12#32).toNat = bP.toNat + 12 := addr_add_toNat (by omega)
  have hdisjBD : ∀ (k m : Nat), k < 16 → k % 4 = 0 → m < 16 → m % 4 = 0 →
      (dstP + BitVec.ofNat 32 k).extractLsb' 2 10 ≠ (bP + BitVec.ofNat 32 m).extractLsb' 2 10 := by
    intro k m hk hka hm hma heq
    have hmN : (bP + BitVec.ofNat 32 m).toNat = bP.toNat + m := addr_add_toNat (by omega)
    have hkN : (dstP + BitVec.ofNat 32 k).toNat = dstP.toNat + k := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hmN, hkN] at this; omega
  have hdisjD : ∀ (k1 k2 : Nat), k1 < 16 → k2 < 16 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (dstP + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (dstP + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
        by
    intro k1 k2 hk1 hk2 ha1 ha2 hne heq
    have h1 : (dstP + BitVec.ofNat 32 k1).toNat = dstP.toNat + k1 := addr_add_toNat (by omega)
    have h2 : (dstP + BitVec.ofNat 32 k2).toNat = dstP.toNat + k2 := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h1, h2] at this; omega
  let b0 := im0.readWord ((bP + 0#32).extractLsb' 2 10)
  let b1 := im0.readWord ((bP + 4#32).extractLsb' 2 10)
  let b2 := im0.readWord ((bP + 8#32).extractLsb' 2 10)
  let b3 := im0.readWord ((bP + 12#32).extractLsb' 2 10)
  -- 4 P1_STEP calls (each returning fresh opaque out & carry regs -> ZERO term blowup!)
  obtain ⟨c0, o0, u0, u1, u2, u3, hex0, hld0, hfr0, hnt0, hnp0, hpc0, hsp0, ha20, ha30,
    ht00, ht10, ht20, hx260, ha00, ha10, hcnt0, hdp0, hbp0, ha0Eq⟩ :=
    p1_step_exec ⟨0, by decide⟩ (pc := 2376) (off := 0) (pcNext := 2472#32)
      p1_0h_dec p1_0w1_dec p1_0w2_dec p1_0w3_dec rfl rfl rfl rfl rfl hload
      ⟨by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hb0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hb0]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega⟩
  let imA := im0.writeWord ((dstP + 0#32).extractLsb' 2 10) o0
  rcases c0 with ⟨p0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g0, e0,
    tr0, pw0⟩
  dsimp only [rotVals] at hnt0 hnp0 hpc0 hsp0 ha20 ha30 ht00 ht10 ht20 hx260 ha00 ha10
  dsimp only [rotVals] at hcnt0 hdp0 hbp0 ha0Eq
  subst tr0 pw0 p0 y2 y3 y4 y5 y6 y7 g0
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c1, o1, v0, v1, v2, v3, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hsp1, ha21, ha31,
    ht01, ht11, ht21, hx261, ha01, ha11, hcnt1, hdp1, hbp1, ha1Eq⟩ :=
    p1_step_exec ⟨1, by decide⟩ (pc := 2472) (off := 4) (pcNext := 2568#32)
      p1_1h_dec p1_1w1_dec p1_1w2_dec p1_1w3_dec rfl rfl rfl rfl rfl hld0
      ⟨by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hb4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hb4]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega⟩
  have hb1Eq : imA.readWord ((bP + 4#32).extractLsb' 2 10) = b1 :=
    WordMem.readWord_writeWord_ne _ (hdisjBD 0 4 (by decide) rfl (by decide) rfl) _
  rw [hb1Eq] at ha1Eq
  let imB := imA.writeWord ((dstP + 4#32).extractLsb' 2 10) o1
  rcases c1 with ⟨p1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g1, e1,
    tr1, pw1⟩
  dsimp only [rotVals] at hnt1 hnp1 hpc1 hsp1 ha21 ha31 ht01 ht11 ht21 hx261 ha01 ha11 hcnt1 hdp1
  dsimp only [rotVals] at hbp1 ha1Eq
  subst tr1 pw1 p1 y2 y3 y4 y5 y6 y7 g1
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c2, o2, q0, q1, q2, q3, hex2, hld2, hfr2, hnt2, hnp2, hpc2, hsp2, ha22, ha32,
    ht02, ht12, ht22, hx262, ha02, ha12, hcnt2, hdp2, hbp2, ha2Eq⟩ :=
    p1_step_exec ⟨2, by decide⟩ (pc := 2568) (off := 8) (pcNext := 2664#32)
      p1_2h_dec p1_2w1_dec p1_2w2_dec p1_2w3_dec rfl rfl rfl rfl rfl hld1
      ⟨by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hb8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hb8]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega⟩
  have hb2Eq : imB.readWord ((bP + 8#32).extractLsb' 2 10) = b2 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjBD 4 8 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 0 8 (by decide) rfl (by decide) rfl)]
  rw [hb2Eq] at ha2Eq
  let imC := imB.writeWord ((dstP + 8#32).extractLsb' 2 10) o2
  rcases c2 with ⟨p2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2, e2,
    tr2, pw2⟩
  dsimp only [rotVals] at hnt2 hnp2 hpc2 hsp2 ha22 ha32 ht02 ht12 ht22 hx262 ha02 ha12 hcnt2 hdp2
  dsimp only [rotVals] at hbp2 ha2Eq
  subst tr2 pw2 p2 y2 y3 y4 y5 y6 y7 g2
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c3, o3, r0, r1, r2, r3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hsp3, ha23, ha33,
    ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, ha3Eq⟩ :=
    p1_step_exec ⟨3, by decide⟩ (pc := 2664) (off := 12) (pcNext := 2760#32)
      p1_3h_dec p1_3w1_dec p1_3w2_dec p1_3w3_dec rfl rfl rfl rfl rfl hld2
      ⟨by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hb12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hb12]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega⟩
  have hb3Eq : imC.readWord ((bP + 12#32).extractLsb' 2 10) = b3 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjBD 8 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 4 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 0 12 (by decide) rfl (by decide) rfl)]
  rw [hb3Eq] at ha3Eq
  let imD := imC.writeWord ((dstP + 12#32).extractLsb' 2 10) o3
  rcases c3 with ⟨p3, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g3, e3,
    tr3, pw3⟩
  dsimp only [rotVals] at hnt3 hnp3 hpc3 hsp3 ha23 ha33 ht03 ht13 ht23 hx263 ha03 ha13 hcnt3 hdp3
  dsimp only [rotVals] at hbp3 ha3Eq
  subst tr3 pw3 p3 y2 y3 y4 y5 y6 y7 g3
  subst y8; subst y9; subst y10; subst y11; subst y12
  -- Increment + branch
  let cInc : BioCoreState :=
    ⟨0x0ac8#32, ⟨y1, sp, a2v, a3v, r0, r1, r2, a0v, a1v, cnt, dstP, bP, y13, y14, y15⟩,
      r3, e3, false, none⟩
  let shD : BioSharedState := ⟨fs, gp, ev, fe, ⟨imD, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexInc, hldInc, hfrInc, _, _⟩ :=
    bioExecPCs_of_slBlock 3 0x0ac8 mulP1IncOps cInc shD mulP1Inc_dec hld3 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial⟩
  dsimp only [cInc, shD, mulP1IncOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexInc hldInc hfrInc
  simp only [i64_16_w32, i64_m1_w32] at hexInc hldInc hfrInc
  have hpcInc : ((0x0ac8#32 : BitVec 32) + 2#32 + 2#32 + 4#32) = 0x0ad0#32 := rfl
  rw [hpcInc] at hexInc
  have hexBr := hexInc.trans (bioExecPCs_branch_tgt 0x0ad0 1 .x10 .x0 (-392) 4 0x0948#32 0x0ad4#32
    (by decide) (by decide) (by decide) hldInc rfl rfl rfl)
  dsimp only [getSReg, BioRegs.get] at hexBr
  have hexAll := (((hex0.trans hex1).trans hex2).trans hex3).trans hexBr
  have hpcEq : (((p1StepPCs 2376 ++ p1StepPCs 2472) ++ p1StepPCs 2568) ++ p1StepPCs 2664) ++
      ([0x0ac8#32, 0x0aca#32, 0x0acc#32] ++ [0x0ad0#32]) = mulP1IterPCs := rfl
  rw [hpcEq] at hexAll
  -- Memory frame & readbacks
  have hwdIdx : ∀ k : Nat, k < 16 → k % 4 = 0 →
      ((dstP + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = dstP.toNat / 4 + k / 4 := by
    intro k hk hka
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega
  have hagAll : imemAgreeOutside im0 imD (dstP.toNat / 4) (dstP.toNat / 4 + 4) :=
    (((imemAgreeOutside_writeWord (by rw [hwdIdx 0 (by omega) rfl]; omega)
      (by rw [hwdIdx 0 (by omega) rfl]; omega) _).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 4 (by omega) rfl]; omega)
        (by rw [hwdIdx 4 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 8 (by omega) rfl]; omega)
        (by rw [hwdIdx 8 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 12 (by omega) rfl]; omega)
        (by rw [hwdIdx 12 (by omega) rfl]; omega) _)
  have hDList : readWords imD dstP 4 = [o0, o1, o2, o3] := by
    rw [readWords_4_eq]
    have h0 : imD.readWord (dstP.extractLsb' 2 10) = o0 := by
      have h0' : dstP = dstP + 0#32 := by simp
      rw [h0',
        WordMem.readWord_writeWord_ne _ (hdisjD 0 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 0 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 0 4 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h1 : imD.readWord ((dstP + 4#32).extractLsb' 2 10) = o1 := by
      rw [WordMem.readWord_writeWord_ne _ (hdisjD 4 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 4 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h2 : imD.readWord ((dstP + 8#32).extractLsb' 2 10) = o2 := by
      rw [WordMem.readWord_writeWord_ne _ (hdisjD 8 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h3 : imD.readWord ((dstP + 12#32).extractLsb' 2 10) = o3 :=
      WordMem.readWord_writeWord_same _ _ _
    simp only [h0, h1, h2, h3]
  have hBList : readWords im0 bP 4 = [b0, b1, b2, b3] := by
    rw [readWords_4_eq]; simp only [b0, b1, b2, b3, BitVec.add_zero]
  have hArith : limbs32Val (readWords imD dstP 4) +
      2 ^ 128 * limbs32Val [r0, r1, r2, r3] =
      limbs32Val [a0v, a1v, a2v, a3v] * limbs32Val (readWords im0 bP 4) +
        limbs32Val [t0, t1, t2, x26] := by
    rw [hDList, hBList]
    have h4 : ∀ (B A o0 o1 o2 o3 b0 b1 b2 b3 c0 c1 c2 c3 c4 : Nat),
        o0 + B * c1 = A * b0 + c0 → o1 + B * c2 = A * b1 + c1 →
        o2 + B * c3 = A * b2 + c2 → o3 + B * c4 = A * b3 + c3 →
        (o0 + B * (o1 + B * (o2 + B * o3))) + (B * (B * (B * B))) * c4 =
          A * (b0 + B * (b1 + B * (b2 + B * b3))) + c0 := by
      intro B A o0 o1 o2 o3 b0 b1 b2 b3 c0 c1 c2 c3 c4 e0 e1 e2 e3
      have s2 : o2 + B * o3 + B * (B * c4) = A * (b2 + B * b3) + c2 := by
        rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
        have hmul : B * (o3 + B * c4) = B * (A * b3) + B * c3 := by rw [e3, Nat.mul_add]
        rw [Nat.mul_add B o3] at hmul; omega
      have s1 : o1 + B * (o2 + B * o3) + B * (B * (B * c4)) = A * (b1 + B * (b2 + B * b3)) + c1 :=
        by
        rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
        have hmul : B * (o2 + B * o3 + B * (B * c4)) = B * (A * (b2 + B * b3)) + B * c2 := by
          rw [s2, Nat.mul_add]
        rw [Nat.mul_add B (o2 + B * o3)] at hmul; omega
      rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
      have hmul : B * (o1 + B * (o2 + B * o3) + B * (B * (B * c4))) =
          B * (A * (b1 + B * (b2 + B * b3))) + B * c1 := by rw [s1, Nat.mul_add]
      rw [Nat.mul_add B (o1 + B * (o2 + B * o3))] at hmul
      have hB4 : (B * (B * (B * B))) * c4 = B * (B * (B * (B * c4))) := by simp only [Nat.mul_assoc]
      rw [hB4]; omega
    have hB128 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) = 2 ^ 128 := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hres := h4 (2 ^ 32) (limbs32Val [a0v, a1v, a2v, a3v]) o0.toNat o1.toNat o2.toNat o3.toNat
      b0.toNat b1.toNat b2.toNat b3.toNat
      (limbs32Val [t0, t1, t2, x26]) (limbs32Val [u1, u2, u3, u0])
      (limbs32Val [v2, v3, v0, v1]) (limbs32Val [q3, q0, q1, q2]) (limbs32Val [r0, r1, r2, r3])
      ha0Eq ha1Eq ha2Eq ha3Eq
    rw [hB128] at hres
    simpa only [limbs32Val, Nat.mul_zero, Nat.add_zero] using hres
  rcases hcnt with rfl | rfl
  · have h2m1 : (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 := rfl
    have hne : (1#32 != 0#32) = true := rfl
    simp only [h2m1, hne, ↓reduceIte] at hexAll
    exact ⟨_, imD, r0, r1, r2, r3, hexAll, hldInc,
      (((hfr0.trans hfr1).trans hfr2).trans hfr3).trans ⟨rfl, hfrInc⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, hArith⟩
  · have h1m1 : (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 := rfl
    have heq : (0#32 != 0#32) = false := rfl
    simp only [h1m1, heq, Bool.false_eq_true, ↓reduceIte] at hexAll
    exact ⟨_, imD, r0, r1, r2, r3, hexAll, hldInc,
      (((hfr0.trans hfr1).trans hfr2).trans hfr3).trans ⟨rfl, hfrInc⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, hArith⟩

private theorem mul_p2_iter {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32)
    (hdLo : 0x0F10 ≤ dstP.toNat) (hdHi : dstP.toNat + 16 ≤ 0x1000) (hdAl : dstP.toNat % 4 = 0)
    (hbHi : bP.toNat + 16 ≤ 0x1000) (hbAl : bP.toNat % 4 = 0)
    (hdisj : dstP.toNat + 16 ≤ bP.toNat ∨ bP.toNat + 16 ≤ dstP.toNat) :
    ∃ c' im' t0' t1' t2' x26',
      BioExecPCs mulP2IterPCs
        ⟨0x0af8#32, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if cnt = 2#32 then 0x0af8#32 else 0x0ca4#32) ∧
      c'.regs.X2 = sp ∧ c'.regs.X3 = a2v ∧ c'.regs.X4 = a3v ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧ c'.gpioMask = x26' ∧
      c'.regs.X8 = a0v ∧ c'.regs.X9 = a1v ∧
      c'.regs.X10 = (if cnt = 2#32 then 1#32 else 0#32) ∧
      c'.regs.X11 = dstP + 16#32 ∧ c'.regs.X12 = bP + 16#32 ∧
      imemAgreeOutside im0 im' (dstP.toNat / 4) (dstP.toNat / 4 + 4) ∧
      limbs32Val (readWords im' dstP 4) + 2 ^ 128 * limbs32Val [t0', t1', t2', x26'] =
        limbs32Val [a0v, a1v, a2v, a3v] * limbs32Val (readWords im0 bP 4) +
          limbs32Val (readWords im0 dstP 4) + limbs32Val [t0, t1, t2, x26] := by
  have hd0 : (dstP + 0#32).toNat = dstP.toNat := by simp
  have hd4 : (dstP + 4#32).toNat = dstP.toNat + 4 := addr_add_toNat (by omega)
  have hd8 : (dstP + 8#32).toNat = dstP.toNat + 8 := addr_add_toNat (by omega)
  have hd12 : (dstP + 12#32).toNat = dstP.toNat + 12 := addr_add_toNat (by omega)
  have hb0 : (bP + 0#32).toNat = bP.toNat := by simp
  have hb4 : (bP + 4#32).toNat = bP.toNat + 4 := addr_add_toNat (by omega)
  have hb8 : (bP + 8#32).toNat = bP.toNat + 8 := addr_add_toNat (by omega)
  have hb12 : (bP + 12#32).toNat = bP.toNat + 12 := addr_add_toNat (by omega)
  have hdisjBD : ∀ (k m : Nat), k < 16 → k % 4 = 0 → m < 16 → m % 4 = 0 →
      (dstP + BitVec.ofNat 32 k).extractLsb' 2 10 ≠ (bP + BitVec.ofNat 32 m).extractLsb' 2 10 := by
    intro k m hk hka hm hma heq
    have hmN : (bP + BitVec.ofNat 32 m).toNat = bP.toNat + m := addr_add_toNat (by omega)
    have hkN : (dstP + BitVec.ofNat 32 k).toNat = dstP.toNat + k := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hmN, hkN] at this; omega
  have hdisjD : ∀ (k1 k2 : Nat), k1 < 16 → k2 < 16 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (dstP + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (dstP + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
        by
    intro k1 k2 hk1 hk2 ha1 ha2 hne heq
    have h1 : (dstP + BitVec.ofNat 32 k1).toNat = dstP.toNat + k1 := addr_add_toNat (by omega)
    have h2 : (dstP + BitVec.ofNat 32 k2).toNat = dstP.toNat + k2 := addr_add_toNat (by omega)
    have := congrArg BitVec.toNat heq
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h1, h2] at this; omega
  let b0 := im0.readWord ((bP + 0#32).extractLsb' 2 10)
  let b1 := im0.readWord ((bP + 4#32).extractLsb' 2 10)
  let b2 := im0.readWord ((bP + 8#32).extractLsb' 2 10)
  let b3 := im0.readWord ((bP + 12#32).extractLsb' 2 10)
  let d0 := im0.readWord ((dstP + 0#32).extractLsb' 2 10)
  let d1 := im0.readWord ((dstP + 4#32).extractLsb' 2 10)
  let d2 := im0.readWord ((dstP + 8#32).extractLsb' 2 10)
  let d3 := im0.readWord ((dstP + 12#32).extractLsb' 2 10)
  obtain ⟨c0, o0, u0, u1, u2, u3, hex0, hld0, hfr0, hnt0, hnp0, hpc0, hsp0, ha20, ha30,
    ht00, ht10, ht20, hx260, ha00, ha10, hcnt0, hdp0, hbp0, ha0Eq⟩ :=
    p2_step_exec ⟨0, by decide⟩ (pc := 2808) (off := 0) (pcNext := 2912#32)
      p2_0h_dec p2_0w1_dec p2_0w2_dec p2_0w3_dec rfl rfl rfl rfl rfl hload
      ⟨by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hb0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hb0]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega,
       by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hd0]; omega⟩
  let imA := im0.writeWord ((dstP + 0#32).extractLsb' 2 10) o0
  rcases c0 with ⟨p0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g0, e0,
    tr0, pw0⟩
  dsimp only [rotVals] at hnt0 hnp0 hpc0 hsp0 ha20 ha30 ht00 ht10 ht20 hx260 ha00 ha10
  dsimp only [rotVals] at hcnt0 hdp0 hbp0 ha0Eq
  subst tr0 pw0 p0 y2 y3 y4 y5 y6 y7 g0
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c1, o1, v0, v1, v2, v3, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hsp1, ha21, ha31,
    ht01, ht11, ht21, hx261, ha01, ha11, hcnt1, hdp1, hbp1, ha1Eq⟩ :=
    p2_step_exec ⟨1, by decide⟩ (pc := 2912) (off := 4) (pcNext := 3016#32)
      p2_1h_dec p2_1w1_dec p2_1w2_dec p2_1w3_dec rfl rfl rfl rfl rfl hld0
      ⟨by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hb4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hb4]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega,
       by rw [show BitVec.ofNat 32 4 = 4#32 from rfl, hd4]; omega⟩
  have hb1Eq : imA.readWord ((bP + 4#32).extractLsb' 2 10) = b1 :=
    WordMem.readWord_writeWord_ne _ (hdisjBD 0 4 (by decide) rfl (by decide) rfl) _
  have hd1Eq : imA.readWord ((dstP + 4#32).extractLsb' 2 10) = d1 :=
    WordMem.readWord_writeWord_ne _ (hdisjD 4 0 (by decide) (by decide) rfl rfl (by decide)) _
  rw [hb1Eq, hd1Eq] at ha1Eq
  let imB := imA.writeWord ((dstP + 4#32).extractLsb' 2 10) o1
  rcases c1 with ⟨p1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g1, e1,
    tr1, pw1⟩
  dsimp only [rotVals] at hnt1 hnp1 hpc1 hsp1 ha21 ha31 ht01 ht11 ht21 hx261 ha01 ha11 hcnt1 hdp1
  dsimp only [rotVals] at hbp1 ha1Eq
  subst tr1 pw1 p1 y2 y3 y4 y5 y6 y7 g1
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c2, o2, q0, q1, q2, q3, hex2, hld2, hfr2, hnt2, hnp2, hpc2, hsp2, ha22, ha32,
    ht02, ht12, ht22, hx262, ha02, ha12, hcnt2, hdp2, hbp2, ha2Eq⟩ :=
    p2_step_exec ⟨2, by decide⟩ (pc := 3016) (off := 8) (pcNext := 3120#32)
      p2_2h_dec p2_2w1_dec p2_2w2_dec p2_2w3_dec rfl rfl rfl rfl rfl hld1
      ⟨by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hb8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hb8]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega,
       by rw [show BitVec.ofNat 32 8 = 8#32 from rfl, hd8]; omega⟩
  have hb2Eq : imB.readWord ((bP + 8#32).extractLsb' 2 10) = b2 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjBD 4 8 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 0 8 (by decide) rfl (by decide) rfl)]
  have hd2Eq : imB.readWord ((dstP + 8#32).extractLsb' 2 10) = d2 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjD 8 4 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 8 0 (by decide) (by decide) rfl rfl (by decide))]
  rw [hb2Eq, hd2Eq] at ha2Eq
  let imC := imB.writeWord ((dstP + 8#32).extractLsb' 2 10) o2
  rcases c2 with ⟨p2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2, e2,
    tr2, pw2⟩
  dsimp only [rotVals] at hnt2 hnp2 hpc2 hsp2 ha22 ha32 ht02 ht12 ht22 hx262 ha02 ha12 hcnt2 hdp2
  dsimp only [rotVals] at hbp2 ha2Eq
  subst tr2 pw2 p2 y2 y3 y4 y5 y6 y7 g2
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨c3, o3, r0, r1, r2, r3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hsp3, ha23, ha33,
    ht03, ht13, ht23, hx263, ha03, ha13, hcnt3, hdp3, hbp3, ha3Eq⟩ :=
    p2_step_exec ⟨3, by decide⟩ (pc := 3120) (off := 12) (pcNext := 3224#32)
      p2_3h_dec p2_3w1_dec p2_3w2_dec p2_3w3_dec rfl rfl rfl rfl rfl hld2
      ⟨by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hb12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hb12]; omega⟩
      ⟨by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega,
       by rw [show BitVec.ofNat 32 12 = 12#32 from rfl, hd12]; omega⟩
  have hb3Eq : imC.readWord ((bP + 12#32).extractLsb' 2 10) = b3 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjBD 8 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 4 12 (by decide) rfl (by decide) rfl),
        WordMem.readWord_writeWord_ne _ (hdisjBD 0 12 (by decide) rfl (by decide) rfl)]
  have hd3Eq : imC.readWord ((dstP + 12#32).extractLsb' 2 10) = d3 := by
    rw [WordMem.readWord_writeWord_ne _ (hdisjD 12 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 12 4 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 12 0 (by decide) (by decide) rfl rfl (by decide))]
  rw [hb3Eq, hd3Eq] at ha3Eq
  let imD := imC.writeWord ((dstP + 12#32).extractLsb' 2 10) o3
  rcases c3 with ⟨p3, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g3, e3,
    tr3, pw3⟩
  dsimp only [rotVals] at hnt3 hnp3 hpc3 hsp3 ha23 ha33 ht03 ht13 ht23 hx263 ha03 ha13 hcnt3 hdp3
  dsimp only [rotVals] at hbp3 ha3Eq
  subst tr3 pw3 p3 y2 y3 y4 y5 y6 y7 g3
  subst y8; subst y9; subst y10; subst y11; subst y12
  let cInc : BioCoreState :=
    ⟨0x0c98#32, ⟨y1, sp, a2v, a3v, r0, r1, r2, a0v, a1v, cnt, dstP, bP, y13, y14, y15⟩,
      r3, e3, false, none⟩
  let shD : BioSharedState := ⟨fs, gp, ev, fe, ⟨imD, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexInc, hldInc, hfrInc, _, _⟩ :=
    bioExecPCs_of_slBlock 3 0x0c98 mulP2IncOps cInc shD mulP2Inc_dec hld3 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial⟩
  dsimp only [cInc, shD, mulP2IncOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexInc hldInc hfrInc
  simp only [i64_16_w32, i64_m1_w32] at hexInc hldInc hfrInc
  have hpcInc : ((0x0c98#32 : BitVec 32) + 2#32 + 2#32 + 4#32) = 0x0ca0#32 := rfl
  rw [hpcInc] at hexInc
  have hexBr := hexInc.trans (bioExecPCs_branch_tgt 0x0ca0 1 .x10 .x0 (-424) 4 0x0af8#32 0x0ca4#32
    (by decide) (by decide) (by decide) hldInc rfl rfl rfl)
  dsimp only [getSReg, BioRegs.get] at hexBr
  have hexAll := (((hex0.trans hex1).trans hex2).trans hex3).trans hexBr
  have hpcEq : (((p2StepPCs 2808 ++ p2StepPCs 2912) ++ p2StepPCs 3016) ++ p2StepPCs 3120) ++
      ([0x0c98#32, 0x0c9a#32, 0x0c9c#32] ++ [0x0ca0#32]) = mulP2IterPCs := rfl
  rw [hpcEq] at hexAll
  have hwdIdx : ∀ k : Nat, k < 16 → k % 4 = 0 →
      ((dstP + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = dstP.toNat / 4 + k / 4 := by
    intro k hk hka
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega
  have hagAll : imemAgreeOutside im0 imD (dstP.toNat / 4) (dstP.toNat / 4 + 4) :=
    (((imemAgreeOutside_writeWord (by rw [hwdIdx 0 (by omega) rfl]; omega)
      (by rw [hwdIdx 0 (by omega) rfl]; omega) _).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 4 (by omega) rfl]; omega)
        (by rw [hwdIdx 4 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 8 (by omega) rfl]; omega)
        (by rw [hwdIdx 8 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hwdIdx 12 (by omega) rfl]; omega)
        (by rw [hwdIdx 12 (by omega) rfl]; omega) _)
  have hDList : readWords imD dstP 4 = [o0, o1, o2, o3] := by
    rw [readWords_4_eq]
    have h0 : imD.readWord (dstP.extractLsb' 2 10) = o0 := by
      have h0' : dstP = dstP + 0#32 := by simp
      rw [h0',
        WordMem.readWord_writeWord_ne _ (hdisjD 0 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 0 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 0 4 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h1 : imD.readWord ((dstP + 4#32).extractLsb' 2 10) = o1 := by
      rw [WordMem.readWord_writeWord_ne _ (hdisjD 4 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_ne _ (hdisjD 4 8 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h2 : imD.readWord ((dstP + 8#32).extractLsb' 2 10) = o2 := by
      rw [WordMem.readWord_writeWord_ne _ (hdisjD 8 12 (by decide) (by decide) rfl rfl (by decide)),
        WordMem.readWord_writeWord_same]
    have h3 : imD.readWord ((dstP + 12#32).extractLsb' 2 10) = o3 :=
      WordMem.readWord_writeWord_same _ _ _
    simp only [h0, h1, h2, h3]
  have hBList : readWords im0 bP 4 = [b0, b1, b2, b3] := by
    rw [readWords_4_eq]; simp only [b0, b1, b2, b3, BitVec.add_zero]
  have hD0List : readWords im0 dstP 4 = [d0, d1, d2, d3] := by
    rw [readWords_4_eq]; simp only [d0, d1, d2, d3, BitVec.add_zero]
  have hArith : limbs32Val (readWords imD dstP 4) +
      2 ^ 128 * limbs32Val [r0, r1, r2, r3] =
      limbs32Val [a0v, a1v, a2v, a3v] * limbs32Val (readWords im0 bP 4) +
        limbs32Val (readWords im0 dstP 4) + limbs32Val [t0, t1, t2, x26] := by
    rw [hDList, hBList, hD0List]
    have h4 : ∀ (B A o0 o1 o2 o3 b0 b1 b2 b3 d0 d1 d2 d3 c0 c1 c2 c3 c4 : Nat),
        o0 + B * c1 = A * b0 + d0 + c0 → o1 + B * c2 = A * b1 + d1 + c1 →
        o2 + B * c3 = A * b2 + d2 + c2 → o3 + B * c4 = A * b3 + d3 + c3 →
        (o0 + B * (o1 + B * (o2 + B * o3))) + (B * (B * (B * B))) * c4 =
          A * (b0 + B * (b1 + B * (b2 + B * b3))) + (d0 + B * (d1 + B * (d2 + B * d3))) + c0 := by
      intro B A o0 o1 o2 o3 b0 b1 b2 b3 d0 d1 d2 d3 c0 c1 c2 c3 c4 e0 e1 e2 e3
      have s2 : o2 + B * o3 + B * (B * c4) = A * (b2 + B * b3) + (d2 + B * d3) + c2 := by
        rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
        have hmul : B * (o3 + B * c4) = B * (A * b3) + B * d3 + B * c3 := by
          rw [e3, Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_add B o3] at hmul; omega
      have s1 : o1 + B * (o2 + B * o3) + B * (B * (B * c4)) =
          A * (b1 + B * (b2 + B * b3)) + (d1 + B * (d2 + B * d3)) + c1 := by
        rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
        have hmul : B * (o2 + B * o3 + B * (B * c4)) =
            B * (A * (b2 + B * b3)) + B * (d2 + B * d3) + B * c2 := by
          rw [s2, Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_add B (o2 + B * o3)] at hmul; omega
      rw [Nat.mul_add A, ← Nat.mul_assoc A B, Nat.mul_comm A B, Nat.mul_assoc B A]
      have hmul : B * (o1 + B * (o2 + B * o3) + B * (B * (B * c4))) =
          B * (A * (b1 + B * (b2 + B * b3))) + B * (d1 + B * (d2 + B * d3)) + B * c1 := by
        rw [s1, Nat.mul_add, Nat.mul_add]
      rw [Nat.mul_add B (o1 + B * (o2 + B * o3))] at hmul
      have hB4 : (B * (B * (B * B))) * c4 = B * (B * (B * (B * c4))) := by simp only [Nat.mul_assoc]
      rw [hB4]; omega
    have hB128 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) = 2 ^ 128 := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hres := h4 (2 ^ 32) (limbs32Val [a0v, a1v, a2v, a3v]) o0.toNat o1.toNat o2.toNat o3.toNat
      b0.toNat b1.toNat b2.toNat b3.toNat d0.toNat d1.toNat d2.toNat d3.toNat
      (limbs32Val [t0, t1, t2, x26]) (limbs32Val [u1, u2, u3, u0])
      (limbs32Val [v2, v3, v0, v1]) (limbs32Val [q3, q0, q1, q2]) (limbs32Val [r0, r1, r2, r3])
      ha0Eq ha1Eq ha2Eq ha3Eq
    rw [hB128] at hres
    simpa only [limbs32Val, Nat.mul_zero, Nat.add_zero] using hres
  rcases hcnt with rfl | rfl
  · have h2m1 : (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 := rfl
    have hne : (1#32 != 0#32) = true := rfl
    simp only [h2m1, hne, ↓reduceIte] at hexAll
    exact ⟨_, imD, r0, r1, r2, r3, hexAll, hldInc,
      (((hfr0.trans hfr1).trans hfr2).trans hfr3).trans ⟨rfl, hfrInc⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, hArith⟩
  · have h1m1 : (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 := rfl
    have heq : (0#32 != 0#32) = false := rfl
    simp only [h1m1, heq, Bool.false_eq_true, ↓reduceIte] at hexAll
    exact ⟨_, imD, r0, r1, r2, r3, hexAll, hldInc,
      (((hfr0.trans hfr1).trans hfr2).trans hfr3).trans ⟨rfl, hfrInc⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagAll, hArith⟩

private theorem fifoPush_0 (v l : BitVec 32) : BioFifo.push ⟨[], l⟩ v = ⟨[v], l⟩ := rfl
private theorem fifoPush_1 (v0 v1 l : BitVec 32) : BioFifo.push ⟨[v0], l⟩ v1 = ⟨[v0, v1], l⟩ := rfl
private theorem fifoPush_2 (v0 v1 v2 l : BitVec 32) :
    BioFifo.push ⟨[v0, v1], l⟩ v2 = ⟨[v0, v1, v2], l⟩ := rfl
private theorem fifoPop_3 (v0 v1 v2 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1, v2], l⟩ = (v0, ⟨[v1, v2], v0⟩) := rfl
private theorem fifoPop_2 (v0 v1 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1], l⟩ = (v0, ⟨[v1], v0⟩) := rfl
private theorem fifoPop_1 (v0 l : BitVec 32) :
    BioFifo.pop ⟨[v0], l⟩ = (v0, ⟨[], v0⟩) := rfl

private theorem mul_pass_combine (K Alo Ahi Blo Bhi p0 p1 p2 u p1' p2' hi q : Nat)
    (e1 : p0 + K * u = Alo * Blo + 0)
    (e2 : p1 + K * p2 = Alo * Bhi + u)
    (e3 : p1' + K * q = Ahi * Blo + p1 + 0)
    (e4 : p2' + K * hi = Ahi * Bhi + p2 + q) :
    p0 + K * p1' + (K * K) * p2' + (K * K * K) * hi = (Alo + K * Ahi) * (Blo + K * Bhi) := by
  have he1 := congrArg Int.ofNat e1
  have he2 := congrArg Int.ofNat e2
  have he3 := congrArg Int.ofNat e3
  have he4 := congrArg Int.ofNat e4
  apply Int.natCast_inj.mp
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at he1 he2 he3 he4 ⊢
  grind

/-! ## Public Specification of `fe_mul` (`0x0928`) -/

@[expose] public section

/--
Machine-code specification of `fe_mul` (`0x0928`):
given `a0 = out`, `a1 = pa`, `a2 = pb` (all at or above caller `sp`, with 48 B scratch stack
`[sp - 48, sp) ⊆ [0x0F10, 0x1000)` and `FIFO2` empty), computes `out ≡ a * b (mod p25519)` for
arbitrary 8-word `< 2^256` inputs with arbitrary aliasing among `out`, `pa`, `pb`. Restores `sp`,
`FIFO2.entries = []`, preserves `FIFOs 0, 1, 3`, and leaves caller memory outside `out[0..7]`
and scratch `[sp - 48, sp)` untouched.
-/
theorem fe_mul_spec {c : BioCoreState} {sh : BioSharedState} {sp out pa pb : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0928#32) (hsp : c.regs.X2 = sp)
    (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = pa) (ha2 : c.regs.X12 = pb)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hspLo : 0x0F10 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (haLo : sp.toNat ≤ pa.toNat) (haHi : pa.toNat + 32 ≤ 0x1000) (haAl : pa.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ pb.toNat) (hbHi : pb.toNat + 32 ≤ 0x1000) (hbAl : pb.toNat % 4 = 0) :
    ∃ c' sh',
      BioExecPCs feMulPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ sh'.fifos.get 1 = sh.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 48) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        (sh'.imems.get 0).readWord idx = (sh.imems.get 0).readWord idx) ∧
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 =
        (limbs32Val (readWords (sh.imems.get 0) pa 8) *
          limbs32Val (readWords (sh.imems.get 0) pb 8)) % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  rcases sh with ⟨⟨f0, f1, f2, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  rcases f2 with ⟨f2e, f2l⟩
  dsimp only [Vec4.get] at hnt hnp hpc hsp ha0 ha1 ha2 hf2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x11; subst x12
  cases hf2
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 :=
    addr_sub_toNat (k := 48) (by decide) (by omega) (by decide)
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hsp'16 : (sp' + 16#32).toNat = sp'.toNat + 16 := addr_add_toNat (by omega)
  have hsp'32 : (sp' + 32#32).toNat = sp'.toNat + 32 := addr_add_toNat (by omega)
  have hsp'36 : (sp' + 36#32).toNat = sp'.toNat + 36 := addr_add_toNat (by omega)
  have hsp'40 : (sp' + 40#32).toNat = sp'.toNat + 40 := addr_add_toNat (by omega)
  have hsp'44 : (sp' + 44#32).toNat = sp'.toNat + 44 := addr_add_toNat (by omega)
  have hpa0 : (pa + 0#32).toNat = pa.toNat := by simp
  have hpa4 : (pa + 4#32).toNat = pa.toNat + 4 := addr_add_toNat (by omega)
  have hpa8 : (pa + 8#32).toNat = pa.toNat + 8 := addr_add_toNat (by omega)
  have hpa12 : (pa + 12#32).toNat = pa.toNat + 12 := addr_add_toNat (by omega)
  have hpa16 : (pa + 16#32).toNat = pa.toNat + 16 := addr_add_toNat (by omega)
  have hpa20 : (pa + 20#32).toNat = pa.toNat + 20 := addr_add_toNat (by omega)
  have hpa24 : (pa + 24#32).toNat = pa.toNat + 24 := addr_add_toNat (by omega)
  have hpa28 : (pa + 28#32).toNat = pa.toNat + 28 := addr_add_toNat (by omega)
  have hpb16 : (pb + 16#32).toNat = pb.toNat + 16 := addr_add_toNat (by omega)
  let cIn : BioCoreState :=
    ⟨0x0928#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, pb, x13, x14, x15⟩, gm, em, false,
      none⟩
  let shIn : BioSharedState := ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem,
    flt, irq⟩
  -- Prologue (7 + 7 insns)
  have hpreP1 : SLBlockPre mulPro1Ops cIn shIn := by
    dsimp only [cIn, shIn, mulPro1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [v4_get2, v4_set2, fifoPush_0, fifoPush_1,
      i64_0_w32, i64_4_w32, i64_8_w32, BitVec.add_zero]
    exact ⟨trivial, rfl, rfl, rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, trivial⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0928 mulPro1Ops cIn shIn mulPro1_dec hload rfl rfl rfl hpreP1
  dsimp only [cIn, shIn, mulPro1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP1 hldP1 hfrP1
  simp only [v4_get0, v4_get2, v4_set2, fifoPush_0, fifoPush_1, fifoPush_2,
    i64_m48_w32, i64_0_w32, i64_4_w32, i64_8_w32, BitVec.add_zero] at hexP1 hldP1 hfrP1
  have hpcP1 : ((0x0928#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32) =
    0x0938#32 := rfl
  rw [hpcP1] at hexP1
  let a0 := im0.readWord (pa.extractLsb' 2 10)
  let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
  let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
  let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
  let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
  let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
  let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
  let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
  let shF3 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[pa, out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  let cP1 : BioCoreState :=
    ⟨0x0938#32, ⟨x1, sp', a2, x4, x5, x6, x7, a0, a1, out, pa, pb, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpreP2 : SLBlockPre mulPro2Ops cP1 shF3 := by
    dsimp only [cP1, shF3, mulPro2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_12_w32]
    exact ⟨⟨by omega, by omega⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0938 mulPro2Ops cP1 shF3 mulPro2_dec hldP1 rfl rfl rfl hpreP2
  dsimp only [cP1, shF3, mulPro2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP2 hldP2 hfrP2
  simp only [v4_get0, i64_12_w32, i64_0_w32, i64_2_w32, BitVec.zero_add] at hexP2 hldP2 hfrP2
  have hpcP2 : ((0x0938#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0948#32 := rfl
  rw [hpcP2] at hexP2
  -- Pass 1: 2 iterations of `.Lp1_4x`
  obtain ⟨cP1a, imP1a, u0, u1, u2, u3, hexP1a, hldP1a, hfrP1a, hntP1a, hnpP1a, hpcP1a,
    hspP1a, ha2P1a, ha3P1a, ht0P1a, ht1P1a, ht2P1a, hx26P1a, ha0P1a, ha1P1a, hcntP1a, hdpP1a,
      hbpP1a,
    hagP1a, hArP1a⟩ :=
    mul_p1_iter hldP2 (Or.inl rfl) (by omega) (by omega) hsp'Al (by omega) hbAl (Or.inl (by omega))
  simp only [↓reduceIte] at hpcP1a hcntP1a
  rcases cP1a with ⟨pA, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gA, eA,
    trA, pwA⟩
  dsimp only at hntP1a hnpP1a hpcP1a hspP1a ha2P1a ha3P1a ht0P1a ht1P1a ht2P1a hx26P1a
  dsimp only at ha0P1a ha1P1a hcntP1a hdpP1a hbpP1a
  subst trA pwA pA y2 y3 y4 y5 y6 y7 gA
  subst y8; subst y9; subst y10; subst y11; subst y12
  obtain ⟨cP1b, imP1b, v0, v1, v2, v3, hexP1b, hldP1b, hfrP1b, hntP1b, hnpP1b, hpcP1b,
    hspP1b, ha2P1b, ha3P1b, ht0P1b, ht1P1b, ht2P1b, hx26P1b, ha0P1b, ha1P1b, hcntP1b, hdpP1b,
      hbpP1b,
    hagP1b, hArP1b⟩ :=
    mul_p1_iter hldP1a (Or.inr rfl) (by rw [hsp'16]; omega) (by rw [hsp'16]; omega)
      (by rw [hsp'16]; omega) (by rw [hpb16]; omega) (by rw [hpb16]; omega)
      (Or.inl (by rw [hsp'16, hpb16]; omega))
  simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at hpcP1b hcntP1b
  rcases cP1b with ⟨pB, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gB, eB,
    trB, pwB⟩
  dsimp only at hntP1b hnpP1b hpcP1b hspP1b ha2P1b ha3P1b ht0P1b ht1P1b ht2P1b hx26P1b ha0P1b ha1P1b
  dsimp only at hcntP1b hdpP1b hbpP1b
  subst trB pwB pB y2 y3 y4 y5 y6 y7 gB
  subst y8; subst y9; subst y10; subst y11; subst y12
  -- Mid-setup (8 + 8 insns)
  let cMid1 : BioCoreState :=
    ⟨0x0ad4#32, ⟨y1, sp', a2, a3, v0, v1, v2, a0, a1, 0#32, sp' + 16#32 + 16#32, pb + 16#32 + 16#32,
      y13, y14, y15⟩, v3, eB, false, none⟩
  let shP1b : BioSharedState :=
    ⟨⟨f0, f1, ⟨[pa, out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨imP1b, im1, im2, im3⟩, emem, flt, irq⟩
  have hpreM1 : SLBlockPre mulMid1Ops cMid1 shP1b := by
    dsimp only [cMid1, shP1b, mulMid1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [v4_get2, fifoPop_3, i64_32_w32, i64_36_w32, i64_40_w32,
      i64_44_w32, i64_16_w32, i64_20_w32]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      trivial, rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  obtain ⟨hexM1, hldM1, hfrM1, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0ad4 mulMid1Ops cMid1 shP1b mulMid1_dec hldP1b rfl rfl rfl hpreM1
  dsimp only [cMid1, shP1b, mulMid1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexM1 hldM1 hfrM1
  simp only [v4_get0, v4_set0, v4_set2, i64_32_w32, i64_36_w32, i64_40_w32,
    i64_44_w32, i64_m32_w32, i64_16_w32, i64_20_w32, bv32_p16_p16_m32] at hexM1 hldM1 hfrM1
  have hpcM1 : ((0x0ad4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0ae4#32 := rfl
  rw [hpcM1] at hexM1
  let imMid := (((imP1b.writeWord ((sp' + 32#32).extractLsb' 2 10) v0).writeWord
    ((sp' + 36#32).extractLsb' 2 10) v1).writeWord
    ((sp' + 40#32).extractLsb' 2 10) v2).writeWord
    ((sp' + 44#32).extractLsb' 2 10) v3
  have hagMidW : imemAgreeOutside imP1b imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    have hidx : ∀ k : Nat, k < 48 → k % 4 = 0 →
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = sp'.toNat / 4 + k / 4 := by
      intro k hk hka
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
        addr_add_toNat (by omega)]; omega
    exact (((imemAgreeOutside_writeWord (by rw [hidx 32 (by omega) rfl]; omega)
      (by rw [hidx 32 (by omega) rfl]; omega) _).trans
      (imemAgreeOutside_writeWord (by rw [hidx 36 (by omega) rfl]; omega)
        (by rw [hidx 36 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hidx 40 (by omega) rfl]; omega)
        (by rw [hidx 40 (by omega) rfl]; omega) _)).trans
      (imemAgreeOutside_writeWord (by rw [hidx 44 (by omega) rfl]; omega)
        (by rw [hidx 44 (by omega) rfl]; omega) _)
  have hagP1All : imemAgreeOutside im0 imMid (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    ((hagP1a.mono (by omega) (by omega)).trans
      (hagP1b.mono (by rw [hsp'16]; omega) (by rw [hsp'16]; omega))).trans
      (hagMidW.mono (by omega) (by omega))
  have ha4Eq : imMid.readWord ((pa + 16#32).extractLsb' 2 10) = a4 :=
    hagP1All _ (Or.inr (by rw [addr_wordIdx_toNat (by omega), hpa16]; omega))
  have ha5Eq : imMid.readWord ((pa + 20#32).extractLsb' 2 10) = a5 :=
    hagP1All _ (Or.inr (by rw [addr_wordIdx_toNat (by omega), hpa20]; omega))
  have ha6Eq : imMid.readWord ((pa + 24#32).extractLsb' 2 10) = a6 :=
    hagP1All _ (Or.inr (by rw [addr_wordIdx_toNat (by omega), hpa24]; omega))
  have ha7Eq : imMid.readWord ((pa + 28#32).extractLsb' 2 10) = a7 :=
    hagP1All _ (Or.inr (by rw [addr_wordIdx_toNat (by omega), hpa28]; omega))
  dsimp only [imMid] at ha4Eq ha5Eq
  rw [ha4Eq, ha5Eq] at hexM1
  let shF2 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], pa⟩, f3⟩, gp, ev, fe, ⟨imMid, im1, im2, im3⟩, emem, flt, irq⟩
  let cMid2 : BioCoreState :=
    ⟨0x0ae4#32, ⟨y1, sp', a2, a3, v0, v1, v2, a4, a5, 0#32, pa, pb, y13, y14, y15⟩, v3, eB, false,
      none⟩
  have hpreM2 : SLBlockPre mulMid2Ops cMid2 shF2 := by
    dsimp only [cMid2, shF2, mulMid2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_24_w32, i64_28_w32]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
  obtain ⟨hexM2, hldM2, hfrM2, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0ae4 mulMid2Ops cMid2 shF2 mulMid2_dec hldM1 rfl rfl rfl hpreM2
  dsimp only [cMid2, shF2, mulMid2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexM2 hldM2 hfrM2
  simp only [v4_get0, i64_24_w32, i64_28_w32, i64_0_w32, i64_16_w32, i64_2_w32,
    BitVec.zero_add, ha6Eq, ha7Eq] at hexM2 hldM2 hfrM2
  have hpcM2 : ((0x0ae4#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0af8#32 := rfl
  rw [hpcM2] at hexM2
  -- Pass 2: 2 iterations of `.Lp2_4x`
  obtain ⟨cP2a, imP2a, q0, q1, q2, q3, hexP2a, hldP2a, hfrP2a, hntP2a, hnpP2a, hpcP2a,
    hspP2a, ha6P2a, ha7P2a, ht0P2a, ht1P2a, ht2P2a, hx26P2a, ha4P2a, ha5P2a, hcntP2a, hdpP2a,
      hbpP2a,
    hagP2a, hArP2a⟩ :=
    mul_p2_iter hldM2 (Or.inl rfl) (by rw [hsp'16]; omega) (by rw [hsp'16]; omega)
      (by rw [hsp'16]; omega) (by omega) hbAl (Or.inl (by rw [hsp'16]; omega))
  simp only [↓reduceIte] at hpcP2a hcntP2a
  rcases cP2a with ⟨p2A, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2A,
    e2A, tr2A, pw2A⟩
  dsimp only at hntP2a hnpP2a hpcP2a hspP2a ha6P2a ha7P2a ht0P2a ht1P2a ht2P2a hx26P2a ha4P2a ha5P2a
  dsimp only at hcntP2a hdpP2a hbpP2a
  subst tr2A; subst pw2A; subst p2A; subst y2; subst y3; subst y4; subst y5; subst y6; subst y7;
    subst g2A
  subst y8; subst y9; subst y10; subst y11; subst y12
  have hsp'16_16 : sp' + 16#32 + 16#32 = sp' + 32#32 := by rw [bv32_add_assoc_const]; rfl
  rw [hsp'16_16] at hexP2a
  obtain ⟨cP2b, imP2b, t12, t13, t14, t15, hexP2b, hldP2b, hfrP2b, hntP2b, hnpP2b, hpcP2b,
    hspP2b, ha6P2b, ha7P2b, ht0P2b, ht1P2b, ht2P2b, hx26P2b, ha4P2b, ha5P2b, hcntP2b, hdpP2b,
      hbpP2b,
    hagP2b, hArP2b⟩ :=
    mul_p2_iter hldP2a (Or.inr rfl) (by rw [hsp'32]; omega) (by rw [hsp'32]; omega)
      (by rw [hsp'32]; omega) (by rw [hpb16]; omega) (by rw [hpb16]; omega)
      (Or.inl (by rw [hsp'32, hpb16]; omega))
  simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at hpcP2b hcntP2b
  rcases cP2b with ⟨p2B, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g2B,
    e2B, tr2B, pw2B⟩
  dsimp only at hntP2b hnpP2b hpcP2b hspP2b ha6P2b ha7P2b ht0P2b ht1P2b ht2P2b hx26P2b ha4P2b ha5P2b
  dsimp only at hcntP2b hdpP2b hbpP2b
  subst tr2B; subst pw2B; subst p2B; subst y2; subst y3; subst y4; subst y5; subst y6; subst y7;
    subst g2B
  subst y8; subst y9; subst y10; subst y11; subst y12
  -- Epilogue (6 insns -> 0x0cb0)
  let cEpi : BioCoreState :=
    ⟨0x0ca4#32,
      ⟨y1, sp', a6, a7, t12, t13, t14, a4, a5, 0#32, sp' + 32#32 + 16#32, pb + 16#32 + 16#32,
      y13, y14, y15⟩, t15, e2B, false, none⟩
  let shP2b : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], pa⟩, f3⟩, gp, ev, fe, ⟨imP2b, im1, im2, im3⟩, emem, flt, irq⟩
  have hpreEpi : SLBlockPre mulEpiOps cEpi shP2b := by
    dsimp only [cEpi, shP2b, mulEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [v4_get2, v4_set2, fifoPop_2]
    exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, trivial⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0ca4 mulEpiOps cEpi shP2b mulEpi_dec hldP2b rfl rfl rfl hpreEpi
  dsimp only [cEpi, shP2b, mulEpiOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_set2, BitVec.zero_add] at hexEpi hldEpi hfrEpi
  have hpcEpi : ((0x0ca4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0cb0#32 :=
    rfl
  rw [hpcEpi] at hexEpi
  -- Chain into `.Lreduce512` (`reduce512_spec`)!
  let cRedIn : BioCoreState :=
    ⟨0x0cb0#32,
      ⟨x1, sp', t12, a7, t15, t14, t14, a4, a5, out, sp' + 32#32 + 16#32, pb + 16#32 + 16#32,
      y13, y14, y15⟩, t15, t13, false, none⟩
  let shRedIn : BioSharedState :=
    ⟨⟨f0, f1, ⟨[], x1⟩, f3⟩, gp, ev, fe, ⟨imP2b, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨cF, shF, hexRed, hldF, hfrRed, hntF, hnpF, hpcF, hx1F, hspF, _, _, hagRed, hModRed⟩ :=
    reduce512_spec (c := cRedIn) (sh := shRedIn) (sp := sp') (out := out)
      hldEpi rfl rfl rfl rfl rfl (by omega) (by omega) hsp'Al (by omega) hoHi hoAl
        (Or.inl (by omega))
  dsimp only [cRedIn, shRedIn, v4_get0] at hpcF hx1F hspF hagRed hModRed
  have hexAll :=
    (((((((hexP1.trans hexP2).trans hexP1a).trans hexP1b).trans hexM1).trans hexM2).trans
    hexP2a).trans hexP2b).trans (hexEpi.trans hexRed)
  have hpcAll :
      ((((((([0x0928#32, 0x092a#32, 0x092c#32, 0x092e#32, 0x0930#32, 0x0932#32, 0x0934#32] ++
        [0x0938#32, 0x093c#32, 0x093e#32, 0x0940#32, 0x0942#32, 0x0944#32, 0x0946#32]) ++
        mulP1IterPCs) ++ mulP1IterPCs) ++
        [0x0ad4#32, 0x0ad6#32, 0x0ad8#32, 0x0ada#32, 0x0adc#32, 0x0ade#32, 0x0ae0#32, 0x0ae2#32]) ++
        [0x0ae4#32, 0x0ae8#32, 0x0aec#32, 0x0aee#32, 0x0af0#32, 0x0af2#32, 0x0af4#32, 0x0af6#32]) ++
        mulP2IterPCs) ++ mulP2IterPCs) ++
        ([0x0ca4#32, 0x0ca6#32, 0x0ca8#32, 0x0caa#32, 0x0cac#32,
          0x0cae#32] ++ reduce512PCs) = feMulPCs := by
    unfold feMulPCs; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hpcAll] at hexAll
  -- Memory & FIFO frame
  have hagP2All : imemAgreeOutside imMid imP2b (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    (hagP2a.mono (by rw [hsp'16]; omega) (by rw [hsp'16]; omega)).trans
      (hagP2b.mono (by rw [hsp'32]; omega) (by rw [hsp'32]; omega))
  have hagPreRed : imemAgreeOutside im0 imP2b (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    hagP1All.trans hagP2All
  have hfrAll : BioNonFifoFrame shIn shF :=
    ((((((((hfrP1.trans hfrP2).trans hfrP1a.2).trans hfrP1b.2).trans hfrM1).trans hfrM2).trans
      hfrP2a.2).trans hfrP2b.2).trans hfrEpi).trans hfrRed.2
  have hfifoEq : shF.fifos = ⟨f0, f1, ⟨[], x1⟩, f3⟩ := hfrRed.1
  refine ⟨cF, shF, hexAll, hldF, hfrAll,
    by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl,
    hntF, hnpF, hpcF, hx1F, by rw [hspF, bv32_m48_p48], ?_, ?_⟩
  · intro idx hspOut houtOut
    dsimp only [v4_get0]
    rw [hagRed idx (by omega), hagPreRed idx (by omega)]
  · -- Prove exact 512-bit product identity:
    -- limbs32Val (imP2b[sp'..sp'+44] ++ [t12,t13,t14,t15]) = A * B!
    have hProd512 :
        limbs32Val (readWords imP2b sp' 12 ++ [t12, t13, t14, t15]) =
        limbs32Val (readWords im0 pa 8) * limbs32Val (readWords im0 pb 8) := by
      -- Split A = A_lo + 2^128 * A_hi, B = B_lo + 2^128 * B_hi
      have hA_split : limbs32Val (readWords im0 pa 8) =
          limbs32Val [a0, a1, a2, a3] + 2 ^ 128 * limbs32Val [a4, a5, a6, a7] := by
        rw [show (8 : Nat) = 4 + 4 from rfl, readWords_append im0 pa 4 4 (by omega),
          limbs32Val_append, readWords_length]
        have hAlo : readWords im0 pa 4 = [a0, a1, a2, a3] := by
          rw [readWords_4_eq]
        have hAhi : readWords im0 (pa + 16#32) 4 = [a4, a5, a6, a7] := by
          rw [readWords_4_eq]; simp only [bv32_add_assoc_const]; rfl
        rw [hAlo, hAhi]
      have hB_split : limbs32Val (readWords im0 pb 8) =
          limbs32Val (readWords im0 pb 4) + 2 ^ 128 * limbs32Val (readWords im0 (pb + 16#32) 4) :=
            by
        rw [show (8 : Nat) = 4 + 4 from rfl, readWords_append im0 pb 4 4 (by omega),
          limbs32Val_append, readWords_length]
      -- Untouched reads of B and of Pass-1 words
      have hBhi_P1a : readWords imP1a (pb + 16#32) 4 = readWords im0 (pb + 16#32) 4 :=
        readWords_eq_of_agreeOutside hagP1a (by omega) (by omega) (Or.inr (by omega))
      have hBlo_Mid : readWords imMid pb 4 = readWords im0 pb 4 :=
        readWords_eq_of_agreeOutside hagP1All (by omega) hbAl (Or.inr (by omega))
      have hBhi_P2a : readWords imP2a (pb + 16#32) 4 = readWords im0 (pb + 16#32) 4 := by
        have hag : imemAgreeOutside im0 imP2a (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
          hagP1All.trans (hagP2a.mono (by rw [hsp'16]; omega) (by rw [hsp'16]; omega))
        exact readWords_eq_of_agreeOutside hag (by omega) (by omega) (Or.inr (by omega))
      -- Split imMid[0..11] = [0..3] ++ [4..7] ++ [8..11]
      have hMid0 : readWords imMid sp' 4 = readWords imP1a sp' 4 := by
        rw [readWords_eq_of_agreeOutside hagMidW (by omega) hsp'Al (Or.inl (by omega)),
            readWords_eq_of_agreeOutside hagP1b (by omega) hsp'Al (Or.inl (by rw [hsp'16]; omega))]
      have hMid4 : readWords imMid (sp' + 16#32) 4 = readWords imP1b (sp' + 16#32) 4 :=
        readWords_eq_of_agreeOutside hagMidW (by omega) (by omega) (Or.inl (by omega))
      have hMid8 : readWords imMid (sp' + 32#32) 4 = [v0, v1, v2, v3] := by
        have hdisjS : ∀ (k1 k2 : Nat), k1 < 48 → k2 < 48 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
            (sp' + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (sp' +
              BitVec.ofNat 32 k1).extractLsb' 2 10 := by
          intro k1 k2 hk1 hk2 ha1 ha2 hne heq
          have h1 := addr_add_toNat (a := sp') (k := k1) (by omega)
          have h2 := addr_add_toNat (a := sp') (k := k2) (by omega)
          have := congrArg BitVec.toNat heq
          rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h1, h2] at this; omega
        rw [readWords_4_eq]; simp only [bv32_add_assoc_const]
        have hw0 : imMid.readWord ((sp' + 32#32).extractLsb' 2 10) = v0 := by
          rw [WordMem.readWord_writeWord_ne _
            (hdisjS 32 44 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_ne _
                (hdisjS 32 40 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_ne _
                (hdisjS 32 36 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_same]
        have hw1 : imMid.readWord ((sp' + 36#32).extractLsb' 2 10) = v1 := by
          rw [WordMem.readWord_writeWord_ne _
            (hdisjS 36 44 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_ne _
                (hdisjS 36 40 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_same]
        have hw2 : imMid.readWord ((sp' + 40#32).extractLsb' 2 10) = v2 := by
          rw [WordMem.readWord_writeWord_ne _
            (hdisjS 40 44 (by decide) (by decide) rfl rfl (by decide)),
              WordMem.readWord_writeWord_same]
        have hw3 : imMid.readWord ((sp' + 44#32).extractLsb' 2 10) = v3 :=
          WordMem.readWord_writeWord_same _ _ _
        simp only [show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
          show (32#32 : BitVec 32) + 8#32 = 40#32 from rfl,
          show (32#32 : BitVec 32) + 12#32 = 44#32 from rfl, hw0, hw1, hw2, hw3]
      have hP2a8 : readWords imP2a (sp' + 32#32) 4 = [v0, v1, v2, v3] := by
        rw [readWords_eq_of_agreeOutside hagP2a (by omega) (by omega) (Or.inr (by omega)), hMid8]
      -- Split imP2b[0..11] = [0..3] ++ [4..7] ++ [8..11]
      have hFin0 : readWords imP2b sp' 4 = readWords imP1a sp' 4 := by
        rw [readWords_eq_of_agreeOutside hagP2b (by omega) hsp'Al (Or.inl (by omega)),
            readWords_eq_of_agreeOutside hagP2a (by omega) hsp'Al (Or.inl (by omega)), hMid0]
      have hFin4 : readWords imP2b (sp' + 16#32) 4 = readWords imP2a (sp' + 16#32) 4 :=
        readWords_eq_of_agreeOutside hagP2b (by omega) (by omega) (Or.inl (by omega))
      have h12_split : limbs32Val (readWords imP2b sp' 12 ++ [t12, t13, t14, t15]) =
          limbs32Val (readWords imP2b sp' 4) +
          2 ^ 128 * limbs32Val (readWords imP2b (sp' + 16#32) 4) +
          2 ^ 256 * limbs32Val (readWords imP2b (sp' + 32#32) 4) +
          (2 ^ 128 * 2 ^ 128 * 2 ^ 128) * limbs32Val [t12, t13, t14, t15] := by
        have hpow3 : ∀ n : Nat,
            2 ^ (32 * (n + (n + n))) = 2 ^ (32 * n) * 2 ^ (32 * n) * 2 ^ (32 * n) := fun n => by
          rw [Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
        rw [limbs32Val_append, readWords_length,
          show (12 : Nat) = 4 + 8 from rfl, readWords_append imP2b sp' 4 8 (by omega),
          limbs32Val_append, readWords_length,
          show (8 : Nat) = 4 + 4 from rfl, readWords_append imP2b (sp' + 16#32) 4 4 (by omega),
          limbs32Val_append, readWords_length,
          show sp' + 16#32 + 16#32 = sp' + 32#32 from hsp'16_16,
          hpow3 4,
          show 32 * 4 = 128 from rfl,
          Nat.mul_add, ← Nat.mul_assoc,
          show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 from by rw [← Nat.pow_add],
          ← Nat.add_assoc]
      rw [h12_split, hFin0, hFin4, hA_split, hB_split]
      rw [hBhi_P1a] at hArP1b
      rw [hBlo_Mid, hMid4] at hArP2a
      rw [hBhi_P2a, hP2a8] at hArP2b
      have hzero4 : limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 := rfl
      rw [hzero4] at hArP1a hArP2a
      have hK2 : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
      have hres := mul_pass_combine (2 ^ 128) (limbs32Val [a0, a1, a2, a3]) (limbs32Val [a4, a5, a6,
        a7])
        (limbs32Val (readWords im0 pb 4)) (limbs32Val (readWords im0 (pb + 16#32) 4))
        (limbs32Val (readWords imP1a sp' 4)) (limbs32Val (readWords imP1b (sp' + 16#32) 4))
        (limbs32Val [v0, v1, v2, v3]) (limbs32Val [u0, u1, u2, u3])
        (limbs32Val (readWords imP2a (sp' + 16#32) 4)) (limbs32Val (readWords imP2b (sp' +
          32#32) 4))
        (limbs32Val [t12, t13, t14, t15]) (limbs32Val [q0, q1, q2, q3])
        hArP1a hArP1b hArP2a hArP2b
      rw [hK2] at hres; exact hres
    rw [hModRed, hProd512]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
