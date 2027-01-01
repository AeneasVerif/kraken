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
multiplication falling through into `.Lreduce512` (`0x0cb0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec, FIFO & `MUL_WIN4` Arithmetic Lemmas -/

private theorem i64_2_w32 : (2 : Int64).toBitVec.setWidth 32 = 2#32 := rfl
private theorem i64_40_w32 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := rfl
private theorem i64_44_w32 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := rfl
private theorem bv32_p16_p16_m32 (a : BitVec 32) : a + 16#32 + 16#32 + 0xffffffe0#32 = a := by grind

private theorem readWords_4_eq (im : Imem) (b : BitVec 32) :
    readWords im b 4 =
      [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem wmac_arith (ai bj w cin : BitVec 32) :
    let a3 := ai * bj + cin
    let w' := w + a3
    let c1 : BitVec 32 := if a3.ult cin then 1#32 else 0#32
    let c2 : BitVec 32 := if w'.ult a3 then 1#32 else 0#32
    let cout := Kraken.RISCV.rvMulhu ai bj + c1 + c2
    w'.toNat + 2 ^ 32 * cout.toNat = ai.toNat * bj.toNat + w.toNat + cin.toNat := by
  intro a3 w' c1 c2 cout
  have hmul := bv32_mul_mulhu_eq ai bj
  have hc1 : a3.toNat + 2 ^ 32 * c1.toNat = (ai * bj).toNat + cin.toNat := by
    rw [show c1.toNat = if a3.ult cin then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq (ai * bj) cin
  have hc2 : w'.toNat + 2 ^ 32 * c2.toNat = w.toNat + a3.toNat := by
    rw [show c2.toNat = if w'.ult a3 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq w a3
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by have := ai.isLt; omega) (by have := bj.isLt; omega)
  have h1 : c1.toNat ≤ 1 := by
    rw [show c1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have h2 : c2.toNat ≤ 1 := by
    rw [show c2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hw := w.isLt
  have hcin := cin.isLt
  have hcout : cout.toNat = (Kraken.RISCV.rvMulhu ai bj).toNat + c1.toNat + c2.toNat := by
    simp only [cout, BitVec.toNat_add]
    omega
  omega

private theorem p1Head_arith (a0 bj w0 : BitVec 32) :
    let out := a0 * bj + w0
    let c1 : BitVec 32 := if out.ult w0 then 1#32 else 0#32
    let cout := Kraken.RISCV.rvMulhu a0 bj + c1
    out.toNat + 2 ^ 32 * cout.toNat = a0.toNat * bj.toNat + w0.toNat := by
  intro out c1 cout
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 : out.toNat + 2 ^ 32 * c1.toNat = (a0 * bj).toNat + w0.toNat := by
    rw [show c1.toNat = if out.ult w0 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq (a0 * bj) w0
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by have := a0.isLt; omega) (by have := bj.isLt; omega)
  have h1 : c1.toNat ≤ 1 := by
    rw [show c1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hw := w0.isLt
  have hcout : cout.toNat = (Kraken.RISCV.rvMulhu a0 bj).toNat + c1.toNat := by
    simp only [cout, BitVec.toNat_add]
    omega
  omega

private theorem p2Head_arith (a0 bj told w0 : BitVec 32) :
    let s1 := a0 * bj + told
    let s2 := s1 + w0
    let c1 : BitVec 32 := if s1.ult told then 1#32 else 0#32
    let c2 : BitVec 32 := if s2.ult w0 then 1#32 else 0#32
    let cout := Kraken.RISCV.rvMulhu a0 bj + c1 + c2
    s2.toNat + 2 ^ 32 * cout.toNat = a0.toNat * bj.toNat + told.toNat + w0.toNat := by
  intro s1 s2 c1 c2 cout
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 : s1.toNat + 2 ^ 32 * c1.toNat = (a0 * bj).toNat + told.toNat := by
    rw [show c1.toNat = if s1.ult told then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq (a0 * bj) told
  have hc2 : s2.toNat + 2 ^ 32 * c2.toNat = s1.toNat + w0.toNat := by
    rw [show c2.toNat = if s2.ult w0 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq s1 w0
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by have := a0.isLt; omega) (by have := bj.isLt; omega)
  have h1 : c1.toNat ≤ 1 := by
    rw [show c1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have h2 : c2.toNat ≤ 1 := by
    rw [show c2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have ht := told.isLt
  have hw := w0.isLt
  have hcout : cout.toNat = (Kraken.RISCV.rvMulhu a0 bj).toNat + c1.toNat + c2.toNat := by
    simp only [cout, BitVec.toNat_add]
    omega
  omega

private theorem p1Step_combine_poly
    (B a0 a1 a2 a3 bj w0 w1 w2 w3 out c0 w1' c1 w2' c2 w3' w0' : Nat)
    (h0 : out + B * c0 = a0 * bj + w0) (h1 : w1' + B * c1 = a1 * bj + w1 + c0)
    (h2 : w2' + B * c2 = a2 * bj + w2 + c1) (h3 : w3' + B * w0' = a3 * bj + w3 + c2) :
    out + B * (w1' + B * (w2' + B * (w3' + B * w0'))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * bj + (w0 + B * (w1 + B * (w2 + B * w3))) := by
  simp only [← Int.natCast_inj, Int.natCast_add, Int.natCast_mul] at *
  grobner

private theorem mul_pass_combine4 (B A o0 o1 o2 o3 b0 b1 b2 b3 d0 d1 d2 d3 c0 c1 c2 c3 c4 : Nat)
    (e0 : o0 + B * c1 = A * b0 + d0 + c0) (e1 : o1 + B * c2 = A * b1 + d1 + c1)
    (e2 : o2 + B * c3 = A * b2 + d2 + c2) (e3 : o3 + B * c4 = A * b3 + d3 + c3) :
    (o0 + B * (o1 + B * (o2 + B * o3))) + (B * (B * (B * B))) * c4 =
      A * (b0 + B * (b1 + B * (b2 + B * b3))) + (d0 + B * (d1 + B * (d2 + B * d3))) + c0 := by
  simp only [← Int.natCast_inj, Int.natCast_add, Int.natCast_mul] at *
  grobner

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

private noncomputable def wmacOps (pc : Nat) (ai wdst cin cout : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 ai .x27, 4), (pc + 4, .bin .mulhu cout ai .x27, 4),
   (pc + 8, .bin .add .x13 .x13 cin, 2), (pc + 10, .bin .add wdst wdst .x13, 2),
   (pc + 12, .bin .sltu .x15 .x13 cin, 4), (pc + 16, .bin .sltu .x13 wdst .x13, 4),
   (pc + 20, .bin .add cout cout .x15, 2), (pc + 22, .bin .add cout cout .x13, 2)]

private noncomputable def p1HeadOps (pc off : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat off), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .add .x13 .x13 w0, 2),
   (pc + 14, .sw .x13 .x11 (Int64.ofNat off), 2), (pc + 16, .bin .sltu .x15 .x13 w0, 4),
   (pc + 20, .bin .add .x1 .x1 .x15, 4)]

private noncomputable def p2HeadOps (pc off : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat off), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .lw .x14 .x11 (Int64.ofNat off), 2),
   (pc + 14, .bin .add .x13 .x13 .x14, 2), (pc + 16, .bin .sltu .x15 .x13 .x14, 4),
   (pc + 20, .bin .add .x13 .x13 w0, 2), (pc + 22, .sw .x13 .x11 (Int64.ofNat off), 2),
   (pc + 24, .bin .sltu .x14 .x13 w0, 4), (pc + 28, .bin .add .x1 .x1 .x15, 2),
   (pc + 30, .bin .add .x1 .x1 .x14, 2)]

private noncomputable def mulIncOps (pc : Nat) : List (Nat × MiniOp × Nat) :=
  [(pc, .imm .addi .x12 .x12 16, 2), (pc + 2, .imm .addi .x11 .x11 16, 2),
   (pc + 4, .imm .addi .x10 .x10 (-1), 4)]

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

private noncomputable def mulEpiOps : List (Nat × MiniOp × Nat) :=
  [(3236, .bin .add .x3 .x0 .x5, 2), (3238, .bin .add .x27 .x0 .x6, 2),
   (3240, .bin .add .x6 .x0 .x7, 2), (3242, .bin .add .x5 .x0 .x26, 2),
   (3244, .fifoPop .x10 2, 2), (3246, .fifoPop .x1 2, 2)]

private theorem mulPro1_dec : decodeSLBlock 0x0928 7 = some mulPro1Ops := by decide
private theorem mulPro2_dec : decodeSLBlock 0x0938 7 = some mulPro2Ops := by decide
private theorem mulP1Inc_dec : decodeSLBlock 0x0ac8 3 = some (mulIncOps 2760) := by decide
private theorem mulMid1_dec : decodeSLBlock 0x0ad4 8 = some mulMid1Ops := by decide
private theorem mulMid2_dec : decodeSLBlock 0x0ae4 8 = some mulMid2Ops := by decide
private theorem mulP2Inc_dec : decodeSLBlock 0x0c98 3 = some (mulIncOps 3224) := by decide
private theorem mulEpi_dec : decodeSLBlock 0x0ca4 6 = some mulEpiOps := by decide

private theorem p1_0h_dec : decodeSLBlock 2376 7 = some (p1HeadOps 2376 0 .x5) := by decide
private theorem p1_0w1_dec : decodeSLBlock 2400 8 = some (wmacOps 2400 .x9 .x6 .x1 .x14) :=
  by decide
private theorem p1_0w2_dec : decodeSLBlock 2424 8 = some (wmacOps 2424 .x3 .x7 .x14 .x1) :=
  by decide
private theorem p1_0w3_dec : decodeSLBlock 2448 8 = some (wmacOps 2448 .x4 .x26 .x1 .x5) :=
  by decide
private theorem p1_1h_dec : decodeSLBlock 2472 7 = some (p1HeadOps 2472 4 .x6) := by decide
private theorem p1_1w1_dec : decodeSLBlock 2496 8 = some (wmacOps 2496 .x9 .x7 .x1 .x14) :=
  by decide
private theorem p1_1w2_dec : decodeSLBlock 2520 8 = some (wmacOps 2520 .x3 .x26 .x14 .x1) :=
  by decide
private theorem p1_1w3_dec : decodeSLBlock 2544 8 = some (wmacOps 2544 .x4 .x5 .x1 .x6) := by decide
private theorem p1_2h_dec : decodeSLBlock 2568 7 = some (p1HeadOps 2568 8 .x7) := by decide
private theorem p1_2w1_dec : decodeSLBlock 2592 8 = some (wmacOps 2592 .x9 .x26 .x1 .x14) :=
  by decide
private theorem p1_2w2_dec : decodeSLBlock 2616 8 = some (wmacOps 2616 .x3 .x5 .x14 .x1) :=
  by decide
private theorem p1_2w3_dec : decodeSLBlock 2640 8 = some (wmacOps 2640 .x4 .x6 .x1 .x7) := by decide
private theorem p1_3h_dec : decodeSLBlock 2664 7 = some (p1HeadOps 2664 12 .x26) := by decide
private theorem p1_3w1_dec : decodeSLBlock 2688 8 = some (wmacOps 2688 .x9 .x5 .x1 .x14) :=
  by decide
private theorem p1_3w2_dec : decodeSLBlock 2712 8 = some (wmacOps 2712 .x3 .x6 .x14 .x1) :=
  by decide
private theorem p1_3w3_dec : decodeSLBlock 2736 8 = some (wmacOps 2736 .x4 .x7 .x1 .x26) :=
  by decide

private theorem p2_0h_dec : decodeSLBlock 2808 11 = some (p2HeadOps 2808 0 .x5) := by decide
private theorem p2_0w1_dec : decodeSLBlock 2840 8 = some (wmacOps 2840 .x9 .x6 .x1 .x14) :=
  by decide
private theorem p2_0w2_dec : decodeSLBlock 2864 8 = some (wmacOps 2864 .x3 .x7 .x14 .x1) :=
  by decide
private theorem p2_0w3_dec : decodeSLBlock 2888 8 = some (wmacOps 2888 .x4 .x26 .x1 .x5) :=
  by decide
private theorem p2_1h_dec : decodeSLBlock 2912 11 = some (p2HeadOps 2912 4 .x6) := by decide
private theorem p2_1w1_dec : decodeSLBlock 2944 8 = some (wmacOps 2944 .x9 .x7 .x1 .x14) :=
  by decide
private theorem p2_1w2_dec : decodeSLBlock 2968 8 = some (wmacOps 2968 .x3 .x26 .x14 .x1) :=
  by decide
private theorem p2_1w3_dec : decodeSLBlock 2992 8 = some (wmacOps 2992 .x4 .x5 .x1 .x6) := by decide
private theorem p2_2h_dec : decodeSLBlock 3016 11 = some (p2HeadOps 3016 8 .x7) := by decide
private theorem p2_2w1_dec : decodeSLBlock 3048 8 = some (wmacOps 3048 .x9 .x26 .x1 .x14) :=
  by decide
private theorem p2_2w2_dec : decodeSLBlock 3072 8 = some (wmacOps 3072 .x3 .x5 .x14 .x1) :=
  by decide
private theorem p2_2w3_dec : decodeSLBlock 3096 8 = some (wmacOps 3096 .x4 .x6 .x1 .x7) := by decide
private theorem p2_3h_dec : decodeSLBlock 3120 11 = some (p2HeadOps 3120 12 .x26) := by decide
private theorem p2_3w1_dec : decodeSLBlock 3152 8 = some (wmacOps 3152 .x9 .x5 .x1 .x14) :=
  by decide
private theorem p2_3w2_dec : decodeSLBlock 3176 8 = some (wmacOps 3176 .x3 .x6 .x14 .x1) :=
  by decide
private theorem p2_3w3_dec : decodeSLBlock 3200 8 = some (wmacOps 3200 .x4 .x7 .x1 .x26) :=
  by decide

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

/-! ## Unified `P1_STEP` / `P2_STEP` & 4-Word Pass Execution Helpers -/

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

private theorem wmac_step_exec (stage : Fin 3) (rot : Fin 4) {pc : Nat} {pcNext : BitVec 32}
    {sh : BioSharedState}
      {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 bj : BitVec 32}
    (hdec : decodeSLBlock pc 8 = some (match stage with
      | ⟨0, _⟩ => wmacOps pc .x9 (rotRegs rot).2.1 .x1 .x14
      | ⟨1, _⟩ => wmacOps pc .x3 (rotRegs rot).2.2.1 .x14 .x1
      | ⟨2, _⟩ => wmacOps pc .x4 (rotRegs rot).2.2.2 .x1 (rotRegs rot).1))
    (hpcN : BitVec.ofNat 32 pc + 24#32 = pcNext) (hload : x25519Loaded sh) :
    let (_, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ t0' t1' t2' x26' x1' x13' x14' x15' wOut cOut,
      let (r0, r1, r2, r3) := rotVals t0' t1' t2' x26' rot
      BioExecPCs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
        BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
        BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22)]
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, bj, false, none⟩ sh
        ⟨pcNext, ⟨x1', sp, a2v, a3v, t0', t1', t2', a0v, a1v, cnt, dstP, bP, x13', x14', x15'⟩,
          x26', bj, false, none⟩ sh ∧
      match stage with
      | ⟨0, _⟩ => x14' = cOut ∧ r1 = wOut ∧ r2 = w2 ∧ r3 = w3 ∧
          wOut.toNat + 2 ^ 32 * cOut.toNat = a1v.toNat * bj.toNat + w1.toNat + x1.toNat
      | ⟨1, _⟩ => x1' = cOut ∧ r1 = w1 ∧ r2 = wOut ∧ r3 = w3 ∧
          wOut.toNat + 2 ^ 32 * cOut.toNat = a2v.toNat * bj.toNat + w2.toNat + x14.toNat
      | ⟨2, _⟩ => r0 = cOut ∧ r1 = w1 ∧ r2 = w2 ∧ r3 = wOut ∧
          wOut.toNat + 2 ^ 32 * cOut.toNat = a3v.toNat * bj.toNat + w3.toNat + x1.toNat := by
  rcases stage with ⟨_ | _ | _ | _, hs⟩
  case succ.succ.succ => omega
  all_goals
    rcases rot with ⟨_ | _ | _ | _ | _, hr⟩
    case succ.succ.succ.succ => omega
    all_goals
      dsimp only [rotRegs, rotVals, wmacOps] at hdec ⊢
      let cIn : BioCoreState :=
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, bj, false, none⟩
      obtain ⟨hex, _, _, _, _⟩ := bioExecPCs_of_slBlock 8 pc _ cIn sh hdec hload rfl rfl rfl
        (by repeat constructor)
      sl_dsimp [cIn] at hex
      rw [show BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = pcNext
        by simp only [bv32_add_assoc_const]
           exact hpcN] at hex
      exact ⟨_, _, _, _, _, _, _, _, _, _, hex, rfl, rfl, rfl, rfl, wmac_arith _ _ _ _⟩

private theorem mul_step_exec (isP2 : Bool) (rot : Fin 4) {pc off : Nat} {pcNext : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hdecH : if isP2 then decodeSLBlock pc 11 = some (p2HeadOps pc off (rotRegs rot).1)
             else decodeSLBlock pc 7 = some (p1HeadOps pc off (rotRegs rot).1))
    (hdec1 : decodeSLBlock (pc + if isP2 then 32 else 24) 8 =
      some (wmacOps (pc + if isP2 then 32 else 24) .x9 (rotRegs rot).2.1 .x1 .x14))
    (hdec2 : decodeSLBlock (pc + if isP2 then 56 else 48) 8 =
      some (wmacOps (pc + if isP2 then 56 else 48) .x3 (rotRegs rot).2.2.1 .x14 .x1))
    (hdec3 : decodeSLBlock (pc + if isP2 then 80 else 72) 8 =
      some (wmacOps (pc + if isP2 then 80 else 72) .x4 (rotRegs rot).2.2.2 .x1 (rotRegs rot).1))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hpcN : BitVec.ofNat 32 pc + (if isP2 then 104#32 else 96#32) = pcNext)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hbPre : isLocalWordAddr (bP + BitVec.ofNat 32 off))
    (hdPre : isStackAddr (dstP + BitVec.ofNat 32 off)) :
    let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
    let told := if isP2 then (im0.readWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10)).toNat
      else 0
    let (w0, w1, w2, w3) := rotVals t0 t1 t2 x26 rot
    ∃ x1' x13' x14' x15' em' out t0' t1' t2' x26',
      let im' := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, u2, u3) := rotVals t0' t1' t2' x26' ⟨(rot.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (if isP2 then p2StepPCs pc else p1StepPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨pcNext, ⟨x1', sp, a2v, a3v, t0', t1', t2', a0v, a1v, cnt, dstP, bP, x13', x14', x15'⟩,
          x26', em', false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      out.toNat + 2 ^ 32 * limbs32Val [u0, u1, u2, u3] =
        limbs32Val [a0v, a1v, a2v, a3v] * bj.toNat + told + limbs32Val [w0, w1, w2, w3] := by
  let w0v := (rotVals t0 t1 t2 x26 rot).1
  let w1v := (rotVals t0 t1 t2 x26 rot).2.1
  let w2v := (rotVals t0 t1 t2 x26 rot).2.2.1
  let w3v := (rotVals t0 t1 t2 x26 rot).2.2.2
  let bj := im0.readWord ((bP + BitVec.ofNat 32 off).extractLsb' 2 10)
  have hhead : ∃ out c0v x14a x15a,
      let imA := im0.writeWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10) out
      BioExecPCs (if isP2 then
          [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
           BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
           BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
           BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 30)]
        else
          [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
           BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
           BitVec.ofNat 32 (pc + 20)])
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨BitVec.ofNat 32 (pc + if isP2 then 32 else 24),
          ⟨c0v, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, out, x14a, x15a⟩,
          x26, bj, false, none⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioNonFifoFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩ ∧
      out.toNat + 2 ^ 32 * c0v.toNat = a0v.toNat * bj.toNat +
        ((if isP2 then (im0.readWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10)).toNat
          else 0) + w0v.toNat) := by
    cases isP2 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hdecH ⊢
      rcases rot with ⟨_ | _ | _ | _ | _, hr⟩
      case succ.succ.succ.succ => omega
      all_goals
        dsimp only [w0v, rotRegs, rotVals, p1HeadOps, p2HeadOps] at hdecH ⊢
        let cIn : BioCoreState :=
          ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14,
            x15⟩, x26, em, false, none⟩
        let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        obtain ⟨hexH, hldH, hfrH, _, _⟩ := bioExecPCs_of_slBlock _ pc _ cIn shIn hdecH hload rfl
          rfl rfl (by
            sl_dsimp [cIn, shIn]
            rw [hoff]
            first
              | exact ⟨hbPre, trivial, trivial, isStackAddr_to_local hdPre, trivial, trivial,
                  trivial, hdPre, trivial, trivial, trivial, trivial⟩
              | exact ⟨hbPre, trivial, trivial, trivial, hdPre, trivial, trivial, trivial⟩)
        sl_dsimp [cIn, shIn] at hexH hldH hfrH
        simp only [v4_get0, v4_set0, hoff] at hexH hldH hfrH
        try rw [show BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
          BitVec.ofNat 32 (pc + 24) by grind] at hexH
        try rw [show BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
          4#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 32) by grind] at hexH
        exact ⟨_, _, _, _, hexH, hldH, hfrH,
          by first | (rw [Nat.zero_add]; exact p1Head_arith _ _ _)
                   | (rw [← Nat.add_assoc]; exact p2Head_arith _ _ _ _)⟩)
  rcases hhead with ⟨out, c0v, x14a, x15a, hexH, hldH, hfrH, har0⟩
  have hp12 : BitVec.ofNat 32 (pc + if isP2 then 32 else 24) + 24#32 =
      BitVec.ofNat 32 (pc + if isP2 then 56 else 48) := by cases isP2 <;> grind
  have hp23 : BitVec.ofNat 32 (pc + if isP2 then 56 else 48) + 24#32 =
      BitVec.ofNat 32 (pc + if isP2 then 80 else 72) := by cases isP2 <;> grind
  have hp34 : BitVec.ofNat 32 (pc + if isP2 then 80 else 72) + 24#32 = pcNext := by
    rw [← hpcN]
    cases isP2 <;> grind
  obtain ⟨r0a, r1a, r2a, r3a, _, _, x14a', _, w1', c1v, hex1, hx141, hu1a, hu2a, hu3a, har1⟩ :=
    wmac_step_exec ⟨0, by decide⟩ rot hdec1 hp12 hldH
  rw [hx141] at hex1
  obtain ⟨r0b, r1b, r2b, r3b, x1b', _, _, _, w2', c2v, hex2, hx12, hu1b, hu2b, hu3b, har2⟩ :=
    wmac_step_exec ⟨1, by decide⟩ rot hdec2 hp23 hldH
  rw [hx12] at hex2
  obtain ⟨r0c, r1c, r2c, r3c, _, _, _, _, w3', w0', hex3, hr0c, hr1c, hr2c, hr3c, har3⟩ :=
    wmac_step_exec ⟨2, by decide⟩ rot hdec3 hp34 hldH
  have hexAll := ((hexH.trans hex1).trans hex2).trans hex3
  have hpcEq : (if isP2 then
      [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
       BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
       BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
       BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 30)]
    else
      [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
       BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
       BitVec.ofNat 32 (pc + 20)]) ++
    [BitVec.ofNat 32 (pc + if isP2 then 32 else 24),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 4),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 8),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 10),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 12),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 16),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 20),
     BitVec.ofNat 32 ((pc + if isP2 then 32 else 24) + 22)] ++
    [BitVec.ofNat 32 (pc + if isP2 then 56 else 48),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 4),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 8),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 10),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 12),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 16),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 20),
     BitVec.ofNat 32 ((pc + if isP2 then 56 else 48) + 22)] ++
    [BitVec.ofNat 32 (pc + if isP2 then 80 else 72),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 4),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 8),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 10),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 12),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 16),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 20),
     BitVec.ofNat 32 ((pc + if isP2 then 80 else 72) + 22)] =
    (if isP2 then p2StepPCs pc else p1StepPCs pc) := by
    cases isP2 <;> simp [p1StepPCs, p2StepPCs, Nat.add_assoc]
  rw [hpcEq] at hexAll
  rw [hu2a] at har2
  rw [hu3b, hu3a] at har3
  have hrotNext : rotVals r0c r1c r2c r3c ⟨(rot.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ =
      (w1', w2', w3', w0') := by
    rcases rot with ⟨_ | _ | _ | _ | _, hr⟩
    case succ.succ.succ.succ => omega
    all_goals
      dsimp only [rotVals] at hu1a hu1b hu2b hr0c hr1c hr2c hr3c ⊢
      simp_all
  refine ⟨_, _, _, _, _, out, r0c, r1c, r2c, r3c, hexAll, hldH, ⟨rfl, hfrH⟩, ?_⟩
  dsimp only [rotVals] at hrotNext
  rw [hrotNext]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hp := p1Step_combine_poly (2 ^ 32) a0v.toNat a1v.toNat a2v.toNat a3v.toNat bj.toNat
    ((if isP2 then (im0.readWord ((dstP + BitVec.ofNat 32 off).extractLsb' 2 10)).toNat else 0) +
      w0v.toNat) w1v.toNat w2v.toNat w3v.toNat out.toNat c0v.toNat w1'.toNat c1v.toNat
    w2'.toNat c2v.toNat w3'.toNat w0'.toNat har0 har1 har2 har3
  cases isP2 <;> rcases rot with ⟨_ | _ | _ | _ | _, hr⟩
  case false.succ.succ.succ.succ | true.succ.succ.succ.succ => omega
  all_goals
    simp only [w0v, w1v, w2v, w3v, rotVals, bj, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add] at hp ⊢
    omega

private theorem mul_pass_iter (isP2 : Bool) {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp a2v a3v t0 t1 t2 a0v a1v cnt dstP bP x13 x14 x15 x26 em}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32)
    (hdLo : 0x0F10 ≤ dstP.toNat) (hdHi : dstP.toNat + 16 ≤ 0x1000) (hdAl : dstP.toNat % 4 = 0)
    (hbHi : bP.toNat + 16 ≤ 0x1000) (hbAl : bP.toNat % 4 = 0)
    (hdisj : dstP.toNat + 16 ≤ bP.toNat ∨ bP.toNat + 16 ≤ dstP.toNat) :
    ∃ x1' x13' x14' x15' em' im' t0' t1' t2' x26',
      BioExecPCs (if isP2 then mulP2IterPCs else mulP1IterPCs)
        ⟨if isP2 then 0x0af8#32 else 0x0948#32,
          ⟨x1, sp, a2v, a3v, t0, t1, t2, a0v, a1v, cnt, dstP, bP, x13, x14, x15⟩,
          x26, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨if cnt = 2#32 then (if isP2 then 0x0af8#32 else 0x0948#32)
         else (if isP2 then 0x0ca4#32 else 0x0ad4#32),
          ⟨x1', sp, a2v, a3v, t0', t1', t2', a0v, a1v,
            if cnt = 2#32 then 1#32 else 0#32, dstP + 16#32, bP + 16#32, x13', x14', x15'⟩,
          x26', em', false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      imemAgreeOutside im0 im' (dstP.toNat / 4) (dstP.toNat / 4 + 4) ∧
      limbs32Val (readWords im' dstP 4) + 2 ^ 128 * limbs32Val [t0', t1', t2', x26'] =
        limbs32Val [a0v, a1v, a2v, a3v] * limbs32Val (readWords im0 bP 4) +
          (if isP2 then limbs32Val (readWords im0 dstP 4) else 0) +
          limbs32Val [t0, t1, t2, x26] := by
  have hbPre : ∀ k : Nat, (hk : k < 16 := by decide) → (ha : k % 4 = 0 := by rfl) →
      isLocalWordAddr (bP + BitVec.ofNat 32 k) := fun k hk ha => by
    have := addr_add_toNat (a := bP) (k := k) (by omega)
    exact ⟨by omega, by omega⟩
  have hdPre : ∀ k : Nat, (hk : k < 16 := by decide) → (ha : k % 4 = 0 := by rfl) →
      isStackAddr (dstP + BitVec.ofNat 32 k) := fun k hk ha => by
    have := addr_add_toNat (a := dstP) (k := k) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hwdIdx : ∀ k : Nat, (hk : k < 16 := by decide) → (ha : k % 4 = 0 := by rfl) →
      ((dstP + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = dstP.toNat / 4 + k / 4 := fun k hk ha =>
        by
    have := addr_add_toNat (a := dstP) (k := k) (by omega)
    rw [addr_wordIdx_toNat (by omega), this]
    omega
  have hdisjBD : ∀ {k m : Nat}, (hk : k < 16 := by decide) → (hka : k % 4 = 0 := by rfl) →
      (hm : m < 16 := by decide) → (hma : m % 4 = 0 := by rfl) →
      (dstP + BitVec.ofNat 32 k).extractLsb' 2 10 ≠ (bP + BitVec.ofNat 32 m).extractLsb' 2 10 :=
    fun {k m} hk hka hm hma heq => by
      have hmN := addr_add_toNat (a := bP) (k := m) (by omega)
      have := congrArg BitVec.toNat heq
      rw [hwdIdx _ hk hka, addr_wordIdx_toNat (by omega), hmN] at this
      omega
  have hdisjD : ∀ {k1 k2 : Nat}, (hk1 : k1 < 16 := by decide) → (hk2 : k2 < 16 := by decide) →
      (ha1 : k1 % 4 = 0 := by rfl) → (ha2 : k2 % 4 = 0 := by rfl) → (hne : k1 ≠ k2 := by decide) →
      (dstP + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (dstP + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
    fun {k1 k2} hk1 hk2 ha1 ha2 hne heq => by
      have := congrArg BitVec.toNat heq
      rw [hwdIdx _ hk1 ha1, hwdIdx _ hk2 ha2] at this
      omega
  have hagW : ∀ (im : Imem) (k : Nat) (v : BitVec 32), (hk : k < 16 := by decide) →
      (ha : k % 4 = 0 := by rfl) →
      imemAgreeOutside im (im.writeWord ((dstP + BitVec.ofNat 32 k).extractLsb' 2 10) v)
        (dstP.toNat / 4) (dstP.toNat / 4 + 4) := fun _ k _ hk ha =>
    imemAgreeOutside_writeWord (by rw [hwdIdx k hk ha]; omega) (by rw [hwdIdx k hk ha]; omega) _
  let pc0 : Nat := if isP2 then 2808 else 2376
  let pc1 : Nat := if isP2 then 2912 else 2472
  let pc2 : Nat := if isP2 then 3016 else 2568
  let pc3 : Nat := if isP2 then 3120 else 2664
  let pcInc : Nat := if isP2 then 3224 else 2760
  obtain ⟨_, _, _, _, _, o0, u0, u1, u2, u3, hex0, hld0, hfr0, ha0Eq⟩ :=
    mul_step_exec isP2 ⟨0, by decide⟩ (pc := pc0) (off := 0) (pcNext := BitVec.ofNat 32 pc1)
      (by cases isP2 <;> first | exact p1_0h_dec | exact p2_0h_dec)
      (by cases isP2 <;> first | exact p1_0w1_dec | exact p2_0w1_dec)
      (by cases isP2 <;> first | exact p1_0w2_dec | exact p2_0w2_dec)
      (by cases isP2 <;> first | exact p1_0w3_dec | exact p2_0w3_dec)
      rfl (by cases isP2 <;> rfl) hload (hbPre 0) (hdPre 0)
  obtain ⟨_, _, _, _, _, o1, v0, v1, v2, v3, hex1, hld1, hfr1, ha1Eq⟩ :=
    mul_step_exec isP2 ⟨1, by decide⟩ (pc := pc1) (off := 4) (pcNext := BitVec.ofNat 32 pc2)
      (by cases isP2 <;> first | exact p1_1h_dec | exact p2_1h_dec)
      (by cases isP2 <;> first | exact p1_1w1_dec | exact p2_1w1_dec)
      (by cases isP2 <;> first | exact p1_1w2_dec | exact p2_1w2_dec)
      (by cases isP2 <;> first | exact p1_1w3_dec | exact p2_1w3_dec)
      rfl (by cases isP2 <;> rfl) hld0 (hbPre 4) (hdPre 4)
  obtain ⟨_, _, _, _, _, o2, q0, q1, q2, q3, hex2, hld2, hfr2, ha2Eq⟩ :=
    mul_step_exec isP2 ⟨2, by decide⟩ (pc := pc2) (off := 8) (pcNext := BitVec.ofNat 32 pc3)
      (by cases isP2 <;> first | exact p1_2h_dec | exact p2_2h_dec)
      (by cases isP2 <;> first | exact p1_2w1_dec | exact p2_2w1_dec)
      (by cases isP2 <;> first | exact p1_2w2_dec | exact p2_2w2_dec)
      (by cases isP2 <;> first | exact p1_2w3_dec | exact p2_2w3_dec)
      rfl (by cases isP2 <;> rfl) hld1 (hbPre 8) (hdPre 8)
  obtain ⟨x1f, x13f, x14f, x15f, emf, o3, r0, r1, r2, r3, hex3, hld3, hfr3, ha3Eq⟩ :=
    mul_step_exec isP2 ⟨3, by decide⟩ (pc := pc3) (off := 12) (pcNext := BitVec.ofNat 32 pcInc)
      (by cases isP2 <;> first | exact p1_3h_dec | exact p2_3h_dec)
      (by cases isP2 <;> first | exact p1_3w1_dec | exact p2_3w1_dec)
      (by cases isP2 <;> first | exact p1_3w2_dec | exact p2_3w2_dec)
      (by cases isP2 <;> first | exact p1_3w3_dec | exact p2_3w3_dec)
      rfl (by cases isP2 <;> rfl) hld2 (hbPre 12) (hdPre 12)
  let imD := (((im0.writeWord ((dstP + 0#32).extractLsb' 2 10) o0).writeWord
    ((dstP + 4#32).extractLsb' 2 10) o1).writeWord
    ((dstP + 8#32).extractLsb' 2 10) o2).writeWord
    ((dstP + 12#32).extractLsb' 2 10) o3
  let shD : BioSharedState := ⟨fs, gp, ev, fe, ⟨imD, im1, im2, im3⟩, emem, flt, irq⟩
  have hagAll : imemAgreeOutside im0 imD (dstP.toNat / 4) (dstP.toNat / 4 + 4) :=
    (((hagW _ 0 _).trans (hagW _ 4 _)).trans (hagW _ 8 _)).trans (hagW _ 12 _)
  have hDList : readWords imD dstP 4 = [o0, o1, o2, o3] := by
    rw [readWords_4_eq]
    simp only [List.cons.injEq, and_true, imD, WordMem.readWord_writeWord_same]
    refine ⟨?_, ?_, ?_⟩
    · rw [show dstP.extractLsb' 2 10 = (dstP + 0#32).extractLsb' 2 10 by simp]
      repeat rw [WordMem.readWord_writeWord_ne _ hdisjD]
      exact WordMem.readWord_writeWord_same _ _ _
    all_goals
      repeat rw [WordMem.readWord_writeWord_ne _ hdisjD]
      exact WordMem.readWord_writeWord_same _ _ _
  cases isP2 <;> (
    simp only [pc0, pc1, pc2, pc3, pcInc, Bool.false_eq_true, ↓reduceIte]
      at hex0 hex1 hex2 hex3 ha0Eq ha1Eq ha2Eq ha3Eq ⊢
    repeat rw [WordMem.readWord_writeWord_ne _ hdisjBD] at ha1Eq
    repeat rw [WordMem.readWord_writeWord_ne _ hdisjBD] at ha2Eq
    repeat rw [WordMem.readWord_writeWord_ne _ hdisjBD] at ha3Eq
    try repeat rw [WordMem.readWord_writeWord_ne _ hdisjD] at ha1Eq
    try repeat rw [WordMem.readWord_writeWord_ne _ hdisjD] at ha2Eq
    try repeat rw [WordMem.readWord_writeWord_ne _ hdisjD] at ha3Eq
    obtain ⟨hexInc, hldInc, hfrInc, _, _⟩ := bioExecPCs_of_slBlock 3 pcInc (mulIncOps pcInc)
      ⟨BitVec.ofNat 32 pcInc, ⟨x1f, sp, a2v, a3v, r0, r1, r2, a0v, a1v, cnt, dstP, bP, x13f, x14f,
        x15f⟩, r3, emf, false, none⟩ shD
      (by dsimp only [pcInc]; first | exact mulP1Inc_dec | exact mulP2Inc_dec) hld3 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial⟩
    sl_dsimp [pcInc, shD, mulIncOps] at hexInc hldInc hfrInc
    simp only [i64_16_w32, i64_m1_w32] at hexInc hldInc hfrInc
    try rw [show ((0x0ac8#32 : BitVec 32) + 2#32 + 2#32 + 4#32) = 0x0ad0#32 from rfl] at hexInc
    try rw [show ((0x0c98#32 : BitVec 32) + 2#32 + 2#32 + 4#32) = 0x0ca0#32 from rfl] at hexInc
    have hexBr := hexInc.trans (by
      first
        | exact bioExecPCs_br 0x0ad0 1 .x10 .x0 (-392) 4 0x0948#32 0x0ad4#32 hldInc rfl rfl rfl
        | exact bioExecPCs_br 0x0ca0 1 .x10 .x0 (-424) 4 0x0af8#32 0x0ca4#32 hldInc rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexBr
    have hexAll := (((hex0.trans hex1).trans hex2).trans hex3).trans hexBr
    rcases hcnt with rfl | rfl <;> (
      simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
        show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
        show (1#32 != 0#32) = true from rfl, show (0#32 != 0#32) = false from rfl,
        show (1#32 : BitVec 32) ≠ 2#32 by decide, Bool.false_eq_true, ↓reduceIte] at hexAll ⊢
      exact ⟨_, _, _, _, _, imD, r0, r1, r2, r3, hexAll, hldInc,
        (((hfr0.trans hfr1).trans hfr2).trans hfr3).trans ⟨rfl, hfrInc⟩, hagAll, by
          rw [hDList, readWords_4_eq]
          try rw [readWords_4_eq]
          have hres := mul_pass_combine4 (2 ^ 32) (limbs32Val [a0v, a1v, a2v, a3v])
            o0.toNat o1.toNat o2.toNat o3.toNat
            (im0.readWord ((bP + 0#32).extractLsb' 2 10)).toNat
            (im0.readWord ((bP + 4#32).extractLsb' 2 10)).toNat
            (im0.readWord ((bP + 8#32).extractLsb' 2 10)).toNat
            (im0.readWord ((bP + 12#32).extractLsb' 2 10)).toNat
            _ _ _ _
            (limbs32Val [t0, t1, t2, x26]) (limbs32Val [u1, u2, u3, u0])
            (limbs32Val [v2, v3, v0, v1]) (limbs32Val [q3, q0, q1, q2]) (limbs32Val [r0, r1, r2,
              r3])
            ha0Eq ha1Eq ha2Eq ha3Eq
          rw [show 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) = 2 ^ 128 by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]] at hres
          simpa only [limbs32Val, BitVec.add_zero, Nat.mul_zero, Nat.add_zero] using hres⟩))

private theorem fifoPush_0 (v l : BitVec 32) : BioFifo.push ⟨[], l⟩ v = ⟨[v], l⟩ := rfl
private theorem fifoPush_1 (v0 v1 l : BitVec 32) : BioFifo.push ⟨[v0], l⟩ v1 = ⟨[v0, v1], l⟩ := rfl
private theorem fifoPush_2 (v0 v1 v2 l : BitVec 32) :
    BioFifo.push ⟨[v0, v1], l⟩ v2 = ⟨[v0, v1, v2], l⟩ := rfl
private theorem fifoPop_3 (v0 v1 v2 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1, v2], l⟩ = (v0, ⟨[v1, v2], v0⟩) := rfl
private theorem fifoPop_2 (v0 v1 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1], l⟩ = (v0, ⟨[v1], v0⟩) := rfl

private theorem mul_pass_combine (K Alo Ahi Blo Bhi p0 p1 p2 u p1' p2' hi q : Nat)
    (e1 : p0 + K * u = Alo * Blo + 0) (e2 : p1 + K * p2 = Alo * Bhi + u)
    (e3 : p1' + K * q = Ahi * Blo + p1 + 0) (e4 : p2' + K * hi = Ahi * Bhi + p2 + q) :
    p0 + K * p1' + (K * K) * p2' + (K * K * K) * hi = (Alo + K * Ahi) * (Blo + K * Bhi) := by
  simp only [← Int.natCast_inj, Int.natCast_add, Int.natCast_mul,
    show ((0 : Nat) : Int) = 0 from rfl] at *
  grobner

/-! ## Public Specification of `fe_mul` (`0x0928`) -/

@[expose] public section

/-- Machine-code specification of `fe_mul` (`0x0928`): computes `out ≡ a * b (mod p25519)` for
arbitrary 8-word `< 2^256` inputs with arbitrary aliasing among `out`, `pa`, `pb`. -/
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
  rcases sh with ⟨⟨f0, f1, ⟨f2e, f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc hsp ha0 ha1 ha2
  simp only [v4_get2] at hf2
  subst tr pw pc0 x2 x10 x11 x12 f2e
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 :=
    addr_sub_toNat (k := 48) (by decide) (by omega) (by decide)
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hsp'A : ∀ k : Nat, (hk : k < 48 := by decide) → (ha : k % 4 = 0 := by rfl) →
      (sp' + BitVec.ofNat 32 k).toNat = sp'.toNat + k ∧
      ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = sp'.toNat / 4 + k / 4 := fun k hk ha =>
        by
    have h1 := addr_add_toNat (a := sp') (k := k) (by omega)
    exact ⟨h1, by rw [addr_wordIdx_toNat (by omega), h1]; omega⟩
  have hpaA : ∀ k : Nat, (hk : k < 32 := by decide) → (ha : k % 4 = 0 := by rfl) →
      (pa + BitVec.ofNat 32 k).toNat = pa.toNat + k ∧
      ((pa + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = pa.toNat / 4 + k / 4 := fun k hk ha => by
    have h1 := addr_add_toNat (a := pa) (k := k) (by omega)
    exact ⟨h1, by rw [addr_wordIdx_toNat (by omega), h1]; omega⟩
  have hpb16 := addr_add_toNat (a := pb) (k := 16) (by omega)
  let shIn : BioSharedState := ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem,
    flt, irq⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ := bioExecPCs_of_slBlock 7 0x0928 mulPro1Ops
    ⟨0x0928#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, pb, x13, x14, x15⟩, gm, em, false,
      none⟩ shIn mulPro1_dec hload rfl rfl rfl (by
      sl_dsimp [shIn, mulPro1Ops]
      simp only [v4_get2, v4_set2, fifoPush_0, fifoPush_1, i64_0_w32, i64_4_w32, i64_8_w32,
        BitVec.add_zero]
      exact ⟨trivial, rfl, rfl, rfl, ⟨by omega, haAl⟩,
        ⟨by rw [(hpaA 4).1]; omega, by rw [(hpaA 4).1]; omega⟩,
        ⟨by rw [(hpaA 8).1]; omega, by rw [(hpaA 8).1]; omega⟩,
        trivial⟩)
  sl_dsimp [shIn, mulPro1Ops] at hexP1 hldP1 hfrP1
  simp only [v4_get0, v4_get2, v4_set2, fifoPush_0, fifoPush_1, fifoPush_2,
    i64_m48_w32, i64_0_w32, i64_4_w32, i64_8_w32, BitVec.add_zero] at hexP1 hldP1 hfrP1
  rw [show ((0x0928#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32) = 0x0938#32
    from rfl] at hexP1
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
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ := bioExecPCs_of_slBlock 7 0x0938 mulPro2Ops
    ⟨0x0938#32, ⟨x1, sp', a2, x4, x5, x6, x7, a0, a1, out, pa, pb, x13, x14, x15⟩, gm, em, false,
      none⟩ shF3 mulPro2_dec hldP1 rfl rfl rfl (by
      sl_dsimp [shF3, mulPro2Ops]
      rw [i64_12_w32]
      exact ⟨⟨by rw [(hpaA 12).1]; omega, by rw [(hpaA 12).1]; omega⟩,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  sl_dsimp [shF3, mulPro2Ops] at hexP2 hldP2 hfrP2
  simp only [v4_get0, i64_12_w32, i64_0_w32, i64_2_w32, BitVec.zero_add] at hexP2 hldP2 hfrP2
  rw [show ((0x0938#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0948#32
    from rfl] at hexP2
  -- Pass 1: 2 iterations
  obtain ⟨u1x, u13, u14, u15, uEm, imP1a, u0, u1, u2, u3, hexP1a, hldP1a, hfrP1a, hagP1a, hArP1a⟩ :=
    mul_pass_iter false (x1 := x1) (sp := sp') (a2v := a2) (a3v := a3) (t0 := 0#32) (t1 := 0#32)
      (t2 := 0#32) (a0v := a0) (a1v := a1) (dstP := sp') (bP := pb) (x13 := x13) (x14 := x14)
      (x15 := x15) (x26 := 0#32) (em := em) hldP2 (Or.inl rfl) (by omega) (by omega) hsp'Al
      (by omega) hbAl (Or.inl (by omega))
  simp only [↓reduceIte] at hexP1a
  have hsp'16 := (hsp'A 16).1
  obtain ⟨y1, y13, y14, y15, eB, imP1b, v0, v1, v2, v3, hexP1b, hldP1b, hfrP1b, hagP1b, hArP1b⟩ :=
    mul_pass_iter false (x1 := u1x) (sp := sp') (a2v := a2) (a3v := a3) (t0 := u0) (t1 := u1)
      (t2 := u2) (a0v := a0) (a1v := a1) (dstP := sp' + 16#32) (bP := pb + 16#32) (x13 := u13)
      (x14 := u14) (x15 := u15) (x26 := u3) (em := uEm) hldP1a (Or.inr rfl) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega))
  simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at hexP1b
  -- Mid-setup (8 + 8 insns)
  let shP1b : BioSharedState :=
    ⟨⟨f0, f1, ⟨[pa, out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨imP1b, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexM1, hldM1, hfrM1, _, _⟩ := bioExecPCs_of_slBlock 8 0x0ad4 mulMid1Ops
    ⟨0x0ad4#32, ⟨y1, sp', a2, a3, v0, v1, v2, a0, a1, 0#32, sp' + 16#32 + 16#32, pb + 16#32 + 16#32,
      y13, y14, y15⟩, v3, eB, false, none⟩ shP1b mulMid1_dec hldP1b rfl rfl rfl (by
      sl_dsimp [shP1b, mulMid1Ops]
      simp only [v4_get2, fifoPop_3, i64_32_w32, i64_36_w32, i64_40_w32, i64_44_w32, i64_16_w32,
        i64_20_w32]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, trivial, rfl,
        ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;>
        ((first | rw [(hsp'A 32).1] | rw [(hsp'A 36).1] | rw [(hsp'A 40).1] | rw [(hsp'A 44).1]
                | rw [(hpaA 16).1] | rw [(hpaA 20).1]); omega))
  sl_dsimp [shP1b, mulMid1Ops] at hexM1 hldM1 hfrM1
  simp only [v4_get0, v4_set0, v4_set2, i64_32_w32, i64_36_w32, i64_40_w32, i64_44_w32,
    i64_m32_w32, i64_16_w32, i64_20_w32, bv32_p16_p16_m32] at hexM1 hldM1 hfrM1
  rw [show ((0x0ad4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0ae4#32 from rfl] at hexM1
  let imMid := (((imP1b.writeWord ((sp' + 32#32).extractLsb' 2 10) v0).writeWord
    ((sp' + 36#32).extractLsb' 2 10) v1).writeWord
    ((sp' + 40#32).extractLsb' 2 10) v2).writeWord
    ((sp' + 44#32).extractLsb' 2 10) v3
  have hagMidW : imemAgreeOutside imP1b imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    (((imemAgreeOutside_writeWord (by rw [(hsp'A 32).2]; omega) (by rw [(hsp'A 32).2]; omega)
      _).trans
      (imemAgreeOutside_writeWord (by rw [(hsp'A 36).2]; omega) (by rw [(hsp'A 36).2]; omega)
        _)).trans
      (imemAgreeOutside_writeWord (by rw [(hsp'A 40).2]; omega) (by rw [(hsp'A 40).2]; omega)
        _)).trans
      (imemAgreeOutside_writeWord (by rw [(hsp'A 44).2]; omega) (by rw [(hsp'A 44).2]; omega) _)
  have hagP1All : imemAgreeOutside im0 imMid (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    (hagP1a.widen.trans hagP1b.widen).trans hagMidW.widen
  have haRead : ∀ k : Nat, (hk : k < 32 := by decide) → (ha : k % 4 = 0 := by rfl) →
      imMid.readWord ((pa + BitVec.ofNat 32 k).extractLsb' 2 10) =
        im0.readWord ((pa + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk ha =>
    hagP1All _ (Or.inr (by rw [(hpaA k hk ha).2]; omega))
  have ha4Eq := haRead 16
  have ha5Eq := haRead 20
  have ha6Eq := haRead 24
  have ha7Eq := haRead 28
  dsimp only [imMid] at ha4Eq ha5Eq
  rw [ha4Eq, ha5Eq] at hexM1
  let shF2 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], pa⟩, f3⟩, gp, ev, fe, ⟨imMid, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexM2, hldM2, hfrM2, _, _⟩ := bioExecPCs_of_slBlock 8 0x0ae4 mulMid2Ops
    ⟨0x0ae4#32, ⟨y1, sp', a2, a3, v0, v1, v2, a4, a5, 0#32, pa, pb, y13, y14, y15⟩, v3, eB, false,
      none⟩ shF2 mulMid2_dec hldM1 rfl rfl rfl (by
      sl_dsimp [shF2, mulMid2Ops]
      rw [i64_24_w32, i64_28_w32]
      exact ⟨⟨by rw [(hpaA 24).1]; omega, by rw [(hpaA 24).1]; omega⟩,
        ⟨by rw [(hpaA 28).1]; omega, by rw [(hpaA 28).1]; omega⟩,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  sl_dsimp [shF2, mulMid2Ops] at hexM2 hldM2 hfrM2
  simp only [v4_get0, i64_24_w32, i64_28_w32, i64_0_w32, i64_16_w32, i64_2_w32,
    BitVec.zero_add, ha6Eq, ha7Eq] at hexM2 hldM2 hfrM2
  rw [show ((0x0ae4#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0af8#32 from rfl] at hexM2
  -- Pass 2: 2 iterations
  obtain ⟨q1x, q13, q14, q15, qEm, imP2a, q0, q1, q2, q3, hexP2a, hldP2a, hfrP2a, hagP2a, hArP2a⟩ :=
    mul_pass_iter true (x1 := y1) (sp := sp') (a2v := a6) (a3v := a7) (t0 := 0#32) (t1 := 0#32)
      (t2 := 0#32) (a0v := a4) (a1v := a5) (dstP := sp' + 16#32) (bP := pb) (x13 := y13)
      (x14 := y14) (x15 := y15) (x26 := 0#32) (em := eB) hldM2 (Or.inl rfl) (by omega) (by omega)
      (by omega) (by omega) hbAl (Or.inl (by omega))
  simp only [↓reduceIte] at hexP2a
  have hsp'16_16 : sp' + 16#32 + 16#32 = sp' + 32#32 := by
    rw [bv32_add_assoc_const]
    rfl
  rw [hsp'16_16] at hexP2a
  have hsp'32 := (hsp'A 32).1
  obtain ⟨z1, z13, z14, z15, e2B, imP2b, t12, t13, t14, t15, hexP2b, hldP2b, hfrP2b, hagP2b,
    hArP2b⟩ :=
    mul_pass_iter true (x1 := q1x) (sp := sp') (a2v := a6) (a3v := a7) (t0 := q0) (t1 := q1)
      (t2 := q2) (a0v := a4) (a1v := a5) (dstP := sp' + 32#32) (bP := pb + 16#32) (x13 := q13)
      (x14 := q14) (x15 := q15) (x26 := q3) (em := qEm) hldP2a (Or.inr rfl) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega))
  simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at hexP2b
  -- Epilogue (6 insns -> 0x0cb0)
  let shP2b : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], pa⟩, f3⟩, gp, ev, fe, ⟨imP2b, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ := bioExecPCs_of_slBlock 6 0x0ca4 mulEpiOps
    ⟨0x0ca4#32, ⟨z1, sp', a6, a7, t12, t13, t14, a4, a5, 0#32, sp' + 32#32 + 16#32,
      pb + 16#32 + 16#32, z13, z14, z15⟩, t15, e2B, false, none⟩ shP2b mulEpi_dec hldP2b
    rfl rfl rfl (by
      sl_dsimp [shP2b, mulEpiOps]
      simp only [v4_get2, v4_set2, fifoPop_2]
      exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, trivial⟩)
  sl_dsimp [shP2b, mulEpiOps] at hexEpi hldEpi hfrEpi
  simp only [v4_set2, BitVec.zero_add] at hexEpi hldEpi hfrEpi
  rw [show ((0x0ca4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0cb0#32 from
    rfl] at hexEpi
  -- Chain into `.Lreduce512` (`reduce512_spec`)
  obtain ⟨cF, shF, hexRed, hldF, hfrRed, hntF, hnpF, hpcF, hx1F, hspF, _, _, hagRed, hModRed⟩ :=
    reduce512_spec
      (c := ⟨0x0cb0#32, ⟨x1, sp', t12, a7, t15, t14, t14, a4, a5, out, sp' + 32#32 + 16#32,
        pb + 16#32 + 16#32, z13, z14, z15⟩, t15, t13, false, none⟩)
      (sp := sp') (out := out) hldEpi rfl rfl rfl rfl rfl (by omega) (by omega) hsp'Al
      (by omega) hoHi hoAl (Or.inl (by omega))
  dsimp only [v4_get0] at hpcF hx1F hspF hagRed hModRed
  simp only [Bool.false_eq_true, ↓reduceIte] at hexP1a hexP1b hexP2a hexP2b
  have hexAll := (((((((hexP1.trans hexP2).trans hexP1a).trans hexP1b).trans hexM1).trans
    hexM2).trans hexP2a).trans hexP2b).trans (hexEpi.trans hexRed)
  rw [show ((((((([0x0928#32, 0x092a#32, 0x092c#32, 0x092e#32, 0x0930#32, 0x0932#32, 0x0934#32] ++
    [0x0938#32, 0x093c#32, 0x093e#32, 0x0940#32, 0x0942#32, 0x0944#32, 0x0946#32]) ++
    mulP1IterPCs) ++ mulP1IterPCs) ++ [0x0ad4#32, 0x0ad6#32, 0x0ad8#32, 0x0ada#32, 0x0adc#32,
    0x0ade#32, 0x0ae0#32, 0x0ae2#32]) ++ [0x0ae4#32, 0x0ae8#32, 0x0aec#32, 0x0aee#32, 0x0af0#32,
    0x0af2#32, 0x0af4#32, 0x0af6#32]) ++ mulP2IterPCs) ++ mulP2IterPCs) ++ ([0x0ca4#32, 0x0ca6#32,
    0x0ca8#32, 0x0caa#32, 0x0cac#32, 0x0cae#32] ++ reduce512PCs) = feMulPCs by
      unfold feMulPCs; simp only [List.append_assoc, List.cons_append, List.nil_append]] at hexAll
  have hagPreRed : imemAgreeOutside im0 imP2b (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    hagP1All.trans (hagP2a.widen.trans hagP2b.widen)
  have hfifoEq : shF.fifos = ⟨f0, f1, ⟨[], x1⟩, f3⟩ := hfrRed.1
  refine ⟨cF, shF, hexAll, hldF,
    ((((((((hfrP1.trans hfrP2).trans hfrP1a.2).trans hfrP1b.2).trans hfrM1).trans hfrM2).trans
      hfrP2a.2).trans hfrP2b.2).trans hfrEpi).trans hfrRed.2,
    (by rw [hfifoEq]; rfl), (by rw [hfifoEq]; rfl),
    (by rw [hfifoEq]; rfl), (by rw [hfifoEq]; rfl),
    hntF, hnpF, hpcF, hx1F, by rw [hspF, bv32_m48_p48],
    fun idx hspOut houtOut => by
      dsimp only [v4_get0]
      rw [hagRed idx (by omega), hagPreRed idx (by omega)],
    ?_⟩
  have hProd512 : limbs32Val (readWords imP2b sp' 12 ++ [t12, t13, t14, t15]) =
      limbs32Val (readWords im0 pa 8) * limbs32Val (readWords im0 pb 8) := by
    have hA_split : limbs32Val (readWords im0 pa 8) =
        limbs32Val [a0, a1, a2, a3] + 2 ^ 128 * limbs32Val [a4, a5, a6, a7] := by
      rw [show (8 : Nat) = 4 + 4 from rfl, readWords_append im0 pa 4 4 (by omega),
        limbs32Val_append, readWords_length, readWords_4_eq, readWords_4_eq]
      simp only [bv32_add_assoc_const]
      rfl
    have hB_split : limbs32Val (readWords im0 pb 8) =
        limbs32Val (readWords im0 pb 4) + 2 ^ 128 * limbs32Val (readWords im0 (pb + 16#32) 4) := by
      rw [show (8 : Nat) = 4 + 4 from rfl, readWords_append im0 pb 4 4 (by omega),
        limbs32Val_append, readWords_length]
    have hBhi_P1a : readWords imP1a (pb + 16#32) 4 = readWords im0 (pb + 16#32) 4 :=
      readWords_eq_agree hagP1a
    have hBlo_Mid : readWords imMid pb 4 = readWords im0 pb 4 :=
      readWords_eq_agree hagP1All
    have hBhi_P2a : readWords imP2a (pb + 16#32) 4 = readWords im0 (pb + 16#32) 4 :=
      readWords_eq_of_agreeOutside (hagP1All.trans hagP2a.widen)
        (by omega) (by omega) (Or.inr (by omega))
    have hMid0 : readWords imMid sp' 4 = readWords imP1a sp' 4 := by
      rw [readWords_eq_agree hagMidW,
          readWords_eq_agree hagP1b]
    have hMid4 : readWords imMid (sp' + 16#32) 4 = readWords imP1b (sp' + 16#32) 4 :=
      readWords_eq_agree hagMidW
    have hMid8 : readWords imMid (sp' + 32#32) 4 = [v0, v1, v2, v3] := by
      have hdisjS : ∀ {k1 k2 : Nat}, (hk1 : k1 < 48 := by decide) → (hk2 : k2 < 48 := by decide) →
          (ha1 : k1 % 4 = 0 := by rfl) → (ha2 : k2 % 4 = 0 := by rfl) →
            (hne : k1 ≠ k2 := by decide) →
          (sp' + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠
            (sp' + BitVec.ofNat 32 k1).extractLsb' 2 10 := fun hk1 hk2 ha1 ha2 hne heq => by
        have := congrArg BitVec.toNat heq
        rw [(hsp'A _ hk1 ha1).2, (hsp'A _ hk2 ha2).2] at this
        omega
      rw [readWords_4_eq]
      simp only [bv32_add_assoc_const, show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
        show (32#32 : BitVec 32) + 8#32 = 40#32 from rfl,
        show (32#32 : BitVec 32) + 12#32 = 44#32 from rfl, List.cons.injEq, and_true, imMid,
        WordMem.readWord_writeWord_same]
      refine ⟨?_, ?_, ?_⟩
      all_goals
        repeat rw [WordMem.readWord_writeWord_ne _ hdisjS]
        exact WordMem.readWord_writeWord_same _ _ _
    have hP2a8 : readWords imP2a (sp' + 32#32) 4 = [v0, v1, v2, v3] := by
      rw [readWords_eq_agree hagP2a, hMid8]
    have hFin0 : readWords imP2b sp' 4 = readWords imP1a sp' 4 := by
      rw [readWords_eq_agree hagP2b,
          readWords_eq_agree hagP2a, hMid0]
    have hFin4 : readWords imP2b (sp' + 16#32) 4 = readWords imP2a (sp' + 16#32) 4 :=
      readWords_eq_agree hagP2b
    have h12_split : limbs32Val (readWords imP2b sp' 12 ++ [t12, t13, t14, t15]) =
        limbs32Val (readWords imP2b sp' 4) +
        2 ^ 128 * limbs32Val (readWords imP2b (sp' + 16#32) 4) +
        2 ^ 256 * limbs32Val (readWords imP2b (sp' + 32#32) 4) +
        (2 ^ 128 * 2 ^ 128 * 2 ^ 128) * limbs32Val [t12, t13, t14, t15] := by
      rw [show (12 : Nat) = 4 + 8 from rfl, readWords_append imP2b sp' 4 8 (by omega),
        show (8 : Nat) = 4 + 4 from rfl, readWords_append imP2b (sp' + 16#32) 4 4 (by omega),
        hsp'16_16, List.append_assoc, List.append_assoc,
        limbs32Val_append, limbs32Val_append, limbs32Val_append,
        readWords_length, readWords_length, readWords_length,
        show 32 * 4 = 128 from rfl, show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← Nat.pow_add]]
      grind
    rw [h12_split, hFin0, hFin4, hA_split, hB_split]
    rw [hBhi_P1a] at hArP1b
    rw [hBlo_Mid, hMid4] at hArP2a
    rw [hBhi_P2a, hP2a8] at hArP2b
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      show limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 from rfl] at hArP1a hArP1b hArP2a hArP2b
    have hres := mul_pass_combine (2 ^ 128) (limbs32Val [a0, a1, a2, a3])
      (limbs32Val [a4, a5, a6, a7]) (limbs32Val (readWords im0 pb 4))
      (limbs32Val (readWords im0 (pb + 16#32) 4)) (limbs32Val (readWords imP1a sp' 4))
      (limbs32Val (readWords imP1b (sp' + 16#32) 4)) (limbs32Val [v0, v1, v2, v3])
      (limbs32Val [u0, u1, u2, u3]) (limbs32Val (readWords imP2a (sp' + 16#32) 4))
      (limbs32Val (readWords imP2b (sp' + 32#32) 4)) (limbs32Val [t12, t13, t14, t15])
      (limbs32Val [q0, q1, q2, q3]) (by omega) hArP1b (by omega) hArP2b
    rw [show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 by rw [← Nat.pow_add]] at hres
    exact hres
  rw [hModRed, hProd512]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
