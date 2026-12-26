/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Fused Field Add/Sub `fe_addsub` (`X25519_1Bio.FieldAddSub`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `fe_addsub` (`0x00e4`): Duff's-2x single-pass pre-fold fused addition and
subtraction modulo `p25519 = 2^255 - 19`, verified both in-place (`out = inp`) and out-of-place
(disjoint 64-byte stack buffers) for arbitrary 8-word `< 2^256` inputs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Arithmetic Lemmas -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_1_w32 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_19_w32 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_32_w32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
private theorem i64_36_w32 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := rfl
private theorem i64_60_w32 : (60 : Int64).toBitVec.setWidth 32 = 60#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_m4_w32 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
private theorem i64_lui80000 : ((524288 : Int64).toBitVec.setWidth 32) <<< 12 = 0x80000000#32 := rfl
private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind
private theorem bv32_add_comm_const (a b c : BitVec 32) : a + b + c = a + c + b := by grind
private theorem bv32_m4_p4 (a : BitVec 32) : a + 0xfffffffc#32 + 4#32 = a := by grind
private theorem bv32_m4_p8 (a : BitVec 32) : a + 0xfffffffc#32 + 8#32 = a + 4#32 := by grind
private theorem bv32_p4_p4 (a : BitVec 32) : a + 4#32 + 4#32 = a + 8#32 := by grind
private theorem bv32_p4_p24 (a : BitVec 32) : a + 4#32 + BitVec.ofNat 32 (8 * 3) = a + 28#32 := by
  grind
private theorem bv32_p28_p32 (a : BitVec 32) : a + 28#32 + 32#32 = a + 60#32 := by grind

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

private theorem bv32_or_hi31_toNat (x : BitVec 32) :
    (0x80000000#32 ||| x).toNat = 2 ^ 31 + x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl]
  have h1 : 2 ^ 31 ||| x.toNat = 2 ^ 31 ||| (x.toNat % 2 ^ 31) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i < 31
    · simp [h, show 31 ≠ i by omega]
    · by_cases h31 : i = 31
      · subst h31; simp
      · have h2 : x.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2, show ¬(i < 31) by omega, show 31 ≠ i by omega]
  rw [h1]
  simpa [Nat.mul_one] using
    (Nat.two_pow_add_eq_or_of_lt (i := 31) (b :=
      x.toNat % 2 ^ 31) (Nat.mod_lt x.toNat (by decide)) 1).symm

/-- Pre-fold addition top-limb identity for `fe_addsub`. -/
private theorem addsub_prefold_add (a7 b7 : BitVec 32) :
    let s7 := a7 + b7
    let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
    let top := (c7 <<< 1) + s7.ushiftRight 31
    let gp := (s7 <<< 1).ushiftRight 1
    let t0 := top * 19#32
    top.toNat ≤ 3 ∧ t0.toNat = 19 * top.toNat ∧ gp.toNat < 2 ^ 31 ∧
    gp.toNat + 2 ^ 31 * top.toNat = a7.toNat + b7.toNat := by
  dsimp only
  have hc := bv32_add_carry_eq a7 b7
  have hs := (a7 + b7).isLt
  have hsh : ((if (a7 + b7).ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1).toNat =
      2 * (if (a7 + b7).ult b7 then 1 else 0) := by split <;> rfl
  have htop : (((if (a7 + b7).ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) +
      (a7 + b7).ushiftRight 31).toNat =
      2 * (if (a7 + b7).ult b7 then 1 else 0) + (a7 + b7).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, hsh, bv32_srli31_toNat]; split <;> omega
  have htopLe : (((if (a7 + b7).ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) +
      (a7 + b7).ushiftRight 31).toNat ≤ 3 := by rw [htop]; split <;> omega
  have hgp := bv32_strip_top_toNat (a7 + b7)
  have ht0 : ((((if (a7 + b7).ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) +
      (a7 + b7).ushiftRight 31) * 19#32).toNat =
      19 * ((((if (a7 + b7).ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) +
      (a7 + b7).ushiftRight 31).toNat) := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  refine ⟨htopLe, ht0, by omega, ?_⟩
  rw [htop, hgp]
  by_cases h : (a7 + b7).ult b7 = true <;> simp only [h, ↓reduceIte,
    Bool.false_eq_true] at hc ⊢ <;> omega

/-- Pre-fold subtraction top-limb identity for `fe_addsub` (also reused in `fe_e_t2`). -/
private theorem addsub_prefold_sub (a7 b7 : BitVec 32) :
    let br7 : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let k := (br7 <<< 1) - d7.ushiftRight 31 + 1#32
    let s0 := k * 19#32
    let tp := 0x80000000#32 ||| d7
    k.toNat ≤ 3 ∧ s0.toNat = 19 * k.toNat ∧ 2 ^ 31 ≤ tp.toNat ∧
    (tp.toNat : Int) - 2 ^ 31 * (k.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) := by
  dsimp only
  have hb := bv32_sub_borrow_eq a7 b7
  have hd := (a7 - b7).isLt
  have hsh : ((if a7.ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1).toNat =
      2 * (if a7.ult b7 then 1 else 0) := by split <;> rfl
  have hsr := bv32_srli31_toNat (a7 - b7)
  have hk : (((if a7.ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat =
      2 * (if a7.ult b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, hsh, hsr, show (1#32 : BitVec 32).toNat = 1 from rfl]
    split <;> omega
  have hkLe : (((if a7.ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat ≤ 3 := by rw [hk]; split <;> omega
  have hs0 : ((((if a7.ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32) * 19#32).toNat =
      19 * ((((if a7.ult b7 then 1#32 else 0#32 : BitVec 32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat) := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  have htp := bv32_or_hi31_toNat (a7 - b7)
  refine ⟨hkLe, hs0, by omega, ?_⟩
  rw [hk, htp]
  by_cases h : a7.ult b7 = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> omega

/-- Single-limb fused add+sub carry/borrow identity. -/
private theorem addsub_limb_step (a b cin bin : BitVec 32) :
    let s1 := a + b
    let c1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + c1
    let br1 : BitVec 32 := if a.ult bin then 1#32 else 0#32
    let d1 := a - bin
    let br2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
    let d2 := d1 - b
    let bout := br2 + br1
    cout.toNat ≤ 2 ∧ bout.toNat ≤ 2 ∧
    s2.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat ∧
    (d2.toNat : Int) - 2 ^ 32 * (bout.toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) - (bin.toNat : Int) := by
  dsimp only
  have h1 := bv32_add_carry_eq a b
  have h2 := bv32_add_carry_eq (a + b) cin
  have h3 := bv32_sub_borrow_eq a bin
  have h4 := bv32_sub_borrow_eq (a - bin) b
  have hco : ((if (a + b + cin).ult cin then 1#32 else 0#32 : BitVec 32) +
      (if (a + b).ult b then 1#32 else 0#32 : BitVec 32)).toNat =
      (if (a + b + cin).ult cin then 1 else 0) + (if (a + b).ult b then 1 else 0) := by
    rw [BitVec.toNat_add]; split <;> split <;> rfl
  have hbo : ((if (a - bin).ult b then 1#32 else 0#32 : BitVec 32) +
      (if a.ult bin then 1#32 else 0#32 : BitVec 32)).toNat =
      (if (a - bin).ult b then 1 else 0) + (if a.ult bin then 1 else 0) := by
    rw [BitVec.toNat_add]; split <;> split <;> rfl
  refine ⟨by rw [hco]; split <;> split <;> omega,
          by rw [hbo]; split <;> split <;> omega,
          by rw [hco]; omega,
          by rw [hbo]
             by_cases ha1 : a.ult bin = true <;> by_cases ha2 : (a - bin).ult b = true <;>
               simp only [ha1, ha2, ↓reduceIte, Bool.false_eq_true] at h3 h4 ⊢ <;> omega⟩

/-! ### Private Decoded Straight-Line Block Tables (Kernel-Checked by `decide`) -/

private noncomputable def addsubP0Ops : List (Nat × MiniOp × Nat) :=
  [(228, .lw .x13 .x11 28, 2), (230, .lw .x14 .x11 60, 2),
   (232, .bin .add .x15 .x13 .x14, 4), (236, .bin .sltu .x5 .x15 .x14, 4),
   (240, .imm .srli .x9 .x15 31, 4), (244, .imm .slli .x5 .x5 1, 2),
   (246, .bin .add .x5 .x5 .x9, 2), (248, .imm .slli .x15 .x15 1, 2)]
private theorem addsubP0Ops_dec : decodeSLBlock 0x00e4 8 = some addsubP0Ops := by decide

private noncomputable def addsubP1Ops : List (Nat × MiniOp × Nat) :=
  [(250, .imm .addi .x6 .x0 19, 2), (252, .bin .mul .x5 .x5 .x6, 4),
   (256, .imm .srli .x15 .x15 1, 2), (258, .bin .add .x3 .x0 .x15, 2),
   (260, .bin .sltu .x8 .x13 .x14, 4), (264, .bin .sub .x13 .x13 .x14, 2),
   (266, .imm .slli .x8 .x8 1, 2), (268, .imm .srli .x9 .x13 31, 4)]
private theorem addsubP1Ops_dec : decodeSLBlock 0x00fa 8 = some addsubP1Ops := by decide

private noncomputable def addsubP2Ops : List (Nat × MiniOp × Nat) :=
  [(272, .bin .sub .x8 .x8 .x9, 2), (274, .imm .addi .x8 .x8 1, 2),
   (276, .bin .mul .x8 .x8 .x6, 4), (280, .imm .lui .x4 .x0 524288, 4),
   (284, .bin .or .x4 .x4 .x13, 4), (288, .imm .addi .x10 .x10 (-4), 2),
   (290, .imm .addi .x11 .x11 (-4), 2), (292, .imm .addi .x12 .x0 4, 2)]
private theorem addsubP2Ops_dec : decodeSLBlock 0x0110 8 = some addsubP2Ops := by decide

-- Even limb body (0x0128, 14 insns split 7+7)
private noncomputable def addsubEven0Ops : List (Nat × MiniOp × Nat) :=
  [(296, .lw .x13 .x11 0, 2), (298, .lw .x14 .x11 32, 2),
   (300, .bin .add .x15 .x13 .x14, 4), (304, .bin .sltu .x9 .x15 .x14, 4),
   (308, .bin .add .x15 .x15 .x5, 2), (310, .sw .x15 .x10 0, 2),
   (312, .bin .sltu .x5 .x15 .x5, 4)]
private theorem addsubEven0Ops_dec : decodeSLBlock 0x0128 7 = some addsubEven0Ops := by decide

private noncomputable def addsubEven1Ops : List (Nat × MiniOp × Nat) :=
  [(316, .bin .sltu .x15 .x13 .x8, 4), (320, .bin .add .x5 .x5 .x9, 2),
   (322, .bin .sub .x13 .x13 .x8, 2), (324, .bin .sltu .x8 .x13 .x14, 4),
   (328, .bin .sub .x13 .x13 .x14, 2), (330, .sw .x13 .x10 32, 2),
   (332, .bin .add .x8 .x8 .x15, 4)]
private theorem addsubEven1Ops_dec : decodeSLBlock 0x013c 7 = some addsubEven1Ops := by decide

-- Odd limb body (0x0150, 17 insns split 7+7+3)
private noncomputable def addsubOdd0Ops : List (Nat × MiniOp × Nat) :=
  [(336, .lw .x13 .x11 4, 2), (338, .lw .x14 .x11 36, 2),
   (340, .bin .add .x15 .x13 .x14, 4), (344, .bin .sltu .x9 .x15 .x14, 4),
   (348, .bin .add .x15 .x15 .x5, 2), (350, .sw .x15 .x10 4, 2),
   (352, .bin .sltu .x5 .x15 .x5, 4)]
private theorem addsubOdd0Ops_dec : decodeSLBlock 0x0150 7 = some addsubOdd0Ops := by decide

private noncomputable def addsubOdd1Ops : List (Nat × MiniOp × Nat) :=
  [(356, .bin .sltu .x15 .x13 .x8, 4), (360, .bin .add .x5 .x5 .x9, 2),
   (362, .bin .sub .x13 .x13 .x8, 2), (364, .bin .sltu .x8 .x13 .x14, 4),
   (368, .bin .sub .x13 .x13 .x14, 2), (370, .sw .x13 .x10 36, 2),
   (372, .bin .add .x8 .x8 .x15, 2)]
private theorem addsubOdd1Ops_dec : decodeSLBlock 0x0164 7 = some addsubOdd1Ops := by decide

private noncomputable def addsubIncOps : List (Nat × MiniOp × Nat) :=
  [(374, .imm .addi .x10 .x10 8, 2), (376, .imm .addi .x11 .x11 8, 2),
   (378, .imm .addi .x12 .x12 (-1), 2)]
private theorem addsubIncOps_dec : decodeSLBlock 0x0176 3 = some addsubIncOps := by decide

private noncomputable def addsubEpiOps : List (Nat × MiniOp × Nat) :=
  [(382, .bin .add .x3 .x3 .x5, 2), (384, .sw .x3 .x10 0, 4),
   (388, .bin .sub .x4 .x4 .x8, 4), (392, .sw .x4 .x10 32, 4)]
private theorem addsubEpiOps_dec : decodeSLBlock 0x017e 4 = some addsubEpiOps := by decide

/-! ## Private Single-Limb Step Lemmas (Even & Odd) -/

@[expose] public section

def addsubEvenPCs : List (BitVec 32) :=
  [0x0128#32, 0x012a#32, 0x012c#32, 0x0130#32, 0x0134#32, 0x0136#32, 0x0138#32,
   0x013c#32, 0x0140#32, 0x0142#32, 0x0144#32, 0x0148#32, 0x014a#32, 0x014c#32]

def addsubOddPCs : List (BitVec 32) :=
  [0x0150#32, 0x0152#32, 0x0154#32, 0x0158#32, 0x015c#32, 0x015e#32, 0x0160#32,
   0x0164#32, 0x0168#32, 0x016a#32, 0x016c#32, 0x0170#32, 0x0172#32, 0x0174#32]

end

/-- Execute `.Las_loop` half (14 insns at `0x0128`), computing limb at
`0(a1), 32(a1) → 0(a0), 32(a0)`. -/
private theorem addsub_even_step
    {x1 x2 x3 x4 t0 x6 x7 s0 x9 oa ia x12 x13 x14 x15 gm em : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hoL : 0x0F10 ≤ oa.toNat) (hoH : oa.toNat + 36 ≤ 0x1000) (hoA : oa.toNat % 4 = 0)
    (hiH : ia.toNat + 36 ≤ 0x1000) (hiA : ia.toNat % 4 = 0) :
    let ai := im0.readWord (ia.extractLsb' 2 10)
    let bi := im0.readWord ((ia + 32#32).extractLsb' 2 10)
    let addW := ai + bi + t0
    let cOut : BitVec 32 :=
      (if addW.ult t0 then 1#32 else 0#32) + (if (ai + bi).ult bi then 1#32 else 0#32)
    let subW := ai - s0 - bi
    let bOut : BitVec 32 :=
      (if (ai - s0).ult bi then 1#32 else 0#32) + (if ai.ult s0 then 1#32 else 0#32)
    let im' := (im0.writeWord (oa.extractLsb' 2 10) addW).writeWord ((oa +
      32#32).extractLsb' 2 10) subW
    let cIn : BioCoreState := ⟨0x0128#32,
      ⟨x1, x2, x3, x4, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩, gm, em, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    let shOut : BioSharedState := ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
    ∃ cOut' : BioCoreState,
      BioExecPCs addsubEvenPCs cIn shIn cOut' shOut ∧
      x25519Loaded shOut ∧ BioNonFifoFrame shIn shOut ∧
      cOut'.trapped = false ∧ cOut'.pendingWb = none ∧
      cOut'.pc = 0x0150#32 ∧ cOut'.regs.X1 = x1 ∧ cOut'.regs.X2 = x2 ∧
      cOut'.regs.X3 = x3 ∧ cOut'.regs.X4 = x4 ∧
      cOut'.regs.X5 = cOut ∧ cOut'.regs.X8 = bOut ∧
      cOut'.regs.X10 = oa ∧ cOut'.regs.X11 = ia ∧ cOut'.regs.X12 = x12 ∧
      cOut'.gpioMask = gm ∧ cOut'.eventMask = em := by
  intro ai bi addW cOut subW bOut im' cIn shIn shOut
  have hoa32 : (oa + 32#32).toNat = oa.toNat + 32 := addr_add_toNat (by omega)
  have hia32 : (ia + 32#32).toNat = ia.toNat + 32 := addr_add_toNat (by omega)
  have hpre0 : SLBlockPre addsubEven0Ops cIn shIn := by
    dsimp only [cIn, shIn, addsubEven0Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [i64_0_w32, i64_32_w32, BitVec.add_zero]
    exact ⟨⟨by omega, hiA⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial,
      ⟨hoL, by omega, hoA⟩, trivial, trivial⟩
  obtain ⟨hex0, hld0, hfr0, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0128 addsubEven0Ops cIn shIn addsubEven0Ops_dec hload rfl rfl rfl
      hpre0
  dsimp only [cIn, shIn, addsubEven0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero] at hex0 hld0 hfr0
  have hpc0 : ((0x0128#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32) =
    0x013c#32 := rfl
  rw [hpc0] at hex0
  let cMid : BioCoreState := ⟨0x013c#32,
    ⟨x1, x2, x3, x4, if addW.ult t0 then 1#32 else 0#32, x6, x7, s0,
    if (ai + bi).ult bi then 1#32 else 0#32, oa, ia, x12, ai, bi, addW⟩, gm, em, false, none⟩
  let shMid : BioSharedState := ⟨fs, gp, ev, fe,
    ⟨im0.writeWord (oa.extractLsb' 2 10) addW, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre1 : SLBlockPre addsubEven1Ops cMid shMid := by
    dsimp only [cMid, shMid, addsubEven1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_32_w32]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial,
      trivial⟩
  obtain ⟨hex1, hld1, hfr1, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x013c addsubEven1Ops cMid shMid addsubEven1Ops_dec hld0 rfl rfl rfl
      hpre1
  dsimp only [cMid, shMid, addsubEven1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex1 hld1 hfr1
  simp only [v4_get0, v4_set0, i64_32_w32] at hex1 hld1 hfr1
  have hpc1 : ((0x013c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) =
    0x0150#32 := rfl
  rw [hpc1] at hex1
  exact ⟨_, hex0.trans hex1, hld1, hfr0.trans hfr1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Execute `.Las_odd` half (14 insns at `0x0150`), computing limb at
`4(a1), 36(a1) → 4(a0), 36(a0)`. -/
private theorem addsub_odd_step
    {x1 x2 x3 x4 t0 x6 x7 s0 x9 oa ia x12 x13 x14 x15 gm em : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hoL : 0x0F10 ≤ (oa + 4#32).toNat) (hoH : (oa + 4#32).toNat + 36 ≤
      0x1000) (hoA : (oa + 4#32).toNat % 4 = 0)
    (hiH : (ia + 4#32).toNat + 36 ≤ 0x1000) (hiA : (ia + 4#32).toNat % 4 = 0) :
    let o1 := oa + 4#32
    let i1 := ia + 4#32
    let ai := im0.readWord (i1.extractLsb' 2 10)
    let bi := im0.readWord ((i1 + 32#32).extractLsb' 2 10)
    let addW := ai + bi + t0
    let cOut : BitVec 32 :=
      (if addW.ult t0 then 1#32 else 0#32) + (if (ai + bi).ult bi then 1#32 else 0#32)
    let subW := ai - s0 - bi
    let bOut : BitVec 32 :=
      (if (ai - s0).ult bi then 1#32 else 0#32) + (if ai.ult s0 then 1#32 else 0#32)
    let im' := (im0.writeWord (o1.extractLsb' 2 10) addW).writeWord ((o1 +
      32#32).extractLsb' 2 10) subW
    let cIn : BioCoreState := ⟨0x0150#32,
      ⟨x1, x2, x3, x4, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩, gm, em, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    let shOut : BioSharedState := ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
    ∃ cOut' : BioCoreState,
      BioExecPCs addsubOddPCs cIn shIn cOut' shOut ∧
      x25519Loaded shOut ∧ BioNonFifoFrame shIn shOut ∧
      cOut'.trapped = false ∧ cOut'.pendingWb = none ∧
      cOut'.pc = 0x0176#32 ∧ cOut'.regs.X1 = x1 ∧ cOut'.regs.X2 = x2 ∧
      cOut'.regs.X3 = x3 ∧ cOut'.regs.X4 = x4 ∧
      cOut'.regs.X5 = cOut ∧ cOut'.regs.X8 = bOut ∧
      cOut'.regs.X10 = oa ∧ cOut'.regs.X11 = ia ∧ cOut'.regs.X12 = x12 ∧
      cOut'.gpioMask = gm ∧ cOut'.eventMask = em := by
  intro o1 i1 ai bi addW cOut subW bOut im' cIn shIn shOut
  have hoa36 : oa + 36#32 = o1 + 32#32 := (bv32_add_assoc_const oa 4#32 32#32).symm
  have hia36 : ia + 36#32 = i1 + 32#32 := (bv32_add_assoc_const ia 4#32 32#32).symm
  have ho1L : 0x0F10 ≤ o1.toNat := hoL
  have ho1H : o1.toNat + 36 ≤ 0x1000 := hoH
  have ho1A : o1.toNat % 4 = 0 := hoA
  have hi1H : i1.toNat + 36 ≤ 0x1000 := hiH
  have hi1A : i1.toNat % 4 = 0 := hiA
  have ho32To : (o1 + 32#32).toNat = o1.toNat + 32 := addr_add_toNat (by omega)
  have hi32To : (i1 + 32#32).toNat = i1.toNat + 32 := addr_add_toNat (by omega)
  have hpre0 : SLBlockPre addsubOdd0Ops cIn shIn := by
    dsimp only [cIn, shIn, addsubOdd0Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [i64_4_w32, i64_36_w32, hia36]
    exact ⟨⟨by omega, hi1A⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial,
      ⟨ho1L, by omega, ho1A⟩, trivial, trivial⟩
  obtain ⟨hex0, hld0, hfr0, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0150 addsubOdd0Ops cIn shIn addsubOdd0Ops_dec hload rfl rfl rfl hpre0
  dsimp only [cIn, shIn, addsubOdd0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex0 hld0 hfr0
  simp only [v4_get0, v4_set0, i64_4_w32, i64_36_w32, hia36] at hex0 hld0 hfr0
  have hpc0 : ((0x0150#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32) =
    0x0164#32 := rfl
  rw [hpc0] at hex0
  let cMid : BioCoreState := ⟨0x0164#32,
    ⟨x1, x2, x3, x4, if addW.ult t0 then 1#32 else 0#32, x6, x7, s0,
    if (ai + bi).ult bi then 1#32 else 0#32, oa, ia, x12, ai, bi, addW⟩, gm, em, false, none⟩
  let shMid : BioSharedState := ⟨fs, gp, ev, fe,
    ⟨im0.writeWord (o1.extractLsb' 2 10) addW, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre1 : SLBlockPre addsubOdd1Ops cMid shMid := by
    dsimp only [cMid, shMid, addsubOdd1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    simp only [i64_36_w32, hoa36]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial,
      trivial⟩
  obtain ⟨hex1, hld1, hfr1, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0164 addsubOdd1Ops cMid shMid addsubOdd1Ops_dec hld0 rfl rfl rfl hpre1
  dsimp only [cMid, shMid, addsubOdd1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex1 hld1 hfr1
  simp only [v4_get0, v4_set0, i64_36_w32, hoa36] at hex1 hld1 hfr1
  have hpc1 : ((0x0164#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0176#32 := rfl
  rw [hpc1] at hex1
  exact ⟨_, hex0.trans hex1, hld1, hfr0.trans hfr1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

@[expose] public section

/-! ## Public Specification of `fe_addsub` (`0x00e4`) -/

def addsubPairLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => addsubEvenPCs ++ addsubOddPCs ++ [0x0176#32, 0x0178#32, 0x017a#32,
    0x017c#32] ++ addsubPairLoopPCs k

def feAddsubPCs : List (BitVec 32) :=
  [0x00e4#32, 0x00e6#32, 0x00e8#32, 0x00ec#32, 0x00f0#32, 0x00f4#32, 0x00f6#32, 0x00f8#32,
   0x00fa#32, 0x00fc#32, 0x0100#32, 0x0102#32, 0x0104#32, 0x0108#32, 0x010a#32, 0x010c#32,
   0x0110#32, 0x0112#32, 0x0114#32, 0x0118#32, 0x011c#32, 0x0120#32, 0x0122#32, 0x0124#32,
   0x0126#32] ++
  addsubOddPCs ++ [0x0176#32, 0x0178#32, 0x017a#32, 0x017c#32] ++
  addsubPairLoopPCs 3 ++
  [0x017e#32, 0x0180#32, 0x0184#32, 0x0188#32, 0x018c#32]

private theorem addsub_step_pres : ∀ (im : Imem) (oa_w ia_w addW subW : BitVec 32) (j : Nat),
    0x0F10 ≤ oa_w.toNat → oa_w.toNat + 36 ≤ 0x1000 → oa_w.toNat % 4 = 0 →
    ia_w.toNat + 4 * j + 32 ≤ 0x1000 → ia_w.toNat % 4 = 0 →
    ((oa_w.toNat + 4 ≤ ia_w.toNat ∧ ia_w.toNat + 4 * j ≤ oa_w.toNat + 32) ∨
      (oa_w.toNat + 36 ≤ ia_w.toNat) ∨ (ia_w.toNat + 32 + 4 * j ≤ oa_w.toNat)) →
    let im' := (im.writeWord (oa_w.extractLsb' 2 10) addW).writeWord ((oa_w +
      32#32).extractLsb' 2 10) subW
    readWords im' ia_w j = readWords im ia_w j ∧
    readWords im' (ia_w + 32#32) j = readWords im (ia_w + 32#32) j := by
  intro im oa_w ia_w addW subW j hoL' hoH' hoA' hiH' hiA' hsep
  have ho32 : (oa_w + 32#32).toNat = oa_w.toNat + 32 := addr_add_toNat (by omega)
  have hi32 : (ia_w + 32#32).toNat = ia_w.toNat + 32 := addr_add_toNat (by omega)
  have hidx0 : (oa_w.extractLsb' 2 10).toNat = oa_w.toNat / 4 := addr_wordIdx_toNat (by omega)
  have hidx1 : ((oa_w + 32#32).extractLsb' 2 10).toNat = oa_w.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32]; omega
  have hag0 : imemAgreeOutside im (im.writeWord (oa_w.extractLsb' 2 10) addW) (oa_w.toNat / 4)
    (oa_w.toNat / 4 + 1) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag1 : imemAgreeOutside (im.writeWord (oa_w.extractLsb' 2 10) addW)
      ((im.writeWord (oa_w.extractLsb' 2 10) addW).writeWord ((oa_w + 32#32).extractLsb' 2 10) subW)
      (oa_w.toNat / 4 + 8) (oa_w.toNat / 4 + 9) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  rcases hsep with ⟨hlo, hhi⟩ | hlt | hgt
  · constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiA' (Or.inl (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiA' (Or.inr (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inr (by omega))]
  · constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiA' (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiA' (Or.inr (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inr (by omega))]
  · constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiA' (Or.inl (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiA' (Or.inl (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inl (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inl (by omega))]

private theorem addsub_pair_loop {gpV tpV : BitVec 32} : ∀ (k : Nat) (oa ia cin bin : BitVec 32)
  (ck : BioCoreState) (shk : BioSharedState),
    0 < k → k ≤ 3 → x25519Loaded shk → ck.trapped = false → ck.pendingWb = none →
    ck.pc = 0x0128#32 → ck.regs.X3 = gpV → ck.regs.X4 = tpV →
    ck.regs.X5 = cin → ck.regs.X8 = bin →
    ck.regs.X10 = oa → ck.regs.X11 = ia → ck.regs.X12 = BitVec.ofNat 32 k →
    0x0F10 ≤ oa.toNat → oa.toNat + 8 * k + 32 ≤ 0x1000 → oa.toNat % 4 = 0 →
    ia.toNat + 8 * k + 32 ≤ 0x1000 → ia.toNat % 4 = 0 →
    (oa = ia ∨ oa.toNat + 8 * k + 32 ≤ ia.toNat ∨ ia.toNat + 8 * k + 32 ≤ oa.toNat) →
    ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (cout bout : BitVec 32),
      BioExecPCs (addsubPairLoopPCs k) ck shk c1 sh1 ∧
      x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x017e#32 ∧ c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
      c1.regs.X3 = gpV ∧ c1.regs.X4 = tpV ∧ c1.regs.X5 = cout ∧ c1.regs.X8 = bout ∧
      c1.regs.X10 = oa + BitVec.ofNat 32 (8 * k) ∧
      c1.gpioMask = ck.gpioMask ∧ c1.eventMask = ck.eventMask ∧
      (∀ idx : BitVec 10,
        (idx.toNat < oa.toNat / 4 ∨ oa.toNat / 4 + 2 * k ≤ idx.toNat) →
        (idx.toNat < oa.toNat / 4 + 8 ∨ oa.toNat / 4 + 8 + 2 * k ≤ idx.toNat) →
        (sh1.imems.get 0).readWord idx = (shk.imems.get 0).readWord idx) ∧
      cout.toNat ≤ 2 ∧ bout.toNat ≤ 2 ∧
      limbs32Val (readWords (sh1.imems.get 0) oa (2 * k)) + 2 ^ (64 * k) * cout.toNat =
        limbs32Val (readWords (shk.imems.get 0) ia (2 * k)) +
        limbs32Val (readWords (shk.imems.get 0) (ia + 32#32) (2 * k)) + cin.toNat ∧
      (limbs32Val (readWords (sh1.imems.get 0) (oa + 32#32) (2 * k)) : Int) -
        2 ^ (64 * k) * (bout.toNat : Int) =
        (limbs32Val (readWords (shk.imems.get 0) ia (2 * k)) : Int) -
        (limbs32Val (readWords (shk.imems.get 0) (ia + 32#32) (2 * k)) : Int) - (bin.toNat : Int) :=
          by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ h0; omega
  | succ m ih =>
    intro oa ia cin bin ck shk _ hk3 hldk hntk hnpk hpck hgpK htpK ht0K hs0K ha0K ha1K ha2K hoL hoH
      hoA hiH hiA hsep
    rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    rcases shk with ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    dsimp only at hntk hnpk hpck hgpK htpK ht0K hs0K ha0K ha1K ha2K
    subst tr'; subst pw'; subst pc'; subst y3; subst y4; subst y5; subst y8; subst y10; subst y11;
      subst y12
    -- Even limb at oa, ia
    obtain ⟨cE, hexE, hldE, hfrE, hntE, hnpE, hpcE, hraE, hspE, hgpE, htpE, ht0E, hs0E, ha0E, ha1E,
      ha2E, hgmE, hemE⟩ :=
      addsub_even_step (x1 := y1) (x2 := y2) (x3 := gpV) (x4 := tpV) (t0 := cin) (x6 := y6)
        (x7 := y7) (s0 := bin) (x9 := y9) (oa := oa) (ia := ia) (x12 := BitVec.ofNat 32 (m + 1))
        (x13 := y13) (x14 := y14) (x15 := y15) (gm := gm') (em := em')
        hldk hoL (by omega) hoA (by omega) hiA
    let ae := jm0.readWord (ia.extractLsb' 2 10)
    let be := jm0.readWord ((ia + 32#32).extractLsb' 2 10)
    let addE := ae + be + cin
    let cE_v : BitVec 32 :=
      (if addE.ult cin then 1#32 else 0#32) + (if (ae + be).ult be then 1#32 else 0#32)
    let subE := ae - bin - be
    let bE_v : BitVec 32 :=
      (if (ae - bin).ult be then 1#32 else 0#32) + (if ae.ult bin then 1#32 else 0#32)
    let imE := (jm0.writeWord (oa.extractLsb' 2 10) addE).writeWord ((oa +
      32#32).extractLsb' 2 10) subE
    have hArithE := addsub_limb_step ae be cin bin
    -- Odd limb at oa+4, ia+4
    rcases cE with ⟨pcE, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gmE,
      emE, trE, pwE⟩
    dsimp only at hntE hnpE hpcE hraE hspE hgpE htpE ht0E hs0E ha0E ha1E ha2E hgmE hemE
    subst trE; subst pwE; subst pcE; subst z1; subst z2; subst z3; subst z4; subst z5; subst z8;
      subst z10; subst z11; subst z12; subst gmE; subst emE
    have ho4To : (oa + 4#32).toNat = oa.toNat + 4 := addr_add_toNat (by omega)
    have hi4To : (ia + 4#32).toNat = ia.toNat + 4 := addr_add_toNat (by omega)
    obtain ⟨cO, hexO, hldO, hfrO, hntO, hnpO, hpcO, hraO, hspO, hgpO, htpO, ht0O, hs0O, ha0O, ha1O,
      ha2O, hgmO, hemO⟩ :=
      addsub_odd_step (x1 := y1) (x2 := y2) (x3 := gpV) (x4 := tpV) (t0 := cE_v) (x6 := z6)
        (x7 := z7) (s0 := bE_v) (x9 := z9) (oa := oa) (ia := ia) (x12 := BitVec.ofNat 32 (m + 1))
        (x13 := z13) (x14 := z14) (x15 := z15) (gm := gm') (em := em')
        hldE (by omega) (by omega) (by omega) (by omega) (by omega)
    -- Untouched reads after even write
    have hpresE :=
      addsub_step_pres jm0 oa (ia + 4#32) addE subE (2 * m +
        1) hoL (by omega) hoA (by omega) (by omega)
      (by rcases hsep with rfl | hlt | hgt
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)))
    have haoEq : imE.readWord ((ia + 4#32).extractLsb' 2 10) =
      jm0.readWord ((ia + 4#32).extractLsb' 2 10) := by
      have h := congrArg List.head? hpresE.1; simpa [readWords] using h
    have hboEq : imE.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10) =
      jm0.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10) := by
      have h := congrArg List.head? hpresE.2; simpa [readWords] using h
    let ao := jm0.readWord ((ia + 4#32).extractLsb' 2 10)
    let bo := jm0.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10)
    let addO := ao + bo + cE_v
    let cO_v : BitVec 32 :=
      (if addO.ult cE_v then 1#32 else 0#32) + (if (ao + bo).ult bo then 1#32 else 0#32)
    let subO := ao - bE_v - bo
    let bO_v : BitVec 32 :=
      (if (ao - bE_v).ult bo then 1#32 else 0#32) + (if ao.ult bE_v then 1#32 else 0#32)
    let imO := (imE.writeWord ((oa + 4#32).extractLsb' 2 10) addO).writeWord ((oa + 4#32 +
      32#32).extractLsb' 2 10) subO
    rw [haoEq, hboEq] at hexO hldO hfrO ht0O hs0O
    have hArithO := addsub_limb_step ao bo cE_v bE_v
    -- Increment + branch (0x0176..0x017c)
    rcases cO with ⟨pcO, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩, gmO,
      emO, trO, pwO⟩
    dsimp only at hntO hnpO hpcO hraO hspO hgpO htpO ht0O hs0O ha0O ha1O ha2O hgmO hemO
    subst trO; subst pwO; subst pcO; subst w1; subst w2; subst w3; subst w4; subst w5; subst w8;
      subst w10; subst w11; subst w12; subst gmO; subst emO
    let cInc : BioCoreState := ⟨0x0176#32,
      ⟨y1, y2, gpV, tpV, cO_v, w6, w7, bO_v, w9, oa, ia, BitVec.ofNat 32 (m + 1), w13, w14, w15⟩,
        gm', em', false, none⟩
    let shO : BioSharedState := ⟨fs', gp', ev', fe', ⟨imO, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    obtain ⟨hexInc, hldInc, hfrInc, _, _⟩ :=
      bioExecPCs_of_slBlock 3 0x0176 addsubIncOps cInc shO addsubIncOps_dec hldO rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial⟩
    dsimp only [cInc, shO, addsubIncOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get, List.map] at hexInc hldInc hfrInc
    simp only [i64_8_w32, i64_m1_w32] at hexInc hldInc hfrInc
    have hpcInc : ((0x0176#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x017c#32 := rfl
    have hm1' : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
      bv32_sub_one_eq_ofNat (by omega) (by omega)
    rw [hpcInc, hm1'] at hexInc
    have hexPair := ((hexE.trans hexO).trans hexInc).trans
      (bioExecPCs_branch_tgt 0x017c 1 .x12 .x0 (-84) 2 0x0128#32 0x017e#32
        (by decide) (by decide) (by decide) hldInc rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexPair
    -- Frame & readbacks of the 4 written words in imO
    have ho32To : (oa + 32#32).toNat = oa.toNat + 32 := addr_add_toNat (by omega)
    have ho36To : (oa + 4#32 + 32#32).toNat = oa.toNat + 36 := by
      have := addr_add_toNat (a := oa + 4#32) (k := 32) (by omega); omega
    let idx0 := oa.extractLsb' 2 10
    let idx1 := (oa + 4#32).extractLsb' 2 10
    let idx8 := (oa + 32#32).extractLsb' 2 10
    let idx9 := (oa + 4#32 + 32#32).extractLsb' 2 10
    have hi0N : idx0.toNat = oa.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hi1N : idx1.toNat = oa.toNat / 4 + 1 := by rw [addr_wordIdx_toNat (by omega), ho4To]; omega
    have hi8N : idx8.toNat = oa.toNat / 4 + 8 := by
      rw [addr_wordIdx_toNat (by omega), ho32To]
      omega
    have hi9N : idx9.toNat = oa.toNat / 4 + 9 := by
      rw [addr_wordIdx_toNat (by omega), ho36To]
      omega
    have hne01 : idx0 ≠ idx1 := fun h => by have := congrArg BitVec.toNat h; omega
    have hne08 : idx0 ≠ idx8 := fun h => by have := congrArg BitVec.toNat h; omega
    have hne09 : idx0 ≠ idx9 := fun h => by have := congrArg BitVec.toNat h; omega
    have hne18 : idx1 ≠ idx8 := fun h => by have := congrArg BitVec.toNat h; omega
    have hne19 : idx1 ≠ idx9 := fun h => by have := congrArg BitVec.toNat h; omega
    have hne89 : idx8 ≠ idx9 := fun h => by have := congrArg BitVec.toNat h; omega
    have hfrPair : ∀ idx : BitVec 10, idx ≠ idx0 → idx ≠ idx1 → idx ≠ idx8 → idx ≠ idx9 →
        imO.readWord idx = jm0.readWord idx := fun idx h0 h1 h8 h9 => by
      rw [WordMem.readWord_writeWord_ne _ h9.symm, WordMem.readWord_writeWord_ne _ h1.symm,
        WordMem.readWord_writeWord_ne _ h8.symm, WordMem.readWord_writeWord_ne _ h0.symm]
    have hrd0 : imO.readWord idx0 = addE := by
      rw [WordMem.readWord_writeWord_ne _ hne09.symm, WordMem.readWord_writeWord_ne _ hne01.symm,
        WordMem.readWord_writeWord_ne _ hne08.symm, WordMem.readWord_writeWord_same]
    have hrd1 : imO.readWord idx1 = addO := by
      rw [WordMem.readWord_writeWord_ne _ hne19.symm, WordMem.readWord_writeWord_same]
    have hrd8 : imO.readWord idx8 = subE := by
      rw [WordMem.readWord_writeWord_ne _ hne89.symm, WordMem.readWord_writeWord_ne _ hne18,
        WordMem.readWord_writeWord_same]
    have hrd9 : imO.readWord idx9 = subO := WordMem.readWord_writeWord_same _ _ _
    have hfrShO : BioFullFrame ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩ shO :=
      ⟨rfl, (hfrE.trans hfrO).trans hfrInc⟩
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexPair
      rw [show ((addsubEvenPCs ++ addsubOddPCs) ++ [0x0176#32, 0x0178#32,
        0x017a#32]) ++ [0x017c#32] =
        addsubPairLoopPCs 1 from rfl] at hexPair
      have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
      have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
      exact ⟨_, shO, cO_v, bO_v, hexPair, hldInc, hfrShO, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl,
        rfl, rfl, rfl,
        fun idx h1 h2 => hfrPair idx (fun h => by subst h; omega) (fun h => by subst h; omega)
          (fun h => by subst h; omega) (fun h => by subst h; omega),
        hArithO.1, hArithO.2.1,
        by change limbs32Val (readWords imO oa 2) + 2 ^ 64 * cO_v.toNat =
             limbs32Val (readWords jm0 ia 2) + limbs32Val (readWords jm0 (ia + 32#32) 2) + cin.toNat
           simp only [readWords, limbs32Val, hia32p4, Nat.mul_zero, Nat.add_zero]
           rw [show imO.readWord (oa.extractLsb' 2 10) = addE from hrd0,
             show imO.readWord ((oa + 4#32).extractLsb' 2 10) = addO from hrd1]
           have hE : addE.toNat + 2 ^ 32 * cE_v.toNat = ae.toNat + be.toNat + cin.toNat :=
             hArithE.2.2.1
           have hO : addO.toNat + 2 ^ 32 * cO_v.toNat = ao.toNat + bo.toNat + cE_v.toNat :=
             hArithO.2.2.1
           dsimp only [ae, be, ao, bo] at hE hO; omega,
        by change (limbs32Val (readWords imO (oa + 32#32) 2) : Int) - 2 ^ 64 * (bO_v.toNat : Int) =
             (limbs32Val (readWords jm0 ia 2) : Int) -
               (limbs32Val (readWords jm0 (ia + 32#32) 2) : Int) - (bin.toNat : Int)
           simp only [readWords, limbs32Val, hoa32p4, hia32p4, Nat.mul_zero, Nat.add_zero]
           rw [show imO.readWord ((oa + 32#32).extractLsb' 2 10) = subE from hrd8,
             show imO.readWord ((oa + 4#32 + 32#32).extractLsb' 2 10) = subO from hrd9]
           have hE : (subE.toNat : Int) - 2 ^ 32 * (bE_v.toNat : Int) =
             (ae.toNat : Int) - (be.toNat : Int) - (bin.toNat : Int) := hArithE.2.2.2
           have hO : (subO.toNat : Int) - 2 ^ 32 * (bO_v.toNat : Int) =
             (ao.toNat : Int) - (bo.toNat : Int) - (bE_v.toNat : Int) := hArithO.2.2.2
           dsimp only [ae, be, ao, bo] at hE hO
           simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; omega⟩
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hexPair
      have ho8To : (oa + 8#32).toNat = oa.toNat + 8 := addr_add_toNat (by omega)
      have hi8To : (ia + 8#32).toNat = ia.toNat + 8 := addr_add_toNat (by omega)
      have hi32To : (ia + 32#32).toNat = ia.toNat + 32 := addr_add_toNat (by omega)
      let cNext : BioCoreState := ⟨0x0128#32,
        ⟨y1, y2, gpV, tpV, cO_v, w6, w7, bO_v, w9, oa + 8#32, ia + 8#32, BitVec.ofNat 32 (m' + 1),
          w13, w14, w15⟩, gm', em', false, none⟩
      obtain ⟨cR, shR, coutR, boutR, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgpR, htpR,
        ht0R, hs0R, ha0R, hgmR, hemR, hagR, hcoR, hboR, haddR, hsubR⟩ :=
        ih (oa + 8#32) (ia + 8#32) cO_v bO_v cNext shO (by omega) (by omega) hldInc
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
            (by omega)
          (by rcases hsep with rfl | hlt | hgt
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega)))
      -- Preserve tail reads of ia+8, ia+40 across writing oa, oa+4, oa+32, oa+36
      have hpresO :=
        addsub_step_pres imE (oa + 4#32) (ia + 8#32) addO subO (2 *
          (m' + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rcases hsep with rfl | hlt | hgt
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega)))
      have hpresE2 :=
        addsub_step_pres jm0 oa (ia + 8#32) addE subE (2 *
          (m' + 1)) hoL (by omega) hoA (by omega) (by omega)
        (by rcases hsep with rfl | hlt | hgt
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega)))
      have hia8_a : readWords imO (ia + 8#32) (2 * (m' + 1)) =
        readWords jm0 (ia + 8#32) (2 * (m' + 1)) :=
        hpresO.1.trans hpresE2.1
      have hia8_b : readWords imO (ia + 8#32 + 32#32) (2 * (m' + 1)) =
        readWords jm0 (ia + 8#32 + 32#32) (2 * (m' + 1)) :=
        hpresO.2.trans hpresE2.2
      have hagR' : ∀ idx : BitVec 10,
          (idx.toNat < oa.toNat / 4 + 2 ∨ oa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
          (idx.toNat < oa.toNat / 4 + 10 ∨ oa.toNat / 4 + 8 + 2 * (m' + 2) ≤ idx.toNat) →
          (shR.imems.get 0).readWord idx = imO.readWord idx := fun idx h1 h2 =>
        hagR idx (by omega) (by omega)
      have ha0Eq : oa + 8#32 + BitVec.ofNat 32 (8 * (m' + 1)) =
        oa + BitVec.ofNat 32 (8 * (m' + 2)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      have hexAll := hexPair.trans hexR
      have hpcPair : ((((addsubEvenPCs ++ addsubOddPCs) ++ [0x0176#32, 0x0178#32,
        0x017a#32]) ++ [0x017c#32]) ++
          addsubPairLoopPCs (m' + 1)) = addsubPairLoopPCs (m' + 2) := by
        change ((((addsubEvenPCs ++ addsubOddPCs) ++ [0x0176#32, 0x0178#32,
          0x017a#32]) ++ [0x017c#32]) ++
          addsubPairLoopPCs (m' + 1)) =
          addsubEvenPCs ++ addsubOddPCs ++ [0x0176#32, 0x0178#32, 0x017a#32, 0x017c#32] ++
          addsubPairLoopPCs (m' + 1)
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hpcPair] at hexAll
      refine ⟨cR, shR, coutR, boutR, hexAll, hldR, hfrShO.trans hfrR, hntR, hnpR, hpcR,
        hraR, hspR, hgpR, htpR, ht0R, hs0R, ha0R.trans ha0Eq, hgmR, hemR, ?_, hcoR, hboR, ?_, ?_⟩
      · intro idx h1 h2
        rw [hagR' idx (by omega) (by omega)]
        exact hfrPair idx (fun h => by subst h; omega) (fun h => by subst h; omega)
          (fun h => by subst h; omega) (fun h => by subst h; omega)
      · have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
        have hia32p8 : ia + 32#32 + 8#32 = ia + 8#32 + 32#32 := bv32_add_comm_const ia 32#32 8#32
        have hspO := readWords_append (shR.imems.get 0) oa 2 (2 * (m' + 1)) (by omega)
        have hspIa := readWords_append jm0 ia 2 (2 * (m' + 1)) (by omega)
        have hspIb := readWords_append jm0 (ia + 32#32) 2 (2 * (m' + 1)) (by omega)
        change limbs32Val (readWords (shR.imems.get 0) oa (2 * (m' + 2))) + 2 ^ (64 * (m' + 2)) *
          coutR.toNat =
          limbs32Val (readWords jm0 ia (2 * (m' + 2))) +
          limbs32Val (readWords jm0 (ia + 32#32) (2 * (m' + 2))) + cin.toNat
        rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega, hspO, hspIa, hspIb,
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, hia32p8,
          limbs32Val_append, limbs32Val_append, limbs32Val_append,
          readWords_length, readWords_length, readWords_length]
        have haddR' : limbs32Val (readWords (shR.imems.get 0) (oa + 8#32) (2 * (m' + 1))) +
            2 ^ (64 * (m' + 1)) * coutR.toNat =
            limbs32Val (readWords jm0 (ia + 8#32) (2 * (m' + 1))) +
            limbs32Val (readWords jm0 (ia + 8#32 + 32#32) (2 * (m' + 1))) + cO_v.toNat := by
          simpa only [shO, v4_get0, hia8_a, hia8_b] using haddR
        rw [show 64 * (m' + 2) = 64 + 64 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
          Nat.add_assoc, ← Nat.mul_add, haddR']
        simp only [readWords, limbs32Val, hia32p4, Nat.mul_zero, Nat.add_zero]
        rw [hagR' idx0 (by omega) (by omega), hagR' idx1 (by omega) (by omega), hrd0, hrd1]
        have hE : addE.toNat + 2 ^ 32 * cE_v.toNat = ae.toNat + be.toNat + cin.toNat :=
          hArithE.2.2.1
        have hO : addO.toNat + 2 ^ 32 * cO_v.toNat = ao.toNat + bo.toNat + cE_v.toNat :=
          hArithO.2.2.1
        dsimp only [ae, be, ao, bo] at hE hO; omega
      · have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
        have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
        have hoa32p8 : oa + 32#32 + 8#32 = oa + 8#32 + 32#32 := bv32_add_comm_const oa 32#32 8#32
        have hia32p8 : ia + 32#32 + 8#32 = ia + 8#32 + 32#32 := bv32_add_comm_const ia 32#32 8#32
        have hspO := readWords_append (shR.imems.get 0) (oa + 32#32) 2 (2 * (m' + 1)) (by omega)
        have hspIa := readWords_append jm0 ia 2 (2 * (m' + 1)) (by omega)
        have hspIb := readWords_append jm0 (ia + 32#32) 2 (2 * (m' + 1)) (by omega)
        change (limbs32Val (readWords (shR.imems.get 0) (oa + 32#32) (2 * (m' + 2))) : Int) -
            2 ^ (64 * (m' + 2)) * (boutR.toNat : Int) =
          (limbs32Val (readWords jm0 ia (2 * (m' + 2))) : Int) -
          (limbs32Val (readWords jm0 (ia + 32#32) (2 * (m' + 2))) : Int) - (bin.toNat : Int)
        rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega, hspO, hspIa, hspIb,
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, hoa32p8, hia32p8,
          limbs32Val_append, limbs32Val_append, limbs32Val_append,
          readWords_length, readWords_length, readWords_length]
        have hsubR' : (limbs32Val (readWords (shR.imems.get 0) (oa + 8#32 + 32#32) (2 *
          (m' + 1))) : Int) -
            2 ^ (64 * (m' + 1)) * (boutR.toNat : Int) =
            (limbs32Val (readWords jm0 (ia + 8#32) (2 * (m' + 1))) : Int) -
            (limbs32Val (readWords jm0 (ia + 8#32 + 32#32) (2 * (m' + 1))) : Int) -
              (bO_v.toNat : Int) := by
          simpa only [shO, v4_get0, hia8_a, hia8_b] using hsubR
        have hpow : (2 ^ (64 * (m' + 2)) : Int) = 2 ^ 64 * 2 ^ (64 * (m' + 1)) := by
          rw [show 64 * (m' + 2) = 64 + 64 * (m' + 1) by omega, Int.pow_add]
        simp only [readWords, limbs32Val, hoa32p4, hia32p4, Nat.mul_zero, Nat.add_zero]
        rw [hagR' idx8 (by omega) (by omega), hagR' idx9 (by omega) (by omega), hrd8, hrd9]
        have hE : (subE.toNat : Int) - 2 ^ 32 * (bE_v.toNat : Int) =
          (ae.toNat : Int) - (be.toNat : Int) - (bin.toNat : Int) := hArithE.2.2.2
        have hO : (subO.toNat : Int) - 2 ^ 32 * (bO_v.toNat : Int) =
          (ao.toNat : Int) - (bo.toNat : Int) - (bE_v.toNat : Int) := hArithO.2.2.2
        dsimp only [ae, be, ao, bo] at hE hO
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        rw [hpow]
        have hlin : (2 ^ 64 : Int) *
          (limbs32Val (readWords (shR.imems.get 0) (oa + 8#32 + 32#32) (2 * (m' + 1))) : Int) -
            (2 ^ 64 * 2 ^ (64 * (m' + 1)) : Int) * (boutR.toNat : Int) =
            2 ^ 64 * (limbs32Val (readWords jm0 (ia + 8#32) (2 * (m' + 1))) : Int) -
            2 ^ 64 * (limbs32Val (readWords jm0 (ia + 8#32 + 32#32) (2 * (m' + 1))) : Int) -
            2 ^ 64 * (bO_v.toNat : Int) := by
          have := congrArg (2 ^ 64 * ·) hsubR'
          rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc] at this
          exact this
        omega

theorem fe_addsub_spec {c : BioCoreState} {sh : BioSharedState} {out inp : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x00e4#32) (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = inp)
    (hoLo : 0x0F10 ≤ out.toNat) (hoHi : out.toNat + 64 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hiHi : inp.toNat + 64 ≤ 0x1000) (hiAl : inp.toNat % 4 = 0)
    (hrel : out = inp ∨ out.toNat + 64 ≤ inp.toNat ∨ inp.toNat + 64 ≤ out.toNat) :
    ∃ c' sh',
      BioExecPCs feAddsubPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 16) ∧
      let A := limbs32Val (readWords (sh.imems.get 0) inp 8)
      let B := limbs32Val (readWords (sh.imems.get 0) (inp + 32#32) 8)
      let S := limbs32Val (readWords (sh'.imems.get 0) out 8)
      let D := limbs32Val (readWords (sh'.imems.get 0) (out + 32#32) 8)
      S % p25519 = (A + B) % p25519 ∧
      ((D : Int) - ((A : Int) - (B : Int))) % p25519 = 0 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc ha0 ha1
  subst tr; subst pw; subst pc0; subst x10; subst x11
  let cIn : BioCoreState := ⟨0x00e4#32,
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, out, inp, x12, x13, x14, x15⟩, gm, em, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  -- Prologue (3 × 8 insns + j .Las_odd)
  have hi28 : (inp + 28#32).toNat = inp.toNat + 28 := addr_add_toNat (by omega)
  have hi60 : (inp + 60#32).toNat = inp.toNat + 60 := addr_add_toNat (by omega)
  have hpreP0 : SLBlockPre addsubP0Ops cIn shIn := by
    dsimp only [cIn, shIn, addsubP0Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_28_w32, i64_60_w32]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  obtain ⟨hexP0, hldP0, hfrP0, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x00e4 addsubP0Ops cIn shIn addsubP0Ops_dec hload rfl rfl rfl hpreP0
  dsimp only [cIn, shIn, addsubP0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP0 hldP0 hfrP0
  simp only [v4_get0, i64_28_w32, i64_60_w32, i64_1_nat, i64_31_nat] at hexP0 hldP0 hfrP0
  have hpcP0 : ((0x00e4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x00fa#32 := rfl
  rw [hpcP0] at hexP0
  let a7 := im0.readWord ((inp + 28#32).extractLsb' 2 10)
  let b7 := im0.readWord ((inp + 60#32).extractLsb' 2 10)
  let s7 := a7 + b7
  let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
  let topAdd := (c7 <<< 1) + s7.ushiftRight 31
  let gpV := (s7 <<< 1).ushiftRight 1
  let t0Init := topAdd * 19#32
  let br7 : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
  let d7 := a7 - b7
  let kSub := (br7 <<< 1) - d7.ushiftRight 31 + 1#32
  let s0Init := kSub * 19#32
  let tpV := 0x80000000#32 ||| d7
  let cP1 : BioCoreState := ⟨0x00fa#32,
    ⟨x1, x2, x3, x4, topAdd, x6, x7, x8, s7.ushiftRight 31, out, inp, x12, a7, b7, s7 <<< 1⟩, gm,
      em, false, none⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x00fa addsubP1Ops cP1 shIn addsubP1Ops_dec hldP0 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cP1, shIn, addsubP1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP1 hldP1 hfrP1
  simp only [i64_19_w32, i64_1_nat, i64_31_nat, BitVec.zero_add] at hexP1 hldP1 hfrP1
  have hpcP1 : ((0x00fa#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) =
    0x0110#32 := rfl
  rw [hpcP1] at hexP1
  let cP2 : BioCoreState := ⟨0x0110#32,
    ⟨x1, x2, gpV, x4, t0Init, 19#32, x7, br7 <<< 1, d7.ushiftRight 31, out, inp, x12, d7, b7, gpV⟩,
      gm, em, false, none⟩
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0110 addsubP2Ops cP2 shIn addsubP2Ops_dec hldP1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cP2, shIn, addsubP2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP2 hldP2 hfrP2
  simp only [i64_1_w32, i64_4_w32, i64_m4_w32, i64_lui80000, BitVec.zero_add] at hexP2 hldP2 hfrP2
  have hpcP2 : ((0x0110#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0126#32 := rfl
  rw [hpcP2] at hexP2
  have hexProl := ((hexP0.trans hexP1).trans hexP2).trans
    (bioExecPCs_jal_tgt 0x0126 .x0 42 2 0x0128#32 0x0150#32 (by decide) (by decide) (by decide)
      hldP2 rfl rfl rfl)
  dsimp only [setSReg] at hexProl
  -- Helper: write at oa, oa+32 preserves untouched words (works both for out = inp and disjoint!)
  -- Step 0 (limb 0 via .Las_odd at 0x0150 with oa = out - 4, ia = inp - 4, a2 = 4)
  have houtM4 : out + 0xfffffffc#32 + 4#32 = out := bv32_m4_p4 out
  have hinpM4 : inp + 0xfffffffc#32 + 4#32 = inp := bv32_m4_p4 inp
  have houtP4 : out + 0xfffffffc#32 + 8#32 = out + 4#32 := bv32_m4_p8 out
  have hinpP4 : inp + 0xfffffffc#32 + 8#32 = inp + 4#32 := bv32_m4_p8 inp
  obtain ⟨cOdd0, hexOdd0, hldOdd0, hfrOdd0, hntO0, hnpO0, hpcO0, hraO0, hspO0, hgpO0, htpO0, ht0O0,
    hs0O0, ha0O0, ha1O0, ha2O0, hgmO0, hemO0⟩ :=
    addsub_odd_step (x1 := x1) (x2 := x2) (x3 := gpV) (x4 := tpV) (t0 := t0Init) (x6 := 19#32)
      (x7 := x7) (s0 := s0Init) (x9 := d7.ushiftRight 31)
      (oa := out + 0xfffffffc#32) (ia := inp + 0xfffffffc#32) (x12 := 4#32)
      (x13 := d7) (x14 := b7) (x15 := gpV) (gm := gm) (em := em)
      hldP2 (by rw [houtM4]; exact hoLo) (by rw [houtM4]; omega) (by rw [houtM4]; exact hoAl)
      (by rw [hinpM4]; omega) (by rw [hinpM4]; exact hiAl)
  simp only [houtM4, hinpM4] at hexOdd0 hldOdd0 hfrOdd0 ht0O0 hs0O0
  -- Increment after limb 0 (0x0176, 3 insns + bnez 0x017c -> 0x0128)
  rcases cOdd0 with ⟨pcO0, ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩, gmO0,
    emO0, trO0, pwO0⟩
  dsimp only at hntO0 hnpO0 hpcO0 hraO0 hspO0 hgpO0 htpO0 ht0O0 hs0O0 ha0O0 ha1O0 ha2O0 hgmO0 hemO0
  subst trO0; subst pwO0; subst pcO0; subst u1; subst u2; subst u3; subst u4; subst u10; subst u11;
    subst u12; subst gmO0; subst emO0
  let a0W := im0.readWord (inp.extractLsb' 2 10)
  let b0W := im0.readWord ((inp + 32#32).extractLsb' 2 10)
  let add0W := a0W + b0W + t0Init
  let sub0W := a0W - s0Init - b0W
  let imL0 := (im0.writeWord (out.extractLsb' 2 10) add0W).writeWord ((out +
    32#32).extractLsb' 2 10) sub0W
  let cInc0 : BioCoreState := ⟨0x0176#32,
    ⟨x1, x2, gpV, tpV, u5, u6, u7, u8, u9, out + 0xfffffffc#32, inp + 0xfffffffc#32, 4#32, u13, u14,
      u15⟩, gm, em, false, none⟩
  let shL0 : BioSharedState := ⟨fs, gp, ev, fe, ⟨imL0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexInc0, hldInc0, hfrInc0, _, _⟩ :=
    bioExecPCs_of_slBlock 3 0x0176 addsubIncOps cInc0 shL0 addsubIncOps_dec hldOdd0 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial⟩
  dsimp only [cInc0, shL0, addsubIncOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexInc0 hldInc0 hfrInc0
  simp only [i64_8_w32, i64_m1_w32, houtP4, hinpP4] at hexInc0 hldInc0 hfrInc0
  have hpcInc0 : ((0x0176#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x017c#32 := rfl
  have h4m1 : (4#32 : BitVec 32) + 0xffffffff#32 = 3#32 := rfl
  rw [hpcInc0, h4m1] at hexInc0
  have hexBr0 := hexInc0.trans (bioExecPCs_branch_tgt 0x017c 1 .x12 .x0 (-84) 2 0x0128#32 0x017e#32
    (by decide) (by decide) (by decide) hldInc0 rfl rfl rfl)
  dsimp only [getSReg, BioRegs.get] at hexBr0
  simp only [show (3#32 != 0#32) = true from rfl, ↓reduceIte] at hexBr0
  -- Pair loop: k pairs (2*k limbs) starting at 0x0128 with a2 = k
  -- Invoke addsub_pair_loop for k = 3 (limbs 1..6)
  have ho4To : (out + 4#32).toNat = out.toNat + 4 := addr_add_toNat (by omega)
  have hi4To : (inp + 4#32).toNat = inp.toNat + 4 := addr_add_toNat (by omega)
  let cLoopIn : BioCoreState := ⟨0x0128#32,
    ⟨x1, x2, gpV, tpV, u5, u6, u7, u8, u9, out + 4#32, inp + 4#32, 3#32, u13, u14, u15⟩, gm, em,
      false, none⟩
  obtain ⟨c1, sh1, cout7, bout7, hexLoop, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgp1, htp1,
    ht01, hs01, ha01, hgm1, hem1, hag1, hco7, hbo7, hadd6, hsub6⟩ :=
    addsub_pair_loop 3 (out + 4#32) (inp + 4#32) u5 u8 cLoopIn shL0 (by decide) (by decide) hldInc0
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases hrel with rfl | hlt | hgt
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)))
  -- Epilogue (0x017e, 4 insns + ret 0x018c)
  rcases c1 with ⟨pc1, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩, gm1, em1,
    tr1, pw1⟩
  rcases sh1 with ⟨fs1, gp1, ev1, fe1, ⟨im10, im11, im12, im13⟩, emem1, flt1, irq1⟩
  dsimp only [cLoopIn] at hnt1 hnp1 hpc1 hra1 hsp1 hgp1 htp1 ht01 hs01 ha01 hgm1 hem1
  subst tr1; subst pw1; subst pc1; subst v1; subst v2; subst v3; subst v4; subst v5; subst v8; subst
    v10; subst gm1; subst em1
  have ho28Eq : out + 4#32 + BitVec.ofNat 32 (8 * 3) = out + 28#32 := bv32_p4_p24 out
  have ho60Eq : out + 28#32 + 32#32 = out + 60#32 := bv32_p28_p32 out
  have ho28To : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
  have ho60To : (out + 60#32).toNat = out.toNat + 60 := addr_add_toNat (by omega)
  rw [ho28Eq] at hexLoop
  let cEpi : BioCoreState := ⟨0x017e#32,
    ⟨x1, x2, gpV, tpV, cout7, v6, v7, bout7, v9, out + 28#32, v11, v12, v13, v14, v15⟩, gm, em,
      false, none⟩
  let shEpi : BioSharedState := ⟨fs1, gp1, ev1, fe1, ⟨im10, im11, im12, im13⟩, emem1, flt1, irq1⟩
  have hpreEpi : SLBlockPre addsubEpiOps cEpi shEpi := by
    dsimp only [cEpi, shEpi, addsubEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_0_w32, i64_32_w32, BitVec.add_zero, ho60Eq]
    exact ⟨trivial, ⟨by omega, by omega, by omega⟩, trivial, ⟨by omega, by omega, by omega⟩,
      trivial⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 4 0x017e addsubEpiOps cEpi shEpi addsubEpiOps_dec hld1 rfl rfl rfl hpreEpi
  dsimp only [cEpi, shEpi, addsubEpiOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero,
    ho60Eq] at hexEpi hldEpi hfrEpi
  have hpcEpi : ((0x017e#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32) = 0x018c#32 := rfl
  rw [hpcEpi] at hexEpi
  have hpcAll := (((hexProl.trans hexOdd0).trans hexBr0).trans hexLoop).trans
    (hexEpi.trans (bioExecPCs_ret_at 0x018c (by decide) hldEpi rfl rfl rfl))
  have hpcEq : (((((([0x00e4#32, 0x00e6#32, 0x00e8#32, 0x00ec#32, 0x00f0#32, 0x00f4#32, 0x00f6#32,
    0x00f8#32] ++
      [0x00fa#32, 0x00fc#32, 0x0100#32, 0x0102#32, 0x0104#32, 0x0108#32, 0x010a#32, 0x010c#32]) ++
      [0x0110#32, 0x0112#32, 0x0114#32, 0x0118#32, 0x011c#32, 0x0120#32, 0x0122#32,
        0x0124#32]) ++ [0x0126#32]) ++
      addsubOddPCs) ++ ([0x0176#32, 0x0178#32,
        0x017a#32] ++ [0x017c#32])) ++ addsubPairLoopPCs 3) ++
      ([0x017e#32, 0x0180#32, 0x0184#32, 0x0188#32] ++ [0x018c#32]) = feAddsubPCs := rfl
  rw [hpcEq] at hpcAll
  -- Assemble memory frame & arithmetic!
  let imFinal := (im10.writeWord ((out + 28#32).extractLsb' 2 10) (gpV + cout7)).writeWord
    ((out + 60#32).extractLsb' 2 10) (tpV - bout7)
  have hfrAll : BioFullFrame shIn ⟨fs1, gp1, ev1, fe1, ⟨imFinal, im11, im12, im13⟩, emem1, flt1,
    irq1⟩ :=
    BioFullFrame.trans
      (BioFullFrame.trans (⟨rfl,
        (((hfrP0.trans hfrP1).trans hfrP2).trans hfrOdd0).trans hfrInc0⟩ : BioFullFrame shIn shL0)
          hfr1)
      ⟨rfl, hfrEpi⟩
  have ho32To : (out + 32#32).toNat = out.toNat + 32 := addr_add_toNat (by omega)
  have hi0N : (out.extractLsb' 2 10).toNat = out.toNat / 4 := addr_wordIdx_toNat (by omega)
  have hi8N : ((out + 32#32).extractLsb' 2 10).toNat = out.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32To]; omega
  have hi7N : ((out + 28#32).extractLsb' 2 10).toNat = out.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), ho28To]; omega
  have hi15N : ((out + 60#32).extractLsb' 2 10).toNat = out.toNat / 4 + 15 := by
    rw [addr_wordIdx_toNat (by omega), ho60To]; omega
  have hagL0 : imemAgreeOutside im0 imL0 (out.toNat / 4) (out.toNat / 4 + 16) :=
    (imemAgreeOutside_writeWord (by omega) (by omega) _).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hagEpi : imemAgreeOutside im10 imFinal (out.toNat / 4) (out.toNat / 4 + 16) :=
    (imemAgreeOutside_writeWord (by omega) (by omega) _).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hag1Full : imemAgreeOutside imL0 im10 (out.toNat / 4) (out.toNat / 4 + 16) := fun idx h =>
    hag1 idx (by omega) (by omega)
  refine ⟨_, _, hpcAll, hldEpi, hfrAll, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (hagL0.trans hag1Full).trans hagEpi, ?_⟩
  -- Arithmetic proof!
  have hprefA := addsub_prefold_add a7 b7
  have hprefS := addsub_prefold_sub a7 b7
  have hlimb0 := addsub_limb_step a0W b0W t0Init s0Init
  have hpres0 :=
    addsub_step_pres im0 out (inp + 4#32) add0W sub0W 6 hoLo (by omega) hoAl (by omega) (by omega)
    (by rcases hrel with rfl | hlt | hgt
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega)))
  have hadd6' : limbs32Val (readWords im10 (out + 4#32) 6) + 2 ^ 192 * cout7.toNat =
      limbs32Val (readWords im0 (inp + 4#32) 6) +
        limbs32Val (readWords im0 (inp + 4#32 + 32#32) 6) + u5.toNat := by
    change limbs32Val (readWords im10 (out + 4#32) 6) + 2 ^ 192 * cout7.toNat =
      limbs32Val (readWords imL0 (inp + 4#32) 6) +
        limbs32Val (readWords imL0 (inp + 4#32 + 32#32) 6) + u5.toNat at hadd6
    rw [hpres0.1, hpres0.2] at hadd6; exact hadd6
  have hsub6' : (limbs32Val (readWords im10 (out + 4#32 + 32#32) 6) : Int) - 2 ^ 192 *
    (bout7.toNat : Int) =
      (limbs32Val (readWords im0 (inp + 4#32) 6) : Int) -
      (limbs32Val (readWords im0 (inp + 4#32 + 32#32) 6) : Int) - (u8.toNat : Int) := by
    change (limbs32Val (readWords im10 (out + 4#32 + 32#32) 6) : Int) - 2 ^ 192 *
      (bout7.toNat : Int) =
      (limbs32Val (readWords imL0 (inp + 4#32) 6) : Int) -
      (limbs32Val (readWords imL0 (inp + 4#32 + 32#32) 6) : Int) - (u8.toNat : Int) at hsub6
    rw [hpres0.1, hpres0.2] at hsub6; exact hsub6
  have hne715 : (out + 28#32).extractLsb' 2 10 ≠ (out + 60#32).extractLsb' 2 10 :=
    fun h => by have := congrArg BitVec.toNat h; omega
  have hne08 : out.extractLsb' 2 10 ≠ (out + 32#32).extractLsb' 2 10 :=
    fun h => by have := congrArg BitVec.toNat h; omega
  -- Readbacks for out[0..7] and out[8..15] in imFinal
  have hagEpiA : imemAgreeOutside im10 imFinal (out.toNat / 4 + 7) (out.toNat / 4 + 16) :=
    (imemAgreeOutside_writeWord (by omega) (by omega) _).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hmidA : readWords imFinal (out + 4#32) 6 = readWords im10 (out + 4#32) 6 :=
    readWords_eq_of_agreeOutside hagEpiA (by omega) (by omega) (Or.inl (by omega))
  have hag1' : ∀ idx : BitVec 10,
      (idx.toNat < out.toNat / 4 + 1 ∨ out.toNat / 4 + 7 ≤ idx.toNat) →
      (idx.toNat < out.toNat / 4 + 9 ∨ out.toNat / 4 + 15 ≤ idx.toNat) →
      im10.readWord idx = imL0.readWord idx := fun idx h1 h2 =>
    hag1 idx (by omega) (by omega)
  have h0A : imFinal.readWord (out.extractLsb' 2 10) = add0W := by
    rw [hagEpiA _ (Or.inl (by omega)), hag1' _ (by omega) (by omega),
      WordMem.readWord_writeWord_ne _ hne08.symm, WordMem.readWord_writeWord_same]
  have h7A : imFinal.readWord ((out + 28#32).extractLsb' 2 10) = gpV + cout7 := by
    rw [WordMem.readWord_writeWord_ne _ hne715.symm, WordMem.readWord_writeWord_same]
  have hmidB : readWords imFinal (out + 4#32 + 32#32) 6 = readWords im10 (out + 4#32 + 32#32) 6 :=
    by
    have hagE0 : imemAgreeOutside im10 (im10.writeWord ((out + 28#32).extractLsb' 2 10) (gpV +
      cout7))
        (out.toNat / 4 + 7) (out.toNat / 4 + 8) :=
          imemAgreeOutside_writeWord (by omega) (by omega) _
    have hagE1 : imemAgreeOutside (im10.writeWord ((out + 28#32).extractLsb' 2 10) (gpV + cout7))
        imFinal (out.toNat / 4 + 15) (out.toNat / 4 + 16) :=
          imemAgreeOutside_writeWord (by omega) (by omega) _
    have hTo : (out + 4#32 + 32#32).toNat = out.toNat + 36 := by
      have := addr_add_toNat (a := out + 4#32) (k := 32) (by omega); omega
    rw [readWords_eq_of_agreeOutside hagE1 (by omega) (by omega) (Or.inl (by omega)),
        readWords_eq_of_agreeOutside hagE0 (by omega) (by omega) (Or.inr (by omega))]
  have h0B : imFinal.readWord ((out + 32#32).extractLsb' 2 10) = sub0W := by
    have hne87 : (out + 32#32).extractLsb' 2 10 ≠ (out + 28#32).extractLsb' 2 10 :=
      fun h => by have := congrArg BitVec.toNat h; omega
    have hne815 : (out + 32#32).extractLsb' 2 10 ≠ (out + 60#32).extractLsb' 2 10 :=
      fun h => by have := congrArg BitVec.toNat h; omega
    rw [WordMem.readWord_writeWord_ne _ hne815.symm, WordMem.readWord_writeWord_ne _ hne87.symm,
      hag1' _ (by omega) (by omega), WordMem.readWord_writeWord_same]
  have h7B : imFinal.readWord ((out + 60#32).extractLsb' 2 10) = tpV - bout7 :=
    WordMem.readWord_writeWord_same _ _ _
  -- Decompose 8-word limbs as word0 + 2^32 * words[1..6] + 2^224 * word7
  have hdecomp8 : ∀ (im : Imem) (b : BitVec 32), b.toNat + 32 ≤ 0x1000 →
      limbs32Val (readWords im b 8) =
        (im.readWord (b.extractLsb' 2 10)).toNat +
        2 ^ 32 * limbs32Val (readWords im (b + 4#32) 6) +
        2 ^ 224 * (im.readWord ((b + 28#32).extractLsb' 2 10)).toNat := by
    intro im b hb
    have h1 : readWords im b 8 = readWords im b 7 ++ readWords im (b + 28#32) 1 :=
      readWords_append im b 7 1 hb
    have h2 : readWords im b 7 = readWords im b 1 ++ readWords im (b + 4#32) 6 :=
      readWords_append im b 1 6 (by omega)
    rw [h1, h2, limbs32Val_append, limbs32Val_append, List.length_append, readWords_length,
      readWords_length]
    simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hA8 := hdecomp8 im0 inp (by omega)
  have hB8 := hdecomp8 im0 (inp + 32#32) (by rw [addr_add_toNat (by omega)]; omega)
  have hS8 := hdecomp8 imFinal out (by omega)
  have hD8 := hdecomp8 imFinal (out + 32#32) (by rw [addr_add_toNat (by omega)]; omega)
  have hi32p4 : inp + 32#32 + 4#32 = inp + 4#32 + 32#32 := bv32_add_comm_const inp 32#32 4#32
  have hi32p28 : inp + 32#32 + 28#32 = inp + 60#32 := by
    rw [bv32_add_assoc_const]; rfl
  have ho32p4 : out + 32#32 + 4#32 = out + 4#32 + 32#32 := bv32_add_comm_const out 32#32 4#32
  have ho32p28 : out + 32#32 + 28#32 = out + 60#32 := by
    rw [bv32_add_assoc_const]; rfl
  rw [hi32p4, hi32p28] at hB8
  rw [h0A, hmidA, h7A] at hS8
  rw [ho32p4, ho32p28, h0B, hmidB, h7B] at hD8
  have hgpAdd : (gpV + cout7).toNat = gpV.toNat + cout7.toNat := by
    rw [BitVec.toNat_add]; have : gpV.toNat < 2 ^ 31 := hprefA.2.2.1; omega
  have htpSub : ((tpV - bout7).toNat : Int) = (tpV.toNat : Int) - (bout7.toNat : Int) := by
    rw [BitVec.toNat_sub]; have : 2 ^ 31 ≤ tpV.toNat := hprefS.2.2.1; have := tpV.isLt; omega
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  dsimp only [v4_get0]
  constructor
  · have hEqA : limbs32Val (readWords imFinal out 8) + topAdd.toNat * p25519 =
        limbs32Val (readWords im0 inp 8) + limbs32Val (readWords im0 (inp + 32#32) 8) := by
      have h1 : t0Init.toNat = 19 * topAdd.toNat := hprefA.2.1
      have h2 : gpV.toNat + 2 ^ 31 * topAdd.toNat = a7.toNat + b7.toNat := hprefA.2.2.2
      have h3 : add0W.toNat + 2 ^ 32 * u5.toNat = a0W.toNat + b0W.toNat + t0Init.toNat := by
        rw [ht0O0]; exact hlimb0.2.2.1
      rw [hS8, hA8, hB8, hgpAdd, hp]
      dsimp only [a0W, b0W, a7, b7] at h2 h3
      omega
    rw [← hEqA, Nat.add_mul_mod_self_right]
  · have hEqS : (limbs32Val (readWords imFinal (out + 32#32) 8) : Int) -
        ((limbs32Val (readWords im0 inp 8) : Int) -
          (limbs32Val (readWords im0 (inp + 32#32) 8) : Int)) =
        (kSub.toNat : Int) * (p25519 : Int) := by
      have h1 : s0Init.toNat = 19 * kSub.toNat := hprefS.2.1
      have h2 : (tpV.toNat : Int) - 2 ^ 31 * (kSub.toNat : Int) =
        (a7.toNat : Int) - (b7.toNat : Int) := hprefS.2.2.2
      have h3 : (sub0W.toNat : Int) - 2 ^ 32 * (u8.toNat : Int) =
          (a0W.toNat : Int) - (b0W.toNat : Int) - (s0Init.toNat : Int) := by
        rw [hs0O0]; exact hlimb0.2.2.2
      rw [hD8, hA8, hB8, hp]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      rw [htpSub]
      dsimp only [a0W, b0W, a7, b7] at h2 h3
      omega
    rw [hEqS, Int.mul_emod_left]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
