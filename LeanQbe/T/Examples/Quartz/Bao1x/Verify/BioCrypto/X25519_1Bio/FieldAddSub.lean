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
subtraction modulo `p25519 = 2^255 - 19`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Arithmetic Lemmas -/


private theorem addsub_prefold_add (a7 b7 : BitVec 32) :
    let s7 := a7 + b7
    let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
    let top := (c7 <<< 1) + s7.ushiftRight 31
    let gp := (s7 <<< 1).ushiftRight 1
    let t0 := top * 19#32
    top.toNat ≤ 3 ∧ t0.toNat = 19 * top.toNat ∧ gp.toNat < 2 ^ 31 ∧
    gp.toNat + 2 ^ 31 * top.toNat = a7.toNat + b7.toNat := by
  intro s7 c7 top gp t0
  have hc : s7.toNat + 2 ^ 32 * (if s7.ult b7 then 1 else 0) = a7.toNat + b7.toNat :=
    bv32_add_carry_eq a7 b7
  have hs := s7.isLt
  have hgp : gp.toNat = s7.toNat % 2 ^ 31 := bv32_strip_top_toNat s7
  have hsh : (c7 <<< 1).toNat = 2 * (if s7.ult b7 then 1 else 0) := by
    dsimp [c7]
    split <;> rfl
  have htop : top.toNat = 2 * (if s7.ult b7 then 1 else 0) + s7.toNat / 2 ^ 31 := by
    simp only [top, BitVec.toNat_add, hsh, bv32_srli31_toNat]
    split <;> omega
  have htopLe : top.toNat ≤ 3 := by
    rw [htop]
    split <;> omega
  have ht0 : t0.toNat = 19 * top.toNat := by
    simp only [t0, BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨htopLe, ht0, by omega, ?_⟩
  rw [htop, hgp]
  by_cases h : s7.ult b7 = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hc ⊢ <;> omega

private theorem addsub_prefold_sub (a7 b7 : BitVec 32) :
    let br7 : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let k := (br7 <<< 1) - d7.ushiftRight 31 + 1#32
    let s0 := k * 19#32
    let tp := 0x80000000#32 ||| d7
    k.toNat ≤ 3 ∧ s0.toNat = 19 * k.toNat ∧ 2 ^ 31 ≤ tp.toNat ∧
    (tp.toNat : Int) - 2 ^ 31 * (k.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) := by
  intro br7 d7 k s0 tp
  have hb : (d7.toNat : Int) - 2 ^ 32 * (if a7.ult b7 then 1 else 0) =
      (a7.toNat : Int) - (b7.toNat : Int) := bv32_sub_borrow_eq a7 b7
  have hd := d7.isLt
  have htp : tp.toNat = 2 ^ 31 + d7.toNat % 2 ^ 31 := bv32_or_hi31_toNat d7
  have hsh : (br7 <<< 1).toNat = 2 * (if a7.ult b7 then 1 else 0) := by
    dsimp [br7]
    split <;> rfl
  have hk : k.toNat = 2 * (if a7.ult b7 then 1 else 0) + 1 - d7.toNat / 2 ^ 31 := by
    simp only [k, BitVec.toNat_add, BitVec.toNat_sub, hsh, bv32_srli31_toNat,
      show (1#32 : BitVec 32).toNat = 1 from rfl]
    split <;> omega
  have hkLe : k.toNat ≤ 3 := by
    rw [hk]
    split <;> omega
  have hs0 : s0.toNat = 19 * k.toNat := by
    simp only [s0, BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hkLe, hs0, by omega, ?_⟩
  rw [hk, htp]
  by_cases h : a7.ult b7 = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> omega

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
  intro s1 c1 s2 c2 cout br1 d1 br2 d2 bout
  have h1 : s1.toNat + 2 ^ 32 * (if s1.ult b then 1 else 0) = a.toNat + b.toNat :=
    bv32_add_carry_eq a b
  have h2 : s2.toNat + 2 ^ 32 * (if s2.ult cin then 1 else 0) = s1.toNat + cin.toNat :=
    bv32_add_carry_eq s1 cin
  have h3 : (d1.toNat : Int) - 2 ^ 32 * (if a.ult bin then 1 else 0) =
      (a.toNat : Int) - (bin.toNat : Int) := bv32_sub_borrow_eq a bin
  have h4 : (d2.toNat : Int) - 2 ^ 32 * (if d1.ult b then 1 else 0) =
      (d1.toNat : Int) - (b.toNat : Int) := bv32_sub_borrow_eq d1 b
  have hco : cout.toNat = (if s2.ult cin then 1 else 0) + (if s1.ult b then 1 else 0) := by
    simp only [cout, c1, c2, BitVec.toNat_add]
    split <;> split <;> rfl
  have hbo : bout.toNat = (if d1.ult b then 1 else 0) + (if a.ult bin then 1 else 0) := by
    simp only [bout, br1, br2, BitVec.toNat_add]
    split <;> split <;> rfl
  refine ⟨by rw [hco]; split <;> split <;> omega, by rw [hbo]; split <;> split <;> omega,
    by rw [hco]
       omega, ?_⟩
  rw [hbo]
  by_cases ha1 : a.ult bin = true <;> by_cases ha2 : d1.ult b = true <;>
    simp only [ha1, ha2, ↓reduceIte, Bool.false_eq_true] at h3 h4 ⊢ <;> omega

/-! ### Private Decoded Straight-Line Block Tables -/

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

private noncomputable def addsubHalf0Ops (pc : Nat) (o0 o1 : Int64) : List (Nat × MiniOp × Nat) :=
  [(pc, .lw .x13 .x11 o0, 2), (pc + 2, .lw .x14 .x11 o1, 2),
   (pc + 4, .bin .add .x15 .x13 .x14, 4), (pc + 8, .bin .sltu .x9 .x15 .x14, 4),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .sw .x15 .x10 o0, 2),
   (pc + 16, .bin .sltu .x5 .x15 .x5, 4)]

private noncomputable def addsubHalf1Ops (pc : Nat) (o1 : Int64) (lastSz : Nat) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .sltu .x15 .x13 .x8, 4), (pc + 4, .bin .add .x5 .x5 .x9, 2),
   (pc + 6, .bin .sub .x13 .x13 .x8, 2), (pc + 8, .bin .sltu .x8 .x13 .x14, 4),
   (pc + 12, .bin .sub .x13 .x13 .x14, 2), (pc + 14, .sw .x13 .x10 o1, 2),
   (pc + 16, .bin .add .x8 .x8 .x15, lastSz)]

private theorem addsubEven0Ops_dec : decodeSLBlock 0x0128 7 = some (addsubHalf0Ops 296 0 32) := by
  decide
private theorem addsubEven1Ops_dec : decodeSLBlock 0x013c 7 = some (addsubHalf1Ops 316 32 4) := by
  decide
private theorem addsubOdd0Ops_dec : decodeSLBlock 0x0150 7 = some (addsubHalf0Ops 336 4 36) := by
  decide
private theorem addsubOdd1Ops_dec : decodeSLBlock 0x0164 7 = some (addsubHalf1Ops 356 36 2) := by
  decide

private noncomputable def addsubIncOps : List (Nat × MiniOp × Nat) :=
  [(374, .imm .addi .x10 .x10 8, 2), (376, .imm .addi .x11 .x11 8, 2),
   (378, .imm .addi .x12 .x12 (-1), 2)]
private theorem addsubIncOps_dec : decodeSLBlock 0x0176 3 = some addsubIncOps := by decide

private noncomputable def addsubEpiOps : List (Nat × MiniOp × Nat) :=
  [(382, .bin .add .x3 .x3 .x5, 2), (384, .sw .x3 .x10 0, 4),
   (388, .bin .sub .x4 .x4 .x8, 4), (392, .sw .x4 .x10 32, 4)]
private theorem addsubEpiOps_dec : decodeSLBlock 0x017e 4 = some addsubEpiOps := by decide

@[expose] public section

def addsubEvenPCs : List (BitVec 32) :=
  [0x0128#32, 0x012a#32, 0x012c#32, 0x0130#32, 0x0134#32, 0x0136#32, 0x0138#32,
   0x013c#32, 0x0140#32, 0x0142#32, 0x0144#32, 0x0148#32, 0x014a#32, 0x014c#32]

def addsubOddPCs : List (BitVec 32) :=
  [0x0150#32, 0x0152#32, 0x0154#32, 0x0158#32, 0x015c#32, 0x015e#32, 0x0160#32,
   0x0164#32, 0x0168#32, 0x016a#32, 0x016c#32, 0x0170#32, 0x0172#32, 0x0174#32]

end

/-! ## Unified Single-Limb Step Lemma (Even & Odd) -/

private theorem addsub_limb_exec (isOdd : Bool)
    {x1 x2 x3 x4 t0 x6 x7 s0 x9 oa ia x12 x13 x14 x15 gm em : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hoL : 0x0F10 ≤ (oa + if isOdd then 4#32 else 0#32).toNat)
    (hoH : (oa + if isOdd then 4#32 else 0#32).toNat + 36 ≤ 0x1000)
    (hoA : (oa + if isOdd then 4#32 else 0#32).toNat % 4 = 0)
    (hiH : (ia + if isOdd then 4#32 else 0#32).toNat + 36 ≤ 0x1000)
    (hiA : (ia + if isOdd then 4#32 else 0#32).toNat % 4 = 0) :
    let d := if isOdd then 4#32 else 0#32
    let o1 := oa + d
    let i1 := ia + d
    let ai := im0.readWord (i1.extractLsb' 2 10)
    let bi := im0.readWord ((i1 + 32#32).extractLsb' 2 10)
    let addW := ai + bi + t0
    let cOut : BitVec 32 :=
      (if addW.ult t0 then 1#32 else 0#32) + (if (ai + bi).ult bi then 1#32 else 0#32)
    let subW := ai - s0 - bi
    let bOut : BitVec 32 :=
      (if (ai - s0).ult bi then 1#32 else 0#32) + (if ai.ult s0 then 1#32 else 0#32)
    let im' := (im0.writeWord (o1.extractLsb' 2 10) addW).writeWord
      ((o1 + 32#32).extractLsb' 2 10) subW
    ∃ x9' x13' x14' x15',
      BioExecPCs (if isOdd then addsubOddPCs else addsubEvenPCs)
        ⟨if isOdd then 0x0150#32 else 0x0128#32,
          ⟨x1, x2, x3, x4, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩, gm, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨if isOdd then 0x0176#32 else 0x0150#32,
          ⟨x1, x2, x3, x4, cOut, x6, x7, bOut, x9', oa, ia, x12, x13', x14', x15'⟩,
          gm, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioNonFifoFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ := by
  cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hoL hoH hoA hiH hiA ⊢
  · simp only [BitVec.add_zero] at hoL hoH hoA hiH hiA ⊢
    have hoa32 := addr_add_toNat (a := oa) (k := 32) (by omega)
    have hia32 := addr_add_toNat (a := ia) (k := 32) (by omega)
    obtain ⟨hex0, hld0, hfr0, _, _⟩ := bioExecPCs_of_slBlock 7 0x0128 _
      ⟨0x0128#32, ⟨x1, x2, x3, x4, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩, gm, em,
        false, none⟩
      ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      addsubEven0Ops_dec hload rfl rfl rfl (by
        sl_dsimp [addsubHalf0Ops]
        simp only [i64_0_w32, i64_32_w32, BitVec.add_zero]
        exact ⟨⟨by omega, hiA⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial,
          ⟨hoL, by omega, hoA⟩, trivial, trivial⟩)
    sl_dsimp [addsubHalf0Ops] at hex0 hld0 hfr0
    simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero] at hex0 hld0 hfr0
    rw [show ((0x0128#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32) =
      0x013c#32 from rfl] at hex0
    let ai := im0.readWord (ia.extractLsb' 2 10)
    let bi := im0.readWord ((ia + 32#32).extractLsb' 2 10)
    let addW := ai + bi + t0
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 7 0x013c _
      ⟨0x013c#32, ⟨x1, x2, x3, x4, if addW.ult t0 then 1#32 else 0#32, x6, x7, s0,
        if (ai + bi).ult bi then 1#32 else 0#32, oa, ia, x12, ai, bi, addW⟩, gm, em, false, none⟩
      ⟨fs, gp, ev, fe, ⟨im0.writeWord (oa.extractLsb' 2 10) addW, im1, im2, im3⟩, emem, flt, irq⟩
      addsubEven1Ops_dec hld0 rfl rfl rfl (by
        sl_dsimp [addsubHalf1Ops]
        rw [i64_32_w32]
        exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
          trivial, trivial⟩)
    sl_dsimp [addsubHalf1Ops] at hex1 hld1 hfr1
    simp only [v4_get0, v4_set0, i64_32_w32] at hex1 hld1 hfr1
    rw [show ((0x013c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) =
      0x0150#32 from rfl] at hex1
    exact ⟨_, _, _, _, hex0.trans hex1, hld1, hfr0.trans hfr1⟩
  · have hoa36 : oa + 36#32 = oa + 4#32 + 32#32 := (bv32_add_assoc_const oa 4#32 32#32).symm
    have hia36 : ia + 36#32 = ia + 4#32 + 32#32 := (bv32_add_assoc_const ia 4#32 32#32).symm
    have ho32 := addr_add_toNat (a := oa + 4#32) (k := 32) (by omega)
    have hi32 := addr_add_toNat (a := ia + 4#32) (k := 32) (by omega)
    obtain ⟨hex0, hld0, hfr0, _, _⟩ := bioExecPCs_of_slBlock 7 0x0150 _
      ⟨0x0150#32, ⟨x1, x2, x3, x4, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩, gm, em,
        false, none⟩
      ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      addsubOdd0Ops_dec hload rfl rfl rfl (by
        sl_dsimp [addsubHalf0Ops]
        simp only [i64_4_w32, i64_36_w32, hia36]
        exact ⟨⟨by omega, hiA⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial,
          ⟨hoL, by omega, hoA⟩, trivial, trivial⟩)
    sl_dsimp [addsubHalf0Ops] at hex0 hld0 hfr0
    simp only [v4_get0, v4_set0, i64_4_w32, i64_36_w32, hia36] at hex0 hld0 hfr0
    rw [show ((0x0150#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32) =
      0x0164#32 from rfl] at hex0
    let ai := im0.readWord ((ia + 4#32).extractLsb' 2 10)
    let bi := im0.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10)
    let addW := ai + bi + t0
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 7 0x0164 _
      ⟨0x0164#32, ⟨x1, x2, x3, x4, if addW.ult t0 then 1#32 else 0#32, x6, x7, s0,
        if (ai + bi).ult bi then 1#32 else 0#32, oa, ia, x12, ai, bi, addW⟩, gm, em, false, none⟩
      ⟨fs, gp, ev, fe, ⟨im0.writeWord ((oa + 4#32).extractLsb' 2 10) addW, im1, im2, im3⟩, emem,
        flt, irq⟩
      addsubOdd1Ops_dec hld0 rfl rfl rfl (by
        sl_dsimp [addsubHalf1Ops]
        simp only [i64_36_w32, hoa36]
        exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
          trivial, trivial⟩)
    sl_dsimp [addsubHalf1Ops] at hex1 hld1 hfr1
    simp only [v4_get0, v4_set0, i64_36_w32, hoa36] at hex1 hld1 hfr1
    rw [show ((0x0164#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32) =
      0x0176#32 from rfl] at hex1
    exact ⟨_, _, _, _, hex0.trans hex1, hld1, hfr0.trans hfr1⟩

@[expose] public section

/-! ## Public Specification of `fe_addsub` (`0x00e4`) -/

def addsubPairLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => addsubEvenPCs ++ addsubOddPCs ++ [0x0176#32, 0x0178#32, 0x017a#32, 0x017c#32] ++
      addsubPairLoopPCs k

def feAddsubPCs : List (BitVec 32) :=
  [0x00e4#32, 0x00e6#32, 0x00e8#32, 0x00ec#32, 0x00f0#32, 0x00f4#32, 0x00f6#32, 0x00f8#32,
   0x00fa#32, 0x00fc#32, 0x0100#32, 0x0102#32, 0x0104#32, 0x0108#32, 0x010a#32, 0x010c#32,
   0x0110#32, 0x0112#32, 0x0114#32, 0x0118#32, 0x011c#32, 0x0120#32, 0x0122#32, 0x0124#32,
   0x0126#32] ++
  addsubOddPCs ++ [0x0176#32, 0x0178#32, 0x017a#32, 0x017c#32] ++
  addsubPairLoopPCs 3 ++
  [0x017e#32, 0x0180#32, 0x0184#32, 0x0188#32, 0x018c#32]

private theorem addsub_step_pres (im : Imem) (oa_w ia_w addW subW : BitVec 32) (j : Nat)
    (hoL' : 0x0F10 ≤ oa_w.toNat) (hoH' : oa_w.toNat + 36 ≤ 0x1000) (hoA' : oa_w.toNat % 4 = 0)
    (hiH' : ia_w.toNat + 4 * j + 32 ≤ 0x1000) (hiA' : ia_w.toNat % 4 = 0)
    (hsep : (oa_w.toNat + 4 ≤ ia_w.toNat ∧ ia_w.toNat + 4 * j ≤ oa_w.toNat + 32) ∨
      oa_w.toNat + 36 ≤ ia_w.toNat ∨ ia_w.toNat + 32 + 4 * j ≤ oa_w.toNat) :
    let im' := (im.writeWord (oa_w.extractLsb' 2 10) addW).writeWord
      ((oa_w + 32#32).extractLsb' 2 10) subW
    readWords im' ia_w j = readWords im ia_w j ∧
    readWords im' (ia_w + 32#32) j = readWords im (ia_w + 32#32) j := by
  have ho32 := addr_add_toNat (a := oa_w) (k := 32) (by omega)
  have hi32 := addr_add_toNat (a := ia_w) (k := 32) (by omega)
  have hidx0 := addr_wordIdx_toNat (a := oa_w) (by omega)
  have hidx1 : ((oa_w + 32#32).extractLsb' 2 10).toNat = oa_w.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32]
    omega
  have hag0 : imemAgreeOutside im (im.writeWord (oa_w.extractLsb' 2 10) addW)
      (oa_w.toNat / 4) (oa_w.toNat / 4 + 1) := imemAgree_wr _
  have hag1 : imemAgreeOutside (im.writeWord (oa_w.extractLsb' 2 10) addW)
      ((im.writeWord (oa_w.extractLsb' 2 10) addW).writeWord ((oa_w + 32#32).extractLsb' 2 10) subW)
      (oa_w.toNat / 4 + 8) (oa_w.toNat / 4 + 9) := imemAgree_wr _
  exact ⟨by rw [readWords_eq_of_agreeOutside hag1 (by omega) hiA' (by omega),
              readWords_eq_of_agreeOutside hag0 (by omega) hiA' (by omega)],
         by rw [readWords_eq_agree hag1,
              readWords_eq_agree hag0]⟩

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
  | zero =>
    intro _ _ _ _ _ _ h0
    omega
  | succ m ih =>
    intro oa ia cin bin ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
      gm', em', tr', pw'⟩ ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      _ hk3 hldk hntk hnpk hpck hgpK htpK ht0K hs0K ha0K ha1K ha2K hoL hoH hoA hiH hiA hsep
    dsimp only at hntk hnpk hpck hgpK htpK ht0K hs0K ha0K ha1K ha2K
    subst tr' pw' pc' y3 y4 y5 y8 y10 y11 y12
    obtain ⟨x9E, x13E, x14E, x15E, hexE, hldE, hfrE⟩ := addsub_limb_exec false
      (x1 := y1) (x2 := y2) (x3 := gpV) (x4 := tpV) (t0 := cin) (x6 := y6) (x7 := y7) (s0 := bin)
      (x9 := y9) (oa := oa) (ia := ia) (x12 := BitVec.ofNat 32 (m + 1)) (x13 := y13) (x14 := y14)
      (x15 := y15) (gm := gm') (em := em') hldk (by simpa using hoL) (by simp; omega)
      (by simpa using hoA) (by simp; omega) (by simpa using hiA)
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hexE hldE hfrE
    let ae := jm0.readWord (ia.extractLsb' 2 10)
    let be := jm0.readWord ((ia + 32#32).extractLsb' 2 10)
    let addE := ae + be + cin
    let cE_v : BitVec 32 :=
      (if addE.ult cin then 1#32 else 0#32) + (if (ae + be).ult be then 1#32 else 0#32)
    let subE := ae - bin - be
    let bE_v : BitVec 32 :=
      (if (ae - bin).ult be then 1#32 else 0#32) + (if ae.ult bin then 1#32 else 0#32)
    let imE := (jm0.writeWord (oa.extractLsb' 2 10) addE).writeWord
      ((oa + 32#32).extractLsb' 2 10) subE
    have hArithE := addsub_limb_step ae be cin bin
    have ho4To := addr_add_toNat (a := oa) (k := 4) (by omega)
    have hi4To := addr_add_toNat (a := ia) (k := 4) (by omega)
    obtain ⟨x9O, x13O, x14O, x15O, hexO, hldO, hfrO⟩ := addsub_limb_exec true
      (x1 := y1) (x2 := y2) (x3 := gpV) (x4 := tpV) (t0 := cE_v) (x6 := y6) (x7 := y7)
      (s0 := bE_v) (x9 := x9E) (oa := oa) (ia := ia) (x12 := BitVec.ofNat 32 (m + 1))
      (x13 := x13E) (x14 := x14E) (x15 := x15E) (gm := gm') (em := em')
      hldE (by simp only [↓reduceIte, ho4To]; omega) (by simp only [↓reduceIte, ho4To]; omega)
      (by simp only [↓reduceIte, ho4To]; omega) (by simp only [↓reduceIte, hi4To]; omega)
      (by simp only [↓reduceIte, hi4To]; omega)
    have hpresE := addsub_step_pres jm0 oa (ia + 4#32) addE subE (2 * m + 1) hoL (by omega) hoA
      (by omega) (by omega) (by rcases hsep with rfl | hlt | hgt <;> omega)
    have haoEq : imE.readWord ((ia + 4#32).extractLsb' 2 10) =
        jm0.readWord ((ia + 4#32).extractLsb' 2 10) := by
      simpa [readWords] using congrArg List.head? hpresE.1
    have hboEq : imE.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10) =
        jm0.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10) := by
      simpa [readWords] using congrArg List.head? hpresE.2
    let ao := jm0.readWord ((ia + 4#32).extractLsb' 2 10)
    let bo := jm0.readWord ((ia + 4#32 + 32#32).extractLsb' 2 10)
    let addO := ao + bo + cE_v
    let cO_v : BitVec 32 :=
      (if addO.ult cE_v then 1#32 else 0#32) + (if (ao + bo).ult bo then 1#32 else 0#32)
    let subO := ao - bE_v - bo
    let bO_v : BitVec 32 :=
      (if (ao - bE_v).ult bo then 1#32 else 0#32) + (if ao.ult bE_v then 1#32 else 0#32)
    let imO := (imE.writeWord ((oa + 4#32).extractLsb' 2 10) addO).writeWord
      ((oa + 4#32 + 32#32).extractLsb' 2 10) subO
    simp only [↓reduceIte] at hexO hldO hfrO
    rw [haoEq, hboEq] at hexO hldO hfrO
    have hArithO := addsub_limb_step ao bo cE_v bE_v
    obtain ⟨hexInc, hldInc, hfrInc, _, _⟩ := bioExecPCs_of_slBlock 3 0x0176 addsubIncOps
      ⟨0x0176#32, ⟨y1, y2, gpV, tpV, cO_v, y6, y7, bO_v, x9O, oa, ia, BitVec.ofNat 32 (m + 1),
        x13O, x14O, x15O⟩, gm', em', false, none⟩
      ⟨fs', gp', ev', fe', ⟨imO, jm1, jm2, jm3⟩, emem', flt', irq'⟩
      addsubIncOps_dec hldO rfl rfl rfl ⟨trivial, trivial, trivial, trivial⟩
    sl_dsimp [addsubIncOps] at hexInc hldInc hfrInc
    simp only [i64_8_w32, i64_m1_w32] at hexInc hldInc hfrInc
    rw [show ((0x0176#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x017c#32 from rfl,
      bv32_sub1] at hexInc
    have hexPair := ((hexE.trans hexO).trans hexInc).trans
      (bioExecPCs_br 0x017c 1 .x12 .x0 (-84) 2 0x0128#32 0x017e#32 hldInc rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexPair
    have ho32To := addr_add_toNat (a := oa) (k := 32) (by omega)
    have ho36To : (oa + 4#32 + 32#32).toNat = oa.toNat + 36 := by
      have := addr_add_toNat (a := oa + 4#32) (k := 32) (by omega)
      omega
    let idx0 := oa.extractLsb' 2 10
    let idx1 := (oa + 4#32).extractLsb' 2 10
    let idx8 := (oa + 32#32).extractLsb' 2 10
    let idx9 := (oa + 4#32 + 32#32).extractLsb' 2 10
    have hi0N : idx0.toNat = oa.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hi1N : idx1.toNat = oa.toNat / 4 + 1 := by
      rw [addr_wordIdx_toNat (by omega), ho4To]
      omega
    have hi8N : idx8.toNat = oa.toNat / 4 + 8 := by
      rw [addr_wordIdx_toNat (by omega), ho32To]
      omega
    have hi9N : idx9.toNat = oa.toNat / 4 + 9 := by
      rw [addr_wordIdx_toNat (by omega), ho36To]
      omega
    have hne : idx0 ≠ idx1 ∧ idx0 ≠ idx8 ∧ idx0 ≠ idx9 ∧ idx1 ≠ idx8 ∧ idx1 ≠ idx9 ∧ idx8 ≠ idx9 :=
      by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg BitVec.toNat h <;> omega
    have hfrPair : ∀ idx : BitVec 10, idx ≠ idx0 → idx ≠ idx1 → idx ≠ idx8 → idx ≠ idx9 →
        imO.readWord idx = jm0.readWord idx := fun idx h0 h1 h8 h9 => by
      rw [WordMem.readWord_writeWord_ne _ h9.symm, WordMem.readWord_writeWord_ne _ h1.symm,
        WordMem.readWord_writeWord_ne _ h8.symm, WordMem.readWord_writeWord_ne _ h0.symm]
    have hrd0 : imO.readWord idx0 = addE := by
      rw [WordMem.readWord_writeWord_ne _ hne.2.2.1.symm,
        WordMem.readWord_writeWord_ne _ hne.1.symm,
        WordMem.readWord_writeWord_ne _ hne.2.1.symm, WordMem.readWord_writeWord_same]
    have hrd1 : imO.readWord idx1 = addO := by
      rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.2.1.symm, WordMem.readWord_writeWord_same]
    have hrd8 : imO.readWord idx8 = subE := by
      rw [WordMem.readWord_writeWord_ne _ hne.2.2.2.2.2.symm,
        WordMem.readWord_writeWord_ne _ hne.2.2.2.1, WordMem.readWord_writeWord_same]
    have hrd9 : imO.readWord idx9 = subO := WordMem.readWord_writeWord_same _ _ _
    have hfrShO : BioFullFrame ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
        ⟨fs', gp', ev', fe', ⟨imO, jm1, jm2, jm3⟩, emem', flt', irq'⟩ :=
      ⟨rfl, (hfrE.trans hfrO).trans hfrInc⟩
    have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
    have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexPair
      rw [show ((addsubEvenPCs ++ addsubOddPCs) ++ [0x0176#32, 0x0178#32, 0x017a#32]) ++
        [0x017c#32] = addsubPairLoopPCs 1 from rfl] at hexPair
      exact ⟨_, _, cO_v, bO_v, hexPair, hldInc, hfrShO, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl,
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
           dsimp only [ae, be, ao, bo] at hE hO
           omega,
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
           simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
           omega⟩
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexPair
      have ho8To := addr_add_toNat (a := oa) (k := 8) (by omega)
      have hi8To := addr_add_toNat (a := ia) (k := 8) (by omega)
      have hi32To := addr_add_toNat (a := ia) (k := 32) (by omega)
      obtain ⟨cR, shR, coutR, boutR, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgpR, htpR,
        ht0R, hs0R, ha0R, hgmR, hemR, hagR, hcoR, hboR, haddR, hsubR⟩ :=
        ih (oa + 8#32) (ia + 8#32) cO_v bO_v
          ⟨0x0128#32, ⟨y1, y2, gpV, tpV, cO_v, y6, y7, bO_v, x9O, oa + 8#32, ia + 8#32,
            BitVec.ofNat 32 (m' + 1), x13O, x14O, x15O⟩, gm', em', false, none⟩
          ⟨fs', gp', ev', fe', ⟨imO, jm1, jm2, jm3⟩, emem', flt', irq'⟩
          (by omega) (by omega) hldInc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rcases hsep with rfl | hlt | hgt <;> simp_all <;> omega)
      have hpresO := addsub_step_pres imE (oa + 4#32) (ia + 8#32) addO subO (2 * (m' + 1))
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rcases hsep with rfl | hlt | hgt <;> omega)
      have hpresE2 := addsub_step_pres jm0 oa (ia + 8#32) addE subE (2 * (m' + 1))
        hoL (by omega) hoA (by omega) (by omega)
        (by rcases hsep with rfl | hlt | hgt <;> omega)
      have hia8_a := hpresO.1.trans hpresE2.1
      have hia8_b := hpresO.2.trans hpresE2.2
      have hagR' : ∀ idx : BitVec 10,
          (idx.toNat < oa.toNat / 4 + 2 ∨ oa.toNat / 4 + 2 * (m' + 2) ≤ idx.toNat) →
          (idx.toNat < oa.toNat / 4 + 10 ∨ oa.toNat / 4 + 8 + 2 * (m' + 2) ≤ idx.toNat) →
          (shR.imems.get 0).readWord idx = imO.readWord idx := fun idx h1 h2 =>
        hagR idx (by omega) (by omega)
      have ha0Eq : oa + 8#32 + BitVec.ofNat 32 (8 * (m' + 1)) =
          oa + BitVec.ofNat 32 (8 * (m' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      refine ⟨cR, shR, coutR, boutR,
        by simpa only [addsubPairLoopPCs, List.append_assoc, List.cons_append, List.nil_append]
          using hexPair.trans hexR,
        hldR, hfrShO.trans hfrR, hntR, hnpR, hpcR, hraR, hspR, hgpR, htpR, ht0R, hs0R,
        ha0R.trans ha0Eq, hgmR, hemR,
        fun idx h1 h2 => (hagR' idx (by omega) (by omega)).trans
          (hfrPair idx (fun h => by subst h; omega) (fun h => by subst h; omega)
            (fun h => by subst h; omega) (fun h => by subst h; omega)),
        hcoR, hboR, ?_, ?_⟩
      · have hia32p8 : ia + 32#32 + 8#32 = ia + 8#32 + 32#32 := bv32_add_comm_const ia 32#32 8#32
        change limbs32Val (readWords (shR.imems.get 0) oa (2 * (m' + 2))) +
            2 ^ (64 * (m' + 2)) * coutR.toNat =
          limbs32Val (readWords jm0 ia (2 * (m' + 2))) +
          limbs32Val (readWords jm0 (ia + 32#32) (2 * (m' + 2))) + cin.toNat
        rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega,
          readWords_append (shR.imems.get 0) oa 2 (2 * (m' + 1)) (by omega),
          readWords_append jm0 ia 2 (2 * (m' + 1)) (by omega),
          readWords_append jm0 (ia + 32#32) 2 (2 * (m' + 1)) (by omega),
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, hia32p8,
          limbs32Val_append, limbs32Val_append, limbs32Val_append,
          readWords_length, readWords_length, readWords_length]
        dsimp only [v4_get0] at haddR
        rw [hia8_a, hia8_b] at haddR
        rw [show 64 * (m' + 2) = 64 + 64 * (m' + 1) by omega, Nat.pow_add, Nat.mul_assoc,
          Nat.add_assoc, ← Nat.mul_add, haddR]
        simp only [readWords, limbs32Val, hia32p4, Nat.mul_zero, Nat.add_zero]
        rw [hagR' idx0 (by omega) (by omega), hagR' idx1 (by omega) (by omega), hrd0, hrd1]
        have hE : addE.toNat + 2 ^ 32 * cE_v.toNat = ae.toNat + be.toNat + cin.toNat :=
          hArithE.2.2.1
        have hO : addO.toNat + 2 ^ 32 * cO_v.toNat = ao.toNat + bo.toNat + cE_v.toNat :=
          hArithO.2.2.1
        dsimp only [ae, be, ao, bo] at hE hO
        omega
      · have hoa32p8 : oa + 32#32 + 8#32 = oa + 8#32 + 32#32 := bv32_add_comm_const oa 32#32 8#32
        have hia32p8 : ia + 32#32 + 8#32 = ia + 8#32 + 32#32 := bv32_add_comm_const ia 32#32 8#32
        change (limbs32Val (readWords (shR.imems.get 0) (oa + 32#32) (2 * (m' + 2))) : Int) -
            2 ^ (64 * (m' + 2)) * (boutR.toNat : Int) =
          (limbs32Val (readWords jm0 ia (2 * (m' + 2))) : Int) -
          (limbs32Val (readWords jm0 (ia + 32#32) (2 * (m' + 2))) : Int) - (bin.toNat : Int)
        rw [show 2 * (m' + 2) = 2 + 2 * (m' + 1) by omega,
          readWords_append (shR.imems.get 0) (oa + 32#32) 2 (2 * (m' + 1)) (by omega),
          readWords_append jm0 ia 2 (2 * (m' + 1)) (by omega),
          readWords_append jm0 (ia + 32#32) 2 (2 * (m' + 1)) (by omega),
          show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, hoa32p8, hia32p8,
          limbs32Val_append, limbs32Val_append, limbs32Val_append,
          readWords_length, readWords_length, readWords_length]
        dsimp only [v4_get0] at hsubR
        rw [hia8_a, hia8_b] at hsubR
        have hlin := congrArg ((2 ^ 64 : Int) * ·) hsubR
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc] at hlin
        rw [show (2 ^ (64 * (m' + 2)) : Int) = 2 ^ 64 * 2 ^ (64 * (m' + 1)) by
          rw [show 64 * (m' + 2) = 64 + 64 * (m' + 1) by omega, Int.pow_add]]
        simp only [readWords, limbs32Val, hoa32p4, hia32p4, Nat.mul_zero, Nat.add_zero]
        rw [hagR' idx8 (by omega) (by omega), hagR' idx9 (by omega) (by omega), hrd8, hrd9]
        have hE : (subE.toNat : Int) - 2 ^ 32 * (bE_v.toNat : Int) =
            (ae.toNat : Int) - (be.toNat : Int) - (bin.toNat : Int) := hArithE.2.2.2
        have hO : (subO.toNat : Int) - 2 ^ 32 * (bO_v.toNat : Int) =
            (ao.toNat : Int) - (bo.toNat : Int) - (bE_v.toNat : Int) := hArithO.2.2.2
        dsimp only [ae, be, ao, bo] at hE hO
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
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
  subst tr pw pc0 x10 x11
  have hi28 := addr_add_toNat (a := inp) (k := 28) (by omega)
  have hi60 := addr_add_toNat (a := inp) (k := 60) (by omega)
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexP0, hldP0, hfrP0, _, _⟩ := bioExecPCs_of_slBlock 8 0x00e4 addsubP0Ops
    ⟨0x00e4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, out, inp, x12, x13, x14, x15⟩, gm, em, false,
      none⟩ shIn addsubP0Ops_dec hload rfl rfl rfl (by
      sl_dsimp [shIn, addsubP0Ops]
      rw [i64_28_w32, i64_60_w32]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  sl_dsimp [shIn, addsubP0Ops] at hexP0 hldP0 hfrP0
  simp only [v4_get0, i64_28_w32, i64_60_w32, i64_1_nat, i64_31_nat] at hexP0 hldP0 hfrP0
  rw [show ((0x00e4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x00fa#32 from rfl] at hexP0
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
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ := bioExecPCs_of_slBlock 8 0x00fa addsubP1Ops
    ⟨0x00fa#32, ⟨x1, x2, x3, x4, topAdd, x6, x7, x8, s7.ushiftRight 31, out, inp, x12, a7, b7,
      s7 <<< 1⟩, gm, em, false, none⟩ shIn addsubP1Ops_dec hldP0 rfl rfl rfl (by repeat constructor)
  sl_dsimp [shIn, addsubP1Ops] at hexP1 hldP1 hfrP1
  simp only [i64_19_w32, i64_1_nat, i64_31_nat, BitVec.zero_add] at hexP1 hldP1 hfrP1
  rw [show ((0x00fa#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) =
    0x0110#32 from rfl] at hexP1
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ := bioExecPCs_of_slBlock 8 0x0110 addsubP2Ops
    ⟨0x0110#32, ⟨x1, x2, gpV, x4, t0Init, 19#32, x7, br7 <<< 1, d7.ushiftRight 31, out, inp, x12,
      d7, b7, gpV⟩, gm, em, false, none⟩ shIn addsubP2Ops_dec hldP1 rfl rfl rfl
    (by repeat constructor)
  sl_dsimp [shIn, addsubP2Ops] at hexP2 hldP2 hfrP2
  simp only [i64_1_w32, i64_4_w32, i64_m4_w32, i64_lui80000, BitVec.zero_add] at hexP2 hldP2 hfrP2
  rw [show ((0x0110#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0126#32 from rfl] at hexP2
  have hexProl := ((hexP0.trans hexP1).trans hexP2).trans
    (bioExecPCs_jal0 0x0126 .x0 42 2 0x0128#32 0x0150#32
      hldP2 rfl rfl rfl)
  dsimp only [setSReg] at hexProl
  have houtM4 : out + 0xfffffffc#32 + 4#32 = out := by grind
  have hinpM4 : inp + 0xfffffffc#32 + 4#32 = inp := by grind
  have houtP4 : out + 0xfffffffc#32 + 8#32 = out + 4#32 := by grind
  have hinpP4 : inp + 0xfffffffc#32 + 8#32 = inp + 4#32 := by grind
  obtain ⟨x9O0, x13O0, x14O0, x15O0, hexOdd0, hldOdd0, hfrOdd0⟩ := addsub_limb_exec true
    (x1 := x1) (x2 := x2) (x3 := gpV) (x4 := tpV) (t0 := t0Init) (x6 := 19#32) (x7 := x7)
    (s0 := s0Init) (x9 := d7.ushiftRight 31) (oa := out + 0xfffffffc#32)
    (ia := inp + 0xfffffffc#32) (x12 := 4#32) (x13 := d7) (x14 := b7) (x15 := gpV)
    (gm := gm) (em := em) hldP2
    (by simp only [↓reduceIte, houtM4]; exact hoLo) (by simp only [↓reduceIte, houtM4]; omega)
    (by simp only [↓reduceIte, houtM4]; exact hoAl) (by simp only [↓reduceIte, hinpM4]; omega)
    (by simp only [↓reduceIte, hinpM4]; exact hiAl)
  simp only [↓reduceIte, houtM4, hinpM4] at hexOdd0 hldOdd0 hfrOdd0
  let a0W := im0.readWord (inp.extractLsb' 2 10)
  let b0W := im0.readWord ((inp + 32#32).extractLsb' 2 10)
  let add0W := a0W + b0W + t0Init
  let u5 : BitVec 32 :=
    (if add0W.ult t0Init then 1#32 else 0#32) + (if (a0W + b0W).ult b0W then 1#32 else 0#32)
  let sub0W := a0W - s0Init - b0W
  let u8 : BitVec 32 :=
    (if (a0W - s0Init).ult b0W then 1#32 else 0#32) + (if a0W.ult s0Init then 1#32 else 0#32)
  let imL0 := (im0.writeWord (out.extractLsb' 2 10) add0W).writeWord
    ((out + 32#32).extractLsb' 2 10) sub0W
  obtain ⟨hexInc0, hldInc0, hfrInc0, _, _⟩ := bioExecPCs_of_slBlock 3 0x0176 addsubIncOps
    ⟨0x0176#32, ⟨x1, x2, gpV, tpV, u5, 19#32, x7, u8, x9O0, out + 0xfffffffc#32,
      inp + 0xfffffffc#32, 4#32, x13O0, x14O0, x15O0⟩, gm, em, false, none⟩
    ⟨fs, gp, ev, fe, ⟨imL0, im1, im2, im3⟩, emem, flt, irq⟩
    addsubIncOps_dec hldOdd0 rfl rfl rfl ⟨trivial, trivial, trivial, trivial⟩
  sl_dsimp [addsubIncOps] at hexInc0 hldInc0 hfrInc0
  simp only [i64_8_w32, i64_m1_w32, houtP4, hinpP4] at hexInc0 hldInc0 hfrInc0
  rw [show ((0x0176#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x017c#32 from rfl,
    show (4#32 : BitVec 32) + 0xffffffff#32 = 3#32 from rfl] at hexInc0
  have hexBr0 :=
    hexInc0.trans (bioExecPCs_br 0x017c 1 .x12 .x0 (-84) 2 0x0128#32 0x017e#32 hldInc0 rfl rfl rfl)
  dsimp only [getSReg, BioRegs.get] at hexBr0
  simp only [show (3#32 != 0#32) = true from rfl, ↓reduceIte] at hexBr0
  have ho4To := addr_add_toNat (a := out) (k := 4) (by omega)
  have hi4To := addr_add_toNat (a := inp) (k := 4) (by omega)
  obtain ⟨c1, sh1, cout7, bout7, hexLoop, hld1, hfr1, hnt1, hnp1, hpc1, hra1, hsp1, hgp1, htp1,
    ht01, hs01, ha01, hgm1, hem1, hag1, hco7, hbo7, hadd6, hsub6⟩ :=
    addsub_pair_loop 3 (out + 4#32) (inp + 4#32) u5 u8
      ⟨0x0128#32, ⟨x1, x2, gpV, tpV, u5, 19#32, x7, u8, x9O0, out + 4#32, inp + 4#32, 3#32, x13O0,
        x14O0, x15O0⟩, gm, em, false, none⟩
      ⟨fs, gp, ev, fe, ⟨imL0, im1, im2, im3⟩, emem, flt, irq⟩
      (by decide) (by decide) hldInc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases hrel with rfl | hlt | hgt <;> simp_all <;> omega)
  rcases c1 with ⟨pc1, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩, gm1, em1,
    tr1, pw1⟩
  rcases sh1 with ⟨fs1, gp1, ev1, fe1, ⟨im10, im11, im12, im13⟩, emem1, flt1, irq1⟩
  dsimp only at hnt1 hnp1 hpc1 hra1 hsp1 hgp1 htp1 ht01 hs01 ha01 hgm1 hem1
  subst tr1 pw1 pc1 v1 v2 v3 v4 v5 v8 v10 gm1 em1
  have ho28Eq : out + 4#32 + BitVec.ofNat 32 (8 * 3) = out + 28#32 := by grind
  have ho60Eq : out + 28#32 + 32#32 = out + 60#32 := by grind
  have ho28To := addr_add_toNat (a := out) (k := 28) (by omega)
  have ho60To := addr_add_toNat (a := out) (k := 60) (by omega)
  rw [ho28Eq] at hexLoop
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ := bioExecPCs_of_slBlock 4 0x017e addsubEpiOps
    ⟨0x017e#32, ⟨x1, x2, gpV, tpV, cout7, v6, v7, bout7, v9, out + 28#32, v11, v12, v13, v14,
      v15⟩, gm, em, false, none⟩
    ⟨fs1, gp1, ev1, fe1, ⟨im10, im11, im12, im13⟩, emem1, flt1, irq1⟩
    addsubEpiOps_dec hld1 rfl rfl rfl (by
      sl_dsimp [addsubEpiOps]
      rw [i64_0_w32, i64_32_w32, BitVec.add_zero, ho60Eq]
      exact ⟨trivial, ⟨by omega, by omega, by omega⟩, trivial, ⟨by omega, by omega, by omega⟩,
        trivial⟩)
  sl_dsimp [addsubEpiOps] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero,
    ho60Eq] at hexEpi hldEpi hfrEpi
  rw [show ((0x017e#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32) = 0x018c#32 from rfl] at hexEpi
  have hpcAll := (((hexProl.trans hexOdd0).trans hexBr0).trans hexLoop).trans
    (hexEpi.trans (bioExecPCs_ret0 0x018c hldEpi rfl rfl rfl))
  rw [show (((((([0x00e4#32, 0x00e6#32, 0x00e8#32, 0x00ec#32, 0x00f0#32, 0x00f4#32, 0x00f6#32,
    0x00f8#32] ++ [0x00fa#32, 0x00fc#32, 0x0100#32, 0x0102#32, 0x0104#32, 0x0108#32, 0x010a#32,
    0x010c#32]) ++ [0x0110#32, 0x0112#32, 0x0114#32, 0x0118#32, 0x011c#32, 0x0120#32, 0x0122#32,
    0x0124#32]) ++ [0x0126#32]) ++ addsubOddPCs) ++ ([0x0176#32, 0x0178#32, 0x017a#32] ++
    [0x017c#32])) ++ addsubPairLoopPCs 3) ++ ([0x017e#32, 0x0180#32, 0x0184#32, 0x0188#32] ++
    [0x018c#32]) = feAddsubPCs from rfl] at hpcAll
  let imFinal := (im10.writeWord ((out + 28#32).extractLsb' 2 10) (gpV + cout7)).writeWord
    ((out + 60#32).extractLsb' 2 10) (tpV - bout7)
  have ho32To := addr_add_toNat (a := out) (k := 32) (by omega)
  have hi0N := addr_wordIdx_toNat (a := out) (by omega)
  have hi8N : ((out + 32#32).extractLsb' 2 10).toNat = out.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32To]
    omega
  have hi7N : ((out + 28#32).extractLsb' 2 10).toNat = out.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), ho28To]
    omega
  have hi15N : ((out + 60#32).extractLsb' 2 10).toNat = out.toNat / 4 + 15 := by
    rw [addr_wordIdx_toNat (by omega), ho60To]
    omega
  have hagL0 : imemAgreeOutside im0 imL0 (out.toNat / 4) (out.toNat / 4 + 16) :=
    (imemAgree_wr _).trans
      (imemAgree_wr _)
  have hagEpi : imemAgreeOutside im10 imFinal (out.toNat / 4) (out.toNat / 4 + 16) :=
    (imemAgree_wr _).trans
      (imemAgree_wr _)
  refine ⟨_, _, hpcAll, hldEpi,
    ((BioFullFrame.ofNf ((((hfrP0.trans hfrP1).trans hfrP2).trans hfrOdd0).trans hfrInc0)).trans
      hfr1).trans (BioFullFrame.ofNf hfrEpi),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (hagL0.trans fun idx h => hag1 idx (by omega) (by omega)).trans hagEpi, ?_⟩
  have hprefA := addsub_prefold_add a7 b7
  have hprefS := addsub_prefold_sub a7 b7
  have hlimb0 := addsub_limb_step a0W b0W t0Init s0Init
  have hpres0 := addsub_step_pres im0 out (inp + 4#32) add0W sub0W 6 hoLo (by omega) hoAl
    (by omega) (by omega) (by rcases hrel with rfl | hlt | hgt <;> omega)
  dsimp only [v4_get0] at hadd6 hsub6
  rw [hpres0.1, hpres0.2] at hadd6 hsub6
  have hagEpiA : imemAgreeOutside im10 imFinal (out.toNat / 4 + 7) (out.toNat / 4 + 16) :=
    (imemAgree_wr _).trans
      (imemAgree_wr _)
  have hmidA : readWords imFinal (out + 4#32) 6 = readWords im10 (out + 4#32) 6 :=
    readWords_eq_agree hagEpiA
  have hag1' : ∀ idx : BitVec 10,
      (idx.toNat < out.toNat / 4 + 1 ∨ out.toNat / 4 + 7 ≤ idx.toNat) →
      (idx.toNat < out.toNat / 4 + 9 ∨ out.toNat / 4 + 15 ≤ idx.toNat) →
      im10.readWord idx = imL0.readWord idx := fun idx h1 h2 => hag1 idx (by omega) (by omega)
  have h0A : imFinal.readWord (out.extractLsb' 2 10) = add0W := by
    rw [hagEpiA _ (Or.inl (by omega)), hag1' _ (by omega) (by omega),
      WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
      WordMem.readWord_writeWord_same]
  have h7A : imFinal.readWord ((out + 28#32).extractLsb' 2 10) = gpV + cout7 := by
    rw [WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
      WordMem.readWord_writeWord_same]
  have hmidB : readWords imFinal (out + 4#32 + 32#32) 6 = readWords im10 (out + 4#32 + 32#32) 6 :=
    by
    have hTo : (out + 4#32 + 32#32).toNat = out.toNat + 36 := by
      have := addr_add_toNat (a := out + 4#32) (k := 32) (by omega)
      omega
    rw [readWords_eq_of_agreeOutside
          (imemAgreeOutside_writeWord (lo := out.toNat / 4 + 15) (hi := out.toNat / 4 + 16)
            (by omega) (by omega) _) (by omega) (by omega) (Or.inl (by omega)),
        readWords_eq_of_agreeOutside
          (imemAgreeOutside_writeWord (lo := out.toNat / 4 + 7) (hi := out.toNat / 4 + 8)
            (by omega) (by omega) _) (by omega) (by omega) (Or.inr (by omega))]
  have h0B : imFinal.readWord ((out + 32#32).extractLsb' 2 10) = sub0W := by
    rw [WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
      WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
      hag1' _ (by omega) (by omega), WordMem.readWord_writeWord_same]
  have h7B : imFinal.readWord ((out + 60#32).extractLsb' 2 10) = tpV - bout7 :=
    WordMem.readWord_writeWord_same _ _ _
  have hdecomp8 : ∀ (im : Imem) (b : BitVec 32), b.toNat + 32 ≤ 0x1000 →
      limbs32Val (readWords im b 8) =
        (im.readWord (b.extractLsb' 2 10)).toNat +
        2 ^ 32 * limbs32Val (readWords im (b + 4#32) 6) +
        2 ^ 224 * (im.readWord ((b + 28#32).extractLsb' 2 10)).toNat := fun im b hb => by
    rw [readWords_append im b 7 1 hb, readWords_append im b 1 6 (by omega),
      limbs32Val_append, limbs32Val_append, List.length_append, readWords_length, readWords_length]
    simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hA8 := hdecomp8 im0 inp (by omega)
  have hB8 := hdecomp8 im0 (inp + 32#32) (by rw [addr_add_toNat (by omega)]; omega)
  have hS8 := hdecomp8 imFinal out (by omega)
  have hD8 := hdecomp8 imFinal (out + 32#32) (by rw [addr_add_toNat (by omega)]; omega)
  rw [bv32_add_comm_const inp 32#32 4#32, show inp + 32#32 + 28#32 = inp + 60#32 by grind] at hB8
  rw [h0A, hmidA, h7A] at hS8
  rw [bv32_add_comm_const out 32#32 4#32, show out + 32#32 + 28#32 = out + 60#32 by grind,
    h0B, hmidB, h7B] at hD8
  have hgpAdd : (gpV + cout7).toNat = gpV.toNat + cout7.toNat := by
    rw [BitVec.toNat_add]
    have h1 : gpV.toNat < 2 ^ 31 := hprefA.2.2.1
    omega
  have htpSub : ((tpV - bout7).toNat : Int) = (tpV.toNat : Int) - (bout7.toNat : Int) := by
    rw [BitVec.toNat_sub]
    have h1 : 2 ^ 31 ≤ tpV.toNat := hprefS.2.2.1
    have := tpV.isLt
    omega
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  dsimp only [v4_get0]
  constructor
  · have hEqA : limbs32Val (readWords imFinal out 8) + topAdd.toNat * p25519 =
        limbs32Val (readWords im0 inp 8) + limbs32Val (readWords im0 (inp + 32#32) 8) := by
      have h1 : t0Init.toNat = 19 * topAdd.toNat := hprefA.2.1
      have h2 : gpV.toNat + 2 ^ 31 * topAdd.toNat = a7.toNat + b7.toNat := hprefA.2.2.2
      have h3 : add0W.toNat + 2 ^ 32 * u5.toNat = a0W.toNat + b0W.toNat + t0Init.toNat :=
        hlimb0.2.2.1
      dsimp only [a0W, b0W, a7, b7] at h2 h3
      have h6 := hadd6
      rw [show (64 * 3 : Nat) = 192 from rfl, show (2 * 3 : Nat) = 6 from rfl] at h6
      rw [hS8, hA8, hB8, hgpAdd, hp]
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
          (a0W.toNat : Int) - (b0W.toNat : Int) - (s0Init.toNat : Int) := hlimb0.2.2.2
      dsimp only [a0W, b0W, a7, b7] at h2 h3
      have h6 := hsub6
      rw [show (64 * 3 : Nat) = 192 from rfl, show (2 * 3 : Nat) = 6 from rfl] at h6
      rw [hD8, hA8, hB8, hp]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      rw [htpSub]
      omega
    rw [hEqS, Int.mul_emod_left]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
