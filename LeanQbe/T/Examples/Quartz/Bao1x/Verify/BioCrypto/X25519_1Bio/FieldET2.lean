/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Fused Difference and `a24`-Accumulate `fe_e_t2` (`X25519_1Bio.FieldET2`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `fe_e_t2` (`0x003c`): single-pass b30-centered pre-fold computation of
`E ≡ AA - BB (mod p25519)` and `t2 ≡ AA + 121665 * E (mod p25519)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Arithmetic Lemmas -/

private theorem i64_7_w32 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := rfl
private theorem i64_a24 :
    (((30 : Int64).toBitVec.setWidth 32) <<< 12) + (-1215 : Int64).toBitVec.setWidth 32 =
      121665#32 := rfl

private theorem et2_prefold_sub (a7 b7 : BitVec 32) :
    let brw : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let qE := (brw <<< 1) - d7.ushiftRight 31 + 1#32
    let s0 := qE * 19#32
    let gp := 0x80000000#32 ||| d7
    qE.toNat ≤ 3 ∧ s0.toNat = 19 * qE.toNat ∧ 2 ^ 31 ≤ gp.toNat ∧
    (gp.toNat : Int) - 2 ^ 31 * (qE.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) := by
  intro brw d7 qE s0 gp
  have hb : (d7.toNat : Int) - 2 ^ 32 * (if a7.ult b7 then 1 else 0) =
      (a7.toNat : Int) - (b7.toNat : Int) := bv32_sub_borrow_eq a7 b7
  have hd := d7.isLt
  have hgp : gp.toNat = 2 ^ 31 + d7.toNat % 2 ^ 31 := bv32_or_hi31_toNat d7
  have hsh : (brw <<< 1).toNat = 2 * (if a7.ult b7 then 1 else 0) := by
    dsimp [brw]
    split <;> rfl
  have hqE : qE.toNat = 2 * (if a7.ult b7 then 1 else 0) + 1 - d7.toNat / 2 ^ 31 := by
    simp only [qE, BitVec.toNat_add, BitVec.toNat_sub, hsh, bv32_srli31_toNat,
      show (1#32 : BitVec 32).toNat = 1 from rfl]
    split <;> omega
  have hqELe : qE.toNat ≤ 3 := by
    rw [hqE]
    split <;> omega
  have hs0 : s0.toNat = 19 * qE.toNat := by
    simp only [s0, BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hqELe, hs0, by omega, ?_⟩
  rw [hqE, hgp]
  by_cases h : a7.ult b7 = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> omega

private theorem et2_prefold_t2 (a7 gp : BitVec 32) (hgp : 2 ^ 31 ≤ gp.toNat) :
    let prodLo := gp * 121665#32
    let prodHi := Kraken.RISCV.rvMulhu gp 121665#32
    let a4 := prodLo + a7
    let c0 : BitVec 32 := if a4.ult a7 then 1#32 else 0#32
    let top := ((prodHi + c0) <<< 1) + a4.ushiftRight 31
    let a4s := a4 <<< 1
    let negAddP := a4s.ushiftRight 31 + 0xffffffff#32
    let qT := top + negAddP
    let t0 := qT * 19#32
    let rem7 := a4s.ushiftRight 1 ||| (negAddP <<< 31)
    qT.toNat ≤ 243331 ∧ t0.toNat = 19 * qT.toNat ∧
    2 ^ 30 ≤ rem7.toNat ∧ rem7.toNat < 3 * 2 ^ 30 ∧
    rem7.toNat + 2 ^ 31 * qT.toNat = gp.toNat * 121665 + a7.toNat := by
  intro prodLo prodHi a4 c0 top a4s negAddP qT t0 rem7
  have hmul : prodLo.toNat + 2 ^ 32 * prodHi.toNat = gp.toNat * 121665 := by
    have := bv32_mul_mulhu_eq gp 121665#32
    rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at this
    exact this
  have hc0 : a4.toNat + 2 ^ 32 * c0.toNat = prodLo.toNat + a7.toNat := by
    rw [show c0.toNat = if a4.ult a7 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq prodLo a7
  have ha7 := a7.isLt
  have hgpLt := gp.isLt
  have ha4Lt := a4.isLt
  have hc0Le : c0.toNat ≤ 1 := by
    rw [show c0.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hhi : (prodHi + c0).toNat = prodHi.toNat + c0.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have htop : top.toNat = 2 * (prodHi + c0).toNat + a4.toNat / 2 ^ 31 := by
    dsimp only [top]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv32_srli31_toNat, hhi,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hcomb : a4.toNat + 2 ^ 32 * (prodHi + c0).toNat = gp.toNat * 121665 + a7.toNat := by omega
  have htopB : 121665 ≤ top.toNat ∧ top.toNat ≤ 243331 := by omega
  have hstrip : (a4s.ushiftRight 1).toNat = a4.toNat % 2 ^ 31 := bv32_strip_top_toNat a4
  have hb30 : (a4s.ushiftRight 31).toNat = (a4.toNat % 2 ^ 31) / 2 ^ 30 := bv32_bit30_toNat a4
  have hbCases : a4s.ushiftRight 31 = 0#32 ∨ a4s.ushiftRight 31 = 1#32 := by
    by_cases h0 : (a4s.ushiftRight 31).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by
        rw [show (1#32 : BitVec 32).toNat = 1 from rfl]
        omega))
  rcases hbCases with hb0 | hb1
  · have hloLt : a4.toNat % 2 ^ 31 < 2 ^ 30 := by
      have : (a4s.ushiftRight 31).toNat = 0 := by
        rw [hb0]
        rfl
      omega
    have hneg : negAddP = 0xffffffff#32 := by
      dsimp only [negAddP]
      rw [hb0]
      rfl
    have hrem : rem7.toNat = 2 ^ 31 + a4.toNat % 2 ^ 31 := by
      dsimp only [rem7]
      rw [hneg, show (0xffffffff#32 : BitVec 32) <<< 31 = 0x80000000#32 from rfl,
        BitVec.or_comm, bv32_or_hi31_toNat, hstrip, Nat.mod_eq_of_lt (by omega)]
    have hqT : qT.toNat = top.toNat - 1 := by
      dsimp only [qT]
      rw [hneg, BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
        show top.toNat + (2 ^ 32 - 1) = (top.toNat - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have ht0 : t0.toNat = 19 * qT.toNat := by
      dsimp only [t0]
      rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    clear_value prodLo prodHi a4 c0 top a4s negAddP qT t0 rem7
    omega
  · have hloGe : 2 ^ 30 ≤ a4.toNat % 2 ^ 31 := by
      have : (a4s.ushiftRight 31).toNat = 1 := by
        rw [hb1]
        rfl
      omega
    have hneg : negAddP = 0#32 := by
      dsimp only [negAddP]
      rw [hb1]
      rfl
    have hrem : rem7.toNat = a4.toNat % 2 ^ 31 := by
      dsimp only [rem7]
      rw [hneg, show (0#32 : BitVec 32) <<< 31 = 0#32 from rfl, BitVec.or_zero]
      exact hstrip
    have hqT : qT.toNat = top.toNat := by
      dsimp only [qT]
      rw [hneg, BitVec.add_zero]
    have ht0 : t0.toNat = 19 * qT.toNat := by
      dsimp only [t0]
      rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    clear_value prodLo prodHi a4 c0 top a4s negAddP qT t0 rem7
    omega

private theorem et2_step_limb (ai bi s0i t0i : BitVec 32) :
    let b1 : BitVec 32 := if ai.ult s0i then 1#32 else 0#32
    let tmp := ai - s0i
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0i
    let c1 : BitVec 32 := if a4.ult t0i then 1#32 else 0#32
    let t2i := ai + a4
    let c2 : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2 + c1 + pHi
    s0n.toNat ≤ 2 ∧ t0n.toNat ≤ 121666 ∧
    (ei.toNat : Int) =
      (ai.toNat : Int) - (bi.toNat : Int) - (s0i.toNat : Int) + 2 ^ 32 * (s0n.toNat : Int) ∧
    t2i.toNat + 2 ^ 32 * t0n.toNat = ai.toNat + 121665 * ei.toNat + t0i.toNat := by
  intro b1 tmp b2 ei s0n pLo pHi a4 c1 t2i c2 t0n
  have hb1 : (tmp.toNat : Int) - 2 ^ 32 * (b1.toNat : Int) = (ai.toNat : Int) - (s0i.toNat : Int) :=
    by
    rw [show (b1.toNat : Int) = if ai.ult s0i then 1 else 0 by dsimp [b1]; split <;> rfl]
    exact bv32_sub_borrow_eq ai s0i
  have hb2 : (ei.toNat : Int) - 2 ^ 32 * (b2.toNat : Int) = (tmp.toNat : Int) - (bi.toNat : Int) :=
    by
    rw [show (b2.toNat : Int) = if tmp.ult bi then 1 else 0 by dsimp [b2]; split <;> rfl]
    exact bv32_sub_borrow_eq tmp bi
  have hmul : pLo.toNat + 2 ^ 32 * pHi.toNat = ei.toNat * 121665 := by
    have := bv32_mul_mulhu_eq ei 121665#32
    rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at this
    exact this
  have heiLt := ei.isLt
  have hc1 : a4.toNat + 2 ^ 32 * c1.toNat = pLo.toNat + t0i.toNat := by
    rw [show c1.toNat = if a4.ult t0i then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq pLo t0i
  have hc2 : t2i.toNat + 2 ^ 32 * c2.toNat = ai.toNat + a4.toNat := by
    rw [show c2.toNat = if t2i.ult a4 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq ai a4
  have hb1L : b1.toNat ≤ 1 := by
    rw [show b1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hb2L : b2.toNat ≤ 1 := by
    rw [show b2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hc1L : c1.toNat ≤ 1 := by
    rw [show c1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hc2L : c2.toNat ≤ 1 := by
    rw [show c2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hs0n : s0n.toNat = b2.toNat + b1.toNat := by
    simp only [s0n, BitVec.toNat_add]
    omega
  have ht0n : t0n.toNat = c2.toNat + c1.toNat + pHi.toNat := by
    have h12 : (c2 + c1).toNat = c2.toNat + c1.toNat := by
      rw [BitVec.toNat_add]
      omega
    dsimp only [t0n]
    rw [BitVec.toNat_add, h12]
    omega
  clear_value b1 tmp b2 ei s0n pLo pHi a4 c1 t2i c2 t0n
  omega

/-! ## Decoded Straight-Line Blocks for `fe_e_t2` (`0x003c..0x00e2`) -/

private noncomputable def et2Pro1Ops : List (Nat × MiniOp × Nat) :=
  [(60, .lw .x13 .x11 28, 2), (62, .lw .x14 .x11 60, 2),
   (64, .bin .sltu .x8 .x13 .x14, 4), (68, .bin .sub .x15 .x13 .x14, 4),
   (72, .imm .srli .x9 .x15 31, 4), (76, .imm .slli .x8 .x8 1, 2),
   (78, .bin .sub .x8 .x8 .x9, 2), (80, .imm .addi .x8 .x8 1, 2)]

private noncomputable def et2Pro2Ops : List (Nat × MiniOp × Nat) :=
  [(82, .imm .addi .x9 .x0 19, 2), (84, .bin .mul .x8 .x8 .x9, 4),
   (88, .imm .lui .x3 .x0 524288, 4), (92, .bin .or .x3 .x3 .x15, 4),
   (96, .imm .lui .x26 .x0 30, 2), (98, .imm .addi .x12 .x0 7, 2),
   (100, .imm .addi .x26 .x26 (-1215), 4), (104, .bin .mul .x14 .x3 .x26, 4)]

private noncomputable def et2Pro3Ops : List (Nat × MiniOp × Nat) :=
  [(108, .bin .mulhu .x5 .x3 .x26, 4), (112, .bin .add .x14 .x14 .x13, 4),
   (116, .bin .sltu .x15 .x14 .x13, 4), (120, .bin .add .x5 .x5 .x15, 2),
   (122, .imm .slli .x5 .x5 1, 2), (124, .imm .srli .x15 .x14 31, 4),
   (128, .bin .add .x5 .x5 .x15, 2), (130, .imm .slli .x14 .x14 1, 2)]

private noncomputable def et2Pro4Ops : List (Nat × MiniOp × Nat) :=
  [(132, .imm .srli .x15 .x14 31, 4), (136, .imm .addi .x15 .x15 (-1), 2),
   (138, .bin .add .x5 .x5 .x15, 2), (140, .bin .mul .x5 .x5 .x9, 4),
   (144, .imm .srli .x14 .x14 1, 2), (146, .imm .slli .x15 .x15 31, 2),
   (148, .bin .or .x14 .x14 .x15, 2), (150, .bin .add .x4 .x0 .x14, 2)]

private noncomputable def et2Loop1Ops : List (Nat × MiniOp × Nat) :=
  [(152, .lw .x13 .x11 0, 2), (154, .lw .x14 .x11 32, 2),
   (156, .bin .sltu .x9 .x13 .x8, 4), (160, .bin .sub .x15 .x13 .x8, 4),
   (164, .bin .sltu .x8 .x15 .x14, 4), (168, .bin .sub .x15 .x15 .x14, 2),
   (170, .sw .x15 .x10 32, 2)]

private noncomputable def et2Loop2Ops : List (Nat × MiniOp × Nat) :=
  [(172, .bin .mul .x14 .x15 .x26, 4), (176, .bin .mulhu .x15 .x15 .x26, 4),
   (180, .bin .add .x8 .x8 .x9, 2), (182, .bin .add .x14 .x14 .x5, 2),
   (184, .bin .sltu .x7 .x14 .x5, 4), (188, .bin .add .x13 .x13 .x14, 2),
   (190, .sw .x13 .x10 0, 2)]

private noncomputable def et2Loop3Ops : List (Nat × MiniOp × Nat) :=
  [(192, .bin .sltu .x5 .x13 .x14, 4), (196, .bin .add .x5 .x5 .x7, 2),
   (198, .bin .add .x5 .x5 .x15, 2), (200, .imm .addi .x10 .x10 4, 2),
   (202, .imm .addi .x11 .x11 4, 2), (204, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def et2EpiOps : List (Nat × MiniOp × Nat) :=
  [(208, .bin .add .x13 .x0 .x3, 2), (210, .bin .sub .x13 .x13 .x8, 2),
   (212, .bin .mul .x8 .x8 .x26, 4), (216, .sw .x13 .x10 32, 2),
   (218, .bin .add .x14 .x0 .x4, 2), (220, .bin .add .x14 .x14 .x5, 2),
   (222, .bin .sub .x14 .x14 .x8, 2), (224, .sw .x14 .x10 0, 2)]

private theorem et2Pro1_dec : decodeSLBlock 0x3c 8 = some et2Pro1Ops := by decide
private theorem et2Pro2_dec : decodeSLBlock 0x52 8 = some et2Pro2Ops := by decide
private theorem et2Pro3_dec : decodeSLBlock 0x6c 8 = some et2Pro3Ops := by decide
private theorem et2Pro4_dec : decodeSLBlock 0x84 8 = some et2Pro4Ops := by decide
private theorem et2Loop1_dec : decodeSLBlock 0x98 7 = some et2Loop1Ops := by decide
private theorem et2Loop2_dec : decodeSLBlock 0xac 7 = some et2Loop2Ops := by decide
private theorem et2Loop3_dec : decodeSLBlock 0xc0 6 = some et2Loop3Ops := by decide
private theorem et2Epi_dec : decodeSLBlock 0xd0 8 = some et2EpiOps := by decide

private theorem et2_step_pres (im : Imem) (oa ia t2W eW : BitVec 32) (j : Nat)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 36 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 4 * j + 32 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0)
    (hsep : (oa + 4#32 = ia ∧ 4 * j ≤ 28) ∨ oa.toNat + 36 ≤ ia.toNat ∨
      ia.toNat + 32 + 4 * j ≤ oa.toNat) :
    let im' := (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW).writeWord
      (oa.extractLsb' 2 10) t2W
    readWords im' ia j = readWords im ia j ∧
    readWords im' (ia + 32#32) j = readWords im (ia + 32#32) j := by
  have ho32 := addr_add_toNat (a := oa) (k := 32) (by omega)
  have hi32 := addr_add_toNat (a := ia) (k := 32) (by omega)
  have hidx0 := addr_wordIdx_toNat (a := oa) (by omega)
  have hidx8 : ((oa + 32#32).extractLsb' 2 10).toNat = oa.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32]
    omega
  have hag0 : imemAgreeOutside im (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW)
      (oa.toNat / 4 + 8) (oa.toNat / 4 + 9) := imemAgree_wr _
  have hag1 : imemAgreeOutside (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW)
      ((im.writeWord ((oa + 32#32).extractLsb' 2 10) eW).writeWord (oa.extractLsb' 2 10) t2W)
      (oa.toNat / 4) (oa.toNat / 4 + 1) := imemAgree_wr _
  have hiaCase : (ia.toNat = oa.toNat + 4 ∧ 4 * j ≤ 28) ∨ oa.toNat + 36 ≤ ia.toNat ∨
      ia.toNat + 32 + 4 * j ≤ oa.toNat := by
    rcases hsep with ⟨rfl, h⟩ | h | h
    · exact Or.inl ⟨addr_add_toNat (by omega), h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact ⟨by rw [readWords_eq_agree hag1,
              readWords_eq_agree hag0],
         by rw [readWords_eq_agree hag1,
              readWords_eq_agree hag0]⟩

/-! ## Single-Iteration Helper & Loop Helper for `.Let2_loop` (`0x0098..0x00ce`) -/

@[expose] public section

def et2IterPCs : List (BitVec 32) :=
  [0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
   0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
   0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32, 0x00ce#32]

def et2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => et2IterPCs ++ et2LoopPCs k

def feET2PCs : List (BitVec 32) :=
  [0x003c#32, 0x003e#32, 0x0040#32, 0x0044#32, 0x0048#32, 0x004c#32, 0x004e#32, 0x0050#32,
   0x0052#32, 0x0054#32, 0x0058#32, 0x005c#32, 0x0060#32, 0x0062#32, 0x0064#32, 0x0068#32,
   0x006c#32, 0x0070#32, 0x0074#32, 0x0078#32, 0x007a#32, 0x007c#32, 0x0080#32, 0x0082#32,
   0x0084#32, 0x0088#32, 0x008a#32, 0x008c#32, 0x0090#32, 0x0092#32, 0x0094#32, 0x0096#32] ++
  et2LoopPCs 7 ++
  [0x00d0#32, 0x00d2#32, 0x00d4#32, 0x00d8#32, 0x00da#32, 0x00dc#32, 0x00de#32, 0x00e0#32,
   0x00e2#32]

end

private theorem v4_set_set0 {α : Type} (v : Vec4 α) (a b : α) :
    (v.set 0 a).set 0 b = v.set 0 b := by
      rcases v with ⟨_, _, _, _⟩
      rfl

private theorem et2_loop_body {c : BioCoreState} {sh : BioSharedState} {t0 s0 oa ia : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0098#32) (ht0 : c.regs.X5 = t0) (hs0 : c.regs.X8 = s0)
    (ha0 : c.regs.X10 = oa) (ha1 : c.regs.X11 = ia) (hgm : c.gpioMask = 121665#32)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 36 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 36 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0) :
    let im0 := sh.imems.get 0
    let ai := im0.readWord (ia.extractLsb' 2 10)
    let bi := im0.readWord ((ia + 32#32).extractLsb' 2 10)
    let b1 : BitVec 32 := if ai.ult s0 then 1#32 else 0#32
    let tmp := ai - s0
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0
    let c1 : BitVec 32 := if a4.ult t0 then 1#32 else 0#32
    let t2i := ai + a4
    let c2 : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2 + c1 + pHi
    let im1' := (im0.writeWord ((oa + 32#32).extractLsb' 2 10) ei).writeWord
      (oa.extractLsb' 2 10) t2i
    let sh' := { sh with imems := sh.imems.set 0 im1' }
    ∃ x7' x9' x13' x14' x15',
      let c' := { c with pc := 0x00ce#32, regs := { c.regs with
        X5 := t0n, X7 := x7', X8 := s0n, X9 := x9', X10 := oa + 4#32, X11 := ia + 4#32,
        X12 := c.regs.X12 + 0xffffffff#32, X13 := x13', X14 := x14', X15 := x15' } }
      BioExecPCs
        [0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
         0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
         0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32]
        c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' := by
  subst ht0 hs0 ha0 ha1
  have ho32 := addr_add_toNat (a := c.regs.X10) (k := 32) (by omega)
  have hi32 := addr_add_toNat (a := c.regs.X11) (k := 32) (by omega)
  obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 7 0x0098 et2Loop1Ops c sh
    et2Loop1_dec hload hnt hnp hpc (by
      sl_dsimp [et2Loop1Ops]
      rw [i64_0_w32, i64_32_w32, BitVec.add_zero]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
        ⟨by omega, by omega, by omega⟩, trivial⟩)
  sl_dsimp [et2Loop1Ops] at hex1 hld1 hfr1
  simp only [hpc, i64_0_w32, i64_32_w32, BitVec.add_zero] at hex1 hld1 hfr1
  rw [show ((0x0098#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32) = 0x00ac#32
    from rfl] at hex1
  let im0 := sh.imems.get 0
  let ai := im0.readWord (c.regs.X11.extractLsb' 2 10)
  let bi := im0.readWord ((c.regs.X11 + 32#32).extractLsb' 2 10)
  let b1 : BitVec 32 := if ai.ult c.regs.X8 then 1#32 else 0#32
  let tmp := ai - c.regs.X8
  let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
  let ei := tmp - bi
  let c1 := { c with pc := 0x00ac#32, regs := { c.regs with
    X8 := b2, X9 := b1, X13 := ai, X14 := bi, X15 := ei } }
  let sh1 :=
    { sh with imems := sh.imems.set 0 (im0.writeWord ((c.regs.X10 + 32#32).extractLsb' 2 10) ei) }
  obtain ⟨hex2, hld2, hfr2, _, _⟩ := bioExecPCs_of_slBlock 7 0x00ac et2Loop2Ops c1 sh1
    et2Loop2_dec hld1 hnt hnp rfl (by
      sl_dsimp [et2Loop2Ops, c1]
      rw [i64_0_w32, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨by omega, by omega, by omega⟩, trivial⟩)
  sl_dsimp [et2Loop2Ops, c1, sh1] at hex2 hld2 hfr2
  simp only [i64_0_w32, BitVec.add_zero, Vec4.get_set_same, v4_set_set0] at hex2 hld2 hfr2
  rw [show ei * c.gpioMask = ei * 121665#32 by rw [hgm]] at hex2 hld2 hfr2
  rw [show Kraken.RISCV.rvMulhu ei c.gpioMask = Kraken.RISCV.rvMulhu ei 121665#32 by rw [hgm]]
    at hex2
  rw [show ((0x00ac#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) = 0x00c0#32
    from rfl] at hex2
  let pHi := Kraken.RISCV.rvMulhu ei 121665#32
  let a4 := ei * 121665#32 + c.regs.X5
  let c1b : BitVec 32 := if a4.ult c.regs.X5 then 1#32 else 0#32
  let t2i := ai + a4
  let c2 := { c with pc := 0x00c0#32, regs := { c.regs with
    X7 := c1b, X8 := b2 + b1, X9 := b1, X13 := t2i, X14 := a4, X15 := pHi } }
  let sh2 := { sh with imems := (sh.imems.set 0
      ((im0.writeWord ((c.regs.X10 + 32#32).extractLsb' 2 10) ei).writeWord
        (c.regs.X10.extractLsb' 2 10) t2i)) }
  obtain ⟨hex3, hld3, hfr3, _, _⟩ := bioExecPCs_of_slBlock 6 0x00c0 et2Loop3Ops c2 sh2
    et2Loop3_dec hld2 hnt hnp rfl (by repeat constructor)
  sl_dsimp [et2Loop3Ops, c2, sh2] at hex3 hld3 hfr3
  simp only [i64_4_w32, i64_m1_w32] at hex3 hld3 hfr3
  rw [show ((0x00c0#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x00ce#32
    from rfl] at hex3
  exact ⟨_, _, _, _, _, (hex1.trans hex2).trans hex3, hld3, ⟨rfl, (hfr1.trans hfr2).trans hfr3⟩⟩

private theorem et2_loop_aux (k : Nat) (oa ia t0in s0in gpV tpV : BitVec 32)
    (ck : BioCoreState) (shk : BioSharedState) (hk0 : 0 < k) (hk7 : k ≤ 7)
    (hload : x25519Loaded shk) (hnt : ck.trapped = false) (hnp : ck.pendingWb = none)
    (hpc : ck.pc = 0x0098#32) (hgp : ck.regs.X3 = gpV) (htp : ck.regs.X4 = tpV)
    (ht0 : ck.regs.X5 = t0in) (hs0 : ck.regs.X8 = s0in)
    (ha0 : ck.regs.X10 = oa) (ha1 : ck.regs.X11 = ia) (ha2 : ck.regs.X12 = BitVec.ofNat 32 k)
    (hgm : ck.gpioMask = 121665#32)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 4 * k + 32 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 4 * k + 32 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0)
    (hsep : oa = ia ∨ oa.toNat + 4 * k + 32 ≤ ia.toNat ∨ ia.toNat + 4 * k + 32 ≤ oa.toNat) :
    ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (t0out s0out : BitVec 32),
      BioExecPCs (et2LoopPCs k) ck shk c1 sh1 ∧
      x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x00d0#32 ∧
      c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
      c1.regs.X3 = gpV ∧ c1.regs.X4 = tpV ∧ c1.regs.X5 = t0out ∧ c1.regs.X8 = s0out ∧
      c1.regs.X10 = oa + BitVec.ofNat 32 (4 * k) ∧
      c1.gpioMask = 121665#32 ∧ c1.eventMask = ck.eventMask ∧
      (∀ idx : BitVec 10,
        (idx.toNat < oa.toNat / 4 ∨ oa.toNat / 4 + k ≤ idx.toNat) →
        (idx.toNat < oa.toNat / 4 + 8 ∨ oa.toNat / 4 + 8 + k ≤ idx.toNat) →
        (sh1.imems.get 0).readWord idx = (shk.imems.get 0).readWord idx) ∧
      s0out.toNat ≤ 2 ∧ t0out.toNat ≤ 121666 ∧
      (limbs32Val (readWords (sh1.imems.get 0) (oa + 32#32) k) : Int) =
        (limbs32Val (readWords (shk.imems.get 0) ia k) : Int) -
        (limbs32Val (readWords (shk.imems.get 0) (ia + 32#32) k) : Int) -
        (s0in.toNat : Int) + (2 ^ (32 * k) : Int) * (s0out.toNat : Int) ∧
      limbs32Val (readWords (sh1.imems.get 0) oa k) + 2 ^ (32 * k) * t0out.toNat =
        limbs32Val (readWords (shk.imems.get 0) ia k) +
        121665 * limbs32Val (readWords (sh1.imems.get 0) (oa + 32#32) k) + t0in.toNat := by
  induction k generalizing oa ia t0in s0in ck shk with
  | zero => omega
  | succ m ih =>
    obtain ⟨z7, z9, z13, z14, z15, hexB, hldB, hfrB⟩ := et2_loop_body hload hnt hnp hpc ht0 hs0
      ha0 ha1 hgm hoLo (by omega) hoAl (by omega) hiAl
    let jm0 := shk.imems.get 0
    let ai := jm0.readWord (ia.extractLsb' 2 10)
    let bi := jm0.readWord ((ia + 32#32).extractLsb' 2 10)
    let b1 : BitVec 32 := if ai.ult s0in then 1#32 else 0#32
    let tmp := ai - s0in
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0in
    let c1b : BitVec 32 := if a4.ult t0in then 1#32 else 0#32
    let t2i := ai + a4
    let c2b : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2b + c1b + pHi
    let imB := (jm0.writeWord ((oa + 32#32).extractLsb' 2 10) ei).writeWord
      (oa.extractLsb' 2 10) t2i
    have hArith := et2_step_limb ai bi s0in t0in
    rw [ha2, bv32_sub1] at hexB
    have hexIter := hexB.trans (bioExecPCs_br 0x00ce 1 .x12 .x0 (-54) 2 0x0098#32 0x00d0#32
      hldB (by exact hnt) (by exact hnp) rfl)
    dsimp only [getSReg, BioRegs.get] at hexIter
    have ho32To := addr_add_toNat (a := oa) (k := 32) (by omega)
    let idx0 := oa.extractLsb' 2 10
    let idx8 := (oa + 32#32).extractLsb' 2 10
    have hi0N : idx0.toNat = oa.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hi8N : idx8.toNat = oa.toNat / 4 + 8 := by
      rw [addr_wordIdx_toNat (by omega), ho32To]
      omega
    have hne08 : idx0 ≠ idx8 := fun h => by
      have := congrArg BitVec.toNat h
      omega
    have hfrB' : ∀ idx : BitVec 10, idx ≠ idx0 → idx ≠ idx8 → imB.readWord idx = jm0.readWord idx :=
      fun idx h0 h8 => by
        rw [WordMem.readWord_writeWord_ne _ h0.symm, WordMem.readWord_writeWord_ne _ h8.symm]
    have hrd0 : imB.readWord idx0 = t2i := WordMem.readWord_writeWord_same _ _ _
    have hrd8 : imB.readWord idx8 = ei := by
      rw [WordMem.readWord_writeWord_ne _ hne08, WordMem.readWord_writeWord_same]
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexIter
      refine ⟨_, _, t0n, s0n, hexIter, hldB, hfrB, hnt, hnp, rfl, rfl, rfl, hgp, htp, rfl, rfl,
        rfl, hgm, rfl,
        fun idx h1 h2 => by
          rw [Vec4.get_set_same]
          exact hfrB' idx (fun h => by subst h; omega) (fun h => by subst h; omega),
        hArith.1, hArith.2.1, ?_, ?_⟩
      · simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero, Vec4.get_set_same]
        rw [show imB.readWord ((oa + 32#32).extractLsb' 2 10) = ei from hrd8]
        exact hArith.2.2.1
      · simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero, Vec4.get_set_same]
        rw [show imB.readWord (oa.extractLsb' 2 10) = t2i from hrd0,
          show imB.readWord ((oa + 32#32).extractLsb' 2 10) = ei from hrd8]
        exact hArith.2.2.2
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexIter
      have ho4To := addr_add_toNat (a := oa) (k := 4) (by omega)
      have hi4To := addr_add_toNat (a := ia) (k := 4) (by omega)
      obtain ⟨cR, shR, t0R, s0R, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgpR, htpR,
        ht0R, hs0R, ha0R, hgmR, hemR, hagR, hs0LeR, ht0LeR, hER, hTR⟩ :=
        ih (oa + 4#32) (ia + 4#32) t0n s0n
          { ck with pc := 0x0098#32, regs := { ck.regs with
              X5 := t0n, X7 := z7, X8 := s0n, X9 := z9, X10 := oa + 4#32, X11 := ia + 4#32,
              X12 := BitVec.ofNat 32 (m' + 1), X13 := z13, X14 := z14, X15 := z15 } }
          { shk with imems := shk.imems.set 0 imB }
          (by omega) (by omega) hldB hnt hnp rfl hgp htp
          rfl rfl rfl rfl rfl hgm (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rcases hsep with rfl | hlt | hgt <;> simp_all <;> omega)
      have hpres := et2_step_pres jm0 oa (ia + 4#32) t2i ei (m' + 1) hoLo (by omega) hoAl
        (by omega) (by omega) (by rcases hsep with rfl | hlt | hgt <;> simp_all <;> omega)
      have hagR' : ∀ idx : BitVec 10,
          (idx.toNat < oa.toNat / 4 + 1 ∨ oa.toNat / 4 + (m' + 2) ≤ idx.toNat) →
          (idx.toNat < oa.toNat / 4 + 9 ∨ oa.toNat / 4 + 8 + (m' + 2) ≤ idx.toNat) →
          (shR.imems.get 0).readWord idx = imB.readWord idx := fun idx h1 h2 => by
        simpa only [Vec4.get_set_same] using hagR idx (by omega) (by omega)
      have ha0Eq : oa + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
          oa + BitVec.ofNat 32 (4 * (m' + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
      have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
      simp only [Vec4.get_set_same] at hER hTR
      rw [hpres.1] at hER hTR
      rw [hpres.2] at hER
      refine ⟨cR, shR, t0R, s0R, hexIter.trans hexR, hldR, hfrB.trans hfrR, hntR, hnpR, hpcR,
        hraR, hspR, hgpR, htpR, ht0R, hs0R, ha0R.trans ha0Eq, hgmR, hemR,
        fun idx h1 h2 => (hagR' idx (by omega) (by omega)).trans
          (hfrB' idx (fun h => by subst h; omega) (fun h => by subst h; omega)),
        hs0LeR, ht0LeR, ?_, ?_⟩
      · change (limbs32Val ((shR.imems.get 0).readWord idx8 ::
            readWords (shR.imems.get 0) (oa + 32#32 + 4#32) (m' + 1)) : Int) =
          (limbs32Val (ai :: readWords jm0 (ia + 4#32) (m' + 1)) : Int) -
          (limbs32Val (bi :: readWords jm0 (ia + 32#32 + 4#32) (m' + 1)) : Int) -
          (s0in.toNat : Int) + (2 ^ (32 * (m' + 2)) : Int) * (s0R.toNat : Int)
        rw [hoa32p4, hia32p4, hagR' idx8 (by omega) (by omega), hrd8]
        simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        have hE0 := hArith.2.2.1
        rw [hER, show (2 ^ (32 * (m' + 2)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) by
          rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Int.pow_add]]
        grind
      · change limbs32Val ((shR.imems.get 0).readWord idx0 ::
            readWords (shR.imems.get 0) (oa + 4#32) (m' + 1)) +
            2 ^ (32 * (m' + 2)) * t0R.toNat =
          limbs32Val (ai :: readWords jm0 (ia + 4#32) (m' + 1)) +
          121665 * limbs32Val ((shR.imems.get 0).readWord idx8 ::
            readWords (shR.imems.get 0) (oa + 32#32 + 4#32) (m' + 1)) + t0in.toNat
        rw [hoa32p4, hagR' idx0 (by omega) (by omega), hagR' idx8 (by omega) (by omega),
          hrd0, hrd8]
        simp only [limbs32Val]
        have hT0 : t2i.toNat + 2 ^ 32 * t0n.toNat = ai.toNat + 121665 * ei.toNat + t0in.toNat :=
          hArith.2.2.2
        rw [show 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) by
          rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add],
          Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hTR]
        omega

/-! ## Public Specification of `fe_e_t2` (`0x003c`) -/

@[expose] public section

theorem fe_e_t2_spec {c : BioCoreState} {sh : BioSharedState} {out inp : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x003c#32) (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = inp)
    (hoLo : 0x0F10 ≤ out.toNat) (hoHi : out.toNat + 64 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hiHi : inp.toNat + 64 ≤ 0x1000) (hiAl : inp.toNat % 4 = 0)
    (hrel : out = inp ∨ out.toNat + 64 ≤ inp.toNat ∨ inp.toNat + 64 ≤ out.toNat) :
    ∃ c' sh',
      BioExecPCs feET2PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = 121665#32 ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 16) ∧
      let AA := limbs32Val (readWords (sh.imems.get 0) inp 8)
      let BB := limbs32Val (readWords (sh.imems.get 0) (inp + 32#32) 8)
      let T2 := limbs32Val (readWords (sh'.imems.get 0) out 8)
      let E := limbs32Val (readWords (sh'.imems.get 0) (out + 32#32) 8)
      ((E : Int) - ((AA : Int) - (BB : Int))) % p25519 = 0 ∧
      T2 % p25519 = (AA + 121665 * E) % p25519 := by
  have hi28 := addr_add_toNat (a := inp) (k := 28) (by omega)
  have hi60 := addr_add_toNat (a := inp) (k := 60) (by omega)
  let im0 := sh.imems.get 0
  obtain ⟨hexP1, hldP1, _, hntP1, hnpP1⟩ := bioExecPCs_of_slBlock 8 0x003c et2Pro1Ops c sh
    et2Pro1_dec hload hnt hnp hpc (by
      sl_dsimp [et2Pro1Ops]
      rw [ha1, i64_28_w32, i64_60_w32]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  sl_dsimp [et2Pro1Ops] at hexP1 hldP1 hntP1 hnpP1
  simp only [hpc, ha1, i64_28_w32, i64_60_w32, i64_1_nat, i64_31_nat,
    i64_1_w32] at hexP1 hldP1 hntP1 hnpP1
  rw [show ((0x003c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0052#32 from rfl] at hexP1
  let a7 := im0.readWord ((inp + 28#32).extractLsb' 2 10)
  let b7 := im0.readWord ((inp + 60#32).extractLsb' 2 10)
  let brw : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
  let d7 := a7 - b7
  let qE := (brw <<< 1) - d7.ushiftRight 31 + 1#32
  let s0Init := qE * 19#32
  let gpV := 0x80000000#32 ||| d7
  let a4 := gpV * 121665#32 + a7
  let top := ((Kraken.RISCV.rvMulhu gpV 121665#32 +
    if a4.ult a7 then 1#32 else 0#32) <<< 1) + a4.ushiftRight 31
  let negAddP := (a4 <<< 1).ushiftRight 31 + 0xffffffff#32
  let qT := top + negAddP
  let t0Init := qT * 19#32
  let rem7 := (a4 <<< 1).ushiftRight 1 ||| (negAddP <<< 31)
  let cP1 := { c with pc := 0x0052#32, regs := { c.regs with
    X8 := qE, X9 := d7.ushiftRight 31, X11 := inp, X13 := a7, X14 := b7, X15 := d7 } }
  obtain ⟨hexP2, hldP2, _, _, _⟩ := bioExecPCs_of_slBlock 8 0x0052 et2Pro2Ops cP1 sh
    et2Pro2_dec hldP1 hnt hnp rfl (by repeat constructor)
  sl_dsimp [et2Pro2Ops, cP1] at hexP2 hldP2
  simp only [i64_19_w32, i64_7_w32, i64_lui80000, i64_a24, BitVec.zero_add] at hexP2 hldP2
  rw [show ((0x0052#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32) =
    0x006c#32 from rfl] at hexP2
  let cP2 := { c with pc := 0x006c#32, gpioMask := 121665#32, regs := { c.regs with
    X3 := gpV, X8 := s0Init, X9 := 19#32, X11 := inp, X12 := 7#32, X13 := a7,
    X14 := gpV * 121665#32, X15 := d7 } }
  obtain ⟨hexP3, hldP3, _, _, _⟩ := bioExecPCs_of_slBlock 8 0x006c et2Pro3Ops cP2 sh
    et2Pro3_dec hldP2 hnt hnp rfl (by repeat constructor)
  sl_dsimp [et2Pro3Ops, cP2] at hexP3 hldP3
  simp only [i64_1_nat, i64_31_nat] at hexP3 hldP3
  rw [show ((0x006c#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x0084#32 from rfl] at hexP3
  let cP3 := { c with pc := 0x0084#32, gpioMask := 121665#32, regs := { c.regs with
    X3 := gpV, X5 := top, X8 := s0Init, X9 := 19#32, X11 := inp, X12 := 7#32, X13 := a7,
    X14 := a4 <<< 1, X15 := a4.ushiftRight 31 } }
  obtain ⟨hexP4, hldP4, _, _, _⟩ := bioExecPCs_of_slBlock 8 0x0084 et2Pro4Ops cP3 sh
    et2Pro4_dec hldP3 hnt hnp rfl (by repeat constructor)
  sl_dsimp [et2Pro4Ops, cP3] at hexP4 hldP4
  simp only [i64_1_nat, i64_31_nat, i64_m1_w32, BitVec.zero_add] at hexP4 hldP4
  rw [show ((0x0084#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0098#32 from rfl] at hexP4
  let cP4 := { c with pc := 0x0098#32, gpioMask := 121665#32, regs := { c.regs with
    X3 := gpV, X4 := rem7, X5 := t0Init, X8 := s0Init, X9 := 19#32, X11 := inp, X12 := 7#32,
    X13 := a7, X14 := rem7, X15 := negAddP <<< 31 } }
  obtain ⟨cL, shL, t0Out, s0Out, hexL, hldL, hfrL, hntL, hnpL, hpcL, hraL, hspL, hgpL, htpL,
    ht0L, hs0L, ha0L, hgmL, hemL, hagL, hs0Le, ht0Le, hEL, hTL⟩ :=
    et2_loop_aux 7 out inp t0Init s0Init gpV rem7 cP4 sh (by decide) (by decide) hldP4
      hnt hnp rfl rfl rfl rfl rfl ha0 rfl rfl rfl hoLo (by omega) hoAl (by omega) hiAl
      (by rcases hrel with rfl | hlt | hgt <;> simp_all <;> omega)
  have ho60Eq : out + 28#32 + 32#32 = out + 60#32 := by grind
  have ho28To := addr_add_toNat (a := out) (k := 28) (by omega)
  have ho60To := addr_add_toNat (a := out) (k := 60) (by omega)
  rw [show out + BitVec.ofNat 32 (4 * 7) = out + 28#32 from rfl] at ha0L
  obtain ⟨hexEpi, hldEpi, hfrEpi, hntEpi, hnpEpi⟩ := bioExecPCs_of_slBlock 8 0x00d0 et2EpiOps cL shL
    et2Epi_dec hldL hntL hnpL hpcL (by
      sl_dsimp [et2EpiOps]
      rw [ha0L, i64_0_w32, i64_32_w32, BitVec.add_zero, ho60Eq]
      exact ⟨trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
        trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial⟩)
  sl_dsimp [et2EpiOps] at hexEpi hldEpi hfrEpi hntEpi hnpEpi
  simp only [hpcL, hgpL, htpL, ht0L, hs0L, ha0L, hgmL, i64_0_w32, i64_32_w32, BitVec.add_zero,
    BitVec.zero_add, ho60Eq, Vec4.get_set_same, v4_set_set0] at hexEpi hldEpi hfrEpi hntEpi hnpEpi
  rw [show ((0x00d0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x00e2#32 from rfl] at hexEpi
  have hexAll := (((((hexP1.trans hexP2).trans hexP3).trans hexP4).trans hexL).trans hexEpi).trans
    (bioExecPCs_ret0 0x00e2 hldEpi (by exact hntL) (by exact hnpL) rfl)
  rw [show ((((([0x003c#32, 0x003e#32, 0x0040#32, 0x0044#32, 0x0048#32, 0x004c#32, 0x004e#32,
    0x0050#32] ++ [0x0052#32, 0x0054#32, 0x0058#32, 0x005c#32, 0x0060#32, 0x0062#32, 0x0064#32,
    0x0068#32]) ++ [0x006c#32, 0x0070#32, 0x0074#32, 0x0078#32, 0x007a#32, 0x007c#32, 0x0080#32,
    0x0082#32]) ++ [0x0084#32, 0x0088#32, 0x008a#32, 0x008c#32, 0x0090#32, 0x0092#32, 0x0094#32,
    0x0096#32]) ++ et2LoopPCs 7) ++ [0x00d0#32, 0x00d2#32, 0x00d4#32, 0x00d8#32, 0x00da#32,
    0x00dc#32, 0x00de#32, 0x00e0#32]) ++ [0x00e2#32] = feET2PCs from rfl] at hexAll
  let imL0 := shL.imems.get 0
  let e7 := gpV - s0Out
  let t27 := rem7 + t0Out - s0Out * 121665#32
  let imE1 := imL0.writeWord ((out + 60#32).extractLsb' 2 10) e7
  let imFinal := imE1.writeWord ((out + 28#32).extractLsb' 2 10) t27
  have hi7N : ((out + 28#32).extractLsb' 2 10).toNat = out.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), ho28To]
    omega
  have hi15N : ((out + 60#32).extractLsb' 2 10).toNat = out.toNat / 4 + 15 := by
    rw [addr_wordIdx_toNat (by omega), ho60To]
    omega
  have hagE1 : imemAgreeOutside imL0 imE1 (out.toNat / 4 + 15) (out.toNat / 4 + 16) :=
    imemAgree_wr _
  have hagE2 : imemAgreeOutside imE1 imFinal (out.toNat / 4 + 7) (out.toNat / 4 + 8) :=
    imemAgree_wr _
  have hagL' : imemAgreeOutside im0 imL0 (out.toNat / 4) (out.toNat / 4 + 16) :=
    fun idx h => hagL idx (by omega) (by omega)
  refine ⟨_, _, hexAll, hldEpi, hfrL.trans ⟨rfl, hfrEpi⟩, hntEpi, hnpEpi,
    by dsimp only
       rw [hraL], hraL, hspL, rfl, hemL,
    by simpa only [Vec4.get_set_same] using hagL'.trans (hagE1.widen.trans hagE2.widen), ?_⟩
  rcases et2_prefold_sub a7 b7 with ⟨hqELe, hs0Eq, hgpGe, hEtop⟩
  rcases et2_prefold_t2 a7 gpV hgpGe with ⟨hqTLe, ht0Eq, hremGe, hremLt, hTtop⟩
  change qE.toNat ≤ 3 at hqELe
  change s0Init.toNat = 19 * qE.toNat at hs0Eq
  change 2 ^ 31 ≤ gpV.toNat at hgpGe
  change (gpV.toNat : Int) - 2 ^ 31 * (qE.toNat : Int) =
    (a7.toNat : Int) - (b7.toNat : Int) at hEtop
  change qT.toNat ≤ 243331 at hqTLe
  change t0Init.toNat = 19 * qT.toNat at ht0Eq
  change 2 ^ 30 ≤ rem7.toNat at hremGe
  change rem7.toNat < 3 * 2 ^ 30 at hremLt
  change rem7.toNat + 2 ^ 31 * qT.toNat = gpV.toNat * 121665 + a7.toNat at hTtop
  have ho32To := addr_add_toNat (a := out) (k := 32) (by omega)
  have hi32To := addr_add_toNat (a := inp) (k := 32) (by omega)
  have hT7 : readWords imFinal out 7 = readWords imL0 out 7 := by
    rw [readWords_eq_agree hagE2, readWords_eq_agree hagE1]
  have hE7 : readWords imFinal (out + 32#32) 7 = readWords imL0 (out + 32#32) 7 := by
    rw [readWords_eq_agree hagE2, readWords_eq_agree hagE1]
  have hE7w : imFinal.readWord ((out + 60#32).extractLsb' 2 10) = e7 := by
    rw [WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
      WordMem.readWord_writeWord_same]
  have hdecomp8 : ∀ (im : Imem) (b : BitVec 32), b.toNat + 32 ≤ 0x1000 →
      limbs32Val (readWords im b 8) = limbs32Val (readWords im b 7) +
        2 ^ 224 * (im.readWord ((b + 28#32).extractLsb' 2 10)).toNat := fun im b hb => by
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append im b 7 1 hb, limbs32Val_append,
      readWords_length]
    simp only [show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl, readWords, limbs32Val,
      Nat.mul_zero, Nat.add_zero]
  have hAA8 := hdecomp8 im0 inp (by omega)
  have hBB8 := hdecomp8 im0 (inp + 32#32) (by omega)
  have hT8 := hdecomp8 imFinal out (by omega)
  have hE8 := hdecomp8 imFinal (out + 32#32) (by omega)
  rw [show inp + 32#32 + 28#32 = inp + 60#32 by grind] at hBB8
  rw [hT7, show imFinal.readWord ((out + 28#32).extractLsb' 2 10) = t27 from
    WordMem.readWord_writeWord_same _ _ _] at hT8
  rw [show out + 32#32 + 28#32 = out + 60#32 by grind, hE7, hE7w] at hE8
  have he7Nat : e7.toNat = gpV.toNat - s0Out.toNat := by
    have := gpV.isLt
    change (gpV - s0Out).toNat = gpV.toNat - s0Out.toNat
    rw [BitVec.toNat_sub, show 2 ^ 32 - s0Out.toNat + gpV.toNat =
      (gpV.toNat - s0Out.toNat) + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hs0mulNat : (s0Out * 121665#32).toNat = 121665 * s0Out.toNat := by
    rw [BitVec.toNat_mul, show (121665#32 : BitVec 32).toNat = 121665 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have ht27Nat : t27.toNat = rem7.toNat + t0Out.toNat - 121665 * s0Out.toNat := by
    have hsum : (rem7 + t0Out).toNat = rem7.toNat + t0Out.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    change (rem7 + t0Out - s0Out * 121665#32).toNat = _
    rw [BitVec.toNat_sub, hsum, hs0mulNat,
      show 2 ^ 32 - 121665 * s0Out.toNat + (rem7.toNat + t0Out.toNat) =
        (rem7.toNat + t0Out.toNat - 121665 * s0Out.toNat) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [Vec4.get_set_same]
  dsimp only [im0, imL0] at hAA8 hBB8 hT8 hE8
  rw [show (32 * 7 : Nat) = 224 from rfl] at hEL hTL
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  dsimp only [a7, b7, im0] at hEtop hTtop
  constructor
  · have hEqE : (limbs32Val (readWords imFinal (out + 32#32) 8) : Int) -
        ((limbs32Val (readWords im0 inp 8) : Int) -
          (limbs32Val (readWords im0 (inp + 32#32) 8) : Int)) =
        (qE.toNat : Int) * (p25519 : Int) := by
      rw [hE8, hAA8, hBB8, hp]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, he7Nat]
      have : (2 ^ 32 : Int) * (gpV.toNat : Int) ≥ (2 ^ 32 : Int) * (s0Out.toNat : Int) := by omega
      omega
    rw [hEqE, Int.mul_emod_left]
  · have hEqT : limbs32Val (readWords imFinal out 8) + qT.toNat * p25519 =
        limbs32Val (readWords im0 inp 8) +
        121665 * limbs32Val (readWords imFinal (out + 32#32) 8) := by
      rw [hT8, hAA8, hE8, hp, ht27Nat, he7Nat]
      have : 2 ^ 224 * (rem7.toNat + 2 ^ 31 * qT.toNat) =
          2 ^ 224 * (gpV.toNat * 121665 + (im0.readWord ((inp + 28#32).extractLsb' 2 10)).toNat) :=
            by
        rw [hTtop]
      omega
    rw [← hEqT, Nat.add_mul_mod_self_right]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
