/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMaster

/-!
# Core 0 Fused Multiplier Modes (`P256.Verify4Bio.Core0MulModes`)

Exact `CoreIoExec` proofs for the 3 fused Core 0 Pair-A Master multiplier entry points in
`p256_mega_mul_c0.inc` & `p256_verify_mega_c0.S`:
1. `c0_fe_mul_2c_nodisp_mul3_master_exec` (`0x204`): `3 * montMul(a, b) mod P` strictly in `[0, P)`
   (verifying the Bug 3 fix: exits via `.Lcsub_p_reg` after `t0 * (2^256 - P)` fold).
2. `c0_fe_mul_2c_nodisp_subfifo_master_exec` (`0x208`): `(montMul(a, b) - pop8(F0)) mod P`.
3. `c0_fe_mul_2c_disp_subfifo_master_exec` (`0x20c`) & `c0_mul_subfifo_exec` (`0x7ac`):
   dispatched `(montMul(a, b) - pop8(F0)) mod P`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   imemAgreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Certified Instruction Blocks & Jump Certificates -/

private noncomputable def subfifoCsubOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x5c8, .bin .add .x8 .x8 .x5, 4), (0x5cc, .bin .sltu .x6 .x8 .x5, 4),
   (0x5d0, .bin .add .x9 .x9 .x6, 4), (0x5d4, .bin .sltu .x6 .x9 .x6, 4),
   (0x5d8, .bin .add .x3 .x3 .x6, 4), (0x5dc, .bin .sltu .x6 .x3 .x6, 4),
   (0x5e0, .bin .sub .x6 .x5 .x6, 4)]

private noncomputable def subfifoCsubOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x5e4, .bin .sltu .x13 .x4 .x6, 4), (0x5e8, .bin .sub .x4 .x4 .x6, 4),
   (0x5ec, .bin .sltu .x14 .x26 .x13, 4), (0x5f0, .bin .sub .x26 .x26 .x13, 4),
   (0x5f4, .bin .sltu .x13 .x27 .x14, 4), (0x5f8, .bin .sub .x27 .x27 .x14, 4),
   (0x5fc, .bin .add .x6 .x5 .x13, 4), (0x600, .bin .sltu .x13 .x11 .x6, 4),
   (0x604, .bin .sub .x11 .x11 .x6, 4), (0x608, .bin .sub .x5 .x5 .x13, 4),
   (0x60c, .bin .add .x12 .x12 .x5, 2)]

private noncomputable def subfifoPop0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x60e, .fifoPop .x14 0, 2), (0x610, .bin .sltu .x5 .x8 .x14, 4),
   (0x614, .bin .sub .x8 .x8 .x14, 4)]

private noncomputable def subfifoPop1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x618, .fifoPop .x14 0, 4), (0x61c, .bin .sltu .x15 .x9 .x5, 4),
   (0x620, .bin .sub .x9 .x9 .x5, 4), (0x624, .bin .sltu .x5 .x9 .x14, 4),
   (0x628, .bin .sub .x9 .x9 .x14, 4), (0x62c, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def subfifoPopRegOps (pc : Nat) (reg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc, .fifoPop .x14 0, 2), (pc + 2, .bin .sltu .x15 reg .x5, 4),
   (pc + 6, .bin .sub reg reg .x5, 4), (pc + 10, .bin .sltu .x5 reg .x14, 4),
   (pc + 14, .bin .sub reg reg .x14, 4), (pc + 18, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def subfifoAckOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6a6, .imm .addi .x13 .x0 0x40, 4), (0x6aa, .evSet .x13, 2)]

private noncomputable def mul3InitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6b0, .imm .addi .x7 .x14 0, 4), (0x6b4, .imm .addi .x15 .x0 3, 4),
   (0x6b8, .bin .mul .x13 .x8 .x15, 4), (0x6bc, .bin .mulhu .x5 .x8 .x15, 4),
   (0x6c0, .imm .addi .x8 .x13 0, 4)]

private noncomputable def mul3LimbOps (pc : Nat) (reg : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc, .bin .mul .x13 reg .x15, 4), (pc + 4, .bin .mulhu .x14 reg .x15, 4),
   (pc + 8, .bin .add .x13 .x13 .x5, 2), (pc + 10, .bin .add reg .x0 .x13, 2),
   (pc + 12, .bin .sltu .x5 .x13 .x5, 4), (pc + 16, .bin .add .x5 .x5 .x14, 4)]

private noncomputable def mul3FoldOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x750, .imm .slli .x13 .x7 1, 4), (0x754, .bin .add .x13 .x13 .x7, 4),
   (0x758, .bin .add .x5 .x5 .x13, 4), (0x75c, .bin .add .x8 .x8 .x5, 4),
   (0x760, .bin .sltu .x6 .x8 .x5, 4), (0x764, .bin .add .x9 .x9 .x6, 4),
   (0x768, .bin .sltu .x6 .x9 .x6, 4), (0x76c, .bin .add .x3 .x3 .x6, 4),
   (0x770, .bin .sltu .x6 .x3 .x6, 4), (0x774, .bin .sub .x6 .x5 .x6, 4)]

private noncomputable def mul3FoldOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x778, .bin .sltu .x13 .x4 .x6, 4), (0x77c, .bin .sub .x4 .x4 .x6, 4),
   (0x780, .bin .sltu .x14 .x26 .x13, 4), (0x784, .bin .sub .x26 .x26 .x13, 4),
   (0x788, .bin .sltu .x13 .x27 .x14, 4), (0x78c, .bin .sub .x27 .x27 .x14, 4),
   (0x790, .bin .add .x6 .x5 .x13, 4), (0x794, .bin .sltu .x13 .x11 .x6, 4),
   (0x798, .bin .sub .x11 .x11 .x6, 4), (0x79c, .bin .sub .x6 .x5 .x13, 4),
   (0x7a0, .bin .add .x12 .x12 .x6, 4), (0x7a4, .bin .sltu .x14 .x12 .x6, 4)]

private theorem cert_c0NodispMul3 :
    decodeMegaBlock 0 0x204 1 = some [(0x204, .imm .addi .x5 .x0 1, 2)] := by decide
private theorem cert_c0NodispMul3Jmp : checkJalAt 0 0x206 .x0 62 2 = true := by decide
private theorem cert_c0NodispSubfifo :
    decodeMegaBlock 0 0x208 1 = some [(0x208, .imm .addi .x5 .x0 2, 2)] := by decide
private theorem cert_c0NodispSubfifoJmp : checkJalAt 0 0x20a .x0 58 2 = true := by decide
private theorem cert_c0DispSubA :
    decodeMegaBlock 0 0x20c 8 = some (mDispOpsA 0x20c 0) := by decide
private theorem cert_c0DispSubB :
    decodeMegaBlock 0 0x228 8 = some (mDispOpsB 0x20c 0 6) := by decide
private theorem cert_c0DispSubNop :
    decodeMegaBlock 0 0x242 1 = some [(0x242, .nop, 2)] := by decide
private theorem cert_c0MulSubfifoJmp : checkJalAt 0 0x7ac .x0 (-1440) 2 = true := by decide

private theorem cert_subfifoFlagA :
    decodeMegaBlock 0 0x588 8 = some (csubPFlagOpsA 0x588) := by decide
private theorem cert_subfifoFlagB :
    decodeMegaBlock 0 0x5a8 9 = some (csubPFlagOpsB 0x588) := by decide
private theorem cert_subfifoCsubA : decodeMegaBlock 0 0x5c8 7 = some subfifoCsubOpsA := by decide
private theorem cert_subfifoCsubB : decodeMegaBlock 0 0x5e4 11 = some subfifoCsubOpsB := by decide
private theorem cert_subfifoPop0 : decodeMegaBlock 0 0x60e 3 = some subfifoPop0Ops := by decide
private theorem cert_subfifoPop1 : decodeMegaBlock 0 0x618 6 = some subfifoPop1Ops := by decide
private theorem cert_subfifoPopReg (i : Fin 6) :
    let (pc, reg) := match i.1 with
      | 0 => (0x62e, Reg.x3) | 1 => (0x642, Reg.x4) | 2 => (0x656, Reg.x26)
      | 3 => (0x66a, Reg.x27) | 4 => (0x67e, Reg.x11) | _ => (0x692, Reg.x12)
    decodeMegaBlock 0 pc 6 = some (subfifoPopRegOps pc reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => dsimp only; decide
private theorem cert_subfifoAck : decodeMegaBlock 0 0x6a6 2 = some subfifoAckOps := by decide
private theorem cert_subfifoJmp : checkJalAt 0 0x6ac .x0 (-1512) 2 = true := by decide

private theorem cert_mul3Init : decodeMegaBlock 0 0x6b0 5 = some mul3InitOps := by decide
private theorem cert_mul3Limb (i : Fin 7) :
    let (pc, reg) := match i.1 with
      | 0 => (0x6c4, Reg.x9) | 1 => (0x6d8, Reg.x3) | 2 => (0x6ec, Reg.x4)
      | 3 => (0x700, Reg.x26) | 4 => (0x714, Reg.x27) | 5 => (0x728, Reg.x11)
      | _ => (0x73c, Reg.x12)
    decodeMegaBlock 0 pc 6 = some (mul3LimbOps pc reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => dsimp only; decide
private theorem cert_mul3FoldA : decodeMegaBlock 0 0x750 10 = some mul3FoldOpsA := by decide
private theorem cert_mul3FoldB : decodeMegaBlock 0 0x778 12 = some mul3FoldOpsB := by decide
private theorem cert_mul3Jmp : checkJalAt 0 0x7a8 .x0 (-1660) 2 = true := by decide

/-! ## 2. Arithmetic Helpers for `subfifo` & `mul3` -/

private theorem subfifo_limb_exact (ai bi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32) :
    let b1 : W32 := if ai.ult bin then 1#32 else 0#32
    let d1 := ai - bin
    let b2 : W32 := if d1.ult bi then 1#32 else 0#32
    let d2 := d1 - bi
    let bout := b2 + b1
    (bout = 0#32 ∨ bout = 1#32) ∧
    d2.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_sub_borrow ai bin
  have h2 := bv32_sub_borrow (ai - bin) bi
  rcases hbin with rfl | rfl
  · have hlt0 : ai.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
    simp only [hlt0, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.add_zero,
      show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at h2 ⊢
    cases hb : ai.ult bi
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, true_or, true_and,
        show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at h2 ⊢
      omega
    · simp only [hb, ↓reduceIte, or_true, true_and,
        show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul] at h2 ⊢
      omega
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 ⊢
    cases hb1 : ai.ult 1#32 <;> cases hb2 : (ai - 1#32).ult bi <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · exact ⟨Or.inl rfl, by rw [show (0#32 + 0#32 : W32).toNat = 0 from rfl]; omega⟩
    · exact ⟨Or.inr rfl, by rw [show (1#32 + 0#32 : W32).toNat = 1 from rfl]; omega⟩
    · exact ⟨Or.inr rfl, by rw [show (0#32 + 1#32 : W32).toNat = 1 from rfl]; omega⟩
    · have ha := ai.isLt
      have hb := bi.isLt
      omega

private theorem mul3_limb_exact (u cIn : W32) (hcIn : cIn.toNat ≤ 2) :
    let lo := u * 3#32
    let hi := mulhu32 u 3#32
    let s := lo + cIn
    let c1 : W32 := if s.ult cIn then 1#32 else 0#32
    let cOut := c1 + hi
    cOut.toNat ≤ 2 ∧
    s.toNat + cOut.toNat * 2 ^ 32 = u.toNat * 3 + cIn.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu32 u 3#32
  rw [show (3#32 : W32).toNat = 3 from rfl] at hm
  have ha := bv32_add_carry (u * 3#32) cIn
  have huLt := u.isLt
  have hloLt := (u * 3#32).isLt
  have hsLt := (u * 3#32 + cIn).isLt
  have hhiLe : (mulhu32 u 3#32).toNat ≤ 2 := by omega
  cases hb : (u * 3#32 + cIn).ult cIn
  · rw [hb] at ha
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, Nat.zero_mul, Nat.add_zero] at ha ⊢
    exact ⟨hhiLe, by omega⟩
  · rw [hb] at ha
    simp only [↓reduceIte, Nat.one_mul] at ha ⊢
    have hhiLt2 : (mulhu32 u 3#32).toNat ≤ 1 ∨
        (mulhu32 u 3#32).toNat = 2 ∧ (u * 3#32).toNat + cIn.toNat < 2 ^ 32 := by omega
    rcases hhiLt2 with hle1 | ⟨_, hno⟩
    · have hlt232 : 1 + (mulhu32 u 3#32).toNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hle1 1) (by decide)
      have hadd : (1#32 + mulhu32 u 3#32).toNat = 1 + (mulhu32 u 3#32).toNat := by
        rw [BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt232]
      omega
    · omega

private theorem tele_lin8 {B : Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (e0 : a0 + c0 * B = b0)
    (e1 : a1 + c1 * B = b1 + c0)
    (e2 : a2 + c2 * B = b2 + c1)
    (e3 : a3 + c3 * B = b3 + c2)
    (e4 : a4 + c4 * B = b4 + c3)
    (e5 : a5 + c5 * B = b5 + c4)
    (e6 : a6 + c6 * B = b6 + c5)
    (e7 : a7 + c7 * B = b7 + c6) :
    a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))))))) =
      b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7)))))) := by
  have step : ∀ x y k c r : Nat, x + k * B = y + c →
      x + B * (r + k) = y + c + B * r := fun x y k c r h => by
    rw [Nat.mul_add, Nat.add_comm (B * r), ← Nat.add_assoc, Nat.mul_comm B k, h]
  have s7 : a7 + B * c7 = b7 + c6 := by rw [Nat.mul_comm]; exact e7
  have s6 : a6 + B * (a7 + B * c7) = b6 + c5 + B * b7 := by
    rw [s7]; exact step _ _ _ _ _ e6
  have s5 : a5 + B * (a6 + B * (a7 + B * c7)) = b5 + c4 + B * (b6 + B * b7) := by
    rw [s6, Nat.add_right_comm]; exact step _ _ _ _ _ e5
  have s4 : a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))) =
      b4 + c3 + B * (b5 + B * (b6 + B * b7)) := by
    rw [s5, Nat.add_right_comm]; exact step _ _ _ _ _ e4
  have s3 : a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7)))) =
      b3 + c2 + B * (b4 + B * (b5 + B * (b6 + B * b7))) := by
    rw [s4, Nat.add_right_comm]; exact step _ _ _ _ _ e3
  have s2 : a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))))) =
      b2 + c1 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7)))) := by
    rw [s3, Nat.add_right_comm]; exact step _ _ _ _ _ e2
  have s1 : a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7)))))) =
      b1 + c0 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7))))) := by
    rw [s2, Nat.add_right_comm]; exact step _ _ _ _ _ e1
  rw [s1, Nat.add_right_comm, Nat.mul_add, Nat.add_comm (B * _), ← Nat.add_assoc,
    Nat.mul_comm B c0, e0]

private theorem nested8_add_top (x0 x1 x2 x3 x4 x5 x6 x7 c : Nat) :
    x0 + 2 ^ 32 * (x1 + 2 ^ 32 * (x2 + 2 ^ 32 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 *
      (x5 + 2 ^ 32 * (x6 + 2 ^ 32 * (x7 + 2 ^ 32 * c))))))) =
    x0 + 2 ^ 32 * (x1 + 2 ^ 32 * (x2 + 2 ^ 32 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 *
      (x5 + 2 ^ 32 * (x6 + 2 ^ 32 * x7)))))) + c * 2 ^ 256 := by
  have hpow : (2 ^ 32 : Nat) * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
      (2 ^ 32 * 2 ^ 32)))))) = 2 ^ 256 := by decide
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.mul_comm _ c]
  rw [← hpow]
  simp only [Nat.mul_assoc]

private theorem words32Nat_mul3_8 (u0 u1 u2 u3 u4 u5 u6 u7 m0 m1 m2 m3 m4 m5 m6 m7
    c0 c1 c2 c3 c4 c5 c6 c7 : W32)
    (e0 : m0.toNat + c0.toNat * 2 ^ 32 = u0.toNat * 3)
    (e1 : m1.toNat + c1.toNat * 2 ^ 32 = u1.toNat * 3 + c0.toNat)
    (e2 : m2.toNat + c2.toNat * 2 ^ 32 = u2.toNat * 3 + c1.toNat)
    (e3 : m3.toNat + c3.toNat * 2 ^ 32 = u3.toNat * 3 + c2.toNat)
    (e4 : m4.toNat + c4.toNat * 2 ^ 32 = u4.toNat * 3 + c3.toNat)
    (e5 : m5.toNat + c5.toNat * 2 ^ 32 = u5.toNat * 3 + c4.toNat)
    (e6 : m6.toNat + c6.toNat * 2 ^ 32 = u6.toNat * 3 + c5.toNat)
    (e7 : m7.toNat + c7.toNat * 2 ^ 32 = u7.toNat * 3 + c6.toNat) :
    words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + c7.toNat * 2 ^ 256 =
      3 * words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] := by
  have ht := tele_lin8 e0 e1 e2 e3 e4 e5 e6 e7
  simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
  have hpow : (2 ^ 32 : Nat) * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
      (2 ^ 32 * 2 ^ 32)))))) = 2 ^ 256 := by decide
  have hlhs : m0.toNat + 2 ^ 32 * (m1.toNat + 2 ^ 32 * (m2.toNat + 2 ^ 32 * (m3.toNat + 2 ^ 32 *
      (m4.toNat + 2 ^ 32 * (m5.toNat + 2 ^ 32 * (m6.toNat + 2 ^ 32 * (m7.toNat + 2 ^ 32 *
        c7.toNat))))))) =
      m0.toNat + 2 ^ 32 * (m1.toNat + 2 ^ 32 * (m2.toNat + 2 ^ 32 * (m3.toNat + 2 ^ 32 *
      (m4.toNat + 2 ^ 32 * (m5.toNat + 2 ^ 32 * (m6.toNat + 2 ^ 32 * m7.toNat)))))) +
      c7.toNat * 2 ^ 256 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.mul_comm _ c7.toNat]
    rw [← hpow]
    simp only [Nat.mul_assoc]
  rw [← hlhs, ht]
  simp only [Nat.mul_add, Nat.mul_comm _ 3, Nat.mul_left_comm 3]

private theorem words32Nat_sub_8 (a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
    d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7 : W32)
    (e0 : d0.toNat + v0.toNat = a0.toNat + b0.toNat * 2 ^ 32)
    (e1 : d1.toNat + v1.toNat + b0.toNat = a1.toNat + b1.toNat * 2 ^ 32)
    (e2 : d2.toNat + v2.toNat + b1.toNat = a2.toNat + b2.toNat * 2 ^ 32)
    (e3 : d3.toNat + v3.toNat + b2.toNat = a3.toNat + b3.toNat * 2 ^ 32)
    (e4 : d4.toNat + v4.toNat + b3.toNat = a4.toNat + b4.toNat * 2 ^ 32)
    (e5 : d5.toNat + v5.toNat + b4.toNat = a5.toNat + b5.toNat * 2 ^ 32)
    (e6 : d6.toNat + v6.toNat + b5.toNat = a6.toNat + b6.toNat * 2 ^ 32)
    (e7 : d7.toNat + v7.toNat + b6.toNat = a7.toNat + b7.toNat * 2 ^ 32) :
    words32Nat [d0, d1, d2, d3, d4, d5, d6, d7] +
        words32Nat [v0, v1, v2, v3, v4, v5, v6, v7] =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + b7.toNat * 2 ^ 256 := by
  have ht := tele_lin8 (B := 2 ^ 32) e0.symm e1.symm e2.symm e3.symm e4.symm e5.symm e6.symm e7.symm
  have hdist : ∀ (B x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : Nat),
      (x0 + y0) + B * ((x1 + y1) + B * ((x2 + y2) + B * ((x3 + y3) + B * ((x4 + y4) + B *
        ((x5 + y5) + B * ((x6 + y6) + B * (x7 + y7))))))) =
      (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7))))))) +
      (y0 + B * (y1 + B * (y2 + B * (y3 + B * (y4 + B * (y5 + B * (y6 + B * y7))))))) := by
    intro B x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
    have hstep : ∀ u v p q : Nat, (u + v) + B * (p + q) = (u + B * p) + (v + B * q) := by
      intro u v p q; rw [Nat.mul_add]; omega
    simp only [hstep]
  simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
  rw [← hdist (2 ^ 32) d0.toNat d1.toNat d2.toNat d3.toNat d4.toNat d5.toNat d6.toNat d7.toNat
    v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat, ← ht,
    nested8_add_top]

private theorem tele_mul3_fold (B m0 m1 m2 m3 m4 m5 m6 m7 r0 r1 r2 r3 r4 r5 r6 r7
    t0 k0 k1 k2 b3 k3 k4 k5 b6 k6 a7 c7 : Nat)
    (h0 : r0 + k0 * B = m0 + t0) (h1 : r1 + k1 * B = m1 + k0) (h2 : r2 + k2 * B = m2 + k1)
    (hb3 : b3 + k2 = t0) (h3 : r3 + b3 = m3 + k3 * B) (h4 : r4 + k3 = m4 + k4 * B)
    (h5 : r5 + k4 = m5 + k5 * B) (hb6 : b6 = t0 + k5) (h6 : r6 + b6 = m6 + k6 * B)
    (ha7 : a7 + k6 = t0) (h7 : r7 + c7 * B = m7 + a7) :
    r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B * c7))))))) +
        t0 * (B ^ 8 + B ^ 6 + B ^ 3) =
      m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * (m7 + B * t0))))))) +
        t0 * (B ^ 7 + 1) := by
  have h7' : (r7 : Int) + B * c7 = m7 + a7 := by exact_mod_cast (by lia : r7 + B * c7 = m7 + a7)
  have h6' : (r6 : Int) + b6 = m6 + B * k6 := by exact_mod_cast (by lia : r6 + b6 = m6 + B * k6)
  have h5' : (r5 : Int) + k4 = m5 + B * k5 := by exact_mod_cast (by lia : r5 + k4 = m5 + B * k5)
  have h4' : (r4 : Int) + k3 = m4 + B * k4 := by exact_mod_cast (by lia : r4 + k3 = m4 + B * k4)
  have h3' : (r3 : Int) + b3 = m3 + B * k3 := by exact_mod_cast (by lia : r3 + b3 = m3 + B * k3)
  have h2' : (r2 : Int) + B * k2 = m2 + k1 := by exact_mod_cast (by lia : r2 + B * k2 = m2 + k1)
  have h1' : (r1 : Int) + B * k1 = m1 + k0 := by exact_mod_cast (by lia : r1 + B * k1 = m1 + k0)
  have h0' : (r0 : Int) + B * k0 = m0 + t0 := by exact_mod_cast (by lia : r0 + B * k0 = m0 + t0)
  have hb3' : (b3 : Int) + k2 = t0 := by exact_mod_cast hb3
  have hb6' : (b6 : Int) = t0 + k5 := by exact_mod_cast hb6
  have ha7' : (a7 : Int) + k6 = t0 := by exact_mod_cast ha7
  have hz : (r0 : Int) + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B *
    c7))))))) +
      t0 * (B ^ 8 + B ^ 6 + B ^ 3) =
      m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * (m7 + B * t0))))))) +
      t0 * (B ^ 7 + 1) := by
    have e7 : (r7 : Int) + B * c7 = m7 + t0 - k6 := by omega
    have e6 : (r6 : Int) = m6 + B * k6 - t0 - k5 := by omega
    have e5 : (r5 : Int) = m5 + B * k5 - k4 := by omega
    have e4 : (r4 : Int) = m4 + B * k4 - k3 := by omega
    have e3 : (r3 : Int) = m3 + B * k3 - t0 + k2 := by omega
    have e2 : (r2 : Int) = m2 + k1 - B * k2 := by omega
    have e1 : (r1 : Int) = m1 + k0 - B * k1 := by omega
    have e0 : (r0 : Int) = m0 + t0 - B * k0 := by omega
    rw [e7, e6, e5, e4, e3, e2, e1, e0]
    clear h0 h1 h2 hb3 h3 h4 h5 hb6 h6 ha7 h7 h0' h1' h2' h3' h4' h5' h6' h7' hb3' hb6' ha7'
      e0 e1 e2 e3 e4 e5 e6 e7
    grobner
  exact_mod_cast hz

private theorem mul3_fold_spec (m0 m1 m2 m3 m4 m5 m6 m7 t0 : W32)
    (ht0 : t0.toNat ≤ 5) :
    let r0 := m0 + t0
    let k0 : W32 := if r0.ult t0 then 1#32 else 0#32
    let r1 := m1 + k0
    let k1 : W32 := if r1.ult k0 then 1#32 else 0#32
    let r2 := m2 + k1
    let k2 : W32 := if r2.ult k1 then 1#32 else 0#32
    let b3 := t0 - k2
    let k3 : W32 := if m3.ult b3 then 1#32 else 0#32
    let r3 := m3 - b3
    let k4 : W32 := if m4.ult k3 then 1#32 else 0#32
    let r4 := m4 - k3
    let k5 : W32 := if m5.ult k4 then 1#32 else 0#32
    let r5 := m5 - k4
    let b6 := t0 + k5
    let k6 : W32 := if m6.ult b6 then 1#32 else 0#32
    let r6 := m6 - b6
    let a7 := t0 - k6
    let r7 := m7 + a7
    let c7 : W32 := if r7.ult a7 then 1#32 else 0#32
    (c7 = 0#32 ∨ c7 = 1#32) ∧
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] + c7.toNat * 2 ^ 256 < 2 * p256 ∧
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] + c7.toNat * 2 ^ 256 + t0.toNat * p256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * 2 ^ 256 := by
  dsimp only
  have h0 := bv32_add_carry m0 t0
  have h1 := bv32_add_carry m1 (if (m0 + t0).ult t0 then 1#32 else 0#32)
  have h2 := bv32_add_carry m2
    (if (m1 + if (m0 + t0).ult t0 then 1#32 else 0#32).ult
      (if (m0 + t0).ult t0 then 1#32 else 0#32) then 1#32 else 0#32)
  let k0 : W32 := if (m0 + t0).ult t0 then 1#32 else 0#32
  let k1 : W32 := if (m1 + k0).ult k0 then 1#32 else 0#32
  let k2 : W32 := if (m2 + k1).ult k1 then 1#32 else 0#32
  have hk0le : k0.toNat ≤ 1 := by dsimp only [k0]; split <;> decide
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; split <;> decide
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; split <;> decide
  have hk2LeT0 : k2.toNat ≤ t0.toNat := by
    by_cases h0z : t0.toNat = 0
    · have ht00 : t0 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0z)
      have hk00 : k0 = 0#32 := by
        simp only [k0, ht00, BitVec.add_zero]
        have : m0.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      have hk10 : k1 = 0#32 := by
        simp only [k1, hk00, BitVec.add_zero]
        have : m1.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      have hk20 : k2 = 0#32 := by
        simp only [k2, hk10, BitVec.add_zero]
        have : m2.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      rw [hk20]; exact Nat.zero_le _
    · omega
  have hb3 : (t0 - k2).toNat + k2.toNat = t0.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; omega
  have h3 := bv32_sub_borrow m3 (t0 - k2)
  let k3 : W32 := if m3.ult (t0 - k2) then 1#32 else 0#32
  have h4 := bv32_sub_borrow m4 k3
  let k4 : W32 := if m4.ult k3 then 1#32 else 0#32
  have h5 := bv32_sub_borrow m5 k4
  let k5 : W32 := if m5.ult k4 then 1#32 else 0#32
  have hk5le : k5.toNat ≤ 1 := by dsimp only [k5]; split <;> decide
  have hb6 : (t0 + k5).toNat = t0.toNat + k5.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h6 := bv32_sub_borrow m6 (t0 + k5)
  let k6 : W32 := if m6.ult (t0 + k5) then 1#32 else 0#32
  have hk6le : k6.toNat ≤ 1 := by dsimp only [k6]; split <;> decide
  have hk6LeT0 : k6.toNat ≤ t0.toNat := by
    by_cases h0z : t0.toNat = 0
    · have ht00 : t0 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0z)
      have hb3z : (t0 - k2).toNat = 0 := by omega
      have hb30 : t0 - k2 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hb3z)
      have hk30 : k3 = 0#32 := by
        simp only [k3, hb30]
        have : m3.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      have hk40 : k4 = 0#32 := by
        simp only [k4, hk30]
        have : m4.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      have hk50 : k5 = 0#32 := by
        simp only [k5, hk40]
        have : m5.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      have hb60 : t0 + k5 = 0#32 := by rw [ht00, hk50]; rfl
      have hk60 : k6 = 0#32 := by
        simp only [k6, hb60]
        have : m6.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
        simp [this]
      rw [hk60]; exact Nat.zero_le _
    · omega
  have ha7 : (t0 - k6).toNat + k6.toNat = t0.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; omega
  have h7 := bv32_add_carry m7 (t0 - k6)
  let c7 : W32 := if (m7 + (t0 - k6)).ult (t0 - k6) then 1#32 else 0#32
  have hc701 : c7 = 0#32 ∨ c7 = 1#32 := by
    dsimp only [c7]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hpEq : p256 + ((2 ^ 32) ^ 7 + 1) = (2 ^ 32) ^ 8 + (2 ^ 32) ^ 6 + (2 ^ 32) ^ 3 := by decide
  have hite : ∀ b : Bool, (if b then (1#32 : W32) else 0#32).toNat = if b then 1 else 0 := by
    intro b; cases b <;> rfl
  have htele := tele_mul3_fold (2 ^ 32)
    m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat m7.toNat
    (m0 + t0).toNat (m1 + k0).toNat (m2 + k1).toNat (m3 - (t0 - k2)).toNat
    (m4 - k3).toNat (m5 - k4).toNat (m6 - (t0 + k5)).toNat (m7 + (t0 - k6)).toNat
    t0.toNat k0.toNat k1.toNat k2.toNat (t0 - k2).toNat k3.toNat k4.toNat k5.toNat
    (t0 + k5).toNat k6.toNat (t0 - k6).toNat c7.toNat
    (by dsimp only [k0]; rw [hite ((m0 + t0).ult t0)]; exact h0)
    (by dsimp only [k1]; rw [hite ((m1 + k0).ult k0)]; exact h1)
    (by dsimp only [k2]; rw [hite ((m2 + k1).ult k1)]; exact h2)
    hb3
    (by dsimp only [k3]; rw [hite (m3.ult (t0 - k2))]; exact h3)
    (by dsimp only [k4]; rw [hite (m4.ult k3)]; exact h4)
    (by dsimp only [k5]; rw [hite (m5.ult k4)]; exact h5)
    hb6
    (by dsimp only [k6]; rw [hite (m6.ult (t0 + k5))]; exact h6)
    ha7
    (by dsimp only [c7]; rw [hite ((m7 + (t0 - k6)).ult (t0 - k6))]; exact h7)
  have hsumEq : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - (t0 - k2), m4 - k3, m5 - k4,
      m6 - (t0 + k5), m7 + (t0 - k6)] + c7.toNat * 2 ^ 256 + t0.toNat * p256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * 2 ^ 256 := by
    have hmulP : t0.toNat * p256 + t0.toNat * ((2 ^ 32) ^ 7 + 1) =
        t0.toNat * ((2 ^ 32) ^ 8 + (2 ^ 32) ^ 6 + (2 ^ 32) ^ 3) := by
      rw [← Nat.mul_add, hpEq]
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have hL := nested8_add_top (m0 + t0).toNat (m1 + k0).toNat (m2 + k1).toNat
      (m3 - (t0 - k2)).toNat (m4 - k3).toNat (m5 - k4).toNat (m6 - (t0 + k5)).toNat
      (m7 + (t0 - k6)).toNat c7.toNat
    have hR := nested8_add_top m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat
      m7.toNat t0.toNat
    rw [hL, hR, ← hmulP, ← Nat.add_assoc] at htele
    exact Nat.add_right_cancel htele
  have hmLt : words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] < 2 ^ 256 :=
    words32Nat_lt_pow256 rfl
  have hcap : 2 ^ 256 + 5 * (2 ^ 256 - p256) ≤ 2 * p256 := by decide
  have hpLt := p256_lt_pow256
  refine ⟨hc701, ?_, hsumEq⟩
  have hmulLe : t0.toNat * (2 ^ 256 - p256) ≤ 5 * (2 ^ 256 - p256) := Nat.mul_le_mul_right _ ht0
  have hsubDist : t0.toNat * 2 ^ 256 = t0.toNat * p256 + t0.toNat * (2 ^ 256 - p256) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hpLt)]
  have hEqDiff : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - (t0 - k2), m4 - k3, m5 - k4,
      m6 - (t0 + k5), m7 + (t0 - k6)] + c7.toNat * 2 ^ 256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * (2 ^ 256 - p256) := by
    apply Nat.add_right_cancel (m := t0.toNat * p256)
    rw [hsumEq, hsubDist, Nat.add_comm (t0.toNat * p256), Nat.add_assoc]
  rw [hEqDiff]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hmLt hmulLe) hcap

/-! ## 3. Mode 1 Tail (`.Lc0x_mul3`, `0x6b0..0x7a8` → `.Lcsub_p_reg`) -/

private theorem mul3Limb_exec (pc : Nat) (reg : Reg)
    (hcert : decodeMegaBlock 0 pc 6 = some (mul3LimbOps pc reg))
    (hrW : isWritableSReg reg = true)
    (_hr1 : reg ≠ .x1) (_hr2 : reg ≠ .x2) (hr5 : reg ≠ .x5) (_hr7 : reg ≠ .x7)
    (_hr10 : reg ≠ .x10) (hr13 : reg ≠ .x13) (hr14 : reg ≠ .x14) (hr15 : reg ≠ .x15)
    (c0 : CSt) (im0 : Imem) (u cIn : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hr : getSReg c0 reg = u) (h5 : getSReg c0 .x5 = cIn) (h15 : getSReg c0 .x15 = 3#32)
    (hcIn : cIn.toNat ≤ 2) :
    ∃ tr c1 s cOut,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 reg = s ∧ getSReg c1 .x5 = cOut ∧ getSReg c1 .x15 = 3#32 ∧
      cOut.toNat ≤ 2 ∧ s.toNat + cOut.toNat * 2 ^ 32 = u.toNat * 3 + cIn.toNat ∧
      ∀ r, r ≠ reg → r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → getSReg c1 r = getSReg c0 r := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let r := evalMegaBlock (mul3LimbOps pc reg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 6 pc (mul3LimbOps pc reg) hcert c0 im0 []
    hpc hnt hnp hld (by simp [mul3LimbOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk
  have hpc1 : r.1.pc = w32 (pc + 20) := by
    rw [show r.1.pc = c0.pc + w32 (blockBytes (mul3LimbOps pc reg)) from evalMegaBlock_pc .., hpc]
    change w32 pc + w32 20 = w32 (pc + 20)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have hreg : getSReg r.1 reg = u * 3#32 + cIn ∧
      getSReg r.1 .x5 = (if (u * 3#32 + cIn).ult cIn then 1#32 else 0#32) + mulhu32 u 3#32 ∧
      getSReg r.1 .x15 = 3#32 := by
    have hx0 : ∀ c : CSt, getSReg c .x0 = 0#32 := fun _ => rfl
    simp only [r, mul3LimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hrW, reduceCtorEq, ↓reduceIte, hr5, hr13,
      Ne.symm hr5, Ne.symm hr13, Ne.symm hr14, Ne.symm hr15,
      hx0, BitVec.zero_add, rvMulhu_eq_mulhu32, hr, h5, h15, and_self]
  have hfr : ∀ r', r' ≠ reg → r' ≠ .x5 → r' ≠ .x13 → r' ≠ .x14 →
      getSReg r.1 r' = getSReg c0 r' := fun r' hrn h5n h13n h14n => by
    simp only [r, mul3LimbOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hrn), getSReg_setSReg_ne _ (Ne.symm h5n),
      getSReg_setSReg_ne _ (Ne.symm h13n), getSReg_setSReg_ne _ (Ne.symm h14n)]
  have hex := mul3_limb_exact u cIn hcIn
  exact ⟨r.2.2.2, r.1, u * 3#32 + cIn,
    (if (u * 3#32 + cIn).ult cIn then 1#32 else 0#32) + mulhu32 u 3#32,
    rfl, hblk, hpc1, (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    hreg.1, hreg.2.1, hreg.2.2, hex.1, hex.2, hfr⟩

private theorem c0_mul3_body_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x6b0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  -- Init (0x6b0..0x6c4): limb 0 * 3
  let rI := evalMegaBlock mul3InitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 5 0x6b0 mul3InitOps cert_mul3Init c0 im0 []
    hpc hnt hnp hld (by simp [mul3InitOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x6c4#32 := by
    rw [show rI.1.pc = c0.pc + w32 (blockBytes mul3InitOps) from evalMegaBlock_pc .., hpc]; decide
  have hregI : getSReg rI.1 .x7 = carry ∧ getSReg rI.1 .x15 = 3#32 ∧
      getSReg rI.1 .x8 = u0 * 3#32 ∧ getSReg rI.1 .x5 = mulhu32 u0 3#32 := by
    simp only [rI, mul3InitOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7,
      getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      BitVec.add_zero, i64w (0 : Int64) 0#32, i64w (3 : Int64) 3#32, rvMulhu_eq_mulhu32,
      h8, h14, and_self]
  have hfrI : ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x13 → r ≠ .x15 →
      getSReg rI.1 r = getSReg c0 r := fun r h5n h7n h8n h13n h15n => by
    simp only [rI, mul3InitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm h5n), getSReg_setSReg_ne _ (Ne.symm h7n),
      getSReg_setSReg_ne _ (Ne.symm h8n), getSReg_setSReg_ne _ (Ne.symm h13n),
      getSReg_setSReg_ne _ (Ne.symm h15n)]
  have hm0 := bv32_mul_mulhu32 u0 3#32
  rw [show (3#32 : W32).toNat = 3 from rfl] at hm0
  have hc0Le : (mulhu32 u0 3#32).toNat ≤ 2 := by have := u0.isLt; omega
  obtain ⟨cI, trI, m0, c0v, hblkI', hpcI', htrI', hnpI', hcmI', hm0eq, hc0le',
      h7I, h15I, h8I, h5I, hfrI'⟩ :
      ∃ cI trI m0 c0v,
        CoreIoExec 0 trI (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cI ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cI.pc = 0x6c4#32 ∧ cI.trapped = false ∧ cI.pendingWb = none ∧ commProj trI = [] ∧
        m0.toNat + c0v.toNat * 2 ^ 32 = u0.toNat * 3 ∧ c0v.toNat ≤ 2 ∧
        getSReg cI .x7 = carry ∧ getSReg cI .x15 = 3#32 ∧ getSReg cI .x8 = m0 ∧
          getSReg cI .x5 = c0v ∧
        ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x13 → r ≠ .x15 → getSReg cI r = getSReg c0 r :=
    ⟨rI.1, rI.2.2.2, u0 * 3#32, mulhu32 u0 3#32, hblkI, hpcI, (evalMegaBlock_trapped ..).trans hnt,
      (evalMegaBlock_pendingWb ..).trans hnp, rfl, hm0, hc0Le,
      hregI.1, hregI.2.1, hregI.2.2.1, hregI.2.2.2, hfrI⟩
  -- 7 limb steps
  obtain ⟨tr1, c1, m1, c1v, hcm1, hex1, hpc1, htr1, hnp1, h9_1, h5_1, h15_1, hc1le, hm1eq, hfr1⟩ :=
    mul3Limb_exec 0x6c4 .x9 (by simpa using cert_mul3Limb ⟨0,
      by decide⟩) hw9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) cI im0 u1 c0v hpcI' htrI' hnpI'
      hld ((hfrI' .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9)
      h5I h15I hc0le'
  obtain ⟨tr2, c2, m2, c2v, hcm2, hex2, hpc2, htr2, hnp2, h3_2, h5_2, h15_2, hc2le, hm2eq, hfr2⟩ :=
    mul3Limb_exec 0x6d8 .x3 (by simpa using cert_mul3Limb ⟨1,
      by decide⟩) hw3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c1 im0 u2 c1v hpc1 htr1 hnp1
      hld ((hfr1 .x3 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrI' .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3))
      h5_1 h15_1 hc1le
  obtain ⟨tr3, c3, m3, c3v, hcm3, hex3, hpc3, htr3, hnp3, h4_3, h5_3, h15_3, hc3le, hm3eq, hfr3⟩ :=
    mul3Limb_exec 0x6ec .x4 (by simpa using cert_mul3Limb ⟨2,
      by decide⟩) hw4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c2 im0 u3 c2v hpc2 htr2 hnp2
      hld ((hfr2 .x4 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr1 .x4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrI' .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4)))
      h5_2 h15_2 hc2le
  obtain ⟨tr4, c4, m4, c4v, hcm4, hex4, hpc4, htr4, hnp4, h26_4, h5_4, h15_4, hc4le, hm4eq, hfr4⟩ :=
    mul3Limb_exec 0x700 .x26 (by simpa using cert_mul3Limb ⟨3,
      by decide⟩) hw26 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c3 im0 u4 c3v hpc3 htr3 hnp3
      hld ((hfr3 .x26 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr2 .x26 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr1 .x26 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfrI' .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26))))
      h5_3 h15_3 hc3le
  obtain ⟨tr5, c5, m5, c5v, hcm5, hex5, hpc5, htr5, hnp5, h27_5, h5_5, h15_5, hc5le, hm5eq, hfr5⟩ :=
    mul3Limb_exec 0x714 .x27 (by simpa using cert_mul3Limb ⟨4,
      by decide⟩) hw27 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c4 im0 u5 c4v hpc4 htr4 hnp4
      hld ((hfr4 .x27 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr3 .x27 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr2 .x27 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr1 .x27 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfrI' .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                h27)))))
      h5_4 h15_4 hc4le
  obtain ⟨tr6, c6, m6, c6v, hcm6, hex6, hpc6, htr6, hnp6, h11_6, h5_6, h15_6, hc6le, hm6eq, hfr6⟩ :=
    mul3Limb_exec 0x728 .x11 (by simpa using cert_mul3Limb ⟨5,
      by decide⟩) hw11 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c5 im0 u6 c5v hpc5 htr5 hnp5
      hld ((hfr5 .x11 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr4 .x11 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr3 .x11 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr2 .x11 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr1 .x11 (by decide) (by decide) (by decide) (by decide)).trans
                ((hfrI' .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  h11))))))
      h5_5 h15_5 hc5le
  obtain ⟨tr7, c7, m7, c7v, hcm7, hex7, hpc7, htr7, hnp7, h12_7, h5_7, _, hc7le, hm7eq, hfr7⟩ :=
    mul3Limb_exec 0x73c .x12 (by simpa using cert_mul3Limb ⟨6,
      by decide⟩) hw12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) c6 im0 u7 c6v hpc6 htr6 hnp6
      hld ((hfr6 .x12 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr5 .x12 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr4 .x12 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr3 .x12 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr2 .x12 (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr1 .x12 (by decide) (by decide) (by decide) (by decide)).trans
                  ((hfrI' .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    h12)))))))
      h5_6 h15_6 hc6le
  -- Recover registers at c7 (0x750)
  have h1_7 : getSReg c7 .x1 = ra :=
    (hfr7 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr1 .x1 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfrI' .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)))))))
  have h2_7 : getSReg c7 .x2 = sp0 :=
    (hfr7 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr1 .x2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfrI' .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2)))))))
  have h10_7 : getSReg c7 .x10 = dstPtr :=
    (hfr7 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr1 .x10 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfrI' .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10)))))))
  have h7_7 : getSReg c7 .x7 = carry :=
    (hfr7 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr1 .x7 (by decide) (by decide) (by decide) (by decide)).trans h7I))))))
  have h8_7 : getSReg c7 .x8 = m0 :=
    (hfr7 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x8 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr1 .x8 (by decide) (by decide) (by decide) (by decide)).trans h8I))))))
  have h9_7 : getSReg c7 .x9 = m1 :=
    (hfr7 .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr2 .x9 (by decide) (by decide) (by decide) (by decide)).trans h9_1)))))
  have h3_7 : getSReg c7 .x3 = m2 :=
    (hfr7 .x3 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x3 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x3 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x3 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr3 .x3 (by decide) (by decide) (by decide) (by decide)).trans h3_2))))
  have h4_7 : getSReg c7 .x4 = m3 :=
    (hfr7 .x4 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x4 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x4 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr4 .x4 (by decide) (by decide) (by decide) (by decide)).trans h4_3)))
  have h26_7 : getSReg c7 .x26 = m4 :=
    (hfr7 .x26 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x26 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr5 .x26 (by decide) (by decide) (by decide) (by decide)).trans h26_4))
  have h27_7 : getSReg c7 .x27 = m5 :=
    (hfr7 .x27 (by decide) (by decide) (by decide) (by decide)).trans
    ((hfr6 .x27 (by decide) (by decide) (by decide) (by decide)).trans h27_5)
  have h11_7 : getSReg c7 .x11 = m6 :=
    (hfr7 .x11 (by decide) (by decide) (by decide) (by decide)).trans h11_6
  -- Total 3*u equation
  have hmul3Sum : words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + c7v.toNat * 2 ^ 256 =
      3 * words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] :=
    words32Nat_mul3_8 u0 u1 u2 u3 u4 u5 u6 u7 m0 m1 m2 m3 m4 m5 m6 m7
      c0v c1v c2v c3v c4v c5v c6v c7v hm0eq hm1eq hm2eq hm3eq hm4eq hm5eq hm6eq hm7eq
  -- Fold A (0x750..0x778)
  obtain ⟨t0, ht0⟩ : ∃ v : W32, c7v + ((carry <<< 1) + carry) = v := ⟨_, rfl⟩
  have ht0Nat : t0.toNat = c7v.toNat + 3 * carry.toNat := by
    rw [← ht0]
    rcases hc with rfl | rfl
    · simp only [show (0#32 : W32) <<< 1 = 0#32 from rfl, BitVec.add_zero,
        show (0#32 : W32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    · simp only [show (1#32 : W32) <<< 1 + 1#32 = 3#32 from rfl,
        show (1#32 : W32).toNat = 1 from rfl, Nat.mul_one]
      have hlt232 : c7v.toNat + 3 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hc7le 3) (by decide)
      rw [BitVec.toNat_add, show (3#32 : W32).toNat = 3 from rfl, Nat.mod_eq_of_lt hlt232]
  have ht0Le : t0.toNat ≤ 5 := by
    rcases hc with rfl | rfl
    · rw [show (0#32 : W32).toNat = 0 from rfl] at ht0Nat; omega
    · rw [show (1#32 : W32).toNat = 1 from rfl] at ht0Nat; omega
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if (m0 + t0).ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if (m1 + k0).ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if (m2 + k1).ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  let rFA := evalMegaBlock mul3FoldOpsA c7 im0 []
  have hblkFA := coreIoExec_of_megaBlock 0 10 0x750 mul3FoldOpsA cert_mul3FoldA c7 im0 []
    hpc7 htr7 hnp7 hld (by simp [mul3FoldOpsA, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFA
  have hpcFA : rFA.1.pc = 0x778#32 := by
    rw [show rFA.1.pc = c7.pc + w32 (blockBytes mul3FoldOpsA) from evalMegaBlock_pc ..,
      hpc7]; decide
  have hregFA : getSReg rFA.1 .x8 = m0 + t0 ∧ getSReg rFA.1 .x9 = m1 + k0 ∧
      getSReg rFA.1 .x3 = m2 + k1 ∧ getSReg rFA.1 .x5 = t0 ∧ getSReg rFA.1 .x6 = b3 ∧
      getSReg rFA.1 .x4 = m3 ∧ getSReg rFA.1 .x26 = m4 ∧ getSReg rFA.1 .x27 = m5 ∧
      getSReg rFA.1 .x11 = m6 ∧ getSReg rFA.1 .x12 = m7 ∧
      getSReg rFA.1 .x1 = ra ∧ getSReg rFA.1 .x2 = sp0 ∧ getSReg rFA.1 .x10 = dstPtr := by
    simp only [rFA, mul3FoldOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      h1_7, h2_7, h10_7, h7_7, h8_7, h9_7, h3_7, h4_7, h26_7, h27_7, h11_7, h12_7, h5_7,
      i64n (1 : Int64) 1, ht0, hk0, hk1, hk2, hb3, and_self]
  obtain ⟨cFA, trFA, hblkFA', hpcFA', htrFA', hnpFA', hcmFA', hregFA'⟩ :
      ∃ cFA trFA,
        CoreIoExec 0 trFA (fun c im => c = c7 ∧ im = im0)
          (fun c im => c = cFA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cFA.pc = 0x778#32 ∧ cFA.trapped = false ∧ cFA.pendingWb = none ∧ commProj trFA = [] ∧
        (getSReg cFA .x8 = m0 + t0 ∧ getSReg cFA .x9 = m1 + k0 ∧
          getSReg cFA .x3 = m2 + k1 ∧ getSReg cFA .x5 = t0 ∧ getSReg cFA .x6 = b3 ∧
          getSReg cFA .x4 = m3 ∧ getSReg cFA .x26 = m4 ∧ getSReg cFA .x27 = m5 ∧
          getSReg cFA .x11 = m6 ∧ getSReg cFA .x12 = m7 ∧
          getSReg cFA .x1 = ra ∧ getSReg cFA .x2 = sp0 ∧ getSReg cFA .x10 = dstPtr) :=
    ⟨rFA.1, rFA.2.2.2, hblkFA, hpcFA, (evalMegaBlock_trapped ..).trans htr7,
      (evalMegaBlock_pendingWb ..).trans hnp7, rfl, hregFA⟩
  -- Fold B (0x778..0x7a8)
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if m3.ult b3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if m4.ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if m5.ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v : W32, t0 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, (if m6.ult b6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ v : W32, t0 - k6 = v := ⟨_, rfl⟩
  obtain ⟨c7f, hc7f⟩ : ∃ v : W32, (if (m7 + a7).ult a7 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  let rFB := evalMegaBlock mul3FoldOpsB cFA im0 []
  have hblkFB := coreIoExec_of_megaBlock 0 12 0x778 mul3FoldOpsB cert_mul3FoldB cFA im0 []
    hpcFA' htrFA' hnpFA' hld (by simp [mul3FoldOpsB, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFB
  have hpcFB : rFB.1.pc = 0x7a8#32 := by
    rw [show rFB.1.pc = cFA.pc + w32 (blockBytes mul3FoldOpsB) from evalMegaBlock_pc .., hpcFA']
    decide
  have hregFB : getSReg rFB.1 .x8 = m0 + t0 ∧ getSReg rFB.1 .x9 = m1 + k0 ∧
      getSReg rFB.1 .x3 = m2 + k1 ∧ getSReg rFB.1 .x4 = m3 - b3 ∧
      getSReg rFB.1 .x26 = m4 - k3 ∧ getSReg rFB.1 .x27 = m5 - k4 ∧
      getSReg rFB.1 .x11 = m6 - b6 ∧ getSReg rFB.1 .x12 = m7 + a7 ∧
      getSReg rFB.1 .x14 = c7f ∧
      getSReg rFB.1 .x1 = ra ∧ getSReg rFB.1 .x2 = sp0 ∧ getSReg rFB.1 .x10 = dstPtr := by
    simp only [rFB, mul3FoldOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hregFA'.1, hregFA'.2.1, hregFA'.2.2.1, hregFA'.2.2.2.1, hregFA'.2.2.2.2.1,
      hregFA'.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.2.2.2, hk3, hk4, hk5, hb6, hk6, ha7, hc7f, and_self]
  obtain ⟨cFB, trFB, hblkFB', hpcFB', htrFB', hnpFB', hcmFB', hregFB'⟩ :
      ∃ cFB trFB,
        CoreIoExec 0 trFB (fun c im => c = cFA ∧ im = im0)
          (fun c im => c = cFB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cFB.pc = 0x7a8#32 ∧ cFB.trapped = false ∧ cFB.pendingWb = none ∧ commProj trFB = [] ∧
        (getSReg cFB .x8 = m0 + t0 ∧ getSReg cFB .x9 = m1 + k0 ∧
          getSReg cFB .x3 = m2 + k1 ∧ getSReg cFB .x4 = m3 - b3 ∧
          getSReg cFB .x26 = m4 - k3 ∧ getSReg cFB .x27 = m5 - k4 ∧
          getSReg cFB .x11 = m6 - b6 ∧ getSReg cFB .x12 = m7 + a7 ∧
          getSReg cFB .x14 = c7f ∧
          getSReg cFB .x1 = ra ∧ getSReg cFB .x2 = sp0 ∧ getSReg cFB .x10 = dstPtr) :=
    ⟨rFB.1, rFB.2.2.2, hblkFB, hpcFB, (evalMegaBlock_trapped ..).trans htrFA',
      (evalMegaBlock_pendingWb ..).trans hnpFA', rfl, hregFB⟩
  -- Jump to .Lcsub_p_reg (0x12c)
  have hjmp := coreIoExec_jal_tgt 0 0x7a8 .x0 (-1660) 2 0x12c#32 0x7aa#32 cert_mul3Jmp
    (by decide) (by decide) (by decide) cFB im0 hpcFB' htrFB' hnpFB' hld
  let cJ := { cFB with pc := 0x12c#32 }
  have hfold := mul3_fold_spec m0 m1 m2 m3 m4 m5 m6 m7 t0 ht0Le
  dsimp only at hfold
  rw [hk0, hk1, hk2, hb3, hk3, hk4, hk5, hb6, hk6, ha7, hc7f] at hfold
  obtain ⟨trC, cEnd, im1, hcmC, hexC, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End⟩ :=
    csubPReg_exec true cJ im0 dstPtr ra (m0 + t0) (m1 + k0) (m2 + k1) (m3 - b3) (m4 - k3)
      (m5 - k4) (m6 - b6) (m7 + a7) c7f hfold.1 hfold.2.1 rfl htrFB' hnpFB' hld
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.2.2.2.1) hraEven
      (by rw [getSReg_with_pc]; exact hregFB'.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.2.2.1)
      hdLo hd4 hdHi
  have hmodEq : (words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - b3, m4 - k3, m5 - k4, m6 - b6,
      m7 + a7] + c7f.toNat * 2 ^ 256) % p256 =
      (3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256 := by
    have h1x : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - b3, m4 - k3, m5 - k4, m6 - b6,
        m7 + a7] + c7f.toNat * 2 ^ 256 + t0.toNat * p256 =
        3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) := by
      have hmul : t0.toNat * 2 ^ 256 = c7v.toNat * 2 ^ 256 + 3 * (carry.toNat * 2 ^ 256) := by
        rw [ht0Nat, Nat.add_mul, Nat.mul_assoc]
      rw [hfold.2.2, hmul, ← Nat.add_assoc, hmul3Sum, ← Nat.mul_add]
    rw [← h1x, Nat.add_mul_mod_self_right]
  rw [hmodEq] at hrd1
  have h2End' : getSReg cEnd .x2 = sp0 :=
    h2End.trans (by rw [getSReg_with_pc]; exact hregFB'.2.2.2.2.2.2.2.2.2.2.1)
  have hrun := (((((((((hblkI'.trans
      (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkFA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkFB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      ((hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  refine ⟨_, cEnd, im1, ?_, hrun, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End'⟩
  simp only [commProj_append, hcmI', hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcmFA', hcmFB',
    hcmC, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-! ## 4. Mode 2 Tail (`.Lc0x_subfifo`, `0x588..0x6ac` → `.Lfe_sub_cadd_p`) -/

private theorem subfifoPopReg_exec (pc : Nat) (reg : Reg)
    (hcert : decodeMegaBlock 0 pc 6 = some (subfifoPopRegOps pc reg))
    (hrW : isWritableSReg reg = true)
    (hr5 : reg ≠ .x5) (hr14 : reg ≠ .x14) (hr15 : reg ≠ .x15)
    (c0 : CSt) (im0 : Imem) (ai bi bin : W32)
    (hbin : bin = 0#32 ∨ bin = 1#32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hr : getSReg c0 reg = ai) (h5 : getSReg c0 .x5 = bin) :
    ∃ tr c1 di bout,
      commProj tr = [.fifoPop 0 bi] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 reg = di ∧ getSReg c1 .x5 = bout ∧
      (bout = 0#32 ∨ bout = 1#32) ∧
      di.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 ∧
      ∀ r, r ≠ reg → r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → getSReg c1 r = getSReg c0 r := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let r := evalMegaBlock (subfifoPopRegOps pc reg) c0 im0 [bi]
  have hblk := coreIoExec_of_megaBlock 0 6 pc (subfifoPopRegOps pc reg) hcert c0 im0 [bi]
    hpc hnt hnp hld (by simp [subfifoPopRegOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk
  have hpc1 : r.1.pc = w32 (pc + 20) := by
    rw [show r.1.pc = c0.pc + w32 (blockBytes (subfifoPopRegOps pc reg)) from evalMegaBlock_pc ..,
      hpc]
    change w32 pc + w32 20 = w32 (pc + 20)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have hreg : getSReg r.1 reg = (ai - bin) - bi ∧
      getSReg r.1 .x5 = (if (ai - bin).ult bi then 1#32 else 0#32) +
        (if ai.ult bin then 1#32 else 0#32) := by
    simp only [r, subfifoPopRegOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      List.headD_cons, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hrW, reduceCtorEq, ↓reduceIte,
      hr5, hr14, hr15, Ne.symm hr5, Ne.symm hr14, Ne.symm hr15, hr, h5, and_self]
  have hfr : ∀ r', r' ≠ reg → r' ≠ .x5 → r' ≠ .x14 → r' ≠ .x15 →
      getSReg r.1 r' = getSReg c0 r' := fun r' hrn h5n h14n h15n => by
    simp only [r, subfifoPopRegOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hrn), getSReg_setSReg_ne _ (Ne.symm h5n),
      getSReg_setSReg_ne _ (Ne.symm h14n), getSReg_setSReg_ne _ (Ne.symm h15n)]
  have hex := subfifo_limb_exact ai bi bin hbin
  exact ⟨r.2.2.2, r.1, (ai - bin) - bi,
    (if (ai - bin).ult bi then 1#32 else 0#32) + (if ai.ult bin then 1#32 else 0#32),
    rfl, hblk, hpc1, (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    hreg.1, hreg.2, hex.1, hex.2, hfr⟩

private theorem c0_subfifo_csub_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x588#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry) :
    ∃ tr c1 r0 r1 r2 r3 r4 r5 r6 r7,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x60e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧ getSReg c1 .x10 = dstPtr ∧
      getSReg c1 .x8 = r0 ∧ getSReg c1 .x9 = r1 ∧ getSReg c1 .x3 = r2 ∧ getSReg c1 .x4 = r3 ∧
      getSReg c1 .x26 = r4 ∧ getSReg c1 .x27 = r5 ∧ getSReg c1 .x11 = r6 ∧ getSReg c1 .x12 = r7 ∧
      words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] =
        (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  -- Flag A (0x588..0x5a8)
  have hlt1 : ∀ x : W32, x.ult 1#32 = (x == 0#32) := fun x => by
    unfold BitVec.ult; by_cases h0 : x = 0#32
    · subst h0; decide
    · have hn : x.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [beq_false_of_ne h0, BitVec.toNat_ofNat]; omega
  have h0lt : ∀ x : W32, (0#32 : W32).ult x = (x != 0#32) := fun x => by
    unfold BitVec.ult; by_cases h0 : x = 0#32
    · subst h0; decide
    · have hn : x.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [bne, beq_false_of_ne h0, BitVec.toNat_ofNat]; omega
  obtain ⟨f0, hf0⟩ : ∃ v : W32,
      (if ((if ((u0 &&& u1) &&& u2) + 1#32 == 0#32 then 1#32 else 0#32) |||
        ((u3 ||| u4) ||| u5)) != 0#32 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  let rFA := evalMegaBlock (csubPFlagOpsA 0x588) c0 im0 []
  have hblkFA := coreIoExec_of_megaBlock 0 8 0x588 (csubPFlagOpsA 0x588) cert_subfifoFlagA
    c0 im0 [] hpc hnt hnp hld (by simp [csubPFlagOpsA, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFA
  have hpcFA : rFA.1.pc = 0x5a8#32 := by
    rw [show rFA.1.pc = c0.pc + w32 (blockBytes (csubPFlagOpsA 0x588)) from evalMegaBlock_pc ..,
      hpc]
    decide
  have hregFA : getSReg rFA.1 .x5 = f0 ∧ getSReg rFA.1 .x8 = u0 ∧ getSReg rFA.1 .x9 = u1 ∧
      getSReg rFA.1 .x3 = u2 ∧ getSReg rFA.1 .x4 = u3 ∧ getSReg rFA.1 .x26 = u4 ∧
      getSReg rFA.1 .x27 = u5 ∧ getSReg rFA.1 .x11 = u6 ∧ getSReg rFA.1 .x12 = u7 ∧
      getSReg rFA.1 .x14 = carry ∧ getSReg rFA.1 .x1 = ra ∧ getSReg rFA.1 .x2 = sp0 ∧
      getSReg rFA.1 .x10 = dstPtr := by
    simp only [rFA, csubPFlagOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, show getSReg c0 .x0 = 0#32 from rfl,
      i64w (1 : Int64) 1#32, h1, h2, h10, h8, h9, h3, h4, h26, h27, h11, h12, h14,
      hlt1, h0lt]
    exact ⟨hf0, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
  obtain ⟨cFA, trFA, hblkFA', hpcFA', htrFA', hnpFA', hcmFA', hregFA'⟩ :
      ∃ cFA trFA,
        CoreIoExec 0 trFA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cFA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cFA.pc = 0x5a8#32 ∧ cFA.trapped = false ∧ cFA.pendingWb = none ∧ commProj trFA = [] ∧
        (getSReg cFA .x5 = f0 ∧ getSReg cFA .x8 = u0 ∧ getSReg cFA .x9 = u1 ∧
          getSReg cFA .x3 = u2 ∧ getSReg cFA .x4 = u3 ∧ getSReg cFA .x26 = u4 ∧
          getSReg cFA .x27 = u5 ∧ getSReg cFA .x11 = u6 ∧ getSReg cFA .x12 = u7 ∧
          getSReg cFA .x14 = carry ∧ getSReg cFA .x1 = ra ∧ getSReg cFA .x2 = sp0 ∧
          getSReg cFA .x10 = dstPtr) :=
    ⟨rFA.1, rFA.2.2.2, hblkFA, hpcFA, (evalMegaBlock_trapped ..).trans hnt,
      (evalMegaBlock_pendingWb ..).trans hnp, rfl, hregFA⟩
  -- Flag B (0x5a8..0x5c8)
  obtain ⟨t0, ht0⟩ : ∃ v : W32, csubPFlag u0 u1 u2 u3 u4 u5 u6 u7 carry = v := ⟨_, rfl⟩
  have ht0Eq : (if (u7 + ((if (u6 + f0).ult f0 then 1#32 else 0#32) |||
      (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32))).ult
      ((if (u6 + f0).ult f0 then 1#32 else 0#32) |||
        (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32))
      then 1#32 else 0#32) ||| carry = t0 := by
    rw [← hf0]; exact ht0
  let rFB := evalMegaBlock (csubPFlagOpsB 0x588) cFA im0 []
  have hblkFB := coreIoExec_of_megaBlock 0 9 0x5a8 (csubPFlagOpsB 0x588) cert_subfifoFlagB
    cFA im0 [] hpcFA' htrFA' hnpFA' hld (by simp [csubPFlagOpsB, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkFB
  have hpcFB : rFB.1.pc = 0x5c8#32 := by
    rw [show rFB.1.pc = cFA.pc + w32 (blockBytes (csubPFlagOpsB 0x588)) from evalMegaBlock_pc ..,
      hpcFA']
    decide
  have hregFB : getSReg rFB.1 .x5 = t0 ∧ getSReg rFB.1 .x8 = u0 ∧ getSReg rFB.1 .x9 = u1 ∧
      getSReg rFB.1 .x3 = u2 ∧ getSReg rFB.1 .x4 = u3 ∧ getSReg rFB.1 .x26 = u4 ∧
      getSReg rFB.1 .x27 = u5 ∧ getSReg rFB.1 .x11 = u6 ∧ getSReg rFB.1 .x12 = u7 ∧
      getSReg rFB.1 .x1 = ra ∧ getSReg rFB.1 .x2 = sp0 ∧ getSReg rFB.1 .x10 = dstPtr := by
    simp only [rFB, csubPFlagOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      show getSReg cFA .x0 = 0#32 from rfl, BitVec.zero_add,
      show (-2 : Int64).toBitVec.setWidth 32 = 0xfffffffe#32 from by decide,
      hregFA'.1, hregFA'.2.1, hregFA'.2.2.1,
      hregFA'.2.2.2.1, hregFA'.2.2.2.2.1, hregFA'.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.2.2.2, ht0Eq, and_self]
  obtain ⟨cFB, trFB, hblkFB', hpcFB', htrFB', hnpFB', hcmFB', hregFB'⟩ :
      ∃ cFB trFB,
        CoreIoExec 0 trFB (fun c im => c = cFA ∧ im = im0)
          (fun c im => c = cFB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cFB.pc = 0x5c8#32 ∧ cFB.trapped = false ∧ cFB.pendingWb = none ∧ commProj trFB = [] ∧
        (getSReg cFB .x5 = t0 ∧ getSReg cFB .x8 = u0 ∧ getSReg cFB .x9 = u1 ∧
          getSReg cFB .x3 = u2 ∧ getSReg cFB .x4 = u3 ∧ getSReg cFB .x26 = u4 ∧
          getSReg cFB .x27 = u5 ∧ getSReg cFB .x11 = u6 ∧ getSReg cFB .x12 = u7 ∧
          getSReg cFB .x1 = ra ∧ getSReg cFB .x2 = sp0 ∧ getSReg cFB .x10 = dstPtr) :=
    ⟨rFB.1, rFB.2.2.2, hblkFB, hpcFB, (evalMegaBlock_trapped ..).trans htrFA',
      (evalMegaBlock_pendingWb ..).trans hnpFA', rfl, hregFB⟩
  -- Csub A (0x5c8..0x5e4)
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if (u0 + t0).ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if (u1 + k0).ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if (u2 + k1).ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  let rSA := evalMegaBlock subfifoCsubOpsA cFB im0 []
  have hblkSA := coreIoExec_of_megaBlock 0 7 0x5c8 subfifoCsubOpsA cert_subfifoCsubA
    cFB im0 [] hpcFB' htrFB' hnpFB' hld (by simp [subfifoCsubOpsA, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSA
  have hpcSA : rSA.1.pc = 0x5e4#32 := by
    rw [show rSA.1.pc = cFB.pc + w32 (blockBytes subfifoCsubOpsA) from evalMegaBlock_pc .., hpcFB']
    decide
  have hregSA : getSReg rSA.1 .x8 = u0 + t0 ∧ getSReg rSA.1 .x9 = u1 + k0 ∧
      getSReg rSA.1 .x3 = u2 + k1 ∧ getSReg rSA.1 .x5 = t0 ∧ getSReg rSA.1 .x6 = b3 ∧
      getSReg rSA.1 .x4 = u3 ∧ getSReg rSA.1 .x26 = u4 ∧ getSReg rSA.1 .x27 = u5 ∧
      getSReg rSA.1 .x11 = u6 ∧ getSReg rSA.1 .x12 = u7 ∧
      getSReg rSA.1 .x1 = ra ∧ getSReg rSA.1 .x2 = sp0 ∧ getSReg rSA.1 .x10 = dstPtr := by
    simp only [rSA, subfifoCsubOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte,
      hregFB'.1, hregFB'.2.1, hregFB'.2.2.1, hregFB'.2.2.2.1, hregFB'.2.2.2.2.1,
      hregFB'.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.1,
      hregFB'.2.2.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.2.2.1,
      hregFB'.2.2.2.2.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.2.2.2.2, hk0, hk1, hk2, hb3, and_self]
  obtain ⟨cSA, trSA, hblkSA', hpcSA', htrSA', hnpSA', hcmSA', hregSA'⟩ :
      ∃ cSA trSA,
        CoreIoExec 0 trSA (fun c im => c = cFB ∧ im = im0)
          (fun c im => c = cSA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cSA.pc = 0x5e4#32 ∧ cSA.trapped = false ∧ cSA.pendingWb = none ∧ commProj trSA = [] ∧
        (getSReg cSA .x8 = u0 + t0 ∧ getSReg cSA .x9 = u1 + k0 ∧
          getSReg cSA .x3 = u2 + k1 ∧ getSReg cSA .x5 = t0 ∧ getSReg cSA .x6 = b3 ∧
          getSReg cSA .x4 = u3 ∧ getSReg cSA .x26 = u4 ∧ getSReg cSA .x27 = u5 ∧
          getSReg cSA .x11 = u6 ∧ getSReg cSA .x12 = u7 ∧
          getSReg cSA .x1 = ra ∧ getSReg cSA .x2 = sp0 ∧ getSReg cSA .x10 = dstPtr) :=
    ⟨rSA.1, rSA.2.2.2, hblkSA, hpcSA, (evalMegaBlock_trapped ..).trans htrFB',
      (evalMegaBlock_pendingWb ..).trans hnpFB', rfl, hregSA⟩
  -- Csub B (0x5e4..0x60e)
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if u3.ult b3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if u4.ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if u5.ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v : W32, t0 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, (if u6.ult b6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ v : W32, t0 - k6 = v := ⟨_, rfl⟩
  let rSB := evalMegaBlock subfifoCsubOpsB cSA im0 []
  have hblkSB := coreIoExec_of_megaBlock 0 11 0x5e4 subfifoCsubOpsB cert_subfifoCsubB
    cSA im0 [] hpcSA' htrSA' hnpSA' hld (by simp [subfifoCsubOpsB, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSB
  have hpcSB : rSB.1.pc = 0x60e#32 := by
    rw [show rSB.1.pc = cSA.pc + w32 (blockBytes subfifoCsubOpsB) from evalMegaBlock_pc .., hpcSA']
    decide
  have hregSB : getSReg rSB.1 .x1 = ra ∧ getSReg rSB.1 .x2 = sp0 ∧ getSReg rSB.1 .x10 = dstPtr ∧
      getSReg rSB.1 .x8 = u0 + t0 ∧ getSReg rSB.1 .x9 = u1 + k0 ∧ getSReg rSB.1 .x3 = u2 + k1 ∧
      getSReg rSB.1 .x4 = u3 - b3 ∧ getSReg rSB.1 .x26 = u4 - k3 ∧ getSReg rSB.1 .x27 = u5 - k4 ∧
      getSReg rSB.1 .x11 = u6 - b6 ∧ getSReg rSB.1 .x12 = u7 + a7 := by
    simp only [rSB, subfifoCsubOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27,
      reduceCtorEq, ↓reduceIte,
      hregSA'.1, hregSA'.2.1, hregSA'.2.2.1, hregSA'.2.2.2.1, hregSA'.2.2.2.2.1,
      hregSA'.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.2.1,
      hregSA'.2.2.2.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.2.2.2.1,
      hregSA'.2.2.2.2.2.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.2.2.2.2.2.1,
      hregSA'.2.2.2.2.2.2.2.2.2.2.2.2, hk3, hk4, hk5, hb6, hk6, ha7, and_self]
  have hflag := csubPFlag_spec u0 u1 u2 u3 u4 u5 u6 u7 carry hc
  dsimp only at hflag
  rw [ht0] at hflag
  have hsub : words32Nat [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
    have ht001 : t0 = 0#32 ∨ t0 = 1#32 := by
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; exact Or.inr rfl
      · rw [ite_eq_right hge]; exact Or.inl rfl
    have hlo : t0.toNat * p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6,
      u7] + carry.toNat * 2 ^ 256 := by
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; simp [BitVec.toNat_ofNat]; omega
      · rw [ite_eq_right hge]; simp [BitVec.toNat_ofNat]
    have hhi : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 <
        2 ^ 256 + t0.toNat * p256 := by
      have hpLt := p256_lt_pow256
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; simp [BitVec.toNat_ofNat]; omega
      · rw [ite_eq_right hge]; simp [BitVec.toNat_ofNat]; omega
    have hsp := csubP_sub_spec u0 u1 u2 u3 u4 u5 u6 u7 carry.toNat t0 ht001 hlo hhi
    dsimp only at hsp
    rw [hk0, hk1, hk2, hb3, hk3, hk4, hk5, hb6, hk6, ha7] at hsp
    rw [hsp, hflag]
    by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
    · rw [ite_eq_left hge, show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul]
      have hsubEq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 =
          (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256) + p256 :=
            by omega
      have hmod : ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256) +
          p256) % p256 =
          words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← hsubEq] at hmod
      exact hmod.symm
    · rw [ite_eq_right hge, show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.sub_zero,
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨_, rSB.1, u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7,
    by simp only [commProj_append, hcmFA', hcmFB', hcmSA']; rfl,
    ((hblkFA'.trans (hblkFB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcSB, (evalMegaBlock_trapped ..).trans htrSA', (evalMegaBlock_pendingWb ..).trans hnpSA',
    hregSB.1, hregSB.2.1, hregSB.2.2.1, hregSB.2.2.2.1, hregSB.2.2.2.2.1, hregSB.2.2.2.2.2.1,
    hregSB.2.2.2.2.2.2.1, hregSB.2.2.2.2.2.2.2.1, hregSB.2.2.2.2.2.2.2.2.1,
    hregSB.2.2.2.2.2.2.2.2.2.1, hregSB.2.2.2.2.2.2.2.2.2.2, hsub⟩

private theorem c0_subfifo_body_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32) (vs : L32)
    (hvLen : vs.length = 8) (hvLt : words32Nat vs < p256)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x588#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
          (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases hvEq : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hvEq] at hvLen)
  subst hvEq
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  obtain ⟨trCs, cCs, a0, a1, a2, a3, a4, a5, a6, a7, hcmCs, hexCs, hpcCs, htrCs, hnpCs,
      h1Cs, h2Cs, h10Cs, h8Cs, h9Cs, h3Cs, h4Cs, h26Cs, h27Cs, h11Cs, h12Cs, haEq⟩ :=
    c0_subfifo_csub_exec c0 im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc hlt2p hpc hnt hnp
      hld h2 h1 h10 h8 h9 h3 h4 h26 h27 h11 h12 h14
  -- Pop limb 0 (0x60e..0x618)
  let rP0 := evalMegaBlock subfifoPop0Ops cCs im0 [v0]
  have hblkP0 := coreIoExec_of_megaBlock 0 3 0x60e subfifoPop0Ops cert_subfifoPop0 cCs im0 [v0]
    hpcCs htrCs hnpCs hld (by simp [subfifoPop0Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkP0
  have hpcP0 : rP0.1.pc = 0x618#32 := by
    rw [show rP0.1.pc = cCs.pc + w32 (blockBytes subfifoPop0Ops) from evalMegaBlock_pc .., hpcCs]
    decide
  have hregP0 : getSReg rP0.1 .x8 = a0 - v0 ∧
      getSReg rP0.1 .x5 = (if a0.ult v0 then 1#32 else 0#32) := by
    simp only [rP0, subfifoPop0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      List.headD_cons, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h8Cs, and_self]
  have hfrP0 : ∀ r, r ≠ .x5 → r ≠ .x8 → r ≠ .x14 → getSReg rP0.1 r = getSReg cCs r :=
    fun r h5n h8n h14n => by
      simp only [rP0, subfifoPop0Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ (Ne.symm h5n), getSReg_setSReg_ne _ (Ne.symm h8n),
        getSReg_setSReg_ne _ (Ne.symm h14n)]
  have hb0 : (a0 - v0).toNat + v0.toNat =
      a0.toNat + (if a0.ult v0 then (1#32 : W32) else 0#32).toNat * 2 ^ 32 := by
    have h := bv32_sub_borrow a0 v0
    cases ha : a0.ult v0 <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rw [show (0#32 : W32).toNat = 0 from rfl]; exact h
    · rw [show (1#32 : W32).toNat = 1 from rfl]; exact h
  have hb001 : (if a0.ult v0 then (1#32 : W32) else 0#32) = 0#32 ∨
      (if a0.ult v0 then (1#32 : W32) else 0#32) = 1#32 := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨cP0, trP0, d0, b0, hblkP0', hpcP0', htrP0', hnpP0', hcmP0', h8P0, h5P0, hb0', hd0eq,
    hfrP0'⟩ :
      ∃ cP0 trP0 d0 b0,
        CoreIoExec 0 trP0 (fun c im => c = cCs ∧ im = im0)
          (fun c im => c = cP0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cP0.pc = 0x618#32 ∧ cP0.trapped = false ∧ cP0.pendingWb = none ∧
        commProj trP0 = [.fifoPop 0 v0] ∧
        getSReg cP0 .x8 = d0 ∧ getSReg cP0 .x5 = b0 ∧ (b0 = 0#32 ∨ b0 = 1#32) ∧
        d0.toNat + v0.toNat = a0.toNat + b0.toNat * 2 ^ 32 ∧
        ∀ r, r ≠ .x5 → r ≠ .x8 → r ≠ .x14 → getSReg cP0 r = getSReg cCs r :=
    ⟨rP0.1, rP0.2.2.2, a0 - v0, if a0.ult v0 then 1#32 else 0#32, hblkP0, hpcP0,
      (evalMegaBlock_trapped ..).trans htrCs, (evalMegaBlock_pendingWb ..).trans hnpCs, rfl,
      hregP0.1, hregP0.2, hb001, hb0, hfrP0⟩
  -- Pop limb 1 (0x618..0x62e)
  let rP1 := evalMegaBlock subfifoPop1Ops cP0 im0 [v1]
  have hblkP1 := coreIoExec_of_megaBlock 0 6 0x618 subfifoPop1Ops cert_subfifoPop1 cP0 im0 [v1]
    hpcP0' htrP0' hnpP0' hld (by simp [subfifoPop1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkP1
  have hpcP1 : rP1.1.pc = 0x62e#32 := by
    rw [show rP1.1.pc = cP0.pc + w32 (blockBytes subfifoPop1Ops) from evalMegaBlock_pc .., hpcP0']
    decide
  have h9P0 : getSReg cP0 .x9 = a1 := (hfrP0' .x9 (by decide) (by decide) (by decide)).trans h9Cs
  have hregP1 : getSReg rP1.1 .x9 = (a1 - b0) - v1 ∧
      getSReg rP1.1 .x5 = (if (a1 - b0).ult v1 then 1#32 else 0#32) +
        (if a1.ult b0 then 1#32 else 0#32) := by
    simp only [rP1, subfifoPop1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      List.headD_cons, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      h9P0, h5P0, and_self]
  have hfrP1 : ∀ r, r ≠ .x5 → r ≠ .x9 → r ≠ .x14 → r ≠ .x15 → getSReg rP1.1 r = getSReg cP0 r :=
    fun r h5n h9n h14n h15n => by
      simp only [rP1, subfifoPop1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ (Ne.symm h5n), getSReg_setSReg_ne _ (Ne.symm h9n),
        getSReg_setSReg_ne _ (Ne.symm h14n), getSReg_setSReg_ne _ (Ne.symm h15n)]
  have hx1 := subfifo_limb_exact a1 v1 b0 hb0'
  obtain ⟨cP1, trP1, d1, b1, hblkP1', hpcP1', htrP1', hnpP1', hcmP1', h9P1, h5P1, hb1', hd1eq,
    hfrP1'⟩ :
      ∃ cP1 trP1 d1 b1,
        CoreIoExec 0 trP1 (fun c im => c = cP0 ∧ im = im0)
          (fun c im => c = cP1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cP1.pc = 0x62e#32 ∧ cP1.trapped = false ∧ cP1.pendingWb = none ∧
        commProj trP1 = [.fifoPop 0 v1] ∧
        getSReg cP1 .x9 = d1 ∧ getSReg cP1 .x5 = b1 ∧ (b1 = 0#32 ∨ b1 = 1#32) ∧
        d1.toNat + v1.toNat + b0.toNat = a1.toNat + b1.toNat * 2 ^ 32 ∧
        ∀ r, r ≠ .x5 → r ≠ .x9 → r ≠ .x14 → r ≠ .x15 → getSReg cP1 r = getSReg cP0 r :=
    ⟨rP1.1, rP1.2.2.2, (a1 - b0) - v1,
      (if (a1 - b0).ult v1 then 1#32 else 0#32) + (if a1.ult b0 then 1#32 else 0#32),
      hblkP1, hpcP1, (evalMegaBlock_trapped ..).trans htrP0',
        (evalMegaBlock_pendingWb ..).trans hnpP0',
      rfl, hregP1.1, hregP1.2, hx1.1, hx1.2, hfrP1⟩
  -- Pop limbs 2..7
  obtain ⟨trP2, cP2, d2, b2, hcmP2, hexP2, hpcP2, htrP2, hnpP2, h3P2, h5P2, hb2', hd2eq, hfrP2⟩ :=
    subfifoPopReg_exec 0x62e .x3 (by simpa using cert_subfifoPopReg ⟨0,
      by decide⟩) hw3 (by decide) (by decide)
      (by decide) cP1 im0 a2 v2 b1 hb1' hpcP1' htrP1' hnpP1' hld
      ((hfrP1' .x3 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP0' .x3 (by decide) (by decide) (by decide)).trans h3Cs)) h5P1
  obtain ⟨trP3, cP3, d3, b3, hcmP3, hexP3, hpcP3, htrP3, hnpP3, h4P3, h5P3, hb3', hd3eq, hfrP3⟩ :=
    subfifoPopReg_exec 0x642 .x4 (by simpa using cert_subfifoPopReg ⟨1,
      by decide⟩) hw4 (by decide) (by decide)
      (by decide) cP2 im0 a3 v3 b2 hb2' hpcP2 htrP2 hnpP2 hld
      ((hfrP2 .x4 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP1' .x4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrP0' .x4 (by decide) (by decide) (by decide)).trans h4Cs))) h5P2
  obtain ⟨trP4, cP4, d4, b4, hcmP4, hexP4, hpcP4, htrP4, hnpP4, h26P4, h5P4, hb4', hd4eq, hfrP4⟩ :=
    subfifoPopReg_exec 0x656 .x26 (by simpa using cert_subfifoPopReg ⟨2,
      by decide⟩) hw26 (by decide) (by decide)
      (by decide) cP3 im0 a4 v4 b3 hb3' hpcP3 htrP3 hnpP3 hld
      ((hfrP3 .x26 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP2 .x26 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrP1' .x26 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfrP0' .x26 (by decide) (by decide) (by decide)).trans h26Cs)))) h5P3
  obtain ⟨trP5, cP5, d5, b5, hcmP5, hexP5, hpcP5, htrP5, hnpP5, h27P5, h5P5, hb5', hd5eq, hfrP5⟩ :=
    subfifoPopReg_exec 0x66a .x27 (by simpa using cert_subfifoPopReg ⟨3,
      by decide⟩) hw27 (by decide) (by decide)
      (by decide) cP4 im0 a5 v5 b4 hb4' hpcP4 htrP4 hnpP4 hld
      ((hfrP4 .x27 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP3 .x27 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrP2 .x27 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfrP1' .x27 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfrP0' .x27 (by decide) (by decide) (by decide)).trans h27Cs))))) h5P4
  obtain ⟨trP6, cP6, d6, b6, hcmP6, hexP6, hpcP6, htrP6, hnpP6, h11P6, h5P6, hb6', hd6eq, hfrP6⟩ :=
    subfifoPopReg_exec 0x67e .x11 (by simpa using cert_subfifoPopReg ⟨4,
      by decide⟩) hw11 (by decide) (by decide)
      (by decide) cP5 im0 a6 v6 b5 hb5' hpcP5 htrP5 hnpP5 hld
      ((hfrP5 .x11 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP4 .x11 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrP3 .x11 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfrP2 .x11 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfrP1' .x11 (by decide) (by decide) (by decide) (by decide)).trans
                ((hfrP0' .x11 (by decide) (by decide) (by decide)).trans h11Cs)))))) h5P5
  obtain ⟨trP7, cP7, d7, b7, hcmP7, hexP7, hpcP7, htrP7, hnpP7, h12P7, h5P7, hb7', hd7eq, hfrP7⟩ :=
    subfifoPopReg_exec 0x692 .x12 (by simpa using cert_subfifoPopReg ⟨5,
      by decide⟩) hw12 (by decide) (by decide)
      (by decide) cP6 im0 a7 v7 b6 hb6' hpcP6 htrP6 hnpP6 hld
      ((hfrP6 .x12 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfrP5 .x12 (by decide) (by decide) (by decide) (by decide)).trans
          ((hfrP4 .x12 (by decide) (by decide) (by decide) (by decide)).trans
            ((hfrP3 .x12 (by decide) (by decide) (by decide) (by decide)).trans
              ((hfrP2 .x12 (by decide) (by decide) (by decide) (by decide)).trans
                ((hfrP1' .x12 (by decide) (by decide) (by decide) (by decide)).trans
                  ((hfrP0' .x12 (by decide) (by decide) (by decide)).trans h12Cs))))))) h5P6
  -- Ack C1 (0x6a6..0x6ac) + jmp to 0xc4
  let rAck := evalMegaBlock subfifoAckOps cP7 im0 []
  have hblkAck := coreIoExec_of_megaBlock 0 2 0x6a6 subfifoAckOps cert_subfifoAck cP7 im0 []
    hpcP7 htrP7 hnpP7 hld (by simp [subfifoAckOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkAck
  have hpcAck : rAck.1.pc = 0x6ac#32 := by
    rw [show rAck.1.pc = cP7.pc + w32 (blockBytes subfifoAckOps) from evalMegaBlock_pc .., hpcP7]
    decide
  have hcmAck : commProj rAck.2.2.2 = [.evSet 0x40#24] := by
    dsimp only [rAck, subfifoAckOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
      BioIoOp.isComm]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, ↓reduceIte,
      Bool.false_eq_true, show getSReg cP7 .x0 = 0#32 from rfl, BitVec.zero_add]
    decide
  have hfrAck : ∀ r, r ≠ .x13 → getSReg rAck.1 r = getSReg cP7 r := fun r hrn => by
    simp only [rAck, subfifoAckOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ (Ne.symm hrn)]
  obtain ⟨cAck, trAck, hblkAck', hpcAck', htrAck', hnpAck', hcmAck', hfrAck'⟩ :
      ∃ cAck trAck,
        CoreIoExec 0 trAck (fun c im => c = cP7 ∧ im = im0)
          (fun c im => c = cAck ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) ∧
        cAck.pc = 0x6ac#32 ∧ cAck.trapped = false ∧ cAck.pendingWb = none ∧
        commProj trAck = [.evSet 0x40#24] ∧
        ∀ r, r ≠ .x13 → getSReg cAck r = getSReg cP7 r :=
    ⟨rAck.1, rAck.2.2.2, hblkAck, hpcAck, (evalMegaBlock_trapped ..).trans htrP7,
      (evalMegaBlock_pendingWb ..).trans hnpP7, hcmAck, hfrAck⟩
  have hjmp := coreIoExec_jal_tgt 0 0x6ac .x0 (-1512) 2 0xc4#32 0x6ae#32 cert_subfifoJmp
    (by decide) (by decide) (by decide) cAck im0 hpcAck' htrAck' hnpAck' hld
  let cJ := { cAck with pc := 0xc4#32 }
  have hsubEq : words32Nat [d0, d1, d2, d3, d4, d5, d6, d7] +
      words32Nat [v0, v1, v2, v3, v4, v5, v6, v7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 +
      b7.toNat * 2 ^ 256 := by
    rw [← haEq]
    exact words32Nat_sub_8 a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
      d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7
      hd0eq hd1eq hd2eq hd3eq hd4eq hd5eq hd6eq hd7eq
  have h1J : getSReg cJ .x1 = ra := by
    rw [getSReg_with_pc, hfrAck' .x1 (by decide)]
    exact (hfrP7 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP2 .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP1' .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP0' .x1 (by decide) (by decide) (by decide)).trans h1Cs)))))))
  have h2J : getSReg cJ .x2 = sp0 := by
    rw [getSReg_with_pc, hfrAck' .x2 (by decide)]
    exact (hfrP7 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP2 .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP1' .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP0' .x2 (by decide) (by decide) (by decide)).trans h2Cs)))))))
  have h10J : getSReg cJ .x10 = dstPtr := by
    rw [getSReg_with_pc, hfrAck' .x10 (by decide)]
    exact (hfrP7 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP2 .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP1' .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP0' .x10 (by decide) (by decide) (by decide)).trans h10Cs)))))))
  have h8J : getSReg cJ .x8 = d0 := by
    rw [getSReg_with_pc, hfrAck' .x8 (by decide)]
    exact (hfrP7 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP2 .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP1' .x8 (by decide) (by decide) (by decide) (by decide)).trans h8P0))))))
  have h9J : getSReg cJ .x9 = d1 := by
    rw [getSReg_with_pc, hfrAck' .x9 (by decide)]
    exact (hfrP7 .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP2 .x9 (by decide) (by decide) (by decide) (by decide)).trans h9P1)))))
  have h3J : getSReg cJ .x3 = d2 := by
    rw [getSReg_with_pc, hfrAck' .x3 (by decide)]
    exact (hfrP7 .x3 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x3 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x3 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x3 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP3 .x3 (by decide) (by decide) (by decide) (by decide)).trans h3P2))))
  have h4J : getSReg cJ .x4 = d3 := by
    rw [getSReg_with_pc, hfrAck' .x4 (by decide)]
    exact (hfrP7 .x4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP4 .x4 (by decide) (by decide) (by decide) (by decide)).trans h4P3)))
  have h26J : getSReg cJ .x26 = d4 := by
    rw [getSReg_with_pc, hfrAck' .x26 (by decide)]
    exact (hfrP7 .x26 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x26 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP5 .x26 (by decide) (by decide) (by decide) (by decide)).trans h26P4))
  have h27J : getSReg cJ .x27 = d5 := by
    rw [getSReg_with_pc, hfrAck' .x27 (by decide)]
    exact (hfrP7 .x27 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrP6 .x27 (by decide) (by decide) (by decide) (by decide)).trans h27P5)
  have h11J : getSReg cJ .x11 = d6 := by
    rw [getSReg_with_pc, hfrAck' .x11 (by decide)]
    exact (hfrP7 .x11 (by decide) (by decide) (by decide) (by decide)).trans h11P6
  have h12J : getSReg cJ .x12 = d7 := by rw [getSReg_with_pc, hfrAck' .x12 (by decide)]; exact h12P7
  have h5J : getSReg cJ .x5 = b7 := by rw [getSReg_with_pc, hfrAck' .x5 (by decide)]; exact h5P7
  obtain ⟨trE, cEnd, im1, hcmE, hexE, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End⟩ :=
    feSubCaddP_exec 0 (Or.inl rfl) cJ im0 dstPtr ra d0 d1 d2 d3 d4 d5 d6 d7 b7
      ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
      (words32Nat [v0, v1, v2, v3, v4, v5, v6, v7]) (Nat.mod_lt _ (by decide)) hvLt hb7' hsubEq
      rfl htrAck' hnpAck' hld h10J h1J hraEven h8J h9J h3J h4J h26J h27J h11J h12J h5J
      hdLo hd4 hdHi
  have hrun := (((((((((hexCs.trans
      (hblkP0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkP1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexP7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkAck'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      ((hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  refine ⟨_, cEnd, im1, ?_, hrun, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End.trans h2J⟩
  simp only [commProj_append, hcmCs, hcmP0', hcmP1', hcmP2, hcmP3, hcmP4, hcmP5, hcmP6, hcmP7,
    hcmAck', hcmE, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.cons_append, List.map]

/-! ## 5. Top-Level Core 0 Fused Multiplier Theorems -/

private theorem c0_mode1_tail_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra mode : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hmode1 : (mode &&& 3#32) = 1#32) (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x570#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0 - 64#32)
    (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeMem : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode)
    (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let sp := sp0 - 64#32
  have hspNat : (sp0 - 64#32).toNat = sp0.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspBack : (sp0 - 64#32) + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq; rw [w32_add_nat_eq (sp0 - 64#32) 64 (by omega), hspNat]; omega
  let dispOps : List (Nat × MegaMiniOp × Nat) :=
    [(0x570, .lw .x15 .x2 56, 2), (0x572, .imm .addi .x2 .x2 64, 2),
     (0x574, .imm .andi .x15 .x15 3, 2), (0x576, .imm .addi .x13 .x0 2, 2)]
  have hpD : MegaBlockPre 0 dispOps c0 im0 [] := by
    simp only [dispOps, MegaBlockPre, MegaMiniPre, h2, i64w (56 : Int64) 56#32]
    exact ⟨addr_off_local sp 56 (by rw [show sp.toNat = sp0.toNat - 64 from hspNat]; omega)
      (by rw [show sp.toNat = sp0.toNat - 64 from hspNat]; omega) (by decide),
      trivial, trivial, trivial, trivial⟩
  let rD := evalMegaBlock dispOps c0 im0 []
  have hblkD := coreIoExec_of_megaBlock 0 4 0x570 dispOps cert_c0ModeDispA c0 im0 []
    hpc hnt hnp hld hpD
  dsimp only at hblkD
  have hpcD : rD.1.pc = 0x578#32 := by
    rw [show rD.1.pc = c0.pc + w32 (blockBytes dispOps) from evalMegaBlock_pc .., hpc]; decide
  have htrD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregD : getSReg rD.1 .x2 = sp0 ∧ getSReg rD.1 .x15 = 1#32 ∧ getSReg rD.1 .x13 = 2#32 := by
    simp only [rD, dispOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, h2, hmodeMem, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (56 : Int64) 56#32, i64w (64 : Int64) 64#32, i64w (3 : Int64) 3#32,
      i64w (2 : Int64) 2#32, hspBack, hmode1, and_self]
  have hfrD : ∀ r, r ≠ .x2 → r ≠ .x13 → r ≠ .x15 → getSReg rD.1 r = getSReg c0 r :=
    fun r h2n h13n h15n => by
      simp only [rD, dispOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ (Ne.symm h2n), getSReg_setSReg_ne _ (Ne.symm h13n),
        getSReg_setSReg_ne _ (Ne.symm h15n)]
  have hbr2 := coreIoExec_branch_tgt 0 0x578 0 .x15 .x13 16 4 0x588#32 0x57c#32
    cert_c0ModeBr2 (by decide) (by decide) (by decide) rD.1 im0 hpcD htrD hnpD hld
  have hcond2 : branchCond 0 (getSReg rD.1 .x15) (getSReg rD.1 .x13) = false := by
    rw [hregD.2.1, hregD.2.2]; decide
  let cA0 := { rD.1 with pc := 0x57c#32 }
  have hbr2' : CoreIoExec 0 [(0x578#32, .pure)] (fun c im => c = rD.1 ∧ im = im0)
      (fun c im => c = cA0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond2, cA0] using hbr2
  let ackOps : List (Nat × MegaMiniOp × Nat) :=
    [(0x57c, .imm .addi .x13 .x0 0x40, 4), (0x580, .evSet .x13, 2)]
  let rA := evalMegaBlock ackOps cA0 im0 []
  have hblkA := coreIoExec_of_megaBlock 0 2 0x57c ackOps cert_c0ModeAck cA0 im0 []
    rfl htrD hnpD hld (by simp [ackOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkA
  have hpcA : rA.1.pc = 0x582#32 := by dsimp only [rA]; rw [evalMegaBlock_pc]; rfl
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans htrD
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD
  have hcmA : commProj rA.2.2.2 = [.evSet 0x40#24] := by
    dsimp only [rA, ackOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, ↓reduceIte,
      Bool.false_eq_true, show getSReg cA0 .x0 = 0#32 from rfl, BitVec.zero_add]
    decide
  have hfrA : ∀ r, r ≠ .x13 → getSReg rA.1 r = getSReg rD.1 r := fun r h13n => by
    simp only [rA, ackOps, evalMegaBlock, execMegaMini, getSReg_with_pc, cA0,
      getSReg_setSReg_ne _ (Ne.symm h13n)]
  have hbr0 := coreIoExec_branch_tgt 0 0x582 0 .x15 .x0 (-1110) 4 0x12c#32 0x586#32
    cert_c0ModeBr0 (by decide) (by decide) (by decide) rA.1 im0 hpcA htrA hnpA hld
  have hcond0 : branchCond 0 (getSReg rA.1 .x15) (getSReg rA.1 .x0) = false := by
    rw [hfrA .x15 (by decide), hregD.2.1]; rfl
  let cJ0 := { rA.1 with pc := 0x586#32 }
  have hbr0' : CoreIoExec 0 [(0x582#32, .pure)] (fun c im => c = rA.1 ∧ im = im0)
      (fun c im => c = cJ0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond0, cJ0] using hbr0
  have hjmp1 := coreIoExec_jal_tgt 0 0x586 .x0 298 2 0x6b0#32 0x588#32 cert_c0ModeJmp1
    (by decide) (by decide) (by decide) cJ0 im0 rfl htrA hnpA hld
  let cM := { cJ0 with pc := 0x6b0#32 }
  have hgetM : ∀ r, r ≠ .x2 → r ≠ .x13 → r ≠ .x15 → getSReg cM r = getSReg c0 r :=
    fun r h2n h13n h15n => by
      rw [getSReg_with_pc, getSReg_with_pc, hfrA r h13n, hfrD r h2n h13n h15n]
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩ :=
    c0_mul3_body_exec cM im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc hlt2p
      rfl htrA hnpA hld
      (by rw [getSReg_with_pc, getSReg_with_pc, hfrA .x2 (by decide), hregD.1])
      ((hgetM .x1 (by decide) (by decide) (by decide)).trans h1) hraEven
      ((hgetM .x10 (by decide) (by decide) (by decide)).trans h10)
      ((hgetM .x8 (by decide) (by decide) (by decide)).trans h8)
      ((hgetM .x9 (by decide) (by decide) (by decide)).trans h9)
      ((hgetM .x3 (by decide) (by decide) (by decide)).trans h3)
      ((hgetM .x4 (by decide) (by decide) (by decide)).trans h4)
      ((hgetM .x26 (by decide) (by decide) (by decide)).trans h26)
      ((hgetM .x27 (by decide) (by decide) (by decide)).trans h27)
      ((hgetM .x11 (by decide) (by decide) (by decide)).trans h11)
      ((hgetM .x12 (by decide) (by decide) (by decide)).trans h12)
      ((hgetM .x14 (by decide) (by decide) (by decide)).trans h14)
      hdLo hd4 hdHi
  have hcmD : commProj rD.2.2.2 = [] := rfl
  refine ⟨_, c1, im1, ?_,
    ((((hblkD.trans (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hbr0'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjmp1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩
  have _ := hcmD
  have _ := hcmA
  simp only [commProj_append, hcmB, List.append_nil]
  rfl

private theorem c0_mode2_tail_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra mode : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32) (vs : L32)
    (hvLen : vs.length = 8) (hvLt : words32Nat vs < p256)
    (hmode2 : (mode &&& 3#32) = 2#32) (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x570#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0 - 64#32)
    (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeMem : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode)
    (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
          (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let sp := sp0 - 64#32
  have hspNat : (sp0 - 64#32).toNat = sp0.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspBack : (sp0 - 64#32) + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq; rw [w32_add_nat_eq (sp0 - 64#32) 64 (by omega), hspNat]; omega
  let dispOps : List (Nat × MegaMiniOp × Nat) :=
    [(0x570, .lw .x15 .x2 56, 2), (0x572, .imm .addi .x2 .x2 64, 2),
     (0x574, .imm .andi .x15 .x15 3, 2), (0x576, .imm .addi .x13 .x0 2, 2)]
  have hpD : MegaBlockPre 0 dispOps c0 im0 [] := by
    simp only [dispOps, MegaBlockPre, MegaMiniPre, h2, i64w (56 : Int64) 56#32]
    exact ⟨addr_off_local sp 56 (by rw [show sp.toNat = sp0.toNat - 64 from hspNat]; omega)
      (by rw [show sp.toNat = sp0.toNat - 64 from hspNat]; omega) (by decide),
      trivial, trivial, trivial, trivial⟩
  let rD := evalMegaBlock dispOps c0 im0 []
  have hblkD := coreIoExec_of_megaBlock 0 4 0x570 dispOps cert_c0ModeDispA c0 im0 []
    hpc hnt hnp hld hpD
  dsimp only at hblkD
  have hpcD : rD.1.pc = 0x578#32 := by
    rw [show rD.1.pc = c0.pc + w32 (blockBytes dispOps) from evalMegaBlock_pc .., hpc]; decide
  have htrD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregD : getSReg rD.1 .x2 = sp0 ∧ getSReg rD.1 .x15 = 2#32 ∧ getSReg rD.1 .x13 = 2#32 := by
    simp only [rD, dispOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, h2, hmodeMem, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (56 : Int64) 56#32, i64w (64 : Int64) 64#32, i64w (3 : Int64) 3#32,
      i64w (2 : Int64) 2#32, hspBack, hmode2, and_self]
  have hfrD : ∀ r, r ≠ .x2 → r ≠ .x13 → r ≠ .x15 → getSReg rD.1 r = getSReg c0 r :=
    fun r h2n h13n h15n => by
      simp only [rD, dispOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ne _ (Ne.symm h2n), getSReg_setSReg_ne _ (Ne.symm h13n),
        getSReg_setSReg_ne _ (Ne.symm h15n)]
  have hbr2 := coreIoExec_branch_tgt 0 0x578 0 .x15 .x13 16 4 0x588#32 0x57c#32
    cert_c0ModeBr2 (by decide) (by decide) (by decide) rD.1 im0 hpcD htrD hnpD hld
  have hcond2 : branchCond 0 (getSReg rD.1 .x15) (getSReg rD.1 .x13) = true := by
    rw [hregD.2.1, hregD.2.2]; decide
  let cS := { rD.1 with pc := 0x588#32 }
  have hbr2' : CoreIoExec 0 [(0x578#32, .pure)] (fun c im => c = rD.1 ∧ im = im0)
      (fun c im => c = cS ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond2, cS] using hbr2
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩ :=
    c0_subfifo_body_exec cS im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt hc hlt2p
      rfl htrD hnpD hld (by rw [getSReg_with_pc]; exact hregD.1)
      (by rw [getSReg_with_pc]; exact (hfrD .x1 (by decide) (by decide) (by decide)).trans h1)
        hraEven
      (by rw [getSReg_with_pc]; exact (hfrD .x10 (by decide) (by decide) (by decide)).trans h10)
      (by rw [getSReg_with_pc]; exact (hfrD .x8 (by decide) (by decide) (by decide)).trans h8)
      (by rw [getSReg_with_pc]; exact (hfrD .x9 (by decide) (by decide) (by decide)).trans h9)
      (by rw [getSReg_with_pc]; exact (hfrD .x3 (by decide) (by decide) (by decide)).trans h3)
      (by rw [getSReg_with_pc]; exact (hfrD .x4 (by decide) (by decide) (by decide)).trans h4)
      (by rw [getSReg_with_pc]; exact (hfrD .x26 (by decide) (by decide) (by decide)).trans h26)
      (by rw [getSReg_with_pc]; exact (hfrD .x27 (by decide) (by decide) (by decide)).trans h27)
      (by rw [getSReg_with_pc]; exact (hfrD .x11 (by decide) (by decide) (by decide)).trans h11)
      (by rw [getSReg_with_pc]; exact (hfrD .x12 (by decide) (by decide) (by decide)).trans h12)
      (by rw [getSReg_with_pc]; exact (hfrD .x14 (by decide) (by decide) (by decide)).trans h14)
      hdLo hd4 hdHi
  have hcmD : commProj rD.2.2.2 = [] := rfl
  refine ⟨_, c1, im1, ?_,
    (hblkD.trans (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩
  have _ := hcmD
  simp only [commProj_append, hcmB]
  rfl

private theorem c0m_readWords_take3 {im : Imem} {ptr : W32} {ws : L32}
    (hHi : ptr.toNat + 32 ≤ 0x1000) (hRd : readWords im ptr 8 = ws) :
    readWords im ptr 3 = ws.take 3 := by
  have h := LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.readWords_append im ptr 3 5
    hHi
  rw [hRd] at h
  have h' := congrArg (List.take 3) h
  simpa [List.take_append_of_le_length,
    LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.readWords_length] using h'.symm

theorem c0_fe_mul_2c_nodisp_mul3_master_lo3_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x204#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * montMul (words32Nat as) (words32Nat bs)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hw5 : isWritableSReg .x5 = true := by decide
  let ops : List (Nat × MegaMiniOp × Nat) := [(0x204, .imm .addi .x5 .x0 1, 2)]
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk0 : CoreIoExec 0 r0.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r0.1 .x13 v) ∧ im = im0) :=
    coreIoExec_of_megaBlock_x13 0 1 0x204 ops cert_c0NodispMul3 (by decide) c0 im0 []
      hpc hnt hnp hld (by simp [ops, MegaBlockPre, MegaMiniPre])
  have hreg0 : getSReg r0.1 .x2 = sp0 ∧ getSReg r0.1 .x1 = ra ∧ getSReg r0.1 .x10 = dstPtr ∧
      getSReg r0.1 .x11 = aPtr ∧ getSReg r0.1 .x12 = bPtr ∧ getSReg r0.1 .x5 = 1#32 := by
    simp only [r0, ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, hsp, hra, ha0, ha1, ha2,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, i64w (1 : Int64) 1#32, and_self]
  have hpc0 : r0.1.pc = 0x206#32 := by dsimp only [r0]; rw [evalMegaBlock_pc, hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  let cJ := { r0.1 with pc := w32 (masterBodyBase true) }
  have hjmp : CoreIoExec 0 [(0x206#32, .pure)]
      (fun c im => (∃ v, c = setSReg r0.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 0x206 .x0 62 2 (w32 (masterBodyBase true)) 0x208#32
      cert_c0NodispMul3Jmp (by decide) (by decide) (by decide) (setSReg r0.1 .x13 v) im0
      (by simp only [setSReg_pc, hpc0]) (by simp only [setSReg_trapped, htr0])
      (by simp only [setSReg_pendingWb, hnp0]) hld
    exact h1.conseq (fun _ _ h => h)
      (fun c im h => ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]⟩, h.2.1⟩)
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_lo3_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 1#32 as bs haLen hbLen haLt hbLt
      rfl htr0 hnp0 hld
      (by rw [getSReg_with_pc]; exact hreg0.1) (by rw [getSReg_with_pc]; exact hreg0.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.1) (by rw [getSReg_with_pc]; exact hreg0.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2.2)
      hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode1_tail_exec cM imM dstPtr sp0 ra 1#32 u0 u1 u2 u3 u4 u5 u6 u7 carry
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by omega) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  have h3mod : (3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256 =
      (3 * montMul (words32Nat as) (words32Nat bs)) % p256 := by
    have hmLt : montMul (words32Nat as) (words32Nat bs) < p256 := by
      unfold montMul; exact Nat.mod_lt _ (by decide)
    calc (3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256
      _ = (3 % p256 * ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] +
            carry.toNat * 2 ^ 256) % p256)) % p256 := Nat.mul_mod ..
      _ = (3 % p256 * (montMul (words32Nat as) (words32Nat bs) % p256)) % p256 := by
            rw [hmod, Nat.mod_eq_of_lt hmLt]
      _ = (3 * montMul (words32Nat as) (words32Nat bs)) % p256 := (Nat.mul_mod ..).symm
  rw [h3mod] at hrdT
  have hcm0 : commProj r0.2.2.2 = [] := rfl
  refine ⟨_, c1, im1, ?_,
    ((hblk0.trans hjmp).trans hexM).trans
      (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcm0, hcmM, hcmT,
    ite_eq_right (by decide : ¬ ((1#32 &&& 4#32 : W32) ≠ 0#32))]
  simp only [commProj, BioIoOp.isComm, masterFid, Bool.false_eq_true, ↓reduceIte, List.nil_append]

theorem c0_fe_mul_2c_nodisp_mul3_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x204#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * montMul (words32Nat as) (words32Nat bs)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    c0_fe_mul_2c_nodisp_mul3_master_lo3_exec c0 im0 dstPtr aPtr bPtr sp0 ra as bs haLen hbLen
      haLt hbLt hpc hnt hnp hld hsp hra hraEven ha0 ha1 ha2 hspLo hsp4 hspHi hdLo hd4 hdHi
      ha4 (by omega) (c0m_readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

theorem c0_fe_mul_2c_nodisp_subfifo_master_lo3_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x208#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hw5 : isWritableSReg .x5 = true := by decide
  let ops : List (Nat × MegaMiniOp × Nat) := [(0x208, .imm .addi .x5 .x0 2, 2)]
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk0 : CoreIoExec 0 r0.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r0.1 .x13 v) ∧ im = im0) :=
    coreIoExec_of_megaBlock_x13 0 1 0x208 ops cert_c0NodispSubfifo (by decide) c0 im0 []
      hpc hnt hnp hld (by simp [ops, MegaBlockPre, MegaMiniPre])
  have hreg0 : getSReg r0.1 .x2 = sp0 ∧ getSReg r0.1 .x1 = ra ∧ getSReg r0.1 .x10 = dstPtr ∧
      getSReg r0.1 .x11 = aPtr ∧ getSReg r0.1 .x12 = bPtr ∧ getSReg r0.1 .x5 = 2#32 := by
    simp only [r0, ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, hsp, hra, ha0, ha1, ha2,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, i64w (2 : Int64) 2#32, and_self]
  have hpc0 : r0.1.pc = 0x20a#32 := by dsimp only [r0]; rw [evalMegaBlock_pc, hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  let cJ := { r0.1 with pc := w32 (masterBodyBase true) }
  have hjmp : CoreIoExec 0 [(0x20a#32, .pure)]
      (fun c im => (∃ v, c = setSReg r0.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 0x20a .x0 58 2 (w32 (masterBodyBase true)) 0x20c#32
      cert_c0NodispSubfifoJmp (by decide) (by decide) (by decide) (setSReg r0.1 .x13 v) im0
      (by simp only [setSReg_pc, hpc0]) (by simp only [setSReg_trapped, htr0])
      (by simp only [setSReg_pendingWb, hnp0]) hld
    exact h1.conseq (fun _ _ h => h)
      (fun c im h => ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]⟩, h.2.1⟩)
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_lo3_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 2#32 as bs haLen hbLen haLt hbLt
      rfl htr0 hnp0 hld
      (by rw [getSReg_with_pc]; exact hreg0.1) (by rw [getSReg_with_pc]; exact hreg0.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.1) (by rw [getSReg_with_pc]; exact hreg0.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hreg0.2.2.2.2.2)
      hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode2_tail_exec cM imM dstPtr sp0 ra 2#32 u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by omega) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  have hcm0 : commProj r0.2.2.2 = [] := rfl
  refine ⟨_, c1, im1, ?_,
    ((hblk0.trans hjmp).trans hexM).trans
      (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcm0, hcmM, hcmT,
    ite_eq_right (by decide : ¬ ((2#32 &&& 4#32 : W32) ≠ 0#32))]
  simp only [commProj, BioIoOp.isComm, masterFid, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_assoc]

theorem c0_fe_mul_2c_nodisp_subfifo_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x208#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    c0_fe_mul_2c_nodisp_subfifo_master_lo3_exec c0 im0 dstPtr aPtr bPtr sp0 ra as bs vs haLen
      hbLen hvLen haLt hbLt hvLt hpc hnt hnp hld hsp hra hraEven ha0 ha1 ha2 hspLo hsp4 hspHi
      hdLo hd4 hdHi ha4 (by omega) (c0m_readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

theorem c0_fe_mul_2c_disp_subfifo_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x20c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 0) ++
        [.evWait 0x80#32, .evClr 0x80#24] ++
        H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h5D, hfrD⟩ :=
    masterDisp_exec true 0x20c 6 cert_c0DispSubA cert_c0DispSubB c0 im0 aPtr bPtr as bs
      haLen hbLen hpc hnt hnp hld ha1 ha2 ha4 haHi haRead hb4 hbHi hbRead
  let nopOps : List (Nat × MegaMiniOp × Nat) := [(0x242, .nop, 2)]
  let rN := evalMegaBlock nopOps cD im0 []
  have hblkN := coreIoExec_of_megaBlock 0 1 0x242 nopOps cert_c0DispSubNop cD im0 []
    hpcD hntD hnpD hld (by simp [nopOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkN
  have hpcN : rN.1.pc = w32 (masterBodyBase true) := by
    rw [show rN.1.pc = cD.pc + w32 (blockBytes nopOps) from evalMegaBlock_pc .., hpcD]; decide
  have hgetN : ∀ r, getSReg rN.1 r = getSReg cD r := fun r => by
    simp only [rN, nopOps, evalMegaBlock, execMegaMini, getSReg_with_pc]
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_exec true rN.1 im0 dstPtr aPtr bPtr sp0 ra 6#32 as bs haLen hbLen haLt hbLt
      hpcN ((evalMegaBlock_trapped ..).trans hntD) ((evalMegaBlock_pendingWb ..).trans hnpD) hld
      ((hgetN .x2).trans ((hfrD .x2 (by decide) (by decide)).trans hsp))
      ((hgetN .x1).trans ((hfrD .x1 (by decide) (by decide)).trans hra))
      ((hgetN .x10).trans ((hfrD .x10 (by decide) (by decide)).trans ha0))
      ((hgetN .x11).trans ((hfrD .x11 (by decide) (by decide)).trans ha1))
      ((hgetN .x12).trans ((hfrD .x12 (by decide) (by decide)).trans ha2))
      ((hgetN .x5).trans h5D) hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode2_tail_exec cM imM dstPtr sp0 ra 6#32 u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by omega) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  have hcmN : commProj rN.2.2.2 = [] := rfl
  refine ⟨_, c1, im1, ?_,
    ((hexD.trans (hblkN.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcmD, hcmN, hcmM, hcmT,
    ite_eq_left (by decide : (6#32 &&& 4#32 : W32) ≠ 0#32)]
  simp only [masterFid, masterWaitMask, ↓reduceIte,
    show BitVec.setWidth 32 (0x80#24 : BitVec 24) = 0x80#32 from rfl,
    List.append_nil, List.append_assoc]

theorem c0_mul_subfifo_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x7ac#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 0) ++
        [.evWait 0x80#32, .evClr 0x80#24] ++
        H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hjmp := coreIoExec_jal_tgt 0 0x7ac .x0 (-1440) 2 0x20c#32 0x7ae#32 cert_c0MulSubfifoJmp
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { c0 with pc := 0x20c#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_disp_subfifo_master_exec cJ im0 dstPtr aPtr bPtr sp0 ra as bs vs
      haLen hbLen hvLen haLt hbLt hvLt rfl hnt hnp hld
      (by rw [getSReg_with_pc]; exact hsp) (by rw [getSReg_with_pc]; exact hra) hraEven
      (by rw [getSReg_with_pc]; exact ha0) (by rw [getSReg_with_pc]; exact ha1)
      (by rw [getSReg_with_pc]; exact ha2) hspLo hsp4 hspHi hdLo hd4 hdHi
      ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  exact ⟨_, c1, im1, by rw [commProj_append, hcmM]; rfl,
    hjmp.trans (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
