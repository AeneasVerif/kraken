/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldReduce
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqrHelpers
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqrExec

/-!
# Field Squaring `fe_sqr` (`X25519_1Bio.FieldSqr`)

Kernel-verified machine-code specification of `fe_sqr` (`0x019c`, 15-column rotating Comba squaring
chaining via `j .Lreduce512` into `reduce512_spec`) over pure `BioIsa.stepCore` (ZERO `Kraken`
types in any public signature).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private Address, FIFO, and Extra Comba Executors -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat}
    (hk : k < 2 ^ 32) (hle : k ≤ a.toNat) (_hhi : a.toNat < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind
private theorem bv32_m48_p48 (a : BitVec 32) : a + 0xffffffd0#32 + 48#32 = a := by grind
private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl
private theorem v4_get2 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 2 = c := rfl
private theorem v4_set2 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 2 v = Vec4.mk a b v d :=
  rfl

private theorem fifoPush_0 (v l : BitVec 32) : BioFifo.push ⟨[], l⟩ v = ⟨[v], l⟩ := rfl
private theorem fifoPush_1 (v0 v1 l : BitVec 32) : BioFifo.push ⟨[v0], l⟩ v1 = ⟨[v0, v1], l⟩ := rfl
private theorem fifoPop_2 (v0 v1 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1], l⟩ = (v0, ⟨[v1], v0⟩) := rfl
private theorem fifoPop_1 (v0 l : BitVec 32) : BioFifo.pop ⟨[v0], l⟩ = (v0, ⟨[], v0⟩) := rfl

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
private theorem i64_12_w32 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
private theorem i64_16_w32 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
private theorem i64_20_w32 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
private theorem i64_24_w32 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_m48_w32 : (-48 : Int64).toBitVec.setWidth 32 = 0xffffffd0#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl

private theorem getSReg_setSReg_x13 (c : BioCoreState) (p : BitVec 32)
    (r : Kraken.RISCV.Reg) (v : BitVec 32) (h : r ≠ .x13) :
    getSReg { setSReg c .x13 v with pc := p } r = getSReg c r := by
  cases r <;> simp_all [getSReg, setSReg, BioRegs.get, BioRegs.set]

private theorem evalSLBlock_cons2 (a b : Nat × MiniOp × Nat) (rest : List (Nat × MiniOp × Nat))
    (c : BioCoreState) (sh : BioSharedState) :
    evalSLBlock (a :: b :: rest) c sh =
      let p := evalSLBlock [a, b] c sh
      evalSLBlock rest p.1 p.2 := rfl

private theorem sqr_cmac_noc2_exec (rot : Fin 3) {pc : Nat} {pcNext : BitVec 32}
    {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32} {sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 6 =
      some (sqrCmacNoC2Ops pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 = pcNext)
    (hload : x25519Loaded sh) (hrxNe : rx ≠ .x13) (hryNe : ry ≠ .x13)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy)
    (hlt : (sqrRot3Vals t0 t1 t2 rot).1.toNat + 2 ^ 32 * (sqrRot3Vals t0 t1 t2 rot).2.1.toNat +
      vx.toNat * vy.toNat < 2 ^ 64) :
    let (c0, c1, c2) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (sqrCmacNoC2PCs pc)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u2 = c2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat = c0.toNat + 2 ^ 32 * c1.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, c1v, sqrRot3Regs, sqrRot3Vals, sqrCmacNoC2Ops] at hdec hlt ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 6 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    have h2 : evalSLBlock
        [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)] cIn sh =
        (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1,
            vx * vy, Kraken.RISCV.rvMulhu vx vy, x15⟩, a6, a7, false, none⟩, sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setSReg_x13 _ _ _ _ hrxNe, getSReg_setSReg_x13 _ _ _ _ hryNe, hrx, hry]
      rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    dsimp only [evalSLBlock, execMini, evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get,
      List.map] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_noc2_arith vx vy c0v c1v hlt
    dsimp only [c0v, c1v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, har⟩ }

private theorem sqr_cmac_c1z_exec (rot : Fin 3) {pc : Nat} {pcNext : BitVec 32}
    {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32} {sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 5 =
      some (sqrCmacC1zOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = pcNext)
    (hload : x25519Loaded sh) (hrxNe : rx ≠ .x13) (hryNe : ry ≠ .x13)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy) :
    let (c0, _, c2) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (sqrCmacC1zPCs pc)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u2 = c2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat = c0.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let r1 := (sqrRot3Regs rot).2.1
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, r1, sqrRot3Regs, sqrRot3Vals, sqrCmacC1zOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc,
        ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 5 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    have h2 : evalSLBlock
        [(pc, .bin .mul .x13 rx ry, 4),
         (pc + 4, .bin .mulhu r1 rx ry, 4)] cIn sh =
        (setSReg ⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, x14, x15⟩,
          a6, a7, false, none⟩ r1 (Kraken.RISCV.rvMulhu vx vy), sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp, r1, sqrRot3Regs]
      rw [getSReg_setSReg_x13 _ _ _ _ hrxNe, getSReg_setSReg_x13 _ _ _ _ hryNe, hrx, hry]
      rfl
    rw [evalSLBlock_cons2] at hblk
    dsimp only [r1, sqrRot3Regs] at h2
    rw [h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    dsimp only [evalSLBlock, execMini, evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get,
      List.map] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_c1z_arith vx vy c0v
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, har⟩ }

/-! ## Decoded Straight-Line Blocks & Per-Macro Checks for `fe_sqr` (`0x019c..0x06b0`) -/

private noncomputable def sqrPro1Ops : List (Nat × MiniOp × Nat) :=
  [(412, .imm .addi .x2 .x2 (-48), 2), (414, .fifoPush 2 .x10, 2), (416, .fifoPush 2 .x1, 2),
   (418, .lw .x12 .x11 4, 2), (420, .lw .x8 .x11 8, 2), (422, .lw .x9 .x11 12, 2),
   (424, .lw .x13 .x11 20, 2), (426, .bin .add .x4 .x0 .x13, 2)]

private noncomputable def sqrPro2Ops : List (Nat × MiniOp × Nat) :=
  [(428, .lw .x3 .x11 16, 4), (432, .lw .x26 .x11 24, 4), (436, .lw .x27 .x11 28, 4),
   (440, .lw .x11 .x11 0, 2), (442, .imm .addi .x10 .x0 0, 2),
   (444, .bin .mul .x13 .x11 .x11, 4), (448, .bin .mulhu .x1 .x11 .x11, 4),
   (452, .sw .x13 .x2 0, 2), (454, .imm .addi .x7 .x0 0, 2),
   (456, .bin .mul .x5 .x11 .x12, 4), (460, .bin .mulhu .x6 .x11 .x12, 4)]

private noncomputable def sqrCol12FinOps : List (Nat × MiniOp × Nat) :=
  [(1580, .bin .mul .x14 .x26 .x26, 4), (1584, .bin .mulhu .x15 .x26 .x26, 4),
   (1588, .imm .srli .x13 .x7 31, 4), (1592, .imm .slli .x7 .x7 1, 2),
   (1594, .bin .add .x7 .x7 .x10, 2), (1596, .bin .add .x10 .x0 .x13, 2),
   (1598, .bin .add .x14 .x14 .x1, 2), (1600, .bin .sltu .x13 .x14 .x1, 4),
   (1604, .bin .add .x14 .x14 .x7, 2), (1606, .bin .add .x3 .x0 .x14, 2),
   (1608, .bin .sltu .x7 .x14 .x7, 4), (1612, .bin .add .x1 .x15 .x13, 4),
   (1616, .bin .add .x1 .x1 .x7, 4)]

private noncomputable def sqrCol13FinOps : List (Nat × MiniOp × Nat) :=
  [(1640, .imm .srli .x13 .x5 31, 4), (1644, .imm .slli .x5 .x5 1, 2),
   (1646, .bin .add .x5 .x5 .x10, 2), (1648, .bin .add .x10 .x0 .x13, 2),
   (1650, .bin .add .x5 .x5 .x1, 2), (1652, .bin .sltu .x1 .x5 .x1, 4),
   (1656, .imm .addi .x26 .x5 0, 4)]

private noncomputable def sqrCol14FinOps : List (Nat × MiniOp × Nat) :=
  [(1660, .bin .mul .x14 .x27 .x27, 4), (1664, .bin .mulhu .x15 .x27 .x27, 4),
   (1668, .imm .srli .x13 .x6 31, 4), (1672, .imm .slli .x6 .x6 1, 2),
   (1674, .bin .add .x6 .x6 .x10, 2), (1676, .bin .add .x10 .x0 .x13, 2),
   (1678, .bin .add .x14 .x14 .x1, 2), (1680, .bin .sltu .x13 .x14 .x1, 4),
   (1684, .bin .add .x14 .x14 .x6, 2), (1686, .bin .add .x8 .x0 .x14, 2),
   (1688, .bin .sltu .x6 .x14 .x6, 4), (1692, .bin .add .x1 .x15 .x13, 4),
   (1696, .bin .add .x1 .x1 .x6, 4)]

private noncomputable def sqrEpiOps : List (Nat × MiniOp × Nat) :=
  [(1700, .bin .add .x5 .x1 .x10, 4), (1704, .bin .add .x6 .x0 .x8, 2),
   (1706, .bin .add .x27 .x0 .x26, 2), (1708, .fifoPop .x10 2, 2), (1710, .fifoPop .x1 2, 2)]

private theorem sqrPro1_dec : decodeSLBlock 412 8 = some sqrPro1Ops := by decide
private theorem sqrPro2_dec : decodeSLBlock 428 11 = some sqrPro2Ops := by decide
private theorem c1f_dec : decodeSLBlock 464 7 = some (sqrFinOddOps 464 4 .x5) := by decide
private theorem c2m_dec : decodeSLBlock 484 6 = some (sqrCmacNoC2Ops 484 .x11 .x8 .x6 .x7) := by
  decide
private theorem c2f_dec : decodeSLBlock 504 13 = some (sqrFinEvenOps 504 8 .x12 .x6) := by decide
private theorem c3m0_dec : decodeSLBlock 544 5 = some (sqrCmacC1zOps 544 .x11 .x9 .x7 .x5) := by
  decide
private theorem c3m1_dec : decodeSLBlock 564 9 = some (sqrCmacFirstOps 564 .x12 .x8 .x7 .x5 .x6) :=
  by decide
private theorem c3f_dec : decodeSLBlock 596 7 = some (sqrFinOddOps 596 12 .x7) := by decide
private theorem c4m0_dec : decodeSLBlock 616 9 = some (sqrCmacFirstOps 616 .x11 .x3 .x5 .x6 .x7) :=
  by decide
private theorem c4m1_dec : decodeSLBlock 648 10 = some (sqrCmacOps 648 .x12 .x9 .x5 .x6 .x7) := by
  decide
private theorem c4f_dec : decodeSLBlock 680 13 = some (sqrFinEvenOps 680 16 .x8 .x5) := by decide
private theorem c5m0_dec : decodeSLBlock 720 9 = some (sqrCmacFirstOps 720 .x11 .x4 .x6 .x7 .x5) :=
  by decide
private theorem c5m1_dec : decodeSLBlock 752 10 = some (sqrCmacOps 752 .x12 .x3 .x6 .x7 .x5) := by
  decide
private theorem c5m2_dec : decodeSLBlock 784 10 = some (sqrCmacOps 784 .x8 .x9 .x6 .x7 .x5) := by
  decide
private theorem c5f_dec : decodeSLBlock 816 7 = some (sqrFinOddOps 816 20 .x6) := by decide
private theorem c6m0_dec : decodeSLBlock 836 9 = some (sqrCmacFirstOps 836 .x11 .x26 .x7 .x5 .x6) :=
  by decide
private theorem c6m1_dec : decodeSLBlock 868 10 = some (sqrCmacOps 868 .x12 .x4 .x7 .x5 .x6) := by
  decide
private theorem c6m2_dec : decodeSLBlock 900 10 = some (sqrCmacOps 900 .x8 .x3 .x7 .x5 .x6) := by
  decide
private theorem c6f_dec : decodeSLBlock 932 13 = some (sqrFinEvenOps 932 24 .x9 .x7) := by decide
private theorem c7m0_dec : decodeSLBlock 972 9 = some (sqrCmacFirstOps 972 .x11 .x27 .x5 .x6 .x7) :=
  by decide
private theorem c7m1_dec : decodeSLBlock 1004 10 = some (sqrCmacOps 1004 .x12 .x26 .x5 .x6 .x7) :=
  by decide
private theorem c7m2_dec : decodeSLBlock 1036 10 = some (sqrCmacOps 1036 .x8 .x4 .x5 .x6 .x7) := by
  decide
private theorem c7m3_dec : decodeSLBlock 1068 10 = some (sqrCmacOps 1068 .x9 .x3 .x5 .x6 .x7) := by
  decide
private theorem c7f_dec : decodeSLBlock 1100 7 = some (sqrFinOddOps 1100 28 .x5) := by decide
private theorem c8m0_dec : decodeSLBlock 1120 9 =
  some (sqrCmacFirstOps 1120 .x12 .x27 .x6 .x7 .x5) := by decide
private theorem c8m1_dec : decodeSLBlock 1152 10 = some (sqrCmacOps 1152 .x8 .x26 .x6 .x7 .x5) := by
  decide
private theorem c8m2_dec : decodeSLBlock 1184 10 = some (sqrCmacOps 1184 .x9 .x4 .x6 .x7 .x5) := by
  decide
private theorem c8f_dec : decodeSLBlock 1216 13 = some (sqrFinEvenOps 1216 32 .x3 .x6) := by decide
private theorem c9m0_dec : decodeSLBlock 1256 9 =
  some (sqrCmacFirstOps 1256 .x8 .x27 .x7 .x5 .x6) := by decide
private theorem c9m1_dec : decodeSLBlock 1288 10 = some (sqrCmacOps 1288 .x9 .x26 .x7 .x5 .x6) := by
  decide
private theorem c9m2_dec : decodeSLBlock 1320 10 = some (sqrCmacOps 1320 .x3 .x4 .x7 .x5 .x6) := by
  decide
private theorem c9f_dec : decodeSLBlock 1352 7 = some (sqrFinOddOps 1352 36 .x7) := by decide
private theorem c10m0_dec : decodeSLBlock 1372 9 =
  some (sqrCmacFirstOps 1372 .x9 .x27 .x5 .x6 .x7) := by decide
private theorem c10m1_dec : decodeSLBlock 1404 10 = some (sqrCmacOps 1404 .x3 .x26 .x5 .x6 .x7) :=
  by decide
private theorem c10f_dec : decodeSLBlock 1436 13 = some (sqrFinEvenOps 1436 40 .x4 .x5) := by decide
private theorem c11m0_dec : decodeSLBlock 1476 9 =
  some (sqrCmacFirstOps 1476 .x3 .x27 .x6 .x7 .x5) := by decide
private theorem c11m1_dec : decodeSLBlock 1508 10 = some (sqrCmacOps 1508 .x4 .x26 .x6 .x7 .x5) :=
  by decide
private theorem c11f_dec : decodeSLBlock 1540 7 = some (sqrFinOddOps 1540 44 .x6) := by decide
private theorem c12m0_dec : decodeSLBlock 1560 6 = some (sqrCmacNoC2Ops 1560 .x4 .x27 .x7 .x5) := by
  decide
private theorem c12f_dec : decodeSLBlock 1580 13 = some sqrCol12FinOps := by decide
private theorem c13m0_dec : decodeSLBlock 1620 5 = some (sqrCmacC1zOps 1620 .x26 .x27 .x5 .x6) := by
  decide
private theorem c13f_dec : decodeSLBlock 1640 7 = some sqrCol13FinOps := by decide
private theorem c14f_dec : decodeSLBlock 1660 13 = some sqrCol14FinOps := by decide
private theorem sqrEpi_dec : decodeSLBlock 1700 5 = some sqrEpiOps := by decide

@[expose] public section

def pcOfNats (ps : List Nat) : List (BitVec 32) := ps.map (BitVec.ofNat 32)

def sqrCols0to4PCs : List (BitVec 32) :=
  pcOfNats [412, 414, 416, 418, 420, 422, 424, 426,
    428, 432, 436, 440, 442, 444, 448, 452, 454, 456, 460,
    464, 468, 470, 472, 474, 476, 480,
    484, 488, 492, 494, 496, 500,
    504, 508, 512, 516, 518, 520, 522, 524, 528, 530, 532, 536, 540,
    544, 548, 552, 556, 560,
    564, 568, 572, 574, 576, 580, 584, 588, 592,
    596, 600, 602, 604, 606, 608, 612,
    616, 620, 624, 626, 628, 632, 636, 640, 644,
    648, 652, 656, 658, 660, 664, 668, 670, 672, 676,
    680, 684, 688, 692, 694, 696, 698, 700, 704, 706, 708, 712, 716]

def sqrCols5to9PCs : List (BitVec 32) :=
  pcOfNats [720, 724, 728, 730, 732, 736, 740, 744, 748,
    752, 756, 760, 762, 764, 768, 772, 774, 776, 780,
    784, 788, 792, 794, 796, 800, 804, 806, 808, 812,
    816, 820, 822, 824, 826, 828, 832,
    836, 840, 844, 846, 848, 852, 856, 860, 864,
    868, 872, 876, 878, 880, 884, 888, 890, 892, 896,
    900, 904, 908, 910, 912, 916, 920, 922, 924, 928,
    932, 936, 940, 944, 946, 948, 950, 952, 956, 958, 960, 964, 968,
    972, 976, 980, 982, 984, 988, 992, 996, 1000,
    1004, 1008, 1012, 1014, 1016, 1020, 1024, 1026, 1028, 1032,
    1036, 1040, 1044, 1046, 1048, 1052, 1056, 1058, 1060, 1064,
    1068, 1072, 1076, 1078, 1080, 1084, 1088, 1090, 1092, 1096,
    1100, 1104, 1106, 1108, 1110, 1112, 1116,
    1120, 1124, 1128, 1130, 1132, 1136, 1140, 1144, 1148,
    1152, 1156, 1160, 1162, 1164, 1168, 1172, 1174, 1176, 1180,
    1184, 1188, 1192, 1194, 1196, 1200, 1204, 1206, 1208, 1212,
    1216, 1220, 1224, 1228, 1230, 1232, 1234, 1236, 1240, 1242, 1244, 1248, 1252,
    1256, 1260, 1264, 1266, 1268, 1272, 1276, 1280, 1284,
    1288, 1292, 1296, 1298, 1300, 1304, 1308, 1310, 1312, 1316,
    1320, 1324, 1328, 1330, 1332, 1336, 1340, 1342, 1344, 1348,
    1352, 1356, 1358, 1360, 1362, 1364, 1368]

def sqrCols10to15PCs : List (BitVec 32) :=
  pcOfNats [1372, 1376, 1380, 1382, 1384, 1388, 1392, 1396, 1400,
    1404, 1408, 1412, 1414, 1416, 1420, 1424, 1426, 1428, 1432,
    1436, 1440, 1444, 1448, 1450, 1452, 1454, 1456, 1460, 1462, 1464, 1468, 1472,
    1476, 1480, 1484, 1486, 1488, 1492, 1496, 1500, 1504,
    1508, 1512, 1516, 1518, 1520, 1524, 1528, 1530, 1532, 1536,
    1540, 1544, 1546, 1548, 1550, 1552, 1556,
    1560, 1564, 1568, 1570, 1572, 1576,
    1580, 1584, 1588, 1592, 1594, 1596, 1598, 1600, 1604, 1606, 1608, 1612, 1616,
    1620, 1624, 1628, 1632, 1636,
    1640, 1644, 1646, 1648, 1650, 1652, 1656,
    1660, 1664, 1668, 1672, 1674, 1676, 1678, 1680, 1684, 1686, 1688, 1692, 1696,
    1700, 1704, 1706, 1708, 1710]

def feSqrPCs : List (BitVec 32) :=
  sqrCols0to4PCs ++ sqrCols5to9PCs ++ sqrCols10to15PCs ++ [0x06b0#32] ++ reduce512PCs

end

/-! ## Private 3-Stage Column Proofs (`Cols 0..4`, `Cols 5..9`, `Cols 10..15`) -/

private theorem bv32_prod_bound (x y : BitVec 32) :
    x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)

private theorem sqr_col_fin {o dsq wOut diag pSum dsqIn wIn c0 : Nat}
    (hf : o + 2 ^ 32 * dsq = diag + 2 * c0 + dsqIn)
    (hm : c0 + 2 ^ 32 * wOut = wIn + pSum) :
    o + 2 ^ 32 * (dsq + 2 * wOut) = diag + 2 * pSum + dsqIn + 2 * wIn := by
  omega

private theorem sqr_col_fin_odd {o dsq wOut pSum dsqIn wIn c0 : Nat}
    (hf : o + 2 ^ 32 * dsq = 2 * c0 + dsqIn)
    (hm : c0 + 2 ^ 32 * wOut = wIn + pSum) :
    o + 2 ^ 32 * (dsq + 2 * wOut) = 2 * pSum + dsqIn + 2 * wIn := by
  omega

private theorem sqr_mac2 {x0 y0 x1 y1 z1 x2 y2 z2 p0 p1 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1) :
    x2 + 2 ^ 32 * (y2 + 2 ^ 32 * z2) = (x0 + 2 ^ 32 * y0) + (p0 + p1) := by
  omega

private theorem sqr_mac3 {x0 y0 x1 y1 z1 x2 y2 z2 x3 y3 z3 p0 p1 p2 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1)
    (h3 : x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 = x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 + p2) :
    x3 + 2 ^ 32 * (y3 + 2 ^ 32 * z3) = (x0 + 2 ^ 32 * y0) + (p0 + p1 + p2) := by
  omega

private theorem sqr_mac4 {x0 y0 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 p0 p1 p2 p3 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1)
    (h3 : x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 = x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 + p2)
    (h4 : x4 + 2 ^ 32 * y4 + 2 ^ 64 * z4 = x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 + p3) :
    x4 + 2 ^ 32 * (y4 + 2 ^ 32 * z4) = (x0 + 2 ^ 32 * y0) + (p0 + p1 + p2 + p3) := by
  omega

private theorem sqr_hc2_step1 {n : Nat} (h : n ≤ 2) : n + 2 < 2 ^ 32 := by omega
private theorem sqr_hc2_step2 {a b : Nat} (ha : a ≤ 2) (hb : b ≤ a + 2) : b + 2 < 2 ^ 32 := by omega
private theorem sqr_hc2_step3 {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ a + 2) (hc : c ≤ b + 2) :
    c + 2 < 2 ^ 32 := by omega

private theorem sqr_noc2_bd0 (x y c0 : BitVec 32) :
    c0.toNat + 2 ^ 32 * (0#32 : BitVec 32).toNat + x.toNat * y.toNat < 2 ^ 64 := by
  have := bv32_prod_bound x y
  have := c0.isLt
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl]
  omega

private theorem sqr_col1_eq {o1 dsq1 p01Lo p01Hi a0a1 k0 : Nat}
    (hfin : o1 + 2 ^ 32 * dsq1 = 2 * p01Lo + 0 + k0)
    (hp : p01Lo + 2 ^ 32 * p01Hi = a0a1) :
    o1 + 2 ^ 32 * (dsq1 + 2 * p01Hi) = 2 * a0a1 + k0 := by omega

private theorem sqr_col2_eq {o2 dsq2 c0 c1 p01Hi a1sq a0a2 k1 : Nat}
    (hfin : o2 + 2 ^ 32 * dsq2 = a1sq + 2 * c0 + k1)
    (hm : c0 + 2 ^ 32 * c1 = p01Hi + 2 ^ 32 * 0 + a0a2) :
    o2 + 2 ^ 32 * (dsq2 + 2 * c1) = a1sq + 2 * a0a2 + k1 + 2 * p01Hi := by omega

private theorem sqr_col3_eq {o3 dsq3 c0 c1 c2 a0a3 a1a2 k2 w2 t0 t1 : Nat}
    (hfin : o3 + 2 ^ 32 * dsq3 = 2 * c0 + k2)
    (ha : t0 + 2 ^ 32 * t1 = w2 + a0a3)
    (hb : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = t0 + 2 ^ 32 * t1 + a1a2) :
    o3 + 2 ^ 32 * (dsq3 + 2 * (c1 + 2 ^ 32 * c2)) = 2 * (a0a3 + a1a2) + k2 + 2 * w2 := by omega

private theorem sqr_c4_t2_le_3 {c0 c1 c2 : BitVec 32} (a0 a4 a1 a3 : BitVec 32)
    {w0 w1 w2 x0 x1 : Nat}
    (h1 : w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 = x0 + 2 ^ 32 * x1 + a0.toNat * a4.toNat)
    (h2 : c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat =
      w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 + a1.toNat * a3.toNat)
    (hx : x0 < 2 ^ 32) (hx1 : x1 ≤ 2) : c2.toNat ≤ 3 := by
  have := bv32_prod_bound a0 a4
  have := bv32_prod_bound a1 a3
  omega

private theorem sqr_w11_lt (a3 a7 a4 a6 a5 : BitVec 32)
    {t0 t1 x0 x1 x2 y0 y1 y2 z0 z1 z2 w0 w1 w2 : Nat}
    (hw9 : t0 + 2 ^ 32 * t1 < 4 * 2 ^ 32)
    (h10a : x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 = t0 + 2 ^ 32 * t1 + a3.toNat * a7.toNat)
    (h10b : y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 = x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + a4.toNat * a6.toNat)
    (h11a : z0 + 2 ^ 32 * z1 + 2 ^ 64 * z2 = y1 + 2 ^ 32 * y2 + a4.toNat * a7.toNat)
    (h11b : w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 = z0 + 2 ^ 32 * z1 + 2 ^ 64 * z2 + a5.toNat * a6.toNat) :
    w1 + 2 ^ 32 * w2 + a5.toNat * a7.toNat < 2 ^ 64 := by
  have := bv32_prod_bound a3 a7
  have := bv32_prod_bound a4 a6
  have := bv32_prod_bound a4 a7
  have := bv32_prod_bound a5 a6
  have := bv32_prod_bound a5 a7
  omega

private theorem mul_le_add_mul {B t x y : Nat} (h : x ≤ y) : B * x ≤ t + B * y :=
  Nat.le_trans (Nat.mul_le_mul_left B h) (Nat.le_add_left _ _)

private theorem add_mul_lt_pow {a b k : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ k) :
    a + 2 ^ 32 * b < 2 ^ (32 + k) := by
  rw [Nat.pow_add]
  have h1 : 2 ^ 32 * (b + 1) ≤ 2 ^ 32 * 2 ^ k := Nat.mul_le_mul_left _ hb
  have h2 : 2 ^ 32 * (b + 1) = 2 ^ 32 * b + 2 ^ 32 := Nat.mul_succ _ _
  omega

private theorem sqr_t15_no_wrap {a0 a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
    t12 t13 t14 : Nat} {sq14 db14 : BitVec 32}
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (ha4 : a4 < 2 ^ 32) (ha5 : a5 < 2 ^ 32) (ha6 : a6 < 2 ^ 32) (ha7 : a7 < 2 ^ 32)
    (hrec : let B := 2 ^ 32
      t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 +
        B * (t8 + B * (t9 + B * (t10 + B * (t11 + B * (t12 + B * (t13 + B * (t14 +
          B * (db14.toNat + sq14.toNat))))))))))))))) =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7))))))) *
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * a7)))))))) :
    (sq14 + db14).toNat = db14.toNat + sq14.toNat := by
  dsimp only at hrec
  let A := a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 *
    (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7))))))
  have hA : A < 2 ^ 256 :=
    add_mul_lt_pow ha0 (add_mul_lt_pow ha1 (add_mul_lt_pow ha2 (add_mul_lt_pow ha3
      (add_mul_lt_pow ha4 (add_mul_lt_pow ha5 (add_mul_lt_pow ha6 ha7))))))
  have hA2 : A * A < (2 ^ 32) ^ 15 * 2 ^ 32 := by
    have hpow : 2 ^ 256 * 2 ^ 256 = (2 ^ 32) ^ 15 * 2 ^ 32 := by
      have h8 : 2 ^ 256 = (2 ^ 32) ^ 8 := by rw [← Nat.pow_mul]
      rw [h8, ← Nat.pow_add, show 8 + 8 = 15 + 1 from rfl, Nat.pow_succ]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_lt_of_lt hA hA
  have hlo : (2 ^ 32) ^ 15 * (db14.toNat + sq14.toNat) ≤ A * A := by
    rw [← hrec]
    have hstep : ∀ (B x : Nat), B ^ 15 * x =
        B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * x)))))))))))))) :=
          by
      intro B x
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hstep]
    exact mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (Nat.le_add_left _ _))))))))))))))
  have hsum : db14.toNat + sq14.toNat < 2 ^ 32 :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hlo hA2)
  rw [BitVec.toNat_add, Nat.add_comm sq14.toNat db14.toNat]
  exact Nat.mod_eq_of_lt hsum

private theorem sqr_col_bd {o kw rhs M : Nat} (heq : o + 2 ^ 32 * kw = rhs)
    (hrhs : rhs < M * 2 ^ 32) : kw < M := by
  have hlt : 2 ^ 32 * kw < 2 ^ 32 * M := by rw [Nat.mul_comm (2 ^ 32) M]; omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem sqr_w9_bound
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32)
    {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 : Nat}
    {k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : Nat}
    {w1 w2 w3 w4 w5 w6 w7 w8 w9 : Nat}
    (h0 : o0 + 2 ^ 32 * k0 = a0.toNat * a0.toNat)
    (h1 : o1 + 2 ^ 32 * (k1 + 2 * w1) = 2 * (a0.toNat * a1.toNat) + k0)
    (h2 : o2 + 2 ^ 32 * (k2 + 2 * w2) =
      a1.toNat * a1.toNat + 2 * (a0.toNat * a2.toNat) + k1 + 2 * w1)
    (h3 : o3 + 2 ^ 32 * (k3 + 2 * w3) =
      2 * (a0.toNat * a3.toNat + a1.toNat * a2.toNat) + k2 + 2 * w2)
    (h4 : o4 + 2 ^ 32 * (k4 + 2 * w4) =
      a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) + k3 + 2 * w3)
    (h5 : o5 + 2 ^ 32 * (k5 + 2 * w5) =
      2 * (a0.toNat * a5.toNat + a1.toNat * a4.toNat + a2.toNat * a3.toNat) + k4 + 2 * w4)
    (h6 : o6 + 2 ^ 32 * (k6 + 2 * w6) =
      a3.toNat * a3.toNat + 2 * (a0.toNat * a6.toNat + a1.toNat * a5.toNat + a2.toNat * a4.toNat) +
        k5 + 2 * w5)
    (h7 : o7 + 2 ^ 32 * (k7 + 2 * w7) =
      2 * (a0.toNat * a7.toNat + a1.toNat * a6.toNat + a2.toNat * a5.toNat + a3.toNat * a4.toNat) +
        k6 + 2 * w6)
    (h8 : o8 + 2 ^ 32 * (k8 + 2 * w8) =
      a4.toNat * a4.toNat + 2 * (a1.toNat * a7.toNat + a2.toNat * a6.toNat + a3.toNat * a5.toNat) +
        k7 + 2 * w7)
    (h9 : o9 + 2 ^ 32 * (k9 + 2 * w9) =
      2 * (a2.toNat * a7.toNat + a3.toNat * a6.toNat + a4.toNat * a5.toNat) + k8 + 2 * w8) :
    w9 < 4 * 2 ^ 32 := by
  have pbd : ∀ x y : BitVec 32, x.toNat * y.toNat < 2 ^ 32 * 2 ^ 32 := fun x y =>
    Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  have s0 : k0 < 2 ^ 32 := sqr_col_bd h0 (pbd a0 a0)
  have s1 : k1 + 2 * w1 < 3 * 2 ^ 32 := sqr_col_bd h1 (by have := pbd a0 a1; omega)
  have s2 : k2 + 2 * w2 < 4 * 2 ^ 32 :=
    sqr_col_bd h2 (by have := pbd a1 a1; have := pbd a0 a2; omega)
  have s3 : k3 + 2 * w3 < 5 * 2 ^ 32 :=
    sqr_col_bd h3 (by have := pbd a0 a3; have := pbd a1 a2; omega)
  have s4 : k4 + 2 * w4 < 6 * 2 ^ 32 :=
    sqr_col_bd h4 (by have := pbd a2 a2; have := pbd a0 a4; have := pbd a1 a3; omega)
  have s5 : k5 + 2 * w5 < 7 * 2 ^ 32 :=
    sqr_col_bd h5 (by have := pbd a0 a5; have := pbd a1 a4; have := pbd a2 a3; omega)
  have s6 : k6 + 2 * w6 < 8 * 2 ^ 32 :=
    sqr_col_bd h6 (by
      have := pbd a3 a3
      have := pbd a0 a6
      have := pbd a1 a5
      have := pbd a2 a4
      omega)
  have s7 : k7 + 2 * w7 < 9 * 2 ^ 32 :=
    sqr_col_bd h7 (by
      have := pbd a0 a7
      have := pbd a1 a6
      have := pbd a2 a5
      have := pbd a3 a4
      omega)
  have s8 : k8 + 2 * w8 < 8 * 2 ^ 32 :=
    sqr_col_bd h8 (by
      have := pbd a4 a4
      have := pbd a1 a7
      have := pbd a2 a6
      have := pbd a3 a5
      omega)
  have s9 : k9 + 2 * w9 < 7 * 2 ^ 32 :=
    sqr_col_bd h9 (by have := pbd a2 a7; have := pbd a3 a6; have := pbd a4 a5; omega)
  omega

private theorem imemAgreeOutside_congr {im0 im1 im1' : Imem} {lo hi lo' hi' : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (him : im1 = im1') (hlo : lo = lo') (hhi : hi = hi') :
    imemAgreeOutside im0 im1' lo' hi' :=
  him ▸ hlo ▸ hhi ▸ h

private theorem sqr_write2_read (im0 : Imem) (sp' : BitVec 32)
    (hsp : sp'.toNat + 48 ≤ 0x1000) (hal : sp'.toNat % 4 = 0) (v0 v1 : BitVec 32) :
    let im' := (im0.writeWord ((sp' + BitVec.ofNat 32 40).extractLsb' 2 10) v0).writeWord
      ((sp' + BitVec.ofNat 32 44).extractLsb' 2 10) v1
    imemAgreeOutside im0 im' (sp'.toNat / 4 + 10) (sp'.toNat / 4 + 12) ∧
    readWords im' (sp' + 40#32) 2 = [v0, v1] := by
  have h40 := addr_add_toNat (a := sp') (k := 40) (by omega)
  have h44 := addr_add_toNat (a := sp') (k := 44) (by omega)
  have hi40 : ((sp' + BitVec.ofNat 32 40).extractLsb' 2 10).toNat = sp'.toNat / 4 + 10 := by
    rw [addr_wordIdx_toNat (by omega), h40]
    omega
  have hi44 : ((sp' + BitVec.ofNat 32 44).extractLsb' 2 10).toNat = sp'.toNat / 4 + 11 := by
    rw [addr_wordIdx_toNat (by omega), h44]
    omega
  have hne : (sp' + BitVec.ofNat 32 44).extractLsb' 2 10 ≠
      (sp' + BitVec.ofNat 32 40).extractLsb' 2 10 := fun heq => by
    have h := congrArg BitVec.toNat heq
    omega
  refine ⟨(imemAgreeOutside_writeWord (by omega) (by omega) v0).trans
    (imemAgreeOutside_writeWord (by omega) (by omega) v1), ?_⟩
  simp only [readWords, bv32_add_assoc_const, show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl]
  have h40eq : (40#32 : BitVec 32) = BitVec.ofNat 32 40 := rfl
  have h44eq : (44#32 : BitVec 32) = BitVec.ofNat 32 44 := rfl
  rw [h40eq, h44eq, WordMem.readWord_writeWord_ne _ hne,
    WordMem.readWord_writeWord_same, WordMem.readWord_writeWord_same]

private theorem sqr_write5_read (im0 : Imem) (sp' : BitVec 32) (off : Nat)
    (hsp : sp'.toNat + off + 20 ≤ 0x1000) (hal : sp'.toNat % 4 = 0) (hoal : off % 4 = 0)
    (v0 v1 v2 v3 v4 : BitVec 32) :
    let im' := ((((im0.writeWord ((sp' + BitVec.ofNat 32 off).extractLsb' 2 10) v0).writeWord
      ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
      ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
      ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
      ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4
    imemAgreeOutside im0 im' (sp'.toNat / 4 + off / 4) (sp'.toNat / 4 + off / 4 + 5) ∧
    readWords im' (sp' + BitVec.ofNat 32 off) 5 = [v0, v1, v2, v3, v4] := by
  have hidx : ∀ k : Nat, k < 20 → k % 4 = 0 →
      ((sp' + BitVec.ofNat 32 (off + k)).extractLsb' 2 10).toNat =
        sp'.toNat / 4 + off / 4 + k / 4 := by
    intro k hk hka
    have hadd := addr_add_toNat (a := sp') (k := off + k) (by omega)
    rw [addr_wordIdx_toNat (by omega), hadd]
    omega
  have hne : ∀ (k1 k2 : Nat), k1 < 20 → k2 < 20 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (sp' + BitVec.ofNat 32 (off + k2)).extractLsb' 2 10 ≠
      (sp' + BitVec.ofNat 32 (off + k1)).extractLsb' 2 10 := by
    intro k1 k2 hk1 hk2 ha1 ha2 hneq heq
    have h := congrArg BitVec.toNat heq
    rw [hidx k2 hk2 ha2, hidx k1 hk1 ha1] at h
    omega
  have h0idx := hidx 0 (by decide) rfl
  simp only [Nat.add_zero] at h0idx
  refine ⟨?_, ?_⟩
  · exact ((((imemAgreeOutside_writeWord (by rw [h0idx]; omega)
        (by rw [h0idx]; omega) v0).trans
      (imemAgreeOutside_writeWord (by rw [hidx 4 (by decide) rfl]; omega)
        (by rw [hidx 4 (by decide) rfl]; omega) v1)).trans
      (imemAgreeOutside_writeWord (by rw [hidx 8 (by decide) rfl]; omega)
        (by rw [hidx 8 (by decide) rfl]; omega) v2)).trans
      (imemAgreeOutside_writeWord (by rw [hidx 12 (by decide) rfl]; omega)
        (by rw [hidx 12 (by decide) rfl]; omega) v3)).trans
      (imemAgreeOutside_writeWord (by rw [hidx 16 (by decide) rfl]; omega)
        (by rw [hidx 16 (by decide) rfl]; omega) v4)
  · simp only [readWords, bv32_add_assoc_const]
    have ha : ∀ k : Nat, k < 20 →
        BitVec.ofNat 32 off + BitVec.ofNat 32 k = BitVec.ofNat 32 (off + k) := by
      intro k hk
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h4 : BitVec.ofNat 32 off + 4#32 = BitVec.ofNat 32 (off + 4) := ha 4 (by decide)
    have h8 : BitVec.ofNat 32 off + (4#32 + 4#32) = BitVec.ofNat 32 (off + 8) := ha 8 (by decide)
    have h12 : BitVec.ofNat 32 off + (4#32 + (4#32 + 4#32)) = BitVec.ofNat 32 (off + 12) :=
      ha 12 (by decide)
    have h16 : BitVec.ofNat 32 off + (4#32 + (4#32 + (4#32 + 4#32))) = BitVec.ofNat 32 (off + 16) :=
      ha 16 (by decide)
    rw [h4, h8, h12, h16]
    rw [show off = off + 0 from rfl]
    have r0 : (((((im0.writeWord ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) v0).writeWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4).readWord
        ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) = v0 := by
      rw [WordMem.readWord_writeWord_ne _ (hne 0 16 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 0 12 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 0 8 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 0 4 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_same]
    have r1 : (((((im0.writeWord ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) v0).writeWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4).readWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) = v1 := by
      rw [WordMem.readWord_writeWord_ne _ (hne 4 16 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 4 12 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 4 8 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_same]
    have r2 : (((((im0.writeWord ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) v0).writeWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4).readWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) = v2 := by
      rw [WordMem.readWord_writeWord_ne _ (hne 8 16 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_ne _ (hne 8 12 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_same]
    have r3 : (((((im0.writeWord ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) v0).writeWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4).readWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) = v3 := by
      rw [WordMem.readWord_writeWord_ne _ (hne 12 16 (by decide) (by decide) rfl rfl (by decide)),
          WordMem.readWord_writeWord_same]
    have r4 : (((((im0.writeWord ((sp' + BitVec.ofNat 32 (off + 0)).extractLsb' 2 10) v0).writeWord
        ((sp' + BitVec.ofNat 32 (off + 4)).extractLsb' 2 10) v1).writeWord
        ((sp' + BitVec.ofNat 32 (off + 8)).extractLsb' 2 10) v2).writeWord
        ((sp' + BitVec.ofNat 32 (off + 12)).extractLsb' 2 10) v3).writeWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) v4).readWord
        ((sp' + BitVec.ofNat 32 (off + 16)).extractLsb' 2 10) = v4 :=
      WordMem.readWord_writeWord_same _ _ _
    simp only [r0, r1, r2, r3, r4]

private theorem sqr_pro_exec
    {f0 f1 f3 gp ev fe im0 im1 im2 im3 emem flt irq f2l}
    {x1 sp x3 x4 x5 x6 x7 x8 x9 out pa x12 x13 x14 x15 gm em : BitVec 32}
    (hload : x25519Loaded ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt,
      irq⟩)
    (hspLo : 0x0F10 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (haHi : pa.toNat + 32 ≤ 0x1000) (haAl : pa.toNat % 4 = 0) :
    let sp' := sp + 0xffffffd0#32
    let a0 := im0.readWord (pa.extractLsb' 2 10)
    let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
    let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
    let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
    let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
    let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
    let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
    let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
    let o0 := a0 * a0
    let k0w := Kraken.RISCV.rvMulhu a0 a0
    let p01Lo := a0 * a1
    let p01Hi := Kraken.RISCV.rvMulhu a0 a1
    let imA0 := im0.writeWord (sp'.extractLsb' 2 10) o0
    let sh' : BioSharedState :=
      ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨imA0, im1, im2, im3⟩, emem, flt, irq⟩
    BioExecPCs
      ([412#32, 414#32, 416#32, 418#32, 420#32, 422#32, 424#32, 426#32] ++
       [428#32, 432#32, 436#32, 440#32, 442#32, 444#32, 448#32, 452#32, 454#32, 456#32, 460#32])
      ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩,
        gm, em, false, none⟩
      ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      ⟨464#32, ⟨k0w, sp', a4, a5, p01Lo, p01Hi, 0#32, a2, a3, 0#32, a0, a1, o0, x14, x15⟩,
        a6, a7, false, none⟩ sh' ∧
    x25519Loaded sh' ∧
    BioNonFifoFrame
      ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ sh' := by
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 := addr_sub_toNat (k := 48) (by decide) (by omega) sp.isLt
  have haPre : ∀ off : Nat, off < 32 → off % 4 = 0 →
      (pa + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (pa + BitVec.ofNat 32 off).toNat % 4 = 0 := by
    intro off ho hoa
    have h := addr_add_toNat (a := pa) (k := off) (by omega)
    omega
  let cIn : BioCoreState :=
    ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩,
      gm, em, false, none⟩
  let shIn : BioSharedState :=
    ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ :=
    bioExecPCs_of_slBlock 8 412 sqrPro1Ops cIn shIn sqrPro1_dec hload rfl rfl rfl (by
      dsimp only [cIn, shIn, sqrPro1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
      simp only [v4_get2, v4_set2, fifoPush_0,
        i64_4_w32, i64_8_w32, i64_12_w32, i64_20_w32]
      exact ⟨trivial, rfl, rfl, haPre 4 (by decide) rfl, haPre 8 (by decide) rfl,
        haPre 12 (by decide) rfl, haPre 20 (by decide) rfl, trivial, trivial⟩)
  dsimp only [cIn, shIn, sqrPro1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexP1 hldP1 hfrP1
  simp only [v4_get0, v4_get2, v4_set2, fifoPush_0, fifoPush_1, i64_m48_w32, i64_4_w32,
    i64_8_w32, i64_12_w32, i64_20_w32, BitVec.zero_add] at hexP1 hldP1 hfrP1
  rw [show ((412#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    428#32 from rfl] at hexP1
  let cP2 : BioCoreState :=
    ⟨428#32, ⟨x1, sp', x3, im0.readWord ((pa + 20#32).extractLsb' 2 10), x5, x6, x7,
      im0.readWord ((pa + 8#32).extractLsb' 2 10), im0.readWord ((pa + 12#32).extractLsb' 2 10),
      out, pa, im0.readWord ((pa + 4#32).extractLsb' 2 10),
      im0.readWord ((pa + 20#32).extractLsb' 2 10), x14, x15⟩, gm, em, false, none⟩
  let shP1 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ :=
    bioExecPCs_of_slBlock 11 428 sqrPro2Ops cP2 shP1 sqrPro2_dec hldP1 rfl rfl rfl (by
      dsimp only [cP2, shP1, sqrPro2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
      simp only [i64_0_w32, i64_16_w32, i64_24_w32, i64_28_w32, BitVec.add_zero]
      exact ⟨haPre 16 (by decide) rfl, haPre 24 (by decide) rfl, haPre 28 (by decide) rfl,
        ⟨by omega, haAl⟩, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [cP2, shP1, sqrPro2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hexP2 hldP2 hfrP2
  simp only [v4_get0, v4_set0, i64_0_w32, i64_16_w32, i64_24_w32, i64_28_w32,
    BitVec.add_zero] at hexP2 hldP2 hfrP2
  rw [show ((428#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 +
    4#32 + 4#32) = 464#32 from rfl] at hexP2
  exact ⟨hexP1.trans hexP2, hldP2, hfrP1.trans hfrP2⟩

private theorem sqr_cols_0_to_4
    {f0 f1 f3 gp ev fe im0 im1 im2 im3 emem flt irq f2l}
    {x1 sp x3 x4 x5 x6 x7 x8 x9 out pa x12 x13 x14 x15 gm em : BitVec 32}
    (hload : x25519Loaded ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt,
      irq⟩)
    (hspLo : 0x0F10 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (haLo : sp.toNat ≤ pa.toNat) (haHi : pa.toNat + 32 ≤ 0x1000) (haAl : pa.toNat % 4 = 0) :
    let sp' := sp + 0xffffffd0#32
    let a0 := im0.readWord (pa.extractLsb' 2 10)
    let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
    let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
    let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
    let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
    let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
    let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
    let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
    ∃ c' im' sqC dbl t0 t1 t2 o0 o1 o2 o3 o4 k0 k1 k2 k3 w1 w2 w3,
      let sh' : BioSharedState :=
        ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols0to4PCs
        ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩,
          gm, em, false, none⟩
        ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' sh' ∧
      x25519Loaded sh' ∧
      BioNonFifoFrame ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt,
        irq⟩ sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 720#32 ∧
      c'.regs.X1 = sqC ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0 ∧ c'.regs.X6 = t1 ∧ c'.regs.X7 = t2 ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      dbl.toNat ≤ 1 ∧ t2.toNat ≤ 3 ∧
      imemAgreeOutside im0 im' (sp'.toNat / 4) (sp'.toNat / 4 + 5) ∧
      readWords im' sp' 5 = [o0, o1, o2, o3, o4] ∧
      o0.toNat + 2 ^ 32 * k0 = a0.toNat * a0.toNat ∧
      o1.toNat + 2 ^ 32 * (k1 + 2 * w1) = 2 * (a0.toNat * a1.toNat) + k0 ∧
      o2.toNat + 2 ^ 32 * (k2 + 2 * w2) =
        a1.toNat * a1.toNat + 2 * (a0.toNat * a2.toNat) + k1 + 2 * w1 ∧
      o3.toNat + 2 ^ 32 * (k3 + 2 * w3) =
        2 * (a0.toNat * a3.toNat + a1.toNat * a2.toNat) + k2 + 2 * w2 ∧
      o4.toNat + 2 ^ 32 * ((dbl.toNat + sqC.toNat) + 2 * (t1.toNat + 2 ^ 32 * t2.toNat)) =
        a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) + k3 + 2 * w3 := by
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 := addr_sub_toNat (k := 48) (by decide) (by omega) sp.isLt
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 →
      0x0F10 ≤ (sp' + BitVec.ofNat 32 off).toNat ∧
      (sp' + BitVec.ofNat 32 off).toNat < 0x1000 ∧
      (sp' + BitVec.ofNat 32 off).toNat % 4 = 0 := by
    intro off ho hoa
    have h := addr_add_toNat (a := sp') (k := off) (by omega)
    omega
  let a0 := im0.readWord (pa.extractLsb' 2 10)
  let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
  let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
  let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
  let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
  let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
  let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
  let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
  obtain ⟨hexPro, hldP2, hfrPro⟩ :=
    sqr_pro_exec (x1 := x1) (sp := sp) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)
      (x8 := x8) (x9 := x9) (out := out) (pa := pa) (x12 := x12) (x13 := x13) (x14 := x14)
      (x15 := x15) (gm := gm) (em := em) hload hspLo hspHi hspAl haHi haAl
  let o0 := a0 * a0
  let k0w := Kraken.RISCV.rvMulhu a0 a0
  let p01Lo := a0 * a1
  let p01Hi := Kraken.RISCV.rvMulhu a0 a1
  have h0Eq : o0.toNat + 2 ^ 32 * k0w.toNat = a0.toNat * a0.toNat := bv32_mul_mulhu_eq a0 a0
  have hp01Eq : p01Lo.toNat + 2 ^ 32 * p01Hi.toNat = a0.toNat * a1.toNat := bv32_mul_mulhu_eq a0 a1
  -- Col 1 FIN_ODD (464 -> 484)
  obtain ⟨c1f, o1, sq1, db1, r0_1, r1_1, r2_1, hex1f, hld1f, hfr1f, hnt_, hnp_, hpc1f,
    hx1_1, hx2_1, hx3_1, hx4_1, hx5_1, hx6_1, hx7_1, hx8_1, hx9_1, hx10_1, hx11_1, hx12_1,
    hgm_1, hem_1, hu0_1, hu1_1, hdb1, hsq1, har1f⟩ :=
    sqr_fin_odd_exec ⟨0, by decide⟩ (pc := 464) (off := 4) (pcNext := 484#32)
      (sqC := k0w) (sp := sp') (a4 := a4) (a5 := a5) (t0 := p01Lo) (t1 := p01Hi) (t2 := 0#32)
      (a2 := a2) (a3 := a3) (dbl := 0#32) (a0 := a0) (a1 := a1) (a6 := a6) (a7 := a7)
      c1f_dec rfl rfl hldP2 (hspPre 4 (by decide) rfl) (by decide)
  rcases c1f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc1f hx1_1 hx2_1 hx3_1 hx4_1 hx5_1 hx6_1 hx7_1 hx8_1 hx9_1 hx10_1 hx11_1
  dsimp only at hx12_1 hgm_1 hem_1
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_1 hu1_1
  -- Col 2 CMAC_NOC2 (484 -> 504) + FIN_EVEN (504 -> 544)
  obtain ⟨c2m, r0_2m, r1_2m, r2_2m, hex2m, hnt_, hnp_, hpc2m,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hu2_2m, har2m⟩ :=
    sqr_cmac_noc2_exec ⟨1, by decide⟩ (pc := 484) (pcNext := 504#32) (rx := .x11) (ry := .x8)
      (vx := a0) (vy := a2) (t1 := p01Hi) (t2 := 0#32)
      c2m_dec rfl hld1f (by decide) (by decide) rfl rfl (sqr_noc2_bd0 a0 a2 p01Hi)
  rcases c2m with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc2m hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c2f, o2, sq2, db2, r0_2, r1_2, r2_2, hex2f, hld2f, hfr2f, hnt_, hnp_, hpc2f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_2, hu1_2, hdb2, har2f⟩ :=
    sqr_fin_even_exec ⟨1,
      by decide⟩ (pc := 504) (off := 8) (pcNext := 544#32) (ai := .x12) (vai := a1)
      c2f_dec rfl rfl hld1f (by decide) rfl (hspPre 8 (by decide) rfl) hdb1 hsq1
  rcases c2f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc2f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_2
  -- Col 3 CMAC_C1Z (544 -> 564) + CMAC_FIRST (564 -> 596) + FIN_ODD (596 -> 616)
  obtain ⟨c3a, r0_3a, r1_3a, r2_3a, hex3a, hnt_, hnp_, hpc3a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hu2_3a, har3a⟩ :=
    sqr_cmac_c1z_exec ⟨2, by decide⟩ (pc := 544) (pcNext := 564#32) (rx := .x11) (ry := .x9)
      (vx := a0) (vy := a3) c3m0_dec rfl hld2f (by decide) (by decide) rfl rfl
  rcases c3a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc3a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c3b, r0_3b, r1_3b, r2_3b, hex3b, hnt_, hnp_, hpc3b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_3b, har3b⟩ :=
    sqr_cmac_first_exec ⟨2, by decide⟩ (pc := 564) (pcNext := 596#32) (rx := .x12) (ry := .x8)
      (vx := a1) (vy := a2) c3m1_dec rfl hld2f (by decide) (by decide) rfl rfl
  rcases c3b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc3b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c3f, o3, sq3, db3, r0_3, r1_3, r2_3, hex3f, hld3f, hfr3f, hnt_, hnp_, hpc3f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_3, hu1_3, hdb3, hsq3, har3f⟩ :=
    sqr_fin_odd_exec ⟨2, by decide⟩ (pc := 596) (off := 12) (pcNext := 616#32)
      c3f_dec rfl rfl hld2f (hspPre 12 (by decide) rfl) hdb2
  rcases c3f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc3f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_3 hu1_3
  -- Col 4 CMAC_FIRST (616 -> 648) + CMAC (648 -> 680) + FIN_EVEN (680 -> 720)
  obtain ⟨c4a, r0_4a, r1_4a, r2_4a, hex4a, hnt_, hnp_, hpc4a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_4a, har4a⟩ :=
    sqr_cmac_first_exec ⟨0, by decide⟩ (pc := 616) (pcNext := 648#32) (rx := .x11) (ry := .x3)
      (vx := a0) (vy := a4) c4m0_dec rfl hld3f (by decide) (by decide) rfl rfl
  rcases c4a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc4a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c4b, r0_4b, r1_4b, r2_4b, hex4b, hnt_, hnp_, hpc4b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_4b, har4b⟩ :=
    sqr_cmac_exec ⟨0, by decide⟩ (pc := 648) (pcNext := 680#32) (rx := .x12) (ry := .x9)
      (vx := a1) (vy := a3) (t2 := r2_4a) c4m1_dec rfl hld3f (by decide) (by decide) rfl rfl
      (sqr_hc2_step1 hc2_4a)
  rcases c4b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc4b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c4f, o4, sq4, db4, r0_4, r1_4, r2_4, hex4f, hld4f, hfr4f, hnt_, hnp_, hpc4f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_4, hu1_4, hdb4, har4f⟩ :=
    sqr_fin_even_exec ⟨0,
      by decide⟩ (pc := 680) (off := 16) (pcNext := 720#32) (ai := .x8) (vai := a2)
      c4f_dec rfl rfl hld3f (by decide) rfl (hspPre 16 (by decide) rfl) hdb3 hsq3
  have hexAll := ((((((((hexPro.trans hex1f).trans hex2m).trans hex2f).trans
    hex3a).trans hex3b).trans hex3f).trans hex4a).trans hex4b).trans hex4f
  have hpcAll : ((((((((([412#32, 414#32, 416#32, 418#32, 420#32, 422#32, 424#32, 426#32] ++
      [428#32, 432#32, 436#32, 440#32, 442#32, 444#32, 448#32, 452#32, 454#32, 456#32, 460#32]) ++
      sqrFinOddPCs 464) ++ sqrCmacNoC2PCs 484) ++ sqrFinEvenPCs 504) ++
      sqrCmacC1zPCs 544) ++ sqrCmacFirstPCs 564) ++ sqrFinOddPCs 596) ++
      sqrCmacFirstPCs 616) ++ sqrCmacPCs 648) ++ sqrFinEvenPCs 680 = sqrCols0to4PCs := by
    rfl
  rw [hpcAll] at hexAll
  have ⟨hag5, hrw5⟩ := sqr_write5_read im0 sp' 0 (by omega) hsp'Al rfl o0 o1 o2 o3 o4
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at hag5 hrw5
  simp only [Nat.zero_add] at hag5 hrw5
  have hfrAll := ((((hfrPro.trans hfr1f.2).trans hfr2f.2).trans hfr3f.2).trans hfr4f.2)
  have h04 : o4.toNat + 2 ^ 32 *
    ((db4.toNat + sq4.toNat) + 2 * (r1_4.toNat + 2 ^ 32 * r2_4.toNat)) =
      a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) +
        (db3.toNat + sq3.toNat) + 2 * (r0_3b.toNat + 2 ^ 32 * r1_3b.toNat) := by
    rw [hu0_4, hu1_4]
    exact sqr_col_fin (by rw [← Nat.add_assoc]; exact har4f) (sqr_mac2 har4a har4b)
  have ht2Bd : r2_4.toNat ≤ 3 := by
    rw [hu1_4]
    exact sqr_c4_t2_le_3 a0 a4 a1 a3 har4a har4b r0_3b.isLt hc2_3b
  have h1Eq : o1.toNat + 2 ^ 32 * (db1.toNat + sq1.toNat + 2 * p01Hi.toNat) =
      2 * (a0.toNat * a1.toNat) + k0w.toNat := by
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at har1f
    exact sqr_col1_eq har1f hp01Eq
  have h2Eq : o2.toNat + 2 ^ 32 * (db2.toNat + sq2.toNat + 2 * r2_2m.toNat) =
      a1.toNat * a1.toNat + 2 * (a0.toNat * a2.toNat) + (db1.toNat + sq1.toNat) + 2 * p01Hi.toNat :=
        by
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at har2m
    exact sqr_col2_eq (by rw [← Nat.add_assoc]; exact har2f) har2m
  have h3Eq : o3.toNat + 2 ^ 32 *
    (db3.toNat + sq3.toNat + 2 * (r0_3b.toNat + 2 ^ 32 * r1_3b.toNat)) =
      2 * (a0.toNat * a3.toNat + a1.toNat * a2.toNat) + (db2.toNat + sq2.toNat) + 2 * r2_2m.toNat :=
    sqr_col3_eq (by rw [← Nat.add_assoc]; exact har3f) har3a har3b
  have hag5' : imemAgreeOutside im0 _ (sp'.toNat / 4) (sp'.toNat / 4 + 5) :=
    imemAgreeOutside_congr hag5 rfl (by omega) (by omega)
  exact ⟨c4f, _, sq4, db4, r0_4, r1_4, r2_4, o0, o1, o2, o3, o4,
    k0w.toNat, db1.toNat + sq1.toNat, db2.toNat + sq2.toNat, db3.toNat + sq3.toNat,
    p01Hi.toNat, r2_2m.toNat, r0_3b.toNat + 2 ^ 32 * r1_3b.toNat,
    hexAll, hld4f, hfrAll, hnt_, hnp_, hpc4f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hdb4, ht2Bd, hag5', hrw5, h0Eq, h1Eq, h2Eq, h3Eq, h04⟩

private theorem sqr_cols_5_to_9
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp' a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : 0x0F10 ≤ sp'.toNat) (hspHi : sp'.toNat + 48 ≤ 0x1000) (hspAl : sp'.toNat % 4 = 0)
    (hdbl : dbl.toNat ≤ 1) (_ht2 : t2.toNat ≤ 3) :
    ∃ c' im' sqC' dbl' u0 u1 u2 o5 o6 o7 o8 o9 k5 k6 k7 k8 w5 w6 w7 w8,
      let sh' : BioSharedState := ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols5to9PCs
        ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
          a6, a7, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' sh' ∧
      x25519Loaded sh' ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 1372#32 ∧
      c'.regs.X1 = sqC' ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = u0 ∧ c'.regs.X6 = u1 ∧ c'.regs.X7 = u2 ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl' ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
      imemAgreeOutside im0 im' (sp'.toNat / 4 + 5) (sp'.toNat / 4 + 10) ∧
      readWords im' (sp' + 20#32) 5 = [o5, o6, o7, o8, o9] ∧
      o5.toNat + 2 ^ 32 * (k5 + 2 * w5) =
        2 * (a0.toNat * a5.toNat + a1.toNat * a4.toNat + a2.toNat * a3.toNat) +
          (dbl.toNat + sqC.toNat) + 2 * (t1.toNat + 2 ^ 32 * t2.toNat) ∧
      o6.toNat + 2 ^ 32 * (k6 + 2 * w6) =
        a3.toNat * a3.toNat + 2 *
          (a0.toNat * a6.toNat + a1.toNat * a5.toNat + a2.toNat * a4.toNat) +
          k5 + 2 * w5 ∧
      o7.toNat + 2 ^ 32 * (k7 + 2 * w7) =
        2 * (a0.toNat * a7.toNat + a1.toNat * a6.toNat + a2.toNat * a5.toNat + a3.toNat *
          a4.toNat) +
          k6 + 2 * w6 ∧
      o8.toNat + 2 ^ 32 * (k8 + 2 * w8) =
        a4.toNat * a4.toNat + 2 *
          (a1.toNat * a7.toNat + a2.toNat * a6.toNat + a3.toNat * a5.toNat) +
          k7 + 2 * w7 ∧
      o9.toNat + 2 ^ 32 * ((dbl'.toNat + sqC'.toNat) + 2 * (u0.toNat + 2 ^ 32 * u1.toNat)) =
        2 * (a2.toNat * a7.toNat + a3.toNat * a6.toNat + a4.toNat * a5.toNat) + k8 + 2 * w8 := by
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 →
      0x0F10 ≤ (sp' + BitVec.ofNat 32 off).toNat ∧
      (sp' + BitVec.ofNat 32 off).toNat < 0x1000 ∧
      (sp' + BitVec.ofNat 32 off).toNat % 4 = 0 := by
    intro off ho hoa
    have h := addr_add_toNat (a := sp') (k := off) (by omega)
    omega
  -- Col 5 (rot 1): CMAC_1ST(a0,a5), CMAC(a1,a4), CMAC(a2,a3), FIN_ODD(20)
  obtain ⟨c5a, r0_5a, r1_5a, r2_5a, hex5a, hnt_, hnp_, hpc5a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_5a, har5a⟩ :=
    sqr_cmac_first_exec ⟨1, by decide⟩ (pc := 720) (pcNext := 752#32) (rx := .x11) (ry := .x4)
      (vx := a0) (vy := a5) (x1 := sqC) (sp := sp') (a4 := a4) (a5 := a5)
      (t0 := t0) (t1 := t1) (t2 := t2) (a2 := a2) (a3 := a3) (dbl := dbl)
      (a0 := a0) (a1 := a1) (x13 := x13) (x14 := x14) (x15 := x15) (a6 := a6) (a7 := a7)
      c5m0_dec rfl hload (by decide) (by decide) rfl rfl
  rcases c5a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc5a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c5b, r0_5b, r1_5b, r2_5b, hex5b, hnt_, hnp_, hpc5b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_5b, har5b⟩ :=
    sqr_cmac_exec ⟨1, by decide⟩ (pc := 752) (pcNext := 784#32) (rx := .x12) (ry := .x3)
      (vx := a1) (vy := a4) (t0 :=
        r0_5a) c5m1_dec rfl hload (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_5a)
  rcases c5b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc5b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c5c, r0_5c, r1_5c, r2_5c, hex5c, hnt_, hnp_, hpc5c,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_5c, har5c⟩ :=
    sqr_cmac_exec ⟨1, by decide⟩ (pc := 784) (pcNext := 816#32) (rx := .x8) (ry := .x9)
      (vx := a2) (vy := a3) (t0 :=
        r0_5b) c5m2_dec rfl hload (by decide) (by decide) rfl rfl (sqr_hc2_step2 hc2_5a hc2_5b)
  rcases c5c with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc5c hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c5f, o5, sq5, db5, r0_5, r1_5, r2_5, hex5f, hld5f, hfr5f, hnt_, hnp_, hpc5f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_5, hu1_5, hdb5, hsq5, har5f⟩ :=
    sqr_fin_odd_exec ⟨1, by decide⟩ (pc := 816) (off := 20) (pcNext := 836#32)
      c5f_dec rfl rfl hload (hspPre 20 (by decide) rfl) hdbl
  rcases c5f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc5f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_5 hu1_5
  -- Col 6 (rot 2): CMAC_1ST(a0,a6), CMAC(a1,a5), CMAC(a2,a4), FIN_EVEN(a3, 24)
  obtain ⟨c6a, r0_6a, r1_6a, r2_6a, hex6a, hnt_, hnp_, hpc6a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_6a, har6a⟩ :=
    sqr_cmac_first_exec ⟨2, by decide⟩ (pc := 836) (pcNext := 868#32) (rx := .x11) (ry := .x26)
      (vx := a0) (vy := a6) c6m0_dec rfl hld5f (by decide) (by decide) rfl rfl
  rcases c6a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc6a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c6b, r0_6b, r1_6b, r2_6b, hex6b, hnt_, hnp_, hpc6b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_6b, har6b⟩ :=
    sqr_cmac_exec ⟨2, by decide⟩ (pc := 868) (pcNext := 900#32) (rx := .x12) (ry := .x4)
      (vx := a1) (vy := a5) (t1 :=
        r1_6a) c6m1_dec rfl hld5f (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_6a)
  rcases c6b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc6b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c6c, r0_6c, r1_6c, r2_6c, hex6c, hnt_, hnp_, hpc6c,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_6c, har6c⟩ :=
    sqr_cmac_exec ⟨2, by decide⟩ (pc := 900) (pcNext := 932#32) (rx := .x8) (ry := .x3)
      (vx := a2) (vy := a4) (t1 :=
        r1_6b) c6m2_dec rfl hld5f (by decide) (by decide) rfl rfl (sqr_hc2_step2 hc2_6a hc2_6b)
  rcases c6c with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc6c hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c6f, o6, sq6, db6, r0_6, r1_6, r2_6, hex6f, hld6f, hfr6f, hnt_, hnp_, hpc6f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_6, hu1_6, hdb6, har6f⟩ :=
    sqr_fin_even_exec ⟨2,
      by decide⟩ (pc := 932) (off := 24) (pcNext := 972#32) (ai := .x9) (vai := a3)
      c6f_dec rfl rfl hld5f (by decide) rfl (hspPre 24 (by decide) rfl) hdb5 hsq5
  rcases c6f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc6f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_6 hu1_6
  -- Col 7 (rot 0): CMAC_1ST(a0,a7), CMAC(a1,a6), CMAC(a2,a5), CMAC(a3,a4), FIN_ODD(28)
  obtain ⟨c7a, r0_7a, r1_7a, r2_7a, hex7a, hnt_, hnp_, hpc7a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_7a, har7a⟩ :=
    sqr_cmac_first_exec ⟨0, by decide⟩ (pc := 972) (pcNext := 1004#32) (rx := .x11) (ry := .x27)
      (vx := a0) (vy := a7) c7m0_dec rfl hld6f (by decide) (by decide) rfl rfl
  rcases c7a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc7a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c7b, r0_7b, r1_7b, r2_7b, hex7b, hnt_, hnp_, hpc7b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_7b, har7b⟩ :=
    sqr_cmac_exec ⟨0, by decide⟩ (pc := 1004) (pcNext := 1036#32) (rx := .x12) (ry := .x26)
      (vx := a1) (vy := a6) (t2 :=
        r2_7a) c7m1_dec rfl hld6f (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_7a)
  rcases c7b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc7b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c7c, r0_7c, r1_7c, r2_7c, hex7c, hnt_, hnp_, hpc7c,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_7c, har7c⟩ :=
    sqr_cmac_exec ⟨0, by decide⟩ (pc := 1036) (pcNext := 1068#32) (rx := .x8) (ry := .x4)
      (vx := a2) (vy := a5) (t2 :=
        r2_7b) c7m2_dec rfl hld6f (by decide) (by decide) rfl rfl (sqr_hc2_step2 hc2_7a hc2_7b)
  rcases c7c with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc7c hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c7d, r0_7d, r1_7d, r2_7d, hex7d, hnt_, hnp_, hpc7d,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_7d, har7d⟩ :=
    sqr_cmac_exec ⟨0, by decide⟩ (pc := 1068) (pcNext := 1100#32) (rx := .x9) (ry := .x3)
      (vx := a3) (vy := a4) (t2 :=
        r2_7c) c7m3_dec rfl hld6f (by decide) (by decide) rfl rfl
          (sqr_hc2_step3 hc2_7a hc2_7b hc2_7c)
  rcases c7d with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc7d hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c7f, o7, sq7, db7, r0_7, r1_7, r2_7, hex7f, hld7f, hfr7f, hnt_, hnp_, hpc7f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_7, hu1_7, hdb7, hsq7, har7f⟩ :=
    sqr_fin_odd_exec ⟨0, by decide⟩ (pc := 1100) (off := 28) (pcNext := 1120#32)
      c7f_dec rfl rfl hld6f (hspPre 28 (by decide) rfl) hdb6
  rcases c7f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc7f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_7 hu1_7
  -- Col 8 (rot 1): CMAC_1ST(a1,a7), CMAC(a2,a6), CMAC(a3,a5), FIN_EVEN(a4, 32)
  obtain ⟨c8a, r0_8a, r1_8a, r2_8a, hex8a, hnt_, hnp_, hpc8a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_8a, har8a⟩ :=
    sqr_cmac_first_exec ⟨1, by decide⟩ (pc := 1120) (pcNext := 1152#32) (rx := .x12) (ry := .x27)
      (vx := a1) (vy := a7) c8m0_dec rfl hld7f (by decide) (by decide) rfl rfl
  rcases c8a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc8a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c8b, r0_8b, r1_8b, r2_8b, hex8b, hnt_, hnp_, hpc8b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_8b, har8b⟩ :=
    sqr_cmac_exec ⟨1, by decide⟩ (pc := 1152) (pcNext := 1184#32) (rx := .x8) (ry := .x26)
      (vx := a2) (vy := a6) (t0 :=
        r0_8a) c8m1_dec rfl hld7f (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_8a)
  rcases c8b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc8b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c8c, r0_8c, r1_8c, r2_8c, hex8c, hnt_, hnp_, hpc8c,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_8c, har8c⟩ :=
    sqr_cmac_exec ⟨1, by decide⟩ (pc := 1184) (pcNext := 1216#32) (rx := .x9) (ry := .x4)
      (vx := a3) (vy := a5) (t0 :=
        r0_8b) c8m2_dec rfl hld7f (by decide) (by decide) rfl rfl (sqr_hc2_step2 hc2_8a hc2_8b)
  rcases c8c with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc8c hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c8f, o8, sq8, db8, r0_8, r1_8, r2_8, hex8f, hld8f, hfr8f, hnt_, hnp_, hpc8f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_8, hu1_8, hdb8, har8f⟩ :=
    sqr_fin_even_exec ⟨1,
      by decide⟩ (pc := 1216) (off := 32) (pcNext := 1256#32) (ai := .x3) (vai := a4)
      c8f_dec rfl rfl hld7f (by decide) rfl (hspPre 32 (by decide) rfl) hdb7 hsq7
  rcases c8f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc8f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_8 hu1_8
  -- Col 9 (rot 2): CMAC_1ST(a2,a7), CMAC(a3,a6), CMAC(a4,a5), FIN_ODD(36)
  obtain ⟨c9a, r0_9a, r1_9a, r2_9a, hex9a, hnt_, hnp_, hpc9a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_9a, har9a⟩ :=
    sqr_cmac_first_exec ⟨2, by decide⟩ (pc := 1256) (pcNext := 1288#32) (rx := .x8) (ry := .x27)
      (vx := a2) (vy := a7) c9m0_dec rfl hld8f (by decide) (by decide) rfl rfl
  rcases c9a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc9a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c9b, r0_9b, r1_9b, r2_9b, hex9b, hnt_, hnp_, hpc9b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_9b, har9b⟩ :=
    sqr_cmac_exec ⟨2, by decide⟩ (pc := 1288) (pcNext := 1320#32) (rx := .x9) (ry := .x26)
      (vx := a3) (vy := a6) (t1 :=
        r1_9a) c9m1_dec rfl hld8f (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_9a)
  rcases c9b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc9b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c9c, r0_9c, r1_9c, r2_9c, hex9c, hnt_, hnp_, hpc9c,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_9c, har9c⟩ :=
    sqr_cmac_exec ⟨2, by decide⟩ (pc := 1320) (pcNext := 1352#32) (rx := .x3) (ry := .x4)
      (vx := a4) (vy := a5) (t1 :=
        r1_9b) c9m2_dec rfl hld8f (by decide) (by decide) rfl rfl (sqr_hc2_step2 hc2_9a hc2_9b)
  rcases c9c with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc9c hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c9f, o9, sq9, db9, r0_9, r1_9, r2_9, hex9f, hld9f, hfr9f, hnt_, hnp_, hpc9f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_9, hu1_9, hdb9, hsq9, har9f⟩ :=
    sqr_fin_odd_exec ⟨2, by decide⟩ (pc := 1352) (off := 36) (pcNext := 1372#32)
      c9f_dec rfl rfl hld8f (hspPre 36 (by decide) rfl) hdb8
  have hexAll := (((((((((((((((((((hex5a.trans hex5b).trans hex5c).trans hex5f).trans
    hex6a).trans hex6b).trans hex6c).trans hex6f).trans
    hex7a).trans hex7b).trans hex7c).trans hex7d).trans hex7f).trans
    hex8a).trans hex8b).trans hex8c).trans hex8f).trans
    hex9a).trans hex9b).trans hex9c).trans hex9f
  have hpcAll : (((((((((((((((((((sqrCmacFirstPCs 720 ++ sqrCmacPCs 752) ++ sqrCmacPCs 784) ++
      sqrFinOddPCs 816) ++ sqrCmacFirstPCs 836) ++ sqrCmacPCs 868) ++ sqrCmacPCs 900) ++
      sqrFinEvenPCs 932) ++ sqrCmacFirstPCs 972) ++ sqrCmacPCs 1004) ++ sqrCmacPCs 1036) ++
      sqrCmacPCs 1068) ++ sqrFinOddPCs 1100) ++ sqrCmacFirstPCs 1120) ++ sqrCmacPCs 1152) ++
      sqrCmacPCs 1184) ++ sqrFinEvenPCs 1216) ++ sqrCmacFirstPCs 1256) ++ sqrCmacPCs 1288) ++
      sqrCmacPCs 1320) ++ sqrFinOddPCs 1352 = sqrCols5to9PCs := by
    rfl
  rw [hpcAll] at hexAll
  have ⟨hag5, hrw5⟩ := sqr_write5_read im0 sp' 20 (by omega) hspAl rfl o5 o6 o7 o8 o9
  have hfrAll := (((hfr5f.trans hfr6f).trans hfr7f).trans hfr8f).trans hfr9f
  refine ⟨c9f, _, sq9, db9, r0_9, r1_9, r2_9, o5, o6, o7, o8, o9,
    db5.toNat + sq5.toNat, db6.toNat + sq6.toNat, db7.toNat + sq7.toNat, db8.toNat + sq8.toNat,
    r2_5c.toNat + 2 ^ 32 * r0_5c.toNat, r0_6c.toNat + 2 ^ 32 * r1_6c.toNat,
    r1_7d.toNat + 2 ^ 32 * r2_7d.toNat, r2_8c.toNat + 2 ^ 32 * r0_8c.toNat,
    hexAll, hld9f, hfrAll, hnt_, hnp_, hpc9f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hdb9, hsq9, hag5, hrw5,
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har5f) (sqr_mac3 har5a har5b har5c),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har6f) (sqr_mac3 har6a har6b har6c),
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har7f) (sqr_mac4 har7a har7b har7c har7d),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har8f) (sqr_mac3 har8a har8b har8c),
    by rw [hu0_9,
      hu1_9]; exact sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har9f)
        (sqr_mac3 har9a har9b har9c)⟩

private theorem sqr_col12_fin_exec {sh : BioSharedState}
    {sq11 sp' a4 a5 r0 r1 r2 a2 a3 db11 a0 a1 y13 y14 y15 a6 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db11.toNat ≤ 1) (hsq : sq11.toNat ≤ 1) :
    ∃ c' t12 sq12 db12,
      BioExecPCs (sqrFinEvenPCs 1580)
        ⟨1580#32, ⟨sq11, sp', a4, a5, r0, r1, r2, a2, a3, db11, a0, a1, y13, y14, y15⟩,
          a6, a7, false, none⟩ sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 1620#32 ∧
      c'.regs.X1 = sq12 ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = t12 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = r0 ∧ c'.regs.X6 = r1 ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = db12 ∧
      c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧ c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      db12.toNat ≤ 1 ∧
      t12.toNat + 2 ^ 32 * (db12.toNat + sq12.toNat) =
        a6.toNat * a6.toNat + 2 * r2.toNat + db11.toNat + sq11.toNat := by
  let cIn : BioCoreState :=
    ⟨1580#32, ⟨sq11, sp', a4, a5, r0, r1, r2, a2, a3, db11, a0, a1, y13, y14, y15⟩,
      a6, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ :=
    bioExecPCs_of_slBlock 13 1580 sqrCol12FinOps cIn sh c12f_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, sqrCol12FinOps, evalSLBlock, execMini, setSReg, getSReg,
    evalBinOp, evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex
  simp only [i64_1_nat, i64_31_nat, BitVec.zero_add] at hex
  rw [show ((1580#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32 + 4#32 + 4#32 + 4#32) = 1620#32 from rfl] at hex
  have har := sqr_fin_even_arith a6 r2 db11 sq11 hdb hsq
  exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, har.1, har.2⟩

private theorem sqr_col13_fin_exec {sh : BioSharedState}
    {sq12 sp' t12 a5 r0 r1 r2 a2 a3 db12 a0 a1 y13 y14 y15 a6 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db12.toNat ≤ 1) :
    ∃ c' t13 sq13 db13,
      BioExecPCs (sqrFinOddPCs 1640)
        ⟨1640#32, ⟨sq12, sp', t12, a5, r0, r1, r2, a2, a3, db12, a0, a1, y13, y14, y15⟩,
          a6, a7, false, none⟩ sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 1660#32 ∧
      c'.regs.X1 = sq13 ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = t12 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t13 ∧ c'.regs.X6 = r1 ∧ c'.regs.X7 = r2 ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = db13 ∧
      c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧ c'.gpioMask = t13 ∧ c'.eventMask = a7 ∧
      db13.toNat ≤ 1 ∧ sq13.toNat ≤ 1 ∧
      t13.toNat + 2 ^ 32 * (db13.toNat + sq13.toNat) =
        2 * r0.toNat + db12.toNat + sq12.toNat := by
  let cIn : BioCoreState :=
    ⟨1640#32, ⟨sq12, sp', t12, a5, r0, r1, r2, a2, a3, db12, a0, a1, y13, y14, y15⟩,
      a6, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ :=
    bioExecPCs_of_slBlock 7 1640 sqrCol13FinOps cIn sh c13f_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, sqrCol13FinOps, evalSLBlock, execMini, setSReg, getSReg,
    evalBinOp, evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex
  simp only [i64_0_w32, i64_1_nat, i64_31_nat, BitVec.add_zero, BitVec.zero_add] at hex
  rw [show ((1640#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32) =
    1660#32 from rfl] at hex
  have har := sqr_fin_odd_arith r0 db12 sq12 hdb
  exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, har.1, har.2.1, har.2.2⟩

private theorem sqr_col14_fin_exec {sh : BioSharedState}
    {sq13 sp' t12 a5 t13 r1 r2 a2 a3 db13 a0 a1 y13 y14 y15 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db13.toNat ≤ 1) (hsq : sq13.toNat ≤ 1) :
    ∃ c' t14 sq14 db14,
      BioExecPCs (sqrFinEvenPCs 1660)
        ⟨1660#32, ⟨sq13, sp', t12, a5, t13, r1, r2, a2, a3, db13, a0, a1, y13, y14, y15⟩,
          t13, a7, false, none⟩ sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 1700#32 ∧
      c'.regs.X1 = sq14 ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = t12 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X8 = t14 ∧ c'.regs.X10 = db14 ∧ c'.gpioMask = t13 ∧ c'.eventMask = a7 ∧
      db14.toNat ≤ 1 ∧
      t14.toNat + 2 ^ 32 * (db14.toNat + sq14.toNat) =
        a7.toNat * a7.toNat + 2 * r1.toNat + db13.toNat + sq13.toNat := by
  let cIn : BioCoreState :=
    ⟨1660#32, ⟨sq13, sp', t12, a5, t13, r1, r2, a2, a3, db13, a0, a1, y13, y14, y15⟩,
      t13, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ :=
    bioExecPCs_of_slBlock 13 1660 sqrCol14FinOps cIn sh c14f_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cIn, sqrCol14FinOps, evalSLBlock, execMini, setSReg, getSReg,
    evalBinOp, evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex
  simp only [i64_1_nat, i64_31_nat, BitVec.zero_add] at hex
  rw [show ((1660#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32 + 4#32 + 4#32 + 4#32) = 1700#32 from rfl] at hex
  have har := sqr_fin_even_arith a7 r1 db13 sq13 hdb hsq
  exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har.1, har.2⟩

private theorem sqr_epi_exec
    {f0 f1 f3 gp ev fe im11 im1 im2 im3 emem flt irq f2l}
    {sq14 sp' t12 a5 y5 y6 y7 t14 y9 db14 y11 y12 y13 y14 y15 t13 a7 out ra : BitVec 32}
    (hload : x25519Loaded
      ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩) :
    let shIn : BioSharedState :=
      ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩
    let shOut : BioSharedState :=
      ⟨⟨f0, f1, ⟨[], ra⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩
    ∃ c',
      BioExecPCs [1700#32, 1704#32, 1706#32, 1708#32, 1710#32]
        ⟨1700#32, ⟨sq14, sp', t12, a5, y5, y6, y7, t14, y9, db14, y11, y12, y13, y14, y15⟩,
          t13, a7, false, none⟩ shIn c' shOut ∧
      x25519Loaded shOut ∧ BioNonFifoFrame shIn shOut ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x06b0#32 ∧
      c'.regs.X1 = ra ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = t12 ∧
      c'.regs.X5 = sq14 + db14 ∧ c'.regs.X6 = t14 ∧ c'.regs.X10 = out ∧ c'.eventMask = t13 := by
  let cEpiIn : BioCoreState :=
    ⟨1700#32, ⟨sq14, sp', t12, a5, y5, y6, y7, t14, y9, db14, y11, y12,
      y13, y14, y15⟩, t13, a7, false, none⟩
  let sh11 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 5 1700 sqrEpiOps cEpiIn sh11 sqrEpi_dec hload rfl rfl rfl (by
      dsimp only [cEpiIn, sh11, sqrEpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
        evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
      simp only [v4_get2, v4_set2, fifoPop_2]
      exact ⟨trivial, trivial, trivial, rfl, rfl, trivial⟩)
  dsimp only [cEpiIn, sh11, sqrEpiOps, evalSLBlock, execMini, setSReg, getSReg,
    evalBinOp, evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_set2, BitVec.zero_add] at hexEpi hldEpi hfrEpi
  rw [show ((1700#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x06b0#32 from rfl] at hexEpi
  exact ⟨_, hexEpi, hldEpi, hfrEpi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sqr_cols_10_to_15
    {f0 f1 f3 gp ev fe im0 im1 im2 im3 emem flt irq f2l}
    {sqC sp' a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 out ra : BitVec 32}
    (hload : x25519Loaded ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem,
      flt, irq⟩)
    (hspLo : 0x0F10 ≤ sp'.toNat) (hspHi : sp'.toNat + 48 ≤ 0x1000) (hspAl : sp'.toNat % 4 = 0)
    (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤ 1)
    (hw9B : t0.toNat + 2 ^ 32 * t1.toNat < 4 * 2 ^ 32) :
    ∃ c' im' o10 o11 t12 t13 t14 sq14 db14 k10 k11 k12 k13 w10 w11 w12 w13,
      let sh' : BioSharedState :=
        ⟨⟨f0, f1, ⟨[], ra⟩, f3⟩, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols10to15PCs
        ⟨1372#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
          a6, a7, false, none⟩
        ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' sh' ∧
      x25519Loaded sh' ∧
      BioNonFifoFrame ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt,
        irq⟩ sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x06b0#32 ∧
      c'.regs.X1 = ra ∧ c'.regs.X2 = sp' ∧ c'.regs.X3 = t12 ∧
      c'.regs.X5 = sq14 + db14 ∧ c'.regs.X6 = t14 ∧ c'.regs.X10 = out ∧ c'.eventMask = t13 ∧
      imemAgreeOutside im0 im' (sp'.toNat / 4 + 10) (sp'.toNat / 4 + 12) ∧
      readWords im' (sp' + 40#32) 2 = [o10, o11] ∧
      o10.toNat + 2 ^ 32 * (k10 + 2 * w10) =
        a5.toNat * a5.toNat + 2 * (a3.toNat * a7.toNat + a4.toNat * a6.toNat) +
          (dbl.toNat + sqC.toNat) + 2 * (t0.toNat + 2 ^ 32 * t1.toNat) ∧
      o11.toNat + 2 ^ 32 * (k11 + 2 * w11) =
        2 * (a4.toNat * a7.toNat + a5.toNat * a6.toNat) + k10 + 2 * w10 ∧
      t12.toNat + 2 ^ 32 * (k12 + 2 * w12) =
        a6.toNat * a6.toNat + 2 * (a5.toNat * a7.toNat) + k11 + 2 * w11 ∧
      t13.toNat + 2 ^ 32 * (k13 + 2 * w13) = 2 * (a6.toNat * a7.toNat) + k12 + 2 * w12 ∧
      t14.toNat + 2 ^ 32 * (db14.toNat + sq14.toNat) = a7.toNat * a7.toNat + k13 + 2 * w13 := by
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 →
      0x0F10 ≤ (sp' + BitVec.ofNat 32 off).toNat ∧
      (sp' + BitVec.ofNat 32 off).toNat < 0x1000 ∧
      (sp' + BitVec.ofNat 32 off).toNat % 4 = 0 := by
    intro off ho hoa
    have h := addr_add_toNat (a := sp') (k := off) (by omega)
    omega
  -- Col 10 (rot 0): CMAC_1ST(a3,a7), CMAC(a4,a6), FIN_EVEN(a5, 40)
  obtain ⟨c10a, r0_10a, r1_10a, r2_10a, hex10a, hnt_, hnp_, hpc10a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_10a, har10a⟩ :=
    sqr_cmac_first_exec ⟨0, by decide⟩ (pc := 1372) (pcNext := 1404#32) (rx := .x9) (ry := .x27)
      (vx := a3) (vy := a7) (x1 := sqC) (sp := sp') (a4 := a4) (a5 := a5)
      (t0 := t0) (t1 := t1) (t2 := t2) (a2 := a2) (a3 := a3) (dbl := dbl)
      (a0 := a0) (a1 := a1) (x13 := x13) (x14 := x14) (x15 := x15) (a6 := a6) (a7 := a7)
      c10m0_dec rfl hload (by decide) (by decide) rfl rfl
  rcases c10a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc10a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c10b, r0_10b, r1_10b, r2_10b, hex10b, hnt_, hnp_, hpc10b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_10b, har10b⟩ :=
    sqr_cmac_exec ⟨0, by decide⟩ (pc := 1404) (pcNext := 1436#32) (rx := .x3) (ry := .x26)
      (vx := a4) (vy := a6) (t0 := r0_10a) (t1 := r1_10a) (t2 := r2_10a)
      c10m1_dec rfl hload (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_10a)
  rcases c10b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc10b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c10f, o10, sq10, db10, r0_10, r1_10, r2_10, hex10f, hld10f, hfr10f, hnt_, hnp_, hpc10f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_10, hu1_10, hdb10, har10f⟩ :=
    sqr_fin_even_exec ⟨0,
      by decide⟩ (pc := 1436) (off := 40) (pcNext := 1476#32) (ai := .x4) (vai := a5)
      (sqC := sqC) (sp := sp') (t0 := r0_10b) (t1 := r1_10b) (t2 := r2_10b) (dbl := dbl)
      c10f_dec rfl rfl hload (by decide) rfl (hspPre 40 (by decide) rfl) hdbl hsq
  rcases c10f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc10f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_10 hu1_10
  -- Col 11 (rot 1): CMAC_1ST(a4,a7), CMAC(a5,a6), FIN_ODD(44)
  obtain ⟨c11a, r0_11a, r1_11a, r2_11a, hex11a, hnt_, hnp_, hpc11a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_11a, har11a⟩ :=
    sqr_cmac_first_exec ⟨1, by decide⟩ (pc := 1476) (pcNext := 1508#32) (rx := .x3) (ry := .x27)
      (vx := a4) (vy := a7) (t1 := r1_10) (t2 := r2_10)
      c11m0_dec rfl hld10f (by decide) (by decide) rfl rfl
  rcases c11a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc11a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c11b, r0_11b, r1_11b, r2_11b, hex11b, hnt_, hnp_, hpc11b,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hc2_11b, har11b⟩ :=
    sqr_cmac_exec ⟨1, by decide⟩ (pc := 1508) (pcNext := 1540#32) (rx := .x4) (ry := .x26)
      (vx := a5) (vy := a6) (t0 := r0_11a) (t1 := r1_11a) (t2 := r2_11a)
      c11m1_dec rfl hld10f (by decide) (by decide) rfl rfl (sqr_hc2_step1 hc2_11a)
  rcases c11b with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc11b hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c11f, o11, sq11, db11, r0_11, r1_11, r2_11, hex11f, hld11f, hfr11f, hnt_, hnp_, hpc11f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem,
    hu0_11, hu1_11, hdb11, hsq11, har11f⟩ :=
    sqr_fin_odd_exec ⟨1, by decide⟩ (pc := 1540) (off := 44) (pcNext := 1560#32)
      (sqC := sq10) (sp := sp') (t0 := r0_11b) (t1 := r1_11b) (t2 := r2_11b) (dbl := db10)
      c11f_dec rfl rfl hld10f (hspPre 44 (by decide) rfl) hdb10
  rcases c11f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc11f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_ hu0_11 hu1_11
  -- Col 12 (rot 2): CMAC_NOC2(a5,a7), FIN_EVEN_REG(a6 -> x3)
  have hw11Lt : r2_11.toNat + 2 ^ 32 * r0_11.toNat + a5.toNat * a7.toNat < 2 ^ 64 :=
    sqr_w11_lt a3 a7 a4 a6 a5 hw9B har10a har10b har11a har11b
  obtain ⟨c12a, r0_12a, r1_12a, r2_12a, hex12a, hnt_, hnp_, hpc12a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, _, har12a⟩ :=
    sqr_cmac_noc2_exec ⟨2, by decide⟩ (pc := 1560) (pcNext := 1580#32) (rx := .x4) (ry := .x27)
      (vx := a5) (vy := a7) (t0 := r0_11) (t2 := r2_11)
      c12m0_dec rfl hld11f (by decide) (by decide) rfl rfl hw11Lt
  rcases c12a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc12a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  let im11 := (im0.writeWord ((sp' + BitVec.ofNat 32 40).extractLsb' 2 10) o10).writeWord
    ((sp' + BitVec.ofNat 32 44).extractLsb' 2 10) o11
  let sh11 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩
  -- Col 12 FIN_EVEN_REG (1580 -> 1620, stores t12 into x3)
  obtain ⟨c12f, t12, sq12, db12, hex12f, hnt_, hnp_, hpc12f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx8, hx9, hx10, hx11, hx12, hgm, hem, hdb12, har12f⟩ :=
    sqr_col12_fin_exec (sh := sh11) (sq11 := sq11) (sp' := sp') (a4 := a4) (a5 := a5)
      (r0 := r0_12a) (r1 := r1_12a) (r2 := r2_12a) (a2 := a2) (a3 := a3) (db11 := db11)
      (a0 := a0) (a1 := a1) (y13 := y13) (y14 := y14) (y15 := y15) (a6 := a6) (a7 := a7)
      hld11f hdb11 hsq11
  rcases c12f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc12f hx1 hx2 hx3 hx4 hx5 hx6 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y8 y9 y10 y11 y12 g_ e_
  -- Col 13 (rot 0): CMAC_C1Z(a6, a7) (1620 -> 1640)
  obtain ⟨c13a, r0_13a, r1_13a, r2_13a, hex13a, hnt_, hnp_, hpc13a,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, _, har13a⟩ :=
    sqr_cmac_c1z_exec ⟨0, by decide⟩ (pc := 1620) (pcNext := 1640#32) (rx := .x26) (ry := .x27)
      (vx := a6) (vy := a7) (x1 := sq12) (sp := sp') (a4 := t12) (a5 := a5)
      (t0 := r0_12a) (t1 := r1_12a) (t2 := y7) (a2 := a2) (a3 := a3) (dbl := db12)
      (a0 := a0) (a1 := a1) (x13 := y13) (x14 := y14) (x15 := y15) (a6 := a6) (a7 := a7)
      c13m0_dec rfl hld11f (by decide) (by decide) rfl rfl
  rcases c13a with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g_, e_, tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc13a hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  -- Col 13 FIN_ODD_REG (1640 -> 1660, stores t13 into x26)
  obtain ⟨c13f, t13, sq13, db13, hex13f, hnt_, hnp_, hpc13f,
    hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hgm, hem, hdb13, hsq13,
      har13f⟩ :=
    sqr_col13_fin_exec (sh := sh11) (sq12 := sq12) (sp' := sp') (t12 := t12) (a5 := a5)
      (r0 := r0_13a) (r1 := r1_13a) (r2 := r2_13a) (a2 := a2) (a3 := a3) (db12 := db12)
      (a0 := a0) (a1 := a1) (y13 := y13) (y14 := y14) (y15 := y15) (a6 := a6) (a7 := a7)
      hld11f hdb12
  rcases c13f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc13f hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  -- Col 14 FIN_EVEN_REG (1660 -> 1700, stores t14 into x8)
  obtain ⟨c14f, t14, sq14, db14, hex14f, hnt_, hnp_, hpc14f,
    hx1, hx2, hx3, hx4, hx8, hx10, hgm, hem, hdb14, har14f⟩ :=
    sqr_col14_fin_exec (sh := sh11) (sq13 := sq13) (sp' := sp') (t12 := t12) (a5 := a5)
      (t13 := t13) (r1 := r1_13a) (r2 := r2_13a) (a2 := a2) (a3 := a3) (db13 := db13)
      (a0 := a0) (a1 := a1) (y13 := y13) (y14 := y14) (y15 := y15) (a7 := a7)
      hld11f hdb13 hsq13
  rcases c14f with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hnt_ hnp_ hpc14f hx1 hx2 hx3 hx4 hx8 hx10 hgm hem
  subst tr_ pw_ p_ y1 y2 y3 y4 y8 y10 g_ e_
  -- Epilogue (1700 -> 1712 = 0x06b0)
  obtain ⟨cEpi, hexEpi, hldEpi, hfrEpi, hntE, hnpE, hpcE, hx1E, hx2E, hx3E, hx5E, hx6E, hx10E,
    hemE⟩ :=
    sqr_epi_exec (sq14 := sq14) (sp' := sp') (t12 := t12) (a5 := a5) (y5 := y5) (y6 := y6)
      (y7 := y7) (t14 := t14) (y9 := y9) (db14 := db14) (y11 := y11) (y12 := y12) (y13 := y13)
      (y14 := y14) (y15 := y15) (t13 := t13) (a7 := a7) (out := out) (ra := ra) hld11f
  have hexAll := ((((((((((hex10a.trans hex10b).trans hex10f).trans hex11a).trans hex11b).trans
    hex11f).trans hex12a).trans hex12f).trans hex13a).trans hex13f).trans hex14f).trans hexEpi
  have hpcAll : ((((((((((sqrCmacFirstPCs 1372 ++ sqrCmacPCs 1404) ++ sqrFinEvenPCs 1436) ++
      sqrCmacFirstPCs 1476) ++ sqrCmacPCs 1508) ++ sqrFinOddPCs 1540) ++
      sqrCmacNoC2PCs 1560) ++ sqrFinEvenPCs 1580) ++ sqrCmacC1zPCs 1620) ++
      sqrFinOddPCs 1640) ++ sqrFinEvenPCs 1660) ++
      [1700#32, 1704#32, 1706#32, 1708#32, 1710#32] = sqrCols10to15PCs := by
    rfl
  rw [hpcAll] at hexAll
  have ⟨hag11, hrw11⟩ := sqr_write2_read im0 sp' hspHi hspAl o10 o11
  have hfrAll := (hfr10f.2.trans hfr11f.2).trans hfrEpi
  exact ⟨cEpi, im11, o10, o11, t12, t13, t14, sq14, db14,
    db10.toNat + sq10.toNat, db11.toNat + sq11.toNat, db12.toNat + sq12.toNat,
    db13.toNat + sq13.toNat,
    r1_10.toNat + 2 ^ 32 * r2_10.toNat, r2_11.toNat + 2 ^ 32 * r0_11.toNat,
    r0_12a.toNat, r1_13a.toNat,
    hexAll, hldEpi, hfrAll, hntE, hnpE, hpcE, hx1E, hx2E, hx3E, hx5E, hx6E, hx10E, hemE,
    hag11, hrw11,
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har10f) (sqr_mac2 har10a har10b),
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har11f) (sqr_mac2 har11a har11b),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har12f) har12a,
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har13f) har13a,
    by rw [har14f, Nat.add_right_comm (a7.toNat * a7.toNat) (2 * r1_13a.toNat),
           Nat.add_right_comm (a7.toNat * a7.toNat + db13.toNat) (2 * r1_13a.toNat),
           Nat.add_assoc (a7.toNat * a7.toNat)]⟩

/-! ## Public Specification of `fe_sqr` (`0x019c`) -/

@[expose] public section

/--
Machine-code specification of `fe_sqr` (`0x019c`):
given `a0 = out`, `a1 = pa` (both at or above caller `sp`, with 48 B scratch stack
`[sp - 48, sp) ⊆ [0x0F10, 0x1000)` and `FIFO2` empty), computes `out ≡ a * a (mod p25519)`
for arbitrary 8-word `< 2^256` input with arbitrary aliasing (`out = pa` supported).
Restores `sp`, `FIFO2.entries = []`, preserves `FIFOs 0, 1, 3`, and leaves caller memory
outside `out[0..7]` and scratch `[sp - 48, sp)` untouched.
-/
theorem fe_sqr_spec {c : BioCoreState} {sh : BioSharedState} {sp out pa : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x019c#32) (hsp : c.regs.X2 = sp)
    (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = pa)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hspLo : 0x0F10 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (haLo : sp.toNat ≤ pa.toNat) (haHi : pa.toNat + 32 ≤ 0x1000) (haAl : pa.toNat % 4 = 0) :
    ∃ c' sh',
      BioExecPCs feSqrPCs c sh c' sh' ∧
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
          limbs32Val (readWords (sh.imems.get 0) pa 8)) % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases sh with ⟨⟨f0, f1, ⟨f2e, f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only [Vec4.get] at hnt hnp hpc hsp ha0 ha1 hf2
  subst tr pw pc0 x2 x10 x11
  cases hf2
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 := addr_sub_toNat (k := 48) (by decide) (by omega) sp.isLt
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  let a0 := im0.readWord (pa.extractLsb' 2 10)
  let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
  let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
  let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
  let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
  let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
  let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
  let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
  obtain ⟨c4, imA, sq4, db4, t0_4, t1_4, t2_4, o0, o1, o2, o3, o4, k0, k1, k2, k3, w1, w2, w3,
    hexA, hldA, hfrA, hntA, hnpA, hpcA, hx1A, hx2A, hx3A, hx4A, hx5A, hx6A, hx7A, hx8A, hx9A, hx10A,
    hx11A, hx12A, hgmA, hemA, hdb4, ht2_4, hagA, hrwA, h0, h1, h2, h3, h4⟩ :=
    sqr_cols_0_to_4 hload hspLo hspHi hspAl haLo haHi haAl
  rcases c4 with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hntA hnpA hpcA hx1A hx2A hx3A hx4A hx5A hx6A hx7A hx8A hx9A hx10A hx11A hx12A hgmA
  dsimp only at hemA
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  obtain ⟨c9, imB, sq9, db9, t0_9, t1_9, t2_9, o5, o6, o7, o8, o9, k5, k6, k7, k8, w5, w6, w7, w8,
    hexB, hldB, hfrB, hntB, hnpB, hpcB, hx1B, hx2B, hx3B, hx4B, hx5B, hx6B, hx7B, hx8B, hx9B, hx10B,
    hx11B, hx12B, hgmB, hemB, hdb9, hsq9, hagB, hrwB, h5, h6, h7, h8, h9⟩ :=
    sqr_cols_5_to_9 (sqC := sq4) (sp' := sp') (a4 := a4) (a5 := a5)
      (t0 := t0_4) (t1 := t1_4) (t2 := t2_4) (a2 := a2) (a3 := a3) (dbl := db4)
      (a0 := a0) (a1 := a1) (a6 := a6) (a7 := a7)
      hldA (by omega) (by omega) hsp'Al hdb4 ht2_4
  rcases c9 with ⟨p_, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, g_, e_,
    tr_, pw_⟩
  dsimp only at hntB hnpB hpcB hx1B hx2B hx3B hx4B hx5B hx6B hx7B hx8B hx9B hx10B hx11B hx12B hgmB
  dsimp only at hemB
  subst tr_ pw_ p_ y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 g_ e_
  have hw9B : t0_9.toNat + 2 ^ 32 * t1_9.toNat < 4 * 2 ^ 32 :=
    sqr_w9_bound a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨c15, imC, o10, o11, t12, t13, t14, sq14, db14, k10, k11, k12, k13, w10, w11, w12, w13,
    hexC, hldC, hfrC, hntC, hnpC, hpcC, hx1C, hx2C, hx3C, hx5C, hx6C, hx10C, hemC,
    hagC, hrwC, h10, h11, h12, h13, h14⟩ :=
    sqr_cols_10_to_15 (sqC := sq9) (sp' := sp') (a4 := a4) (a5 := a5)
      (t0 := t0_9) (t1 := t1_9) (t2 := t2_9) (a2 := a2) (a3 := a3) (dbl := db9)
      (a0 := a0) (a1 := a1) (a6 := a6) (a7 := a7) (out := out) (ra := x1)
      hldB (by omega) (by omega) hsp'Al hdb9 hsq9 hw9B
  -- `j .Lreduce512` at `0x06b0` -> `0x0cb0`
  have hjal := bioExecPCs_jal_tgt 0x06b0 .x0 1536 2 0x06b2#32 0x0cb0#32
    (by decide) (by decide) (by decide) hldC hntC hnpC hpcC
  dsimp only [setSReg] at hjal
  obtain ⟨cF, shF, hexR, hldF, hfrR, hntF, hnpF, hpcF, hx1F, hspF, _, _, hagR, hModR⟩ :=
    reduce512_spec (c := { c15 with pc := 0x0cb0#32 }) (sp := sp') (out := out)
      hldC hntC hnpC rfl hx2C hx10C (by omega) (by omega) hsp'Al (by omega) hoHi hoAl
      (Or.inl (by omega))
  dsimp only [v4_get0] at hpcF hx1F hspF hagR hModR
  rw [hx1C] at hpcF hx1F
  rw [hx3C, hemC, hx6C, hx5C] at hModR
  have hexAll := (((hexA.trans hexB).trans hexC).trans hjal).trans hexR
  have hpcAll : (((sqrCols0to4PCs ++ sqrCols5to9PCs) ++ sqrCols10to15PCs) ++ [0x06b0#32]) ++
      reduce512PCs = feSqrPCs := by
    unfold feSqrPCs
    simp only [List.append_assoc]
  rw [hpcAll] at hexAll
  change imemAgreeOutside im0 imA (sp'.toNat / 4) (sp'.toNat / 4 + 5) at hagA
  have hagPre : imemAgreeOutside im0 imC (sp'.toNat / 4) (sp'.toNat / 4 + 12) :=
    ((hagA.mono (by omega) (by omega)).trans (hagB.mono (by omega) (by omega))).trans
      (hagC.mono (by omega) (by omega))
  have hfrAll : BioNonFifoFrame
      ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ shF :=
    ((hfrA.trans hfrB.2).trans hfrC).trans hfrR.2
  have hfifoEq : shF.fifos = ⟨f0, f1, ⟨[], x1⟩, f3⟩ := hfrR.1
  refine ⟨cF, shF, hexAll, hldF, hfrAll,
    by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl, by rw [hfifoEq]; rfl,
    hntF, hnpF, hpcF, hx1F, by rw [hspF, bv32_m48_p48], ?_, ?_⟩
  · intro idx hspOut houtOut
    dsimp only [v4_get0]
    rw [hagR idx (by omega), hagPre idx (by omega)]
  · have hrw12 : readWords imC sp' 12 = [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] := by
      have h05 : readWords imC sp' 5 = [o0, o1, o2, o3, o4] := by
        rw [readWords_eq_of_agreeOutside hagC (by omega) hsp'Al (Or.inl (by omega)),
            readWords_eq_of_agreeOutside hagB (by omega) hsp'Al (Or.inl (by omega)), hrwA]
      have h55 : readWords imC (sp' + 20#32) 5 = [o5, o6, o7, o8, o9] := by
        have h20 := addr_add_toNat (a := sp') (k := 20) (by omega)
        rw [readWords_eq_of_agreeOutside hagC (by omega) (by omega) (Or.inl (by omega)), hrwB]
      have hsp40 : sp' + 20#32 + BitVec.ofNat 32 (4 * 5) = sp' + 40#32 := by grind
      rw [show (12 : Nat) = 5 + 7 from rfl, readWords_append imC sp' 5 7 (by omega),
        show (7 : Nat) = 5 + 2 from rfl, readWords_append imC (sp' + 20#32) 5 2
          (by rw [addr_add_toNat (by omega)]; omega),
        hsp40, h05, h55, hrwC]
      rfl
    have hrwA8 : readWords im0 pa 8 = [a0, a1, a2, a3, a4, a5, a6, a7] := by
      simp only [readWords, bv32_add_assoc_const]
      rfl
    rw [hModR, hrw12]
    dsimp only [v4_get0]
    rw [hrwA8]
    have hrec := sqr_comba_recombine
      a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat
      o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
      o8.toNat o9.toNat o10.toNat o11.toNat t12.toNat t13.toNat t14.toNat (db14.toNat + sq14.toNat)
      k0 k1 k2 k3 (db4.toNat + sq4.toNat) k5 k6 k7 k8 (db9.toNat + sq9.toNat) k10 k11 k12 k13
      w1 w2 w3 (t1_4.toNat + 2 ^ 32 * t2_4.toNat) w5 w6 w7 w8 (t0_9.toNat + 2 ^ 32 * t1_9.toNat)
      w10 w11 w12 w13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have ht15Eq := sqr_t15_no_wrap a0.isLt a1.isLt a2.isLt a3.isLt a4.isLt a5.isLt a6.isLt a7.isLt
      hrec
    simp only [List.cons_append, List.nil_append, limbs32Val, Nat.mul_zero, Nat.add_zero]
    rw [ht15Eq, hrec]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
