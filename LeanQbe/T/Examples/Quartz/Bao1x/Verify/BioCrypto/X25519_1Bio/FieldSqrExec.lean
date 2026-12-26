/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqrHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Generic Comba Macro Executors for `fe_sqr` (`X25519_1Bio.FieldSqrExec`)

Internal-only generic execution helpers for the rotating Comba macros (`CMAC`, `CMAC_FIRST`,
`CMAC_NOC2`, `CMAC_C1Z`, `FIN_ODD`, `FIN_EVEN`, `FIN_ODD_REG`, `FIN_EVEN_REG`) of `fe_sqr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl

private theorem getSReg_setSReg_x13 (c : BioCoreState) (p : BitVec 32) (r : Kraken.RISCV.Reg)
  (v : BitVec 32)
    (h : r ≠ .x13) : getSReg { setSReg c .x13 v with pc := p } r = getSReg c r := by
  cases r <;> simp_all [getSReg, setSReg, BioRegs.get, BioRegs.set]

private theorem getSReg_setSReg_x14 (c : BioCoreState) (p : BitVec 32) (r : Kraken.RISCV.Reg)
  (v : BitVec 32)
    (h : r ≠ .x14) : getSReg { setSReg c .x14 v with pc := p } r = getSReg c r := by
  cases r <;> simp_all [getSReg, setSReg, BioRegs.get, BioRegs.set]

private theorem evalSLBlock_cons2 (a b : Nat × MiniOp × Nat) (rest : List (Nat × MiniOp × Nat))
    (c : BioCoreState) (sh : BioSharedState) :
    evalSLBlock (a :: b :: rest) c sh =
      let p := evalSLBlock [a, b] c sh
      evalSLBlock rest p.1 p.2 := rfl

@[expose] public section

def sqrRot3Regs : Fin 3 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7)
  | ⟨1, _⟩ => (.x6, .x7, .x5)
  | ⟨2, _⟩ => (.x7, .x5, .x6)

def sqrRot3Vals (t0 t1 t2 : BitVec 32) : Fin 3 → BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (t0, t1, t2)
  | ⟨1, _⟩ => (t1, t2, t0)
  | ⟨2, _⟩ => (t2, t0, t1)

noncomputable def sqrCmacOps (pc : Nat) (rx ry c0 c1 c2 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
   (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)]

noncomputable def sqrCmacFirstOps (pc : Nat) (rx ry c0 c1 c2 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
   (pc + 28, .bin .add c2 .x13 .x14, 4)]

noncomputable def sqrCmacNoC2Ops (pc : Nat) (rx ry c0 c1 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)]

noncomputable def sqrCmacC1zOps (pc : Nat) (rx ry c0 c1 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu c1 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
   (pc + 16, .bin .add c1 c1 .x15, 4)]

noncomputable def sqrFinOddOps (pc off : Nat) (c0 : Kraken.RISCV.Reg) : List (Nat × MiniOp × Nat) :=
  [(pc, .imm .srli .x13 c0 31, 4), (pc + 4, .imm .slli c0 c0 1, 2),
   (pc + 6, .bin .add c0 c0 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
   (pc + 10, .bin .add c0 c0 .x1, 2), (pc + 12, .bin .sltu .x1 c0 .x1, 4),
   (pc + 16, .sw c0 .x2 (Int64.ofNat off), 4)]

noncomputable def sqrFinEvenOps (pc off : Nat) (ai c0 : Kraken.RISCV.Reg) : List
  (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4),
   (pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
   (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
   (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
   (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .sw .x14 .x2 (Int64.ofNat off), 2),
   (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
   (pc + 36, .bin .add .x1 .x1 c0, 4)]

def sqrCmacPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
   BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 22), BitVec.ofNat 32 (pc + 24),
   BitVec.ofNat 32 (pc + 28)]

def sqrCmacFirstPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16),
   BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 24), BitVec.ofNat 32 (pc + 28)]

def sqrCmacNoC2PCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16)]

def sqrCmacC1zPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 16)]

def sqrFinOddPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 6),
   BitVec.ofNat 32 (pc + 8), BitVec.ofNat 32 (pc + 10), BitVec.ofNat 32 (pc + 12),
   BitVec.ofNat 32 (pc + 16)]

def sqrFinEvenPCs (pc : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 8),
   BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14), BitVec.ofNat 32 (pc + 16),
   BitVec.ofNat 32 (pc + 18), BitVec.ofNat 32 (pc + 20), BitVec.ofNat 32 (pc + 24),
   BitVec.ofNat 32 (pc + 26), BitVec.ofNat 32 (pc + 28), BitVec.ofNat 32 (pc + 32),
   BitVec.ofNat 32 (pc + 36)]

theorem sqr_cmac_exec (rot : Fin 3) {pc : Nat} {pcNext : BitVec 32}
    {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32}
    {sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 10 =
      some (sqrCmacOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1 (sqrRot3Regs rot).2.2))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      4#32 = pcNext)
    (hload : x25519Loaded sh)
    (hrxNe : rx ≠ .x13) (hryNe : ry ≠ .x13)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy)
    (hc2Lt : (sqrRot3Vals t0 t1 t2 rot).2.2.toNat + 2 < 2 ^ 32) :
    let (c0, c1, c2) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (sqrCmacPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
          a7, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u2.toNat ≤ c2.toNat + 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  let c2v := (sqrRot3Vals t0 t1 t2 rot).2.2
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, c1v, c2v, sqrRot3Regs, sqrRot3Vals, sqrCmacOps] at hdec hc2Lt ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7,
        false, none⟩
    have hblk := bioExecPCs_of_slBlock 10 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial⟩
    -- Reduce ONLY the first 2 instructions (`mul x13, rx, ry; mulhu x14, rx, ry`) so `rw [hrx,
    -- hry]` is instant!
    have h2 : evalSLBlock
        [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)] cIn sh =
        (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, Kraken.RISCV.rvMulhu vx vy,
            x15⟩,
          a6, a7, false, none⟩, sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setSReg_x13 _ _ _ _ hrxNe, getSReg_setSReg_x13 _ _ _ _ hryNe, hrx, hry]; rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    dsimp only [evalSLBlock, execMini, evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get,
      List.map] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_arith vx vy c0v c1v c2v hc2Lt
    dsimp only [c0v, c1v, c2v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl,
      rfl, rfl, har.1, har.2⟩ }

theorem sqr_cmac_first_exec (rot : Fin 3) {pc : Nat} {pcNext : BitVec 32}
    {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32}
    {sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 9 =
      some (sqrCmacFirstOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1
        (sqrRot3Regs rot).2.2))
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      pcNext)
    (hload : x25519Loaded sh)
    (hrxNe : rx ≠ .x13) (hryNe : ry ≠ .x13)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy) :
    let (c0, c1, _) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (sqrCmacFirstPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
          a7, false, none⟩
        sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u2.toNat ≤ 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        c0.toNat + 2 ^ 32 * c1.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, c1v, sqrRot3Regs, sqrRot3Vals, sqrCmacFirstOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7,
        false, none⟩
    have hblk := bioExecPCs_of_slBlock 9 pc _ cIn sh hdec hload rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    have h2 : evalSLBlock
        [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)] cIn sh =
        (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, Kraken.RISCV.rvMulhu vx vy,
            x15⟩,
          a6, a7, false, none⟩, sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setSReg_x13 _ _ _ _ hrxNe, getSReg_setSReg_x13 _ _ _ _ hryNe, hrx, hry]; rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    dsimp only [evalSLBlock, execMini, evalBinOp, setSReg, getSReg, BioRegs.set, BioRegs.get,
      List.map] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_first_arith vx vy c0v c1v
    dsimp only [c0v, c1v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl,
      rfl, rfl, har.1, har.2⟩ }

theorem sqr_fin_odd_exec (rot : Fin 3) {pc off : Nat} {pcNext : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 7 = some (sqrFinOddOps pc off (sqrRot3Regs rot).1))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 = pcNext)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspPre : 0x0F10 ≤ (sp + BitVec.ofNat 32 off).toNat ∧
      (sp + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (sp + BitVec.ofNat 32 off).toNat % 4 = 0)
    (hdbl : dbl.toNat ≤ 1) :
    let (c0, c1, c2) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' out sqC' dbl' t0' t1' t2',
      let im' := im0.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, _) := sqrRot3Vals t0' t1' t2' ⟨(rot.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (sqrFinOddPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
          a7, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = sqC' ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl' ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u0 = c1 ∧ u1 = c2 ∧ dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) = 2 * c0.toNat + dbl.toNat + sqC.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, sqrRot3Regs, sqrRot3Vals, sqrFinOddOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
        a7, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    obtain ⟨hex, hld, hfr, _, _⟩ :=
      bioExecPCs_of_slBlock 7 pc _ cIn shIn hdec hload rfl rfl rfl (by
        dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        rw [hoff]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hspPre, trivial⟩)
    dsimp only [cIn, shIn, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
      evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex hld hfr
    simp only [v4_get0, v4_set0, hoff, i64_1_nat, i64_31_nat, BitVec.zero_add] at hex hld hfr
    rw [hpcN] at hex
    have har := sqr_fin_odd_arith c0v dbl sqC hdbl
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, _, hex, hld, ⟨rfl, hfr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har.1, har.2.1, har.2.2⟩ }

theorem sqr_fin_even_exec (rot : Fin 3) {pc off : Nat} {pcNext : BitVec 32}
    {ai : Kraken.RISCV.Reg} {vai : BitVec 32}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hdec : decodeSLBlock pc 13 = some (sqrFinEvenOps pc off ai (sqrRot3Regs rot).1))
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 4#32 + 4#32 = pcNext)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (haiNe : ai ≠ .x14)
    (hai : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ai = vai)
    (hspPre : 0x0F10 ≤ (sp + BitVec.ofNat 32 off).toNat ∧
      (sp + BitVec.ofNat 32 off).toNat < 0x1000 ∧ (sp + BitVec.ofNat 32 off).toNat % 4 = 0)
    (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤ 1) :
    let (c0, c1, c2) := sqrRot3Vals t0 t1 t2 rot
    ∃ c' out sqC' dbl' t0' t1' t2',
      let im' := im0.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, _) := sqrRot3Vals t0' t1' t2' ⟨(rot.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (sqrFinEvenPCs pc)
        ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
          a7, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = pcNext ∧
      c'.regs.X1 = sqC' ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = a4 ∧ c'.regs.X4 = a5 ∧
      c'.regs.X5 = t0' ∧ c'.regs.X6 = t1' ∧ c'.regs.X7 = t2' ∧
      c'.regs.X8 = a2 ∧ c'.regs.X9 = a3 ∧ c'.regs.X10 = dbl' ∧ c'.regs.X11 = a0 ∧ c'.regs.X12 = a1 ∧
      c'.gpioMask = a6 ∧ c'.eventMask = a7 ∧
      u0 = c1 ∧ u1 = c2 ∧ dbl'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) =
        vai.toNat * vai.toNat + 2 * c0.toNat + dbl.toNat + sqC.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  rcases rot with ⟨_ | _ | _ | r, hr⟩
  case succ.succ.succ => omega
  all_goals {
    dsimp only [c0v, sqrRot3Regs, sqrRot3Vals, sqrFinEvenOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6,
        a7, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    have hblk := bioExecPCs_of_slBlock 13 pc _ cIn shIn hdec hload rfl rfl rfl (by
        dsimp only [cIn, shIn, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
          evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
        rw [hoff]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hspPre, trivial, trivial, trivial, trivial⟩)
    have h2 : evalSLBlock
        [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4)] cIn shIn =
        (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, vai * vai,
            Kraken.RISCV.rvMulhu vai vai⟩,
          a6, a7, false, none⟩, shIn) := by
      dsimp only [cIn, shIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setSReg_x14 _ _ _ _ haiNe, hai]; rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, hld, hfr, _, _⟩
    dsimp only [shIn, evalSLBlock, execMini, evalBinOp, evalImmOp, setSReg, getSReg,
      BioRegs.set, BioRegs.get, List.map] at hex hld hfr
    simp only [v4_get0, v4_set0, hoff, i64_1_nat, i64_31_nat, BitVec.zero_add] at hex hld hfr
    rw [hpcN] at hex
    have har := sqr_fin_even_arith vai c0v dbl sqC hdbl hsq
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, _, hex, hld, ⟨rfl, hfr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har.1, har.2⟩ }

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
