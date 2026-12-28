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

/-! ## Private FIFO and Explicit-State Comba Wrappers -/

private theorem fifoPush_0 (v l : BitVec 32) : BioFifo.push ⟨[], l⟩ v = ⟨[v], l⟩ := rfl
private theorem fifoPush_1 (v0 v1 l : BitVec 32) : BioFifo.push ⟨[v0], l⟩ v1 = ⟨[v0, v1], l⟩ := rfl
private theorem fifoPop_2 (v0 v1 l : BitVec 32) :
    BioFifo.pop ⟨[v0, v1], l⟩ = (v0, ⟨[v1], v0⟩) := rfl

private theorem getSReg_setPc_ne (c : BioCoreState) (p : BitVec 32) {r1 r2 : Kraken.RISCV.Reg}
    (v : BitVec 32) (h : r2 ≠ r1) :
    getSReg { setSReg c r1 v with pc := p } r2 = getSReg c r2 := by
  have := getSReg_setSReg_ne c h.symm v
  cases r2 <;> simpa [getSReg] using this

private theorem evalSLBlock_cons2 (a b : Nat × MiniOp × Nat) (rest : List (Nat × MiniOp × Nat))
    (c : BioCoreState) (sh : BioSharedState) :
    evalSLBlock (a :: b :: rest) c sh =
      let p := evalSLBlock [a, b] c sh
      evalSLBlock rest p.1 p.2 := rfl

private theorem lt_2_32_of_le2 {x : BitVec 32} (h : x.toNat ≤ 2) : x.toNat + 2 < 2 ^ 32 := by omega
private theorem lt_2_32_of_le4 {x y : BitVec 32} (h1 : x.toNat ≤ 2) (h2 : y.toNat ≤ x.toNat + 2) :
    y.toNat + 2 < 2 ^ 32 := by omega
private theorem lt_2_32_of_le6 {x y z : BitVec 32} (h1 : x.toNat ≤ 2)
    (h2 : y.toNat ≤ x.toNat + 2) (h3 : z.toNat ≤ y.toNat + 2) : z.toNat + 2 < 2 ^ 32 := by omega

private theorem sqr_cmac_noc2_exec (rot : Fin 3) {pc : Nat} {rx ry : Kraken.RISCV.Reg}
    {vx vy : BitVec 32} {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ sh)
    (hdec : decodeSLBlock pc 6 =
      some (sqrCmacNoC2Ops pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1))
    (hload : x25519Loaded sh)
    (hlt : (sqrRot3Vals t0 t1 t2 rot).1.toNat + 2 ^ 32 * (sqrRot3Vals t0 t1 t2 rot).2.1.toNat +
      vx.toNat * vy.toNat < 2 ^ 64)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 20) := by rfl)
    (hrxNe : rx ≠ .x13 := by decide) (hryNe : ry ≠ .x13 := by decide)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx := by rfl)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy := by rfl) :
    let (c0v, c1v, c2v) := sqrRot3Vals t0 t1 t2 rot
    ∃ x13' x14' x15' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (pcs0 ++ sqrCmacNoC2PCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 20),
          ⟨x1, sp, a4, a5, t0', t1', t2', a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ sh ∧
      u2 = c2v ∧ u0.toNat + 2 ^ 32 * u1.toNat =
        c0v.toNat + 2 ^ 32 * c1v.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, c1v, sqrRot3Regs, sqrRot3Vals, sqrCmacNoC2Ops] at hdec hlt ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 6 pc _ cIn sh hdec hload rfl rfl rfl (by repeat constructor)
    have h2 : evalSLBlock [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4)]
        cIn sh = (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, Kraken.RISCV.rvMulhu vx vy,
            x15⟩, a6, a7, false, none⟩, sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setPc_ne _ _ _ hrxNe, getSReg_setPc_ne _ _ _ hryNe, hrx, hry]
      rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    sl_dsimp [evalSLBlock] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_noc2_arith vx vy c0v c1v hlt
    dsimp only [c0v, c1v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, hprev.trans hex, rfl, har⟩

private theorem sqr_cmac_c1z_exec (rot : Fin 3) {pc : Nat} {rx ry : Kraken.RISCV.Reg}
    {vx vy : BitVec 32} {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ sh)
    (hdec : decodeSLBlock pc 5 =
      some (sqrCmacC1zOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1))
    (hload : x25519Loaded sh)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 20) := by rfl)
    (hrxNe : rx ≠ .x13 := by decide) (hryNe : ry ≠ .x13 := by decide)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx := by rfl)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy := by rfl) :
    let (c0v, _, c2v) := sqrRot3Vals t0 t1 t2 rot
    ∃ x13' x14' x15' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (pcs0 ++ sqrCmacC1zPCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 20),
          ⟨x1, sp, a4, a5, t0', t1', t2', a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ sh ∧
      u2 = c2v ∧ u0.toNat + 2 ^ 32 * u1.toNat = c0v.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let r1 := (sqrRot3Regs rot).2.1
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, r1, sqrRot3Regs, sqrRot3Vals, sqrCmacC1zOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 5 pc _ cIn sh hdec hload rfl rfl rfl (by repeat constructor)
    have h2 : evalSLBlock [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu r1 rx ry, 4)]
        cIn sh = (setSReg ⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, vx * vy, x14, x15⟩,
          a6, a7, false, none⟩ r1 (Kraken.RISCV.rvMulhu vx vy), sh) := by
      dsimp only [cIn, evalSLBlock, execMini, evalBinOp, r1, sqrRot3Regs]
      rw [getSReg_setPc_ne _ _ _ hrxNe, getSReg_setPc_ne _ _ _ hryNe, hrx, hry]
      rfl
    rw [evalSLBlock_cons2] at hblk
    dsimp only [r1, sqrRot3Regs] at h2
    rw [h2] at hblk
    rcases hblk with ⟨hex, _, _, _, _⟩
    sl_dsimp [evalSLBlock] at hex
    rw [hpcN] at hex
    have har := sqr_cmac_c1z_arith vx vy c0v
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, hprev.trans hex, rfl, har⟩

/-! ## Decoded Straight-Line Blocks & Per-Macro Checks (`0x019c..0x06b0`) -/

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
private theorem c2m_dec : decodeSLBlock 484 6 = some (sqrCmacNoC2Ops 484 .x11 .x8 .x6 .x7) :=
  by decide
private theorem c2f_dec : decodeSLBlock 504 13 = some (sqrFinEvenOps 504 8 .x12 .x6) := by decide
private theorem c3m0_dec : decodeSLBlock 544 5 = some (sqrCmacC1zOps 544 .x11 .x9 .x7 .x5) :=
  by decide
private theorem c3m1_dec : decodeSLBlock 564 9 = some (sqrCmacFirstOps 564 .x12 .x8 .x7 .x5 .x6) :=
  by decide
private theorem c3f_dec : decodeSLBlock 596 7 = some (sqrFinOddOps 596 12 .x7) := by decide
private theorem c4m0_dec : decodeSLBlock 616 9 = some (sqrCmacFirstOps 616 .x11 .x3 .x5 .x6 .x7) :=
  by decide
private theorem c4m1_dec : decodeSLBlock 648 10 = some (sqrCmacOps 648 .x12 .x9 .x5 .x6 .x7) :=
  by decide
private theorem c4f_dec : decodeSLBlock 680 13 = some (sqrFinEvenOps 680 16 .x8 .x5) := by decide
private theorem c5m0_dec : decodeSLBlock 720 9 = some (sqrCmacFirstOps 720 .x11 .x4 .x6 .x7 .x5) :=
  by decide
private theorem c5m1_dec : decodeSLBlock 752 10 = some (sqrCmacOps 752 .x12 .x3 .x6 .x7 .x5) :=
  by decide
private theorem c5m2_dec : decodeSLBlock 784 10 = some (sqrCmacOps 784 .x8 .x9 .x6 .x7 .x5) :=
  by decide
private theorem c5f_dec : decodeSLBlock 816 7 = some (sqrFinOddOps 816 20 .x6) := by decide
private theorem c6m0_dec : decodeSLBlock 836 9 = some (sqrCmacFirstOps 836 .x11 .x26 .x7 .x5 .x6) :=
  by decide
private theorem c6m1_dec : decodeSLBlock 868 10 = some (sqrCmacOps 868 .x12 .x4 .x7 .x5 .x6) :=
  by decide
private theorem c6m2_dec : decodeSLBlock 900 10 = some (sqrCmacOps 900 .x8 .x3 .x7 .x5 .x6) :=
  by decide
private theorem c6f_dec : decodeSLBlock 932 13 = some (sqrFinEvenOps 932 24 .x9 .x7) := by decide
private theorem c7m0_dec : decodeSLBlock 972 9 = some (sqrCmacFirstOps 972 .x11 .x27 .x5 .x6 .x7) :=
  by decide
private theorem c7m1_dec : decodeSLBlock 1004 10 = some (sqrCmacOps 1004 .x12 .x26 .x5 .x6 .x7) :=
  by decide
private theorem c7m2_dec : decodeSLBlock 1036 10 = some (sqrCmacOps 1036 .x8 .x4 .x5 .x6 .x7) :=
  by decide
private theorem c7m3_dec : decodeSLBlock 1068 10 = some (sqrCmacOps 1068 .x9 .x3 .x5 .x6 .x7) :=
  by decide
private theorem c7f_dec : decodeSLBlock 1100 7 = some (sqrFinOddOps 1100 28 .x5) := by decide
private theorem c8m0_dec : decodeSLBlock 1120 9 =
  some (sqrCmacFirstOps 1120 .x12 .x27 .x6 .x7 .x5) := by decide
private theorem c8m1_dec : decodeSLBlock 1152 10 = some (sqrCmacOps 1152 .x8 .x26 .x6 .x7 .x5) :=
  by decide
private theorem c8m2_dec : decodeSLBlock 1184 10 = some (sqrCmacOps 1184 .x9 .x4 .x6 .x7 .x5) :=
  by decide
private theorem c8f_dec : decodeSLBlock 1216 13 = some (sqrFinEvenOps 1216 32 .x3 .x6) := by decide
private theorem c9m0_dec : decodeSLBlock 1256 9 =
  some (sqrCmacFirstOps 1256 .x8 .x27 .x7 .x5 .x6) := by decide
private theorem c9m1_dec : decodeSLBlock 1288 10 = some (sqrCmacOps 1288 .x9 .x26 .x7 .x5 .x6) :=
  by decide
private theorem c9m2_dec : decodeSLBlock 1320 10 = some (sqrCmacOps 1320 .x3 .x4 .x7 .x5 .x6) :=
  by decide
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
private theorem c12m0_dec : decodeSLBlock 1560 6 = some (sqrCmacNoC2Ops 1560 .x4 .x27 .x7 .x5) :=
  by decide
private theorem c12f_dec : decodeSLBlock 1580 13 = some sqrCol12FinOps := by decide
private theorem c13m0_dec : decodeSLBlock 1620 5 = some (sqrCmacC1zOps 1620 .x26 .x27 .x5 .x6) :=
  by decide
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

/-! ## Private Arithmetic & Write-Readback Helpers -/

private theorem bv32_prod_bound (x y : BitVec 32) :
    x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)

private theorem sqr_col_fin {o dsq wOut diag pSum dsqIn wIn c0 : Nat}
    (hf : o + 2 ^ 32 * dsq = diag + 2 * c0 + dsqIn)
    (hm : c0 + 2 ^ 32 * wOut = wIn + pSum) :
    o + 2 ^ 32 * (dsq + 2 * wOut) = diag + 2 * pSum + dsqIn + 2 * wIn := by omega

private theorem sqr_col_fin_odd {o dsq wOut pSum dsqIn wIn c0 : Nat}
    (hf : o + 2 ^ 32 * dsq = 2 * c0 + dsqIn) (hm : c0 + 2 ^ 32 * wOut = wIn + pSum) :
    o + 2 ^ 32 * (dsq + 2 * wOut) = 2 * pSum + dsqIn + 2 * wIn := by omega

private theorem sqr_col1_fin {o dsq wOut pSum k0 c0 : Nat}
    (hf : o + 2 ^ 32 * dsq = 2 * c0 + 0 + k0) (hm : c0 + 2 ^ 32 * wOut = pSum) :
    o + 2 ^ 32 * (dsq + 2 * wOut) = 2 * pSum + k0 := by omega

private theorem sqr_col3_fin {o dsq wIn p0 p1 c0 c1 d0 d1 d2 dsqIn : Nat}
    (hf : o + 2 ^ 32 * dsq = 2 * d0 + dsqIn) (h1 : c0 + 2 ^ 32 * c1 = wIn + p0)
    (h2 : d0 + 2 ^ 32 * d1 + 2 ^ 64 * d2 = c0 + 2 ^ 32 * c1 + p1) :
    o + 2 ^ 32 * (dsq + 2 * (d1 + 2 ^ 32 * d2)) = 2 * (p0 + p1) + dsqIn + 2 * wIn := by omega

private theorem sqr_mac2 {x0 y0 x1 y1 z1 x2 y2 z2 p0 p1 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1) :
    x2 + 2 ^ 32 * (y2 + 2 ^ 32 * z2) = (x0 + 2 ^ 32 * y0) + (p0 + p1) := by omega

private theorem sqr_mac3 {x0 y0 x1 y1 z1 x2 y2 z2 x3 y3 z3 p0 p1 p2 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1)
    (h3 : x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 = x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 + p2) :
    x3 + 2 ^ 32 * (y3 + 2 ^ 32 * z3) = (x0 + 2 ^ 32 * y0) + (p0 + p1 + p2) := by omega

private theorem sqr_mac4 {x0 y0 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 p0 p1 p2 p3 : Nat}
    (h1 : x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 = x0 + 2 ^ 32 * y0 + p0)
    (h2 : x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 = x1 + 2 ^ 32 * y1 + 2 ^ 64 * z1 + p1)
    (h3 : x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 = x2 + 2 ^ 32 * y2 + 2 ^ 64 * z2 + p2)
    (h4 : x4 + 2 ^ 32 * y4 + 2 ^ 64 * z4 = x3 + 2 ^ 32 * y3 + 2 ^ 64 * z3 + p3) :
    x4 + 2 ^ 32 * (y4 + 2 ^ 32 * z4) = (x0 + 2 ^ 32 * y0) + (p0 + p1 + p2 + p3) := by omega

private theorem sqr_noc2_bd0 (x y c0 : BitVec 32) :
    c0.toNat + 2 ^ 32 * (0#32 : BitVec 32).toNat + x.toNat * y.toNat < 2 ^ 64 := by
  have := bv32_prod_bound x y
  have := c0.isLt
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl]
  omega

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
  have := Nat.mul_le_mul_left (2 ^ 32) hb
  rw [Nat.mul_succ] at this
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
  have hA : A < 2 ^ 256 := add_mul_lt_pow ha0 (add_mul_lt_pow ha1 (add_mul_lt_pow ha2
    (add_mul_lt_pow ha3 (add_mul_lt_pow ha4 (add_mul_lt_pow ha5 (add_mul_lt_pow ha6 ha7))))))
  have hA2 : A * A < (2 ^ 32) ^ 15 * 2 ^ 32 := by
    rw [show (2 ^ 32) ^ 15 * 2 ^ 32 = 2 ^ 256 * 2 ^ 256 by
      rw [show 2 ^ 256 = (2 ^ 32) ^ 8 by rw [← Nat.pow_mul], ← Nat.pow_add,
        show 8 + 8 = 15 + 1 from rfl, Nat.pow_succ]]
    exact Nat.mul_lt_mul_of_lt_of_lt hA hA
  have hlo : (2 ^ 32) ^ 15 * (db14.toNat + sq14.toNat) ≤ A * A := by
    rw [← hrec]
    have : ∀ (B x : Nat), B ^ 15 * x =
        B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * (B * x)))))))))))))) :=
      fun _ _ => by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [this]
    exact mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul (mul_le_add_mul
      (Nat.le_add_left _ _))))))))))))))
  rw [BitVec.toNat_add, Nat.add_comm sq14.toNat db14.toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hlo hA2))

private theorem sqr_col_bd {o kw rhs M : Nat} (heq : o + 2 ^ 32 * kw = rhs)
    (hrhs : rhs < M * 2 ^ 32) : kw < M :=
  Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_comm (2 ^ 32) M]; omega : 2 ^ 32 * kw < 2 ^ 32 * M)

private theorem sqr_w9_bound (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32)
    {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 w1 w2 w3 w4 w5 w6 w7 w8 w9 : Nat}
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
  have s0 := sqr_col_bd h0 (pbd a0 a0)
  have s1 := sqr_col_bd h1 (by have := pbd a0 a1; omega : _ < 3 * 2 ^ 32 * 2 ^ 32)
  have s2 :=
    sqr_col_bd h2 (by have := pbd a1 a1; have := pbd a0 a2; omega : _ < 4 * 2 ^ 32 * 2 ^ 32)
  have s3 :=
    sqr_col_bd h3 (by have := pbd a0 a3; have := pbd a1 a2; omega : _ < 5 * 2 ^ 32 * 2 ^ 32)
  have s4 := sqr_col_bd h4
    (by have := pbd a2 a2; have := pbd a0 a4; have := pbd a1 a3; omega : _ < 6 * 2 ^ 32 * 2 ^ 32)
  have s5 := sqr_col_bd h5
    (by have := pbd a0 a5; have := pbd a1 a4; have := pbd a2 a3; omega : _ < 7 * 2 ^ 32 * 2 ^ 32)
  have s6 := sqr_col_bd h6
    (by have := pbd a3 a3; have := pbd a0 a6; have := pbd a1 a5; have :=
      pbd a2 a4; omega : _ < 8 * 2 ^ 32 * 2 ^ 32)
  have s7 := sqr_col_bd h7
    (by have := pbd a0 a7; have := pbd a1 a6; have := pbd a2 a5; have :=
      pbd a3 a4; omega : _ < 9 * 2 ^ 32 * 2 ^ 32)
  have s8 := sqr_col_bd h8
    (by have := pbd a4 a4; have := pbd a1 a7; have := pbd a2 a6; have :=
      pbd a3 a5; omega : _ < 8 * 2 ^ 32 * 2 ^ 32)
  have s9 := sqr_col_bd h9
    (by have := pbd a2 a7; have := pbd a3 a6; have := pbd a4 a5; omega : _ < 7 * 2 ^ 32 * 2 ^ 32)
  omega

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
  refine ⟨(imemAgree_wr v0).trans
    (imemAgree_wr v1), ?_⟩
  simp only [readWords, bv32_add_assoc_const, show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl]
  rw [show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
    show (44#32 : BitVec 32) = BitVec.ofNat 32 44 from rfl,
    WordMem.readWord_writeWord_ne _ (fun h => by have := congrArg BitVec.toNat h; omega),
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
        sp'.toNat / 4 + off / 4 + k / 4 := fun k hk _ => by
    have hadd := addr_add_toNat (a := sp') (k := off + k) (by omega)
    rw [addr_wordIdx_toNat (by omega), hadd]
    omega
  have hne : ∀ {k1 k2 : Nat}, k1 < 20 → k2 < 20 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (sp' + BitVec.ofNat 32 (off + k2)).extractLsb' 2 10 ≠
        (sp' + BitVec.ofNat 32 (off + k1)).extractLsb' 2 10 := fun hk1 hk2 ha1 ha2 hneq heq => by
    have := congrArg BitVec.toNat heq
    rw [hidx _ hk2 ha2, hidx _ hk1 ha1] at this
    omega
  have hwr : ∀ (im : Imem) (k : Nat) (v : BitVec 32), k < 20 → k % 4 = 0 →
      imemAgreeOutside im (im.writeWord ((sp' + BitVec.ofNat 32 (off + k)).extractLsb' 2 10) v)
        (sp'.toNat / 4 + off / 4) (sp'.toNat / 4 + off / 4 + 5) := fun im k v hk ha =>
    imemAgreeOutside_writeWord (by rw [hidx k hk ha]; omega) (by rw [hidx k hk ha]; omega) v
  have h0w := hwr im0 0 v0 (by decide) rfl
  simp only [Nat.add_zero] at h0w
  refine ⟨(((h0w.trans (hwr _ 4 v1 (by decide) rfl)).trans (hwr _ 8 v2 (by decide) rfl)).trans
    (hwr _ 12 v3 (by decide) rfl)).trans (hwr _ 16 v4 (by decide) rfl), ?_⟩
  have hstep : ∀ k : Nat, sp' + BitVec.ofNat 32 k + 4#32 = sp' + BitVec.ofNat 32 (k + 4) :=
    fun k => by
      rw [bv32_add_assoc_const]
      exact congrArg (sp' + ·) (by grind)
  have hne0 : ∀ {k : Nat}, k < 20 → k % 4 = 0 → k ≠ 0 →
      (sp' + BitVec.ofNat 32 (off + k)).extractLsb' 2 10 ≠
        (sp' + BitVec.ofNat 32 off).extractLsb' 2 10 := fun hk ha hneq => by
    simpa only [Nat.add_zero] using hne (by decide) hk rfl ha hneq.symm
  simp only [readWords, hstep, Nat.add_assoc, List.cons.injEq, and_true,
    WordMem.readWord_writeWord_same]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat rw [WordMem.readWord_writeWord_ne _ (hne0 (by decide) rfl (by decide))]
    exact WordMem.readWord_writeWord_same _ _ _
  · repeat rw [WordMem.readWord_writeWord_ne _ (hne (by decide) (by decide) rfl rfl (by decide))]
    exact WordMem.readWord_writeWord_same _ _ _
  · repeat rw [WordMem.readWord_writeWord_ne _ (hne (by decide) (by decide) rfl rfl (by decide))]
    exact WordMem.readWord_writeWord_same _ _ _
  · rw [WordMem.readWord_writeWord_ne _ (hne (by decide) (by decide) rfl rfl (by decide)),
      WordMem.readWord_writeWord_same]

/-! ## Prologue & 3-Stage Column Proofs (`Cols 0..4`, `Cols 5..9`, `Cols 10..15`) -/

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
    let sh' : BioSharedState :=
      ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe,
        ⟨im0.writeWord (sp'.extractLsb' 2 10) o0, im1, im2, im3⟩, emem, flt, irq⟩
    BioExecPCs
      ([412#32, 414#32, 416#32, 418#32, 420#32, 422#32, 424#32, 426#32] ++
       [428#32, 432#32, 436#32, 440#32, 442#32, 444#32, 448#32, 452#32, 454#32, 456#32, 460#32])
      ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩,
        gm, em, false, none⟩
      ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      ⟨464#32, ⟨k0w, sp', a4, a5, a0 * a1, Kraken.RISCV.rvMulhu a0 a1, 0#32, a2, a3, 0#32,
        a0, a1, o0, x14, x15⟩, a6, a7, false, none⟩ sh' ∧
    x25519Loaded sh' ∧
    BioNonFifoFrame
      ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ sh' := by
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 :=
    addr_sub_toNat (k := 48) (by decide) (by omega) (by decide)
  have haPre : ∀ off : Nat, off < 32 → off % 4 = 0 → isLocalWordAddr (pa + BitVec.ofNat 32 off) :=
    fun off _ _ => by
      have := addr_add_toNat (a := pa) (k := off) (by omega)
      exact ⟨by omega, by omega⟩
  let shIn : BioSharedState :=
    ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ := bioExecPCs_of_slBlock 8 412 sqrPro1Ops
    ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩, gm, em, false,
      none⟩ shIn sqrPro1_dec hload rfl rfl rfl (by
      sl_dsimp [shIn, sqrPro1Ops]
      simp only [v4_get2, v4_set2, fifoPush_0, i64_4_w32, i64_8_w32, i64_12_w32, i64_20_w32]
      exact ⟨trivial, rfl, rfl, haPre 4 (by decide) rfl, haPre 8 (by decide) rfl,
        haPre 12 (by decide) rfl, haPre 20 (by decide) rfl, trivial, trivial⟩)
  sl_dsimp [shIn, sqrPro1Ops] at hexP1 hldP1 hfrP1
  simp only [v4_get0, v4_get2, v4_set2, fifoPush_0, fifoPush_1, i64_m48_w32, i64_4_w32,
    i64_8_w32, i64_12_w32, i64_20_w32, BitVec.zero_add] at hexP1 hldP1 hfrP1
  rw [show ((412#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    428#32 from rfl] at hexP1
  let shP1 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ := bioExecPCs_of_slBlock 11 428 sqrPro2Ops
    ⟨428#32, ⟨x1, sp', x3, im0.readWord ((pa + 20#32).extractLsb' 2 10), x5, x6, x7,
      im0.readWord ((pa + 8#32).extractLsb' 2 10), im0.readWord ((pa + 12#32).extractLsb' 2 10),
      out, pa, im0.readWord ((pa + 4#32).extractLsb' 2 10),
      im0.readWord ((pa + 20#32).extractLsb' 2 10), x14, x15⟩, gm, em, false, none⟩
    shP1 sqrPro2_dec hldP1 rfl rfl rfl (by
      sl_dsimp [shP1, sqrPro2Ops]
      simp only [i64_0_w32, i64_16_w32, i64_24_w32, i64_28_w32, BitVec.add_zero]
      exact ⟨haPre 16 (by decide) rfl, haPre 24 (by decide) rfl, haPre 28 (by decide) rfl,
        ⟨by omega, haAl⟩, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
        trivial, trivial, trivial, trivial⟩)
  sl_dsimp [shP1, sqrPro2Ops] at hexP2 hldP2 hfrP2
  simp only [v4_get0, v4_set0, i64_0_w32, i64_16_w32, i64_24_w32, i64_28_w32,
    BitVec.add_zero] at hexP2 hldP2 hfrP2
  rw [show ((428#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 +
    4#32 + 4#32) = 464#32 from rfl] at hexP2
  exact ⟨hexP1.trans hexP2, hldP2, hfrP1.trans hfrP2⟩

private theorem sqr_cols_1_to_4
    {f0 f1 f3 gp ev fe im0 im1 im2 im3 emem flt irq f2l}
    {c0 : BioCoreState} {sh0 : BioSharedState}
    {x1 out sp' a0 a1 a2 a3 a4 a5 a6 a7 o0 k0w p01Lo p01Hi x14 x15 : BitVec 32}
    (hexPro : BioExecPCs
      ([412#32, 414#32, 416#32, 418#32, 420#32, 422#32, 424#32, 426#32] ++
       [428#32, 432#32, 436#32, 440#32, 442#32, 444#32, 448#32, 452#32, 454#32, 456#32, 460#32])
      c0 sh0
      ⟨464#32, ⟨k0w, sp', a4, a5, p01Lo, p01Hi, 0#32, a2, a3, 0#32, a0, a1, o0, x14, x15⟩,
        a6, a7, false, none⟩
      ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe,
        ⟨im0.writeWord (sp'.extractLsb' 2 10) o0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hldP2 : x25519Loaded ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe,
      ⟨im0.writeWord (sp'.extractLsb' 2 10) o0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hfrPro : BioNonFifoFrame sh0 ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe,
      ⟨im0.writeWord (sp'.extractLsb' 2 10) o0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : 0x0F10 ≤ sp'.toNat) (hspHi : sp'.toNat + 48 ≤ 0x1000) (hspAl : sp'.toNat % 4 = 0)
    (h0Eq : o0.toNat + 2 ^ 32 * k0w.toNat = a0.toNat * a0.toNat)
    (hp01Eq : p01Lo.toNat + 2 ^ 32 * p01Hi.toNat = a0.toNat * a1.toNat) :
    ∃ x13' x14' x15' im' sqC dbl t0 t1 t2 o0' o1 o2 o3 o4 k0 k1 k2 k3 w1 w2 w3,
      let sh' : BioSharedState :=
        ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols0to4PCs c0 sh0
        ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh0 sh' ∧
      dbl.toNat ≤ 1 ∧ t2.toNat ≤ 3 ∧
      imemAgreeOutside im0 im' (sp'.toNat / 4) (sp'.toNat / 4 + 5) ∧
      readWords im' sp' 5 = [o0', o1, o2, o3, o4] ∧
      o0'.toNat + 2 ^ 32 * k0 = a0.toNat * a0.toNat ∧
      o1.toNat + 2 ^ 32 * (k1 + 2 * w1) = 2 * (a0.toNat * a1.toNat) + k0 ∧
      o2.toNat + 2 ^ 32 * (k2 + 2 * w2) =
        a1.toNat * a1.toNat + 2 * (a0.toNat * a2.toNat) + k1 + 2 * w1 ∧
      o3.toNat + 2 ^ 32 * (k3 + 2 * w3) =
        2 * (a0.toNat * a3.toNat + a1.toNat * a2.toNat) + k2 + 2 * w2 ∧
      o4.toNat + 2 ^ 32 * ((dbl.toNat + sqC.toNat) + 2 * (t1.toNat + 2 ^ 32 * t2.toNat)) =
        a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) + k3 + 2 * w3 := by
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 → isStackAddr (sp' + BitVec.ofNat 32 off) :=
    fun off _ _ => by
      have := addr_add_toNat (a := sp') (k := off) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  obtain ⟨_, _, _, o1, sq1, db1, _, _, _, hex, hld1f, hfr1f, hu0_1, hu1_1, hdb1, hsq1,
    har1f⟩ := finOdd_step 0 hexPro c1f_dec hldP2 (hspPre 4 (by decide) rfl) (by decide)
  obtain ⟨_, _, _, _, _, r2_2m, hex, _, har2m⟩ := sqr_cmac_noc2_exec 1 hex c2m_dec hld1f
    (vx := a0) (vy := a2) (by rw [hu0_1, hu1_1]; exact sqr_noc2_bd0 a0 a2 p01Hi)
  obtain ⟨_, _, _, o2, sq2, db2, _, _, r2_2, hex, hld2f, hfr2f, hu0_2, _, hdb2, har2f⟩ :=
    finEven_step 1 hex c2f_dec hld1f (hspPre 8 (by decide) rfl) hdb1 hsq1 (vai := a1)
  obtain ⟨_, _, _, _, _, _, hex, _, har3a⟩ :=
    sqr_cmac_c1z_exec 2 hex c3m0_dec hld2f (vx := a0) (vy := a3)
  obtain ⟨_, _, _, r0_3b, r1_3b, _, hex, hc2_3b, har3b⟩ :=
    cmac1_step 2 hex c3m1_dec hld2f (vx := a1) (vy := a2)
  obtain ⟨_, _, _, o3, sq3, db3, _, _, _, hex, hld3f, hfr3f, hu0_3, hu1_3, hdb3, hsq3,
    har3f⟩ := finOdd_step 2 hex c3f_dec hld2f (hspPre 12 (by decide) rfl) hdb2
  obtain ⟨_, _, _, _, _, _, hex, hc2_4a, har4a⟩ :=
    cmac1_step 0 hex c4m0_dec hld3f (vx := a0) (vy := a4)
  obtain ⟨_, _, _, _, _, _, hex, _, har4b⟩ :=
    cmac_step 0 hex c4m1_dec hld3f (lt_2_32_of_le2 hc2_4a) (vx := a1) (vy := a3)
  obtain ⟨_, _, _, o4, sq4, db4, r0_4, r1_4, r2_4, hex, hld4f, hfr4f, hu0_4, hu1_4, hdb4,
    har4f⟩ := finEven_step 0 hex c4f_dec hld3f (hspPre 16 (by decide) rfl) hdb3 hsq3 (vai := a2)
  have ⟨hag5, hrw5⟩ := sqr_write5_read im0 sp' 0 (by omega) hspAl rfl o0 o1 o2 o3 o4
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at hag5 hrw5
  rw [show (0 / 4 : Nat) = 0 from rfl, Nat.add_zero] at hag5
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at har1f
  rw [hu0_1, hu1_1, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at har2m
  rw [hu0_2] at har3a
  rw [hu0_3, hu1_3] at har4a
  have h4fin : o4.toNat + 2 ^ 32 *
    (db4.toNat + sq4.toNat + 2 * (r1_4.toNat + 2 ^ 32 * r2_4.toNat)) =
      a2.toNat * a2.toNat + 2 * (a0.toNat * a4.toNat + a1.toNat * a3.toNat) +
        (db3.toNat + sq3.toNat) + 2 * (r0_3b.toNat + 2 ^ 32 * r1_3b.toNat) := by
    rw [hu0_4, hu1_4]
    exact sqr_col_fin (by rw [← Nat.add_assoc]; exact har4f) (sqr_mac2 har4a har4b)
  rw [show ((((((((([412#32, 414#32, 416#32, 418#32, 420#32, 422#32, 424#32, 426#32] ++
      [428#32, 432#32, 436#32, 440#32, 442#32, 444#32, 448#32, 452#32, 454#32, 456#32, 460#32]) ++
      sqrFinOddPCs 464) ++ sqrCmacNoC2PCs 484) ++ sqrFinEvenPCs 504) ++ sqrCmacC1zPCs 544) ++
      sqrCmacFirstPCs 564) ++ sqrFinOddPCs 596) ++ sqrCmacFirstPCs 616) ++ sqrCmacPCs 648) ++
      sqrFinEvenPCs 680 = sqrCols0to4PCs from rfl] at hex
  exact ⟨_, _, _, _, sq4, db4, r0_4, r1_4, r2_4, o0, o1, o2, o3, o4,
    k0w.toNat, db1.toNat + sq1.toNat, db2.toNat + sq2.toNat, db3.toNat + sq3.toNat,
    p01Hi.toNat, r2_2m.toNat, r0_3b.toNat + 2 ^ 32 * r1_3b.toNat,
    hex, hld4f, ((((hfrPro.trans hfr1f.2).trans hfr2f.2).trans hfr3f.2).trans hfr4f.2),
    hdb4, by
      rw [hu1_4]
      exact sqr_c4_t2_le_3 a0 a4 a1 a3 har4a har4b r0_3b.isLt hc2_3b,
    hag5, hrw5, h0Eq,
    sqr_col1_fin har1f hp01Eq,
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har2f) har2m,
    sqr_col3_fin (by rw [← Nat.add_assoc]; exact har3f) har3a har3b,
    h4fin⟩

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
    ∃ x13' x14' x15' im' sqC dbl t0 t1 t2 o0 o1 o2 o3 o4 k0 k1 k2 k3 w1 w2 w3,
      let sh' : BioSharedState :=
        ⟨⟨f0, f1, ⟨[out, x1], f2l⟩, f3⟩, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols0to4PCs
        ⟨0x019c#32, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, out, pa, x12, x13, x14, x15⟩,
          gm, em, false, none⟩
        ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ sh' ∧
      x25519Loaded sh' ∧
      BioNonFifoFrame ⟨⟨f0, f1, ⟨[], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt,
        irq⟩ sh' ∧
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
  intro sp' a0 a1 a2 a3 a4 a5 a6 a7
  have hsp'To : sp'.toNat = sp.toNat - 48 :=
    addr_sub_toNat (k := 48) (by decide) (by omega) (by decide)
  obtain ⟨hexPro, hldP2, hfrPro⟩ := sqr_pro_exec (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5)
    (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (out := out) (x12 := x12) (x13 := x13)
    (x14 := x14) (x15 := x15) (gm := gm) (em := em) hload hspLo hspHi hspAl haHi haAl
  exact sqr_cols_1_to_4 hexPro hldP2 hfrPro (by omega) (by omega) (by omega)
    (bv32_mul_mulhu_eq a0 a0) (bv32_mul_mulhu_eq a0 a1)

private theorem sqr_cols_5_to_9
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp' a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : 0x0F10 ≤ sp'.toNat) (hspHi : sp'.toNat + 48 ≤ 0x1000) (hspAl : sp'.toNat % 4 = 0)
    (hdbl : dbl.toNat ≤ 1) :
    ∃ x13' x14' x15' im' sqC' dbl' u0 u1 u2 o5 o6 o7 o8 o9 k5 k6 k7 k8 w5 w6 w7 w8,
      let sh' : BioSharedState := ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩
      BioExecPCs sqrCols5to9PCs
        ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
          a6, a7, false, none⟩ ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨1372#32, ⟨sqC', sp', a4, a5, u0, u1, u2, a2, a3, dbl', a0, a1, x13', x14', x15'⟩,
          a6, a7, false, none⟩ sh' ∧
      x25519Loaded sh' ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ sh' ∧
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
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 → isStackAddr (sp' + BitVec.ofNat 32 off) :=
    fun off _ _ => by
      have := addr_add_toNat (a := sp') (k := off) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  have hex : BioExecPCs []
      ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      ⟨720#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ := .nil _ _
  -- Col 5
  obtain ⟨_, _, _, _, _, _, hex, hc2_5a, har5a⟩ :=
    cmac1_step 1 hex c5m0_dec hload (vx := a0) (vy := a5)
  obtain ⟨_, _, _, _, _, _, hex, hc2_5b, har5b⟩ :=
    cmac_step 1 hex c5m1_dec hload (lt_2_32_of_le2 hc2_5a) (vx := a1) (vy := a4)
  obtain ⟨_, _, _, r0_5c, _, r2_5c, hex, _, har5c⟩ :=
    cmac_step 1 hex c5m2_dec hload (lt_2_32_of_le4 hc2_5a hc2_5b) (vx := a2) (vy := a3)
  obtain ⟨_, _, _, o5, sq5, db5, _, _, _, hex, hld5f, hfr5f, hu0_5, hu1_5, hdb5, hsq5, har5f⟩ :=
    finOdd_step 1 hex c5f_dec hload (hspPre 20 (by decide) rfl) hdbl
  -- Col 6
  obtain ⟨_, _, _, _, _, _, hex, hc2_6a, har6a⟩ :=
    cmac1_step 2 hex c6m0_dec hld5f (vx := a0) (vy := a6)
  obtain ⟨_, _, _, _, _, _, hex, hc2_6b, har6b⟩ :=
    cmac_step 2 hex c6m1_dec hld5f (lt_2_32_of_le2 hc2_6a) (vx := a1) (vy := a5)
  obtain ⟨_, _, _, r0_6c, r1_6c, _, hex, _, har6c⟩ :=
    cmac_step 2 hex c6m2_dec hld5f (lt_2_32_of_le4 hc2_6a hc2_6b) (vx := a2) (vy := a4)
  obtain ⟨_, _, _, o6, sq6, db6, _, _, _, hex, hld6f, hfr6f, hu0_6, hu1_6, hdb6, har6f⟩ :=
    finEven_step 2 hex c6f_dec hld5f (hspPre 24 (by decide) rfl) hdb5 hsq5 (vai := a3)
  -- Col 7
  obtain ⟨_, _, _, _, _, _, hex, hc2_7a, har7a⟩ :=
    cmac1_step 0 hex c7m0_dec hld6f (vx := a0) (vy := a7)
  obtain ⟨_, _, _, _, _, _, hex, hc2_7b, har7b⟩ :=
    cmac_step 0 hex c7m1_dec hld6f (lt_2_32_of_le2 hc2_7a) (vx := a1) (vy := a6)
  obtain ⟨_, _, _, _, _, _, hex, hc2_7c, har7c⟩ :=
    cmac_step 0 hex c7m2_dec hld6f (lt_2_32_of_le4 hc2_7a hc2_7b) (vx := a2) (vy := a5)
  obtain ⟨_, _, _, _, r1_7d, r2_7d, hex, _, har7d⟩ :=
    cmac_step 0 hex c7m3_dec hld6f (lt_2_32_of_le6 hc2_7a hc2_7b hc2_7c) (vx := a3) (vy := a4)
  obtain ⟨_, _, _, o7, sq7, db7, _, _, _, hex, hld7f, hfr7f, hu0_7, hu1_7, hdb7, hsq7, har7f⟩ :=
    finOdd_step 0 hex c7f_dec hld6f (hspPre 28 (by decide) rfl) hdb6
  -- Col 8
  obtain ⟨_, _, _, _, _, _, hex, hc2_8a, har8a⟩ :=
    cmac1_step 1 hex c8m0_dec hld7f (vx := a1) (vy := a7)
  obtain ⟨_, _, _, _, _, _, hex, hc2_8b, har8b⟩ :=
    cmac_step 1 hex c8m1_dec hld7f (lt_2_32_of_le2 hc2_8a) (vx := a2) (vy := a6)
  obtain ⟨_, _, _, r0_8c, _, r2_8c, hex, _, har8c⟩ :=
    cmac_step 1 hex c8m2_dec hld7f (lt_2_32_of_le4 hc2_8a hc2_8b) (vx := a3) (vy := a5)
  obtain ⟨_, _, _, o8, sq8, db8, _, _, _, hex, hld8f, hfr8f, hu0_8, hu1_8, hdb8, har8f⟩ :=
    finEven_step 1 hex c8f_dec hld7f (hspPre 32 (by decide) rfl) hdb7 hsq7 (vai := a4)
  -- Col 9
  obtain ⟨_, _, _, _, _, _, hex, hc2_9a, har9a⟩ :=
    cmac1_step 2 hex c9m0_dec hld8f (vx := a2) (vy := a7)
  obtain ⟨_, _, _, _, _, _, hex, hc2_9b, har9b⟩ :=
    cmac_step 2 hex c9m1_dec hld8f (lt_2_32_of_le2 hc2_9a) (vx := a3) (vy := a6)
  obtain ⟨_, _, _, _, _, _, hex, _, har9c⟩ :=
    cmac_step 2 hex c9m2_dec hld8f (lt_2_32_of_le4 hc2_9a hc2_9b) (vx := a4) (vy := a5)
  obtain ⟨_, _, _, o9, sq9, db9, r0_9, r1_9, r2_9, hex, hld9f, hfr9f, hu0_9, hu1_9, hdb9, hsq9,
    har9f⟩ := finOdd_step 2 hex c9f_dec hld8f (hspPre 36 (by decide) rfl) hdb8
  rw [hu0_5, hu1_5] at har6a
  rw [hu0_6, hu1_6] at har7a
  rw [hu0_7, hu1_7] at har8a
  rw [hu0_8, hu1_8] at har9a
  have ⟨hag5, hrw5⟩ := sqr_write5_read im0 sp' 20 (by omega) hspAl rfl o5 o6 o7 o8 o9
  have h9fin : o9.toNat + 2 ^ 32 *
    (db9.toNat + sq9.toNat + 2 * (r0_9.toNat + 2 ^ 32 * r1_9.toNat)) =
      2 * (a2.toNat * a7.toNat + a3.toNat * a6.toNat + a4.toNat * a5.toNat) +
        (db8.toNat + sq8.toNat) + 2 * (r2_8c.toNat + 2 ^ 32 * r0_8c.toNat) := by
    rw [hu0_9, hu1_9]
    exact sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har9f) (sqr_mac3 har9a har9b har9c)
  rw [show (((((((((((((((((((([] ++ sqrCmacFirstPCs 720) ++ sqrCmacPCs 752) ++ sqrCmacPCs 784) ++
      sqrFinOddPCs 816) ++ sqrCmacFirstPCs 836) ++ sqrCmacPCs 868) ++ sqrCmacPCs 900) ++
      sqrFinEvenPCs 932) ++ sqrCmacFirstPCs 972) ++ sqrCmacPCs 1004) ++ sqrCmacPCs 1036) ++
      sqrCmacPCs 1068) ++ sqrFinOddPCs 1100) ++ sqrCmacFirstPCs 1120) ++ sqrCmacPCs 1152) ++
      sqrCmacPCs 1184) ++ sqrFinEvenPCs 1216) ++ sqrCmacFirstPCs 1256) ++ sqrCmacPCs 1288) ++
      sqrCmacPCs 1320) ++ sqrFinOddPCs 1352 = sqrCols5to9PCs from rfl] at hex
  exact ⟨_, _, _, _, sq9, db9, r0_9, r1_9, r2_9, o5, o6, o7, o8, o9,
    db5.toNat + sq5.toNat, db6.toNat + sq6.toNat, db7.toNat + sq7.toNat, db8.toNat + sq8.toNat,
    r2_5c.toNat + 2 ^ 32 * r0_5c.toNat, r0_6c.toNat + 2 ^ 32 * r1_6c.toNat,
    r1_7d.toNat + 2 ^ 32 * r2_7d.toNat, r2_8c.toNat + 2 ^ 32 * r0_8c.toNat,
    hex, hld9f, (((hfr5f.trans hfr6f).trans hfr7f).trans hfr8f).trans hfr9f, hdb9, hsq9, hag5, hrw5,
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har5f) (sqr_mac3 har5a har5b har5c),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har6f) (sqr_mac3 har6a har6b har6c),
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har7f) (sqr_mac4 har7a har7b har7c har7d),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har8f) (sqr_mac3 har8a har8b har8c), h9fin⟩

private theorem sqr_col12_fin_exec {sh : BioSharedState}
    {sq11 sp' a4 a5 r0 r1 r2 a2 a3 db11 a0 a1 y13 y14 y15 a6 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db11.toNat ≤ 1) (hsq : sq11.toNat ≤ 1) :
    ∃ y7' y13' y14' y15' t12 sq12 db12,
      BioExecPCs (sqrFinEvenPCs 1580)
        ⟨1580#32, ⟨sq11, sp', a4, a5, r0, r1, r2, a2, a3, db11, a0, a1, y13, y14, y15⟩,
          a6, a7, false, none⟩ sh
        ⟨1620#32, ⟨sq12, sp', t12, a5, r0, r1, y7', a2, a3, db12, a0, a1, y13', y14', y15'⟩,
          a6, a7, false, none⟩ sh ∧
      db12.toNat ≤ 1 ∧
      t12.toNat + 2 ^ 32 * (db12.toNat + sq12.toNat) =
        a6.toNat * a6.toNat + 2 * r2.toNat + db11.toNat + sq11.toNat := by
  let cIn : BioCoreState :=
    ⟨1580#32, ⟨sq11, sp', a4, a5, r0, r1, r2, a2, a3, db11, a0, a1, y13, y14, y15⟩,
      a6, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ := bioExecPCs_of_slBlock 13 1580 sqrCol12FinOps cIn sh c12f_dec
    hload rfl rfl rfl (by repeat constructor)
  sl_dsimp [cIn, sqrCol12FinOps] at hex
  simp only [i64_1_nat, i64_31_nat, BitVec.zero_add] at hex
  rw [show ((1580#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32 + 4#32 + 4#32 + 4#32) = 1620#32 from rfl] at hex
  have har := sqr_fin_even_arith a6 r2 db11 sq11 hdb hsq
  exact ⟨_, _, _, _, _, _, _, hex, har.1, har.2⟩

private theorem sqr_col13_fin_exec {sh : BioSharedState}
    {sq12 sp' t12 a5 r0 r1 r2 a2 a3 db12 a0 a1 y13 y14 y15 a6 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db12.toNat ≤ 1) :
    ∃ y13' t13 sq13 db13,
      BioExecPCs (sqrFinOddPCs 1640)
        ⟨1640#32, ⟨sq12, sp', t12, a5, r0, r1, r2, a2, a3, db12, a0, a1, y13, y14, y15⟩,
          a6, a7, false, none⟩ sh
        ⟨1660#32, ⟨sq13, sp', t12, a5, t13, r1, r2, a2, a3, db13, a0, a1, y13', y14, y15⟩,
          t13, a7, false, none⟩ sh ∧
      db13.toNat ≤ 1 ∧ sq13.toNat ≤ 1 ∧
      t13.toNat + 2 ^ 32 * (db13.toNat + sq13.toNat) = 2 * r0.toNat + db12.toNat + sq12.toNat := by
  let cIn : BioCoreState :=
    ⟨1640#32, ⟨sq12, sp', t12, a5, r0, r1, r2, a2, a3, db12, a0, a1, y13, y14, y15⟩,
      a6, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ := bioExecPCs_of_slBlock 7 1640 sqrCol13FinOps cIn sh c13f_dec
    hload rfl rfl rfl (by repeat constructor)
  sl_dsimp [cIn, sqrCol13FinOps] at hex
  simp only [i64_0_w32, i64_1_nat, i64_31_nat, BitVec.add_zero, BitVec.zero_add] at hex
  rw [show ((1640#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32) = 1660#32
    from rfl] at hex
  have har := sqr_fin_odd_arith r0 db12 sq12 hdb
  exact ⟨_, _, _, _, hex, har.1, har.2.1, har.2.2⟩

private theorem sqr_col14_fin_exec {sh : BioSharedState}
    {sq13 sp' t12 a5 t13 r1 r2 a2 a3 db13 a0 a1 y13 y14 y15 a7 : BitVec 32}
    (hload : x25519Loaded sh) (hdb : db13.toNat ≤ 1) (hsq : sq13.toNat ≤ 1) :
    ∃ y6' y13' y14' y15' t14 sq14 db14,
      BioExecPCs (sqrFinEvenPCs 1660)
        ⟨1660#32, ⟨sq13, sp', t12, a5, t13, r1, r2, a2, a3, db13, a0, a1, y13, y14, y15⟩,
          t13, a7, false, none⟩ sh
        ⟨1700#32, ⟨sq14, sp', t12, a5, t13, y6', r2, t14, a3, db14, a0, a1, y13', y14', y15'⟩,
          t13, a7, false, none⟩ sh ∧
      db14.toNat ≤ 1 ∧
      t14.toNat + 2 ^ 32 * (db14.toNat + sq14.toNat) =
        a7.toNat * a7.toNat + 2 * r1.toNat + db13.toNat + sq13.toNat := by
  let cIn : BioCoreState :=
    ⟨1660#32, ⟨sq13, sp', t12, a5, t13, r1, r2, a2, a3, db13, a0, a1, y13, y14, y15⟩,
      t13, a7, false, none⟩
  obtain ⟨hex, _, _, _, _⟩ := bioExecPCs_of_slBlock 13 1660 sqrCol14FinOps cIn sh c14f_dec
    hload rfl rfl rfl (by repeat constructor)
  sl_dsimp [cIn, sqrCol14FinOps] at hex
  simp only [i64_1_nat, i64_31_nat, BitVec.zero_add] at hex
  rw [show ((1660#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 +
    2#32 + 2#32 + 4#32 + 4#32 + 4#32) = 1700#32 from rfl] at hex
  have har := sqr_fin_even_arith a7 r1 db13 sq13 hdb hsq
  exact ⟨_, _, _, _, _, _, _, hex, har.1, har.2⟩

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
  have hspPre : ∀ off : Nat, off < 48 → off % 4 = 0 → isStackAddr (sp' + BitVec.ofNat 32 off) :=
    fun off _ _ => by
      have := addr_add_toNat (a := sp') (k := off) (by omega)
      exact ⟨by omega, by omega, by omega⟩
  have hex : BioExecPCs []
      ⟨1372#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
      ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
      ⟨1372#32, ⟨sqC, sp', a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
      ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩ := .nil _ _
  -- Col 10
  obtain ⟨_, _, _, _, _, _, hex, hc2_10a, har10a⟩ :=
    cmac1_step 0 hex c10m0_dec hload (vx := a3) (vy := a7)
  obtain ⟨_, _, _, _, _, _, hex, _, har10b⟩ :=
    cmac_step 0 hex c10m1_dec hload (lt_2_32_of_le2 hc2_10a) (vx := a4) (vy := a6)
  obtain ⟨_, _, _, o10, sq10, db10, _, r1_10, r2_10, hex, hld10f, hfr10f, hu0_10, hu1_10,
    hdb10, har10f⟩ :=
      finEven_step 0 hex c10f_dec hload (hspPre 40 (by decide) rfl) hdbl hsq (vai := a5)
  -- Col 11
  obtain ⟨_, _, _, _, _, _, hex, hc2_11a, har11a⟩ :=
    cmac1_step 1 hex c11m0_dec hld10f (vx := a4) (vy := a7)
  obtain ⟨_, _, _, _, _, _, hex, _, har11b⟩ :=
    cmac_step 1 hex c11m1_dec hld10f (lt_2_32_of_le2 hc2_11a) (vx := a5) (vy := a6)
  obtain ⟨_, _, _, o11, sq11, db11, r0_11, _, r2_11, hex, hld11f, hfr11f, hu0_11, hu1_11,
    hdb11, hsq11, har11f⟩ := finOdd_step 1 hex c11f_dec hld10f (hspPre 44 (by decide) rfl) hdb10
  rw [hu0_10, hu1_10] at har11a
  -- Col 12..14 + epilogue
  obtain ⟨_, _, _, r0_12a, _, _, hex, _, har12a⟩ := sqr_cmac_noc2_exec 2 hex c12m0_dec hld11f
    (vx := a5) (vy := a7)
    (by rw [hu0_11, hu1_11]; exact sqr_w11_lt a3 a7 a4 a6 a5 hw9B har10a har10b har11a har11b)
  obtain ⟨_, _, _, _, t12, sq12, db12, hex12f, hdb12, har12f⟩ :=
    sqr_col12_fin_exec hld11f hdb11 hsq11
  obtain ⟨_, _, _, _, r1_13a, _, hex, _, har13a⟩ :=
    sqr_cmac_c1z_exec 0 (hex.trans hex12f) c13m0_dec hld11f (vx := a6) (vy := a7)
  obtain ⟨_, t13, sq13, db13, hex13f, hdb13, hsq13, har13f⟩ := sqr_col13_fin_exec hld11f hdb12
  obtain ⟨y6', y13', y14', y15', t14, sq14, db14, hex14f, _, har14f⟩ :=
    sqr_col14_fin_exec hld11f hdb13 hsq13
  let im11 := (im0.writeWord ((sp' + BitVec.ofNat 32 40).extractLsb' 2 10) o10).writeWord
    ((sp' + BitVec.ofNat 32 44).extractLsb' 2 10) o11
  let sh11 : BioSharedState :=
    ⟨⟨f0, f1, ⟨[out, ra], f2l⟩, f3⟩, gp, ev, fe, ⟨im11, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ := bioExecPCs_of_slBlock 5 1700 sqrEpiOps
    ⟨1700#32, ⟨sq14, sp', t12, a5, t13, y6', _, t14, a3, db14, a0, a1, y13', y14', y15'⟩,
      t13, a7, false, none⟩ sh11 sqrEpi_dec hld11f rfl rfl rfl (by
      sl_dsimp [sh11, sqrEpiOps]
      simp only [v4_get2, v4_set2, fifoPop_2]
      exact ⟨trivial, trivial, trivial, rfl, rfl, trivial⟩)
  sl_dsimp [sh11, sqrEpiOps] at hexEpi hldEpi hfrEpi
  simp only [v4_set2, BitVec.zero_add] at hexEpi hldEpi hfrEpi
  rw [show ((1700#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x06b0#32 from rfl] at hexEpi
  have ⟨hag11, hrw11⟩ := sqr_write2_read im0 sp' hspHi hspAl o10 o11
  have hexAll := ((hex.trans hex13f).trans hex14f).trans hexEpi
  rw [show ((((((((((([] ++ sqrCmacFirstPCs 1372) ++ sqrCmacPCs 1404) ++ sqrFinEvenPCs 1436) ++
      sqrCmacFirstPCs 1476) ++ sqrCmacPCs 1508) ++ sqrFinOddPCs 1540) ++ sqrCmacNoC2PCs 1560) ++
      sqrFinEvenPCs 1580) ++ sqrCmacC1zPCs 1620) ++ sqrFinOddPCs 1640) ++ sqrFinEvenPCs 1660) ++
      [1700#32, 1704#32, 1706#32, 1708#32, 1710#32] = sqrCols10to15PCs from rfl] at hexAll
  rw [← hu0_10, ← hu1_10] at har10b har11a
  rw [← hu0_11, ← hu1_11] at har11b
  exact ⟨_, im11, o10, o11, t12, t13, t14, sq14, db14,
    db10.toNat + sq10.toNat, db11.toNat + sq11.toNat, db12.toNat + sq12.toNat,
    db13.toNat + sq13.toNat, r1_10.toNat + 2 ^ 32 * r2_10.toNat, r2_11.toNat + 2 ^ 32 * r0_11.toNat,
    r0_12a.toNat, r1_13a.toNat, hexAll,
    hldEpi, (hfr10f.2.trans hfr11f.2).trans hfrEpi,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag11, hrw11,
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har10f) (sqr_mac2 har10a har10b),
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har11f) (sqr_mac2 har11a har11b),
    sqr_col_fin (by rw [← Nat.add_assoc]; exact har12f) har12a,
    sqr_col_fin_odd (by rw [← Nat.add_assoc]; exact har13f) har13a,
    by rw [har14f]
       ac_rfl⟩

/-! ## Public Specification of `fe_sqr` (`0x019c`) -/

@[expose] public section

/-- Machine-code specification of `fe_sqr` (`0x019c`): computes `out ≡ a * a (mod p25519)` for
arbitrary 8-word `< 2^256` input with arbitrary aliasing (`out = pa` supported). -/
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
  dsimp only at hnt hnp hpc hsp ha0 ha1
  simp only [v4_get2] at hf2
  subst tr pw pc0 x2 x10 x11 f2e
  let sp' := sp + 0xffffffd0#32
  have hsp'To : sp'.toNat = sp.toNat - 48 :=
    addr_sub_toNat (k := 48) (by decide) (by omega) (by decide)
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  let a0 := im0.readWord (pa.extractLsb' 2 10)
  let a1 := im0.readWord ((pa + 4#32).extractLsb' 2 10)
  let a2 := im0.readWord ((pa + 8#32).extractLsb' 2 10)
  let a3 := im0.readWord ((pa + 12#32).extractLsb' 2 10)
  let a4 := im0.readWord ((pa + 16#32).extractLsb' 2 10)
  let a5 := im0.readWord ((pa + 20#32).extractLsb' 2 10)
  let a6 := im0.readWord ((pa + 24#32).extractLsb' 2 10)
  let a7 := im0.readWord ((pa + 28#32).extractLsb' 2 10)
  obtain ⟨_, _, _, imA, sq4, db4, t0_4, t1_4, t2_4, o0, o1, o2, o3, o4, k0, k1, k2, k3, w1, w2, w3,
    hexA, hldA, hfrA, hdb4, _, hagA, hrwA, h0, h1, h2, h3, h4⟩ :=
    sqr_cols_0_to_4 hload hspLo hspHi hspAl haLo haHi haAl
  obtain ⟨_, _, _, imB, sq9, db9, t0_9, t1_9, t2_9, o5, o6, o7, o8, o9, k5, k6, k7, k8, w5, w6, w7,
    w8, hexB, hldB, hfrB, hdb9, hsq9, hagB, hrwB, h5, h6, h7, h8, h9⟩ :=
    sqr_cols_5_to_9 hldA (by omega) (by omega) hsp'Al hdb4
  have hw9B := sqr_w9_bound a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨c15, imC, o10, o11, t12, t13, t14, sq14, db14, k10, k11, k12, k13, w10, w11, w12, w13,
    hexC, hldC, hfrC, hntC, hnpC, hpcC, hx1C, hx2C, hx3C, hx5C, hx6C, hx10C, hemC,
    hagC, hrwC, h10, h11, h12, h13, h14⟩ :=
    sqr_cols_10_to_15 (out := out) (ra := x1) hldB (by omega) (by omega) hsp'Al hdb9 hsq9 hw9B
  have hjal := bioExecPCs_jal0 0x06b0 .x0 1536 2 0x06b2#32 0x0cb0#32 hldC hntC hnpC hpcC
  dsimp only [setSReg] at hjal
  obtain ⟨cF, shF, hexR, hldF, hfrR, hntF, hnpF, hpcF, hx1F, hspF, _, _, hagR, hModR⟩ :=
    reduce512_spec (c := { c15 with pc := 0x0cb0#32 }) (sp := sp') (out := out)
      hldC hntC hnpC rfl hx2C hx10C (by omega) (by omega) hsp'Al (by omega) hoHi hoAl
      (Or.inl (by omega))
  simp only [v4_get0] at hpcF hx1F hspF hagR hModR
  rw [hx1C] at hpcF hx1F
  rw [hx3C, hemC, hx6C, hx5C] at hModR
  have hexAll := (((hexA.trans hexB).trans hexC).trans hjal).trans hexR
  rw [show (((sqrCols0to4PCs ++ sqrCols5to9PCs) ++ sqrCols10to15PCs) ++ [0x06b0#32]) ++
    reduce512PCs = feSqrPCs from rfl] at hexAll
  have hagPre : imemAgreeOutside im0 imC (sp'.toNat / 4) (sp'.toNat / 4 + 12) := by
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hw9B
    change imemAgreeOutside im0 imA (sp'.toNat / 4) (sp'.toNat / 4 + 5) at hagA
    exact (hagA.widen.trans hagB.widen).trans
      hagC.widen
  have hfifoEq : shF.fifos = ⟨f0, f1, ⟨[], x1⟩, f3⟩ := hfrR.1
  refine ⟨cF, shF, hexAll, hldF, ((hfrA.trans hfrB.2).trans hfrC).trans hfrR.2,
    (by rw [hfifoEq]; rfl), (by rw [hfifoEq]; rfl),
    (by rw [hfifoEq]; rfl), (by rw [hfifoEq]; rfl),
    hntF, hnpF, hpcF, hx1F, by rw [hspF, bv32_m48_p48],
    fun idx hspOut houtOut => by
      clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hw9B
      simp only [v4_get0]
      rw [hagR idx (by omega), hagPre idx (by omega)],
    ?_⟩
  have hrw12 : readWords imC sp' 12 = [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] := by
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hw9B
    have h05 : readWords imC sp' 5 = [o0, o1, o2, o3, o4] := by
      rw [readWords_eq_agree hagC,
          readWords_eq_agree hagB, hrwA]
    have h55 : readWords imC (sp' + 20#32) 5 = [o5, o6, o7, o8, o9] := by
      have := addr_add_toNat (a := sp') (k := 20) (by omega)
      rw [readWords_eq_agree hagC, hrwB]
    rw [show (12 : Nat) = 5 + 7 from rfl, readWords_append imC sp' 5 7 (by omega),
      show (7 : Nat) = 5 + 2 from rfl, readWords_append imC (sp' + 20#32) 5 2
        (by rw [addr_add_toNat (by omega)]; omega),
      show sp' + 20#32 + BitVec.ofNat 32 (4 * 5) = sp' + 40#32 by grind, h05, h55, hrwC]
    rfl
  rw [hModR, hrw12]
  simp only [v4_get0]
  rw [show readWords im0 pa 8 = [a0, a1, a2, a3, a4, a5, a6, a7] by
    simp only [readWords, bv32_add_assoc_const]; rfl]
  have hrec := sqr_comba_recombine
    a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat
    o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
    o8.toNat o9.toNat o10.toNat o11.toNat t12.toNat t13.toNat t14.toNat (db14.toNat + sq14.toNat)
    k0 k1 k2 k3 (db4.toNat + sq4.toNat) k5 k6 k7 k8 (db9.toNat + sq9.toNat) k10 k11 k12 k13
    w1 w2 w3 (t1_4.toNat + 2 ^ 32 * t2_4.toNat) w5 w6 w7 w8 (t0_9.toNat + 2 ^ 32 * t1_9.toNat)
    w10 w11 w12 w13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have ht15Eq :=
    sqr_t15_no_wrap a0.isLt a1.isLt a2.isLt a3.isLt a4.isLt a5.isLt a6.isLt a7.isLt hrec
  simp only [List.cons_append, List.nil_append, limbs32Val, Nat.mul_zero, Nat.add_zero]
  rw [ht15Eq, hrec]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
