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
`CMAC_NOC2`, `CMAC_C1Z`, `FIN_ODD`, `FIN_EVEN`) of `fe_sqr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency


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

@[expose] public section

def sqrRot3Regs : Fin 3 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7)
  | ⟨1, _⟩ => (.x6, .x7, .x5)
  | ⟨2, _⟩ => (.x7, .x5, .x6)

def sqrRot3Vals (t0 t1 t2 : BitVec 32) : Fin 3 → BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (t0, t1, t2)
  | ⟨1, _⟩ => (t1, t2, t0)
  | ⟨2, _⟩ => (t2, t0, t1)

noncomputable def sqrCmacOps (pc : Nat) (rx ry c0 c1 c2 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
   (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)]

noncomputable def sqrCmacFirstOps (pc : Nat) (rx ry c0 c1 c2 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
   (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
   (pc + 28, .bin .add c2 .x13 .x14, 4)]

noncomputable def sqrCmacNoC2Ops (pc : Nat) (rx ry c0 c1 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu .x14 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
   (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)]

noncomputable def sqrCmacC1zOps (pc : Nat) (rx ry c0 c1 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .bin .mul .x13 rx ry, 4), (pc + 4, .bin .mulhu c1 rx ry, 4),
   (pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
   (pc + 16, .bin .add c1 c1 .x15, 4)]

noncomputable def sqrFinOddOps (pc off : Nat) (c0 : Kraken.RISCV.Reg) : List (Nat × MiniOp × Nat) :=
  [(pc, .imm .srli .x13 c0 31, 4), (pc + 4, .imm .slli c0 c0 1, 2),
   (pc + 6, .bin .add c0 c0 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
   (pc + 10, .bin .add c0 c0 .x1, 2), (pc + 12, .bin .sltu .x1 c0 .x1, 4),
   (pc + 16, .sw c0 .x2 (Int64.ofNat off), 4)]

noncomputable def sqrFinEvenOps (pc off : Nat) (ai c0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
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

theorem cmac_step (rot : Fin 3) {pc : Nat} {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32}
    {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ sh)
    (hdec : decodeSLBlock pc 10 =
      some (sqrCmacOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1 (sqrRot3Regs rot).2.2))
    (hload : x25519Loaded sh) (hc2Lt : (sqrRot3Vals t0 t1 t2 rot).2.2.toNat + 2 < 2 ^ 32)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      4#32 = BitVec.ofNat 32 (pc + 32) := by rfl)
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
      BioExecPCs (pcs0 ++ sqrCmacPCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 32), ⟨x1, sp, a4, a5, t0', t1', t2', a2, a3, dbl, a0, a1, x13',
          x14', x15'⟩, a6, a7, false, none⟩ sh ∧
      u2.toNat ≤ c2v.toNat + 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        c0v.toNat + 2 ^ 32 * c1v.toNat + 2 ^ 64 * c2v.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  let c2v := (sqrRot3Vals t0 t1 t2 rot).2.2
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, c1v, c2v, sqrRot3Regs, sqrRot3Vals, sqrCmacOps] at hdec hc2Lt ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 10 pc _ cIn sh hdec hload rfl rfl rfl (by repeat constructor)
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
    have har := sqr_cmac_arith vx vy c0v c1v c2v hc2Lt
    dsimp only [c0v, c1v, c2v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, hprev.trans hex, har.1, har.2⟩

theorem cmac1_step (rot : Fin 3) {pc : Nat} {rx ry : Kraken.RISCV.Reg} {vx vy : BitVec 32}
    {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 sh : BioSharedState}
    {x1 sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ sh)
    (hdec : decodeSLBlock pc 9 =
      some (sqrCmacFirstOps pc rx ry (sqrRot3Regs rot).1 (sqrRot3Regs rot).2.1
        (sqrRot3Regs rot).2.2))
    (hload : x25519Loaded sh)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 32) := by rfl)
    (hrxNe : rx ≠ .x13 := by decide) (hryNe : ry ≠ .x13 := by decide)
    (hrx : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ rx = vx := by rfl)
    (hry : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ry = vy := by rfl) :
    let (c0v, c1v, _) := sqrRot3Vals t0 t1 t2 rot
    ∃ x13' x14' x15' t0' t1' t2',
      let (u0, u1, u2) := sqrRot3Vals t0' t1' t2' rot
      BioExecPCs (pcs0 ++ sqrCmacFirstPCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 32), ⟨x1, sp, a4, a5, t0', t1', t2', a2, a3, dbl, a0, a1, x13',
          x14', x15'⟩, a6, a7, false, none⟩ sh ∧
      u2.toNat ≤ 2 ∧
      u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat =
        c0v.toNat + 2 ^ 32 * c1v.toNat + vx.toNat * vy.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  let c1v := (sqrRot3Vals t0 t1 t2 rot).2.1
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, c1v, sqrRot3Regs, sqrRot3Vals, sqrCmacFirstOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    have hblk := bioExecPCs_of_slBlock 9 pc _ cIn sh hdec hload rfl rfl rfl (by repeat constructor)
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
    have har := sqr_cmac_first_arith vx vy c0v c1v
    dsimp only [c0v, c1v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, hprev.trans hex, har.1, har.2⟩

theorem finOdd_step (rot : Fin 3) {pc off : Nat}
    {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 : BioSharedState}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hdec : decodeSLBlock pc 7 = some (sqrFinOddOps pc off (sqrRot3Regs rot).1))
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspPre : isStackAddr (sp + BitVec.ofNat 32 off)) (hdbl : dbl.toNat ≤ 1)
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off := by rfl)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 20) := by rfl) :
    let (c0v, c1v, c2v) := sqrRot3Vals t0 t1 t2 rot
    ∃ x13' x14' x15' out sqC' dbl' t0' t1' t2',
      let im' := im0.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, _) := sqrRot3Vals t0' t1' t2' ⟨(rot.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (pcs0 ++ sqrFinOddPCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 20), ⟨sqC', sp, a4, a5, t0', t1', t2', a2, a3, dbl', a0, a1, x13',
          x14', x15'⟩, a6, a7, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      u0 = c1v ∧ u1 = c2v ∧ dbl'.toNat ≤ 1 ∧ sqC'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) = 2 * c0v.toNat + dbl.toNat + sqC.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, sqrRot3Regs, sqrRot3Vals, sqrFinOddOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    obtain ⟨hex, hld, hfr, _, _⟩ := bioExecPCs_of_slBlock 7 pc _ cIn shIn hdec hload rfl rfl rfl (by
      sl_dsimp [cIn, shIn]
      rw [hoff]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hspPre, trivial⟩)
    sl_dsimp [cIn, shIn] at hex hld hfr
    simp only [v4_get0, v4_set0, hoff, i64_1_nat, i64_31_nat, BitVec.zero_add] at hex hld hfr
    rw [hpcN] at hex
    have har := sqr_fin_odd_arith c0v dbl sqC hdbl
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, _, _, _, hprev.trans hex, hld, ⟨rfl, hfr⟩, rfl, rfl, har.1, har.2.1,
      har.2.2⟩

theorem finEven_step (rot : Fin 3) {pc off : Nat} {ai : Kraken.RISCV.Reg} {vai : BitVec 32}
    {pcs0 : List (BitVec 32)} {c0 : BioCoreState} {sh0 : BioSharedState}
    {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {sqC sp a4 a5 t0 t1 t2 a2 a3 dbl a0 a1 x13 x14 x15 a6 a7 : BitVec 32}
    (hprev : BioExecPCs pcs0 c0 sh0
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩ ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hdec : decodeSLBlock pc 13 = some (sqrFinEvenOps pc off ai (sqrRot3Regs rot).1))
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspPre : isStackAddr (sp + BitVec.ofNat 32 off)) (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤ 1)
    (hoff : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off := by rfl)
    (hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc + 40) := by rfl)
    (haiNe : ai ≠ .x14 := by decide)
    (hai : getSReg ⟨BitVec.ofNat 32 pc,
      ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩, a6, a7, false,
        none⟩ ai = vai := by rfl) :
    let (c0v, c1v, c2v) := sqrRot3Vals t0 t1 t2 rot
    ∃ x13' x14' x15' out sqC' dbl' t0' t1' t2',
      let im' := im0.writeWord ((sp + BitVec.ofNat 32 off).extractLsb' 2 10) out
      let (u0, u1, _) := sqrRot3Vals t0' t1' t2' ⟨(rot.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      BioExecPCs (pcs0 ++ sqrFinEvenPCs pc) c0 sh0
        ⟨BitVec.ofNat 32 (pc + 40), ⟨sqC', sp, a4, a5, t0', t1', t2', a2, a3, dbl', a0, a1, x13',
          x14', x15'⟩, a6, a7, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      u0 = c1v ∧ u1 = c2v ∧ dbl'.toNat ≤ 1 ∧
      out.toNat + 2 ^ 32 * (dbl'.toNat + sqC'.toNat) =
        vai.toNat * vai.toNat + 2 * c0v.toNat + dbl.toNat + sqC.toNat := by
  let c0v := (sqrRot3Vals t0 t1 t2 rot).1
  rcases rot with ⟨_ | _ | _ | _, hr⟩
  case succ.succ.succ => omega
  all_goals
    dsimp only [c0v, sqrRot3Regs, sqrRot3Vals, sqrFinEvenOps] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, x14, x15⟩,
        a6, a7, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    have hblk := bioExecPCs_of_slBlock 13 pc _ cIn shIn hdec hload rfl rfl rfl (by
      sl_dsimp [cIn, shIn]
      rw [hoff]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        hspPre, trivial, trivial, trivial, trivial⟩)
    have h2 : evalSLBlock [(pc, .bin .mul .x14 ai ai, 4), (pc + 4, .bin .mulhu .x15 ai ai, 4)]
        cIn shIn = (⟨BitVec.ofNat 32 pc + 4#32 + 4#32,
          ⟨sqC, sp, a4, a5, t0, t1, t2, a2, a3, dbl, a0, a1, x13, vai * vai,
            Kraken.RISCV.rvMulhu vai vai⟩, a6, a7, false, none⟩, shIn) := by
      dsimp only [cIn, shIn, evalSLBlock, execMini, evalBinOp]
      rw [getSReg_setPc_ne _ _ _ haiNe, hai]
      rfl
    rw [evalSLBlock_cons2, h2] at hblk
    rcases hblk with ⟨hex, hld, hfr, _, _⟩
    sl_dsimp [shIn] at hex hld hfr
    simp only [v4_get0, v4_set0, hoff, i64_1_nat, i64_31_nat, BitVec.zero_add] at hex hld hfr
    rw [hpcN] at hex
    have har := sqr_fin_even_arith vai c0v dbl sqC hdbl hsq
    dsimp only [c0v, sqrRot3Vals] at har
    exact ⟨_, _, _, _, _, _, _, _, _, hprev.trans hex, hld, ⟨rfl, hfr⟩, rfl, rfl, har.1, har.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
