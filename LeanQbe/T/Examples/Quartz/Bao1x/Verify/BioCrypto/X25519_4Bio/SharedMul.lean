/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Shared 4-Core `fe_mul` Sliding-Window Kernel (`X25519_4Bio.SharedMul`)

Zero-Kraken-TCB verified `CoreIoExec` specifications for `fe_mul` across **all 4 cores**
(`c0 0x00e4`, `c1 0x0218`, `c2 0x01a8`, `c3 0x01a8`), built from ONE shared 8-instruction
`wmacPP_exec` + `p1Step_exec` + `p2Step_exec` + `j0Tail_exec` micro-engine!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord getSReg setSReg isSReg isWritableSReg
   getSReg_setSReg_same getSReg_setSReg_ne bv32_even_and_not1 bv32_add_carry_eq)

/-! ## 1. Pure Helpers & Shared `WMAC_PP` / `P1_STEP_PP` / `P2_STEP_PP` Micro-Engine -/

private theorem bv32_add_ofNat_step'' (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv32WmacPP_zero_prev (a0 bj w0 : BitVec 32) :
    bv32WmacPP a0 bj 0#32 w0 =
      (a0 * bj + w0, bv32Mulhu a0 bj + if (a0 * bj + w0).ult w0 then 1#32 else 0#32) := by
  unfold bv32WmacPP
  have h1 : (0#32 : BitVec 32) + (a0 * bj + w0) = a0 * bj + w0 := BitVec.zero_add _
  have h2 : (a0 * bj + w0).ult (a0 * bj + w0) = false := by simp [BitVec.ult]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

private theorem bv32WmacPP_comm_prev (a0 bj prev w0 : BitVec 32) :
    let pLo := a0 * bj
    let pHi := bv32Mulhu a0 bj
    let s1 := pLo + prev
    let c1 : BitVec 32 := if s1.ult prev then 1#32 else 0#32
    let s2 := s1 + w0
    let c2 : BitVec 32 := if s2.ult w0 then 1#32 else 0#32
    bv32WmacPP a0 bj prev w0 = (s2, pHi + c1 + c2) := by
  dsimp only
  have hm := bv32WmacPP_exact a0 bj prev w0
  rcases h : bv32WmacPP a0 bj prev w0 with ⟨lo, cout⟩
  rw [h] at hm; dsimp only at hm
  have hmul := bv32Mulhu_exact a0 bj
  have h1 := bv32_add_carry_eq (a0 * bj) prev
  have h2 := bv32_add_carry_eq (a0 * bj + prev) w0
  have hb1 : (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat =
      if (a0 * bj + prev).ult prev then 1 else 0 := by split <;> rfl
  have hb2 : (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat =
      if (a0 * bj + prev + w0).ult w0 then 1 else 0 := by split <;> rfl
  have hloEq : lo = a0 * bj + prev + w0 := by
    apply BitVec.eq_of_toNat_eq
    have : lo.toNat % 2 ^ 32 = (a0 * bj + prev + w0).toNat % 2 ^ 32 := by
      have ha : (a0 * bj).toNat = (a0.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
      omega
    have := lo.isLt; have := (a0 * bj + prev + w0).isLt; omega
  have hcoutEq : cout = bv32Mulhu a0 bj +
      (if (a0 * bj + prev).ult prev then 1#32 else 0#32) +
      (if (a0 * bj + prev + w0).ult w0 then 1#32 else 0#32) := by
    apply BitVec.eq_of_toNat_eq
    have hloNat : lo.toNat = (a0 * bj + prev + w0).toNat := congrArg BitVec.toNat hloEq
    have hcoutLt := cout.isLt
    generalize hq1 : (a0 * bj + prev).ult prev = b1 at h1 hb1 ⊢
    generalize hq2 : (a0 * bj + prev + w0).ult w0 = b2 at h2 hb2 ⊢
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 hb1 hb2 ⊢
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat := by omega
      simp only [BitVec.toNat_add, hb1]; omega
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat + 1 := by omega
      simp only [BitVec.toNat_add, hb1, hb2]; omega
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat + 1 := by omega
      simp only [BitVec.toNat_add, hb1, hb2]; omega
    · have hc : cout.toNat = (bv32Mulhu a0 bj).toNat + 2 := by omega
      simp only [BitVec.toNat_add, hb1]; omega
  rw [hloEq, hcoutEq]

private noncomputable def wmacPPOps (pc : Nat) (ai wDst cIn cOut : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x13 ai .x27, 4), (pc + 4, .bin .mulhu cOut ai .x27, 4),
   (pc + 8, .bin .add .x13 .x13 cIn, 2), (pc + 10, .bin .add wDst wDst .x13, 2),
   (pc + 12, .bin .sltu .x15 .x13 cIn, 4), (pc + 16, .bin .sltu .x13 wDst .x13, 4),
   (pc + 20, .bin .add cOut cOut .x15, 2), (pc + 22, .bin .add cOut cOut .x13, 2)]

private def win4Regs : Fin 4 →
    Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | 0 => (.x5, .x6, .x7, .x26)
  | 1 => (.x6, .x7, .x26, .x5)
  | 2 => (.x7, .x26, .x5, .x6)
  | 3 => (.x26, .x5, .x6, .x7)

private noncomputable def p1HeadOps (pc : Nat) (ofs : Int64) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x27 .x12 ofs, 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .add .x13 .x13 w0, 2),
   (pc + 14, .sw .x13 .x11 ofs, 2), (pc + 16, .bin .sltu .x15 .x13 w0, 4),
   (pc + 20, .bin .add .x1 .x1 .x15, 4)]

private noncomputable def p2HeadOps (pc : Nat) (ofs : Int64) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x27 .x12 ofs, 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .lw .x14 .x11 ofs, 2),
   (pc + 14, .bin .add .x13 .x13 .x14, 2), (pc + 16, .bin .sltu .x15 .x13 .x14, 4),
   (pc + 20, .bin .add .x13 .x13 w0, 2), (pc + 22, .sw .x13 .x11 ofs, 2),
   (pc + 24, .bin .sltu .x14 .x13 w0, 4), (pc + 28, .bin .add .x1 .x1 .x15, 2),
   (pc + 30, .bin .add .x1 .x1 .x14, 2)]

private noncomputable def j0TailAOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x6 .x9 .x27, 4), (pc + 4, .bin .mulhu .x14 .x9 .x27, 4),
   (pc + 8, .bin .add .x6 .x6 .x1, 2), (pc + 10, .imm .addi .x10 .x0 2, 2),
   (pc + 12, .bin .sltu .x15 .x6 .x1, 4), (pc + 16, .bin .mul .x7 .x3 .x27, 4),
   (pc + 20, .bin .mulhu .x1 .x3 .x27, 4), (pc + 24, .bin .add .x14 .x14 .x15, 2)]

private noncomputable def j0TailBOps (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .add .x7 .x7 .x14, 2), (pc + 2, .bin .sltu .x15 .x7 .x14, 4),
   (pc + 6, .bin .mul .x26 .x4 .x27, 4), (pc + 10, .bin .mulhu .x5 .x4 .x27, 4),
   (pc + 14, .bin .add .x1 .x1 .x15, 2), (pc + 16, .bin .add .x26 .x26 .x1, 2),
   (pc + 18, .bin .sltu .x15 .x26 .x1, 4), (pc + 22, .bin .add .x5 .x5 .x15, 2)]

@[expose] public section

/-- Byte offsets of one 31-instruction `P1_STEP_PP` (96 bytes). -/
def p1StepOffsets : List Nat :=
  [0, 4, 8, 12, 14, 16, 20,
   24, 28, 32, 34, 36, 40, 44, 46,
   48, 52, 56, 58, 60, 64, 68, 70,
   72, 76, 80, 82, 84, 88, 92, 94]

/-- Byte offsets of one 35-instruction `P2_STEP_PP` (104 bytes). -/
def p2StepOffsets : List Nat :=
  [0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 30,
   32, 36, 40, 42, 44, 48, 52, 54,
   56, 60, 64, 66, 68, 72, 76, 78,
   80, 84, 88, 90, 92, 96, 100, 102]

/-- Byte offsets of `.Lmul_j0_tail` (16 insns + `jr a3` = 17 insns, 52 bytes). -/
def j0TailOffsets : List Nat :=
  [0, 4, 8, 10, 12, 16, 20, 24, 26, 28, 32, 36, 40, 42, 44, 48, 50]

end

private theorem fin4_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  rcases r with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => omega

/-- Abstract state of a 4-limb sliding-window multiplier step. -/
private structure Win4State where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  sp : BitVec 32
  a1p : BitVec 32
  a2p : BitVec 32
  cnt : BitVec 32

private def Win4Rel (rot : Fin 4) (s : Win4State) (c : BioCoreState) : Prop :=
  let (r0, r1, r2, r3) := win4Regs rot
  c.trapped = false ∧ c.pendingWb = none ∧
  c.regs.X2 = s.sp ∧ c.regs.X11 = s.a1p ∧ c.regs.X12 = s.a2p ∧ c.regs.X10 = s.cnt ∧
  c.regs.X8 = s.a0 ∧ c.regs.X9 = s.a1 ∧ c.regs.X3 = s.a2 ∧ c.regs.X4 = s.a3 ∧
  getSReg c r0 = s.w0 ∧ getSReg c r1 = s.w1 ∧ getSReg c r2 = s.w2 ∧ getSReg c r3 = s.w3

-- 3 tiny 8-insn WMAC_PP lemmas (destructuring `BioCoreState`, 4 cases of `rot`, <0.2s each!)
private theorem wmac1_exec (cid : CoreId) (pc : Nat) (rot : Fin 4) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 8 = some (wmacPPOps pc .x9 (win4Regs rot).2.1 .x1 .x14))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let (_, r1, r2, r3) := win4Regs rot
    ∃ c1s : BioCoreState,
      CoreIoExec cid ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d =>
        (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1s ∧ im = im0) ∧
      c1s.trapped = false ∧ c1s.pendingWb = none ∧ c1s.pc = BitVec.ofNat 32 (pc + 24) ∧
      getSReg c1s r1 = (bv32WmacPP c0.regs.X9 c0.eventMask (getSReg c0 r1) c0.regs.X1).1 ∧
      c1s.regs.X14 = (bv32WmacPP c0.regs.X9 c0.eventMask (getSReg c0 r1) c0.regs.X1).2 ∧
      c1s.regs.X2 = c0.regs.X2 ∧ c1s.regs.X11 = c0.regs.X11 ∧ c1s.regs.X12 = c0.regs.X12 ∧
      c1s.regs.X10 = c0.regs.X10 ∧ c1s.regs.X8 = c0.regs.X8 ∧ c1s.regs.X9 = c0.regs.X9 ∧
      c1s.regs.X3 = c0.regs.X3 ∧ c1s.regs.X4 = c0.regs.X4 ∧ c1s.eventMask = c0.eventMask ∧
      getSReg c1s (win4Regs rot).1 = getSReg c0 (win4Regs rot).1 ∧
      getSReg c1s r2 = getSReg c0 r2 ∧ getSReg c1s r3 = getSReg c0 r3 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure)] =
      ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + d), .pure))) := by simp
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 8 pc _ c0' im0 [] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, wmacPPOps, win4Regs, Mini4Pre]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, wmacPPOps, win4Regs, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, rfl, rfl, by simp only [bv32_add_ofNat_step''],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get]⟩)

private theorem wmac2_exec (cid : CoreId) (pc : Nat) (rot : Fin 4) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 8 = some (wmacPPOps pc .x3 (win4Regs rot).2.2.1 .x14 .x1))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let (r0, r1, r2, r3) := win4Regs rot
    ∃ c1s : BioCoreState,
      CoreIoExec cid ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d =>
        (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1s ∧ im = im0) ∧
      c1s.trapped = false ∧ c1s.pendingWb = none ∧ c1s.pc = BitVec.ofNat 32 (pc + 24) ∧
      getSReg c1s r2 = (bv32WmacPP c0.regs.X3 c0.eventMask (getSReg c0 r2) c0.regs.X14).1 ∧
      c1s.regs.X1 = (bv32WmacPP c0.regs.X3 c0.eventMask (getSReg c0 r2) c0.regs.X14).2 ∧
      c1s.regs.X2 = c0.regs.X2 ∧ c1s.regs.X11 = c0.regs.X11 ∧ c1s.regs.X12 = c0.regs.X12 ∧
      c1s.regs.X10 = c0.regs.X10 ∧ c1s.regs.X8 = c0.regs.X8 ∧ c1s.regs.X9 = c0.regs.X9 ∧
      c1s.regs.X3 = c0.regs.X3 ∧ c1s.regs.X4 = c0.regs.X4 ∧ c1s.eventMask = c0.eventMask ∧
      getSReg c1s r0 = getSReg c0 r0 ∧ getSReg c1s r1 = getSReg c0 r1 ∧
      getSReg c1s r3 = getSReg c0 r3 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure)] =
      ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + d), .pure))) := by simp
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 8 pc _ c0' im0 [] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, wmacPPOps, win4Regs, Mini4Pre]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, wmacPPOps, win4Regs, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, rfl, rfl, by simp only [bv32_add_ofNat_step''],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get]⟩)

private theorem wmac3_exec (cid : CoreId) (pc : Nat) (rot : Fin 4) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 8 =
      some (wmacPPOps pc .x4 (win4Regs rot).2.2.2 .x1 (win4Regs rot).1))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let (r0, r1, r2, r3) := win4Regs rot
    ∃ c1s : BioCoreState,
      CoreIoExec cid ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d =>
        (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1s ∧ im = im0) ∧
      c1s.trapped = false ∧ c1s.pendingWb = none ∧ c1s.pc = BitVec.ofNat 32 (pc + 24) ∧
      getSReg c1s r3 = (bv32WmacPP c0.regs.X4 c0.eventMask (getSReg c0 r3) c0.regs.X1).1 ∧
      getSReg c1s r0 = (bv32WmacPP c0.regs.X4 c0.eventMask (getSReg c0 r3) c0.regs.X1).2 ∧
      c1s.regs.X2 = c0.regs.X2 ∧ c1s.regs.X11 = c0.regs.X11 ∧ c1s.regs.X12 = c0.regs.X12 ∧
      c1s.regs.X10 = c0.regs.X10 ∧ c1s.regs.X8 = c0.regs.X8 ∧ c1s.regs.X9 = c0.regs.X9 ∧
      c1s.regs.X3 = c0.regs.X3 ∧ c1s.regs.X4 = c0.regs.X4 ∧ c1s.eventMask = c0.eventMask ∧
      getSReg c1s r1 = getSReg c0 r1 ∧ getSReg c1s r2 = getSReg c0 r2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure)] =
      ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + d), .pure))) := by simp
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 8 pc _ c0' im0 [] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, wmacPPOps, win4Regs, Mini4Pre]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, wmacPPOps, win4Regs, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, rfl, rfl, by simp only [bv32_add_ofNat_step''],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get],
      by dsimp only [bv32WmacPP, win4Regs, getSReg, BioRegs.get]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get]⟩)

private theorem p1Head_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 7 = some (p1HeadOps pc ofs (win4Regs rot).1))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hb : isLocalWordAddr (c0.regs.X12 + ofs.toBitVec.setWidth 32))
    (hd : isCoreStackAddr cid (c0.regs.X11 + ofs.toBitVec.setWidth 32)) :
    let (r0, r1, r2, r3) := win4Regs rot
    let bj := im0.readWord ((c0.regs.X12 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let dstIdx := (c0.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid ([0, 4, 8, 12, 14, 16, 20].map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx (bv32WmacPP c0.regs.X8 bj 0#32 (getSReg c0 r0)).1 ∧
        coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.eventMask = bj ∧ c1.regs.X1 = (bv32WmacPP c0.regs.X8 bj 0#32 (getSReg c0 r0)).2 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧
      getSReg c1 r0 = getSReg c0 r0 ∧ getSReg c1 r1 = getSReg c0 r1 ∧
      getSReg c1 r2 = getSReg c0 r2 ∧ getSReg c1 r3 = getSReg c0 r3 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hb hd ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 14), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure)] =
      ([0, 4, 8, 12, 14, 16, 20].map (fun d => (BitVec.ofNat 32 (pc + d), .pure))) := by simp
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 7 pc _ c0' im0 [] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, p1HeadOps, win4Regs, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
      exact ⟨hb, trivial, trivial, trivial, hd, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, p1HeadOps, win4Regs, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, hld1, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, _, hexec, by dsimp only [win4Regs, getSReg, BioRegs.get]; rw [bv32WmacPP_zero_prev],
      hld1, rfl, rfl, by simp only [bv32_add_ofNat_step''], rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get]; rw [bv32WmacPP_zero_prev]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get]⟩)

private theorem p2Head_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4)
    (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 11 = some (p2HeadOps pc ofs (win4Regs rot).1))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hb : isLocalWordAddr (c0.regs.X12 + ofs.toBitVec.setWidth 32))
    (hd : isCoreStackAddr cid (c0.regs.X11 + ofs.toBitVec.setWidth 32)) :
    let (r0, r1, r2, r3) := win4Regs rot
    let bj := im0.readWord ((c0.regs.X12 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let dstIdx := (c0.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10
    let prev := im0.readWord dstIdx
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 30].map (fun d =>
        (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx (bv32WmacPP c0.regs.X8 bj prev (getSReg c0 r0)).1 ∧
        coreImemLoaded cid im1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 32) ∧
      c1.eventMask = bj ∧ c1.regs.X1 = (bv32WmacPP c0.regs.X8 bj prev (getSReg c0 r0)).2 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X4 = c0.regs.X4 ∧
      getSReg c1 r0 = getSReg c0 r0 ∧ getSReg c1 r1 = getSReg c0 r1 ∧
      getSReg c1 r2 = getSReg c0 r2 ∧ getSReg c1 r3 = getSReg c0 r3 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hb hd ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 14), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure),
       (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 28), .pure),
       (BitVec.ofNat 32 (pc + 30), .pure)] =
      ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 30].map (fun d =>
        (BitVec.ofNat 32 (pc + d), .pure))) := by simp
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 11 pc _ c0' im0 [] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, p2HeadOps, win4Regs, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
      exact ⟨hb, trivial, trivial, ⟨hd.2.1, hd.2.2⟩, trivial, trivial, trivial, hd, trivial,
        trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, p2HeadOps, win4Regs, execMini4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, hld1, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, _, hexec, by dsimp only [win4Regs, getSReg, BioRegs.get]; rw [bv32WmacPP_comm_prev],
      hld1, rfl, rfl, by simp only [bv32_add_ofNat_step''], rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get]; rw [bv32WmacPP_comm_prev]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get],
      by dsimp only [win4Regs, getSReg, BioRegs.get]⟩)

/-! ## 2. Composed `P1_STEP_PP`, `P2_STEP_PP`, `.Lmul_j0_tail`, and Peeled 7-Step Loops -/

private theorem map_pure_shift' (pc k : Nat) (ds : List Nat) :
    ds.map (fun d => (BitVec.ofNat 32 (pc + k + d), BioIoOp.pure)) =
    (ds.map (k + ·)).map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons]; rw [ih, Nat.add_assoc]

private theorem p1Step_tr_eq (pc : Nat) :
    ([0, 4, 8, 12, 14, 16, 20].map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 24 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 48 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 72 + d), BioIoOp.pure))) =
    p1StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure)) := by
  rw [map_pure_shift', map_pure_shift', map_pure_shift']
  simp only [← List.map_append]; rfl

private theorem p2Step_tr_eq (pc : Nat) :
    ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 30].map (fun d =>
      (BitVec.ofNat 32 (pc + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 32 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 56 + d), BioIoOp.pure))) ++
    ([0, 4, 8, 10, 12, 16, 20, 22].map (fun d => (BitVec.ofNat 32 (pc + 80 + d), BioIoOp.pure))) =
    p2StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), BioIoOp.pure)) := by
  rw [map_pure_shift', map_pure_shift', map_pure_shift']
  simp only [← List.map_append]; rfl

private noncomputable def p1StepDec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4) : Bool :=
  let (r0, r1, r2, r3) := win4Regs rot
  (decodeSLBlock4 cid pc 7 == some (p1HeadOps pc ofs r0)) &&
  (decodeSLBlock4 cid (pc + 24) 8 == some (wmacPPOps (pc + 24) .x9 r1 .x1 .x14)) &&
  (decodeSLBlock4 cid (pc + 48) 8 == some (wmacPPOps (pc + 48) .x3 r2 .x14 .x1)) &&
  (decodeSLBlock4 cid (pc + 72) 8 == some (wmacPPOps (pc + 72) .x4 r3 .x1 r0))

private noncomputable def p2StepDec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4) : Bool :=
  let (r0, r1, r2, r3) := win4Regs rot
  (decodeSLBlock4 cid pc 11 == some (p2HeadOps pc ofs r0)) &&
  (decodeSLBlock4 cid (pc + 32) 8 == some (wmacPPOps (pc + 32) .x9 r1 .x1 .x14)) &&
  (decodeSLBlock4 cid (pc + 56) 8 == some (wmacPPOps (pc + 56) .x3 r2 .x14 .x1)) &&
  (decodeSLBlock4 cid (pc + 80) 8 == some (wmacPPOps (pc + 80) .x4 r3 .x1 r0))

private theorem win4Regs_succ (rot : Fin 4) :
    win4Regs (rot + 1) =
      ((win4Regs rot).2.1, (win4Regs rot).2.2.1, (win4Regs rot).2.2.2, (win4Regs rot).1) := by
  rcases fin4_cases rot with rfl | rfl | rfl | rfl <;> rfl

private theorem p1Step_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4)
    (s : Win4State) (c0 : BioCoreState) (im0 : Imem)
    (hdec : p1StepDec cid pc ofs rot = true)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel rot s c0)
    (hb : isLocalWordAddr (s.a2p + ofs.toBitVec.setWidth 32))
    (hd : isCoreStackAddr cid (s.a1p + ofs.toBitVec.setWidth 32)) :
    let bj := im0.readWord ((s.a2p + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let st := bv32Win4Step s.a0 s.a1 s.a2 s.a3 bj 0#32 s.w0 s.w1 s.w2 s.w3
    let dstIdx := (s.a1p + ofs.toBitVec.setWidth 32).extractLsb' 2 10
    ∃ (c4 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (p1StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c4 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx st.1 ∧ coreImemLoaded cid im1 ∧
      c4.pc = BitVec.ofNat 32 (pc + 96) ∧
      Win4Rel (rot + 1) { s with w0 := st.2.1, w1 := st.2.2.1, w2 := st.2.2.2.1, w3 :=
        st.2.2.2.2 } c4 := by
  unfold p1StepDec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩
  rcases hrel with ⟨hnt, hnp, hsp, ha1p, ha2p, hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  have h0 := p1Head_exec cid pc ofs rot c0 im0 hd0 hload hnt hnp hpc (ha2p ▸ hb) (ha1p ▸ hd)
  rcases h0 with ⟨c1, im1, he0, him1, hld1, hnt1, hnp1, hpc1, hem1, hx1_1,
    hx2_1, hx11_1, hx12_1, hx10_1, hx8_1, hx9_1, hx3_1, hx4_1, hr0_1, hr1_1, hr2_1, hr3_1⟩
  have h1 := wmac1_exec cid (pc + 24) rot c1 im1 hd1 hld1 hnt1 hnp1 hpc1
  rcases h1 with ⟨c2, he1, hnt2, hnp2, hpc2, hu0_2, hx14_2,
    hx2_2, hx11_2, hx12_2, hx10_2, hx8_2, hx9_2, hx3_2, hx4_2, hem2, hr0_2, hr2_2, hr3_2⟩
  have h2 := wmac2_exec cid (pc +
    48) rot c2 im1 hd2 hld1 hnt2 hnp2 (by simpa [Nat.add_assoc] using hpc2)
  rcases h2 with ⟨c3, he2, hnt3, hnp3, hpc3, hu1_3, hx1_3,
    hx2_3, hx11_3, hx12_3, hx10_3, hx8_3, hx9_3, hx3_3, hx4_3, hem3, hr0_3, hr1_3, hr3_3⟩
  have h3 := wmac3_exec cid (pc +
    72) rot c3 im1 hd3 hld1 hnt3 hnp3 (by simpa [Nat.add_assoc] using hpc3)
  rcases h3 with ⟨c4, he3, hnt4, hnp4, hpc4, hu2_4, hu3_4,
    hx2_4, hx11_4, hx12_4, hx10_4, hx8_4, hx9_4, hx3_4, hx4_4, hem4, hr1_4, hr2_4⟩
  have hcomp := ((he0.trans he1).trans he2).trans he3
  rw [p1Step_tr_eq pc] at hcomp
  let bj := im0.readWord ((s.a2p + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
  rcases hp0 : bv32WmacPP s.a0 bj 0#32 s.w0 with ⟨out, c0v⟩
  rcases hp1 : bv32WmacPP s.a1 bj s.w1 c0v with ⟨u0, c1v⟩
  rcases hp2 : bv32WmacPP s.a2 bj s.w2 c1v with ⟨u1, c2v⟩
  rcases hp3 : bv32WmacPP s.a3 bj s.w3 c2v with ⟨u2, u3⟩
  dsimp only [bj] at hp0 hp1 hp2 hp3
  dsimp only [bv32Win4Step]
  simp only [hp0, hp1, hp2, hp3]
  rw [ha1p] at him1; rw [ha0, ha2p, hw0] at him1 hx1_1
  rw [hp0] at him1 hx1_1
  rw [hx9_1, ha1, hem1, ha2p, hr1_1, hw1, hx1_1] at hu0_2 hx14_2
  rw [hp1] at hu0_2 hx14_2
  rw [hx3_2, hx3_1, ha2, hem2, hem1, ha2p, hr2_2, hr2_1, hw2, hx14_2] at hu1_3 hx1_3
  rw [hp2] at hu1_3 hx1_3
  rw [hx4_3, hx4_2, hx4_1, ha3, hem3, hem2, hem1, ha2p, hr3_3, hr3_2, hr3_1, hw3,
    hx1_3] at hu2_4 hu3_4
  rw [hp3] at hu2_4 hu3_4
  refine ⟨c4, im1, hcomp, him1, hld1, by simpa [Nat.add_assoc] using hpc4, ?_⟩
  unfold Win4Rel; rw [win4Regs_succ]
  refine ⟨hnt4, hnp4,
    hx2_4.trans (hx2_3.trans (hx2_2.trans (hx2_1.trans hsp))),
    hx11_4.trans (hx11_3.trans (hx11_2.trans (hx11_1.trans ha1p))),
    hx12_4.trans (hx12_3.trans (hx12_2.trans (hx12_1.trans ha2p))),
    hx10_4.trans (hx10_3.trans (hx10_2.trans (hx10_1.trans hcnt))),
    hx8_4.trans (hx8_3.trans (hx8_2.trans (hx8_1.trans ha0))),
    hx9_4.trans (hx9_3.trans (hx9_2.trans (hx9_1.trans ha1))),
    hx3_4.trans (hx3_3.trans (hx3_2.trans (hx3_1.trans ha2))),
    hx4_4.trans (hx4_3.trans (hx4_2.trans (hx4_1.trans ha3))),
    hr1_4.trans (hr1_3.trans hu0_2), hr2_4.trans hu1_3, hu2_4, hu3_4⟩

private theorem p2Step_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (rot : Fin 4)
    (s : Win4State) (c0 : BioCoreState) (im0 : Imem)
    (hdec : p2StepDec cid pc ofs rot = true)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel rot s c0)
    (hb : isLocalWordAddr (s.a2p + ofs.toBitVec.setWidth 32))
    (hd : isCoreStackAddr cid (s.a1p + ofs.toBitVec.setWidth 32)) :
    let bj := im0.readWord ((s.a2p + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let dstIdx := (s.a1p + ofs.toBitVec.setWidth 32).extractLsb' 2 10
    let prev := im0.readWord dstIdx
    let st := bv32Win4Step s.a0 s.a1 s.a2 s.a3 bj prev s.w0 s.w1 s.w2 s.w3
    ∃ (c4 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (p2StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c4 ∧ im = im1) ∧
      im1 = im0.writeWord dstIdx st.1 ∧ coreImemLoaded cid im1 ∧
      c4.pc = BitVec.ofNat 32 (pc + 104) ∧
      Win4Rel (rot + 1) { s with w0 := st.2.1, w1 := st.2.2.1, w2 := st.2.2.2.1, w3 :=
        st.2.2.2.2 } c4 := by
  unfold p2StepDec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩
  rcases hrel with ⟨hnt, hnp, hsp, ha1p, ha2p, hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  have h0 := p2Head_exec cid pc ofs rot c0 im0 hd0 hload hnt hnp hpc (ha2p ▸ hb) (ha1p ▸ hd)
  rcases h0 with ⟨c1, im1, he0, him1, hld1, hnt1, hnp1, hpc1, hem1, hx1_1,
    hx2_1, hx11_1, hx12_1, hx10_1, hx8_1, hx9_1, hx3_1, hx4_1, hr0_1, hr1_1, hr2_1, hr3_1⟩
  have h1 := wmac1_exec cid (pc + 32) rot c1 im1 hd1 hld1 hnt1 hnp1 hpc1
  rcases h1 with ⟨c2, he1, hnt2, hnp2, hpc2, hu0_2, hx14_2,
    hx2_2, hx11_2, hx12_2, hx10_2, hx8_2, hx9_2, hx3_2, hx4_2, hem2, hr0_2, hr2_2, hr3_2⟩
  have h2 := wmac2_exec cid (pc +
    56) rot c2 im1 hd2 hld1 hnt2 hnp2 (by simpa [Nat.add_assoc] using hpc2)
  rcases h2 with ⟨c3, he2, hnt3, hnp3, hpc3, hu1_3, hx1_3,
    hx2_3, hx11_3, hx12_3, hx10_3, hx8_3, hx9_3, hx3_3, hx4_3, hem3, hr0_3, hr1_3, hr3_3⟩
  have h3 := wmac3_exec cid (pc +
    80) rot c3 im1 hd3 hld1 hnt3 hnp3 (by simpa [Nat.add_assoc] using hpc3)
  rcases h3 with ⟨c4, he3, hnt4, hnp4, hpc4, hu2_4, hu3_4,
    hx2_4, hx11_4, hx12_4, hx10_4, hx8_4, hx9_4, hx3_4, hx4_4, hem4, hr1_4, hr2_4⟩
  have hcomp := ((he0.trans he1).trans he2).trans he3
  rw [p2Step_tr_eq pc] at hcomp
  let bj := im0.readWord ((s.a2p + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
  let prev := im0.readWord ((s.a1p + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
  rcases hp0 : bv32WmacPP s.a0 bj prev s.w0 with ⟨out, c0v⟩
  rcases hp1 : bv32WmacPP s.a1 bj s.w1 c0v with ⟨u0, c1v⟩
  rcases hp2 : bv32WmacPP s.a2 bj s.w2 c1v with ⟨u1, c2v⟩
  rcases hp3 : bv32WmacPP s.a3 bj s.w3 c2v with ⟨u2, u3⟩
  dsimp only [bj, prev] at hp0 hp1 hp2 hp3
  dsimp only [bv32Win4Step]
  simp only [hp0, hp1, hp2, hp3]
  rw [ha0, ha1p, ha2p, hw0] at him1 hx1_1
  rw [hp0] at him1 hx1_1
  rw [hx9_1, ha1, hem1, ha2p, hr1_1, hw1, hx1_1] at hu0_2 hx14_2
  rw [hp1] at hu0_2 hx14_2
  rw [hx3_2, hx3_1, ha2, hem2, hem1, ha2p, hr2_2, hr2_1, hw2, hx14_2] at hu1_3 hx1_3
  rw [hp2] at hu1_3 hx1_3
  rw [hx4_3, hx4_2, hx4_1, ha3, hem3, hem2, hem1, ha2p, hr3_3, hr3_2, hr3_1, hw3,
    hx1_3] at hu2_4 hu3_4
  rw [hp3] at hu2_4 hu3_4
  refine ⟨c4, im1, hcomp, him1, hld1, by simpa [Nat.add_assoc] using hpc4, ?_⟩
  unfold Win4Rel; rw [win4Regs_succ]
  refine ⟨hnt4, hnp4,
    hx2_4.trans (hx2_3.trans (hx2_2.trans (hx2_1.trans hsp))),
    hx11_4.trans (hx11_3.trans (hx11_2.trans (hx11_1.trans ha1p))),
    hx12_4.trans (hx12_3.trans (hx12_2.trans (hx12_1.trans ha2p))),
    hx10_4.trans (hx10_3.trans (hx10_2.trans (hx10_1.trans hcnt))),
    hx8_4.trans (hx8_3.trans (hx8_2.trans (hx8_1.trans ha0))),
    hx9_4.trans (hx9_3.trans (hx9_2.trans (hx9_1.trans ha1))),
    hx3_4.trans (hx3_3.trans (hx3_2.trans (hx3_1.trans ha2))),
    hx4_4.trans (hx4_3.trans (hx4_2.trans (hx4_1.trans ha3))),
    hr1_4.trans (hr1_3.trans hu0_2), hr2_4.trans hu1_3, hu2_4, hu3_4⟩

private theorem j0Tail_exec (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hda : decodeSLBlock4 cid pc 8 = some (j0TailAOps pc))
    (hdb : decodeSLBlock4 cid (pc + 26) 8 = some (j0TailBOps (pc + 26)))
    (hjr : checkJalr4At cid (pc + 50) .x13 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let (u0, c1) := bv32WmacPP c0.regs.X9 c0.eventMask 0#32 c0.regs.X1
    let (u1, c2) := bv32WmacPP c0.regs.X3 c0.eventMask 0#32 c1
    let (u2, u3) := bv32WmacPP c0.regs.X4 c0.eventMask 0#32 c2
    ∃ c2s : BioCoreState,
      CoreIoExec cid (j0TailOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c2s ∧ im = im0) ∧
      c2s.pc = (c0.regs.X13 &&& ~~~1#32) ∧
      Win4Rel 1 ⟨c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4, u0, u1, u2, u3,
        c0.regs.X2, c0.regs.X11, c0.regs.X12, 2#32⟩ c2s := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have ha := coreIoExec_of_slBlock4 cid 8 pc (j0TailAOps pc) c0' im0 [] hda hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, j0TailAOps, Mini4Pre]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, j0TailAOps, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at ha
  rcases ha with ⟨hea, _, _, _, _⟩
  let u0 := x9 * em + x1
  let c1v := Kraken.RISCV.rvMulhu x9 em + if u0.ult x1 then 1#32 else 0#32
  let c1s : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32,
     ⟨Kraken.RISCV.rvMulhu x3 em, x2, x3, x4, x5, u0, x3 * em, x8, x9,
      0#32 + (2 : Int64).toBitVec.setWidth 32, x11, x12, x13, c1v,
      if u0.ult x1 then 1#32 else 0#32⟩, gm, em, false, none⟩
  have hpc1 : c1s.pc = BitVec.ofNat 32 (pc + 26) := by
    dsimp only [c1s]; simp only [bv32_add_ofNat_step'']
  have hb := coreIoExec_of_slBlock4 cid 8 (pc + 26) (j0TailBOps (pc + 26)) c1s im0 []
    hdb hload rfl rfl hpc1 (by
      dsimp only [SLBlock4Pre, j0TailBOps, Mini4Pre]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, j0TailBOps, execMini4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c1s] at hb
  rcases hb with ⟨heb, _, _, _, _⟩
  let u1 := x3 * em + c1v
  let c2v := Kraken.RISCV.rvMulhu x3 em + if u1.ult c1v then 1#32 else 0#32
  let u2 := x4 * em + c2v
  let u3 := Kraken.RISCV.rvMulhu x4 em + if u2.ult c2v then 1#32 else 0#32
  let c2' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32,
     ⟨c2v, x2, x3, x4, u3, u0, u1, x8, x9, 0#32 + (2 : Int64).toBitVec.setWidth 32,
      x11, x12, x13, c1v, if u2.ult c2v then 1#32 else 0#32⟩, u2, em, false, none⟩
  have hpc2 : c2'.pc = BitVec.ofNat 32 (pc + 50) := by
    dsimp only [c2']; simp only [bv32_add_ofNat_step'']
  have hjrExec := coreIoExec_jalr4 cid (pc + 50) .x13 c2' im0 hjr hload rfl rfl hpc2
  have hcomp := (hea.trans heb).trans hjrExec
  have htrEq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 24), .pure)] ++
      [(BitVec.ofNat 32 (pc + 26), BioIoOp.pure), (BitVec.ofNat 32 (pc + 26 + 2), .pure),
       (BitVec.ofNat 32 (pc + 26 + 6), .pure), (BitVec.ofNat 32 (pc + 26 + 10), .pure),
       (BitVec.ofNat 32 (pc + 26 + 14), .pure), (BitVec.ofNat 32 (pc + 26 + 16), .pure),
       (BitVec.ofNat 32 (pc + 26 + 18), .pure), (BitVec.ofNat 32 (pc + 26 + 22), .pure)] ++
      [(BitVec.ofNat 32 (pc + 50), BioIoOp.pure)] =
      j0TailOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)) := by
    simp [j0TailOffsets, Nat.add_assoc]
  rw [htrEq] at hcomp
  have h2c : (0#32 : BitVec 32) + (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  refine ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, h2c, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [c2', win4Regs, getSReg, BioRegs.get, u0]; rw [bv32WmacPP_zero_prev]
  · dsimp only [c2', win4Regs, getSReg, BioRegs.get, u1, c1v, u0]
    rw [bv32WmacPP_zero_prev, bv32WmacPP_zero_prev]; rfl
  · dsimp only [c2', win4Regs, getSReg, BioRegs.get, u2, c2v, u1, c1v, u0]
    rw [bv32WmacPP_zero_prev, bv32WmacPP_zero_prev, bv32WmacPP_zero_prev]; rfl
  · dsimp only [c2', win4Regs, getSReg, BioRegs.get, u3, u2, c2v, u1, c1v, u0]
    rw [bv32WmacPP_zero_prev, bv32WmacPP_zero_prev, bv32WmacPP_zero_prev]; rfl

/-! ## 3. Shared Loop & Multi-Step Combinators (7-Step Peeled & 8-Step Unrolled) -/

private theorem bv32_idx_ofs (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k < 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  omega

private theorem isCoreStackAddr_ofs' (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem isLocalWordAddr_ofs' (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  refine ⟨?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem win4_addK (base : BitVec 32) (a b : Nat) :
    base + BitVec.ofNat 32 a + BitVec.ofNat 32 b = base + BitVec.ofNat 32 (a + b) := by
  rw [BitVec.add_assoc, bv32_add_ofNat_step'']

/-- Small helper: execute `addi a0, a0, -1; beqz a0, tgt` (used in peeled P1/P2 loops on C0/C2/C3).
    -/
private theorem mulDecBeqz_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (tgt : Nat)
    (rot : Fin 4) (s : Win4State) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 cid pc 1 = some [(pc, .imm .addi .x10 .x10 (-1), 2)])
    (hbr : checkBranch4At cid (pc + 2) 0 .x10 .x0 ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgt)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel rot s c0) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = (if (s.cnt +
        0xffffffff#32 == 0#32) then BitVec.ofNat 32 tgt else BitVec.ofNat 32 (pc + 4)) ∧
      Win4Rel rot { s with cnt := s.cnt + 0xffffffff#32 } c1 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hsp, ha1p, ha2p, hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  dsimp only at hpc hnt hnp hsp ha1p ha2p hcnt ha0 ha1 ha2 ha3 hw0 hw1 hw2 hw3 ⊢
  subst tr; subst pw; subst pc'
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have ha := coreIoExec_of_slBlock4 cid 1 pc _ c0' im0 [] hd hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, Mini4Pre]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c0'] at ha
  rcases ha with ⟨hea, _, _, _, _⟩
  rw [hm1] at hea
  let c1' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 2#32,
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 + 0xffffffff#32,
      x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
  have hpc1 : c1'.pc = BitVec.ofNat 32 (pc + 2) := by
    dsimp only [c1']; exact bv32_add_ofNat_step'' pc 2
  have hbrExec := coreIoExec_branch4_tgt cid (pc + 2) 0 .x10 .x0 ofs 2
    (BitVec.ofNat 32 tgt) (BitVec.ofNat 32 (pc + 4)) c1' im0 hbr htgt
    (by simp only [bv32_add_ofNat_step'']) hload rfl rfl hpc1
  dsimp only [getSReg, BioRegs.get, c1'] at hbrExec
  have hcomp := hea.trans hbrExec
  have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure)] ++ [(BitVec.ofNat 32 (pc + 2), .pure)] =
      [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure)] := rfl
  rw [htr] at hcomp
  refine ⟨_, hcomp, ?_, ?_⟩
  · rw [hcnt]
  · unfold Win4Rel
    rcases rot with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 =>
      dsimp only [getSReg, BioRegs.get] at hw0 hw1 hw2 hw3 ⊢
      exact ⟨rfl, rfl, hsp, ha1p, ha2p, by rw [hcnt], ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
    | _ + 4 => omega

/-- Small helper: execute `addi a2, a2, 16; addi a1, a1, 16; j tgt` (loop backedge on C0/C2/C3). -/
private theorem mulPtrJmp_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (tgt : Nat)
    (rot : Fin 4) (s : Win4State) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 cid pc 2 = some
      [(pc, .imm .addi .x12 .x12 16, 2), (pc + 2, .imm .addi .x11 .x11 16, 2)])
    (hj : checkJal4At cid (pc + 4) .x0 ofs 2 = true)
    (htgt : (BitVec.ofNat 32 (pc + 4) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgt)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel rot s c0) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid
        [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure),
         (BitVec.ofNat 32 (pc + 4), .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = BitVec.ofNat 32 tgt ∧
      Win4Rel rot { s with a1p := s.a1p + 16#32, a2p := s.a2p + 16#32 } c1 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hsp, ha1p, ha2p, hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  dsimp only at hpc hnt hnp hsp ha1p ha2p hcnt ha0 ha1 ha2 ha3 hw0 hw1 hw2 hw3 ⊢
  subst tr; subst pw; subst pc'
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have ha := coreIoExec_of_slBlock4 cid 2 pc _ c0' im0 [] hd hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c0'] at ha
  rcases ha with ⟨hea, _, _, _, _⟩
  rw [h16] at hea
  let c1' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 2#32 + 2#32,
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10,
      x11 + 16#32, x12 + 16#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hpc1 : c1'.pc = BitVec.ofNat 32 (pc + 4) := by
    dsimp only [c1']; simp only [bv32_add_ofNat_step'']
  have hjExec := coreIoExec_jal4_tgt cid (pc + 4) .x0 ofs 2 (BitVec.ofNat 32 (pc + 6))
    (BitVec.ofNat 32 tgt) c1' im0 hj (by simp only [bv32_add_ofNat_step'']) htgt
    hload rfl rfl hpc1
  dsimp only [setSReg, c1'] at hjExec
  have hcomp := hea.trans hjExec
  have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 2), .pure)] ++
      [(BitVec.ofNat 32 (pc + 4), .pure)] =
      [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure),
       (BitVec.ofNat 32 (pc + 4), .pure)] := rfl
  rw [htr] at hcomp
  refine ⟨_, hcomp, rfl, ?_⟩
  unfold Win4Rel
  rcases rot with ⟨rv, hrv⟩
  match rv with
  | 0 | 1 | 2 | 3 =>
    exact ⟨rfl, rfl, hsp, by rw [ha1p], by rw [ha2p], hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  | _ + 4 => omega

/-- Small helper: execute `addi a2, a2, 16; addi a1, a1, 16; addi a0, a0, -1; bnez a0, tgt` (C1
    loops). -/
private theorem mulC1Tail_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (tgt : Nat)
    (rot : Fin 4) (s : Win4State) (c0 : BioCoreState) (im0 : Imem)
    (hd : decodeSLBlock4 cid pc 3 = some
      [(pc, .imm .addi .x12 .x12 16, 2), (pc + 2, .imm .addi .x11 .x11 16, 2),
       (pc + 4, .imm .addi .x10 .x10 (-1), 4)])
    (hbr : checkBranch4At cid (pc + 8) 1 .x10 .x0 ofs 4 = true)
    (htgt : (BitVec.ofNat 32 (pc + 8) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 tgt)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel rot s c0) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid
        [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure),
         (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 8), .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = (if (s.cnt +
        0xffffffff#32 != 0#32) then BitVec.ofNat 32 tgt else BitVec.ofNat 32 (pc + 12)) ∧
      Win4Rel rot { s with a1p := s.a1p + 16#32, a2p := s.a2p + 16#32, cnt :=
        s.cnt + 0xffffffff#32 } c1 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hsp, ha1p, ha2p, hcnt, ha0, ha1, ha2, ha3, hw0, hw1, hw2, hw3⟩
  dsimp only at hpc hnt hnp hsp ha1p ha2p hcnt ha0 ha1 ha2 ha3 hw0 hw1 hw2 hw3 ⊢
  subst tr; subst pw; subst pc'
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have ha := coreIoExec_of_slBlock4 cid 3 pc _ c0' im0 [] hd hload rfl rfl rfl (by
    dsimp only [SLBlock4Pre, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c0'] at ha
  rcases ha with ⟨hea, _, _, _, _⟩
  rw [hm1, h16] at hea
  let c1' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32,
     ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 + 0xffffffff#32,
      x11 + 16#32, x12 + 16#32, x13, x14, x15⟩, gm, em, false, none⟩
  have hpc1 : c1'.pc = BitVec.ofNat 32 (pc + 8) := by
    dsimp only [c1']; simp only [bv32_add_ofNat_step'']
  have hbrExec := coreIoExec_branch4_tgt cid (pc + 8) 1 .x10 .x0 ofs 4
    (BitVec.ofNat 32 tgt) (BitVec.ofNat 32 (pc + 12)) c1' im0 hbr htgt
    (by simp only [bv32_add_ofNat_step'']) hload rfl rfl hpc1
  dsimp only [getSReg, BioRegs.get, c1'] at hbrExec
  have hcomp := hea.trans hbrExec
  have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 2), .pure),
      (BitVec.ofNat 32 (pc + 4), .pure)] ++ [(BitVec.ofNat 32 (pc + 8), .pure)] =
      [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .pure),
       (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 8), .pure)] := rfl
  rw [htr] at hcomp
  refine ⟨_, hcomp, ?_, ?_⟩
  · rw [hcnt]
  · unfold Win4Rel
    rcases rot with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 =>
      dsimp only [getSReg, BioRegs.get] at hw0 hw1 hw2 hw3 ⊢
      exact ⟨rfl, rfl, hsp, by rw [ha1p], by rw [ha2p], by rw [hcnt], ha0, ha1, ha2, ha3, hw0, hw1,
        hw2, hw3⟩
    | _ + 4 => omega

/-! ## 4. Shared 3-Step / 4-Step / 7-Step / 8-Step Loop Theorems (All 4 Cores) -/

@[expose] public section

/-- Trace of one 3-step `P1_STEP_PP` chunk (`4, 8, 12`). -/
def p1Step3Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)) ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 96 + d), .pure)) ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 192 + d), .pure))

/-- Trace of the full peeled 7-step Pass 1 loop on C2/C3 (`0x01cc`). -/
def p1Loop7Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p1Step3Tr base ++
  [(BitVec.ofNat 32 (base + 288), .pure), (BitVec.ofNat 32 (base + 290), .pure)] ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 292 + d), .pure)) ++
  [(BitVec.ofNat 32 (base + 388), .pure), (BitVec.ofNat 32 (base + 390), .pure),
   (BitVec.ofNat 32 (base + 392), .pure)] ++
  p1Step3Tr base ++
  [(BitVec.ofNat 32 (base + 288), .pure), (BitVec.ofNat 32 (base + 290), .pure)]

/-- Trace of one 3-step `P2_STEP_PP` chunk (`4, 8, 12`). -/
def p2Step3Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)) ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 104 + d), .pure)) ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 208 + d), .pure))

/-- Trace of the full peeled 7-step Pass 2 loop on C0 (`0x0154`), C2 (`0x0388`), C3 (`0x0388`). -/
def p2Loop7Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p2Step3Tr base ++
  [(BitVec.ofNat 32 (base + 312), .pure), (BitVec.ofNat 32 (base + 314), .pure)] ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 316 + d), .pure)) ++
  [(BitVec.ofNat 32 (base + 420), .pure), (BitVec.ofNat 32 (base + 422), .pure),
   (BitVec.ofNat 32 (base + 424), .pure)] ++
  p2Step3Tr base ++
  [(BitVec.ofNat 32 (base + 312), .pure), (BitVec.ofNat 32 (base + 314), .pure)]

/-- Trace of one 4-step `P1_STEP_PP` iteration on C1 (`0x023c`). -/
def p1Step4Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)) ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 96 + d), .pure)) ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 192 + d), .pure)) ++
  p1StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 288 + d), .pure)) ++
  [(BitVec.ofNat 32 (base + 384), .pure), (BitVec.ofNat 32 (base + 386), .pure),
   (BitVec.ofNat 32 (base + 388), .pure), (BitVec.ofNat 32 (base + 392), .pure)]

/-- Trace of the full 8-step Pass 1 loop on C1 (`0x023c`). -/
def p1Loop8Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p1Step4Tr base ++ p1Step4Tr base

/-- Trace of one 4-step `P2_STEP_PP` iteration on C1 (`0x03ec`). -/
def p2Step4Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)) ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 104 + d), .pure)) ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 208 + d), .pure)) ++
  p2StepOffsets.map (fun d => (BitVec.ofNat 32 (base + 312 + d), .pure)) ++
  [(BitVec.ofNat 32 (base + 416), .pure), (BitVec.ofNat 32 (base + 418), .pure),
   (BitVec.ofNat 32 (base + 420), .pure), (BitVec.ofNat 32 (base + 424), .pure)]

/-- Trace of the full 8-step Pass 2 loop on C1 (`0x03ec`). -/
def p2Loop8Tr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  p2Step4Tr base ++ p2Step4Tr base

end

private theorem p1Step3_exec (cid : CoreId) (pc : Nat) (s : Win4State) (c0 : BioCoreState) (im0
    : Imem)
    (hd1 : p1StepDec cid pc 4 1 = true) (hd2 : p1StepDec cid (pc + 96) 8 2 = true)
    (hd3 : p1StepDec cid (pc + 192) 12 3 = true)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel 1 s c0)
    (hbHi : s.a2p.toNat + 16 ≤ 0x1000) (hbAl : s.a2p.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ s.a1p.toNat) (hdHi : s.a1p.toNat + 16 ≤
      0x1000) (hdAl : s.a1p.toNat % 4 = 0)
    (hdisj : s.a1p.toNat / 4 + 4 ≤ s.a2p.toNat / 4 + 1 ∨ s.a2p.toNat / 4 + 4 ≤ s.a1p.toNat / 4 +
      1) :
    let b1 := im0.readWord ((s.a2p + 4#32).extractLsb' 2 10)
    let b2 := im0.readWord ((s.a2p + 8#32).extractLsb' 2 10)
    let b3 := im0.readWord ((s.a2p + 12#32).extractLsb' 2 10)
    let st1 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b1 0#32 s.w0 s.w1 s.w2 s.w3
    let st2 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b2 0#32 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    let st3 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b3 0#32 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2
    ∃ (c3 : BioCoreState) (im3 : Imem),
      CoreIoExec cid (p1Step3Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = c3 ∧ im = im3) ∧
      coreImemLoaded cid im3 ∧
      imemAgreeOutside im0 im3 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) ∧
      im3.readWord ((s.a1p + 4#32).extractLsb' 2 10) = st1.1 ∧
      im3.readWord ((s.a1p + 8#32).extractLsb' 2 10) = st2.1 ∧
      im3.readWord ((s.a1p + 12#32).extractLsb' 2 10) = st3.1 ∧
      c3.pc = BitVec.ofNat 32 (pc + 288) ∧
      Win4Rel 0 { s with w0 := st3.2.1, w1 := st3.2.2.1, w2 := st3.2.2.2.1, w3 :=
        st3.2.2.2.2 } c3 := by
  have hi4 : (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 1) := by decide
  have hi8 : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 2) := by decide
  have hi12 : (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) := by decide
  have h4eq : (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) := rfl
  have h8eq : (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) := rfl
  have h12eq : (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) := rfl
  have hbIdx : ∀ k : Nat, k < 4 → ((s.a2p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a2p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a2p k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 4 → ((s.a1p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a1p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a1p k (by omega) hdAl
  have h1 := p1Step_exec cid pc 4 1 s c0 im0 hd1 hload hpc hrel
    (by rw [hi4]; exact isLocalWordAddr_ofs' s.a2p 4 (by omega) hbAl (by decide))
    (by rw [hi4]; exact isCoreStackAddr_ofs' cid s.a1p 4 hdLo (by omega) hdAl (by decide))
  rcases h1 with ⟨c1, im1, he1, him1, hld1, hpc1, hr1⟩
  rw [hi4] at him1 hr1
  have hag1 : imemAgreeOutside im0 im1 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him1]; have := hdIdx 1 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have h2 := p1Step_exec cid (pc + 96) 8 2 _ c1 im1 hd2 hld1 hpc1 hr1
    (by rw [hi8]; exact isLocalWordAddr_ofs' s.a2p 8 (by omega) hbAl (by decide))
    (by rw [hi8]; exact isCoreStackAddr_ofs' cid s.a1p 8 hdLo (by omega) hdAl (by decide))
  rcases h2 with ⟨c2, im2, he2, him2, hld2, hpc2, hr2⟩
  dsimp only at him2 hr2; rw [hi8] at him2 hr2
  have hrb2 : im1.readWord ((s.a2p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) =
      im0.readWord ((s.a2p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) :=
    hag1 _ (by
      have := hbIdx 2 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hrb2] at him2 hr2
  have hag2 : imemAgreeOutside im1 im2 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him2]; have := hdIdx 2 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag02 := hag1.trans hag2
  have h3 := p1Step_exec cid (pc +
    192) 12 3 _ c2 im2 hd3 hld2 (by simpa [Nat.add_assoc] using hpc2) hr2
    (by rw [hi12]; exact isLocalWordAddr_ofs' s.a2p 12 (by omega) hbAl (by decide))
    (by rw [hi12]; exact isCoreStackAddr_ofs' cid s.a1p 12 hdLo (by omega) hdAl (by decide))
  rcases h3 with ⟨c3, im3, he3, him3, hld3, hpc3, hr3⟩
  dsimp only at him3 hr3; rw [hi12] at him3 hr3
  have hrb3 : im2.readWord ((s.a2p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) =
      im0.readWord ((s.a2p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) :=
    hag02 _ (by
      have := hbIdx 3 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hrb3] at him3 hr3
  have hag3 : imemAgreeOutside im2 im3 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him3]; have := hdIdx 3 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hne : ∀ k1 k2 : Nat, k1 < 4 → k2 < 4 → k1 ≠ k2 →
      (s.a1p + BitVec.ofNat 32 (4 * k1)).extractLsb' 2 10 ≠ (s.a1p + BitVec.ofNat 32 (4 *
        k2)).extractLsb' 2 10 := by
    intro k1 k2 h1 h2 hne heq; have := congrArg BitVec.toNat heq
    rw [hdIdx k1 h1, hdIdx k2 h2] at this; omega
  refine ⟨c3, im3, (he1.trans he2).trans he3, hld3, hag02.trans hag3, ?_, ?_, ?_,
    by simpa [Nat.add_assoc] using hpc3, hr3⟩
  · rw [h4eq, him3, readWord_writeWord_ite,
      beq_false_of_ne (hne 1 3 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_ite, beq_false_of_ne (hne 1 2 (by decide) (by decide) (by decide)),
      him1, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [h8eq, him3, readWord_writeWord_ite,
      beq_false_of_ne (hne 2 3 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [h12eq, him3, readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem p2Step3_exec (cid : CoreId) (pc : Nat) (s : Win4State) (c0 : BioCoreState) (im0
    : Imem)
    (hd1 : p2StepDec cid pc 4 1 = true) (hd2 : p2StepDec cid (pc + 104) 8 2 = true)
    (hd3 : p2StepDec cid (pc + 208) 12 3 = true)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel 1 s c0)
    (hbHi : s.a2p.toNat + 16 ≤ 0x1000) (hbAl : s.a2p.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ s.a1p.toNat) (hdHi : s.a1p.toNat + 16 ≤
      0x1000) (hdAl : s.a1p.toNat % 4 = 0)
    (hdisj : s.a1p.toNat / 4 + 4 ≤ s.a2p.toNat / 4 + 1 ∨ s.a2p.toNat / 4 + 4 ≤ s.a1p.toNat / 4 +
      1) :
    let b1 := im0.readWord ((s.a2p + 4#32).extractLsb' 2 10)
    let b2 := im0.readWord ((s.a2p + 8#32).extractLsb' 2 10)
    let b3 := im0.readWord ((s.a2p + 12#32).extractLsb' 2 10)
    let pr1 := im0.readWord ((s.a1p + 4#32).extractLsb' 2 10)
    let pr2 := im0.readWord ((s.a1p + 8#32).extractLsb' 2 10)
    let pr3 := im0.readWord ((s.a1p + 12#32).extractLsb' 2 10)
    let st1 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b1 pr1 s.w0 s.w1 s.w2 s.w3
    let st2 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b2 pr2 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    let st3 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b3 pr3 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2
    ∃ (c3 : BioCoreState) (im3 : Imem),
      CoreIoExec cid (p2Step3Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = c3 ∧ im = im3) ∧
      coreImemLoaded cid im3 ∧
      imemAgreeOutside im0 im3 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) ∧
      im3.readWord ((s.a1p + 4#32).extractLsb' 2 10) = st1.1 ∧
      im3.readWord ((s.a1p + 8#32).extractLsb' 2 10) = st2.1 ∧
      im3.readWord ((s.a1p + 12#32).extractLsb' 2 10) = st3.1 ∧
      c3.pc = BitVec.ofNat 32 (pc + 312) ∧
      Win4Rel 0 { s with w0 := st3.2.1, w1 := st3.2.2.1, w2 := st3.2.2.2.1, w3 :=
        st3.2.2.2.2 } c3 := by
  have hi4 : (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 1) := by decide
  have hi8 : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 2) := by decide
  have hi12 : (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) := by decide
  have h4eq : (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) := rfl
  have h8eq : (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) := rfl
  have h12eq : (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) := rfl
  have hbIdx : ∀ k : Nat, k < 4 → ((s.a2p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a2p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a2p k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 4 → ((s.a1p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a1p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a1p k (by omega) hdAl
  have hne : ∀ k1 k2 : Nat, k1 < 4 → k2 < 4 → k1 ≠ k2 →
      (s.a1p + BitVec.ofNat 32 (4 * k1)).extractLsb' 2 10 ≠ (s.a1p + BitVec.ofNat 32 (4 *
        k2)).extractLsb' 2 10 := by
    intro k1 k2 h1 h2 hne heq; have := congrArg BitVec.toNat heq
    rw [hdIdx k1 h1, hdIdx k2 h2] at this; omega
  have h1 := p2Step_exec cid pc 4 1 s c0 im0 hd1 hload hpc hrel
    (by rw [hi4]; exact isLocalWordAddr_ofs' s.a2p 4 (by omega) hbAl (by decide))
    (by rw [hi4]; exact isCoreStackAddr_ofs' cid s.a1p 4 hdLo (by omega) hdAl (by decide))
  rcases h1 with ⟨c1, im1, he1, him1, hld1, hpc1, hr1⟩
  rw [hi4] at him1 hr1
  have hag1 : imemAgreeOutside im0 im1 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him1]; have := hdIdx 1 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have h2 := p2Step_exec cid (pc + 104) 8 2 _ c1 im1 hd2 hld1 hpc1 hr1
    (by rw [hi8]; exact isLocalWordAddr_ofs' s.a2p 8 (by omega) hbAl (by decide))
    (by rw [hi8]; exact isCoreStackAddr_ofs' cid s.a1p 8 hdLo (by omega) hdAl (by decide))
  rcases h2 with ⟨c2, im2, he2, him2, hld2, hpc2, hr2⟩
  dsimp only at him2 hr2; rw [hi8] at him2 hr2
  have hrb2 : im1.readWord ((s.a2p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) =
      im0.readWord ((s.a2p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) :=
    hag1 _ (by
      have := hbIdx 2 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrp2 : im1.readWord ((s.a1p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) =
      im0.readWord ((s.a1p + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) := by
    rw [him1, readWord_writeWord_ite,
      beq_false_of_ne (hne 2 1 (by decide) (by decide) (by decide))]; rfl
  rw [hrb2, hrp2] at him2 hr2
  have hag2 : imemAgreeOutside im1 im2 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him2]; have := hdIdx 2 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag02 := hag1.trans hag2
  have h3 := p2Step_exec cid (pc +
    208) 12 3 _ c2 im2 hd3 hld2 (by simpa [Nat.add_assoc] using hpc2) hr2
    (by rw [hi12]; exact isLocalWordAddr_ofs' s.a2p 12 (by omega) hbAl (by decide))
    (by rw [hi12]; exact isCoreStackAddr_ofs' cid s.a1p 12 hdLo (by omega) hdAl (by decide))
  rcases h3 with ⟨c3, im3, he3, him3, hld3, hpc3, hr3⟩
  dsimp only at him3 hr3; rw [hi12] at him3 hr3
  have hrb3 : im2.readWord ((s.a2p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) =
      im0.readWord ((s.a2p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) :=
    hag02 _ (by
      have := hbIdx 3 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrp3 : im2.readWord ((s.a1p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) =
      im0.readWord ((s.a1p + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) := by
    rw [him2, readWord_writeWord_ite, beq_false_of_ne (hne 3 2 (by decide) (by decide) (by decide)),
      him1, readWord_writeWord_ite, beq_false_of_ne (hne 3 1 (by decide) (by decide) (by decide))]
    rfl
  rw [hrb3, hrp3] at him3 hr3
  have hag3 : imemAgreeOutside im2 im3 (s.a1p.toNat / 4 + 1) (s.a1p.toNat / 4 + 4) := by
    rw [him3]; have := hdIdx 3 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  refine ⟨c3, im3, (he1.trans he2).trans he3, hld3, hag02.trans hag3, ?_, ?_, ?_,
    by simpa [Nat.add_assoc] using hpc3, hr3⟩
  · rw [h4eq, him3, readWord_writeWord_ite,
      beq_false_of_ne (hne 1 3 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_ite, beq_false_of_ne (hne 1 2 (by decide) (by decide) (by decide)),
      him1, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [h8eq, him3, readWord_writeWord_ite,
      beq_false_of_ne (hne 2 3 (by decide) (by decide) (by decide)),
      him2, readWord_writeWord_ite, beq_self_eq_true]; rfl
  · rw [h12eq, him3, readWord_writeWord_ite, beq_self_eq_true]; rfl

private noncomputable def p1Loop7Dec (cid : CoreId) (pc : Nat) : Bool :=
  p1StepDec cid pc 4 1 && p1StepDec cid (pc + 96) 8 2 && p1StepDec cid (pc + 192) 12 3 &&
  (decodeSLBlock4 cid (pc + 288) 1 == some [(pc + 288, .imm .addi .x10 .x10 (-1), 2)]) &&
  checkBranch4At cid (pc + 290) 0 .x10 .x0 104 2 &&
  p1StepDec cid (pc + 292) 16 0 &&
  (decodeSLBlock4 cid (pc + 388) 2 == some
    [(pc + 388, .imm .addi .x12 .x12 16, 2), (pc + 390, .imm .addi .x11 .x11 16, 2)]) &&
  checkJal4At cid (pc + 392) .x0 (-392) 2

private noncomputable def p2Loop7Dec (cid : CoreId) (pc : Nat) : Bool :=
  p2StepDec cid pc 4 1 && p2StepDec cid (pc + 104) 8 2 && p2StepDec cid (pc + 208) 12 3 &&
  (decodeSLBlock4 cid (pc + 312) 1 == some [(pc + 312, .imm .addi .x10 .x10 (-1), 2)]) &&
  checkBranch4At cid (pc + 314) 0 .x10 .x0 112 2 &&
  p2StepDec cid (pc + 316) 16 0 &&
  (decodeSLBlock4 cid (pc + 420) 2 == some
    [(pc + 420, .imm .addi .x12 .x12 16, 2), (pc + 422, .imm .addi .x11 .x11 16, 2)]) &&
  checkJal4At cid (pc + 424) .x0 (-424) 2

private theorem bv32_sub_back (pc k : Nat) (ofs : Int64) (h1 : k ≤ pc) (h2 : pc < 2 ^ 32)
    (he : (pc - k) % 2 = 0)
    (hk : ofs.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - k)) :
    (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc - k) := by
  have hsub : BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32 = BitVec.ofNat 32 (pc - k) := by
    rw [hk]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hsub]; exact bv32_even_and_not1 he (by omega)

/-- Shared peeled 7-step Pass 1 loop (`C2 0x01cc`, `C3 0x01cc`): computes `bv32Win4Pass` for `j =
    1..7`. -/
private theorem p1Loop7_exec_gen (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdec : p1Loop7Dec cid pc = true) (hpceven : pc % 2 = 0) (hpclt : pc + 400 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hcnt : c0.regs.X10 = 2#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let bs := (readWords im0 c0.regs.X12 8).drop 1
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs
      (List.replicate 7 0#32) c0.regs.X6 c0.regs.X7 c0.gpioMask c0.regs.X5
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (p1Loop7Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded cid imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF (c0.regs.X11 + 4#32) 7 = res.take 7 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 (pc + 394) ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 16#32 ∧
      cF.regs.X12 = c0.regs.X12 + 16#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 7 := by
  unfold p1Loop7Dec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hdec1⟩, hbr⟩, hd4⟩, hptr⟩, hjal⟩
  let s0 : Win4State :=
    ⟨c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4,
     c0.regs.X6, c0.regs.X7, c0.gpioMask, c0.regs.X5,
     c0.regs.X2, c0.regs.X11, c0.regs.X12, 2#32⟩
  have hrel0 : Win4Rel 1 s0 c0 :=
    ⟨hnt, hnp, rfl, rfl, rfl, hcnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hi16 : (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 4) := by decide
  have hbIdx : ∀ k : Nat, k < 8 → ((c0.regs.X12 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X12.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X12 k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 8 → ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X11.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X11 k (by omega) hdAl
  have h104 : (BitVec.ofNat 32 (pc + 288 + 2) + (104 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + 394) := by
    have h1 : (104 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 104 := by decide
    rw [h1, bv32_add_ofNat_step'']
    simpa [Nat.add_assoc] using bv32_even_and_not1 (show (pc + 394) % 2 = 0 by omega) (by omega)
  have hm392 : (BitVec.ofNat 32 (pc + 388 + 4) + (-392 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc := by
    have h1 := bv32_sub_back (pc + 392) 392 (-392) (by omega) (by omega) (by omega) (by decide)
    simpa [Nat.add_assoc] using h1
  -- Iter 1: steps j=1,2,3
  have ha := p1Step3_exec cid pc s0 c0 im0 hd1 hd2 hd3 hload hpc hrel0
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hbAl) (by dsimp only [s0]; exact hdLo)
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hdAl)
    (by dsimp only [s0]; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases ha with ⟨c3, im3, hea, hld3, hag03, hw1, hw2, hw3, hpc3, hr3⟩
  dsimp only [s0] at hag03 hw1 hw2 hw3 hr3
  -- decBeqz (cnt 2 -> 1 != 0, fallthrough pc+292)
  have hb := mulDecBeqz_exec cid (pc + 288) 104 (pc + 394) 0 _ c3 im3 hdec1
    (by simpa [Nat.add_assoc] using hbr) h104 hld3 hpc3 hr3
  rcases hb with ⟨c4, heb, hpc4, hr4⟩
  dsimp only at hpc4 hr4
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) == 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpc4 hr4
  -- Step j=4 (ofs 16, rot 0 -> 1)
  have hc := p1Step_exec cid (pc + 292) 16 0 _ c4 im3 hd4 hld3
    (by simpa [Nat.add_assoc] using hpc4) hr4
    (by rw [hi16]; exact isLocalWordAddr_ofs' c0.regs.X12 16 (by omega) hbAl (by decide))
    (by rw [hi16]; exact isCoreStackAddr_ofs' cid c0.regs.X11 16 hdLo (by omega) hdAl (by decide))
  rcases hc with ⟨c5, im4, hec, him4, hld4, hpc5, hr5⟩
  dsimp only at him4 hr5; rw [hi16] at him4 hr5
  have hrb4 : im3.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag03 _ (by
      have := hbIdx 4 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hrb4] at him4 hr5
  have hag34 : imemAgreeOutside im3 im4 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 +
    8) := by
    rw [him4]; have := hdIdx 4 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03_8 : imemAgreeOutside im0 im3 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h => hag03 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have hag04 : imemAgreeOutside im0 im4 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    hag03_8.trans hag34
  -- ptrJmp (a1 += 16, a2 += 16, j pc)
  have hd := mulPtrJmp_exec cid (pc + 388) (-392) pc 1 _ c5 im4 hptr
    (by simpa [Nat.add_assoc] using hjal) hm392 hld4 (by simpa [Nat.add_assoc] using hpc5) hr5
  rcases hd with ⟨c6, hed, hpc6, hr6⟩
  -- Iter 2: steps j=5,6,7
  have ha1p16 : (c0.regs.X11 + 16#32).toNat = c0.regs.X11.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have ha2p16 : (c0.regs.X12 + 16#32).toNat = c0.regs.X12.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have he := p1Step3_exec cid pc _ c6 im4 hd1 hd2 hd3 hld4 hpc6 hr6
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases he with ⟨c9, im7, hee, hld7, hag47, hw5, hw6, hw7, hpc9, hr9⟩
  -- decBeqz (cnt 1 -> 0 == 0, taken -> pc+394)
  have hf := mulDecBeqz_exec cid (pc + 288) 104 (pc + 394) 0 _ c9 im7 hdec1
    (by simpa [Nat.add_assoc] using hbr) h104 hld7 hpc9 hr9
  rcases hf with ⟨cF, hef, hpcF, hrF⟩
  dsimp only at hpcF hrF
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
    show ((0#32 : BitVec 32) == 0#32) = true from rfl, ↓reduceIte] at hpcF hrF
  -- Rewrite im4 reads of b5, b6, b7 back to im0!
  have hrb5 : im4.readWord ((c0.regs.X12 + 16#32 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 5 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb6 : im4.readWord ((c0.regs.X12 + 16#32 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 6 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb7 : im4.readWord ((c0.regs.X12 + 16#32 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 7 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  dsimp only at hw5 hw6 hw7 hrF
  simp only [hrb5, hrb6, hrb7] at hw5 hw6 hw7 hrF
  have hag47_8 : imemAgreeOutside im4 im7 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h =>
      hag47 idx (by
        dsimp only at ha1p16 ⊢
        rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  -- Read back words 1..4 from im7 via hag47 / him4
  have hcomp := ((((hea.trans heb).trans hec).trans hed).trans hee).trans hef
  have htr : p1Step3Tr pc ++
      [(BitVec.ofNat 32 (pc + 288), .pure), (BitVec.ofNat 32 (pc + 288 + 2), .pure)] ++
      p1StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + 292 + d), .pure)) ++
      [(BitVec.ofNat 32 (pc + 388), .pure), (BitVec.ofNat 32 (pc + 388 + 2), .pure),
       (BitVec.ofNat 32 (pc + 388 + 4), .pure)] ++
      p1Step3Tr pc ++
      [(BitVec.ofNat 32 (pc + 288), .pure), (BitVec.ofNat 32 (pc + 288 + 2), .pure)] =
      p1Loop7Tr pc := by
    simp only [p1Loop7Tr, Nat.add_assoc]
  rw [htr] at hcomp
  rcases hrF with ⟨hntF, hnpF, hspF, ha1F, ha2F, hcntF, _, _, _, _, hx5F, hx6F, hx7F, hgmF⟩
  dsimp only [win4Regs, getSReg, BioRegs.get] at hx5F hx6F hx7F hgmF
  refine ⟨cF, im7, hcomp, hld7, hag04.trans hag47_8, ?_, hntF, hnpF, hpcF, hspF, ha1F, ha2F, hcntF,
    ?_⟩
  · -- Match `readWords im7 (X11 + 4#32) 7 = res.take 7`
    have hw1' : im7.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 1 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 1 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw2' : im7.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 2 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 2 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw3' : im7.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 3 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 3 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw4' : im7.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10) =
        im4.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10) :=
      hag47 _ (Or.inl (by rw [hdIdx 4 (by decide)]; dsimp only; omega))
    rw [hw1] at hw1'; rw [hw2] at hw2'; rw [hw3] at hw3'
    rw [him4, readWord_writeWord_ite, beq_self_eq_true] at hw4'
    simp only [↓reduceIte] at hw4'
    rw [win4_addK] at hw5 hw6 hw7
    simp only [readWords, win4_addK, List.drop_succ_cons, List.drop_zero,
      bv32Win4Pass, List.replicate, List.headD_cons, List.tail_cons, List.take_succ_cons,
        List.take_zero]
    rw [hw1', hw2', hw3', hw4', hw5, hw6, hw7]
  · simp only [readWords, win4_addK, List.drop_succ_cons, List.drop_zero,
      bv32Win4Pass, List.replicate, List.headD_cons, List.tail_cons]
    rw [hx5F, hx6F, hx7F, hgmF]

/-- Shared peeled 7-step Pass 2 loop (`C0 0x0154`, `C2 0x0388`, `C3 0x0388`): computes
    `bv32Win4Pass` for `j = 1..7`. -/
private theorem p2Loop7_exec_gen (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdec : p2Loop7Dec cid pc = true) (hpceven : pc % 2 = 0) (hpclt : pc + 430 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hcnt : c0.regs.X10 = 2#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let bs := (readWords im0 c0.regs.X12 8).drop 1
    let prevs := (readWords im0 c0.regs.X11 8).drop 1
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs prevs
      c0.regs.X6 c0.regs.X7 c0.gpioMask c0.regs.X5
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (p2Loop7Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded cid imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF (c0.regs.X11 + 4#32) 7 = res.take 7 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 (pc + 426) ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 16#32 ∧
      cF.regs.X12 = c0.regs.X12 + 16#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 7 := by
  unfold p2Loop7Dec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hdec1⟩, hbr⟩, hd4⟩, hptr⟩, hjal⟩
  let s0 : Win4State :=
    ⟨c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4,
     c0.regs.X6, c0.regs.X7, c0.gpioMask, c0.regs.X5,
     c0.regs.X2, c0.regs.X11, c0.regs.X12, 2#32⟩
  have hrel0 : Win4Rel 1 s0 c0 :=
    ⟨hnt, hnp, rfl, rfl, rfl, hcnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hi16 : (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 4) := by decide
  have hbIdx : ∀ k : Nat, k < 8 → ((c0.regs.X12 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X12.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X12 k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 8 → ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X11.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X11 k (by omega) hdAl
  have h112 : (BitVec.ofNat 32 (pc + 312 + 2) + (112 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + 426) := by
    have h1 : (112 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 112 := by decide
    rw [h1, bv32_add_ofNat_step'']
    simpa [Nat.add_assoc] using bv32_even_and_not1 (show (pc + 426) % 2 = 0 by omega) (by omega)
  have hm424 : (BitVec.ofNat 32 (pc + 420 + 4) + (-424 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc := by
    have h1 := bv32_sub_back (pc + 424) 424 (-424) (by omega) (by omega) (by omega) (by decide)
    simpa [Nat.add_assoc] using h1
  -- Iter 1: steps j=1,2,3
  have ha := p2Step3_exec cid pc s0 c0 im0 hd1 hd2 hd3 hload hpc hrel0
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hbAl) (by dsimp only [s0]; exact hdLo)
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hdAl)
    (by dsimp only [s0]; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases ha with ⟨c3, im3, hea, hld3, hag03, hw1, hw2, hw3, hpc3, hr3⟩
  dsimp only [s0] at hag03 hw1 hw2 hw3 hr3
  -- decBeqz (cnt 2 -> 1 != 0, fallthrough pc+316)
  have hb := mulDecBeqz_exec cid (pc + 312) 112 (pc + 426) 0 _ c3 im3 hdec1
    (by simpa [Nat.add_assoc] using hbr) h112 hld3 hpc3 hr3
  rcases hb with ⟨c4, heb, hpc4, hr4⟩
  dsimp only at hpc4 hr4
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) == 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpc4 hr4
  -- Step j=4 (ofs 16, rot 0 -> 1)
  have hc := p2Step_exec cid (pc + 316) 16 0 _ c4 im3 hd4 hld3
    (by simpa [Nat.add_assoc] using hpc4) hr4
    (by rw [hi16]; exact isLocalWordAddr_ofs' c0.regs.X12 16 (by omega) hbAl (by decide))
    (by rw [hi16]; exact isCoreStackAddr_ofs' cid c0.regs.X11 16 hdLo (by omega) hdAl (by decide))
  rcases hc with ⟨c5, im4, hec, him4, hld4, hpc5, hr5⟩
  dsimp only at him4 hr5; rw [hi16] at him4 hr5
  have hrb4 : im3.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag03 _ (by
      have := hbIdx 4 (by decide)
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrp4 : im3.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag03 _ (Or.inr (by have := hdIdx 4 (by decide); omega))
  rw [hrb4, hrp4] at him4 hr5
  have hag34 : imemAgreeOutside im3 im4 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 +
    8) := by
    rw [him4]; have := hdIdx 4 (by decide); exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03_8 : imemAgreeOutside im0 im3 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h => hag03 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have hag04 : imemAgreeOutside im0 im4 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    hag03_8.trans hag34
  -- ptrJmp (a1 += 16, a2 += 16, j pc)
  have hd := mulPtrJmp_exec cid (pc + 420) (-424) pc 1 _ c5 im4 hptr
    (by simpa [Nat.add_assoc] using hjal) hm424 hld4 (by simpa [Nat.add_assoc] using hpc5) hr5
  rcases hd with ⟨c6, hed, hpc6, hr6⟩
  -- Iter 2: steps j=5,6,7
  have ha1p16 : (c0.regs.X11 + 16#32).toNat = c0.regs.X11.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have ha2p16 : (c0.regs.X12 + 16#32).toNat = c0.regs.X12.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have he := p2Step3_exec cid pc _ c6 im4 hd1 hd2 hd3 hld4 hpc6 hr6
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases he with ⟨c9, im7, hee, hld7, hag47, hw5, hw6, hw7, hpc9, hr9⟩
  -- decBeqz (cnt 1 -> 0 == 0, taken -> pc+426)
  have hf := mulDecBeqz_exec cid (pc + 312) 112 (pc + 426) 0 _ c9 im7 hdec1
    (by simpa [Nat.add_assoc] using hbr) h112 hld7 hpc9 hr9
  rcases hf with ⟨cF, hef, hpcF, hrF⟩
  dsimp only at hpcF hrF
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
    show ((0#32 : BitVec 32) == 0#32) = true from rfl, ↓reduceIte] at hpcF hrF
  -- Rewrite im4 reads of b5..b7 AND prev5..prev7 back to im0!
  have hrb5 : im4.readWord ((c0.regs.X12 + 16#32 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 5 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb6 : im4.readWord ((c0.regs.X12 + 16#32 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 6 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb7 : im4.readWord ((c0.regs.X12 + 16#32 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag04 _ (by
      rw [hbIdx 7 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hag03_5 : imemAgreeOutside im0 im3 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 5) :=
    fun idx h => hag03 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have hag04_5 : imemAgreeOutside im0 im4 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 5) :=
    hag03_5.trans (by
      rw [him4]
      have := hdIdx 4 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hrp5 : im4.readWord ((c0.regs.X11 + 16#32 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag04_5 _ (Or.inr (by rw [hdIdx 5 (by decide)]; omega))
  have hrp6 : im4.readWord ((c0.regs.X11 + 16#32 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag04_5 _ (Or.inr (by rw [hdIdx 6 (by decide)]; omega))
  have hrp7 : im4.readWord ((c0.regs.X11 + 16#32 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag04_5 _ (Or.inr (by rw [hdIdx 7 (by decide)]; omega))
  dsimp only at hw5 hw6 hw7 hrF
  simp only [hrb5, hrb6, hrb7, hrp5, hrp6, hrp7] at hw5 hw6 hw7 hrF
  have hag47_8 : imemAgreeOutside im4 im7 (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h =>
      hag47 idx (by
        dsimp only at ha1p16 ⊢
        rcases h with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  have hcomp := ((((hea.trans heb).trans hec).trans hed).trans hee).trans hef
  have htr : p2Step3Tr pc ++
      [(BitVec.ofNat 32 (pc + 312), .pure), (BitVec.ofNat 32 (pc + 312 + 2), .pure)] ++
      p2StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + 316 + d), .pure)) ++
      [(BitVec.ofNat 32 (pc + 420), .pure), (BitVec.ofNat 32 (pc + 420 + 2), .pure),
       (BitVec.ofNat 32 (pc + 420 + 4), .pure)] ++
      p2Step3Tr pc ++
      [(BitVec.ofNat 32 (pc + 312), .pure), (BitVec.ofNat 32 (pc + 312 + 2), .pure)] =
      p2Loop7Tr pc := by
    simp only [p2Loop7Tr, Nat.add_assoc]
  rw [htr] at hcomp
  rcases hrF with ⟨hntF, hnpF, hspF, ha1F, ha2F, hcntF, _, _, _, _, hx5F, hx6F, hx7F, hgmF⟩
  dsimp only [win4Regs, getSReg, BioRegs.get] at hx5F hx6F hx7F hgmF
  refine ⟨cF, im7, hcomp, hld7, hag04.trans hag47_8, ?_, hntF, hnpF, hpcF, hspF, ha1F, ha2F, hcntF,
    ?_⟩
  · have hw1' : im7.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 1 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 1 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw2' : im7.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 2 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 2 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw3' : im7.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) =
        im3.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) := by
      rw [hag47 _ (Or.inl (by rw [hdIdx 3 (by decide)]; dsimp only; omega)), him4,
        readWord_writeWord_ite,
        beq_false_of_ne (by
          intro h
          have := congrArg BitVec.toNat h
          rw [hdIdx 3 (by decide), hdIdx 4 (by decide)] at this
          omega)]
      rfl
    have hw4' : im7.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10) =
        im4.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10) :=
      hag47 _ (Or.inl (by rw [hdIdx 4 (by decide)]; dsimp only; omega))
    rw [hw1] at hw1'; rw [hw2] at hw2'; rw [hw3] at hw3'
    rw [him4, readWord_writeWord_ite, beq_self_eq_true] at hw4'
    simp only [↓reduceIte] at hw4'
    rw [win4_addK] at hw5 hw6 hw7
    simp only [readWords, win4_addK, List.drop_succ_cons, List.drop_zero,
      bv32Win4Pass, List.headD_cons, List.tail_cons, List.take_succ_cons, List.take_zero]
    rw [hw1', hw2', hw3', hw4', hw5, hw6, hw7]
  · simp only [readWords, win4_addK, List.drop_succ_cons, List.drop_zero,
      bv32Win4Pass, List.headD_cons, List.tail_cons]
    rw [hx5F, hx6F, hx7F, hgmF]

/-! ## 5. Core 1 4×-Unrolled 8-Step Loops (`0x023c`, `0x03ec`) & Public Exports -/

private noncomputable def p1Loop8Dec (cid : CoreId) (pc : Nat) : Bool :=
  p1StepDec cid pc 0 0 && p1StepDec cid (pc + 96) 4 1 &&
  p1StepDec cid (pc + 192) 8 2 && p1StepDec cid (pc + 288) 12 3 &&
  (decodeSLBlock4 cid (pc + 384) 3 == some
    [(pc + 384, .imm .addi .x12 .x12 16, 2), (pc + 386, .imm .addi .x11 .x11 16, 2),
     (pc + 388, .imm .addi .x10 .x10 (-1), 4)]) &&
  checkBranch4At cid (pc + 392) 1 .x10 .x0 (-392) 4

private noncomputable def p2Loop8Dec (cid : CoreId) (pc : Nat) : Bool :=
  p2StepDec cid pc 0 0 && p2StepDec cid (pc + 104) 4 1 &&
  p2StepDec cid (pc + 208) 8 2 && p2StepDec cid (pc + 312) 12 3 &&
  (decodeSLBlock4 cid (pc + 416) 3 == some
    [(pc + 416, .imm .addi .x12 .x12 16, 2), (pc + 418, .imm .addi .x11 .x11 16, 2),
     (pc + 420, .imm .addi .x10 .x10 (-1), 4)]) &&
  checkBranch4At cid (pc + 424) 1 .x10 .x0 (-424) 4

private theorem p1Step4_exec (cid : CoreId) (pc : Nat) (s : Win4State) (c0 : BioCoreState) (im0
    : Imem)
    (hdec : p1Loop8Dec cid pc = true) (hpceven : pc % 2 = 0) (hpclt : pc + 400 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel 0 s c0)
    (hbHi : s.a2p.toNat + 16 ≤ 0x1000) (hbAl : s.a2p.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ s.a1p.toNat) (hdHi : s.a1p.toNat + 16 ≤
      0x1000) (hdAl : s.a1p.toNat % 4 = 0)
    (hdisj : s.a1p.toNat / 4 + 4 ≤ s.a2p.toNat / 4 ∨ s.a2p.toNat / 4 + 4 ≤ s.a1p.toNat / 4) :
    let b0 := im0.readWord (s.a2p.extractLsb' 2 10)
    let b1 := im0.readWord ((s.a2p + 4#32).extractLsb' 2 10)
    let b2 := im0.readWord ((s.a2p + 8#32).extractLsb' 2 10)
    let b3 := im0.readWord ((s.a2p + 12#32).extractLsb' 2 10)
    let st0 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b0 0#32 s.w0 s.w1 s.w2 s.w3
    let st1 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b1 0#32 st0.2.1 st0.2.2.1 st0.2.2.2.1 st0.2.2.2.2
    let st2 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b2 0#32 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    let st3 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b3 0#32 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2
    ∃ (cF : BioCoreState) (im4 : Imem),
      CoreIoExec cid (p1Step4Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = im4) ∧
      coreImemLoaded cid im4 ∧
      imemAgreeOutside im0 im4 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) ∧
      readWords im4 s.a1p 4 = [st0.1, st1.1, st2.1, st3.1] ∧
      cF.pc = (if (s.cnt + 0xffffffff#32 != 0#32) then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc +
        396)) ∧
      Win4Rel 0 { s with w0 := st3.2.1, w1 := st3.2.2.1, w2 := st3.2.2.2.1, w3 := st3.2.2.2.2,
                         a1p := s.a1p + 16#32, a2p := s.a2p + 16#32, cnt :=
                           s.cnt + 0xffffffff#32 } cF := by
  unfold p1Loop8Dec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hdt⟩, hbr⟩
  have hi0 : (0 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 0) := by decide
  have hbIdx : ∀ k : Nat, k < 4 → ((s.a2p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a2p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a2p k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 4 → ((s.a1p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a1p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a1p k (by omega) hdAl
  have hm392 : (BitVec.ofNat 32 (pc + 384 + 8) + (-392 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc := by
    have h1 := bv32_sub_back (pc + 392) 392 (-392) (by omega) (by omega) (by omega) (by decide)
    simpa [Nat.add_assoc] using h1
  have h0 := p1Step_exec cid pc 0 0 s c0 im0 hd0 hload hpc hrel
    (by rw [hi0]; exact isLocalWordAddr_ofs' s.a2p 0 (by omega) hbAl (by decide))
    (by rw [hi0]; exact isCoreStackAddr_ofs' cid s.a1p 0 hdLo (by omega) hdAl (by decide))
  rcases h0 with ⟨c1, im1, he0, him1, hld1, hpc1, hr1⟩
  simp only [hi0, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at him1 hr1
  rcases hst0 : bv32Win4Step s.a0 s.a1 s.a2 s.a3 (im0.readWord (s.a2p.extractLsb' 2 10)) 0#32
      s.w0 s.w1 s.w2 s.w3 with ⟨o0, u00, u01, u02, u03⟩
  rw [hst0] at him1 hr1
  have hag01 : imemAgreeOutside im0 im1 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) := by
    rw [him1]; have := hdIdx 0 (by decide); rw [BitVec.add_zero] at this
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have h13 := p1Step3_exec cid (pc + 96) _ c1 im1 hd1 (by simpa [Nat.add_assoc] using hd2)
    (by simpa [Nat.add_assoc] using hd3) hld1 hpc1 hr1
    (by dsimp only; omega) (by dsimp only; exact hbAl) (by dsimp only; exact hdLo)
    (by dsimp only; omega) (by dsimp only; exact hdAl)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h13 with ⟨c4, im4, he13, hld4, hag14, hw1, hw2, hw3, hpc4, hr4⟩
  have hrb1 : im1.readWord ((s.a2p + 4#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 4#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 1 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb2 : im1.readWord ((s.a2p + 8#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 8#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 2 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb3 : im1.readWord ((s.a2p + 12#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 12#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 3 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  dsimp only at hw1 hw2 hw3 hr4
  simp only [hrb1, hrb2, hrb3] at hw1 hw2 hw3 hr4
  have htail := mulC1Tail_exec cid (pc + 384) (-392) pc 0 _ c4 im4 hdt
    (by simpa [Nat.add_assoc] using hbr) hm392 hld4 (by simpa [Nat.add_assoc] using hpc4) hr4
  rcases htail with ⟨cF, het, hpcF, hrF⟩
  have hag14_4 : imemAgreeOutside im1 im4 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) :=
    fun idx h =>
      hag14 idx (by dsimp only; rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by
        omega))
  have hcomp := (he0.trans he13).trans het
  have htr : p1StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)) ++
      p1Step3Tr (pc + 96) ++
      [(BitVec.ofNat 32 (pc + 384), .pure), (BitVec.ofNat 32 (pc + 384 + 2), .pure),
       (BitVec.ofNat 32 (pc + 384 + 4), .pure), (BitVec.ofNat 32 (pc + 384 + 8), .pure)] =
      p1Step4Tr pc := by
    simp only [p1Step4Tr, p1Step3Tr, List.append_assoc, Nat.add_assoc]; rfl
  rw [htr] at hcomp
  have hw0 : im4.readWord (s.a1p.extractLsb' 2 10) = im1.readWord (s.a1p.extractLsb' 2 10) :=
    hag14 _ (Or.inl (by
      have := hdIdx 0 (by decide)
      rw [BitVec.add_zero] at this
      dsimp only
      omega))
  rw [him1, readWord_writeWord_ite, beq_self_eq_true] at hw0
  simp only [↓reduceIte] at hw0
  dsimp only
  simp only [hst0]
  refine ⟨cF, im4, hcomp, hld4, hag01.trans hag14_4, ?_, by simpa [Nat.add_assoc] using hpcF, hrF⟩
  simp only [readWords, win4_addK]
  rw [hw0, hw1, hw2, hw3]

private theorem p2Step4_exec (cid : CoreId) (pc : Nat) (s : Win4State) (c0 : BioCoreState) (im0
    : Imem)
    (hdec : p2Loop8Dec cid pc = true) (hpceven : pc % 2 = 0) (hpclt : pc + 432 < 2 ^ 32)
    (hload : coreImemLoaded cid im0) (hpc : c0.pc = BitVec.ofNat 32 pc) (hrel : Win4Rel 0 s c0)
    (hbHi : s.a2p.toNat + 16 ≤ 0x1000) (hbAl : s.a2p.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ s.a1p.toNat) (hdHi : s.a1p.toNat + 16 ≤
      0x1000) (hdAl : s.a1p.toNat % 4 = 0)
    (hdisj : s.a1p.toNat / 4 + 4 ≤ s.a2p.toNat / 4 ∨ s.a2p.toNat / 4 + 4 ≤ s.a1p.toNat / 4) :
    let b0 := im0.readWord (s.a2p.extractLsb' 2 10)
    let b1 := im0.readWord ((s.a2p + 4#32).extractLsb' 2 10)
    let b2 := im0.readWord ((s.a2p + 8#32).extractLsb' 2 10)
    let b3 := im0.readWord ((s.a2p + 12#32).extractLsb' 2 10)
    let pr0 := im0.readWord (s.a1p.extractLsb' 2 10)
    let pr1 := im0.readWord ((s.a1p + 4#32).extractLsb' 2 10)
    let pr2 := im0.readWord ((s.a1p + 8#32).extractLsb' 2 10)
    let pr3 := im0.readWord ((s.a1p + 12#32).extractLsb' 2 10)
    let st0 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b0 pr0 s.w0 s.w1 s.w2 s.w3
    let st1 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b1 pr1 st0.2.1 st0.2.2.1 st0.2.2.2.1 st0.2.2.2.2
    let st2 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b2 pr2 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
    let st3 := bv32Win4Step s.a0 s.a1 s.a2 s.a3 b3 pr3 st2.2.1 st2.2.2.1 st2.2.2.2.1 st2.2.2.2.2
    ∃ (cF : BioCoreState) (im4 : Imem),
      CoreIoExec cid (p2Step4Tr pc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = im4) ∧
      coreImemLoaded cid im4 ∧
      imemAgreeOutside im0 im4 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) ∧
      readWords im4 s.a1p 4 = [st0.1, st1.1, st2.1, st3.1] ∧
      cF.pc = (if (s.cnt + 0xffffffff#32 != 0#32) then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc +
        428)) ∧
      Win4Rel 0 { s with w0 := st3.2.1, w1 := st3.2.2.1, w2 := st3.2.2.2.1, w3 := st3.2.2.2.2,
                         a1p := s.a1p + 16#32, a2p := s.a2p + 16#32, cnt :=
                           s.cnt + 0xffffffff#32 } cF := by
  unfold p2Loop8Dec at hdec
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hdt⟩, hbr⟩
  have hi0 : (0 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 0) := by decide
  have hbIdx : ∀ k : Nat, k < 4 → ((s.a2p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a2p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a2p k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 4 → ((s.a1p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    s.a1p.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs s.a1p k (by omega) hdAl
  have hm424 : (BitVec.ofNat 32 (pc + 416 + 8) + (-424 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc := by
    have h1 := bv32_sub_back (pc + 424) 424 (-424) (by omega) (by omega) (by omega) (by decide)
    simpa [Nat.add_assoc] using h1
  have h0 := p2Step_exec cid pc 0 0 s c0 im0 hd0 hload hpc hrel
    (by rw [hi0]; exact isLocalWordAddr_ofs' s.a2p 0 (by omega) hbAl (by decide))
    (by rw [hi0]; exact isCoreStackAddr_ofs' cid s.a1p 0 hdLo (by omega) hdAl (by decide))
  rcases h0 with ⟨c1, im1, he0, him1, hld1, hpc1, hr1⟩
  simp only [hi0, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at him1 hr1
  rcases hst0 : bv32Win4Step s.a0 s.a1 s.a2 s.a3 (im0.readWord (s.a2p.extractLsb' 2 10))
      (im0.readWord (s.a1p.extractLsb' 2 10)) s.w0 s.w1 s.w2 s.w3 with ⟨o0, u00, u01, u02, u03⟩
  rw [hst0] at him1 hr1
  have hag01_1 : imemAgreeOutside im0 im1 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 1) := by
    rw [him1]; have := hdIdx 0 (by decide); rw [BitVec.add_zero] at this
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag01 : imemAgreeOutside im0 im1 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) :=
    fun idx h => hag01_1 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have h13 := p2Step3_exec cid (pc + 104) _ c1 im1 hd1 (by simpa [Nat.add_assoc] using hd2)
    (by simpa [Nat.add_assoc] using hd3) hld1 hpc1 hr1
    (by dsimp only; omega) (by dsimp only; exact hbAl) (by dsimp only; exact hdLo)
    (by dsimp only; omega) (by dsimp only; exact hdAl)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h13 with ⟨c4, im4, he13, hld4, hag14, hw1, hw2, hw3, hpc4, hr4⟩
  have hrb1 : im1.readWord ((s.a2p + 4#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 4#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 1 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb2 : im1.readWord ((s.a2p + 8#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 8#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 2 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb3 : im1.readWord ((s.a2p + 12#32).extractLsb' 2 10) =
      im0.readWord ((s.a2p + 12#32).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 3 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrp1 : im1.readWord ((s.a1p + 4#32).extractLsb' 2 10) = im0.readWord ((s.a1p +
    4#32).extractLsb' 2 10) :=
    hag01_1 _ (Or.inr (by rw [hdIdx 1 (by decide)]; omega))
  have hrp2 : im1.readWord ((s.a1p + 8#32).extractLsb' 2 10) = im0.readWord ((s.a1p +
    8#32).extractLsb' 2 10) :=
    hag01_1 _ (Or.inr (by rw [hdIdx 2 (by decide)]; omega))
  have hrp3 : im1.readWord ((s.a1p + 12#32).extractLsb' 2 10) = im0.readWord ((s.a1p +
    12#32).extractLsb' 2 10) :=
    hag01_1 _ (Or.inr (by rw [hdIdx 3 (by decide)]; omega))
  dsimp only at hw1 hw2 hw3 hr4
  simp only [hrb1, hrb2, hrb3, hrp1, hrp2, hrp3] at hw1 hw2 hw3 hr4
  have htail := mulC1Tail_exec cid (pc + 416) (-424) pc 0 _ c4 im4 hdt
    (by simpa [Nat.add_assoc] using hbr) hm424 hld4 (by simpa [Nat.add_assoc] using hpc4) hr4
  rcases htail with ⟨cF, het, hpcF, hrF⟩
  have hag14_4 : imemAgreeOutside im1 im4 (s.a1p.toNat / 4) (s.a1p.toNat / 4 + 4) :=
    fun idx h =>
      hag14 idx (by dsimp only; rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by
        omega))
  have hcomp := (he0.trans he13).trans het
  have htr : p2StepOffsets.map (fun d => (BitVec.ofNat 32 (pc + d), .pure)) ++
      p2Step3Tr (pc + 104) ++
      [(BitVec.ofNat 32 (pc + 416), .pure), (BitVec.ofNat 32 (pc + 416 + 2), .pure),
       (BitVec.ofNat 32 (pc + 416 + 4), .pure), (BitVec.ofNat 32 (pc + 416 + 8), .pure)] =
      p2Step4Tr pc := by
    simp only [p2Step4Tr, p2Step3Tr, List.append_assoc, Nat.add_assoc]; rfl
  rw [htr] at hcomp
  have hw0 : im4.readWord (s.a1p.extractLsb' 2 10) = im1.readWord (s.a1p.extractLsb' 2 10) :=
    hag14 _ (Or.inl (by
      have := hdIdx 0 (by decide)
      rw [BitVec.add_zero] at this
      dsimp only
      omega))
  rw [him1, readWord_writeWord_ite, beq_self_eq_true] at hw0
  simp only [↓reduceIte] at hw0
  dsimp only
  simp only [hst0]
  refine ⟨cF, im4, hcomp, hld4, hag01.trans hag14_4, ?_, by simpa [Nat.add_assoc] using hpcF, hrF⟩
  simp only [readWords, win4_addK]
  rw [hw0, hw1, hw2, hw3]

-- Fast concrete `by decide` checks for all 4 cores' `fe_mul` loops!
private theorem p1Loop7_dec_c2 : p1Loop7Dec 2 0x01cc = true := rfl
private theorem p1Loop7_dec_c3 : p1Loop7Dec 3 0x01cc = true := rfl
private theorem p2Loop7_dec_c0 : p2Loop7Dec 0 0x0154 = true := rfl
private theorem p2Loop7_dec_c2 : p2Loop7Dec 2 0x0388 = true := rfl
private theorem p2Loop7_dec_c3 : p2Loop7Dec 3 0x0388 = true := rfl
private theorem p1Loop8_dec_c1 : p1Loop8Dec 1 0x023c = true := rfl
private theorem p2Loop8_dec_c1 : p2Loop8Dec 1 0x03ec = true := rfl
private theorem j0Tail_dec_c2 :
    decodeSLBlock4 2 0x0540 8 = some (j0TailAOps 0x0540) ∧
    decodeSLBlock4 2 (0x0540 + 26) 8 = some (j0TailBOps (0x0540 + 26)) ∧
    checkJalr4At 2 (0x0540 + 50) .x13 = true := ⟨rfl, rfl, rfl⟩
private theorem j0Tail_dec_c3 :
    decodeSLBlock4 3 0x0544 8 = some (j0TailAOps 0x0544) ∧
    decodeSLBlock4 3 (0x0544 + 26) 8 = some (j0TailBOps (0x0544 + 26)) ∧
    checkJalr4At 3 (0x0544 + 50) .x13 = true := ⟨rfl, rfl, rfl⟩

public section

/-- **Shared Peeled 7-Step Pass 1 Loop (`C2 0x01cc`, `C3 0x01cc`, Zero-Kraken-TCB).** -/
theorem p1Loop7_exec (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 0x01cc) (hcnt : c0.regs.X10 = 2#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let bs := (readWords im0 c0.regs.X12 8).drop 1
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs
      (List.replicate 7 0#32) c0.regs.X6 c0.regs.X7 c0.gpioMask c0.regs.X5
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (p1Loop7Tr 0x01cc) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded cid imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF (c0.regs.X11 + 4#32) 7 = res.take 7 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 0x0356 ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 16#32 ∧
      cF.regs.X12 = c0.regs.X12 + 16#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 7 := by
  have hdec : p1Loop7Dec cid 0x01cc = true := by
    rcases hcid with rfl | rfl; exact p1Loop7_dec_c2; exact p1Loop7_dec_c3
  exact p1Loop7_exec_gen cid 0x01cc c0 im0 hdec (by decide) (by decide) hload hnt hnp hpc hcnt
    hbHi hbAl hdLo hdHi hdAl hdisj

/-- **Shared Peeled 7-Step Pass 2 Loop (`C0 0x0154`, `C2 0x0388`, `C3 0x0388`, Zero-Kraken-TCB).**
    -/
theorem p2Loop7_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (if cid = 0 then 0x0154 else 0x0388)) (hcnt : c0.regs.X10 = 2#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let base := if cid = 0 then 0x0154 else 0x0388
    let bs := (readWords im0 c0.regs.X12 8).drop 1
    let prevs := (readWords im0 c0.regs.X11 8).drop 1
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs prevs
      c0.regs.X6 c0.regs.X7 c0.gpioMask c0.regs.X5
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (p2Loop7Tr base) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded cid imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4 + 1) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF (c0.regs.X11 + 4#32) 7 = res.take 7 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 (base + 426) ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 16#32 ∧
      cF.regs.X12 = c0.regs.X12 + 16#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 7 := by
  have hdec : p2Loop7Dec cid (if cid = 0 then 0x0154 else 0x0388) = true ∧
      (if cid = 0 then 0x0154 else 0x0388) % 2 = 0 ∧
      (if cid = 0 then 0x0154 else 0x0388) + 430 < 2 ^ 32 := by
    rcases hcid with rfl | rfl | rfl
    · exact ⟨p2Loop7_dec_c0, by decide, by decide⟩
    · exact ⟨p2Loop7_dec_c2, by decide, by decide⟩
    · exact ⟨p2Loop7_dec_c3, by decide, by decide⟩
  exact p2Loop7_exec_gen cid _ c0 im0 hdec.1 hdec.2.1 hdec.2.2 hload hnt hnp hpc hcnt
    hbHi hbAl hdLo hdHi hdAl hdisj

/-- **Shared `.Lmul_j0_tail` (`C2 0x0540`, `C3 0x0544`, Zero-Kraken-TCB).** -/
theorem j0Tail_exec_c23 (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (if cid = 2 then 0x0540 else 0x0544)) :
    let base := if cid = 2 then 0x0540 else 0x0544
    let (u0, c1) := bv32WmacPP c0.regs.X9 c0.eventMask 0#32 c0.regs.X1
    let (u1, c2) := bv32WmacPP c0.regs.X3 c0.eventMask 0#32 c1
    let (u2, u3) := bv32WmacPP c0.regs.X4 c0.eventMask 0#32 c2
    ∃ c2s : BioCoreState,
      CoreIoExec cid (j0TailOffsets.map (fun d => (BitVec.ofNat 32 (base + d), .pure)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c2s ∧ im = im0) ∧
      c2s.trapped = false ∧ c2s.pendingWb = none ∧
      c2s.pc = (c0.regs.X13 &&& ~~~1#32) ∧
      c2s.regs.X2 = c0.regs.X2 ∧ c2s.regs.X11 = c0.regs.X11 ∧ c2s.regs.X12 = c0.regs.X12 ∧
      c2s.regs.X10 = 2#32 ∧ c2s.regs.X8 = c0.regs.X8 ∧ c2s.regs.X9 = c0.regs.X9 ∧
      c2s.regs.X3 = c0.regs.X3 ∧ c2s.regs.X4 = c0.regs.X4 ∧
      c2s.regs.X6 = u0 ∧ c2s.regs.X7 = u1 ∧ c2s.gpioMask = u2 ∧ c2s.regs.X5 = u3 := by
  have hd : let b := if cid = 2 then 0x0540 else 0x0544
      decodeSLBlock4 cid b 8 = some (j0TailAOps b) ∧
      decodeSLBlock4 cid (b + 26) 8 = some (j0TailBOps (b + 26)) ∧
      checkJalr4At cid (b + 50) .x13 = true := by
    rcases hcid with rfl | rfl; exact j0Tail_dec_c2; exact j0Tail_dec_c3
  rcases j0Tail_exec cid _ c0 im0 hd.1 hd.2.1 hd.2.2 hload hnt hnp hpc with ⟨c2s, he, hpc', hr⟩
  rcases hr with ⟨hnt', hnp', hx2, hx11, hx12, hx10, hx8, hx9, hx3, hx4, hw0, hw1, hw2, hw3⟩
  exact ⟨c2s, he, hnt', hnp', hpc', hx2, hx11, hx12, hx10, hx8, hx9, hx3, hx4, hw0, hw1, hw2, hw3⟩

/-- **Core 1 8-Step Pass 1 Loop (`C1 0x023c`, Zero-Kraken-TCB).** -/
theorem p1Loop8_exec_c1 (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 0x023c) (hcnt : c0.regs.X10 = 2#32)
    (hwz : c0.regs.X5 = 0#32 ∧ c0.regs.X6 = 0#32 ∧ c0.regs.X7 = 0#32 ∧ c0.gpioMask = 0#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase 1 ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let bs := readWords im0 c0.regs.X12 8
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs
      (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 1 (p1Loop8Tr 0x023c) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded 1 imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF c0.regs.X11 8 = res.take 8 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 0x03c8 ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 32#32 ∧
      cF.regs.X12 = c0.regs.X12 + 32#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 8 := by
  let s0 : Win4State :=
    ⟨c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4, 0#32, 0#32, 0#32, 0#32,
     c0.regs.X2, c0.regs.X11, c0.regs.X12, 2#32⟩
  have hrel0 : Win4Rel 0 s0 c0 :=
    ⟨hnt, hnp, rfl, rfl, rfl, hcnt, rfl, rfl, rfl, rfl, hwz.1, hwz.2.1, hwz.2.2.1, hwz.2.2.2⟩
  have h1 := p1Step4_exec 1 0x023c s0 c0 im0 p1Loop8_dec_c1 (by decide) (by decide) hload hpc hrel0
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hbAl) (by dsimp only [s0]; exact hdLo)
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hdAl)
    (by dsimp only [s0]; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h1 with ⟨c1, im1, he1, hld1, hag01, hw03, hpc1, hr1⟩
  dsimp only [s0] at hpc1 hr1 hag01 hw03
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) != 0#32) = true from rfl, ↓reduceIte] at hpc1 hr1
  have ha1p16 : (c0.regs.X11 + 16#32).toNat = c0.regs.X11.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have ha2p16 : (c0.regs.X12 + 16#32).toNat = c0.regs.X12.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have h2 := p1Step4_exec 1 0x023c _ c1 im1 p1Loop8_dec_c1 (by decide) (by decide) hld1 hpc1 hr1
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h2 with ⟨cF, imF, he2, hldF, hag12, hw47, hpcF, hrF⟩
  dsimp only at hpcF hrF hag12 hw47
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
    show ((0#32 : BitVec 32) != 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpcF hrF
  have hbIdx : ∀ k : Nat, k < 8 → ((c0.regs.X12 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X12.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X12 k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 8 → ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X11.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X11 k (by omega) hdAl
  have hrb4 : im1.readWord ((c0.regs.X12 + 16#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 4 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb5 : im1.readWord ((c0.regs.X12 + 16#32 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 5 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb6 : im1.readWord ((c0.regs.X12 + 16#32 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 6 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb7 : im1.readWord ((c0.regs.X12 + 16#32 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 7 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  rw [hrb4, hrb5, hrb6, hrb7] at hw47 hrF
  have hag01_8 : imemAgreeOutside im0 im1 (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h => hag01 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have hag12_8 : imemAgreeOutside im1 imF (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h =>
      hag12 idx (by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hw03' : readWords imF c0.regs.X11 4 = readWords im1 c0.regs.X11 4 := by
    simp only [readWords, win4_addK]
    have r0 : imF.readWord (c0.regs.X11.extractLsb' 2 10) =
      im1.readWord (c0.regs.X11.extractLsb' 2 10) :=
      hag12 _ (Or.inl (by have := hdIdx 0 (by decide); rw [BitVec.add_zero] at this; omega))
    have r1 : imF.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      4#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 1 (by decide)]; omega))
    have r2 : imF.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      8#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 2 (by decide)]; omega))
    have r3 : imF.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      12#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 3 (by decide)]; omega))
    rw [r0, r1, r2, r3]
  have hsplit8 : readWords imF c0.regs.X11 8 = readWords imF c0.regs.X11 4 ++
    readWords imF (c0.regs.X11 + 16#32) 4 := by
    simp only [readWords, win4_addK, List.cons_append, List.nil_append]
  rcases hrF with ⟨hntF, hnpF, hspF, ha1F, ha2F, hcntF, _, _, _, _, hx5F, hx6F, hx7F, hgmF⟩
  dsimp only [win4Regs, getSReg, BioRegs.get] at hx5F hx6F hx7F hgmF
  refine ⟨cF, imF, he1.trans he2, hldF, hag01_8.trans hag12_8, ?_, hntF, hnpF, hpcF, hspF,
    by rw [ha1F]; exact win4_addK c0.regs.X11 16 16,
    by rw [ha2F]; exact win4_addK c0.regs.X12 16 16, hcntF, ?_⟩
  · rw [hsplit8, hw03', hw03, hw47]
    simp only [readWords, win4_addK, bv32Win4Pass, List.replicate, List.headD_cons, List.tail_cons,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  · simp only [readWords, win4_addK, bv32Win4Pass, List.replicate, List.headD_cons, List.tail_cons,
      List.drop_succ_cons, List.drop_zero]
    rw [hx5F, hx6F, hx7F, hgmF]

/-- **Core 1 8-Step Pass 2 Loop (`C1 0x03ec`, Zero-Kraken-TCB).** -/
theorem p2Loop8_exec_c1 (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 0x03ec) (hcnt : c0.regs.X10 = 2#32)
    (hwz : c0.regs.X5 = 0#32 ∧ c0.regs.X6 = 0#32 ∧ c0.regs.X7 = 0#32 ∧ c0.gpioMask = 0#32)
    (hbHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X12.toNat % 4 = 0)
    (hdLo : coreStackBase 1 ≤ c0.regs.X11.toNat) (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X11.toNat % 4 = 0)
    (hdisj : c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let bs := readWords im0 c0.regs.X12 8
    let prevs := readWords im0 c0.regs.X11 8
    let res := bv32Win4Pass c0.regs.X8 c0.regs.X9 c0.regs.X3 c0.regs.X4 bs prevs 0#32 0#32 0#32 0#32
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 1 (p2Loop8Tr 0x03ec) (fun c im => c = c0 ∧ im = im0) (fun c im =>
        c = cF ∧ im = imF) ∧
      coreImemLoaded 1 imF ∧
      imemAgreeOutside im0 imF (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) ∧
      readWords imF c0.regs.X11 8 = res.take 8 ∧
      cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = BitVec.ofNat 32 0x0598 ∧
      cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X11 = c0.regs.X11 + 32#32 ∧
      cF.regs.X12 = c0.regs.X12 + 32#32 ∧ cF.regs.X10 = 0#32 ∧
      [cF.regs.X5, cF.regs.X6, cF.regs.X7, cF.gpioMask] = res.drop 8 := by
  let s0 : Win4State :=
    ⟨c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4, 0#32, 0#32, 0#32, 0#32,
     c0.regs.X2, c0.regs.X11, c0.regs.X12, 2#32⟩
  have hrel0 : Win4Rel 0 s0 c0 :=
    ⟨hnt, hnp, rfl, rfl, rfl, hcnt, rfl, rfl, rfl, rfl, hwz.1, hwz.2.1, hwz.2.2.1, hwz.2.2.2⟩
  have h1 := p2Step4_exec 1 0x03ec s0 c0 im0 p2Loop8_dec_c1 (by decide) (by decide) hload hpc hrel0
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hbAl) (by dsimp only [s0]; exact hdLo)
    (by dsimp only [s0]; omega) (by dsimp only [s0]; exact hdAl)
    (by dsimp only [s0]; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h1 with ⟨c1, im1, he1, hld1, hag01, hw03, hpc1, hr1⟩
  dsimp only [s0] at hpc1 hr1 hag01 hw03
  simp only [show (2#32 : BitVec 32) + 0xffffffff#32 = 1#32 from rfl,
    show ((1#32 : BitVec 32) != 0#32) = true from rfl, ↓reduceIte] at hpc1 hr1
  have ha1p16 : (c0.regs.X11 + 16#32).toNat = c0.regs.X11.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have ha2p16 : (c0.regs.X12 + 16#32).toNat = c0.regs.X12.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 from rfl]; omega
  have h2 := p2Step4_exec 1 0x03ec _ c1 im1 p2Loop8_dec_c1 (by decide) (by decide) hld1 hpc1 hr1
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  rcases h2 with ⟨cF, imF, he2, hldF, hag12, hw47, hpcF, hrF⟩
  dsimp only at hpcF hrF hag12 hw47
  simp only [show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
    show ((0#32 : BitVec 32) != 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpcF hrF
  have hbIdx : ∀ k : Nat, k < 8 → ((c0.regs.X12 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X12.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X12 k (by omega) hbAl
  have hdIdx : ∀ k : Nat, k < 8 → ((c0.regs.X11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat =
    c0.regs.X11.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs c0.regs.X11 k (by omega) hdAl
  have hrb4 : im1.readWord ((c0.regs.X12 + 16#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag01 _ (by
      rw [hbIdx 4 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb5 : im1.readWord ((c0.regs.X12 + 16#32 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 5 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb6 : im1.readWord ((c0.regs.X12 + 16#32 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 6 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrb7 : im1.readWord ((c0.regs.X12 + 16#32 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X12 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]
    exact hag01 _ (by
      rw [hbIdx 7 (by decide)]
      rcases hdisj with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
  have hrp4 : im1.readWord ((c0.regs.X11 + 16#32).extractLsb' 2 10) = im0.readWord ((c0.regs.X11 +
    BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) :=
    hag01 _ (Or.inr (by rw [hdIdx 4 (by decide)]; omega))
  have hrp5 : im1.readWord ((c0.regs.X11 + 16#32 + 4#32).extractLsb' 2 10) =
    im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag01 _ (Or.inr (by rw [hdIdx 5 (by decide)]; omega))
  have hrp6 : im1.readWord ((c0.regs.X11 + 16#32 + 8#32).extractLsb' 2 10) =
    im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag01 _ (Or.inr (by rw [hdIdx 6 (by decide)]; omega))
  have hrp7 : im1.readWord ((c0.regs.X11 + 16#32 + 12#32).extractLsb' 2 10) =
    im0.readWord ((c0.regs.X11 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) := by
    rw [win4_addK]; exact hag01 _ (Or.inr (by rw [hdIdx 7 (by decide)]; omega))
  rw [hrb4, hrb5, hrb6, hrb7, hrp4, hrp5, hrp6, hrp7] at hw47 hrF
  have hag01_8 : imemAgreeOutside im0 im1 (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h => hag01 idx (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega))
  have hag12_8 : imemAgreeOutside im1 imF (c0.regs.X11.toNat / 4) (c0.regs.X11.toNat / 4 + 8) :=
    fun idx h =>
      hag12 idx (by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hw03' : readWords imF c0.regs.X11 4 = readWords im1 c0.regs.X11 4 := by
    simp only [readWords, win4_addK]
    have r0 : imF.readWord (c0.regs.X11.extractLsb' 2 10) =
      im1.readWord (c0.regs.X11.extractLsb' 2 10) :=
      hag12 _ (Or.inl (by have := hdIdx 0 (by decide); rw [BitVec.add_zero] at this; omega))
    have r1 : imF.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      4#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 1 (by decide)]; omega))
    have r2 : imF.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      8#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 2 (by decide)]; omega))
    have r3 : imF.readWord ((c0.regs.X11 + 12#32).extractLsb' 2 10) = im1.readWord ((c0.regs.X11 +
      12#32).extractLsb' 2 10) :=
      hag12 _ (Or.inl (by rw [hdIdx 3 (by decide)]; omega))
    rw [r0, r1, r2, r3]
  have hsplit8 : readWords imF c0.regs.X11 8 = readWords imF c0.regs.X11 4 ++
    readWords imF (c0.regs.X11 + 16#32) 4 := by
    simp only [readWords, win4_addK, List.cons_append, List.nil_append]
  rcases hrF with ⟨hntF, hnpF, hspF, ha1F, ha2F, hcntF, _, _, _, _, hx5F, hx6F, hx7F, hgmF⟩
  dsimp only [win4Regs, getSReg, BioRegs.get] at hx5F hx6F hx7F hgmF
  refine ⟨cF, imF, he1.trans he2, hldF, hag01_8.trans hag12_8, ?_, hntF, hnpF, hpcF, hspF,
    by rw [ha1F]; exact win4_addK c0.regs.X11 16 16,
    by rw [ha2F]; exact win4_addK c0.regs.X12 16 16, hcntF, ?_⟩
  · rw [hsplit8, hw03', hw03, hw47]
    simp only [readWords, win4_addK, bv32Win4Pass, List.headD_cons, List.tail_cons,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  · simp only [readWords, win4_addK, bv32Win4Pass, List.headD_cons, List.tail_cons,
      List.drop_succ_cons, List.drop_zero]
    rw [hx5F, hx6F, hx7F, hgmF]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
