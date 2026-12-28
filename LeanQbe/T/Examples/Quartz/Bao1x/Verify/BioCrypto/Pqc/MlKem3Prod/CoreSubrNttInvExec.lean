/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreSubrNttInv
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Complete End-to-End Inverse NTT (`.L_intt_1c`) Proof (`MlKem3Prod.CoreSubrNttInvExec`)

Completes `.L_intt_1c` (`0x438..0x592 + subrOff → ra`, ZERO FIFO IO!) on BOTH Core 1 (`c1Cfg`)
and Core 2 (`c2Cfg`):

1. `intt_pass2_loop_exec` (`0x558..0x588 + subrOff`): 128-pair halfword Pass 2 scaling.
2. `intt_1c_exec`, `c1_intt_1c_exec`, `c2_intt_1c_exec`: full pure `CoreIoExec` proof composing
   prologue, `intt_pre_loop_exec`, 6 GS layers (with `intt_mid8_loop_exec` at `len = 32`),
   `intt_pass2_loop_exec`, and epilogue to produce `POLY_A ↦ fwInttPolyA polyA`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Static Check Bundle for `.L_intt_1c` -/

def inttProOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x438 + o, .SW .x8 ⟨.x2, .int64 56⟩, 4),
   (0x43c + o, .SW .x4 ⟨.x2, .int64 48⟩, 2),
   (0x43e + o, .ADDI .x10 .x2 (.int64 64), 2),
   (0x440 + o, .ADDI .x11 .x10 (.int64 512), 4),
   (0x444 + o, .LW .x27 ⟨.x8, .int64 8⟩, 4)]

def inttGsSetupOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x470 + o, .ADDI .x15 .x8 (.int64 302), 4),
   (0x474 + o, .ADD .x26 .x0 .x9, 2),
   (0x476 + o, .ADD .x9 .x0 .x4, 2),
   (0x478 + o, .ADD .x4 .x0 .x15, 2),
   (0x47a + o, .ADDI .x5 .x0 (.int64 4), 2),
   (0x47c + o, .SLLI .x8 .x3 16, 4),
   (0x480 + o, .OR .x8 .x8 .x3, 4)]

def inttGsSkipMidOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x4dc + o, .SLLI .x8 .x8 1, 4),
   (0x4e0 + o, .ADDI .x12 .x0 (.int64 32), 4),
   (0x4e4 + o, .BNE .x5 .x12 (.int64 80), 4),
   (0x534 + o, .SLLI .x5 .x5 1, 4),
   (0x538 + o, .ADDI .x12 .x0 (.int64 128), 4),
   (0x53c + o, .BGE .x12 .x5 (.int64 (-184)), 4)]

noncomputable def inttMid8EnterOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x4dc + o, .SLLI .x8 .x8 1, 4),
   (0x4e0 + o, .ADDI .x12 .x0 (.int64 32), 4),
   (0x4e4 + o, .BNE .x5 .x12 (.int64 80), 4),
   (0x4e8 + o, .ADDI .x10 .x2 (.int64 64), 2),
   (0x4ea + o, .LW .x11 ⟨.x2, .int64 56⟩, 2),
   (0x4ec + o, .LW .x11 ⟨.x11, .int64 8⟩, 2),
   (0x4ee + o, .ADDI .x6 .x0 (.int64 0), 2),
   (0x4f0 + o, .ADDI .x12 .x10 (.int64 512), 4)]

def inttMid8ExitOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x528 + o, .SLLI .x8 .x3 16, 4),
   (0x52c + o, .OR .x8 .x8 .x3, 4),
   (0x530 + o, .SLLI .x8 .x8 2, 4),
   (0x534 + o, .SLLI .x5 .x5 1, 4),
   (0x538 + o, .ADDI .x12 .x0 (.int64 128), 4),
   (0x53c + o, .BGE .x12 .x5 (.int64 (-184)), 4)]

noncomputable def inttPass2SetupOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x540 + o, .LW .x14 ⟨.x2, .int64 56⟩, 4),
   (0x544 + o, .LW .x7 ⟨.x14, .int64 16⟩, 4),
   (0x548 + o, .LW .x27 ⟨.x14, .int64 24⟩, 4),
   (0x54c + o, .ADDI .x10 .x2 (.int64 64), 4),
   (0x550 + o, .ADDI .x5 .x10 (.int64 256), 4),
   (0x554 + o, .SLLI .x6 .x3 4, 4)]

noncomputable def inttPass2BodyOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x558 + o, .LHU .x12 ⟨.x10, .int64 0⟩, 4),
   (0x55c + o, .LHU .x13 ⟨.x10, .int64 256⟩, 4),
   (0x560 + o, .ADD .x8 .x12 .x13, 4),
   (0x564 + o, .ADD .x9 .x13 .x6, 4),
   (0x568 + o, .SUB .x9 .x9 .x12, 4),
   (0x56c + o, .MUL .x8 .x8 .x7, 4),
   (0x570 + o, .MULHU .x8 .x8 .x3, 4),
   (0x574 + o, .MUL .x9 .x9 .x27, 4),
   (0x578 + o, .MULHU .x9 .x9 .x3, 4),
   (0x57c + o, .SH .x8 ⟨.x10, .int64 0⟩, 4),
   (0x580 + o, .SH .x9 ⟨.x10, .int64 256⟩, 4),
   (0x584 + o, .ADDI .x10 .x10 (.int64 2), 4),
   (0x588 + o, .BNE .x10 .x5 (.int64 (-48)), 4)]

noncomputable def inttEpiOps (o : Nat) : List (Nat × Operation × Nat) :=
  [(0x58c + o, .LW .x8 ⟨.x2, .int64 56⟩, 2),
   (0x58e + o, .LW .x4 ⟨.x2, .int64 48⟩, 2),
   (0x590 + o, .ADD .x9 .x0 .x26, 2),
   (0x592 + o, .JALR .x0 .x1 (.int64 0), 2)]

/-- Bundled static instruction decode check for the entire `.L_intt_1c` subroutine. -/
def inttFullStaticOk (cfg : MlKemCoreCfg) : Prop :=
  let hws := imgHwChunks cfg.img; let m := cfg.maxBytes; let o := cfg.subrOff
  checkBioBlock hws m (inttProOps o) = true ∧
  checkBioBlock hws m (inttPreLoopOps o) = true ∧
  checkBioBlock hws m (inttGsSetupOps o) = true ∧
  checkBioBlock hws m (inttGsHeadOps o) = true ∧
  checkBioBlock hws m (inttGsBlkHeadOps o) = true ∧
  checkBioBlock hws m (inttGsJOps o) = true ∧
  checkBioBlock hws m (inttGsBlkTailOps o) = true ∧
  checkBioBlock hws m (inttGsSkipMidOps o) = true ∧
  checkBioBlock hws m (inttMid8EnterOps o) = true ∧
  checkBioBlock hws m (inttMid8BodyOps o) = true ∧
  checkBioBlock hws m (inttMid8SkipOps o) = true ∧
  checkBioBlock hws m (inttMid8ExitOps o) = true ∧
  checkBioBlock hws m (inttPass2SetupOps o) = true ∧
  checkBioBlock hws m (inttPass2BodyOps o) = true ∧
  checkBioBlock hws m (inttEpiOps o) = true

theorem c1_inttFullStaticOk : inttFullStaticOk c1Cfg := by
  unfold inttFullStaticOk
  repeat (first | refine And.intro ?_ ?_ | decide)

theorem c2_inttFullStaticOk : inttFullStaticOk c2Cfg := by
  unfold inttFullStaticOk
  repeat (first | refine And.intro ?_ ?_ | decide)

/-! ## 2. Pass 2 Loop (`0x558..0x588 + subrOff`, 128 Halfword Pairs) -/

/-- Exact Pass 2 halfword scaling loop (`0x558..0x588 + subrOff`, `i .. 128`). -/
theorem intt_pass2_loop_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (i : Nat) (hi : i ≤ 128) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {curPA vecBuf : List (BitVec 32)} (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x558 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx5 : c₀.regs.X5 = polyABase + 256#32) (hx6 : c₀.regs.X6 = BitVec.ofNat 32 mlkemQ <<< 4)
    (hx7 : c₀.regs.X7 = 0x912fe8a0#32)
    (hx10 : c₀.regs.X10 = polyABase + BitVec.ofNat 32 (2 * i))
    (hx26 : c₀.gpioMask = mlkemMask16Bv) (hx27 : c₀.eventMask = 0x94921c26#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : curPA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = curPA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttPass2BodyOps cfg.subrOff) =
      true) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      (i < 128 → c₁.pc = BitVec.ofNat 32 (0x58c + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.gpioMask = mlkemMask16Bv ∧ ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh₁ (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid sh₁ polyABase 128 =
        (List.range' i (128 - i)).foldl (fun pa k =>
          let a := (getPolyHalf pa k).zeroExtend 32
          let b := (getPolyHalf pa (k + 128)).zeroExtend 32
          let lo := (bvPlantardU (a + b) 0x912fe8a0#32).setWidth 16
          let hi := (bvPlantardU (b + (BitVec.ofNat 32 mlkemQ <<< 4) - a) 0x94921c26#32).setWidth 16
          setPolyHalf (setPolyHalf pa k lo) (k + 128) hi) curPA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x5a0 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  induction hrem : 128 - i generalizing i c₀ sh₀ curPA with
  | zero =>
    have hiEq : i = 128 := by omega
    subst hiEq
    exact ⟨c₀, sh₀, [], 0,
      (fun clks hcl => by cases clks with | nil => exact .refl _ _ _ | cons _ _ => cases hcl),
      fun h => absurd h (by omega), hnt, hnp, rfl, hx2, hx3, hx26, him, fun _ _ _ => rfl, hpa, hvb⟩
  | succ r ih =>
    have hiLt : i < 128 := by omega
    obtain ⟨zSc, hzSc⟩ : ∃ x : BitVec 32, (0x912fe8a0#32 : BitVec 32) = x := ⟨_, rfl⟩
    obtain ⟨zZ0, hzZ0⟩ : ∃ x : BitVec 32, (0x94921c26#32 : BitVec 32) = x := ⟨_, rfl⟩
    obtain ⟨bias16, hbias16⟩ : ∃ x : BitVec 32, (BitVec.ofNat 32 mlkemQ <<< 4) = x := ⟨_, rfl⟩
    obtain ⟨a16, ha16⟩ : ∃ x, getPolyHalf curPA i = x := ⟨_, rfl⟩
    obtain ⟨b16, hb16⟩ : ∃ x, getPolyHalf curPA (i + 128) = x := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ x, a16.zeroExtend 32 = x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ x, b16.zeroExtend 32 = x := ⟨_, rfl⟩
    obtain ⟨sumAB, hsumAB⟩ : ∃ x, a + b = x := ⟨_, rfl⟩
    obtain ⟨bBias, hbBias⟩ : ∃ x, b + bias16 = x := ⟨_, rfl⟩
    obtain ⟨diffBA, hdiffBA⟩ : ∃ x, bBias - a = x := ⟨_, rfl⟩
    obtain ⟨loM, hloM⟩ : ∃ x, sumAB * zSc = x := ⟨_, rfl⟩
    obtain ⟨loP, hloP⟩ : ∃ x, bvPlantardU sumAB zSc = x := ⟨_, rfl⟩
    obtain ⟨hiM, hhiM⟩ : ∃ x, diffBA * zZ0 = x := ⟨_, rfl⟩
    obtain ⟨hiP, hhiP⟩ : ∃ x, bvPlantardU diffBA zZ0 = x := ⟨_, rfl⟩
    have hPlLo : ((loM.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      loP := by
      rw [← hloM, ← hloP]; rfl
    have hPlHi : ((hiM.zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32 =
      hiP := by
      rw [← hhiM, ← hhiP]; rfl
    let addrLo := polyABase + BitVec.ofNat 32 (2 * i)
    let addrHi := polyABase + BitVec.ofNat 32 (2 * (i + 128))
    have hAddrHiEq : addrLo + (256 : Int64).toBitVec.setWidth 32 = addrHi := by
      apply BitVec.eq_of_toNat_eq
      rw [show (256 : Int64).toBitVec.setWidth 32 = 256#32 from rfl]
      simp [addrLo, addrHi, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hLoNat : addrLo.toNat = 0xc00 + 2 * i := by
      simp [addrLo, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hHiNat : addrHi.toNat = 0xc00 + 2 * (i + 128) := by
      simp [addrHi, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hRa : (bioReadHalf cfg.cid sh₀ (addrLo + (0 : Int64).toBitVec.setWidth 32)).zeroExtend 32 =
      a := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      dsimp only [addrLo]
      rw [bioReadHalf_polyA cfg.cid sh₀ curPA i (by omega) hpaL hpa, ha16, ha]
    have hRb : (bioReadHalf cfg.cid sh₀ (addrLo +
      (256 : Int64).toBitVec.setWidth 32)).zeroExtend 32 = b := by
      rw [hAddrHiEq]; dsimp only [addrHi]
      rw [bioReadHalf_polyA cfg.cid sh₀ curPA (i + 128) (by omega) hpaL hpa, hb16, hb]
    have hAdd2 : addrLo + 2#32 = polyABase + BitVec.ofNat 32 (2 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [addrLo, polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hBne : (polyABase + BitVec.ofNat 32 (2 * (i + 1)) != polyABase + 256#32) =
      decide (i + 1 < 128) := by
      by_cases hlt : i + 1 < 128
      · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have hi127 : i = 127 := by omega
        subst hi127; decide
    let sh1 := bioWriteHalf cfg.cid sh₀ addrLo (loP.setWidth 16)
    let sh2 := bioWriteHalf cfg.cid sh1 addrHi (hiP.setWidth 16)
    let x101 := polyABase + BitVec.ofNat 32 (2 * (i + 1))
    let nextPc := BitVec.ofNat 32 (if i + 1 < 128 then 0x558 + cfg.subrOff else 0x58c + cfg.subrOff)
    let mk2 (pcO : Nat) (r8 r9 r10 r12 r13 : BitVec 32) : BioCoreState :=
      { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { c₀.regs with X8 := r8, X9 := r9, X10 := r10, X12 := r12, X13 := r13 } }
    let c1  := mk2 0x55c c₀.regs.X8 c₀.regs.X9 addrLo a c₀.regs.X13
    let c2  := mk2 0x560 c₀.regs.X8 c₀.regs.X9 addrLo a b
    let c3  := mk2 0x564 sumAB c₀.regs.X9 addrLo a b
    let c4  := mk2 0x568 sumAB bBias addrLo a b
    let c5  := mk2 0x56c sumAB diffBA addrLo a b
    let c6  := mk2 0x570 loM diffBA addrLo a b
    let c7  := mk2 0x574 loP diffBA addrLo a b
    let c8  := mk2 0x578 loP hiM addrLo a b
    let c9  := mk2 0x57c loP hiP addrLo a b
    let c10 := mk2 0x580 loP hiP addrLo a b
    let c11 := mk2 0x584 loP hiP addrLo a b
    let c12 := mk2 0x588 loP hiP x101 a b
    let c13 : BioCoreState := { c12 with pc := nextPc }
    have hEv : evalBioBlockSafe cfg.cid spInit.toNat (inttPass2BodyOps cfg.subrOff) c₀ sh₀ =
      some (c13, sh2) :=
      evalBioBlockSafe_cons (c₁ := c1) hpc (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [hpc, bioGetReg_x10, hx10, hRa, bioSetReg_x12,
          hShift 0x558 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, mk2, addrLo, BioRegs.set]; rw [hx10]) <|
      evalBioBlockSafe_cons (c₁ := c2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show c1.regs.X10 = addrLo from rfl, hRb, bioSetReg_x13,
          show c1.pc = BitVec.ofNat 32 (0x55c + cfg.subrOff) from rfl,
          hShift 0x55c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c1, c2, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c3) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x12, bioGetReg_x13, show c2.regs.X12 = a from rfl, show c2.regs.X13 =
          b from rfl,
          hsumAB, bioSetReg_x8, show c2.pc = BitVec.ofNat 32 (0x560 + cfg.subrOff) from rfl,
          hShift 0x560 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c2, c3, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c4) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x13, bioGetReg_x6, show c3.regs.X13 = b from rfl,
          show c3.regs.X6 = bias16 from hx6.trans hbias16, hbBias, bioSetReg_x9,
          show c3.pc = BitVec.ofNat 32 (0x564 + cfg.subrOff) from rfl,
          hShift 0x564 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c3, c4, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c5) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x9, bioGetReg_x12, show c4.regs.X9 = bBias from rfl, show c4.regs.X12 =
          a from rfl,
          hdiffBA, bioSetReg_x9, show c4.pc = BitVec.ofNat 32 (0x568 + cfg.subrOff) from rfl,
          hShift 0x568 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c4, c5, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c6) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, bioGetReg_x7, show c5.regs.X8 = sumAB from rfl,
          show c5.regs.X7 = zSc from hx7.trans hzSc, hloM, bioSetReg_x8,
          show c5.pc = BitVec.ofNat 32 (0x56c + cfg.subrOff) from rfl,
          hShift 0x56c 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c5, c6, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c7) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x8, bioGetReg_x3, show c6.regs.X8 = loM from rfl,
          show c6.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlLo, bioSetReg_x8,
          show c6.pc = BitVec.ofNat 32 (0x570 + cfg.subrOff) from rfl,
          hShift 0x570 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c6, c7, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c8) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x9, bioGetReg_x27, show c7.regs.X9 = diffBA from rfl,
          show c7.eventMask = zZ0 from hx27.trans hzZ0, hhiM, bioSetReg_x9,
          show c7.pc = BitVec.ofNat 32 (0x574 + cfg.subrOff) from rfl,
          hShift 0x574 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c7, c8, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c9) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x9, bioGetReg_x3, show c8.regs.X9 = hiM from rfl,
          show c8.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3, hPlHi, bioSetReg_x9,
          show c8.pc = BitVec.ofNat 32 (0x578 + cfg.subrOff) from rfl,
          hShift 0x578 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c8, c9, mk2, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c10) (sh₁ := sh1) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x8, show c9.regs.X10 = addrLo from rfl, show c9.regs.X8 =
          loP from rfl,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          ite_eq_left (by rw [hLoNat]; simp [spInit]; omega), ite_eq_left (by rw [hLoNat]; omega),
          show c9.pc = BitVec.ofNat 32 (0x57c + cfg.subrOff) from rfl,
          hShift 0x57c 4 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := c11) (sh₁ := sh2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x9, show c10.regs.X10 = addrLo from rfl, show c10.regs.X9 =
          hiP from rfl,
          hAddrHiEq, ite_eq_left (by rw [hHiNat]; simp [spInit]; omega),
            ite_eq_left (by rw [hHiNat]; omega),
          show c10.pc = BitVec.ofNat 32 (0x580 + cfg.subrOff) from rfl,
          hShift 0x580 4 (by omega) (by omega) (by decide) (by decide)]) <|
      evalBioBlockSafe_cons (c₁ := c12) (sh₁ := sh2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, show c11.regs.X10 = addrLo from rfl,
          show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, hAdd2, bioSetReg_x10,
          show c11.pc = BitVec.ofNat 32 (0x584 + cfg.subrOff) from rfl,
          hShift 0x584 4 (by omega) (by omega) (by decide) (by decide)]
        dsimp only [c11, c12, mk2, x101, BioRegs.set]) <|
      evalBioBlockSafe_cons (c₁ := c13) (sh₁ := sh2) rfl (by
        dsimp only [evalBioOpSafe, evalBioOp]
        rw [bioGetReg_x10, bioGetReg_x5, show c12.regs.X10 = x101 from rfl,
          show c12.regs.X5 = polyABase + 256#32 from hx5, hBne,
          show c12.pc = BitVec.ofNat 32 (0x588 + cfg.subrOff) from rfl]
        by_cases hlt : i + 1 < 128
        · have hBack : (BitVec.ofNat 32 (0x588 + cfg.subrOff) +
            (-48 : Int64).toBitVec.setWidth 32) &&&
              ~~~1#32 = BitVec.ofNat 32 (0x558 + cfg.subrOff) :=
            bv32_shift_pc_sub 0x588 cfg.subrOff 48 (by omega) (by decide) hse (by decide) (by omega)
          simp only [c13, nextPc, hlt, decide_true, ↓reduceIte, hBack]
        · simp only [c13, nextPc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
            hShift 0x588 4 (by omega) (by omega) (by decide) (by decide)])
      (evalBioBlockSafe_nil _ _ _ _)
    have ⟨hIter, _, _, him2⟩ :=
      coreIoExec_bioBlock hok (inttPass2BodyOps cfg.subrOff) hnt hnp him hChk hEv
    have hpa1 : readBioWords cfg.cid sh1 polyABase 128 = setPolyHalf curPA i (loP.setWidth 16) :=
      readBioWords_bioWriteHalf_polyA cfg.cid sh₀ curPA i (loP.setWidth 16) (by omega) hpaL hpa
    have hpa2 : readBioWords cfg.cid sh2 polyABase 128 =
        setPolyHalf (setPolyHalf curPA i (loP.setWidth 16)) (i + 128) (hiP.setWidth 16) :=
      readBioWords_bioWriteHalf_polyA cfg.cid sh1 _ (i + 128) (hiP.setWidth 16) (by omega)
        (by rw [setPolyHalf_length, hpaL]) hpa1
    have hvb1 : readBioWords cfg.cid sh1 vecBufBase 128 = vecBuf :=
      (readBioWords_bioWriteHalf_disjoint cfg.cid sh₀ addrLo _ vecBufBase 128
        (by rw [hLoNat]; omega)
        (by decide) (by rw [hLoNat]; simp [vecBufBase]; omega)).trans hvb
    have hvb2 : readBioWords cfg.cid sh2 vecBufBase 128 = vecBuf :=
      (readBioWords_bioWriteHalf_disjoint cfg.cid sh1 addrHi _ vecBufBase 128
        (by rw [hHiNat]; omega)
        (by decide) (by rw [hHiNat]; simp [vecBufBase]; omega)).trans hvb1
    have hSp2 : ∀ so, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid sh2 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 so) := by
      intro so hso hs4
      have hsoNat : (spInit + BitVec.ofNat 32 so).toNat = 0xbc0 + so := by
        simp [spInit, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 :=
        bioReadWord32_bioWriteHalf_ne cfg.cid sh1 addrHi (spInit +
          BitVec.ofNat 32 so) (hiP.setWidth 16)
        (by rw [hHiNat]; omega) (by rw [hsoNat]; omega) (by rw [hHiNat, hsoNat]; omega)
      have h1 :=
        bioReadWord32_bioWriteHalf_ne cfg.cid sh₀ addrLo (spInit +
          BitVec.ofNat 32 so) (loP.setWidth 16)
        (by rw [hLoNat]; omega) (by rw [hsoNat]; omega) (by rw [hLoNat, hsoNat]; omega)
      exact h2.trans h1
    have hStepEq : setPolyHalf (setPolyHalf curPA i (loP.setWidth 16)) (i + 128) (hiP.setWidth 16) =
        (let a := (getPolyHalf curPA i).zeroExtend 32
         let b := (getPolyHalf curPA (i + 128)).zeroExtend 32
         let lo := (bvPlantardU (a + b) 0x912fe8a0#32).setWidth 16
         let hi := (bvPlantardU (b + (BitVec.ofNat 32 mlkemQ <<< 4) - a) 0x94921c26#32).setWidth 16
         setPolyHalf (setPolyHalf curPA i lo) (i + 128) hi) := by
      rw [← hloP, ← hhiP, ← hzSc, ← hzZ0, ← hsumAB, ← hdiffBA, ← hbBias, ← hbias16, ← ha, ← hb,
        ← ha16, ← hb16]
    cases r with
    | zero =>
      have hi127 : i = 127 := by omega
      subst hi127
      refine ⟨c13, sh2, _, _, hIter, fun _ => by simp [c13, nextPc], hnt, hnp, rfl, hx2, hx3, hx26,
        him2, hSp2, by rw [hpa2, hStepEq]; rfl, hvb2⟩
    | succ r' =>
      have hi1Lt : i + 1 < 128 := by omega
      obtain ⟨c₁, sh₁, _, _, hRest, hpc1, hnt1, hnp1, hx11', hx21, hx31, hx261, him1, hSp1, hpa1',
        hvb1'⟩ :=
        ih (i + 1) (by omega) (c₀ := c13) (sh₀ := sh2)
          (curPA := setPolyHalf (setPolyHalf curPA i (loP.setWidth 16)) (i + 128) (hiP.setWidth 16))
          (by simp [c13, nextPc, hi1Lt]) hnt hnp hx2 hx3 hx5 hx6 hx7 rfl hx26 hx27 him2
          (by rw [setPolyHalf_length, setPolyHalf_length, hpaL]) hpa2 hvb2 (by omega)
      have hSeq := coreIoExec_seq hIter hRest
      refine ⟨c₁, sh₁, _, _,
        (fun clks hcl => by have h := hSeq clks hcl; rw [List.append_nil] at h; exact h),
        fun _ => hpc1 hi1Lt, hnt1, hnp1, hx11', hx21, hx31, hx261, him1,
        fun so hso hs4 => (hSp1 so hso hs4).trans (hSp2 so hso hs4), ?_, hvb1'⟩
      rw [hpa1', hStepEq]; conv => rhs; rw [List.range'_succ, List.foldl_cons]

/-! ## 3. Non-Mid8 Layer Tail Helper (`0x4dc..0x4e4, 0x534..0x53c`) -/

private theorem intt_gs_skip_mid_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {wLen : Nat} {bias : BitVec 32}
    (hoffLt : cfg.subrOff < 0x100)
    (hwCases : wLen = 1 ∨ wLen = 2 ∨ wLen = 4 ∨ wLen = 16 ∨ wLen = 32)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x4dc + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx5 : c₀.regs.X5 = BitVec.ofNat 32 (4 * wLen)) (hx8 : c₀.regs.X8 = bias)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hChk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes (inttGsSkipMidOps cfg.subrOff) =
      true) :
    let c₁ : BioCoreState :=
      { c₀ with
        pc := BitVec.ofNat 32 (if wLen = 32 then 0x540 + cfg.subrOff else 0x484 +
        cfg.subrOff),
                regs := { c₀.regs with X5 := BitVec.ofNat 32 (4 * (2 * wLen)),
                                       X8 := bias <<< 1, X12 := 128#32 } }
    ∀ clks : List (BitVec 30), clks.length = 6 →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀ []
        ((inttGsSkipMidOps cfg.subrOff).map (fun t => BitVec.ofNat 32 t.1)) := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x560 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hNe32 : (BitVec.ofNat 32 (4 * wLen) != 32#32) = true := by
    rcases hwCases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hShl5 : BitVec.ofNat 32 (4 * wLen) <<< 1 = BitVec.ofNat 32 (4 * (2 * wLen)) := by
    rcases hwCases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hSlt : (128#32 : BitVec 32).slt (BitVec.ofNat 32 (4 * (2 * wLen))) = decide (wLen = 32) := by
    rcases hwCases with rfl | rfl | rfl | rfl | rfl <;> decide
  let mk (pcO : Nat) (r5 r8 r12 : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X5 := r5, X8 := r8, X12 := r12 } }
  let c1 := mk 0x4e0 (BitVec.ofNat 32 (4 * wLen)) (bias <<< 1) c₀.regs.X12
  let c2 := mk 0x4e4 (BitVec.ofNat 32 (4 * wLen)) (bias <<< 1) 32#32
  let c3 := mk 0x534 (BitVec.ofNat 32 (4 * wLen)) (bias <<< 1) 32#32
  let c4 := mk 0x538 (BitVec.ofNat 32 (4 * (2 * wLen))) (bias <<< 1) 32#32
  let c5 := mk 0x53c (BitVec.ofNat 32 (4 * (2 * wLen))) (bias <<< 1) 128#32
  let c6 :=
    mk (if wLen = 32 then 0x540 else 0x484) (BitVec.ofNat 32 (4 * (2 * wLen))) (bias <<< 1) 128#32
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsSkipMidOps cfg.subrOff) c₀ sh₀ =
    some (c6, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c1) (sh₁ := sh₀) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x8, hx8, ite_eq_left (by omega : 1 < 32), bioSetReg_x8,
        hShift 0x4dc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1, mk, BioRegs.set]; rw [hx5]) <|
    evalBioBlockSafe_cons (c₁ := c2) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        bioSetReg_x12, show c1.pc = BitVec.ofNat 32 (0x4e0 + cfg.subrOff) from rfl,
        hShift 0x4e0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c1, c2, mk, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c3) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, bioGetReg_x12, show c2.regs.X5 = BitVec.ofNat 32 (4 * wLen) from rfl,
        show c2.regs.X12 = 32#32 from rfl, hNe32,
        show c2.pc = BitVec.ofNat 32 (0x4e4 + cfg.subrOff) from rfl,
        show (80 : Int64).toBitVec.setWidth 32 = 80#32 from rfl]
      have hJmp : (BitVec.ofNat 32 (0x4e4 + cfg.subrOff) + 80#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (0x534 + cfg.subrOff) :=
        bv32_shift_pc_add 0x4e4 cfg.subrOff 80 (by decide) hse (by decide) (by omega)
      simp only [c2, c3, mk, ↓reduceIte, hJmp]) <|
    evalBioBlockSafe_cons (c₁ := c4) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, show c3.regs.X5 = BitVec.ofNat 32 (4 * wLen) from rfl,
        ite_eq_left (by omega : 1 < 32), hShl5, bioSetReg_x5,
        show c3.pc = BitVec.ofNat 32 (0x534 + cfg.subrOff) from rfl,
        hShift 0x534 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c3, c4, mk, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c5) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
        bioSetReg_x12, show c4.pc = BitVec.ofNat 32 (0x538 + cfg.subrOff) from rfl,
        hShift 0x538 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [c4, c5, mk, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := c6) (sh₁ := sh₀) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x5, show c5.regs.X12 = 128#32 from rfl,
        show c5.regs.X5 = BitVec.ofNat 32 (4 * (2 * wLen)) from rfl, hSlt,
        show c5.pc = BitVec.ofNat 32 (0x53c + cfg.subrOff) from rfl]
      by_cases h32 : wLen = 32
      · simp only [c5, c6, mk, h32, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hShift 0x53c 4 (by omega) (by omega) (by decide) (by decide)]
      · have hBack : (BitVec.ofNat 32 (0x53c + cfg.subrOff) +
          (-184 : Int64).toBitVec.setWidth 32) &&&
            ~~~1#32 = BitVec.ofNat 32 (0x484 + cfg.subrOff) :=
          bv32_shift_pc_sub 0x53c cfg.subrOff 184 (by omega) (by decide) hse (by decide) (by omega)
        simp only [c5, c6, mk, h32, decide_false, Bool.not_false, ↓reduceIte, hBack])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hExec, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttGsSkipMidOps cfg.subrOff) hnt hnp him hChk hEv
  have hc6 : c6 =
      { c₀ with
        pc := BitVec.ofNat 32 (if wLen = 32 then 0x540 + cfg.subrOff else 0x484 +
        cfg.subrOff),
                regs := { c₀.regs with X5 := BitVec.ofNat 32 (4 * (2 * wLen)),
                                       X8 := bias <<< 1, X12 := 128#32 } } := by
    dsimp only [c6, mk]; by_cases h32 : wLen = 32 <;> simp [h32]
  rw [← hc6]; exact hExec

/-! ## 4. Complete End-to-End Pure `CoreIoExec` for `.L_intt_1c` -/

private theorem intt_mid8_stage_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cL4 : BioCoreState} {shL4 : BioSharedState} {p4 vecBuf : List (BitVec 32)}
    {b3 b4 qq1 qq1s zOne : BitVec 32}
    (hoffLt : cfg.subrOff < 0x100)
    (hpcL4 : cL4.pc = BitVec.ofNat 32 (0x4dc + cfg.subrOff))
    (hntL4 : cL4.trapped = false) (hnpL4 : cL4.pendingWb = none)
    (hx2L4 : cL4.regs.X2 = spInit) (hx3L4 : cL4.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4L4 : cL4.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * 7))
    (hx5L4 : cL4.regs.X5 = 32#32) (hx8L4 : cL4.regs.X8 = b4)
    (hx9L4 : cL4.regs.X9 = mlkemQInv32Bv) (hx26L4 : cL4.gpioMask = mlkemMask16Bv)
    (himL4 : ImemMatchesImage (shL4.imems.get cfg.cid) cfg.img)
    (hp4L : p4.length = 128) (hpaL4 : readBioWords cfg.cid shL4 polyABase 128 = p4)
    (hvbL4 : readBioWords cfg.cid shL4 vecBufBase 128 = vecBuf)
    (hSpL4_56 : bioReadWord32 cfg.cid shL4 (spInit + (56 : Int64).toBitVec.setWidth 32) =
      cfg.roBase)
    (hZOneAt : bioReadWord32 cfg.cid shL4 (cfg.roBase + (8 : Int64).toBitVec.setWidth 32) =
      0x0013afb8#32)
    (hzOne : (0x0013afb8#32 : BitVec 32) = zOne)
    (hqq1s : (BitVec.ofNat 32 mlkemQ <<< 16) = qq1s)
    (hqq1Or : qq1s ||| BitVec.ofNat 32 mlkemQ = qq1)
    (hb3Eq : b3 = qq1 <<< 2)
    (hChkM8En : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttMid8EnterOps cfg.subrOff) = true)
    (hChkM8B : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttMid8BodyOps cfg.subrOff) = true)
    (hChkM8S : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttMid8SkipOps cfg.subrOff) = true)
    (hChkM8Ex : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttMid8ExitOps cfg.subrOff) = true) :
    ∃ (cX6 : BioCoreState) (shM8 : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid cL4 shL4 clks cX6 shM8 [] pcs) ∧
      cX6.pc = BitVec.ofNat 32 (0x484 + cfg.subrOff) ∧
      cX6.trapped = false ∧ cX6.pendingWb = none ∧
      cX6.regs.X1 = cL4.regs.X1 ∧ cX6.regs.X2 = spInit ∧
      cX6.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      cX6.regs.X4 = cfg.roBase + BitVec.ofNat 32 (48 + 2 * 7) ∧
      cX6.regs.X5 = 64#32 ∧ cX6.regs.X8 = b3 ∧
      cX6.regs.X9 = mlkemQInv32Bv ∧ cX6.gpioMask = mlkemMask16Bv ∧
      ImemMatchesImage (shM8.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shM8 (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shL4 (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid shM8 polyABase 128 = inttMid8Spec p4 ∧
      readBioWords cfg.cid shM8 vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x600 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  let mkM8E (pcO : Nat) (r6 r8 r10 r11 r12 : BitVec 32) : BioCoreState :=
    { cL4 with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
               regs := { cL4.regs with X6 := r6, X8 := r8, X10 := r10, X11 := r11, X12 := r12 } }
  let cE1 := mkM8E 0x4e0 cL4.regs.X6 (b4 <<< 1) cL4.regs.X10 cL4.regs.X11 cL4.regs.X12
  let cE2 := mkM8E 0x4e4 cL4.regs.X6 (b4 <<< 1) cL4.regs.X10 cL4.regs.X11 32#32
  let cE3 := mkM8E 0x4e8 cL4.regs.X6 (b4 <<< 1) cL4.regs.X10 cL4.regs.X11 32#32
  let cE4 := mkM8E 0x4ea cL4.regs.X6 (b4 <<< 1) polyABase cL4.regs.X11 32#32
  let cE5 := mkM8E 0x4ec cL4.regs.X6 (b4 <<< 1) polyABase cfg.roBase 32#32
  let cE6 := mkM8E 0x4ee cL4.regs.X6 (b4 <<< 1) polyABase zOne 32#32
  let cE7 := mkM8E 0x4f0 0#32 (b4 <<< 1) polyABase zOne 32#32
  let cE8 := mkM8E 0x4f4 0#32 (b4 <<< 1) polyABase zOne vecBufBase
  have hM8EnEv : evalBioBlockSafe cfg.cid spInit.toNat (inttMid8EnterOps cfg.subrOff) cL4 shL4 =
      some (cE8, shL4) :=
    evalBioBlockSafe_cons (c₁ := cE1) hpcL4 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcL4, bioGetReg_x8, hx8L4, ite_eq_left (by omega : 1 < 32), bioSetReg_x8,
        hShift 0x4dc 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE1, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        bioSetReg_x12, show cE1.pc = BitVec.ofNat 32 (0x4e0 + cfg.subrOff) from rfl,
        hShift 0x4e0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE1, cE2, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE3) (sh₁ := shL4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, bioGetReg_x12, show cE2.regs.X5 = 32#32 from hx5L4,
        show cE2.regs.X12 = 32#32 from rfl, bne_self_eq_false,
        show cE2.pc = BitVec.ofNat 32 (0x4e4 + cfg.subrOff) from rfl]
      simp only [cE2, cE3, mkM8E, Bool.false_eq_true, ↓reduceIte,
        hShift 0x4e4 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cE4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cE3.regs.X2 = spInit from hx2L4,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x10,
        show cE3.pc = BitVec.ofNat 32 (0x4e8 + cfg.subrOff) from rfl,
        hShift 0x4e8 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE3, cE4, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cE4.regs.X2 = spInit from hx2L4, hSpL4_56, bioSetReg_x11,
        show cE4.pc = BitVec.ofNat 32 (0x4ea + cfg.subrOff) from rfl,
        hShift 0x4ea 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE4, cE5, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cE5.regs.X11 = cfg.roBase from rfl, hZOneAt, hzOne, bioSetReg_x11,
        show cE5.pc = BitVec.ofNat 32 (0x4ec + cfg.subrOff) from rfl,
        hShift 0x4ec 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE5, cE6, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        bioSetReg_x6, show cE6.pc = BitVec.ofNat 32 (0x4ee + cfg.subrOff) from rfl,
        hShift 0x4ee 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE6, cE7, mkM8E, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cE8) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cE7.regs.X10 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x12,
        show cE7.pc = BitVec.ofNat 32 (0x4f0 + cfg.subrOff) from rfl,
        hShift 0x4f0 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cE7, cE8, mkM8E, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hM8En, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttMid8EnterOps cfg.subrOff) hntL4 hnpL4 himL4 hChkM8En hM8EnEv
  obtain ⟨cM8, shM8, _, _, hM8Exec, hpcM8, hntM8, hnpM8, hx1M8, hx2M8, hx3M8, hx4M8, hx5M8, hx9M8,
    hx26M8, himM8, hSpM8, hpaM8, hvbM8⟩ :=
    intt_mid8_loop_exec hok 0 (by omega) (c₀ := cE8) (sh₀ := shL4) (curPA := p4) hoffLt rfl hntL4
      hnpL4 hx2L4 hx3L4 hx4L4 hx5L4 rfl hx9L4 (by change polyABase = _; decide)
      (by change zOne = _; exact hzOne.symm) rfl hx26L4 himL4 hp4L hpaL4 hvbL4 hChkM8B hChkM8S
  have hpaM8' : readBioWords cfg.cid shM8 polyABase 128 = inttMid8Spec p4 := by
    rw [hpaM8]
    unfold inttMid8Spec
    rw [Nat.sub_zero, ← List.range_eq_range']
  let mkM8X (pcO : Nat) (r5 r8 r12 : BitVec 32) : BioCoreState :=
    { cM8 with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
               regs := { cM8.regs with X5 := r5, X8 := r8, X12 := r12 } }
  let cX1 := mkM8X 0x52c 32#32 qq1s cM8.regs.X12
  let cX2 := mkM8X 0x530 32#32 qq1 cM8.regs.X12
  let cX3 := mkM8X 0x534 32#32 b3 cM8.regs.X12
  let cX4 := mkM8X 0x538 64#32 b3 cM8.regs.X12
  let cX5 := mkM8X 0x53c 64#32 b3 128#32
  let cX6 := mkM8X 0x484 64#32 b3 128#32
  have hM8ExEv : evalBioBlockSafe cfg.cid spInit.toNat (inttMid8ExitOps cfg.subrOff) cM8 shM8 =
      some (cX6, shM8) :=
    evalBioBlockSafe_cons (c₁ := cX1) (hpcM8 (by omega)) (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcM8 (by omega), bioGetReg_x3, hx3M8, ite_eq_left (by omega : 16 < 32), hqq1s,
        bioSetReg_x8, hShift 0x528 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cX1, mkM8X, BioRegs.set]
      rw [hx5M8]) <|
    evalBioBlockSafe_cons (c₁ := cX2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, bioGetReg_x3, show cX1.regs.X8 = qq1s from rfl,
        show cX1.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3M8, hqq1Or, bioSetReg_x8,
        show cX1.pc = BitVec.ofNat 32 (0x52c + cfg.subrOff) from rfl,
        hShift 0x52c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cX1, cX2, mkM8X, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cX3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cX2.regs.X8 = qq1 from rfl, ite_eq_left (by omega : 2 < 32), ← hb3Eq,
        bioSetReg_x8, show cX2.pc = BitVec.ofNat 32 (0x530 + cfg.subrOff) from rfl,
        hShift 0x530 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cX2, cX3, mkM8X, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cX4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x5, show cX3.regs.X5 = 32#32 from rfl, ite_eq_left (by omega : 1 < 32),
        show (32#32 : BitVec 32) <<< 1 = 64#32 by decide, bioSetReg_x5,
        show cX3.pc = BitVec.ofNat 32 (0x534 + cfg.subrOff) from rfl,
        hShift 0x534 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cX3, cX4, mkM8X, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cX5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
        bioSetReg_x12, show cX4.pc = BitVec.ofNat 32 (0x538 + cfg.subrOff) from rfl,
        hShift 0x538 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cX4, cX5, mkM8X, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cX6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x12, bioGetReg_x5, show cX5.regs.X12 = 128#32 from rfl,
        show cX5.regs.X5 = 64#32 from rfl, show (128#32 : BitVec 32).slt 64#32 = false by decide,
        show cX5.pc = BitVec.ofNat 32 (0x53c + cfg.subrOff) from rfl]
      have hBack : (BitVec.ofNat 32 (0x53c + cfg.subrOff) + (-184 : Int64).toBitVec.setWidth 32) &&&
          ~~~1#32 = BitVec.ofNat 32 (0x484 + cfg.subrOff) :=
        bv32_shift_pc_sub 0x53c cfg.subrOff 184 (by omega) (by decide) hse (by decide) (by omega)
      simp only [cX5, cX6, mkM8X, Bool.not_false, ↓reduceIte, hBack])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hM8Ex, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttMid8ExitOps cfg.subrOff) hntM8 hnpM8 himM8 hChkM8Ex hM8ExEv
  have hSeq := coreIoExec_seq (coreIoExec_seq hM8En hM8Exec) hM8Ex
  exact ⟨cX6, shM8, _, _,
    (fun clks hcl => by have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
    rfl, hntM8, hnpM8, hx1M8, hx2M8, hx3M8, hx4M8, rfl, rfl, hx9M8, hx26M8, himM8, hSpM8,
    hpaM8', hvbM8⟩

private theorem intt_pass2_epi_stage_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {cT6 : BioCoreState} {shL6 : BioSharedState} {p6 vecBuf : List (BitVec 32)}
    {ra qinv zSc zZ0 : BitVec 32}
    (hoffLt : cfg.subrOff < 0x100)
    (hpcT6 : cT6.pc = BitVec.ofNat 32 (0x540 + cfg.subrOff))
    (hntL6 : cT6.trapped = false) (hnpL6 : cT6.pendingWb = none)
    (hx1L6 : cT6.regs.X1 = ra) (hx2L6 : cT6.regs.X2 = spInit)
    (hx3L6 : cT6.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx26L6 : cT6.gpioMask = mlkemMask16Bv)
    (himL6 : ImemMatchesImage (shL6.imems.get cfg.cid) cfg.img)
    (hp6L : p6.length = 128) (hpaL6 : readBioWords cfg.cid shL6 polyABase 128 = p6)
    (hvbL6 : readBioWords cfg.cid shL6 vecBufBase 128 = vecBuf)
    (hSpL6_56 : bioReadWord32 cfg.cid shL6 (spInit + (56 : Int64).toBitVec.setWidth 32) =
      cfg.roBase)
    (hSpL6_48 : bioReadWord32 cfg.cid shL6 (spInit + (48 : Int64).toBitVec.setWidth 32) = qinv)
    (hZScAt : bioReadWord32 cfg.cid shL6 (cfg.roBase + (16 : Int64).toBitVec.setWidth 32) =
      0x912fe8a0#32)
    (hZZ0At : bioReadWord32 cfg.cid shL6 (cfg.roBase + (24 : Int64).toBitVec.setWidth 32) =
      0x94921c26#32)
    (hzSc : (0x912fe8a0#32 : BitVec 32) = zSc)
    (hzZ0 : (0x94921c26#32 : BitVec 32) = zZ0)
    (hChkP2S : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttPass2SetupOps cfg.subrOff) = true)
    (hChkP2B : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttPass2BodyOps cfg.subrOff) = true)
    (hChkEpi : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      (inttEpiOps cfg.subrOff) = true) :
    ∃ (cFin : BioCoreState) (shP2' : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid cT6 shL6 clks cFin shP2' [] pcs) ∧
      cFin.pc = ra &&& ~~~1#32 ∧ cFin.trapped = false ∧ cFin.pendingWb = none ∧
      cFin.regs.X2 = spInit ∧ cFin.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      cFin.regs.X4 = qinv ∧ cFin.regs.X8 = cfg.roBase ∧ cFin.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (shP2'.imems.get cfg.cid) cfg.img ∧
      (∀ so : Nat, so < 64 → so % 4 = 0 →
        bioReadWord32 cfg.cid shP2' (spInit + BitVec.ofNat 32 so) =
          bioReadWord32 cfg.cid shL6 (spInit + BitVec.ofNat 32 so)) ∧
      readBioWords cfg.cid shP2' polyABase 128 = inttPass2Spec p6 ∧
      readBioWords cfg.cid shP2' vecBufBase 128 = vecBuf := by
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x600 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  obtain ⟨bias16, hbias16⟩ : ∃ x : BitVec 32, (BitVec.ofNat 32 mlkemQ <<< 4) = x := ⟨_, rfl⟩
  let mkP2S (pcO : Nat) (r5 r6 r7 r10 r14 em : BitVec 32) : BioCoreState :=
    { cT6 with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
               regs := { cT6.regs with X5 := r5, X6 := r6, X7 := r7, X10 := r10, X14 := r14 },
               eventMask := em }
  let cS1 := mkP2S 0x544 cT6.regs.X5 cT6.regs.X6 cT6.regs.X7 cT6.regs.X10 cfg.roBase cT6.eventMask
  let cS2 := mkP2S 0x548 cT6.regs.X5 cT6.regs.X6 zSc cT6.regs.X10 cfg.roBase cT6.eventMask
  let cS3 := mkP2S 0x54c cT6.regs.X5 cT6.regs.X6 zSc cT6.regs.X10 cfg.roBase zZ0
  let cS4 := mkP2S 0x550 cT6.regs.X5 cT6.regs.X6 zSc polyABase cfg.roBase zZ0
  let cS5 := mkP2S 0x554 (polyABase + 256#32) cT6.regs.X6 zSc polyABase cfg.roBase zZ0
  let cS6 := mkP2S 0x558 (polyABase + 256#32) bias16 zSc polyABase cfg.roBase zZ0
  have hP2SEv : evalBioBlockSafe cfg.cid spInit.toNat (inttPass2SetupOps cfg.subrOff) cT6 shL6 =
      some (cS6, shL6) :=
    evalBioBlockSafe_cons (c₁ := cS1) hpcT6 (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcT6, bioGetReg_x2, hx2L6, hSpL6_56, bioSetReg_x14,
        hShift 0x540 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS1, mkP2S, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x14, show cS1.regs.X14 = cfg.roBase from rfl, hZScAt, hzSc, bioSetReg_x7,
        show cS1.pc = BitVec.ofNat 32 (0x544 + cfg.subrOff) from rfl,
        hShift 0x544 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS1, cS2, mkP2S, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x14, show cS2.regs.X14 = cfg.roBase from rfl, hZZ0At, hzZ0, bioSetReg_x27,
        show cS2.pc = BitVec.ofNat 32 (0x548 + cfg.subrOff) from rfl,
        hShift 0x548 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cS4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cS3.regs.X2 = spInit from hx2L6,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x10,
        show cS3.pc = BitVec.ofNat 32 (0x54c + cfg.subrOff) from rfl,
        hShift 0x54c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS3, cS4, mkP2S, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cS4.regs.X10 = polyABase from rfl,
        show (256 : Int64).toBitVec.setWidth 32 = 256#32 from rfl, bioSetReg_x5,
        show cS4.pc = BitVec.ofNat 32 (0x550 + cfg.subrOff) from rfl,
        hShift 0x550 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS4, cS5, mkP2S, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cS6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x3, show cS5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3L6,
        ite_eq_left (by omega : 4 < 32), hbias16, bioSetReg_x6,
        show cS5.pc = BitVec.ofNat 32 (0x554 + cfg.subrOff) from rfl,
        hShift 0x554 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cS5, cS6, mkP2S, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hP2S, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttPass2SetupOps cfg.subrOff) (c₀ := cT6) hntL6 hnpL6 himL6 hChkP2S
      hP2SEv
  obtain ⟨cP2, shP2', _, _, hP2Exec, hpcP2, hntP2, hnpP2, hx1P2, hx2P2, hx3P2, hx26P2, himP2',
    hSpP2', hpaP2, hvbP2⟩ :=
    intt_pass2_loop_exec hok 0 (by omega) (c₀ := cS6) (sh₀ := shL6) (curPA := p6) hoffLt rfl hntL6
      hnpL6 hx2L6 hx3L6 rfl (by change bias16 = _; exact hbias16.symm)
      (by change zSc = _; exact hzSc.symm) (by change polyABase = _; decide) hx26L6
      (by change zZ0 = _; exact hzZ0.symm) himL6 hp6L hpaL6 hvbL6 hChkP2B
  have hSpFin_56 : bioReadWord32 cfg.cid shP2' (spInit + (56 : Int64).toBitVec.setWidth 32) =
      cfg.roBase := (hSpP2' 56 (by omega) (by decide)).trans hSpL6_56
  have hSpFin_48 : bioReadWord32 cfg.cid shP2' (spInit + (48 : Int64).toBitVec.setWidth 32) =
      qinv := (hSpP2' 48 (by omega) (by decide)).trans hSpL6_48
  have hx1Fin : cP2.regs.X1 = ra := hx1P2.trans hx1L6
  let mkEpi (pcO : Nat) (r4 r8 r9 : BitVec 32) : BioCoreState :=
    { cP2 with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
               regs := { cP2.regs with X4 := r4, X8 := r8, X9 := r9 } }
  let cF1 := mkEpi 0x58e cP2.regs.X4 cfg.roBase cP2.regs.X9
  let cF2 := mkEpi 0x590 qinv cfg.roBase cP2.regs.X9
  let cF3 := mkEpi 0x592 qinv cfg.roBase mlkemMask16Bv
  let cFin : BioCoreState := { cF3 with pc := ra &&& ~~~1#32 }
  have hEpiEv : evalBioBlockSafe cfg.cid spInit.toNat (inttEpiOps cfg.subrOff) cP2 shP2' =
      some (cFin, shP2') :=
    evalBioBlockSafe_cons (c₁ := cF1) (hpcP2 (by omega)) (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcP2 (by omega), bioGetReg_x2, hx2P2, hSpFin_56, bioSetReg_x8,
        hShift 0x58c 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cF1, mkEpi, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cF2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cF1.regs.X2 = spInit from hx2P2, hSpFin_48, bioSetReg_x4,
        show cF1.pc = BitVec.ofNat 32 (0x58e + cfg.subrOff) from rfl,
        hShift 0x58e 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cF1, cF2, mkEpi, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cF3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x26, show cF2.gpioMask = mlkemMask16Bv from hx26P2,
        BitVec.zero_add, bioSetReg_x9,
        show cF2.pc = BitVec.ofNat 32 (0x590 + cfg.subrOff) from rfl,
        hShift 0x590 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cF2, cF3, mkEpi, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cFin) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1, show cF3.regs.X1 = ra from hx1Fin,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hEpi, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttEpiOps cfg.subrOff) hntP2 hnpP2 himP2' hChkEpi hEpiEv
  have hSeq := coreIoExec_seq (coreIoExec_seq hP2S hP2Exec) hEpi
  have hpaFin : readBioWords cfg.cid shP2' polyABase 128 = inttPass2Spec p6 := by
    rw [hpaP2]
    unfold inttPass2Spec
    rw [Nat.sub_zero, ← List.range_eq_range']
  exact ⟨cFin, shP2', _, _,
    (fun clks hcl => by have h := hSeq clks hcl; simp only [List.append_nil] at h; exact h),
    rfl, hntP2, hnpP2, hx2P2, hx3P2, rfl, rfl, rfl, himP2', hSpP2', hpaFin, hvbP2⟩

/-- **Complete End-to-End Pure `CoreIoExec` for `.L_intt_1c`** (`0x438..0x592 + subrOff → ra`,
ZERO FIFO IO!) on BOTH Core 1 and Core 2: updates `POLY_A ↦ fwInttPolyA polyA`, restores
`(x4, x8, x9)`, and preserves `sp[0]`, `sp[8]`, `VEC_BUF`, and `ImemMatchesImage`! -/
theorem intt_1c_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {polyA vecBuf : List (BitVec 32)}
    (hoffLt : cfg.subrOff < 0x100)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x438 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hStatic : inttFullStaticOk cfg) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      bioReadWord32 cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = fwInttPolyA polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  rcases hStatic with ⟨hChkPro, hChkPre, hChkGsS, hChkGsH, hChkGsBH, hChkGsJ, hChkGsBT,
    hChkSkip, hChkM8En, hChkM8B, hChkM8S, hChkM8Ex, hChkP2S, hChkP2B, hChkEpi⟩
  have hse := hok.subrOffEven
  have hShift : ∀ a sz, a < 0x5a0 → sz < 32 → a % 2 = 0 → sz % 2 = 0 →
      (BitVec.ofNat 32 (a + cfg.subrOff) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
        BitVec.ofNat 32 ((a + sz) + cfg.subrOff) :=
    fun a sz ha hsz h2 hs2 => bv32_shift_pc_add a cfg.subrOff sz h2 hse hs2 (by omega)
  have hZOneAt : ∀ sh, ImemMatchesImage (sh.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid sh (cfg.roBase + (8 : Int64).toBitVec.setWidth 32) = 0x0013afb8#32 := by
    intro sh himS
    have h := rodata_word_eq hok himS 2 (by omega)
    have hs := mlkemConstsWords_scalars.2.2.1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [← hok.roConsts, List.length_take, hok.roLen]; omega)] at hs
    exact h.trans hs
  have hZScAt : ∀ sh, ImemMatchesImage (sh.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid sh (cfg.roBase + (16 : Int64).toBitVec.setWidth 32) =
        0x912fe8a0#32 := by
    intro sh himS
    have h := rodata_word_eq hok himS 4 (by omega)
    have hs := mlkemConstsWords_scalars.2.2.2.2.1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [← hok.roConsts, List.length_take, hok.roLen]; omega)] at hs
    exact h.trans hs
  have hZZ0At : ∀ sh, ImemMatchesImage (sh.imems.get cfg.cid) cfg.img →
      bioReadWord32 cfg.cid sh (cfg.roBase + (24 : Int64).toBitVec.setWidth 32) =
        0x94921c26#32 := by
    intro sh himS
    have h := rodata_word_eq hok himS 6 (by omega)
    have hs := mlkemConstsWords_scalars.2.2.2.2.2.1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [← hok.roConsts, List.length_take, hok.roLen]; omega)] at hs
    exact h.trans hs
  -- Opaque FVars for constants and intermediate polynomial states
  obtain ⟨qinv, hqinv⟩ : ∃ x, mlkemQInv32Bv = x := ⟨_, rfl⟩
  obtain ⟨zOne, hzOne⟩ : ∃ x : BitVec 32, (0x0013afb8#32 : BitVec 32) = x := ⟨_, rfl⟩
  obtain ⟨zSc, hzSc⟩ : ∃ x : BitVec 32, (0x912fe8a0#32 : BitVec 32) = x := ⟨_, rfl⟩
  obtain ⟨zZ0, hzZ0⟩ : ∃ x : BitVec 32, (0x94921c26#32 : BitVec 32) = x := ⟨_, rfl⟩
  obtain ⟨qq1, hqq1⟩ : ∃ x : BitVec 32,
    ((BitVec.ofNat 32 mlkemQ <<< 16) ||| BitVec.ofNat 32 mlkemQ) = x := ⟨_, rfl⟩
  obtain ⟨qq1s, hqq1s⟩ : ∃ x : BitVec 32, (BitVec.ofNat 32 mlkemQ <<< 16) = x := ⟨_, rfl⟩
  have hqq1Or : qq1s ||| BitVec.ofNat 32 mlkemQ = qq1 := by rw [← hqq1s, ← hqq1]
  -- 1. Prologue (0x438..0x444 -> 0x448)
  let shP1 := bioWriteWord32 cfg.cid sh₀ (spInit + BitVec.ofNat 32 56) cfg.roBase
  let shP2 := bioWriteWord32 cfg.cid shP1 (spInit + BitVec.ofNat 32 48) qinv
  have hF56 :=
    stack_writeWord_frame (cid := cfg.cid) (sh := sh₀) 56 cfg.roBase (by omega) (by decide) hpa hvb
  have hF48 :=
    stack_writeWord_frame (cid := cfg.cid) (sh := shP1) 48 qinv (by omega) (by decide) hF56.2.2.1
      hF56.2.2.2
  have hSpP2_56 : bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 56) = cfg.roBase :=
    (hF48.2.1 56 (by omega) (by decide) (by omega)).trans hF56.1
  have hSpP2_48 : bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 48) = qinv := hF48.1
  have hSpP2_0 : bioReadWord32 cfg.cid shP2 spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    ((hF48.2.1 0 (by omega) (by decide) (by omega)).trans
      (hF56.2.1 0 (by omega) (by decide) (by omega)))
  have hSpP2_8 : bioReadWord32 cfg.cid shP2 (spInit + 8#32) =
    bioReadWord32 cfg.cid sh₀ (spInit + 8#32) :=
    (hF48.2.1 8 (by omega) (by decide) (by omega)).trans
      (hF56.2.1 8 (by omega) (by decide) (by omega))
  let mkPro (pcO : Nat) (r10 r11 em : BitVec 32) : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
              regs := { c₀.regs with X10 := r10, X11 := r11 }, eventMask := em }
  let cP1 := mkPro 0x43c c₀.regs.X10 c₀.regs.X11 c₀.eventMask
  let cP2 := mkPro 0x43e c₀.regs.X10 c₀.regs.X11 c₀.eventMask
  let cP3 := mkPro 0x440 polyABase c₀.regs.X11 c₀.eventMask
  let cP4 := mkPro 0x444 polyABase vecBufBase c₀.eventMask
  let cP5 := mkPro 0x448 polyABase vecBufBase zOne
  have hImP2 : ImemMatchesImage (shP2.imems.get cfg.cid) cfg.img :=
    imemMatchesImage_bioWriteMasked
      (imemMatchesImage_bioWriteMasked him (Nat.le_trans hok.imemLenLt (by decide)) (by decide))
      (Nat.le_trans hok.imemLenLt (by decide)) (by decide)
  have hProEv : evalBioBlockSafe cfg.cid spInit.toNat (inttProOps cfg.subrOff) c₀ sh₀ =
    some (cP5, shP2) :=
    evalBioBlockSafe_cons (c₁ := cP1) (sh₁ := shP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, bioGetReg_x8, hx2, hx8,
        show (56 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 56 from rfl,
        ite_eq_left (by decide), ite_eq_left (by decide),
        hShift 0x438 4 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP2) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x4, show cP1.regs.X2 = spInit from hx2,
        show cP1.regs.X4 = qinv from hx4.trans hqinv,
        show (48 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 48 from rfl,
        ite_eq_left (by decide), ite_eq_left (by decide),
        show cP1.pc = BitVec.ofNat 32 (0x43c + cfg.subrOff) from rfl,
        hShift 0x43c 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cP3) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cP2.regs.X2 = spInit from hx2,
        show spInit + (64 : Int64).toBitVec.setWidth 32 = polyABase by decide, bioSetReg_x10,
        show cP2.pc = BitVec.ofNat 32 (0x43e + cfg.subrOff) from rfl,
        hShift 0x43e 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP2, cP3, mkPro, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP4) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cP3.regs.X10 = polyABase from rfl,
        show polyABase + (512 : Int64).toBitVec.setWidth 32 = vecBufBase by decide, bioSetReg_x11,
        show cP3.pc = BitVec.ofNat 32 (0x440 + cfg.subrOff) from rfl,
        hShift 0x440 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cP3, cP4, mkPro, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cP5) (sh₁ := shP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, show cP4.regs.X8 = cfg.roBase from hx8, hZOneAt shP2 hImP2, hzOne,
        bioSetReg_x27, show cP4.pc = BitVec.ofNat 32 (0x444 + cfg.subrOff) from rfl,
        hShift 0x444 4 (by omega) (by omega) (by decide) (by decide)])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPro, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttProOps cfg.subrOff) hnt hnp him hChkPro hProEv
  -- 2. Pre-reduce loop (0x448..0x46c -> 0x470)
  obtain ⟨cPre, shPre, _, _, hPreExec, hpcPre, hntPre, hnpPre, hx1Pre, hx2Pre, hx3Pre, hx4Pre,
    hx8Pre, hx9Pre, himPre, hSpPre, hpaPre, hvbPre⟩ :=
    intt_pre_loop_exec hok 0 (by omega) (c₀ := cP5) (sh₀ := shP2) (curPA := polyA) hoffLt rfl hnt
      hnp
      hx2 hx3 hx4 hx8 hx9 (by change polyABase = _; decide) rfl
      (by change zOne = _; exact hzOne.symm)
      hImP2 hpaL hF48.2.2.1 hF48.2.2.2 hChkPre
  obtain ⟨p0, hp0⟩ : ∃ x, inttPreSpec polyA = x := ⟨_, rfl⟩
  have hpaPre' : readBioWords cfg.cid shPre polyABase 128 = p0 := by
    rw [hpaPre, ← hp0]; unfold inttPreSpec; rw [Nat.sub_zero, ← List.range_eq_range']
  have hp0L : p0.length = 128 := by rw [← hp0, inttPreSpec_length, hpaL]
  -- 3. GS setup (0x470..0x480 -> 0x484)
  let mkGsS (pcO : Nat) (r4 r5 r8 r9 r15 gm : BitVec 32) : BioCoreState :=
    { cPre with pc := BitVec.ofNat 32 (pcO + cfg.subrOff),
                regs := { cPre.regs with X4 := r4, X5 := r5, X8 := r8, X9 := r9, X15 := r15 },
                gpioMask := gm }
  let cG1 :=
    mkGsS 0x474 qinv cPre.regs.X5 cfg.roBase mlkemMask16Bv (cfg.roBase + 302#32) cPre.gpioMask
  let cG2 :=
    mkGsS 0x476 qinv cPre.regs.X5 cfg.roBase mlkemMask16Bv (cfg.roBase + 302#32) mlkemMask16Bv
  let cG3 := mkGsS 0x478 qinv cPre.regs.X5 cfg.roBase qinv (cfg.roBase + 302#32) mlkemMask16Bv
  let cG4 :=
    mkGsS 0x47a (cfg.roBase + 302#32) cPre.regs.X5 cfg.roBase qinv (cfg.roBase +
      302#32) mlkemMask16Bv
  let cG5 :=
    mkGsS 0x47c (cfg.roBase + 302#32) 4#32 cfg.roBase qinv (cfg.roBase + 302#32) mlkemMask16Bv
  let cG6 := mkGsS 0x480 (cfg.roBase + 302#32) 4#32 qq1s qinv (cfg.roBase + 302#32) mlkemMask16Bv
  let cG7 := mkGsS 0x484 (cfg.roBase + 302#32) 4#32 qq1 qinv (cfg.roBase + 302#32) mlkemMask16Bv
  have hGsSEv : evalBioBlockSafe cfg.cid spInit.toNat (inttGsSetupOps cfg.subrOff) cPre shPre =
    some (cG7, shPre) :=
    evalBioBlockSafe_cons (c₁ := cG1) (hpcPre (by omega)) (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpcPre (by omega), bioGetReg_x8, hx8Pre, show (302 : Int64).toBitVec.setWidth 32 =
        302#32 from rfl,
        bioSetReg_x15, hShift 0x470 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG1, mkGsS, BioRegs.set]; rw [hx4Pre, hqinv, hx8Pre, hx9Pre]) <|
    evalBioBlockSafe_cons (c₁ := cG2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x9, show cG1.regs.X9 = mlkemMask16Bv from rfl, BitVec.zero_add,
        bioSetReg_x26, show cG1.pc = BitVec.ofNat 32 (0x474 + cfg.subrOff) from rfl,
        hShift 0x474 2 (by omega) (by omega) (by decide) (by decide)]) <|
    evalBioBlockSafe_cons (c₁ := cG3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x4, show cG2.regs.X4 = qinv from rfl, BitVec.zero_add,
        bioSetReg_x9, show cG2.pc = BitVec.ofNat 32 (0x476 + cfg.subrOff) from rfl,
        hShift 0x476 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG2, cG3, mkGsS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cG4) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x15, show cG3.regs.X15 = cfg.roBase + 302#32 from rfl,
        BitVec.zero_add,
        bioSetReg_x4, show cG3.pc = BitVec.ofNat 32 (0x478 + cfg.subrOff) from rfl,
        hShift 0x478 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG3, cG4, mkGsS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cG5) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, BitVec.zero_add, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        bioSetReg_x5, show cG4.pc = BitVec.ofNat 32 (0x47a + cfg.subrOff) from rfl,
        hShift 0x47a 2 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG4, cG5, mkGsS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cG6) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x3, show cG5.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3Pre,
        ite_eq_left (by omega : 16 < 32), hqq1s, bioSetReg_x8,
        show cG5.pc = BitVec.ofNat 32 (0x47c + cfg.subrOff) from rfl,
        hShift 0x47c 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG5, cG6, mkGsS, BioRegs.set]) <|
    evalBioBlockSafe_cons (c₁ := cG7) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x8, bioGetReg_x3, show cG6.regs.X8 = qq1s from rfl,
        show cG6.regs.X3 = BitVec.ofNat 32 mlkemQ from hx3Pre, hqq1Or, bioSetReg_x8,
        show cG6.pc = BitVec.ofNat 32 (0x480 + cfg.subrOff) from rfl,
        hShift 0x480 4 (by omega) (by omega) (by decide) (by decide)]
      dsimp only [cG6, cG7, mkGsS, BioRegs.set])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hGsS, _, _, _⟩ :=
    coreIoExec_bioBlock hok (inttGsSetupOps cfg.subrOff) hntPre hnpPre himPre hChkGsS hGsSEv
  -- 4. Layer 1 (wLen=1, nBlocks=64, zStart=127, bias=qq1) + skip-mid
  obtain ⟨cL1, shL1, _, _, hL1, hpcL1, hntL1, hnpL1, hx1L1, hx2L1, hx3L1, hx4L1, hx5L1, hx8L1,
    hx9L1,
    hx26L1, himL1, hSpL1, hpaL1, hvbL1⟩ :=
    intt_gs_layer_exec hok (wLen := 1) (nBlocks := 64) (zStart := 127) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cG7) (sh₀ := shPre) (bias := qq1) hoffLt rfl hntPre hnpPre hx2Pre
        hx3Pre
      rfl rfl rfl (by change qinv = _; exact hqinv.symm) rfl himPre hp0L hpaPre' hvbPre
      hChkGsH hChkGsBH hChkGsJ hChkGsBT
  obtain ⟨p1, hp1⟩ : ∃ x, inttGsLayerSpec 1 64 127 qq1 p0 = x := ⟨_, rfl⟩
  have hpaL1' : readBioWords cfg.cid shL1 polyABase 128 = p1 := hpaL1.trans hp1
  have hp1L : p1.length = 128 := by rw [← hp1, inttGsLayerSpec_length, hp0L]
  have hT1 :=
    intt_gs_skip_mid_exec hok (wLen := 1) (bias := qq1) hoffLt (.inl rfl) hpcL1 hntL1 hnpL1 hx5L1
      hx8L1 himL1 hChkSkip
  -- 5. Layer 2 (wLen=2, nBlocks=32, zStart=63, bias=qq1 <<< 1) + skip-mid
  obtain ⟨b2, hb2⟩ : ∃ x, qq1 <<< 1 = x := ⟨_, rfl⟩
  have hb2S : b2 <<< 1 = qq1 <<< 2 := by
    rw [← hb2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]
  let cT1 : BioCoreState :=
    { cL1 with pc := BitVec.ofNat 32 (0x484 + cfg.subrOff),
               regs :=
                { cL1.regs with
                  X5 := BitVec.ofNat 32 (4 * (2 * 1)), X8 := qq1 <<< 1,
                  X12 := 128#32 } }
  obtain ⟨cL2, shL2, _, _, hL2, hpcL2, hntL2, hnpL2, hx1L2, hx2L2, hx3L2, hx4L2, hx5L2, hx8L2,
    hx9L2,
    hx26L2, himL2, hSpL2, hpaL2, hvbL2⟩ :=
    intt_gs_layer_exec hok (wLen := 2) (nBlocks := 32) (zStart := 63) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cT1) (sh₀ := shL1) (bias := b2) hoffLt rfl hntL1 hnpL1 hx2L1
        hx3L1
      hx4L1 rfl hb2 hx9L1 hx26L1 himL1 hp1L hpaL1' hvbL1 hChkGsH hChkGsBH hChkGsJ hChkGsBT
  obtain ⟨p2, hp2⟩ : ∃ x, inttGsLayerSpec 2 32 63 b2 p1 = x := ⟨_, rfl⟩
  have hpaL2' : readBioWords cfg.cid shL2 polyABase 128 = p2 := hpaL2.trans hp2
  have hp2L : p2.length = 128 := by rw [← hp2, inttGsLayerSpec_length, hp1L]
  have hT2 :=
    intt_gs_skip_mid_exec hok (wLen := 2) (bias := b2) hoffLt (.inr (.inl rfl)) hpcL2 hntL2 hnpL2
      hx5L2 hx8L2 himL2 hChkSkip
  -- 6. Layer 3 (wLen=4, nBlocks=16, zStart=31, bias=qq1 <<< 2) + skip-mid
  obtain ⟨b3, hb3⟩ : ∃ x, b2 <<< 1 = x := ⟨_, rfl⟩
  have hb3Eq : b3 = qq1 <<< 2 := hb3.symm.trans hb2S
  have hb3S : b3 <<< 1 = qq1 <<< 3 := by
    rw [hb3Eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]
  let cT2 : BioCoreState :=
    { cL2 with pc := BitVec.ofNat 32 (0x484 + cfg.subrOff),
               regs :=
                { cL2.regs with
                  X5 := BitVec.ofNat 32 (4 * (2 * 2)), X8 := b2 <<< 1,
                  X12 := 128#32 } }
  obtain ⟨cL3, shL3, _, _, hL3, hpcL3, hntL3, hnpL3, hx1L3, hx2L3, hx3L3, hx4L3, hx5L3, hx8L3,
    hx9L3,
    hx26L3, himL3, hSpL3, hpaL3, hvbL3⟩ :=
    intt_gs_layer_exec hok (wLen := 4) (nBlocks := 16) (zStart := 31) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cT2) (sh₀ := shL2) (bias := b3) hoffLt rfl hntL2 hnpL2 hx2L2
        hx3L2
      hx4L2 rfl hb3 hx9L2 hx26L2 himL2 hp2L hpaL2' hvbL2 hChkGsH hChkGsBH hChkGsJ hChkGsBT
  obtain ⟨p3, hp3⟩ : ∃ x, inttGsLayerSpec 4 16 31 b3 p2 = x := ⟨_, rfl⟩
  have hpaL3' : readBioWords cfg.cid shL3 polyABase 128 = p3 := hpaL3.trans hp3
  have hp3L : p3.length = 128 := by rw [← hp3, inttGsLayerSpec_length, hp2L]
  have hT3 :=
    intt_gs_skip_mid_exec hok (wLen := 4) (bias := b3) hoffLt (.inr (.inr (.inl rfl))) hpcL3 hntL3
      hnpL3 hx5L3 hx8L3 himL3 hChkSkip
  -- 7. Layer 4 (wLen=8, nBlocks=8, zStart=15, bias=qq1 <<< 3) + mid8
  obtain ⟨b4, hb4⟩ : ∃ x, b3 <<< 1 = x := ⟨_, rfl⟩
  have hb4Eq : b4 = qq1 <<< 3 := hb4.symm.trans hb3S
  let cT3 : BioCoreState :=
    { cL3 with pc := BitVec.ofNat 32 (0x484 + cfg.subrOff),
               regs :=
                { cL3.regs with
                  X5 := BitVec.ofNat 32 (4 * (2 * 4)), X8 := b3 <<< 1,
                  X12 := 128#32 } }
  obtain ⟨cL4, shL4, _, _, hL4, hpcL4, hntL4, hnpL4, hx1L4, hx2L4, hx3L4, hx4L4, hx5L4, hx8L4,
    hx9L4,
    hx26L4, himL4, hSpL4, hpaL4, hvbL4⟩ :=
    intt_gs_layer_exec hok (wLen := 8) (nBlocks := 8) (zStart := 15) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cT3) (sh₀ := shL3) (bias := b4) hoffLt rfl hntL3 hnpL3 hx2L3
        hx3L3
      hx4L3 rfl hb4 hx9L3 hx26L3 himL3 hp3L hpaL3' hvbL3 hChkGsH hChkGsBH hChkGsJ hChkGsBT
  obtain ⟨p4, hp4⟩ : ∃ x, inttGsLayerSpec 8 8 15 b4 p3 = x := ⟨_, rfl⟩
  have hpaL4' : readBioWords cfg.cid shL4 polyABase 128 = p4 := hpaL4.trans hp4
  have hp4L : p4.length = 128 := by rw [← hp4, inttGsLayerSpec_length, hp3L]
  have hSpL4_all : ∀ so, so < 64 → so % 4 = 0 →
      bioReadWord32 cfg.cid shL4 (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 so) :=
    fun so hso hs4 => (hSpL4 so hso hs4).trans ((hSpL3 so hso hs4).trans ((hSpL2 so hso hs4).trans
      ((hSpL1 so hso hs4).trans (hSpPre so hso hs4))))
  have hSpL4_56 : bioReadWord32 cfg.cid shL4 (spInit + (56 : Int64).toBitVec.setWidth 32) =
    cfg.roBase :=
    (hSpL4_all 56 (by omega) (by decide)).trans hSpP2_56
  -- Mid8 enter + loop + exit (0x4dc..0x53c -> 0x484)
  obtain ⟨cX6, shM8, _, _, hM8Stage, hpcX6, hntM8, hnpM8, hx1M8, hx2M8, hx3M8, hx4M8, hx5X6, hx8X6,
    hx9M8, hx26M8, himM8, hSpM8, hpaM8, hvbM8⟩ :=
    intt_mid8_stage_exec hok hoffLt hpcL4 hntL4 hnpL4 hx2L4 hx3L4 hx4L4 hx5L4 hx8L4 hx9L4 hx26L4
      himL4 hp4L hpaL4' hvbL4 hSpL4_56 (hZOneAt shL4 himL4) hzOne hqq1s hqq1Or hb3Eq hChkM8En
      hChkM8B hChkM8S hChkM8Ex
  obtain ⟨p4m, hp4m⟩ : ∃ x, inttMid8Spec p4 = x := ⟨_, rfl⟩
  have hpaM8' : readBioWords cfg.cid shM8 polyABase 128 = p4m := hpaM8.trans hp4m
  have hp4mL : p4m.length = 128 := by rw [← hp4m, inttMid8Spec_length, hp4L]
  -- 8. Layer 5 (wLen=16, nBlocks=4, zStart=7, bias=b3 = qq1 <<< 2) + skip-mid
  obtain ⟨cL5, shL5, _, _, hL5, hpcL5, hntL5, hnpL5, hx1L5, hx2L5, hx3L5, hx4L5, hx5L5, hx8L5,
    hx9L5,
    hx26L5, himL5, hSpL5, hpaL5, hvbL5⟩ :=
    intt_gs_layer_exec hok (wLen := 16) (nBlocks := 4) (zStart := 7) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cX6) (sh₀ := shM8) (bias := b3) hoffLt hpcX6 hntM8 hnpM8 hx2M8
      hx3M8 hx4M8 hx5X6 hx8X6 hx9M8 hx26M8 himM8 hp4mL hpaM8' hvbM8 hChkGsH hChkGsBH hChkGsJ
      hChkGsBT
  obtain ⟨p5, hp5⟩ : ∃ x, inttGsLayerSpec 16 4 7 b3 p4m = x := ⟨_, rfl⟩
  have hpaL5' : readBioWords cfg.cid shL5 polyABase 128 = p5 := hpaL5.trans hp5
  have hp5L : p5.length = 128 := by rw [← hp5, inttGsLayerSpec_length, hp4mL]
  have hT5 :=
    intt_gs_skip_mid_exec hok (wLen := 16) (bias := b3) hoffLt (.inr (.inr (.inr (.inl rfl)))) hpcL5
      hntL5 hnpL5 hx5L5 hx8L5 himL5 hChkSkip
  -- 9. Layer 6 (wLen=32, nBlocks=2, zStart=3, bias=b4 = qq1 <<< 3) + skip-mid -> 0x540
  let cT5 : BioCoreState :=
    { cL5 with pc := BitVec.ofNat 32 (0x484 + cfg.subrOff),
               regs :=
                { cL5.regs with
                  X5 := BitVec.ofNat 32 (4 * (2 * 16)), X8 := b3 <<< 1,
                  X12 := 128#32 } }
  obtain ⟨cL6, shL6, _, _, hL6, hpcL6, hntL6, hnpL6, hx1L6, hx2L6, hx3L6, hx4L6, hx5L6, hx8L6,
    hx9L6,
    hx26L6, himL6, hSpL6, hpaL6, hvbL6⟩ :=
    intt_gs_layer_exec hok (wLen := 32) (nBlocks := 2) (zStart := 3) (by omega) (by omega)
      (by omega)
      (by omega) (by omega) (c₀ := cT5) (sh₀ := shL5) (bias := b4) hoffLt rfl hntL5 hnpL5 hx2L5
        hx3L5
      hx4L5 rfl hb4 hx9L5 hx26L5 himL5 hp5L hpaL5' hvbL5 hChkGsH hChkGsBH hChkGsJ hChkGsBT
  obtain ⟨p6, hp6⟩ : ∃ x, inttGsLayerSpec 32 2 3 b4 p5 = x := ⟨_, rfl⟩
  have hpaL6' : readBioWords cfg.cid shL6 polyABase 128 = p6 := hpaL6.trans hp6
  have hp6L : p6.length = 128 := by rw [← hp6, inttGsLayerSpec_length, hp5L]
  have hT6 :=
    intt_gs_skip_mid_exec hok (wLen := 32) (bias := b4) hoffLt (.inr (.inr (.inr (.inr rfl)))) hpcL6
      hntL6 hnpL6 hx5L6 hx8L6 himL6 hChkSkip
  have hSpL6_all : ∀ so, so < 64 → so % 4 = 0 →
      bioReadWord32 cfg.cid shL6 (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 so) :=
    fun so hso hs4 =>
      (hSpL6 so hso hs4).trans
        ((hSpL5 so hso hs4).trans ((hSpM8 so hso hs4).trans (hSpL4_all so hso hs4)))
  have hSpL6_56 : bioReadWord32 cfg.cid shL6 (spInit + (56 : Int64).toBitVec.setWidth 32) =
    cfg.roBase :=
    (hSpL6_all 56 (by omega) (by decide)).trans hSpP2_56
  -- 10-12. Pass 2 setup + loop + epilogue (0x540..0x592 -> ra)
  let cT6 : BioCoreState :=
    { cL6 with pc := BitVec.ofNat 32 (0x540 + cfg.subrOff),
               regs := { cL6.regs with X5 := BitVec.ofNat 32 (4 * (2 * 32)),
                                       X8 := b4 <<< 1, X12 := 128#32 } }
  have hSpL6_48 : bioReadWord32 cfg.cid shL6 (spInit + (48 : Int64).toBitVec.setWidth 32) =
      qinv := (hSpL6_all 48 (by omega) (by decide)).trans hSpP2_48
  have hx1T6 : cT6.regs.X1 = c₀.regs.X1 :=
    hx1L6.trans
      (hx1L5.trans (hx1M8.trans (hx1L4.trans (hx1L3.trans (hx1L2.trans (hx1L1.trans hx1Pre))))))
  obtain ⟨cFin, shP2', _, _, hP2Epi, hpcFin, hntP2, hnpP2, hx2P2, hx3P2, hx4P2, hx8P2, hx9P2,
    himP2', hSpP2', hpaP2, hvbP2⟩ :=
    intt_pass2_epi_stage_exec hok hoffLt (cT6 := cT6) (shL6 := shL6) rfl hntL6 hnpL6 hx1T6 hx2L6
      hx3L6 hx26L6 himL6 hp6L hpaL6' hvbL6 hSpL6_56 hSpL6_48 (hZScAt shL6 himL6)
      (hZZ0At shL6 himL6) hzSc hzZ0 hChkP2S hChkP2B hChkEpi
  have hSpFin_all : ∀ so, so < 64 → so % 4 = 0 →
      bioReadWord32 cfg.cid shP2' (spInit + BitVec.ofNat 32 so) =
        bioReadWord32 cfg.cid shP2 (spInit + BitVec.ofNat 32 so) :=
    fun so hso hs4 => (hSpP2' so hso hs4).trans (hSpL6_all so hso hs4)
  -- Chain all stages
  have h1 := coreIoExec_seq hPro hPreExec
  have h2 := coreIoExec_seq h1 hGsS
  have h3 := coreIoExec_seq (coreIoExec_seq h2 hL1) hT1
  have h4 := coreIoExec_seq (coreIoExec_seq h3 hL2) hT2
  have h5 := coreIoExec_seq (coreIoExec_seq h4 hL3) hT3
  have h7 := coreIoExec_seq (coreIoExec_seq h5 hL4) hM8Stage
  have h8 := coreIoExec_seq (coreIoExec_seq h7 hL5) hT5
  have h9 := coreIoExec_seq (coreIoExec_seq h8 hL6) hT6
  have hAll := coreIoExec_seq h9 hP2Epi
  have hpaFin : readBioWords cfg.cid shP2' polyABase 128 = fwInttPolyA polyA := by
    rw [hpaP2]
    unfold fwInttPolyA
    rw [← hp6, ← hp5, ← hp4m, ← hp4, ← hp3, ← hp2, ← hp1, ← hp0, hb4Eq, hb3Eq, ← hb2, ← hqq1]
  refine ⟨cFin, shP2', _, _,
    (fun clks hcl => by have h := hAll clks hcl; simp only [List.append_nil] at h; exact h),
    hpcFin, hntP2, hnpP2, hx2P2, hx3P2, hx4P2.trans hqinv.symm, hx8P2, hx9P2, himP2',
    (hSpFin_all 0 (by omega) (by decide)).trans hSpP2_0,
    (hSpFin_all 8 (by omega) (by decide)).trans hSpP2_8,
    hpaFin, hvbP2⟩

/-- Core 1 (`k4_mlkem3_768_prod_c1`) complete end-to-end pure `CoreIoExec` for `.L_intt_1c`. -/
theorem c1_intt_1c_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = 0x438#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1Cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c1Cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = bioReadWord32 c1Cfg.cid sh₀ spInit ∧
      bioReadWord32 c1Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c1Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = fwInttPolyA polyA ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  intt_1c_exec c1Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
    c1_inttFullStaticOk

/-- Core 2 (`k4_mlkem3_768_prod_c2`) complete end-to-end pure `CoreIoExec` for `.L_intt_1c`. -/
theorem c2_intt_1c_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = 0x450#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2Cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (pcs : List (BitVec 32)) (nSteps : Nat),
      (∀ clks : List (BitVec 30), clks.length = nSteps →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁ [] pcs) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2Cfg.roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      bioReadWord32 c2Cfg.cid sh₁ (spInit + 8#32) = bioReadWord32 c2Cfg.cid sh₀ (spInit + 8#32) ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = fwInttPolyA polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf :=
  intt_1c_exec c2Cfg_ok (by decide) hpc hnt hnp hx2 hx3 hx4 hx8 hx9 him hpaL hpa hvb
    c2_inttFullStaticOk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
