/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.StepEngineBlock
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Control-Flow, Event-Wait, Clock-Read, & Halt Step Lemmas (`P256.Verify4Bio.StepEngine`)

Single-step reflective checkers and `CoreIoExec` lemmas for `JAL`, `JALR`, conditional
branches (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`), `evWait` (`mv rd, x30`), `readClk`
(`mv rd, x31`), and `.hword 0x0000` halt across all 4 `p256_verify_4bio_mega` cores.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Reflective Single-Instruction Checkers -/

def checkJalAt (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc < megaTextBytes cid &&
  (pc + 2 < megaTextBytes cid || (megaHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rd &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

def checkJalrAt (cid : CoreId) (pc : Nat) (rs1 : Reg) : Bool :=
  pc % 2 == 0 && pc < megaTextBytes cid &&
  (pc + 2 < megaTextBytes cid || (megaHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rs1 &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d &&
      match d.instr.op with
      | .JALR .x0 r1 (.int64 ofs') => r1 == rs1 && ofs' == 0
      | _ => false
  | none => false

def branchCond (kind : Nat) (v1 v2 : W32) : Bool :=
  match kind with
  | 0 => v1 == v2
  | 1 => v1 != v2
  | 2 => v1.slt v2
  | 3 => !v1.slt v2
  | 4 => v1.ult v2
  | _ => !v1.ult v2

def checkBranchAt (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < megaTextBytes cid && isSReg rs1 && isSReg rs2 &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match kind, d.instr.op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 4, .BLTU r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 5, .BGEU r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false
  | none => false

def checkEvWaitAt (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < megaTextBytes cid && isWritableSReg rd &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x30
      | .ADDI r s (.int64 imm) => r == rd && s == .x30 && imm == 0
      | _ => false
  | none => false

def checkReadClkAt (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < megaTextBytes cid && isWritableSReg rd &&
  match megaDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x31
      | .ADDI r s (.int64 imm) => r == rd && s == .x31 && imm == 0
      | _ => false
  | none => false

def checkHaltAt (cid : CoreId) (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < megaTextBytes cid && (megaHwAt cid (pc / 2) == 0#16)

/-! ## 2. Clean-Op Lemmas for Control Flow & Event/Clock -/

private theorem int64_add_setWidth32 (a : W32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.zeroExtend]
  have ha := a.isLt
  have ho := ofs.toBitVec.isLt
  omega

private theorem stepCoreCleanOp_jal (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd : Reg) (ofs : Int64) (sz : Nat) (hrd : isSReg rd = true) :
    let pc32 := c.pc &&& ~~~1#32
    let link := (pc32 + w32 sz) &&& ~~~1#32
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.JAL rd (.int64 ofs)) sz =
      ({ setSReg c rd link with pc := tgt }, sh, .stepped) := by
  have hcw := sreg_no_wb hrd sh env
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, setSReg,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · have hrdW : isWritableSReg rd = true := by
      unfold isWritableSReg
      simp [bne, reg_beq_false h0, hrd]
    have hdw := sreg_applyDeviceWrite hrdW c sh
    simp only [reg_beq_false h0, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ h0 _, hcw, hdw, int64_setWidth32_zeroExtend, int64_add_setWidth32,
      bv32_mask_not1_idem]

private theorem stepCoreCleanOp_jalr (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rs1 : Reg) (sz : Nat) (h1 : isSReg rs1 = true) :
    stepCoreCleanOp cid c sh env (.JALR .x0 rs1 (.int64 0)) sz =
      ({ c with pc := getSReg c rs1 &&& ~~~1#32 }, sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have he1 := sreg_no_event h1
  have hrb : checkArchReadBlock c sh (.JALR .x0 rs1 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm1, he1]
    rfl
  have ham : archFifoRdMask (.JALR .x0 rs1 (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1]
    rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .JALR .x0 rs1 (.int64 0)) rfl h1
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, Config.bits, Xlen.bits, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hg1,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

private def mkBranchOp (kind : Nat) (r1 r2 : Reg) (ofs : Int64) : Operation :=
  match kind with
  | 0 => .BEQ r1 r2 (.int64 ofs)
  | 1 => .BNE r1 r2 (.int64 ofs)
  | 2 => .BLT r1 r2 (.int64 ofs)
  | 3 => .BGE r1 r2 (.int64 ofs)
  | 4 => .BLTU r1 r2 (.int64 ofs)
  | _ => .BGEU r1 r2 (.int64 ofs)

private theorem stepCoreCleanOp_branch (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (kind : Nat) (r1 r2 : Reg) (ofs : Int64) (sz : Nat)
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    let pc32 := c.pc &&& ~~~1#32
    let nextPc := (pc32 + w32 sz) &&& ~~~1#32
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (mkBranchOp kind r1 r2 ofs) sz =
      ({ c with pc := if branchCond kind (getSReg c r1) (getSReg c r2) then tgt else nextPc },
       sh, .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hFinish : ∀ op' : Operation, opSrcRegs op' = (some r1, some r2) →
      checkArchReadBlock c sh op' = none ∧
      archFifoRdMask op' = 0#4 ∧
      (archEvalRegs cid c sh env op').get r1 = getSReg c r1 ∧
      (archEvalRegs cid c sh env op').get r2 = getSReg c r2 := fun op' hs =>
    ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd; rw [hs]; simp only [hm1, hm2, he1,
      he2]; rfl,
     by unfold archFifoRdMask; rw [hs]; dsimp only; rw [hm1, hm2]; rfl,
     archEvalRegs_get_sreg_2 cid c sh env hs h1 h2⟩
  rcases kind with _ | _ | _ | _ | _ | _
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BEQ r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c r1 == getSReg c r2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BNE r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp, bne]
    simp only [hg1, hg2]
    by_cases h : (getSReg c r1 == getSReg c r2) = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
    · simp only [Bool.eq_false_iff.mpr h, Bool.not_false, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BLT r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c r1).slt (getSReg c r2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BGE r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c r1).slt (getSReg c r2) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BLTU r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c r1).ult (getSReg c r2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BGEU r1 r2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchCond
    simp only [mkBranchOp]
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c r1).ult (getSReg c r2) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]

/-! ## 3. `CoreIoExec` Single-Step Lemmas -/

theorem coreIoExec_jal_tgt (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (tgtPc linkPc : W32)
    (hchk : checkJalAt cid pc rd ofs sz = true)
    (hlink : w32 pc + w32 sz = linkPc)
    (htgt : w32 pc + ofs.toBitVec.setWidth 32 = tgtPc)
    (htgtEven : tgtPc &&& ~~~1#32 = tgtPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { setSReg c0 rd linkPc with pc := tgtPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrd⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    cases hdi : d.instr.op with
    | JAL rd' ce =>
      rw [hdi] at hop
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hrdEq := reg_beq_eq hop.1
        have hofsEq := hop.2
        subst hrdEq; subst hofsEq
        apply CoreIoExec.single
        intro c im sh ⟨rfl, rfl⟩ him
        have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
        have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_mega cid hldSh heven hlt h16, hd]
        have htb := megaTextBytes_lt_0x1000 cid
        have hpcNat : c.pc.toNat < megaTextBytes cid := by
          rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
        have hsz24 := bioDecode_size_2_or_4 hbioDec
        have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
        have hpcEven : w32 pc &&& ~~~1#32 = w32 pc := bv32_even_and_not1 heven (by omega)
        have hnq : NoQuantumAccess cid c sh :=
          noQuantumAccess_of_cleanOp
            (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
            (by rw [hdi]; intro heq; unfold opArchRd bioDestReg at heq
                cases rd' <;> first | exact absurd hrd (by decide) | cases heq)
        have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
        refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
        rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf, hdi,
          stepCoreCleanOp_jal cid c sh env rd' ofs' d.size hrd, hpc, hnextPc, hpcEven,
          hlink, htgt, htgtEven]
        have htr : ({ setSReg c rd' linkPc with pc := tgtPc }).trapped = false ∧
            ({ setSReg c rd' linkPc with pc := tgtPc }).pendingWb = none := by
          cases rd' <;> exact ⟨hnt, hnp⟩
        refine ⟨_, im, ?_, rfl, rfl, htr.1, htr.2, hld⟩
        rw [← him, vec4_set_get_same]
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

theorem coreIoExec_jalr (cid : CoreId) (pc : Nat) (rs1 : Reg)
    (hchk : checkJalrAt cid pc rs1 = true)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (htgtEven : getSReg c0 rs1 &&& ~~~1#32 = getSReg c0 rs1) :
    CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := getSReg c0 rs1 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkJalrAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, h1⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨⟨hwf, hng⟩, hop⟩
    cases hdi : d.instr.op with
    | JALR rd' r1 ce =>
      rw [hdi] at hop
      cases rd' <;> try (cases hop; done)
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hr1Eq := reg_beq_eq hop.1
        have hofsEq := hop.2
        subst hr1Eq; subst hofsEq
        apply CoreIoExec.single
        intro c im sh ⟨rfl, rfl⟩ him
        have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
        have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_mega cid hldSh heven hlt h16, hd]
        have htb := megaTextBytes_lt_0x1000 cid
        have hpcNat : c.pc.toNat < megaTextBytes cid := by
          rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
        have hnq : NoQuantumAccess cid c sh :=
          noQuantumAccess_of_cleanOp
            (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
            (by rw [hdi]; intro h; cases h)
        have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
        refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
        rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf, hdi,
          stepCoreCleanOp_jalr cid c sh env r1 d.size h1, htgtEven]
        refine ⟨_, im, ?_, rfl, rfl, hnt, hnp, hld⟩
        rw [← him, vec4_set_get_same]
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

theorem coreIoExec_branch_tgt (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64)
    (sz : Nat) (tgtPc fallPc : W32)
    (hchk : checkBranchAt cid pc kind rs1 rs2 ofs sz = true)
    (hfall : w32 pc + w32 sz = fallPc)
    (htgt : w32 pc + ofs.toBitVec.setWidth 32 = tgtPc)
    (htgtEven : tgtPc &&& ~~~1#32 = tgtPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    let nextPc := if branchCond kind (getSReg c0 rs1) (getSReg c0 rs2) then tgtPc else fallPc
    CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkBranchAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt2⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    have hdi : d.instr.op = mkBranchOp kind rs1 rs2 ofs := by
      rcases kind with _ | _ | _ | _ | _ | _
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
      · cases hOp : d.instr.op <;> rw [hOp] at hop <;> try (cases hop; done)
        rename_i r1 r2 ce
        cases ce <;> try (cases hop; done)
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
        rfl
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
    have hlt : pc < megaTextBytes cid := by omega
    have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_mega cid hldSh heven hlt (Or.inl hlt2), hd]
    have htb := megaTextBytes_lt_0x1000 cid
    have hpcNat : c.pc.toNat < megaTextBytes cid := by
      rw [hpc]
      simp only [BitVec.toNat_ofNat]
      omega
    have hsz24 := bioDecode_size_2_or_4 hbioDec
    have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
    have hpcEven : w32 pc &&& ~~~1#32 = w32 pc := bv32_even_and_not1 heven (by omega)
    have hnq : NoQuantumAccess cid c sh :=
      noQuantumAccess_of_cleanOp
        (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
        (by rw [hdi]; rcases kind with _ | _ | _ | _ | _ | _ <;> (intro h; cases h))
    have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf, hdi,
      stepCoreCleanOp_branch cid c sh env kind rs1 rs2 ofs d.size h1 h2,
      hpc, hnextPc, hpcEven, hfall, htgt, htgtEven]
    refine ⟨_, im, ?_, rfl, rfl, hnt, hnp, hld⟩
    rw [← him, vec4_set_get_same]

theorem coreIoExec_evWait (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : W32)
    (hchk : checkEvWaitAt cid pc rd sz = true)
    (hnext : w32 pc + w32 sz = nextPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) (hmaskNz : c0.eventMask ≠ 0#32) :
    CoreIoExec cid [(w32 pc, .evWait c0.eventMask)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => ∃ v : W32, c = { setSReg c0 rd v with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkEvWaitAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt2⟩, hrd⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    have hlt : pc < megaTextBytes cid := by omega
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
    have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_mega cid hldSh heven hlt (Or.inl hlt2), hd]
    have htb := megaTextBytes_lt_0x1000 cid
    have hpcNat : c.pc.toNat < megaTextBytes cid := by
      rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
    have hsz24 := bioDecode_size_2_or_4 hbioDec
    have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
    have hnq : NoQuantumAccess cid c sh :=
      noQuantumAccess_of_cleanOp
        (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
        (by cases hdi : d.instr.op with
          | ADD r rs1 s =>
            rw [hdi] at hop
            cases rs1 <;> try (cases hop; done)
            simp only [Bool.and_eq_true] at hop
            have hrEq := reg_beq_eq hop.1
            subst hrEq
            intro heq
            unfold opArchRd bioDestReg at heq
            cases r <;> first | exact absurd hrd (by decide) | cases heq
          | ADDI r s ce =>
            rw [hdi] at hop
            cases ce <;> try (cases hop; done)
            simp only [Bool.and_eq_true] at hop
            have hrEq := reg_beq_eq hop.1.1
            subst hrEq
            intro heq
            unfold opArchRd bioDestReg at heq
            cases r <;> first | exact absurd hrd (by decide) | cases heq
          | _ =>
            rw [hdi] at hop
            cases hop)
    have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c sh
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have htr : ∀ v, ({ setSReg c rd v with pc := nextPc }).trapped = false ∧
        ({ setSReg c rd v with pc := nextPc }).pendingWb = none := fun v => by
      cases rd <;> exact ⟨hnt, hnp⟩
    have hmNzB : (c.eventMask != 0#32) = true := by
      simp [bne, beq_false_of_ne hmaskNz]
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, ?_⟩
    have hstepClean : ∀ env, stepCore cid c sh env =
        stepCoreCleanOp cid c sh env d.instr.op d.size :=
      fun env => stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf
    cases hdi : d.instr.op with
    | ADD r rs1 s =>
      rw [hdi] at hop hstepClean
      cases rs1 <;> try (cases hop; done)
      simp only [Bool.and_eq_true] at hop
      have hrEq := reg_beq_eq hop.1
      have hsEq := reg_beq_eq hop.2
      subst hrEq; subst hsEq
      constructor
      · intro hz env
        rw [hstepClean]
        unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        simp only [show fifoMaskOfReg .x0 = 0#4 from rfl, show fifoMaskOfReg .x30 = 0#4 from rfl,
          show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
          show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.or_true, Bool.true_and,
          hmNzB, hz, beq_self_eq_true, ↓reduceIte]
      · intro hnz env
        rw [hstepClean]
        unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        have hnzB : (c.eventMask &&& sh.aggregatedEvents == 0#32) = false := beq_false_of_ne hnz
        simp only [show fifoMaskOfReg .x0 = 0#4 from rfl, show fifoMaskOfReg .x30 = 0#4 from rfl,
          show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
          show popMaskedFifos sh 0#4 = sh from rfl,
          show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.or_true, Bool.true_and,
          hmNzB, hnzB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
          isFenceOp]
        have hget0 : (archEvalRegs cid c sh env (.ADD r .x0 .x30)).get .x0 = 0#32 := by
          unfold archEvalRegs
          dsimp only [opSrcRegs]
          rw [ite_eq_left (by decide : Reg.x30.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide)]
          rfl
        simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          RegFile.get_set_same _ hrd0 _, hget0, BitVec.zero_add, hcw, hdw,
          int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
        rw [hpc, hnextPc, hnext]
        exact ⟨_, rfl, _, rfl, him, (htr _).1, (htr _).2, him ▸ hld⟩
    | ADDI r s ce =>
      rw [hdi] at hop hstepClean
      cases ce with
      | int64 imm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hrEq := reg_beq_eq hop.1.1
        have hsEq := reg_beq_eq hop.1.2
        have hiEq := hop.2
        subst hrEq; subst hsEq; subst hiEq
        constructor
        · intro hz env
          rw [hstepClean]
          unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          simp only [show fifoMaskOfReg .x30 = 0#4 from rfl, show (0#4 ||| 0#4) = 0#4 from rfl,
            show firstEmptyFifo sh 0#4 = none from rfl,
            show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.true_or, Bool.true_and,
            hmNzB, hz, beq_self_eq_true, ↓reduceIte]
        · intro hnz env
          rw [hstepClean]
          unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs]
          have hnzB : (c.eventMask &&& sh.aggregatedEvents == 0#32) = false := beq_false_of_ne hnz
          simp only [show fifoMaskOfReg .x30 = 0#4 from rfl, show (0#4 ||| 0#4) = 0#4 from rfl,
            show firstEmptyFifo sh 0#4 = none from rfl, show popMaskedFifos sh 0#4 = sh from rfl,
            show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.true_or, Bool.true_and,
            hmNzB, hnzB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold execBioDatapathOp
          dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
            ConstExpr.interp!, isFenceOp]
          simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
            RegFile.get_set_same _ hrd0 _, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
          rw [hpc, hnextPc, hnext]
          exact ⟨_, rfl, _, rfl, him, (htr _).1, (htr _).2, him ▸ hld⟩
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

theorem coreIoExec_readClk (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : W32)
    (hchk : checkReadClkAt cid pc rd sz = true)
    (hnext : w32 pc + w32 sz = nextPc)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    CoreIoExec cid [(w32 pc, .readClk)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => ∃ v : W32, c = { setSReg c0 rd v with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im) := by
  unfold checkReadClkAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt2⟩, hrd⟩, hmatch⟩
  cases hd : megaDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hop⟩
    subst hsz
    have hlt : pc < megaTextBytes cid := by omega
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
    have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_mega cid hldSh heven hlt (Or.inl hlt2), hd]
    have htb := megaTextBytes_lt_0x1000 cid
    have hpcNat : c.pc.toNat < megaTextBytes cid := by
      rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
    have hsz24 := bioDecode_size_2_or_4 hbioDec
    have ⟨hnextPc, _⟩ := pc_next_even cid heven hlt hsz24
    have hnq : NoQuantumAccess cid c sh :=
      noQuantumAccess_of_cleanOp
        (stepCore_eq_clean_of_wellFormed cid c sh {} hnt hnp hbioDec hwf)
        (by cases hdi : d.instr.op with
          | ADD r rs1 s =>
            rw [hdi] at hop
            cases rs1 <;> try (cases hop; done)
            simp only [Bool.and_eq_true] at hop
            have hrEq := reg_beq_eq hop.1
            subst hrEq
            intro heq
            unfold opArchRd bioDestReg at heq
            cases r <;> first | exact absurd hrd (by decide) | cases heq
          | ADDI r s ce =>
            rw [hdi] at hop
            cases ce <;> try (cases hop; done)
            simp only [Bool.and_eq_true] at hop
            have hrEq := reg_beq_eq hop.1.1
            subst hrEq
            intro heq
            unfold opArchRd bioDestReg at heq
            cases r <;> first | exact absurd hrd (by decide) | cases heq
          | _ =>
            rw [hdi] at hop
            cases hop)
    have hngA := noGpioAccess_of_decoded hnt hnp hbioDec hng
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c sh
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have htr : ∀ v, ({ setSReg c rd v with pc := nextPc }).trapped = false ∧
        ({ setSReg c rd v with pc := nextPc }).pendingWb = none := fun v => by
      cases rd <;> exact ⟨hnt, hnp⟩
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf]
    cases hdi : d.instr.op with
    | ADD r rs1 s =>
      rw [hdi] at hop
      cases rs1 <;> try (cases hop; done)
      simp only [Bool.and_eq_true] at hop
      have hrEq := reg_beq_eq hop.1
      have hsEq := reg_beq_eq hop.2
      subst hrEq; subst hsEq
      unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [show fifoMaskOfReg .x0 = 0#4 from rfl, show fifoMaskOfReg .x31 = 0#4 from rfl,
        show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl,
        show (some Reg.x0 == some Reg.x30) = false from rfl,
        show (some Reg.x31 == some Reg.x30) = false from rfl,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        isFenceOp]
      have hget0 : (archEvalRegs cid c sh env (.ADD r .x0 .x31)).get .x0 = 0#32 := by
        unfold archEvalRegs
        dsimp only [opSrcRegs]
        rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide)]
        rfl
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        RegFile.get_set_same _ hrd0 _, hget0, BitVec.zero_add, hcw, hdw,
        int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
      rw [hpc, hnextPc, hnext]
      exact ⟨_, rfl, _, rfl, him, (htr _).1, (htr _).2, him ▸ hld⟩
    | ADDI r s ce =>
      rw [hdi] at hop
      cases ce with
      | int64 imm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        have hrEq := reg_beq_eq hop.1.1
        have hsEq := reg_beq_eq hop.1.2
        have hiEq := hop.2
        subst hrEq; subst hsEq; subst hiEq
        unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        simp only [show fifoMaskOfReg .x31 = 0#4 from rfl, show (0#4 ||| 0#4) = 0#4 from rfl,
          show firstEmptyFifo sh 0#4 = none from rfl, show popMaskedFifos sh 0#4 = sh from rfl,
          show (some Reg.x31 == some Reg.x30) = false from rfl,
          show (none == some Reg.x30) = false from rfl,
          Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
          ConstExpr.interp!, isFenceOp]
        simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          RegFile.get_set_same _ hrd0 _, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
        rw [hpc, hnextPc, hnext]
        exact ⟨_, rfl, _, rfl, him, (htr _).1, (htr _).2, him ▸ hld⟩
      | _ => cases hop
    | _ => rw [hdi] at hop; cases hop

theorem coreIoExec_halt (cid : CoreId) (pc : Nat)
    (hchk : checkHaltAt cid pc = true)
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    CoreIoExec cid [(w32 pc, .halt)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with trapped := true } ∧ im = im0 ∧
        c.trapped = true ∧ c.pc = w32 pc ∧ MegaImemLoaded cid im) := by
  unfold checkHaltAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨heven, hlt⟩, hhw0⟩
  apply CoreIoExec.single
  intro c im sh ⟨rfl, rfl⟩ him
  have hldSh : MegaImemLoaded cid (sh.imems.get cid) := him ▸ hld
  have hfetch : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = 0#16 := by
    rw [hpc, bioFetchHalf_mega cid hldSh heven hlt, hhw0]
  have hdecNone : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
    rw [hfetch]
    unfold bioDecode
    rfl
  have htb := megaTextBytes_lt_0x1000 cid
  have hpcNat : c.pc.toNat < megaTextBytes cid := by
    rw [hpc]; simp only [BitVec.toNat_ofNat]; omega
  have hnq : NoQuantumAccess cid c sh := by
    apply noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
    all_goals
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
      intro h
      cases h
  have hng : NoGpioAccess cid c sh := by
    unfold NoGpioAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
  refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hng, fun env => ?_⟩
  unfold stepCore
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
  exact ⟨trivial, trivial, him, trivial, hpc, him ▸ hld⟩

theorem coreIoExec_fifoPush_to_any {cid : CoreId} {pc : W32} {fid : FifoId} {v : W32}
    {P Q : CSt → Imem → Prop}
    (h : CoreIoExec cid [(pc, .fifoPush fid v)] P Q)
    (hnoWb : ∀ c im sh, P c im → sh.imems.get cid = im → (sh.fifos.get fid).writable = false →
      ∀ env, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) :
    CoreIoExec cid [(pc, .fifoPushAny fid)] P Q := by
  cases h with
  | step hs hrest =>
    refine .step (fun c im sh hp him => ?_) hrest
    obtain ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hm⟩ := hs c im sh hp him
    exact ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hnoWb c im sh hp him, fun hw env =>
      let ⟨c', hst, hm'⟩ := hm.2 hw env
      ⟨c', v, hst, hm'⟩⟩

/-! ## 4. Word & Halfword Memory Access Helpers -/

theorem readWord_writeWord_ite (im : Imem) (i j : BitVec 10) (v : W32) :
    (im.writeWord i v).readWord j = if j = i then v else im.readWord j := by
  by_cases h : j = i
  · subst h
    simp [WordMem.readWord_writeWord_same]
  · simp [h, WordMem.readWord_writeWord_ne _ (Ne.symm h)]

private theorem mergeWordMask_half_lo (old : W32) (v : BitVec 16) :
    (mergeWordMask old (v ++ v) 0b0011#4).extractLsb' 0 16 = v ∧
    (mergeWordMask old (v ++ v) 0b0011#4).extractLsb' 16 16 = old.extractLsb' 16 16 := by
  constructor
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold mergeWordMask
    simp only [show (0b0011#4).getLsbD 0 = true from rfl,
      show (0b0011#4).getLsbD 1 = true from rfl,
      show (0b0011#4).getLsbD 2 = false from rfl,
      show (0b0011#4).getLsbD 3 = false from rfl,
      Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    grind

private theorem mergeWordMask_half_hi (old : W32) (v : BitVec 16) :
    (mergeWordMask old (v ++ v) 0b1100#4).extractLsb' 16 16 = v ∧
    (mergeWordMask old (v ++ v) 0b1100#4).extractLsb' 0 16 = old.extractLsb' 0 16 := by
  constructor
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold mergeWordMask
    simp only [show (0b1100#4).getLsbD 0 = false from rfl,
      show (0b1100#4).getLsbD 1 = false from rfl,
      show (0b1100#4).getLsbD 2 = true from rfl,
      show (0b1100#4).getLsbD 3 = true from rfl,
      Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    grind

theorem imemReadHalf_writeHalf_same (im : Imem) (a : W32) (v : BitVec 16) :
    imemReadHalf (imemWriteHalf im a v) a = v := by
  unfold imemReadHalf imemWriteHalf WordMem.writeMasked
  cases h1 : a.getLsbD 1
  · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      WordMem.readWord_writeWord_same]
    exact (mergeWordMask_half_lo _ v).1
  · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      WordMem.readWord_writeWord_same]
    exact (mergeWordMask_half_hi _ v).1

theorem imemReadHalf_writeHalf_ne (im : Imem) {a b : W32} (v : BitVec 16)
    (hne : a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 ∨ a.getLsbD 1 ≠ b.getLsbD 1) :
    imemReadHalf (imemWriteHalf im a v) b = imemReadHalf im b := by
  unfold imemReadHalf imemWriteHalf WordMem.writeMasked
  by_cases hw : b.extractLsb' 2 10 = a.extractLsb' 2 10
  · have hbit : a.getLsbD 1 ≠ b.getLsbD 1 := by
      rcases hne with h | h
      · exact absurd hw.symm h
      · exact h
    rw [hw]
    cases ha : a.getLsbD 1 <;> cases hb : b.getLsbD 1
    · exact absurd (ha.trans hb.symm) hbit
    · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_same]
      exact (mergeWordMask_half_lo _ v).2
    · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_same]
      exact (mergeWordMask_half_hi _ v).2
    · exact absurd (ha.trans hb.symm) hbit
  · cases ha : a.getLsbD 1
    · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_ne _ (Ne.symm hw)]
    · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_ne _ (Ne.symm hw)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
