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

/-! ## 2. Clean-Op & Shared Decode Helpers -/

private theorem int64_add_setWidth32 (a : W32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.zeroExtend]
  have := a.isLt
  have := ofs.toBitVec.isLt
  lia

private theorem setSReg_inv (c : CSt) (r : Reg) (v pc' : W32) :
    ({ setSReg c r v with pc := pc' }).trapped = c.trapped ∧
    ({ setSReg c r v with pc := pc' }).pendingWb = c.pendingWb := by
  cases r <;> exact ⟨rfl, rfl⟩

private theorem isSReg_ne_x20 {r : Reg} (h : isSReg r = true) : r ≠ .x20 := by
  rintro rfl
  cases h

private theorem opArchRd_ne_x20_of_sreg {r : Reg} (h : isSReg r = true) :
    (if r == .x0 then none else some r) ≠ some .x20 := by
  intro heq
  split at heq
  · cases heq
  · exact isSReg_ne_x20 h (Option.some.inj heq)

private theorem mega_decode_setup {cid : CoreId} {pc : Nat} {d : DecodedBioInstr}
    {c : CSt} {im : Imem} {sh : SSt}
    (heven : pc % 2 = 0) (hlt : pc < megaTextBytes cid)
    (h16 : pc + 2 < megaTextBytes cid ∨ (megaHwAt cid (pc / 2)).extractLsb' 0 2 ≠ 3#2)
    (hd : megaDecodeAt cid pc = some d) (hwf : bioWellFormedInstr d = true)
    (hng : noGpioDecoded d = true) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hld : MegaImemLoaded cid im) (him : sh.imems.get cid = im)
    (hnx20 : opArchRd d.instr.op ≠ some .x20) :
    c.pc.toNat < megaTextBytes cid ∧
    ((w32 pc &&& ~~~1#32) + w32 d.size) &&& ~~~1#32 = w32 pc + w32 d.size ∧
    w32 pc &&& ~~~1#32 = w32 pc ∧
    NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
    ∀ env, stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size := by
  have hbioDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, bioDecode_mega cid (him ▸ hld) heven hlt h16, hd]
  have htb := megaTextBytes_lt_0x1000 cid
  have hpcNat : c.pc.toNat < megaTextBytes cid := by
    rw [hpc]
    simp only [BitVec.toNat_ofNat]
    lia
  have hnext := (pc_next_even cid heven hlt (bioDecode_size_2_or_4 hbioDec)).1
  have hstep := fun env => stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbioDec hwf
  exact ⟨hpcNat, hnext, bv32_even_and_not1 heven (by lia),
    noQuantumAccess_of_cleanOp (hstep {}) hnx20,
    noGpioAccess_of_decoded hnt hnp hbioDec hng, hstep⟩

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
      simp [isWritableSReg, bne, reg_beq_false h0, hrd]
    simp only [reg_beq_false h0, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ h0 _, hcw, sreg_applyDeviceWrite hrdW c sh,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]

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
  have hsrc : opSrcRegs (mkBranchOp kind r1 r2 ofs) = (some r1, some r2) := by
    rcases kind with _ | _ | _ | _ | _ | _ <;> rfl
  have hrb : checkArchReadBlock c sh (mkBranchOp kind r1 r2 ofs) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    rw [hsrc]
    simp only [hm1, hm2, he1, he2]
    rfl
  have ham : archFifoRdMask (mkBranchOp kind r1 r2 ofs) = 0#4 := by
    unfold archFifoRdMask
    rw [hsrc]
    dsimp only
    rw [hm1, hm2]
    rfl
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env hsrc h1 h2
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  have hfin : ∀ (regs : RegFile 32) (b : Bool) (fb : Option (W32 × Option W32 × SSt))
      (f : _ → Reg → W32),
      (match match evalBioEffects cid sh
        (if b = true then
          Kraken.Effects.done
            { data := { regs },
              pc := Int64.ofBitVec
                ((BitVec.setWidth 32
                    (Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + ofs).toBitVec &&&
                  ~~~1#32).zeroExtend 64) }
        else
          Kraken.Effects.done
            { data := { regs },
              pc := Int64.ofBitVec (((c.pc &&& ~~~1#32) + w32 sz &&& ~~~1#32).zeroExtend 64) })
      with
      | some (st', shared') =>
        some (st'.pc.toBitVec.setWidth 32 &&& ~~~1#32, Option.map (f st') none, shared')
      | none => fb with
      | none => ({ c with trapped := true }, sh, StepStatus.trapped)
      | some (nextPc, _, sharedAfterMem) => ({ c with pc := nextPc }, sharedAfterMem, .stepped)) =
      ({ c with pc := if b = true then (c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32 &&& ~~~1#32
          else (c.pc &&& ~~~1#32) + w32 sz &&& ~~~1#32 }, sh, .stepped) := fun regs b fb f => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  rcases kind with _ | _ | _ | _ | _ | _ <;>
  · unfold branchCond execBioDatapathOp
    simp only [mkBranchOp] at hg1 hg2 ⊢
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg,
      ConstExpr.interp!, ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp, bne]
    simp only [hg1, hg2]
    exact hfin _ _ _ _

private theorem stepCoreCleanOp_evWait_add_or_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true)
    (hmaskNz : c.eventMask ≠ 0#32) {op : Operation}
    (hop : op = .ADD rd .x0 .x30 ∨ op = .ADDI rd .x30 (.int64 0)) :
    (c.eventMask &&& sh.aggregatedEvents = 0#32 →
      stepCoreCleanOp cid c sh env op sz = (c, sh, .blocked .event)) ∧
    (c.eventMask &&& sh.aggregatedEvents ≠ 0#32 →
      ∃ v, stepCoreCleanOp cid c sh env op sz =
        ({ setSReg c rd v with pc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 }, sh,
         .stepped)) := by
  have hmNzB : (c.eventMask != 0#32) = true := by simp [bne, beq_false_of_ne hmaskNz]
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  rcases hop with rfl | rfl
  · constructor
    · intro hz
      unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [show fifoMaskOfReg .x0 = 0#4 from rfl, show fifoMaskOfReg .x30 = 0#4 from rfl,
        show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
        show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.or_true, Bool.true_and,
        hmNzB, hz, beq_self_eq_true, ↓reduceIte]
    · intro hnz
      unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [show fifoMaskOfReg .x0 = 0#4 from rfl, show fifoMaskOfReg .x30 = 0#4 from rfl,
        show (0#4 ||| 0#4) = 0#4 from rfl, show firstEmptyFifo sh 0#4 = none from rfl,
        show popMaskedFifos sh 0#4 = sh from rfl,
        show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.or_true, Bool.true_and,
        hmNzB, beq_false_of_ne hnz, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        isFenceOp]
      have hget0 : (archEvalRegs cid c sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
        unfold archEvalRegs
        dsimp only [opSrcRegs]
        rw [ite_eq_left (by decide : Reg.x30.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide)]
        rfl
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        RegFile.get_set_same _ hrd0 _, hget0, BitVec.zero_add, hcw, hdw,
        int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
      exact ⟨_, rfl⟩
  · constructor
    · intro hz
      unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [show fifoMaskOfReg .x30 = 0#4 from rfl, show (0#4 ||| 0#4) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.true_or, Bool.true_and,
        hmNzB, hz, beq_self_eq_true, ↓reduceIte]
    · intro hnz
      unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs]
      simp only [show fifoMaskOfReg .x30 = 0#4 from rfl, show (0#4 ||| 0#4) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl, show popMaskedFifos sh 0#4 = sh from rfl,
        show (some Reg.x30 == some Reg.x30) = true from rfl, Bool.true_or, Bool.true_and,
        hmNzB, beq_false_of_ne hnz, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        ConstExpr.interp!, isFenceOp]
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        RegFile.get_set_same _ hrd0 _, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, hcw, hdw, int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
      exact ⟨_, rfl⟩

private theorem stepCoreCleanOp_readClk_add_or_addi (cid : CoreId) (c : CSt) (sh : SSt)
    (env : BioCoreEnv) (rd : Reg) (sz : Nat) (hrd : isWritableSReg rd = true) {op : Operation}
    (hop : op = .ADD rd .x0 .x31 ∨ op = .ADDI rd .x31 (.int64 0)) :
    ∃ v, stepCoreCleanOp cid c sh env op sz =
      ({ setSReg c rd v with pc := ((c.pc &&& ~~~1#32) + w32 sz) &&& ~~~1#32 }, sh,
       .stepped) := by
  have hcw := sreg_no_wb (wsreg_isSReg hrd) sh env
  have hdw := sreg_applyDeviceWrite hrd c sh
  have hrd0 := wsreg_ne_x0 hrd
  have hrdne := wsreg_beq_x0_false hrd
  rcases hop with rfl | rfl
  · unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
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
    have hget0 : (archEvalRegs cid c sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide)]
      rfl
    simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hget0, BitVec.zero_add, hcw, hdw,
      int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
    exact ⟨_, rfl⟩
  · unfold stepCoreCleanOp checkArchReadBlock archFifoRdMask archEventRd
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
    exact ⟨_, rfl⟩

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
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, rfl⟩, hop⟩
    have hdi : d.instr.op = .JAL rd (.int64 ofs) := by
      split at hop
      · rename_i rd' ofs' heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [heq, reg_beq_eq hop.1, hop.2]
      · cases hop
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have ⟨hpcNat, hnextPc, hpcEven, hnq, hngA, hstep⟩ :=
      mega_decode_setup heven hlt h16 hd hwf hng hpc hnt hnp hld him
        (by rw [hdi]; exact opArchRd_ne_x20_of_sreg hrd)
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [hstep env, hdi, stepCoreCleanOp_jal cid c sh env rd ofs d.size hrd,
      hpc, hnextPc, hpcEven, hlink, htgt, htgtEven]
    have htr := setSReg_inv c rd linkPc tgtPc
    exact ⟨_, im, by rw [← him, vec4_set_get_same], rfl, rfl, htr.1.trans hnt, htr.2.trans hnp,
      hld⟩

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
    have hdi : d.instr.op = .JALR .x0 rs1 (.int64 0) := by
      split at hop
      · rename_i r1 ofs' heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        rw [heq, reg_beq_eq hop.1, hop.2]
      · cases hop
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have ⟨hpcNat, _, _, hnq, hngA, hstep⟩ :=
      mega_decode_setup heven hlt h16 hd hwf hng hpc hnt hnp hld him
        (by rw [hdi]; intro h; cases h)
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [hstep env, hdi, stepCoreCleanOp_jalr cid c sh env rs1 d.size h1, htgtEven]
    exact ⟨_, im, by rw [← him, vec4_set_get_same], rfl, rfl, hnt, hnp, hld⟩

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
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, rfl⟩, hop⟩
    have hdi : d.instr.op = mkBranchOp kind rs1 rs2 ofs := by
      split at hop
      all_goals first
        | cases hop
        | (rename_i r1 r2 o heq
           simp only [Bool.and_eq_true, beq_iff_eq] at hop
           rw [heq, reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2]
           rfl)
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have ⟨hpcNat, hnextPc, hpcEven, hnq, hngA, hstep⟩ :=
      mega_decode_setup heven (by lia) (Or.inl hlt2) hd hwf hng hpc hnt hnp hld him
        (by rw [hdi]; rcases kind with _ | _ | _ | _ | _ | _ <;> (intro h; cases h))
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    rw [hstep env, hdi, stepCoreCleanOp_branch cid c sh env kind rs1 rs2 ofs d.size h1 h2,
      hpc, hnextPc, hpcEven, hfall, htgt, htgtEven]
    exact ⟨_, im, by rw [← him, vec4_set_get_same], rfl, rfl, hnt, hnp, hld⟩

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
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, rfl⟩, hop⟩
    have hdi : d.instr.op = .ADD rd .x0 .x30 ∨ d.instr.op = .ADDI rd .x30 (.int64 0) := by
      split at hop
      · rename_i r s heq
        simp only [Bool.and_eq_true] at hop
        exact Or.inl (by rw [heq, reg_beq_eq hop.1, reg_beq_eq hop.2])
      · rename_i r s imm heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        exact Or.inr (by rw [heq, reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2])
      · cases hop
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have ⟨hpcNat, hnextPc, _, hnq, hngA, hstep⟩ :=
      mega_decode_setup heven (by lia) (Or.inl hlt2) hd hwf hng hpc hnt hnp hld him
        (by rcases hdi with h | h <;> rw [h] <;> exact opArchRd_ne_x20_of_sreg (wsreg_isSReg hrd))
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, ?_, ?_⟩
    · intro hz env
      rw [hstep env]
      exact (stepCoreCleanOp_evWait_add_or_addi cid c sh env rd d.size hrd hmaskNz hdi).1 hz
    · intro hnz env
      obtain ⟨v, hv⟩ :=
        (stepCoreCleanOp_evWait_add_or_addi cid c sh env rd d.size hrd hmaskNz hdi).2 hnz
      rw [hstep env, hv, hpc, hnextPc, hnext]
      have htr := setSReg_inv c rd v nextPc
      exact ⟨_, rfl, v, rfl, him, htr.1.trans hnt, htr.2.trans hnp, him ▸ hld⟩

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
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, rfl⟩, hop⟩
    have hdi : d.instr.op = .ADD rd .x0 .x31 ∨ d.instr.op = .ADDI rd .x31 (.int64 0) := by
      split at hop
      · rename_i r s heq
        simp only [Bool.and_eq_true] at hop
        exact Or.inl (by rw [heq, reg_beq_eq hop.1, reg_beq_eq hop.2])
      · rename_i r s imm heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        exact Or.inr (by rw [heq, reg_beq_eq hop.1.1, reg_beq_eq hop.1.2, hop.2])
      · cases hop
    apply CoreIoExec.single
    intro c im sh ⟨rfl, rfl⟩ him
    have ⟨hpcNat, hnextPc, _, hnq, hngA, hstep⟩ :=
      mega_decode_setup heven (by lia) (Or.inl hlt2) hd hwf hng hpc hnt hnp hld him
        (by rcases hdi with h | h <;> rw [h] <;> exact opArchRd_ne_x20_of_sreg (wsreg_isSReg hrd))
    refine ⟨hpc, hnt, hnp, hld, hpcNat, hnq, hngA, fun env => ?_⟩
    obtain ⟨v, hv⟩ := stepCoreCleanOp_readClk_add_or_addi cid c sh env rd d.size hrd hdi
    rw [hstep env, hv, hpc, hnextPc, hnext]
    have htr := setSReg_inv c rd v nextPc
    exact ⟨_, rfl, v, rfl, him, htr.1.trans hnt, htr.2.trans hnp, him ▸ hld⟩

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
  have hdecNone : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpc, bioFetchHalf_mega cid (him ▸ hld) heven hlt, hhw0]
    rfl
  have htb := megaTextBytes_lt_0x1000 cid
  have hpcNat : c.pc.toNat < megaTextBytes cid := by
    rw [hpc]
    simp only [BitVec.toNat_ofNat]
    lia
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
  cases a.getLsbD 1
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
  · have hbit : a.getLsbD 1 ≠ b.getLsbD 1 := hne.resolve_left (fun h => h hw.symm)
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
  · cases a.getLsbD 1
    · simp only [show (0b0011#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_ne _ (Ne.symm hw)]
    · simp only [show (0b1100#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        WordMem.readWord_writeWord_ne _ (Ne.symm hw)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
