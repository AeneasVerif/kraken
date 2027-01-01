module

public import PlvRISCV.KrakenBridge
import all Kraken.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Extended `PlvRISCV` ↔ `Kraken.RISCV` Equivalence (`stepCycle`, Branches, Memory, RV64I, M64)

Addresses the P0/P1 audit findings on `PlvRISCV`:
1. Composable `stepCycle` lifting (`execute ;; endCycleNormal`) advancing `StateRel` to `st.pc`.
2. Missing `ExecuteI` instructions: `Lui`, `Auipc`, `Slti`, `Sltiu`, `Beq`..`Bgeu`, `Jal`, `Jalr`,
   and aligned `Lb`/`Lh`/`Lw`/`Lbu`/`Lhu`/`Sb`/`Sh`/`Sw`.
3. Missing `ExecuteI64` instructions: `Addiw`, `Slliw`, `Srliw`, `Sraiw`, `Sllw`, `Srlw`, `Sraw`,
   `Lwu`, `Ld`, `Sd`.
4. Conditional equivalence for `ExecuteM64.v` (`Divw`/`Remw` on `plvS32`-canonical inputs,
   `Divuw`/`Remuw` on `plvU32`-canonical inputs).
5. Discrepancy witness for `DefaultRiscvState` (`strictAlign = false`) vs Kraken's strict natural
   alignment (`plv_default_unaligned_discrepancy`).
6. Multi-step `runN` simulation lifting `stepCycle` into `Kraken.RISCV.Eventually`.
-/

@[expose] public section

namespace PlvRISCV.Bridge

open Kraken.RISCV

/-! ## Generic `stepCycle` Lifting for Straight-Line Instructions -/

private theorem effects_all_mono {w : Nat} (ef : Kraken.RISCV.Effects w)
    (P Q : Kraken.RISCV.MachineState w → Prop)
    (hP : ef.All P) (hPQ : ∀ s, P s → Q s) : ef.All Q := by
  induction ef <;> simp_all [Kraken.Effects.All]

/-- Any straight-line `execute` equivalence lifts directly to `stepCycle`, advancing `StateRel`
from `pc` to `pc + 4` so consecutive instructions compose cleanly. -/
theorem stepCycle_of_execute [Kraken.Labels] (xlen : Xlen) (inst : Instruction)
    (kop : Operation) (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64)
    (h : ∃ ps', execute inst ps = .ok ((), ps') ∧
      kExecOp (plvCfg xlen) kop ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data pc)) :
    ∃ ps', stepCycle inst ps = .ok ((), ps') ∧
      kExecOp (plvCfg xlen) kop ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  rcases h with ⟨ps', hexec, hk⟩
  refine ⟨{ ps' with pc := ps'.nextPc, nextPc := ps'.nextPc + zToReg (plvCfg xlen).bits 4 },
    by simp [stepCycle, PlvM.bindM, hexec, PlvM.endCycleNormal], ?_⟩
  exact effects_all_mono _ _ _ hk (fun st ⟨hpc, hrel⟩ => ⟨hpc, hpc ▸ hrel.stepNormal⟩)

private theorem setWidth_int64_add (xlen : Xlen) (a b : Int64) :
    (a + b).toBitVec.setWidth (plvCfg xlen).bits =
      a.toBitVec.setWidth (plvCfg xlen).bits + b.toBitVec.setWidth (plvCfg xlen).bits := by
  cases xlen <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Int64.toBitVec_add, BitVec.toNat_add, BitVec.toNat_setWidth] <;> omega

private theorem stateRel_setPC_endCycle (xlen : Xlen) (ps : PlvState (plvCfg xlen).bits)
    (ks : MachineData (plvCfg xlen).bits) (pc target : Int64)
    (hrel : StateRel (plvCfg xlen) ps ks pc) :
    StateRel (plvCfg xlen)
      { ps with
        pc := target.toBitVec.setWidth (plvCfg xlen).bits
        nextPc := target.toBitVec.setWidth (plvCfg xlen).bits +
          zToReg (plvCfg xlen).bits 4 } ks target where
  regs_eq := hrel.regs_eq
  mem_eq := hrel.mem_eq
  pc_eq := rfl
  npc_eq := by
    rw [setWidth_int64_add]
    have h4 : (4 : Int64).toBitVec.setWidth (plvCfg xlen).bits = zToReg (plvCfg xlen).bits 4 := by
      cases xlen <;> decide
    rw [h4]
  align_eq := hrel.align_eq

/-! ## Upper Immediates & Immediate Comparisons (`Lui`, `Auipc`, `Slti`, `Sltiu`) -/

/-- `Lui`: `riscv-coq` takes the pre-shifted 32-bit sign-extended immediate `(imm << 12)`,
matching Kraken's `LUI` which shifts the 20-bit immediate left by 12. -/
theorem equiv_Lui_cycle [Kraken.Labels] (xlen : Xlen) (rd : Reg) (imm20 : BitVec 20)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc) :
    let raw32 : BitVec 32 := (imm20.zeroExtend 32) <<< 12
    ∃ ps', stepCycle (.IInstruction (.Lui (regToInt rd) raw32.toInt)) ps = .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LUI rd (.int64 (Int64.ofNat imm20.toNat)))
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, ConstExpr.interp!]
  have hval : zToReg (plvCfg xlen).bits (((imm20.zeroExtend 32) <<< 12).toInt) =
      (((Int64.ofNat imm20.toNat).toBitVec.setWidth 32) <<< 12).signExtend (plvCfg xlen).bits := by
    have hsw : (Int64.ofNat imm20.toNat).toBitVec.setWidth 32 = imm20.zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : imm20.toNat < 2 ^ 20 := imm20.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : imm20.toNat < 2 ^ 32)]
    rw [hsw]
    simp [zToReg, BitVec.signExtend]
  rw [hval]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Auipc_cycle [Kraken.Labels] (xlen : Xlen) (rd : Reg) (imm20 : BitVec 20)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc) :
    let raw32 : BitVec 32 := (imm20.zeroExtend 32) <<< 12
    ∃ ps', stepCycle (.IInstruction (.Auipc (regToInt rd) raw32.toInt)) ps = .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.AUIPC rd (.int64 (Int64.ofNat imm20.toNat)))
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, ConstExpr.interp!]
  have hval : zToReg (plvCfg xlen).bits (((imm20.zeroExtend 32) <<< 12).toInt) =
      (((Int64.ofNat imm20.toNat).toBitVec.setWidth 32) <<< 12).signExtend (plvCfg xlen).bits := by
    have hsw : (Int64.ofNat imm20.toNat).toBitVec.setWidth 32 = imm20.zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : imm20.toNat < 2 ^ 20 := imm20.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : imm20.toNat < 2 ^ 32)]
    rw [hsw]
    simp [zToReg, BitVec.signExtend]
  have hadd : zToReg (plvCfg xlen).bits (((imm20.zeroExtend 32) <<< 12).toInt) + ps.pc =
      (pc.toBitVec.setWidth (plvCfg xlen).bits) +
        (((Int64.ofNat imm20.toNat).toBitVec.setWidth 32) <<< 12).signExtend
          (plvCfg xlen).bits := by
    rw [hrel.pc_eq, hval, BitVec.add_comm]
  rw [hadd]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Slti_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc) :
    ∃ ps', stepCycle (.IInstruction (.Slti (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.SLTI rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen).bits hw imm ⟨pc, pc + 4⟩
  have h1 : zToReg (plvCfg xlen).bits 1 = 1#(plvCfg xlen).bits := by cases xlen <;> rfl
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, ← himm, h1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sltiu_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc) :
    ∃ ps', stepCycle (.IInstruction (.Sltiu (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.SLTIU rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen).bits hw imm ⟨pc, pc + 4⟩
  have h1 : zToReg (plvCfg xlen).bits 1 = 1#(plvCfg xlen).bits := by cases xlen <;> rfl
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, ← himm, h1]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## Conditional Branches (`Beq`, `Bne`, `Blt`, `Bge`, `Bltu`, `Bgeu`) & Jumps (`Jal`, `Jalr`) -/

private theorem plvUmod_four_zero {w : Nat} (a : BitVec w)
    (h : plvUmod a (zToReg w 4) = 0#w) :
    (plvUmod a (zToReg w 4) != 0#w) = false := by
  rw [h]; simp

private theorem branch_stepCycle_helper [Kraken.Labels] (xlen : Xlen)
    (cond : Bool) (off : Int64) (ps : PlvState (plvCfg xlen).bits)
    (ks : MachineData (plvCfg xlen).bits) (pc : Int64)
    (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    let newPC := ps.pc + zToReg (plvCfg xlen).bits off.toInt
    let m : PlvM (plvCfg xlen).bits Unit :=
      PlvM.bindM
        (PlvM.whenM cond
          (if plvUmod newPC (zToReg (plvCfg xlen).bits 4) != 0#(plvCfg xlen).bits then
            PlvM.raiseExceptionWithInfo 0#(plvCfg xlen).bits 0#(plvCfg xlen).bits newPC
          else PlvM.setPC newPC))
        (fun _ => PlvM.endCycleNormal)
    ∃ ps', m ps = .ok ((), ps') ∧
      ((if cond then Kraken.Effects.done ⟨ks, pc + off⟩
        else Kraken.Effects.done ⟨ks, pc + 4⟩) : Kraken.RISCV.Effects (plvCfg xlen).bits).All
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hnpc : ps.pc + zToReg (plvCfg xlen).bits off.toInt =
      (pc + off).toBitVec.setWidth (plvCfg xlen).bits := by
    rw [hrel.pc_eq, hoff, setWidth_int64_add]
  cases cond
  · refine ⟨{ ps with pc := ps.nextPc, nextPc := ps.nextPc + zToReg (plvCfg xlen).bits 4 },
      by simp [PlvM.whenM, PlvM.bindM, PlvM.ret, PlvM.endCycleNormal], ?_⟩
    simpa [Kraken.Effects.All] using hrel.stepNormal
  · refine ⟨{ ps with
        pc := (pc + off).toBitVec.setWidth (plvCfg xlen).bits
        nextPc := (pc + off).toBitVec.setWidth (plvCfg xlen).bits +
          zToReg (plvCfg xlen).bits 4 }, ?_, ?_⟩
    · simp only [PlvM.whenM, PlvM.bindM, ↓reduceIte, hnpc, plvUmod_four_zero _ halign,
        Bool.false_eq_true, PlvM.setPC, PlvM.endCycleNormal]
    · simpa [Kraken.Effects.All] using stateRel_setPC_endCycle xlen ps ks pc (pc + off) hrel

theorem equiv_Beq_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Beq (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BEQ rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen (ks.regs.get rs1 == ks.regs.get rs2) off ps ks pc hrel halign

theorem equiv_Bne_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Bne (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BNE rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen (ks.regs.get rs1 != ks.regs.get rs2) off ps ks pc hrel halign

theorem equiv_Blt_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Blt (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BLT rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen ((ks.regs.get rs1).slt (ks.regs.get rs2)) off ps ks pc
    hrel halign

theorem equiv_Bge_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Bge (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BGE rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen (!(ks.regs.get rs1).slt (ks.regs.get rs2)) off ps ks pc
    hrel halign

theorem equiv_Bltu_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Bltu (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BLTU rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen ((ks.regs.get rs1).ult (ks.regs.get rs2)) off ps ks pc
    hrel halign

theorem equiv_Bgeu_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Bgeu (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.BGEU rs1 rs2 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
  simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, hrel.regs_eq]
  exact branch_stepCycle_helper xlen (!(ks.regs.get rs1).ult (ks.regs.get rs2)) off ps ks pc
    hrel halign

theorem equiv_Jal_cycle [Kraken.Labels] (xlen : Xlen) (rd : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((pc + off).toBitVec.setWidth (plvCfg xlen).bits)
      (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Jal (regToInt rd) off.toInt)) ps = .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.JAL rd (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + off ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hnpc : ps.pc + zToReg (plvCfg xlen).bits off.toInt =
      (pc + off).toBitVec.setWidth (plvCfg xlen).bits := by
    rw [hrel.pc_eq, hoff, setWidth_int64_add]
  have hlink : ps.pc + zToReg (plvCfg xlen).bits 4 =
      (pc + 4).toBitVec.setWidth (plvCfg xlen).bits := by
    rw [hrel.pc_eq, setWidth_int64_add]
    have h4 : (4 : Int64).toBitVec.setWidth (plvCfg xlen).bits = zToReg (plvCfg xlen).bits 4 := by
      cases xlen <;> decide
    rw [h4]
  let ps1 := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then
        (pc + 4).toBitVec.setWidth (plvCfg xlen).bits else ps.regs r' } else ps
  let ps' : PlvState (plvCfg xlen).bits :=
    { ps1 with
      pc := (pc + off).toBitVec.setWidth (plvCfg xlen).bits
      nextPc := (pc + off).toBitVec.setWidth (plvCfg xlen).bits + zToReg (plvCfg xlen).bits 4 }
  refine ⟨ps', ?_, ?_⟩
  · simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getPC, hnpc,
      plvUmod_four_zero _ halign, Bool.false_eq_true, ↓reduceIte, hlink,
      PlvM.setRegister, PlvM.setPC, PlvM.endCycleNormal, ps1, ps']
  · dsimp only [kExecOp, Operation.interp, ConstExpr.evalBranchTarget]
    simp only [MachineData.setReg, Kraken.Effects.All]
    refine ⟨trivial, ?_⟩
    have hrel1 : StateRel (plvCfg xlen) ps1
        { ks with regs := ks.regs.set rd ((pc + 4).toBitVec.setWidth (plvCfg xlen).bits) } pc :=
      hrel.setReg rd _
    exact stateRel_setPC_endCycle xlen ps1 _ pc (pc + off) hrel1

theorem equiv_Jalr_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (halign : plvUmod ((ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) &&&
      ~~~1#(plvCfg xlen).bits) (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits) :
    ∃ ps', stepCycle (.IInstruction (.Jalr (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.JALR rd rs1 (.int64 off)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => StateRel (plvCfg xlen) ps' st.data st.pc) := by
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hmask : plvLnot (zToReg (plvCfg xlen).bits 1) = ~~~1#(plvCfg xlen).bits := by
    cases xlen <;> decide
  let tgt := (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) &&&
    ~~~1#(plvCfg xlen).bits
  have hbit1 : tgt.getLsbD 1 = false := by
    have hmod : tgt.toNat % 4 = 0 := by
      have h1 : plvUmod tgt (zToReg (plvCfg xlen).bits 4) = 0#(plvCfg xlen).bits := halign
      have h4 : (zToReg (plvCfg xlen).bits 4).toNat = 4 := by cases xlen <;> decide
      have hv := congrArg BitVec.toNat h1
      simp only [plvUmod, h4, show (4 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ofInt,
        BitVec.toNat_ofNat, Nat.zero_mod] at hv
      have hlt4 : tgt.toNat % 4 < 2 ^ (plvCfg xlen).bits := by
        have : 4 ≤ 2 ^ (plvCfg xlen).bits := by cases xlen <;> decide
        omega
      have hcast : ((tgt.toNat : Int) % (4 : Nat)) = ((tgt.toNat % 4 : Nat) : Int) := by
        omega
      rw [hcast] at hv
      have hmod2 : ((tgt.toNat % 4 : Nat) : Int) % (2 ^ (plvCfg xlen).bits : Nat) =
          ((tgt.toNat % 4 : Nat) : Int) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt4)
      rw [hmod2] at hv
      exact_mod_cast hv
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    omega
  have hlink : ps.pc + zToReg (plvCfg xlen).bits 4 =
      (pc + 4).toBitVec.setWidth (plvCfg xlen).bits := by
    rw [hrel.pc_eq, setWidth_int64_add]
    have h4 : (4 : Int64).toBitVec.setWidth (plvCfg xlen).bits = zToReg (plvCfg xlen).bits 4 := by
      cases xlen <;> decide
    rw [h4]
  let tgt64 : Int64 := Int64.ofBitVec (tgt.zeroExtend 64)
  have htgt_sw : tgt64.toBitVec.setWidth (plvCfg xlen).bits = tgt := by
    cases xlen <;> apply BitVec.eq_of_toNat_eq <;> simp [tgt64]
  let ps1 := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then
        (pc + 4).toBitVec.setWidth (plvCfg xlen).bits else ps.regs r' } else ps
  let ps' : PlvState (plvCfg xlen).bits :=
    { ps1 with pc := tgt, nextPc := tgt + zToReg (plvCfg xlen).bits 4 }
  refine ⟨ps', ?_, ?_⟩
  · have hal' : (plvUmod tgt (zToReg (plvCfg xlen).bits 4) != 0#(plvCfg xlen).bits) = false :=
      plvUmod_four_zero tgt halign
    simp only [stepCycle, execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC,
      hrel.regs_eq, hoff, hmask]
    dsimp only [tgt] at hal' ⊢
    rw [hal', hlink]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [ConstExpr.interp!]
    change (if tgt.getLsbD 1 = true then Kraken.Effects.gp_unaligned tgt 4
      else MachineData.setReg ks rd ((pc + 4).toBitVec.setWidth (plvCfg xlen).bits)
        (fun s' => .done ⟨s', tgt64⟩)).All
      (fun st => StateRel (plvCfg xlen) ps' st.data st.pc)
    rw [hbit1]
    simp only [Bool.false_eq_true, ↓reduceIte, MachineData.setReg, Kraken.Effects.All]
    have hrel1 : StateRel (plvCfg xlen) ps1
        { ks with regs := ks.regs.set rd ((pc + 4).toBitVec.setWidth (plvCfg xlen).bits) } pc :=
      hrel.setReg rd _
    have hfin := stateRel_setPC_endCycle xlen ps1 _ pc tgt64 hrel1
    dsimp only [ps']
    simpa only [htgt_sw] using hfin

/-! ## Aligned Loads & Stores (`Lb`..`Sw`, `Lwu`, `Ld`, `Sd`) -/

private theorem require_read_access_all {w : Nat} (addr sz : BitVec w)
    (k : Unit → Kraken.RISCV.Effects w) (P : MachineState w → Prop)
    (h : (k ()).All P) :
    (Kraken.require_access .require_read_access addr sz k).All P := by
  unfold Kraken.require_access; dsimp only; split <;> simp [Kraken.Effects.All, h]

private theorem require_write_access_all {w : Nat} (addr sz : BitVec w)
    (k : Unit → Kraken.RISCV.Effects w) (P : MachineState w → Prop)
    (h : (k ()).All P) :
    (Kraken.require_access .require_write_access addr sz k).All P := by
  unfold Kraken.require_access; dsimp only; split <;> simp [Kraken.Effects.All, h]

private theorem plvUmod_of_isAligned {w : Nat} (hw : w = 32 ∨ w = 64)
    (mw : MemWidth) (addr : BitVec w) (hal : isAligned mw addr = true) :
    (plvUmod addr (zToReg w mw.bytes) != 0#w) = false := by
  have hb : (zToReg w mw.bytes).toNat = mw.bytes := by
    rcases hw with rfl | rfl <;> cases mw <;> decide
  have hbnz : (zToReg w mw.bytes).toNat ≠ 0 := by
    rw [hb]; cases mw <;> decide
  have hmod : addr.toNat % mw.bytes = 0 := by
    cases mw with
    | W8 => simp [MemWidth.bytes, Nat.mod_one]
    | W16 =>
      have h0 : addr.getLsbD 0 = false := by simpa [isAligned] using hal
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not] at h0
      simp only [MemWidth.bytes]; omega
    | W32 =>
      have h0 : addr.extractLsb' 0 2 = 0#2 := by simpa [isAligned] using hal
      have h1 := congrArg BitVec.toNat h0
      simp only [BitVec.extractLsb', Nat.shiftRight_zero,
        BitVec.toNat_ofNat, Nat.zero_mod] at h1
      simpa [MemWidth.bytes] using h1
    | W64 =>
      have h0 : addr.extractLsb' 0 3 = 0#3 := by simpa [isAligned] using hal
      have h1 := congrArg BitVec.toNat h0
      simp only [BitVec.extractLsb', Nat.shiftRight_zero,
        BitVec.toNat_ofNat, Nat.zero_mod] at h1
      simpa [MemWidth.bytes] using h1
  have hz : plvUmod addr (zToReg w mw.bytes) = 0#w := by
    apply BitVec.eq_of_toNat_eq
    have hcast : ((addr.toNat : Int) % (mw.bytes : Int)) = 0 := by omega
    unfold plvUmod
    rw [ite_eq_right_iff.mpr (fun h => absurd h hbnz), hb, hcast]
    simp
  rw [hz]; simp

private theorem load_stepCycle_helper (xlen : Xlen) (mw : MemWidth) (rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned mw (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits)
      mw.bytes = some val) :
    let addr := ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits
    PlvM.translate .Load (zToReg (plvCfg xlen).bits mw.bytes) addr ps = .ok (addr, ps) ∧
    PlvM.loadBytes mw.bytes addr ps = .ok (BitVec.ofInt (8 * mw.bytes) val, ps) := by
  have hw : (plvCfg xlen).bits = 32 ∨ (plvCfg xlen).bits = 64 := by cases xlen <;> simp
  have hu := plvUmod_of_isAligned hw mw _ hal
  refine ⟨?_, ?_⟩
  · simp only [PlvM.translate, hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp [PlvM.loadBytes, hrel.mem_eq, hmem]

private theorem bitVec_ofInt_eq_int_ofInt {w : Nat} (i : Int) :
    BitVec.ofInt w i = BitVec.ofInt w i := rfl

theorem equiv_Lb_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 1 =
      some val) :
    ∃ ps', stepCycle (.IInstruction (.Lb (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LB rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hal : isAligned .W8 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true := by
    simp [isAligned]
  rcases load_stepCycle_helper xlen .W8 rs1 off ps ks pc hrel hal val hmem with ⟨htr, hld⟩
  dsimp only [MemWidth.bytes] at htr hld
  rw [show ((1 : Nat) : Int) = 1 from rfl] at htr
  let v := (BitVec.ofInt 8 val).signExtend (plvCfg xlen).bits
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Lh_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned .W16 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 2 =
      some val) :
    ∃ ps', stepCycle (.IInstruction (.Lh (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LH rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  rcases load_stepCycle_helper xlen .W16 rs1 off ps ks pc hrel hal val hmem with ⟨htr, hld⟩
  dsimp only [MemWidth.bytes] at htr hld
  rw [show ((2 : Nat) : Int) = 2 from rfl] at htr
  let v := (BitVec.ofInt 16 val).signExtend (plvCfg xlen).bits
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Lw_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned .W32 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 4 =
      some val) :
    ∃ ps', stepCycle (.IInstruction (.Lw (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LW rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  rcases load_stepCycle_helper xlen .W32 rs1 off ps ks pc hrel hal val hmem with ⟨htr, hld⟩
  dsimp only [MemWidth.bytes] at htr hld
  rw [show ((4 : Nat) : Int) = 4 from rfl] at htr
  let v := (BitVec.ofInt 32 val).signExtend (plvCfg xlen).bits
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Lbu_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 1 =
      some val) :
    ∃ ps', stepCycle (.IInstruction (.Lbu (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LBU rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hal : isAligned .W8 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true := by
    simp [isAligned]
  rcases load_stepCycle_helper xlen .W8 rs1 off ps ks pc hrel hal val hmem with ⟨htr, hld⟩
  dsimp only [MemWidth.bytes] at htr hld
  rw [show ((1 : Nat) : Int) = 1 from rfl] at htr
  let v := (BitVec.ofInt 8 val).zeroExtend (plvCfg xlen).bits
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Lhu_cycle [Kraken.Labels] (xlen : Xlen) (rd rs1 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned .W16 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 2 =
      some val) :
    ∃ ps', stepCycle (.IInstruction (.Lhu (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.LHU rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  rcases load_stepCycle_helper xlen .W16 rs1 off ps ks pc hrel hal val hmem with ⟨htr, hld⟩
  dsimp only [MemWidth.bytes] at htr hld
  rw [show ((2 : Nat) : Int) = 2 from rfl] at htr
  let v := (BitVec.ofInt 16 val).zeroExtend (plvCfg xlen).bits
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Lwu_cycle [Kraken.Labels] (rd rs1 : Reg) (off : Int64)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (hal : isAligned .W32 (ks.regs.get rs1 + off.toBitVec) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec) 4 = some val) :
    ∃ ps', stepCycle (.I64Instruction (.Lwu (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.LWU rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  have hoff : zToReg 64 off.toInt = off.toBitVec := by
    have h := zToReg_eq_imm 64 (by decide) off ⟨pc, pc + 4⟩
    simp only [ConstExpr.interp!, BitVec.setWidth_eq] at h
    exact h
  rcases load_stepCycle_helper .RV64 .W32 rs1 off ps ks pc hrel
    (by simpa using hal) val (by simpa using hmem) with ⟨htr, hld⟩
  simp only [MemWidth.bytes, plvCfg, Config.bits, Xlen.bits, BitVec.setWidth_eq] at htr hld
  rw [show ((4 : Nat) : Int) = 4 from rfl] at htr
  let v := (BitVec.ofInt 32 val).zeroExtend 64
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI64, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff,
      plvCfg, Config.bits, Xlen.bits, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, BitVec.setWidth_eq,
      hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    exact ⟨trivial, hrel.setReg rd v⟩

theorem equiv_Ld_cycle [Kraken.Labels] (rd rs1 : Reg) (off : Int64)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (hal : isAligned .W64 (ks.regs.get rs1 + off.toBitVec) = true)
    (val : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec) 8 = some val) :
    ∃ ps', stepCycle (.I64Instruction (.Ld (regToInt rd) (regToInt rs1) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.LD rd { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  have hoff : zToReg 64 off.toInt = off.toBitVec := by
    have h := zToReg_eq_imm 64 (by decide) off ⟨pc, pc + 4⟩
    simp only [ConstExpr.interp!, BitVec.setWidth_eq] at h
    exact h
  rcases load_stepCycle_helper .RV64 .W64 rs1 off ps ks pc hrel
    (by simpa using hal) val (by simpa using hmem) with ⟨htr, hld⟩
  simp only [MemWidth.bytes, plvCfg, Config.bits, Xlen.bits, BitVec.setWidth_eq] at htr hld
  rw [show ((8 : Nat) : Int) = 8 from rfl] at htr
  let v := (BitVec.ofInt 64 val).signExtend 64
  let ps' := if 0 < regToInt rd && regToInt rd < 32 then
    { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' } else ps
  refine ⟨ps', ?_, ?_⟩
  · simp only [execute, executeI64, PlvM.bindM, PlvM.getRegister, hrel.regs_eq, hoff,
      plvCfg, Config.bits, Xlen.bits, htr, hld]
    rfl
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.load, MemExpr.eval, ConstExpr.interp!, BitVec.setWidth_eq,
      hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply require_read_access_all
    simp only [MemWidth.bytes, MemWidth.bits, hmem, MachineData.setReg, Kraken.Effects.All]
    have hv : (BitVec.ofInt 64 val) = v := by simp [v]
    rw [hv]
    exact ⟨trivial, hrel.setReg rd v⟩

private theorem stateRel_storeMem {cfg : Config} {ps : PlvState cfg.bits}
    {ks : MachineData cfg.bits} {pc : Int64} (hrel : StateRel cfg ps ks pc)
    (m : Mem cfg.bits) :
    StateRel cfg { ps with mem := m } { ks with dmem := m } pc where
  regs_eq := hrel.regs_eq
  mem_eq := rfl
  pc_eq := hrel.pc_eq
  npc_eq := hrel.npc_eq
  align_eq := hrel.align_eq

theorem equiv_Sb_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (old : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 1 =
      some old) :
    ∃ ps', stepCycle (.IInstruction (.Sb (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.SB rs2 { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hal : isAligned .W8 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true := by
    simp [isAligned]
  have hwu : (plvCfg xlen).bits = 32 ∨ (plvCfg xlen).bits = 64 := by cases xlen <;> simp
  have hu := plvUmod_of_isAligned hwu .W8 _ hal
  dsimp only [MemWidth.bytes] at hu
  rw [show ((1 : Nat) : Int) = 1 from rfl] at hu
  let m' := Mem.storeInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 1
    ((ks.regs.get rs2).setWidth 8).toInt
  refine ⟨{ ps with mem := m' }, ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.translate, PlvM.storeBytes,
      hrel.regs_eq, hrel.mem_eq, hoff, hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hmem, m']
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.store, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_write_access_all
    simp only [MemWidth.bytes, hmem, Kraken.Effects.All]
    exact ⟨trivial, stateRel_storeMem hrel m'⟩

theorem equiv_Sh_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned .W16 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (old : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 2 =
      some old) :
    ∃ ps', stepCycle (.IInstruction (.Sh (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.SH rs2 { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hwu : (plvCfg xlen).bits = 32 ∨ (plvCfg xlen).bits = 64 := by cases xlen <;> simp
  have hu := plvUmod_of_isAligned hwu .W16 _ hal
  dsimp only [MemWidth.bytes] at hu
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hu
  let m' := Mem.storeInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 2
    ((ks.regs.get rs2).setWidth 16).toInt
  refine ⟨{ ps with mem := m' }, ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.translate, PlvM.storeBytes,
      hrel.regs_eq, hrel.mem_eq, hoff, hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hmem, m']
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.store, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_write_access_all
    simp only [MemWidth.bytes, hmem, Kraken.Effects.All]
    exact ⟨trivial, stateRel_storeMem hrel m'⟩

theorem equiv_Sw_cycle [Kraken.Labels] (xlen : Xlen) (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState (plvCfg xlen).bits) (ks : MachineData (plvCfg xlen).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen) ps ks pc)
    (hal : isAligned .W32 (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) = true)
    (old : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 4 =
      some old) :
    ∃ ps', stepCycle (.IInstruction (.Sw (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg xlen) (.SW rs2 { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen) ps' st.data st.pc) := by
  apply stepCycle_of_execute
  have hw : (plvCfg xlen).bits ≤ 64 := by cases xlen <;> simp
  have hoff : zToReg (plvCfg xlen).bits off.toInt = off.toBitVec.setWidth (plvCfg xlen).bits := by
    simpa [ConstExpr.interp!] using zToReg_eq_imm (plvCfg xlen).bits hw off ⟨pc, pc + 4⟩
  have hwu : (plvCfg xlen).bits = 32 ∨ (plvCfg xlen).bits = 64 := by cases xlen <;> simp
  have hu := plvUmod_of_isAligned hwu .W32 _ hal
  dsimp only [MemWidth.bytes] at hu
  rw [show ((4 : Nat) : Int) = 4 from rfl] at hu
  let m' := Mem.storeInt ks.dmem (ks.regs.get rs1 + off.toBitVec.setWidth (plvCfg xlen).bits) 4
    ((ks.regs.get rs2).setWidth 32).toInt
  refine ⟨{ ps with mem := m' }, ?_, ?_⟩
  · simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.translate, PlvM.storeBytes,
      hrel.regs_eq, hrel.mem_eq, hoff, hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hmem, m']
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.store, MemExpr.eval, ConstExpr.interp!, hal, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    apply require_write_access_all
    simp only [MemWidth.bytes, hmem, Kraken.Effects.All]
    exact ⟨trivial, stateRel_storeMem hrel m'⟩

theorem equiv_Sd_cycle [Kraken.Labels] (rs1 rs2 : Reg) (off : Int64)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (hal : isAligned .W64 (ks.regs.get rs1 + off.toBitVec) = true)
    (old : Int)
    (hmem : Mem.loadInt ks.dmem (ks.regs.get rs1 + off.toBitVec) 8 = some old) :
    ∃ ps', stepCycle (.I64Instruction (.Sd (regToInt rs1) (regToInt rs2) off.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SD rs2 { base := rs1, offset := .int64 off })
        ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  have hoff : zToReg 64 off.toInt = off.toBitVec := by
    have h := zToReg_eq_imm 64 (by decide) off ⟨pc, pc + 4⟩
    simp only [ConstExpr.interp!, BitVec.setWidth_eq] at h
    exact h
  have hu := plvUmod_of_isAligned (Or.inr rfl) .W64 _ hal
  dsimp only [MemWidth.bytes] at hu
  rw [show ((8 : Nat) : Int) = 8 from rfl] at hu
  let m' := Mem.storeInt ks.dmem (ks.regs.get rs1 + off.toBitVec) 8
    ((ks.regs.get rs2).setWidth 64).toInt
  refine ⟨{ ps with mem := m' }, ?_, ?_⟩
  · simp only [execute, executeI64, PlvM.bindM, PlvM.getRegister, PlvM.translate, PlvM.storeBytes,
      hrel.regs_eq, hoff, plvCfg, Config.bits, hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hrel.mem_eq, hmem, m']
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.store, MemExpr.eval, ConstExpr.interp!, BitVec.setWidth_eq,
      hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply require_write_access_all
    simp only [MemWidth.bytes, hmem, Kraken.Effects.All]
    exact ⟨trivial, stateRel_storeMem hrel m'⟩

/-! ## RV64I 32-bit Word Instructions (`Addiw`..`Sraw`) -/

theorem equiv_Addiw_cycle [Kraken.Labels] (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Addiw (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.ADDIW rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have himm64 : zToReg 64 imm.toInt = imm.toBitVec := by
    have h := zToReg_eq_imm 64 (by decide) imm ⟨pc, pc + 4⟩
    simp only [ConstExpr.interp!, BitVec.setWidth_eq] at h
    exact h
  have hadd : (ks.regs.get rs1 + imm.toBitVec).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 + imm.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, ConstExpr.interp!, hrel.regs_eq,
    plvS32, himm64, hadd]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Slliw_cycle [Kraken.Labels] (rd rs1 : Reg) (shamt : Nat) (hsh : shamt < 32)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Slliw (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SLLIW rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have hshl : (ks.regs.get rs1 <<< shamt).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 <<< shamt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hge : i < shamt
    · simp [hge]
    · have hlt : i - shamt < 32 := by omega
      have hi64 : i < 64 := by omega
      simp [hge, hlt, hi64]
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvSll,
    Int.toNat_natCast, hsh, decide_true, hshl]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Srliw_cycle [Kraken.Labels] (rd rs1 : Reg) (shamt : Nat) (hsh : shamt < 32)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Srliw (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SRLIW rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have hshr : ((ks.regs.get rs1).setWidth 32 |>.zeroExtend 64 |>.ushiftRight shamt).setWidth 32 =
      ((ks.regs.get rs1).setWidth 32).ushiftRight shamt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hlt : shamt + i < 32
    · simp [BitVec.getLsbD_ushiftRight, hlt, show shamt + i < 64 by omega]
    · simp [BitVec.getLsbD_ushiftRight, hlt]
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvU32, plvSrl,
    Int.toNat_natCast, hsh, decide_true, hshr]
  exact ⟨trivial, hrel.setReg rd _⟩

private theorem sra_setWidth32 (x : BitVec 64) (sh : Nat) :
    (((x.setWidth 32).signExtend 64).sshiftRight sh).setWidth 32 =
      (x.setWidth 32).sshiftRight sh := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : ¬ (64 ≤ i) := by omega
  have hi32 : ¬ (32 ≤ i) := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and,
    hi64, hi32, decide_false, Bool.not_false]
  by_cases hlt : sh + i < 32
  · have hlt64 : sh + i < 64 := by omega
    simp [hlt, hlt64, BitVec.getElem_signExtend]
  · by_cases hlt64 : sh + i < 64
    · simp [hlt, hlt64, BitVec.getElem_signExtend]
    · simp [hlt, hlt64, BitVec.msb_signExtend]

theorem equiv_Sraiw_cycle [Kraken.Labels] (rd rs1 : Reg) (shamt : Nat) (hsh : shamt < 32)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Sraiw (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SRAIW rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvSra,
    Int.toNat_natCast, hsh, decide_true]
  rw [sra_setWidth32]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sllw_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Sllw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SLLW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have hmod : ((ks.regs.get rs2).setWidth 32).toNat % 32 = (ks.regs.get rs2).toNat % 32 := by
    simp only [BitVec.toNat_setWidth]; omega
  have hshl : (ks.regs.get rs1 <<< ((ks.regs.get rs2).toNat % 32)).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 <<< ((ks.regs.get rs2).toNat % 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hge : i < (ks.regs.get rs2).toNat % 32
    · simp [hge]
    · have hlt : i - (ks.regs.get rs2).toNat % 32 < 32 := by omega
      have hi64 : i < 64 := by omega
      simp [hge, hlt, hi64]
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvSll,
    regToShamt5, Int.toNat_natCast, hmod, hshl]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Srlw_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Srlw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SRLW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have hmod : ((ks.regs.get rs2).setWidth 32).toNat % 32 = (ks.regs.get rs2).toNat % 32 := by
    simp only [BitVec.toNat_setWidth]; omega
  let sh := (ks.regs.get rs2).toNat % 32
  have hshr : (((ks.regs.get rs1).setWidth 32).zeroExtend 64 |>.ushiftRight sh).setWidth 32 =
      ((ks.regs.get rs1).setWidth 32).ushiftRight sh := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hlt : sh + i < 32
    · simp [BitVec.getLsbD_ushiftRight, hlt, show sh + i < 64 by omega]
    · simp [BitVec.getLsbD_ushiftRight, hlt]
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvU32,
    plvSrl, regToShamt5, Int.toNat_natCast, hmod]
  rw [hshr]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sraw_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64) ps ks pc) :
    ∃ ps', stepCycle (.I64Instruction (.Sraw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.SRAW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  have hmod : ((ks.regs.get rs2).setWidth 32).toNat % 32 = (ks.regs.get rs2).toNat % 32 := by
    simp only [BitVec.toNat_setWidth]; omega
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, plvS32, plvSra,
    regToShamt5, Int.toNat_natCast, hmod]
  rw [sra_setWidth32]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## Conditional `ExecuteM64.v` Equivalence on Canonical 32-bit Inputs

While `ExecuteM64.v` disagrees with the RISC-V RV64M ISA on arbitrary 64-bit inputs (proved by
`plv_divw_discrepancy`, `plv_divuw_discrepancy`, `plv_remw_remuw_discrepancy` in
`PlvRISCV/KrakenBridge.lean`), it agrees with Kraken whenever the input registers hold canonical
32-bit values (`plvS32 x = x` for signed `Divw`/`Remw`, `plvU32 x = x` for unsigned
`Divuw`/`Remuw`). -/

private theorem setWidth32_signExtend64 (a : BitVec 32) :
    (a.signExtend 64).setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  simp [BitVec.getElem_signExtend, hi, hi64]

private theorem setWidth32_ofInt64 (z : Int) :
    (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

private theorem plvDiv_canonical_s32 (a b : BitVec 32) :
    let x := a.signExtend 64
    let y := b.signExtend 64
    plvS32 (if (x == BitVec.intMin 64) && (y == -zToReg 64 1) then x
            else if y == 0#64 then -zToReg 64 1
            else plvSquot x y) = (rvDiv a b).signExtend 64 := by
  intro x y
  have ha : x.toInt = a.toInt := by
    simp only [x, BitVec.toInt_signExtend, show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by have := a.le_toInt; omega) (by have := a.toInt_lt; omega)
  have hb : y.toInt = b.toInt := by
    simp only [y, BitVec.toInt_signExtend, show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by have := b.le_toInt; omega) (by have := b.toInt_lt; omega)
  by_cases hb0 : b = 0#32
  · subst hb0
    have hy0 : y = 0#64 := by decide
    have hyn : (y == -zToReg 64 1) = false := by rw [hy0]; decide
    simp [rvDiv, hy0, plvS32]
  · have hb64 : y ≠ 0#64 := by
      intro h; apply hb0
      have := congrArg (BitVec.setWidth 32) h
      simpa [y, setWidth32_signExtend64] using this
    have hb_int_nz : b.toInt ≠ 0 := by
      intro h; apply hb0
      exact BitVec.eq_of_toInt_eq (by simpa using h)
    by_cases hovf : a = BitVec.intMin 32 ∧ b = BitVec.allOnes 32
    · rcases hovf with ⟨rfl, rfl⟩
      decide
    · have ha_rng : -(2 ^ 31 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 31 := ⟨a.le_toInt, a.toInt_lt⟩
      have h64_not_min : ((x == BitVec.intMin 64) && (y == -zToReg 64 1)) = false := by
        rw [Bool.and_eq_false_iff]; left
        rw [beq_eq_false_iff_ne]; intro hx
        have h2 := congrArg BitVec.toInt hx
        rw [ha] at h2
        have hmin : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
        omega
      have h32_not_min : ((a == BitVec.intMin 32) && (b == BitVec.allOnes 32)) = false := by
        cases h : (a == BitVec.intMin 32) && (b == BitVec.allOnes 32)
        · rfl
        · exfalso; apply hovf
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
      have hq_eq : (BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt)).setWidth 32 =
          BitVec.ofInt 32 (Int.tdiv a.toInt b.toInt) := setWidth32_ofInt64 _
      have hy_beq : (y == 0#64) = false := beq_eq_false_iff_ne.mpr hb64
      have hb_beq : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
      simp only [h64_not_min, hy_beq, rvDiv, hb_beq, h32_not_min, Bool.false_eq_true, ↓reduceIte,
        plvSquot, ha, hb, hb_int_nz, plvS32, hq_eq]
      congr 1
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

private theorem plvRem_canonical_s32 (a b : BitVec 32) :
    let x := a.signExtend 64
    let y := b.signExtend 64
    plvS32 (if (x == BitVec.intMin 64) && (y == -zToReg 64 1) then 0#64
            else if y == 0#64 then x
            else plvSrem x y) = (rvRem a b).signExtend 64 := by
  intro x y
  have ha : x.toInt = a.toInt := by
    simp only [x, BitVec.toInt_signExtend, show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by have := a.le_toInt; omega) (by have := a.toInt_lt; omega)
  have hb : y.toInt = b.toInt := by
    simp only [y, BitVec.toInt_signExtend, show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by have := b.le_toInt; omega) (by have := b.toInt_lt; omega)
  by_cases hb0 : b = 0#32
  · subst hb0
    have hy0 : y = 0#64 := by decide
    have hyn : (y == -zToReg 64 1) = false := by rw [hy0]; decide
    simp [rvRem, hy0, plvS32, x, setWidth32_signExtend64]
  · have hb64 : y ≠ 0#64 := by
      intro h; apply hb0
      have := congrArg (BitVec.setWidth 32) h
      simpa [y, setWidth32_signExtend64] using this
    have hb_int_nz : b.toInt ≠ 0 := by
      intro h; apply hb0
      exact BitVec.eq_of_toInt_eq (by simpa using h)
    by_cases hovf : a = BitVec.intMin 32 ∧ b = BitVec.allOnes 32
    · rcases hovf with ⟨rfl, rfl⟩
      decide
    · have ha_rng : -(2 ^ 31 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 31 := ⟨a.le_toInt, a.toInt_lt⟩
      have h64_not_min : ((x == BitVec.intMin 64) && (y == -zToReg 64 1)) = false := by
        rw [Bool.and_eq_false_iff]; left
        rw [beq_eq_false_iff_ne]; intro hx
        have h2 := congrArg BitVec.toInt hx
        rw [ha] at h2
        have hmin : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
        omega
      have h32_not_min : ((a == BitVec.intMin 32) && (b == BitVec.allOnes 32)) = false := by
        cases h : (a == BitVec.intMin 32) && (b == BitVec.allOnes 32)
        · rfl
        · exfalso; apply hovf
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
      have hr_eq : (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)).setWidth 32 =
          BitVec.ofInt 32 (Int.tmod a.toInt b.toInt) := setWidth32_ofInt64 _
      have hy_beq : (y == 0#64) = false := beq_eq_false_iff_ne.mpr hb64
      have hb_beq : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
      simp only [h64_not_min, hy_beq, rvRem, hb_beq, h32_not_min, Bool.false_eq_true, ↓reduceIte,
        plvSrem, ha, hb, hb_int_nz, plvS32, hr_eq]
      congr 1
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, BitVec.toInt_srem]
      have hrem_lt : (a.toInt.tmod b.toInt).natAbs < b.toInt.natAbs := by
        rw [Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb_int_nz)
      have hb_min := b.le_toInt
      have hb_max := b.toInt_lt
      exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem plvDivu_canonical_u32 (a b : BitVec 32) :
    let x := a.zeroExtend 64
    let y := b.zeroExtend 64
    plvS32 (if y == 0#64 then BitVec.allOnes 64 else plvUdiv x y) =
      (rvDivu a b).signExtend 64 := by
  intro x y
  by_cases hb0 : b = 0#32
  · subst hb0
    have hy0 : y = 0#64 := by decide
    simp [rvDivu, hy0, plvS32]
  · have hb64 : y ≠ 0#64 := by
      intro h; apply hb0
      have := congrArg (BitVec.setWidth 32) h
      simpa [y, BitVec.setWidth_setWidth] using this
    have hb_nat_nz : y.toNat ≠ 0 := by
      intro h; apply hb64; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hq : (plvUdiv x y).setWidth 32 = a / b := by
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat = a.toNat := by
        have hlt64 : a.toNat < 2 ^ 64 := by have := a.isLt; omega
        simp [x, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
      have hy : y.toNat = b.toNat := by
        have hlt64 : b.toNat < 2 ^ 64 := by have := b.isLt; omega
        simp [y, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
      have hlt : a.toNat / b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
      have hbnz : b.toNat ≠ 0 := by
        intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
      simp only [plvUdiv, hx, hy, hbnz, ↓reduceIte, setWidth32_ofInt64,
        BitVec.toNat_ofInt, BitVec.toNat_udiv]
      have hcast : ((a.toNat : Int) / (b.toNat : Int)) = ((a.toNat / b.toNat : Nat) : Int) :=
        (Int.natCast_ediv a.toNat b.toNat).symm
      rw [hcast]
      have hm : ((a.toNat / b.toNat : Nat) : Int) % (2 ^ 32 : Nat) =
          ((a.toNat / b.toNat : Nat) : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
      rw [hm]; rfl
    have hy_beq : (y == 0#64) = false := beq_eq_false_iff_ne.mpr hb64
    have hb_beq : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    simp only [rvDivu, hy_beq, hb_beq, Bool.false_eq_true, ↓reduceIte, plvS32, hq]

private theorem plvRemu_canonical_u32 (a b : BitVec 32) :
    let x := a.zeroExtend 64
    let y := b.zeroExtend 64
    plvS32 (if y == 0#64 then x else plvUmod x y) = (rvRemu a b).signExtend 64 := by
  intro x y
  by_cases hb0 : b = 0#32
  · subst hb0
    have hy0 : y = 0#64 := by decide
    simp [rvRemu, hy0, plvS32, x]
  · have hb64 : y ≠ 0#64 := by
      intro h; apply hb0
      have := congrArg (BitVec.setWidth 32) h
      simpa [y, BitVec.setWidth_setWidth] using this
    have hb_nat_nz : y.toNat ≠ 0 := by
      intro h; apply hb64; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hr : (plvUmod x y).setWidth 32 = a % b := by
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat = a.toNat := by
        have hlt64 : a.toNat < 2 ^ 64 := by have := a.isLt; omega
        simp [x, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
      have hy : y.toNat = b.toNat := by
        have hlt64 : b.toNat < 2 ^ 64 := by have := b.isLt; omega
        simp [y, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
      have hlt : a.toNat % b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
      have hbnz : b.toNat ≠ 0 := by
        intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
      simp only [plvUmod, hx, hy, hbnz, ↓reduceIte, setWidth32_ofInt64,
        BitVec.toNat_ofInt, BitVec.toNat_umod]
      have hcast : ((a.toNat : Int) % (b.toNat : Int)) = ((a.toNat % b.toNat : Nat) : Int) :=
        (Int.natCast_emod a.toNat b.toNat).symm
      rw [hcast]
      have hm : ((a.toNat % b.toNat : Nat) : Int) % (2 ^ 32 : Nat) =
          ((a.toNat % b.toNat : Nat) : Int) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
      rw [hm]; rfl
    have hy_beq : (y == 0#64) = false := beq_eq_false_iff_ne.mpr hb64
    have hb_beq : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    simp only [rvRemu, hy_beq, hb_beq, Bool.false_eq_true, ↓reduceIte, plvS32, hr]

theorem equiv_Divw_canonical_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64) (pc : Int64)
    (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (h1 : plvS32 (ks.regs.get rs1) = ks.regs.get rs1)
    (h2 : plvS32 (ks.regs.get rs2) = ks.regs.get rs2) :
    ∃ ps', stepCycle (.M64Instruction (.Divw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.DIVW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  have hval := plvDiv_canonical_s32 ((ks.regs.get rs1).setWidth 32) ((ks.regs.get rs2).setWidth 32)
  dsimp only [plvS32] at h1 h2
  rw [h1, h2] at hval
  rw [hval]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Remw_canonical_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64) (pc : Int64)
    (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (h1 : plvS32 (ks.regs.get rs1) = ks.regs.get rs1)
    (h2 : plvS32 (ks.regs.get rs2) = ks.regs.get rs2) :
    ∃ ps', stepCycle (.M64Instruction (.Remw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.REMW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  have hval := plvRem_canonical_s32 ((ks.regs.get rs1).setWidth 32) ((ks.regs.get rs2).setWidth 32)
  dsimp only [plvS32] at h1 h2
  rw [h1, h2] at hval
  rw [hval]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Divuw_canonical_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64) (pc : Int64)
    (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (h1 : plvU32 (ks.regs.get rs1) = ks.regs.get rs1)
    (h2 : plvU32 (ks.regs.get rs2) = ks.regs.get rs2) :
    ∃ ps', stepCycle (.M64Instruction (.Divuw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.DIVUW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  have hval := plvDivu_canonical_u32 ((ks.regs.get rs1).setWidth 32) ((ks.regs.get rs2).setWidth 32)
  dsimp only [plvU32] at h1 h2
  rw [h1, h2] at hval
  rw [hval]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Remuw_canonical_cycle [Kraken.Labels] (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64) (pc : Int64)
    (hrel : StateRel (plvCfg .RV64) ps ks pc)
    (h1 : plvU32 (ks.regs.get rs1) = ks.regs.get rs1)
    (h2 : plvU32 (ks.regs.get rs2) = ks.regs.get rs2) :
    ∃ ps', stepCycle (.M64Instruction (.Remuw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
      kExecOp (plvCfg .RV64) (.REMUW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
        (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64) ps' st.data st.pc) := by
  apply stepCycle_of_execute .RV64
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  have hval := plvRemu_canonical_u32 ((ks.regs.get rs1).setWidth 32) ((ks.regs.get rs2).setWidth 32)
  dsimp only [plvU32] at h1 h2
  rw [h1, h2] at hval
  rw [hval]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## Multi-Step `runN` Simulation into `Kraken.RISCV.Eventually` -/

/-- Execute `n` consecutive `stepCycle` steps fetching from an instruction map `fetch`. -/
def runN {w : Nat} (fetch : BitVec w → Option Instruction) :
    Nat → PlvState w → Except (PlvFault w) (PlvState w)
  | 0, s => .ok s
  | n + 1, s =>
    match fetch s.pc with
    | none => .error (.unmappedMem s.pc)
    | some inst =>
      match stepCycle inst s with
      | .ok ((), s') => runN fetch n s'
      | .error e => .error e

/-- Multi-step simulation theorem: any `n`-step `PlvRISCV` execution whose single-step
fetch/execute pairs simulate a Kraken step function `kstep` lifts directly into
`Kraken.RISCV.Eventually kstep`. -/
theorem runN_bisim {xlen : Xlen}
    (fetch : BitVec (plvCfg xlen).bits → Option Instruction)
    (kstep : MachineState (plvCfg xlen).bits → (MachineState (plvCfg xlen).bits → Prop) → Prop)
    (hstep : ∀ (ps ps' : PlvState (plvCfg xlen).bits) (ks : MachineState (plvCfg xlen).bits)
      (inst : Instruction),
      StateRel (plvCfg xlen) ps ks.data ks.pc →
      fetch ps.pc = some inst →
      stepCycle inst ps = .ok ((), ps') →
      kstep ks (fun ks' => StateRel (plvCfg xlen) ps' ks'.data ks'.pc)) :
    ∀ (n : Nat) (ps psEnd : PlvState (plvCfg xlen).bits) (ks : MachineState (plvCfg xlen).bits),
      StateRel (plvCfg xlen) ps ks.data ks.pc →
      runN fetch n ps = .ok psEnd →
      Eventually kstep (fun ksEnd => StateRel (plvCfg xlen) psEnd ksEnd.data ksEnd.pc) ks := by
  intro n
  induction n with
  | zero =>
    intro ps psEnd ks hrel hrun
    simp only [runN, Except.ok.injEq] at hrun
    subst hrun
    exact Eventually.done ks hrel
  | succ n ih =>
    intro ps psEnd ks hrel hrun
    simp only [runN] at hrun
    cases hfetch : fetch ps.pc with
    | none => simp [hfetch] at hrun
    | some inst =>
      simp only [hfetch] at hrun
      cases hcyc : stepCycle inst ps with
      | error e => simp [hcyc] at hrun
      | ok res =>
        rcases res with ⟨⟨⟩, ps'⟩
        simp only [hcyc] at hrun
        have hk := hstep ps ps' ks inst hrel hfetch hcyc
        exact Eventually.step ks _ hk (fun ks' hrel' => ih ps' psEnd ks' hrel' hrun)

/-! ## Discrepancy Witness: `DefaultRiscvState` (`strictAlign = false`) vs Kraken Alignment -/

/-- **Genuine Semantic Discrepancy (`DefaultRiscvState` vs Kraken)**:
In `mit-plv/riscv-coq` (`Spec/Machine.v:136-141`), `DefaultRiscvState` defines
`translate _ _ := Return` (allowing unaligned memory accesses), whereas Kraken unconditionally
enforces natural alignment and traps with `.gp_unaligned` on address `1` for `LW`. -/
theorem plv_default_unaligned_discrepancy [Kraken.Labels] (p : Std.Rco Int64) (npc : Int64) :
    let m : Mem 32 := Mem.storeBytes ∅ 1#32 [0x78, 0x56, 0x34, 0x12]
    let ps : PlvState 32 :=
      { regs := fun r => if r == 5 then 1#32 else 0#32
        pc := 0#32, nextPc := 4#32, mem := m, strictAlign := false }
    let ks : MachineData 32 := { regs := { X5 := 1#32 }, dmem := m }
    (∃ ps', execute (.IInstruction (.Lw 6 5 0)) ps = .ok ((), ps') ∧
      ps'.regs 6 = 0x12345678#32) ∧
    Operation.interp (plvCfg .RV32) (.LW .x6 { base := .x5, offset := 0 }) p ks
      (fun s' => .done ⟨s', npc⟩) (fun a s' => .done ⟨s', a⟩) =
      .gp_unaligned 1#32 4 := by
  intro m ps ks
  constructor
  · have hget : ∀ i : Nat, i < 4 →
        m.get? (1#32 + BitVec.ofNat 32 i) = ([0x78, 0x56, 0x34, 0x12] : List UInt8)[i]? := by
      intro i hi
      simp only [m, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?,
        Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_empty, Option.or_none]
      simpa [Std.ExtHashMap.get?_eq_getElem?] using
        get?_At_idx [0x78, 0x56, 0x34, 0x12] 1#32 i (by omega) (by simp)
    have hbytes : Mem.loadBytes m 1#32 4 = some [0x78, 0x56, 0x34, 0x12] := by
      simp only [Mem.loadBytes, List.range, List.range.loop, List.map_cons,
        List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
        hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
      rfl
    have hload : Mem.loadInt m 1#32 4 = some (Int.ofBytes [0x78, 0x56, 0x34, 0x12]) := by
      simp [Mem.loadInt, hbytes]
    let ps' : PlvState 32 :=
      { ps with regs := fun r' => if r' == 6 then
          (BitVec.ofInt 32 (Int.ofBytes [0x78, 0x56, 0x34, 0x12])).signExtend 32 else ps.regs r' }
    refine ⟨ps', ?_, ?_⟩
    · have haddr : (if ((5 : Int) == 0) = true then 0#32
          else if ((5 : Int) == 5) = true then 1#32 else 0#32) +
          zToReg 32 0 = 1#32 := by decide
      simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.translate, PlvM.loadBytes,
        PlvM.setRegister, ps, ps', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [haddr, hload]
      rfl
    · decide
  · dsimp only [Operation.interp]
    simp [MachineData.load, plvCfg, MemExpr.eval, ConstExpr.interp!, RegFile.get, isAligned, ks]

end PlvRISCV.Bridge
