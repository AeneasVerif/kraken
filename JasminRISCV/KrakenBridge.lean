module

import all Kraken.Mem
public import JasminRISCV.WordEquiv
public import Kraken.RISCV.OmniSemantics
public import Kraken.RISCV.Regs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Equivalence & Bisimulation: `JasminRISCV` ↔ `Kraken.RISCV`

Establishes:
1. State correspondence (`StateRel`) between `JasminRISCV.AsmMem (Mem 32)` and
   `Kraken.RISCV.MachineData 32`.
2. Exact single-step instruction equivalence for all RV32IM base instructions, pseudo-instructions
   (`MV`, `NOT`, `NEG`, `LI`), loads/stores (`LB`, `LH`, `LW`, `LBU`, `LHU`, `SB`, `SH`, `SW`),
   conditional branches (`Jcc`), and `riscv_extra_op` (`SWAP`, `Oriscv_add_large_imm`).
3. Multi-step straight-line / block-level bisimulation linking `JasminRISCV.asmsemN` to
   `Kraken.RISCV.Eventually (step1 cfg exe)`.
4. Formal discrepancy witnesses for all genuine semantic differences.
-/

@[expose] public section

namespace JasminRISCV.Bridge

open Kraken.RISCV
open JasminRISCV.Equiv

/-! ## Configuration & Register Mapping -/

/-- Kraken RV32IM configuration matching Jasmin's base RV32IM ISA. -/
@[simp, reducible] def krakenCfg (core : Riscv32Core) : Config :=
  { xlen := .RV32
    hasM := core.hasM
    hasC := false }

/-- Alias for `krakenCfg` (Kraken enforces strict natural alignment on loads/stores). -/
@[simp, reducible] def krakenCfgStrict (core : Riscv32Core) : Config :=
  krakenCfg core

/-- Embed Jasmin's 29 allocatable registers into Kraken's 32 architectural registers.
`x0` (`zero`), `x3` (`gp`), and `x4` (`tp`) are outside the image. -/
def toKrakenReg : Register → Reg
  | .RA  => .x1  | .SP  => .x2  | .X5  => .x5  | .X6  => .x6
  | .X7  => .x7  | .X8  => .x8  | .X9  => .x9  | .X10 => .x10
  | .X11 => .x11 | .X12 => .x12 | .X13 => .x13 | .X14 => .x14
  | .X15 => .x15 | .X16 => .x16 | .X17 => .x17 | .X18 => .x18
  | .X19 => .x19 | .X20 => .x20 | .X21 => .x21 | .X22 => .x22
  | .X23 => .x23 | .X24 => .x24 | .X25 => .x25 | .X26 => .x26
  | .X27 => .x27 | .X28 => .x28 | .X29 => .x29 | .X30 => .x30
  | .X31 => .x31

def toKrakenOptReg : Option Register → Reg
  | none => .x0
  | some r => toKrakenReg r

theorem toKrakenReg_ne_x0 (r : Register) : toKrakenReg r ≠ .x0 := by
  cases r <;> decide

theorem toKrakenReg_ne_gp (r : Register) : toKrakenReg r ≠ .x3 := by
  cases r <;> decide

theorem toKrakenReg_ne_tp (r : Register) : toKrakenReg r ≠ .x4 := by
  cases r <;> decide

theorem toKrakenReg_inj {r1 r2 : Register} (h : toKrakenReg r1 = toKrakenReg r2) : r1 = r2 := by
  cases r1 <;> cases r2 <;> first | rfl | cases h

/-! ## State Relation -/

/-- Exact data-state correspondence between a Jasmin `AsmMem (Mem 32)` and a
Kraken `MachineData 32`: every allocatable register holds the same 32-bit value, and
data memory is identical. -/
structure StateRel (js : AsmMem (Mem 32)) (ks : MachineData 32) : Prop where
  regs_eq : ∀ r : Register, js.asmReg r = ks.regs.get (toKrakenReg r)
  mem_eq  : js.asmMem = ks.dmem

/-- `StateRel` plus preservation of unmodeled Kraken architectural state (`x3`/`gp`, `x4`/`tp`,
and `csrs`), matching the RISC-V ELF psABI platform-register preservation invariant. -/
def FrameEq (ks0 ks1 : MachineData 32) : Prop :=
  ks1.regs.X3 = ks0.regs.X3 ∧ ks1.regs.X4 = ks0.regs.X4 ∧ ks1.csrs = ks0.csrs

theorem FrameEq.refl (ks : MachineData 32) : FrameEq ks ks := ⟨rfl, rfl, rfl⟩

theorem FrameEq.trans {a b c : MachineData 32} (h1 : FrameEq a b) (h2 : FrameEq b c) :
    FrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem FrameEq.setReg (ks : MachineData 32) (r : Register) (v : BitVec 32) :
    FrameEq ks { ks with regs := ks.regs.set (toKrakenReg r) v } := by
  refine ⟨?_, ?_, rfl⟩
  · have h3 : (ks.regs.set (toKrakenReg r) v).get .x3 = ks.regs.get .x3 :=
      RegFile.get_set_of_ne _ (toKrakenReg_ne_gp r) v
    simpa [RegFile.get] using h3
  · have h4 : (ks.regs.set (toKrakenReg r) v).get .x4 = ks.regs.get .x4 :=
      RegFile.get_set_of_ne _ (toKrakenReg_ne_tp r) v
    simpa [RegFile.get] using h4

theorem StateRel.setReg {js : AsmMem (Mem 32)} {ks : MachineData 32}
    (h : StateRel js ks) (r : Register) (v : BitVec 32) :
    StateRel (memWriteReg .msbMerge r .u32 v js)
      { ks with regs := ks.regs.set (toKrakenReg r) v } where
  regs_eq r' := by
    by_cases hr : r' = r
    · subst hr
      simp [memWriteReg, RegMap.get_set_same, RegFile.get_set_same _ (toKrakenReg_ne_x0 r')]
    · have hne : toKrakenReg r ≠ toKrakenReg r' := fun heq => hr (toKrakenReg_inj heq).symm
      simp [memWriteReg, RegMap.get_set_ne _ hr, RegFile.get_set_of_ne _ hne, h.regs_eq r']
  mem_eq := h.mem_eq

theorem StateRel.optReg_eq {js : AsmMem (Mem 32)} {ks : MachineData 32}
    (h : StateRel js ks) (ro : Option Register) :
    semCondArg js.asmReg ro = ks.regs.get (toKrakenOptReg ro) := by
  cases ro with
  | none => simp [toKrakenOptReg]
  | some r => exact h.regs_eq r

/-- Helper: running a Kraken `Operation` with trivial `next`/`jmp` continuations and evaluating
its `Kraken.Effects.All` postcondition. -/
def kExecOp [Kraken.Labels] (cfg : Config) (op : Operation) (p : Std.Rco Int64)
    (ks : MachineData cfg.bits) (nextPc : Int64) (post : MachineState cfg.bits → Prop) : Prop :=
  (Operation.interp cfg op p ks
    (fun s' => .done ⟨s', nextPc⟩)
    (fun a s' => .done ⟨s', a⟩)).All post

/-- Helper: running a 2-instruction Kraken sequence (used for `LI` = `LUI` + `ADDI` and
`addLargeImm`). -/
def kExecOp2 [Kraken.Labels] (cfg : Config) (op1 op2 : Operation) (p1 p2 : Std.Rco Int64)
    (ks : MachineData cfg.bits) (nextPc : Int64) (post : MachineState cfg.bits → Prop) : Prop :=
  (Operation.interp cfg op1 p1 ks
    (fun s1 => Operation.interp cfg op2 p2 s1
      (fun s2 => .done ⟨s2, nextPc⟩)
      (fun a s2 => .done ⟨s2, a⟩))
    (fun a s1 => .done ⟨s1, a⟩)).All post

/-- Helper: running a 3-instruction Kraken sequence (used for `SWAP`). -/
def kExecOp3 [Kraken.Labels] (cfg : Config) (op1 op2 op3 : Operation)
    (p1 p2 p3 : Std.Rco Int64) (ks : MachineData cfg.bits) (nextPc : Int64)
    (post : MachineState cfg.bits → Prop) : Prop :=
  (Operation.interp cfg op1 p1 ks
    (fun s1 => Operation.interp cfg op2 p2 s1
      (fun s2 => Operation.interp cfg op3 p3 s2
        (fun s3 => .done ⟨s3, nextPc⟩)
        (fun a s3 => .done ⟨s3, a⟩))
      (fun a s2 => .done ⟨s2, a⟩))
    (fun a s1 => .done ⟨s1, a⟩)).All post

private theorem imm32_interp [Kraken.Labels] (w : BitVec 32) (p : Std.Rco Int64) :
    ((ConstExpr.int64 (Int64.ofInt w.toInt)).interp! p).toBitVec.setWidth 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [ConstExpr.interp!, Int64.toBitVec_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h1 : (w.toInt % (2 : Int) ^ 64).toNat % 2 ^ 32 = ((w.toInt % (2 : Int) ^ 32)).toNat := by
    have hnn : 0 ≤ w.toInt % (2 : Int) ^ 64 := Int.emod_nonneg _ (by decide)
    have hmod : (w.toInt % (2 : Int) ^ 64) % (2 : Int) ^ 32 = w.toInt % (2 : Int) ^ 32 :=
      Int.emod_emod_of_dvd w.toInt ⟨(2 : Int) ^ 32, by decide⟩
    have h32 : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
    have hcast : (((w.toInt % (2 : Int) ^ 64).toNat % 2 ^ 32 : Nat) : Int) =
        (w.toInt % (2 : Int) ^ 64) % (2 : Int) ^ 32 := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, h32]
    have hnn32 : 0 ≤ w.toInt % (2 : Int) ^ 32 := Int.emod_nonneg _ (by decide)
    omega
  have h2 : (w.toInt % (2 : Int) ^ 32).toNat = w.toNat := by
    rw [BitVec.toInt_eq_msb_cond]
    have hlt := w.isLt
    have h32 : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
    rw [h32]
    split
    · have : ((w.toNat : Int) - (2 : Int) ^ 32) % (2 : Int) ^ 32 = (w.toNat : Int) := by
        have hsub : (w.toNat : Int) - (2 : Int) ^ 32 = (w.toNat : Int) + (2 : Int) ^ 32 * (-1) := by
          omega
        rw [hsub, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; simp
    · have : (w.toNat : Int) % (2 : Int) ^ 32 = (w.toNat : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; simp
  have h64 : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by decide
  rw [h64, h1, h2]

/-! ## 1. ALU Register-Register Instructions (RV32I) -/

private theorem evalOp_rType32 (core : Riscv32Core) (o : RiscvOp)
    (semi : BitVec 32 → BitVec 32 → BitVec 32) (valid : Bool) (jasName asmName : String)
    (isDoit : DoitT)
    (hdesc : riscvInstrDesc core o = rTypeInstr valid .u32 semi jasName asmName isDoit)
    (hval : valid = true) (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) :
    evalOp core o [.reg rd, .reg rs1, .reg rs2] js =
    .ok (memWriteReg .msbMerge rd .u32 (semi (js.asmReg rs1) (js.asmReg rs2)) js) := by
  simp [evalOp, execInstrOp, evalInstrOp, hdesc, rTypeInstr, hval, checkIArgsKinds,
    checkArgsKinds, checkArgKinds, checkArgKind, akRegRegReg, evalArgsIn, evalArgInV,
    checkOreg, evalAsmArg, liftSemi2, toWord, truncateWord, memWriteVals, memWriteVal,
    memWriteWord, Word.zeroExtend, bind, Except.bind, pure, Except.pure]

theorem equiv_ADD [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .ADD [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.ADD (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .ADD riscvAddSemi true "ADD" "add" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvAddSemi]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SUB [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SUB [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SUB (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .SUB riscvSubSemi true "SUB" "sub" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSubSemi]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SLT [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLT [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SLT (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .SLT riscvSltSemi true "SLT" "slt" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSltSemi,
    wlt_signed_iff_slt, krakenCfg, Config.bits, Xlen.bits]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SLTU [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLTU [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SLTU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .SLTU riscvSltuSemi true "SLTU" "sltu" .doit rfl rfl rd rs1 rs2 js,
    ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSltuSemi,
    wlt_unsigned_iff_ult, krakenCfg, Config.bits, Xlen.bits]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_AND [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .AND [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.AND (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .AND riscvAndSemi true "AND" "and" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvAndSemi]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_OR [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .OR [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.OR (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .OR riscvOrSemi true "OR" "or" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvOrSemi]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_XOR [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .XOR [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.XOR (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .XOR riscvXorSemi true "XOR" "xor" .doit rfl rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvXorSemi]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 2. ALU Register-Immediate Instructions (RV32I, 12-bit signed immediate) -/

private theorem evalOp_iType12 (core : Riscv32Core) (o : RiscvOp)
    (semi : BitVec 32 → BitVec 32 → BitVec 32) (jasName asmName : String) (isDoit : DoitT)
    (hdesc : riscvInstrDesc core o = iTypeInstr .bits12Signed .u32 semi jasName asmName isDoit)
    (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true) (js : AsmMem (Mem 32)) :
    evalOp core o [.reg rd, .reg rs1, .imm .u32 imm] js =
    .ok (memWriteReg .msbMerge rd .u32 (semi (js.asmReg rs1) imm) js) := by
  simp [evalOp, execInstrOp, evalInstrOp, hdesc, iTypeInstr, checkIArgsKinds, checkArgsKinds,
    checkArgKinds, checkArgKind, himm, evalArgsIn, evalArgInV, checkOreg, evalAsmArg,
    liftSemi2, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
    Word.signExtend, Word.zeroExtend, bind, Except.bind, pure, Except.pure]

theorem equiv_ADDI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .ADDI [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.ADDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .ADDI riscvAddSemi "ADDI" "addi" .doit rfl rd rs1 imm himm js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvAddSemi,
    krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SLTI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLTI [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.SLTI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .SLTI riscvSltSemi "SLTI" "slti" .doit rfl rd rs1 imm himm js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSltSemi,
    wlt_signed_iff_slt, krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SLTIU [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLTIU [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.SLTIU (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .SLTIU riscvSltuSemi "SLTIU" "sltiu" .doit rfl rd rs1 imm himm js,
    ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSltuSemi,
    wlt_unsigned_iff_ult, krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_ANDI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .ANDI [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.ANDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .ANDI riscvAndSemi "ANDI" "andi" .doit rfl rd rs1 imm himm js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvAndSemi,
    krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_ORI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .ORI [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.ORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .ORI riscvOrSemi "ORI" "ori" .doit rfl rd rs1 imm himm js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvOrSemi,
    krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_XORI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (imm : BitVec 32)
    (himm : riscvCheckCAimm .bits12Signed .u32 imm = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .XORI [.reg rd, .reg rs1, .imm .u32 imm] js = .ok js' ∧
      kExecOp (krakenCfg core)
        (.XORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_iType12 core .XORI riscvXorSemi "XORI" "xori" .doit rfl rd rs1 imm himm js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvXorSemi,
    krakenCfg, Config.bits, Xlen.bits, imm32_interp]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 3. Shift Instructions (Register & Immediate) -/

private theorem evalOp_rShift (core : Riscv32Core) (o : RiscvOp)
    (semi : BitVec 32 → BitVec 8 → BitVec 32) (jasName asmName : String)
    (hdesc : riscvInstrDesc core o = rTypeInstr true .u8 semi jasName asmName .doit)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) :
    evalOp core o [.reg rd, .reg rs1, .reg rs2] js =
    .ok (memWriteReg .msbMerge rd .u32
      (semi (js.asmReg rs1) (Word.zeroExtend .u8 (js.asmReg rs2))) js) := by
  have hcmp8 : WSize.cmp .u8 .u32 = .lt := rfl
  have hcmp32 : WSize.cmp .u32 .u32 = .eq := rfl
  simp only [evalOp, execInstrOp, evalInstrOp, hdesc, rTypeInstr, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, checkIArgsKinds, checkArgsKinds, checkArgKinds, checkArgKind,
    akRegRegReg, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_true, evalArgsIn, evalArgInV, ea, List.getElem?_cons_succ, List.getElem?_cons_zero,
    checkOreg, evalAsmArg, List.mapM_cons, List.mapM_nil, bne_self_eq_false, bind, Except.bind,
    pure, Except.pure, liftSemi2, toWord, truncateWord, hcmp8, hcmp32, zeroExtend_u32_of_u32,
    memWriteVals, memWriteVal, memWriteWord, List.foldlM_cons, List.foldlM_nil]

private theorem evalOp_iShift (core : Riscv32Core) (o : RiscvOp)
    (semi : BitVec 32 → BitVec 8 → BitVec 32) (jasName asmName : String)
    (hdesc : riscvInstrDesc core o = iTypeInstr .bits5Unsigned .u8 semi jasName asmName .doit)
    (rd rs1 : Register) (sh : BitVec 32) (hsh : riscvCheckCAimm .bits5Unsigned .u32 sh = true)
    (js : AsmMem (Mem 32)) :
    evalOp core o [.reg rd, .reg rs1, .imm .u32 sh] js =
    .ok (memWriteReg .msbMerge rd .u32
      (semi (js.asmReg rs1) (Word.zeroExtend .u8 sh)) js) := by
  have hse : Word.signExtend .u8 sh = Word.zeroExtend .u8 sh := by
    apply BitVec.eq_of_toNat_eq
    simp only [Word.signExtend, Word.zeroExtend, Word.wrepr, Word.wsigned, Word.wunsigned,
      WSize.bits, BitVec.toNat_ofInt]
    have hlt : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have hzu8 : Word.zeroExtend .u8 (Word.zeroExtend .u8 sh) = Word.zeroExtend .u8 sh := by
    apply BitVec.eq_of_toNat_eq
    simp [Word.zeroExtend, Word.wrepr]
    omega
  have hcmp8 : WSize.cmp .u8 .u8 = .eq := rfl
  have hcmp32 : WSize.cmp .u32 .u32 = .eq := rfl
  simp only [evalOp, execInstrOp, evalInstrOp, hdesc, iTypeInstr, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, checkIArgsKinds, checkArgsKinds, checkArgKinds, checkArgKind,
    hsh, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_true, evalArgsIn, evalArgInV, ea, List.getElem?_cons_succ, List.getElem?_cons_zero,
    checkOreg, evalAsmArg, List.mapM_cons, List.mapM_nil, bne_self_eq_false, bind, Except.bind,
    pure, Except.pure, liftSemi2, toWord, truncateWord, hcmp8, hcmp32, hse, hzu8,
    zeroExtend_u32_of_u32, memWriteVals, memWriteVal, memWriteWord, List.foldlM_cons,
    List.foldlM_nil]

theorem equiv_SLL [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLL [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SLL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rShift core .SLL riscvSllSemi "SLL" "sll" rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSllSemi_eq,
    krakenCfg, Config.bits, Xlen.bits]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SRL [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SRL [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SRL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rShift core .SRL riscvSrlSemi "SRL" "srl" rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSrlSemi_eq,
    krakenCfg, Config.bits, Xlen.bits]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SRA [Kraken.Labels] (core : Riscv32Core) (rd rs1 rs2 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SRA [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SRA (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rShift core .SRA riscvSraSemi "SRA" "sra" rfl rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSraSemi_eq,
    krakenCfg, Config.bits, Xlen.bits]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SLLI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (sh : BitVec 32)
    (hsh : riscvCheckCAimm .bits5Unsigned .u32 sh = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SLLI [.reg rd, .reg rs1, .imm .u32 sh] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SLLI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  have hlt : sh.toNat < 32 := by
    have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
    omega
  refine ⟨_, evalOp_iShift core .SLLI riscvSllSemi "SLLI" "slli" rfl rd rs1 sh hsh js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSllSemi_eq,
    krakenCfg, Config.bits, Xlen.bits, hlt, decide_true, Nat.mod_eq_of_lt hlt]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SRLI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (sh : BitVec 32)
    (hsh : riscvCheckCAimm .bits5Unsigned .u32 sh = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SRLI [.reg rd, .reg rs1, .imm .u32 sh] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SRLI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  have hlt : sh.toNat < 32 := by
    have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
    omega
  refine ⟨_, evalOp_iShift core .SRLI riscvSrlSemi "SRLI" "srli" rfl rd rs1 sh hsh js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSrlSemi_eq,
    krakenCfg, Config.bits, Xlen.bits, hlt, decide_true, Nat.mod_eq_of_lt hlt]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_SRAI [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register) (sh : BitVec 32)
    (hsh : riscvCheckCAimm .bits5Unsigned .u32 sh = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .SRAI [.reg rd, .reg rs1, .imm .u32 sh] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SRAI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  have hlt : sh.toNat < 32 := by
    have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
    omega
  refine ⟨_, evalOp_iShift core .SRAI riscvSraSemi "SRAI" "srai" rfl rd rs1 sh hsh js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvSraSemi_eq,
    krakenCfg, Config.bits, Xlen.bits, hlt, decide_true, Nat.mod_eq_of_lt hlt]
  rw [hrel.regs_eq rs1]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 4. Pseudo-Instructions (`MV`, `NOT`, `NEG`, `LI`) -/

theorem equiv_MV [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .MV [.reg rd, .reg rs1] js = .ok js' ∧
      kExecOp (krakenCfg core) (.ADDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 0))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨memWriteReg .msbMerge rd .u32 (js.asmReg rs1) js, ?_, ?_⟩
  · simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, unaryRegInstr, checkIArgsKinds,
      checkArgsKinds, checkArgKinds, checkArgKind, akRegReg, evalArgsIn, evalArgInV, checkOreg,
      evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
      Word.zeroExtend, bind, Except.bind, pure, Except.pure]
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.setReg, Kraken.Effects.All, ConstExpr.interp!,
      krakenCfg, Config.bits, Xlen.bits]
    rw [hrel.regs_eq rs1]
    have h0 : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := rfl
    rw [h0, BitVec.add_zero]
    exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_NOT [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .NOT [.reg rd, .reg rs1] js = .ok js' ∧
      kExecOp (krakenCfg core) (.XORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (-1)))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨memWriteReg .msbMerge rd .u32 (Word.wnot (js.asmReg rs1)) js, ?_, ?_⟩
  · simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, unaryRegInstr, checkIArgsKinds,
      checkArgsKinds, checkArgKinds, checkArgKind, akRegReg, evalArgsIn, evalArgInV, checkOreg,
      evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
      Word.zeroExtend, bind, Except.bind, pure, Except.pure]
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.setReg, Kraken.Effects.All, ConstExpr.interp!,
      krakenCfg, Config.bits, Xlen.bits, Word.wnot]
    rw [hrel.regs_eq rs1]
    have hm1 : ((-1 : Int64).toBitVec.setWidth 32) = BitVec.allOnes 32 := rfl
    rw [hm1]
    exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_NEG [Kraken.Labels] (core : Riscv32Core) (rd rs1 : Register)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js', evalOp core .NEG [.reg rd, .reg rs1] js = .ok js' ∧
      kExecOp (krakenCfg core) (.SUB (toKrakenReg rd) .x0 (toKrakenReg rs1))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨memWriteReg .msbMerge rd .u32 (-(js.asmReg rs1)) js, ?_, ?_⟩
  · simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, unaryRegInstr, checkIArgsKinds,
      checkArgsKinds, checkArgKinds, checkArgKind, akRegReg, evalArgsIn, evalArgInV, checkOreg,
      evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
      Word.zeroExtend, bind, Except.bind, pure, Except.pure]
  · dsimp only [kExecOp, Operation.interp]
    simp only [MachineData.setReg, Kraken.Effects.All,
      krakenCfg, Config.bits, Xlen.bits, RegFile.get_x0, BitVec.zero_sub]
    rw [hrel.regs_eq rs1]
    exact ⟨trivial, hrel.setReg rd _⟩

/-- `LI rd, imm` expands to `LUI rd, %hi(imm); ADDI rd, rd, %lo(imm)` for all 32-bit `imm`. -/
theorem equiv_LI [Kraken.Labels] (core : Riscv32Core) (rd : Register) (imm : BitVec 32)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p1 p2 : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    let e : ConstExpr := .int64 (Int64.ofInt imm.toInt)
    ∃ js', evalOp core .LI [.reg rd, .imm .u32 imm] js = .ok js' ∧
      kExecOp2 (krakenCfg core)
        (.LUI (toKrakenReg rd) (.hi20 e))
        (.ADDI (toKrakenReg rd) (toKrakenReg rd) (.lo12 e))
        p1 p2 ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  intro e
  refine ⟨memWriteReg .msbMerge rd .u32 imm js, ?_, ?_⟩
  · simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, checkIArgsKinds, checkArgsKinds,
      checkArgKinds, checkArgKind, akRegImm, caImmSz, evalArgsIn, evalArgInV, checkOreg,
      evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
      Word.signExtend, Word.zeroExtend, bind, Except.bind, pure, Except.pure]
  · dsimp only [kExecOp2, Operation.interp]
    simp only [MachineData.setReg, Kraken.Effects.All,
      krakenCfg, Config.bits, Xlen.bits, RegFile.get_set_same _ (toKrakenReg_ne_x0 rd),
      RegFile.set_set_same, BitVec.signExtend_eq]
    have hmat :
        ((ConstExpr.hi20 e).interp! p1).toBitVec.setWidth 32 <<< 12 +
        ((ConstExpr.lo12 e).interp! p2).toBitVec.setWidth 32 = imm := by
      simp only [ConstExpr.interp!, e]
      have hv : (Int64.ofInt imm.toInt).toBitVec.setWidth 32 = imm := imm32_interp imm p1
      have hv2 : (Int64.ofInt imm.toInt).toBitVec.extractLsb' 0 12 = imm.extractLsb' 0 12 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have := congrArg (fun x => x.getLsbD i) hv
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb'] at this ⊢
        have hi32 : i < 32 := by omega
        simpa [hi, hi32] using this
      rw [hv, hv2]
      have hlo : (((imm.extractLsb' 0 12).signExtend 64).setWidth 32) =
          (imm.extractLsb' 0 12).signExtend 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
          decide_true, Bool.true_and]
      have hhi : (Int64.ofNat (((imm + 0x800#32) >>> 12).setWidth 20).toNat).toBitVec.setWidth 32 =
          (((imm + 0x800#32) >>> 12).setWidth 20).zeroExtend 32 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      rw [Int64.toBitVec_ofBitVec, hlo, hhi]
      apply BitVec.eq_of_toNat_eq
      have himmLt : imm.toNat < 2 ^ 32 := imm.isLt
      have hhiNat : ((((imm + 0x800#32) >>> 12).setWidth 20).zeroExtend 32 <<< 12).toNat =
          (((imm.toNat + 2048) % 2 ^ 32) / 4096 * 4096) % 2 ^ 32 := by
        simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth,
          BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow]
        have hlt20 : (imm.toNat + 2048 % 2 ^ 32) % 2 ^ 32 / 2 ^ 12 < 2 ^ 20 := by omega
        rw [Nat.mod_eq_of_lt hlt20]
        have hlt32 : (imm.toNat + 2048 % 2 ^ 32) % 2 ^ 32 / 2 ^ 12 < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hlt32]
      have hloNat : ((imm.extractLsb' 0 12).signExtend 32).toNat =
          if imm.toNat % 4096 < 2048 then imm.toNat % 4096
          else 2 ^ 32 - 4096 + imm.toNat % 4096 := by
        have hmsb : (imm.extractLsb' 0 12).msb = decide (2048 ≤ imm.toNat % 4096) := by
          rw [BitVec.msb_eq_toNat]
          simp [BitVec.extractLsb'_toNat]
        have hval : (imm.extractLsb' 0 12).toNat = imm.toNat % 4096 := by
          simp [BitVec.extractLsb'_toNat]
        rw [BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_msb_cond, hmsb, hval]
        by_cases hlt : imm.toNat % 4096 < 2048
        · have hdec : decide (2048 ≤ imm.toNat % 4096) = false := by
            simp [show ¬ (2048 ≤ imm.toNat % 4096) by omega]
          simp only [hlt, ↓reduceIte, hdec, Bool.false_eq_true]
          omega
        · have hdec : decide (2048 ≤ imm.toNat % 4096) = true := by
            simp [show 2048 ≤ imm.toNat % 4096 by omega]
          simp only [hlt, ↓reduceIte, hdec]
          have hsub : (((imm.toNat % 4096 : Nat) : Int) - ((2 ^ 12 : Nat) : Int)) %
              ((2 ^ 32 : Nat) : Int) =
              ((2 ^ 32 - 4096 + imm.toNat % 4096 : Nat) : Int) := by omega
          rw [hsub, Int.toNat_natCast]
      rw [BitVec.toNat_add, hhiNat, hloNat]
      split <;> omega
    rw [hmat]
    exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 5. M-Extension (`MUL`, `MULH`, `MULHU`, `MULHSU`, `DIV`, `DIVU`, `REM`, `REMU`) -/

theorem equiv_MUL [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .MUL [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.MUL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .MUL riscvMulSemi core.hasM "MUL" "mul" .doit rfl hm rd rs1 rs2 js,
    ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvMulSemi,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_MULH [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .MULH [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.MULH (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .MULH riscvMulhSemi core.hasM "MULH" "mulh" .doit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvMulhSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_MULHU [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .MULHU [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.MULHU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .MULHU riscvMulhuSemi core.hasM "MULHU" "mulhu" .doit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvMulhuSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_MULHSU [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .MULHSU [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.MULHSU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .MULHSU riscvMulhsuSemi core.hasM "MULHSU" "mulhsu" .doit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvMulhsuSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_DIV [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .DIV [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.DIV (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .DIV riscvDivSemi core.hasM "DIV" "div" .notDoit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvDivSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_DIVU [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .DIVU [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.DIVU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .DIVU riscvDivuSemi core.hasM "DIVU" "divu" .notDoit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvDivuSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_REM [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js', evalOp core .REM [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.REM (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .REM riscvRemSemi core.hasM "REM" "rem" .notDoit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, riscvRemSemi_eq,
    krakenCfg, hm]
  rw [hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

/-- `REMU` is equivalent when the divisor register is non-zero.
When `rs2 = 0` and `rs1 ≠ 0`, Jasmin yields `0` whereas Kraken/RISC-V yields `rs1`
(see `riscvRemuSemi_div_zero_discrepancy`). -/
theorem equiv_REMU_of_ne_zero [Kraken.Labels] (core : Riscv32Core) (hm : core.hasM = true)
    (rd rs1 rs2 : Register) (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) (hnz : js.asmReg rs2 ≠ 0#32) :
    ∃ js', evalOp core .REMU [.reg rd, .reg rs1, .reg rs2] js = .ok js' ∧
      kExecOp (krakenCfg core) (.REMU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
        p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  refine ⟨_, evalOp_rType32 core .REMU riscvRemuSemi core.hasM "REMU" "remu" .notDoit rfl hm
    rd rs1 rs2 js, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, krakenCfg, hm]
  rw [riscvRemuSemi_eq_of_ne_zero _ _ hnz, hrel.regs_eq rs1, hrel.regs_eq rs2]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 6. Loads & Stores (`LB`, `LH`, `LW`, `LBU`, `LHU`, `SB`, `SH`, `SW`) -/

def mkLdstAddr (base : Register) (disp : BitVec 32) : Address :=
  .reg { disp := disp, base := some base, scale := 0, offset := none }

def mkKrakenMemExpr (base : Register) (disp : BitVec 32) : MemExpr :=
  { base := toKrakenReg base, offset := .int64 (Int64.ofInt disp.toInt) }

private theorem decodeAddr_mkLdstAddr [Kraken.Labels]
    {js : AsmMem (Mem 32)} {ks : MachineData 32} (hrel : StateRel js ks)
    (base : Register) (disp : BitVec 32) (p : Std.Rco Int64) :
    decodeAddr js (mkLdstAddr base disp) = (mkKrakenMemExpr base disp).eval ks.regs p := by
  simp only [decodeAddr, decodeRegAddr, mkLdstAddr, mkKrakenMemExpr, MemExpr.eval,
    imm32_interp, hrel.regs_eq base, BitVec.mul_zero, BitVec.add_zero]
  exact BitVec.add_comm disp _

private theorem checkLdst_mkLdstAddr (base : Register) (disp : BitVec 32)
    (hdisp : decide (-2048 ≤ disp.toInt ∧ disp.toInt ≤ 2047) = true) :
    riscvCheckCAmem .ldst (mkLdstAddr base disp) = true := by
  simp [riscvCheckCAmem, mkLdstAddr, isLdstRegAddress, hdisp]

/-- Exact equivalence for all 5 valid Jasmin loads (`LB`, `LH`, `LW`, `LBU`, `LHU`) on naturally
aligned addresses (`isAlign addr ws = true`). On unaligned addresses, Jasmin succeeds (`Eu 1`)
while Kraken traps with `.gp_unaligned` (see `unaligned_load_discrepancy`). -/
theorem equiv_LOAD [Kraken.Labels] (core : Riscv32Core) (sg : Signedness) (ws : WSize)
    (hvalid : (match sg with | .signed => ws.le .u32 | .unsigned => ws.le .u16) = true)
    (rd base : Register) (disp : BitVec 32)
    (hdisp : decide (-2048 ≤ disp.toInt ∧ disp.toInt ≤ 2047) = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks)
    (halign : isAlign ((mkKrakenMemExpr base disp).eval ks.regs p) ws = true) :
    let addr := (mkKrakenMemExpr base disp).eval ks.regs p
    let kop : Operation :=
      match sg, ws with
      | .signed, .u8 => .LB (toKrakenReg rd) (mkKrakenMemExpr base disp)
      | .signed, .u16 => .LH (toKrakenReg rd) (mkKrakenMemExpr base disp)
      | .signed, .u32 => .LW (toKrakenReg rd) (mkKrakenMemExpr base disp)
      | .unsigned, .u8 => .LBU (toKrakenReg rd) (mkKrakenMemExpr base disp)
      | .unsigned, .u16 => .LHU (toKrakenReg rd) (mkKrakenMemExpr base disp)
      | _, _ => .LB (toKrakenReg rd) (mkKrakenMemExpr base disp)
    (∃ js', evalOp core (.LOAD sg ws) [.reg rd, .addr (mkLdstAddr base disp)] js = .ok js' ∧
      kExecOp (krakenCfg core) kop p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data)) ∨
    (Mem.loadInt ks.dmem addr ws.bytes = none ∧
      evalOp core (.LOAD sg ws) [.reg rd, .addr (mkLdstAddr base disp)] js =
        .error .errAddrInvalid) := by
  intro addr kop
  have hchk := checkLdst_mkLdstAddr base disp hdisp
  have haddr := decodeAddr_mkLdstAddr hrel base disp p
  have hread : CoreMem.read js.asmMem .unaligned (decodeAddr js (mkLdstAddr base disp)) ws =
      match Mem.loadInt ks.dmem addr ws.bytes with
      | some i => .ok (BitVec.ofInt ws.bits i)
      | none => .error .errAddrInvalid := by
    rw [hrel.mem_eq, haddr, coreMem_read_unaligned_eq_loadInt]
    rfl
  cases hload : Mem.loadInt ks.dmem addr ws.bytes with
  | none =>
    right
    refine ⟨rfl, ?_⟩
    rw [hload] at hread
    dsimp only at hread
    have hval : (riscvInstrDesc core (.LOAD sg ws)).idValid = true := hvalid
    unfold evalOp execInstrOp evalInstrOp
    rw [hval]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc, checkIArgsKinds,
      checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk, List.length_cons,
      List.length_nil, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, evalArgsIn,
      evalArgInV, eu, List.getElem?_cons_succ, List.getElem?_cons_zero, checkOreg, evalAsmArg,
      hread, List.mapM_cons, bne_self_eq_false, bind, Except.bind]
  | some i =>
    left
    rw [hload] at hread
    dsimp only at hread
    have hjeval : evalOp core (.LOAD sg ws) [.reg rd, .addr (mkLdstAddr base disp)] js =
        .ok (memWriteReg .msbMerge rd .u32
          (riscvExtendSemi sg .u32 ws (BitVec.ofInt ws.bits i)) js) := by
      have hzu : Word.zeroExtend ws (BitVec.ofInt ws.bits i) = BitVec.ofInt ws.bits i := by
        apply BitVec.eq_of_toNat_eq
        simp only [Word.zeroExtend, Word.wrepr, Word.wunsigned, BitVec.toNat_ofInt]
        rw [← Int.natCast_emod, Int.toNat_natCast]
        exact Nat.mod_eq_of_lt (BitVec.ofInt ws.bits i).isLt
      have hcmp : WSize.cmp ws ws = .eq := by cases ws <;> rfl
      have hcmp32 : WSize.cmp .u32 .u32 = .eq := rfl
      have hval : (riscvInstrDesc core (.LOAD sg ws)).idValid = true := hvalid
      unfold evalOp execInstrOp evalInstrOp
      rw [hval]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc, checkIArgsKinds,
        checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk, List.length_cons,
        List.length_nil, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
        List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, evalArgsIn,
        evalArgInV, eu, ea, List.getElem?_cons_succ, List.getElem?_cons_zero, checkOreg,
        evalAsmArg, hread, List.mapM_cons, List.mapM_nil, bne_self_eq_false, Bool.or_self, bind,
        Except.bind, pure, Except.pure, liftSemi1, toWord, truncateWord, hcmp, hcmp32, hzu,
        memWriteVals, memWriteVal, memWriteWord, List.foldlM_cons, List.foldlM_nil,
        zeroExtend_u32_of_u32]
    refine ⟨_, hjeval, ?_⟩
    cases sg with
    | signed =>
      cases ws with
      | u8 =>
        dsimp only [kop, kExecOp, Operation.interp]
        simp only [MachineData.load, MachineData.setReg,
          Kraken.Effects.All_require_read_access, krakenCfg, Config.bits, Xlen.bits,
          isAligned_W8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
          MemWidth.bits, riscvExtendSemi, signExtend_u32_of_u8]
        rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hload]
        exact ⟨rfl, hrel.setReg rd _⟩
      | u16 =>
        have ha16 : isAligned .W16 addr = true := by
          rw [← isAlign_iff_isAligned_u16]; exact halign
        dsimp only [kop, kExecOp, Operation.interp]
        simp only [MachineData.load, MachineData.setReg,
          Kraken.Effects.All_require_read_access, krakenCfg, Config.bits, Xlen.bits,
          show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, ha16,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
          MemWidth.bits, riscvExtendSemi, signExtend_u32_of_u16, hload]
        exact ⟨rfl, hrel.setReg rd _⟩
      | u32 =>
        have ha32 : isAligned .W32 addr = true := by
          rw [← isAlign_iff_isAligned_u32]; exact halign
        dsimp only [kop, kExecOp, Operation.interp]
        simp only [MachineData.load, MachineData.setReg,
          Kraken.Effects.All_require_read_access, krakenCfg, Config.bits, Xlen.bits,
          show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, ha32,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
          MemWidth.bits, riscvExtendSemi, signExtend_u32_of_u32, BitVec.signExtend_eq, hload]
        exact ⟨rfl, hrel.setReg rd _⟩
      | u64 | u128 | u256 => cases hvalid
    | unsigned =>
      cases ws with
      | u8 =>
        dsimp only [kop, kExecOp, Operation.interp]
        simp only [MachineData.load, MachineData.setReg,
          Kraken.Effects.All_require_read_access, krakenCfg, Config.bits, Xlen.bits,
          isAligned_W8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
          MemWidth.bits, riscvExtendSemi, zeroExtend_u32_of_u8]
        rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hload]
        exact ⟨rfl, hrel.setReg rd _⟩
      | u16 =>
        have ha16 : isAligned .W16 addr = true := by
          rw [← isAlign_iff_isAligned_u16]; exact halign
        dsimp only [kop, kExecOp, Operation.interp]
        simp only [MachineData.load, MachineData.setReg,
          Kraken.Effects.All_require_read_access, krakenCfg, Config.bits, Xlen.bits,
          show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, ha16,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
          MemWidth.bits, riscvExtendSemi, zeroExtend_u32_of_u16, hload]
        exact ⟨rfl, hrel.setReg rd _⟩
      | u32 | u64 | u128 | u256 => cases hvalid

/-- Exact equivalence for all 3 valid Jasmin stores (`SB`, `SH`, `SW`) on naturally aligned
addresses (`isAlign addr ws = true`). -/
theorem equiv_STORE [Kraken.Labels] (core : Riscv32Core) (ws : WSize)
    (hvalid : ws.le .u32 = true) (rs2 base : Register) (disp : BitVec 32)
    (hdisp : decide (-2048 ≤ disp.toInt ∧ disp.toInt ≤ 2047) = true)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks)
    (halign : isAlign ((mkKrakenMemExpr base disp).eval ks.regs p) ws = true) :
    let addr := (mkKrakenMemExpr base disp).eval ks.regs p
    let kop : Operation :=
      match ws with
      | .u8 => .SB (toKrakenReg rs2) (mkKrakenMemExpr base disp)
      | .u16 => .SH (toKrakenReg rs2) (mkKrakenMemExpr base disp)
      | .u32 => .SW (toKrakenReg rs2) (mkKrakenMemExpr base disp)
      | _ => .SB (toKrakenReg rs2) (mkKrakenMemExpr base disp)
    (∃ js', evalOp core (.STORE ws) [.reg rs2, .addr (mkLdstAddr base disp)] js = .ok js' ∧
      kExecOp (krakenCfg core) kop p ks npc (fun st => st.pc = npc ∧ StateRel js' st.data)) ∨
    (Mem.loadInt ks.dmem addr ws.bytes = none ∧
      evalOp core (.STORE ws) [.reg rs2, .addr (mkLdstAddr base disp)] js =
        .error .errAddrInvalid) := by
  intro addr kop
  have hchk := checkLdst_mkLdstAddr base disp hdisp
  have haddr := decodeAddr_mkLdstAddr hrel base disp p
  cases ws with
  | u8 =>
    have htr : Word.zeroExtend .u8 (js.asmReg rs2) =
        (ks.regs.get (toKrakenReg rs2)).setWidth 8 := by
      rw [hrel.regs_eq rs2, zeroExtend_u8_of_u32]
    have hwrite := coreMem_write_unaligned_u8 ks.dmem addr
      ((ks.regs.get (toKrakenReg rs2)).setWidth 8)
    have hzu8 : Word.zeroExtend .u8 ((ks.regs.get (toKrakenReg rs2)).setWidth 8) =
        (ks.regs.get (toKrakenReg rs2)).setWidth 8 := by
      apply BitVec.eq_of_toNat_eq; simp [Word.zeroExtend, Word.wrepr]; omega
    have hcmp832 : WSize.cmp .u8 .u32 = .lt := rfl
    have hcmp88 : WSize.cmp .u8 .u8 = .eq := rfl
    have hval8 : (riscvInstrDesc core (.STORE .u8)).idValid = true := rfl
    let mem8 := Mem.storeInt ks.dmem addr 1
      ((ks.regs.get (toKrakenReg rs2)).setWidth 8).toInt
    have hst : evalOp core (.STORE .u8) [.reg rs2, .addr (mkLdstAddr base disp)] js =
        match Mem.loadInt ks.dmem addr 1 with
        | some _ => .ok { js with asmMem := mem8 }
        | none => .error .errAddrInvalid := by
      unfold evalOp execInstrOp evalInstrOp
      rw [hval8]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc,
        checkIArgsKinds, checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk,
        List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_true, evalArgsIn, evalArgInV, ea, eu,
        List.getElem?_cons_zero, List.getElem?_cons_succ, checkOreg, evalAsmArg,
        List.mapM_cons, List.mapM_nil, bne_self_eq_false, Bool.or_self, bind, Except.bind,
        pure, Except.pure, liftSemi1, toWord, truncateWord, hcmp832, hcmp88, htr, riscvExtendSemi,
        hzu8, memWriteVals, memWriteVal, memWriteWord, memWriteMem, List.foldlM_cons,
        List.foldlM_nil, hrel.mem_eq, haddr]
      rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hwrite]
      cases Mem.loadInt ks.dmem addr 1 <;> rfl
    cases hload : Mem.loadInt ks.dmem addr 1 with
    | none =>
      right
      exact ⟨rfl, by rw [hst, hload]⟩
    | some _ =>
      left
      refine ⟨_, by rw [hst, hload], ?_⟩
      dsimp only [kop, kExecOp, Operation.interp]
      simp only [MachineData.store,
        Kraken.Effects.All_require_write_access, krakenCfg, Config.bits, Xlen.bits,
        isAligned_W8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes]
      rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hload]
      exact ⟨rfl, ⟨hrel.regs_eq, rfl⟩⟩
  | u16 =>
    have htr : Word.zeroExtend .u16 (js.asmReg rs2) =
        (ks.regs.get (toKrakenReg rs2)).setWidth 16 := by
      rw [hrel.regs_eq rs2, zeroExtend_u16_of_u32]
    have hwrite := coreMem_write_unaligned_u16 ks.dmem addr
      ((ks.regs.get (toKrakenReg rs2)).setWidth 16)
    have hzu16 : Word.zeroExtend .u16 ((ks.regs.get (toKrakenReg rs2)).setWidth 16) =
        (ks.regs.get (toKrakenReg rs2)).setWidth 16 := by
      apply BitVec.eq_of_toNat_eq; simp [Word.zeroExtend, Word.wrepr]; omega
    have hcmp1632 : WSize.cmp .u16 .u32 = .lt := rfl
    have hcmp1616 : WSize.cmp .u16 .u16 = .eq := rfl
    have hval16 : (riscvInstrDesc core (.STORE .u16)).idValid = true := rfl
    let mem16 := Mem.storeInt ks.dmem addr 2
      ((ks.regs.get (toKrakenReg rs2)).setWidth 16).toInt
    have hst : evalOp core (.STORE .u16) [.reg rs2, .addr (mkLdstAddr base disp)] js =
        match Mem.loadInt ks.dmem addr 2 with
        | some _ => .ok { js with asmMem := mem16 }
        | none => .error .errAddrInvalid := by
      unfold evalOp execInstrOp evalInstrOp
      rw [hval16]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc,
        checkIArgsKinds, checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk,
        List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_true, evalArgsIn, evalArgInV, ea, eu,
        List.getElem?_cons_zero, List.getElem?_cons_succ, checkOreg, evalAsmArg,
        List.mapM_cons, List.mapM_nil, bne_self_eq_false, Bool.or_self, bind, Except.bind,
        pure, Except.pure, liftSemi1, toWord, truncateWord, hcmp1632, hcmp1616, htr,
        riscvExtendSemi, hzu16, memWriteVals, memWriteVal, memWriteWord, memWriteMem,
        List.foldlM_cons, List.foldlM_nil, hrel.mem_eq, haddr]
      rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hwrite]
      cases Mem.loadInt ks.dmem addr 2 <;> rfl
    cases hload : Mem.loadInt ks.dmem addr 2 with
    | none =>
      right
      exact ⟨rfl, by rw [hst, hload]⟩
    | some _ =>
      left
      refine ⟨_, by rw [hst, hload], ?_⟩
      have ha16 : isAligned .W16 addr = true := by
        rw [← isAlign_iff_isAligned_u16]; exact halign
      dsimp only [kop, kExecOp, Operation.interp]
      simp only [MachineData.store,
        Kraken.Effects.All_require_write_access, krakenCfg, Config.bits, Xlen.bits,
        show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, ha16,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hload]
      exact ⟨rfl, ⟨hrel.regs_eq, rfl⟩⟩
  | u32 =>
    have htr : Word.zeroExtend .u32 (js.asmReg rs2) =
        (ks.regs.get (toKrakenReg rs2)).setWidth 32 := by
      rw [hrel.regs_eq rs2, zeroExtend_u32_of_u32, BitVec.setWidth_eq]
    have hwrite := coreMem_write_unaligned_u32 ks.dmem addr
      ((ks.regs.get (toKrakenReg rs2)).setWidth 32)
    have hcmp32 : WSize.cmp .u32 .u32 = .eq := rfl
    have hval32 : (riscvInstrDesc core (.STORE .u32)).idValid = true := rfl
    let mem32 := Mem.storeInt ks.dmem addr 4
      ((ks.regs.get (toKrakenReg rs2)).setWidth 32).toInt
    have hst : evalOp core (.STORE .u32) [.reg rs2, .addr (mkLdstAddr base disp)] js =
        match Mem.loadInt ks.dmem addr 4 with
        | some _ => .ok { js with asmMem := mem32 }
        | none => .error .errAddrInvalid := by
      unfold evalOp execInstrOp evalInstrOp
      rw [hval32]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc,
        checkIArgsKinds, checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk,
        List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_true, evalArgsIn, evalArgInV, ea, eu,
        List.getElem?_cons_zero, List.getElem?_cons_succ, checkOreg, evalAsmArg,
        List.mapM_cons, List.mapM_nil, bne_self_eq_false, Bool.or_self, bind, Except.bind,
        pure, Except.pure, liftSemi1, toWord, truncateWord, hcmp32, htr, riscvExtendSemi,
        zeroExtend_u32_of_u32, memWriteVals, memWriteVal, memWriteWord, memWriteMem,
        List.foldlM_cons, List.foldlM_nil, hrel.mem_eq, haddr]
      rw [show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, hwrite]
      cases Mem.loadInt ks.dmem addr 4 <;> rfl
    cases hload : Mem.loadInt ks.dmem addr 4 with
    | none =>
      right
      exact ⟨rfl, by rw [hst, hload]⟩
    | some _ =>
      left
      refine ⟨_, by rw [hst, hload], ?_⟩
      have ha32 : isAligned .W32 addr = true := by
        rw [← isAlign_iff_isAligned_u32]; exact halign
      dsimp only [kop, kExecOp, Operation.interp]
      simp only [MachineData.store,
        Kraken.Effects.All_require_write_access, krakenCfg, Config.bits, Xlen.bits,
        show (mkKrakenMemExpr base disp).eval ks.regs p = addr from rfl, ha32,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hload]
      exact ⟨rfl, ⟨hrel.regs_eq, rfl⟩⟩
  | u64 | u128 | u256 => cases hvalid

/-! ## 7. Conditional Branches (`Jcc` ↔ `BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`) -/

def condToKrakenBranch (ct : Condt) (target : ConstExpr) : Operation :=
  let r1 := toKrakenOptReg ct.condFst
  let r2 := toKrakenOptReg ct.condSnd
  match ct.condKind with
  | .eq => .BEQ r1 r2 target
  | .ne => .BNE r1 r2 target
  | .lt .signed => .BLT r1 r2 target
  | .lt .unsigned => .BLTU r1 r2 target
  | .ge .signed => .BGE r1 r2 target
  | .ge .unsigned => .BGEU r1 r2 target

theorem equiv_cond [Kraken.Labels] (core : Riscv32Core) (ct : Condt) (target : ConstExpr)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ b, riscvEvalCond js.asmReg ct = .ok b ∧
      kExecOp (krakenCfg core) (condToKrakenBranch ct target) p ks npc
        (fun st => st.pc = (if b then target.evalBranchTarget p else npc) ∧
          StateRel js st.data ∧ st.data = ks) := by
  refine ⟨semCondKind ct.condKind (semCondArg js.asmReg ct.condFst)
      (semCondArg js.asmReg ct.condSnd), rfl, ?_⟩
  have h1 := hrel.optReg_eq ct.condFst
  have h2 := hrel.optReg_eq ct.condSnd
  cases hk : ct.condKind with
  | eq =>
    dsimp only [condToKrakenBranch, kExecOp]; rw [hk]; dsimp only [Operation.interp]
    simp only [semCondKind, h1, h2]
    split <;> simp [Kraken.Effects.All, hrel]
  | ne =>
    dsimp only [condToKrakenBranch, kExecOp]; rw [hk]; dsimp only [Operation.interp]
    simp only [semCondKind, h1, h2]
    split <;> simp [Kraken.Effects.All, hrel]
  | lt sg =>
    cases sg <;>
    · dsimp only [condToKrakenBranch, kExecOp]; rw [hk]; dsimp only [Operation.interp]
      simp only [semCondKind, h1, h2,
        wlt_signed_iff_slt, wlt_unsigned_iff_ult]
      split <;> simp [Kraken.Effects.All, hrel]
  | ge sg =>
    cases sg with
    | signed =>
      have hge : Word.wle .signed (ks.regs.get (toKrakenOptReg ct.condSnd))
          (ks.regs.get (toKrakenOptReg ct.condFst)) =
          !(ks.regs.get (toKrakenOptReg ct.condFst)).slt
            (ks.regs.get (toKrakenOptReg ct.condSnd)) := by
        simp only [wle_signed_iff_sle, BitVec.sle, BitVec.slt]
        by_cases h : (ks.regs.get (toKrakenOptReg ct.condFst)).toInt <
            (ks.regs.get (toKrakenOptReg ct.condSnd)).toInt
        · have h' : ¬ ((ks.regs.get (toKrakenOptReg ct.condSnd)).toInt ≤
              (ks.regs.get (toKrakenOptReg ct.condFst)).toInt) := by omega
          simp [h, h']
        · have h' : (ks.regs.get (toKrakenOptReg ct.condSnd)).toInt ≤
              (ks.regs.get (toKrakenOptReg ct.condFst)).toInt := by omega
          simp [h, h']
      dsimp only [condToKrakenBranch, kExecOp]; rw [hk]; dsimp only [Operation.interp]
      simp only [semCondKind, h1, h2, hge]
      split <;> simp [Kraken.Effects.All, hrel]
    | unsigned =>
      have hge : Word.wle .unsigned (ks.regs.get (toKrakenOptReg ct.condSnd))
          (ks.regs.get (toKrakenOptReg ct.condFst)) =
          !(ks.regs.get (toKrakenOptReg ct.condFst)).ult
            (ks.regs.get (toKrakenOptReg ct.condSnd)) := by
        simp only [wle_unsigned_iff_ule, BitVec.ule, BitVec.ult]
        by_cases h : (ks.regs.get (toKrakenOptReg ct.condFst)).toNat <
            (ks.regs.get (toKrakenOptReg ct.condSnd)).toNat
        · have h' : ¬ ((ks.regs.get (toKrakenOptReg ct.condSnd)).toNat ≤
              (ks.regs.get (toKrakenOptReg ct.condFst)).toNat) := by omega
          simp [h, h']
        · have h' : (ks.regs.get (toKrakenOptReg ct.condSnd)).toNat ≤
              (ks.regs.get (toKrakenOptReg ct.condFst)).toNat := by omega
          simp [h, h']
      dsimp only [condToKrakenBranch, kExecOp]; rw [hk]; dsimp only [Operation.interp]
      simp only [semCondKind, h1, h2, hge]
      split <;> simp [Kraken.Effects.All, hrel]

/-! ## 8. Extra Ops (`SWAP` from `riscv_extra.v`) -/

/-- The 3-XOR `SWAP` expansion in `riscv_extra.v` swaps `z` and `w` into `(x, y)` (when
`x ≠ w` and `y ≠ x`) identically in Jasmin and Kraken. -/
theorem equiv_extra_SWAP [Kraken.Labels] (core : Riscv32Core) (x y z w : Register)
    (hxw : x ≠ w) (hyx : y ≠ x)
    (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (p1 p2 p3 : Std.Rco Int64) (npc : Int64) (hrel : StateRel js ks) :
    ∃ js',
      (assembleExtraSwap x y z w).foldlM (fun st (op, args) => evalOp core op args st) js =
        .ok js' ∧
      js'.asmReg x = js.asmReg w ∧
      js'.asmReg y = js.asmReg z ∧
      kExecOp3 (krakenCfg core)
        (.XOR (toKrakenReg x) (toKrakenReg z) (toKrakenReg w))
        (.XOR (toKrakenReg y) (toKrakenReg x) (toKrakenReg w))
        (.XOR (toKrakenReg x) (toKrakenReg x) (toKrakenReg y))
        p1 p2 p3 ks npc (fun st => st.pc = npc ∧ StateRel js' st.data) := by
  have h1 := evalOp_rType32 core .XOR riscvXorSemi true "XOR" "xor" .doit rfl rfl x z w js
  let js1 := memWriteReg .msbMerge x .u32 (js.asmReg z ^^^ js.asmReg w) js
  have h2 := evalOp_rType32 core .XOR riscvXorSemi true "XOR" "xor" .doit rfl rfl y x w js1
  let js2 := memWriteReg .msbMerge y .u32 (js1.asmReg x ^^^ js1.asmReg w) js1
  have h3 := evalOp_rType32 core .XOR riscvXorSemi true "XOR" "xor" .doit rfl rfl x x y js2
  let js3 := memWriteReg .msbMerge x .u32 (js2.asmReg x ^^^ js2.asmReg y) js2
  have hxw' : w ≠ x := hxw.symm
  have hj1x : js1.asmReg x = js.asmReg z ^^^ js.asmReg w := by
    simp [js1, memWriteReg, RegMap.get_set_same]
  have hj1w : js1.asmReg w = js.asmReg w := by
    simp [js1, memWriteReg, RegMap.get_set_ne _ hxw']
  have hj2x : js2.asmReg x = js.asmReg z ^^^ js.asmReg w := by
    simp [js2, memWriteReg, RegMap.get_set_ne _ hyx.symm, hj1x]
  have hj2y : js2.asmReg y = js.asmReg z := by
    have hxz : (js.asmReg z ^^^ js.asmReg w) ^^^ js.asmReg w = js.asmReg z := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp [js2, memWriteReg, RegMap.get_set_same, hj1x, hj1w, hxz]
  have hj3x : js3.asmReg x = js.asmReg w := by
    have hxw2 : (js.asmReg z ^^^ js.asmReg w) ^^^ js.asmReg z = js.asmReg w := by
      rw [BitVec.xor_comm (js.asmReg z) (js.asmReg w), BitVec.xor_assoc, BitVec.xor_self,
        BitVec.xor_zero]
    simp [js3, memWriteReg, RegMap.get_set_same, hj2x, hj2y, hxw2]
  have hj3y : js3.asmReg y = js.asmReg z := by
    simp [js3, memWriteReg, RegMap.get_set_ne _ hyx, hj2y]
  refine ⟨js3, ?_, hj3x, hj3y, ?_⟩
  · simp [assembleExtraSwap, List.foldlM_cons, List.foldlM_nil, h1, h2, h3, js1, js2, js3,
      riscvXorSemi, bind, Except.bind, pure, Except.pure]
  · dsimp only [kExecOp3, Operation.interp]
    simp only [MachineData.setReg, Kraken.Effects.All]
    let regs1 := ks.regs.set (toKrakenReg x)
      (ks.regs.get (toKrakenReg z) ^^^ ks.regs.get (toKrakenReg w))
    let ks1 : MachineData 32 := { ks with regs := regs1 }
    have hrel1 : StateRel js1 ks1 := by
      dsimp only [ks1, regs1]
      rw [← hrel.regs_eq z, ← hrel.regs_eq w]
      exact hrel.setReg x _
    let regs2 := ks1.regs.set (toKrakenReg y)
      (ks1.regs.get (toKrakenReg x) ^^^ ks1.regs.get (toKrakenReg w))
    let ks2 : MachineData 32 := { ks1 with regs := regs2 }
    have hrel2 : StateRel js2 ks2 := by
      dsimp only [ks2, regs2]
      rw [← hrel1.regs_eq x, ← hrel1.regs_eq w]
      exact hrel1.setReg y _
    have hx2 := hrel2.regs_eq x
    have hy2 := hrel2.regs_eq y
    refine ⟨trivial, ?_⟩
    let regs3 := ks2.regs.set (toKrakenReg x)
      (ks2.regs.get (toKrakenReg x) ^^^ ks2.regs.get (toKrakenReg y))
    change StateRel js3 { ks2 with regs := regs3 }
    dsimp only [regs3]
    rw [← hx2, ← hy2]
    exact hrel2.setReg x _

/-- `Oriscv_add_large_imm` expansion (`riscv_extra.v:137-147`) under the upstream conflict guard
`x ≠ y`: computes `R[x] := R[y] + imm` identically in Jasmin and Kraken. -/
theorem equiv_extra_addLargeImm [Kraken.Labels] (core : Riscv32Core) (x y : Register)
    (hxy : x ≠ y) (imm : BitVec 32)
    (js : AsmMem (Mem 32)) (ks : MachineData 32) (p1 p2 p3 : Std.Rco Int64) (npc : Int64)
    (hrel : StateRel js ks) :
    ∃ js',
      (assembleExtraAddLargeImm x y imm).foldlM (fun st (op, args) => evalOp core op args st) js =
        .ok js' ∧
      js'.asmReg x = js.asmReg y + imm ∧
      (let e : ConstExpr := .int64 (Int64.ofInt imm.toInt)
       if imm.toInt == 0 then
         kExecOp (krakenCfg core) (.ADDI (toKrakenReg x) (toKrakenReg y) (.int64 0))
           p1 ks npc (fun st => st.pc = npc ∧ StateRel js' st.data)
       else if decide (-2048 ≤ imm.toInt ∧ imm.toInt < 2048) then
         kExecOp (krakenCfg core) (.ADDI (toKrakenReg x) (toKrakenReg y) e)
           p1 ks npc (fun st => st.pc = npc ∧ StateRel js' st.data)
       else
         kExecOp3 (krakenCfg core)
           (.LUI (toKrakenReg x) (.hi20 e))
           (.ADDI (toKrakenReg x) (toKrakenReg x) (.lo12 e))
           (.ADD (toKrakenReg x) (toKrakenReg y) (toKrakenReg x))
           p1 p2 p3 ks npc (fun st => st.pc = npc ∧ StateRel js' st.data)) := by
  unfold assembleExtraAddLargeImm
  by_cases h0 : imm.toInt == 0
  · have hxyb : (x == y) = false := beq_false_of_ne hxy
    have himm0 : imm = 0#32 := BitVec.eq_of_toInt_eq (by simpa using h0)
    simp only [h0, ↓reduceIte, hxyb, Bool.false_eq_true, List.foldlM_cons, List.foldlM_nil]
    obtain ⟨js', hmv, hkmv⟩ := equiv_MV core x y js ks p1 npc hrel
    refine ⟨js', by simp [hmv, bind, Except.bind, pure, Except.pure], ?_, hkmv⟩
    have hj : js' = memWriteReg .msbMerge x .u32 (js.asmReg y) js := by
      have hmv' : evalOp core .MV [.reg x, .reg y] js =
          .ok (memWriteReg .msbMerge x .u32 (js.asmReg y) js) := by
        simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, unaryRegInstr, checkIArgsKinds,
          checkArgsKinds, checkArgKinds, checkArgKind, akRegReg, evalArgsIn, evalArgInV, checkOreg,
          evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
          Word.zeroExtend, bind, Except.bind, pure, Except.pure]
      rw [hmv'] at hmv; exact (Except.ok.inj hmv).symm
    subst hj; simp [memWriteReg, RegMap.get_set_same, himm0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsm : decide (-2048 ≤ imm.toInt ∧ imm.toInt < 2048) = true
    · simp only [hsm, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      have himm12 : riscvCheckCAimm .bits12Signed .u32 imm = true := by
        simp only [riscvCheckCAimm, decide_eq_true_eq] at hsm ⊢; omega
      obtain ⟨js', haddi, hkaddi⟩ := equiv_ADDI core x y imm himm12 js ks p1 npc hrel
      refine ⟨js', by simp [haddi, bind, Except.bind, pure, Except.pure], ?_, hkaddi⟩
      have hj := evalOp_iType12 core .ADDI riscvAddSemi "ADDI" "addi" .doit rfl x y imm himm12 js
      rw [hj] at haddi
      have hjeq := (Except.ok.inj haddi).symm
      subst hjeq; simp [memWriteReg, RegMap.get_set_same, riscvAddSemi]
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      obtain ⟨js1, hli, hkli⟩ := equiv_LI core x imm js ks p1 p2 npc hrel
      have hli' : evalOp core .LI [.reg x, .imm .u32 imm] js =
          .ok (memWriteReg .msbMerge x .u32 imm js) := by
        simp [evalOp, execInstrOp, evalInstrOp, riscvInstrDesc, checkIArgsKinds, checkArgsKinds,
          checkArgKinds, checkArgKind, akRegImm, caImmSz, evalArgsIn, evalArgInV, checkOreg,
          evalAsmArg, liftSemi1, toWord, truncateWord, memWriteVals, memWriteVal, memWriteWord,
          Word.signExtend, Word.zeroExtend, bind, Except.bind, pure, Except.pure]
      rw [hli'] at hli; cases hli
      let js1 := memWriteReg .msbMerge x .u32 imm js
      have hadd := evalOp_rType32 core .ADD riscvAddSemi true "ADD" "add" .doit rfl rfl x y x js1
      let js2 := memWriteReg .msbMerge x .u32 (js1.asmReg y + js1.asmReg x) js1
      have hj1y : js1.asmReg y = js.asmReg y := by
        simp [js1, memWriteReg, RegMap.get_set_ne _ hxy.symm]
      have hj1x : js1.asmReg x = imm := by simp [js1, memWriteReg, RegMap.get_set_same]
      refine ⟨js2, ?_, ?_, ?_⟩
      · simp [hli', hadd, js1, js2, riscvAddSemi, bind, Except.bind, pure, Except.pure]
      · simp [js2, memWriteReg, RegMap.get_set_same, hj1y, hj1x]
      · dsimp only [kExecOp2, Operation.interp] at hkli
        simp only [MachineData.setReg, Kraken.Effects.All] at hkli
        obtain ⟨_, hrel1⟩ := hkli
        dsimp only [kExecOp3, Operation.interp]
        simp only [MachineData.setReg, Kraken.Effects.All]
        refine ⟨trivial, ?_⟩
        rw [← hrel1.regs_eq y, ← hrel1.regs_eq x]
        exact hrel1.setReg x _

/-! ## 9. Multi-Step Program-Level Bisimulation (`asmsemN` ↔ `Kraken.RISCV.Eventually`) -/

/-- Translates a single Jasmin `RiscvOp` + arguments in the supported RV32IM subset into a
Kraken `Operation`. -/
def compileAsmOp : RiscvOp → List AsmArg → Option Operation
  | .ADD, [.reg rd, .reg rs1, .reg rs2] =>
    some (.ADD (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SUB, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SUB (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SLT, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SLT (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SLTU, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SLTU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .AND, [.reg rd, .reg rs1, .reg rs2] =>
    some (.AND (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .OR, [.reg rd, .reg rs1, .reg rs2] =>
    some (.OR (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .XOR, [.reg rd, .reg rs1, .reg rs2] =>
    some (.XOR (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SLL, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SLL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SRL, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SRL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .SRA, [.reg rd, .reg rs1, .reg rs2] =>
    some (.SRA (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .ADDI, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.ADDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .SLTI, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.SLTI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .SLTIU, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.SLTIU (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .ANDI, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.ANDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .ORI, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.ORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .XORI, [.reg rd, .reg rs1, .imm .u32 imm] =>
    if riscvCheckCAimm .bits12Signed .u32 imm then
      some (.XORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (Int64.ofInt imm.toInt)))
    else none
  | .SLLI, [.reg rd, .reg rs1, .imm .u32 sh] =>
    if riscvCheckCAimm .bits5Unsigned .u32 sh then
      some (.SLLI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
    else none
  | .SRLI, [.reg rd, .reg rs1, .imm .u32 sh] =>
    if riscvCheckCAimm .bits5Unsigned .u32 sh then
      some (.SRLI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
    else none
  | .SRAI, [.reg rd, .reg rs1, .imm .u32 sh] =>
    if riscvCheckCAimm .bits5Unsigned .u32 sh then
      some (.SRAI (toKrakenReg rd) (toKrakenReg rs1) sh.toNat)
    else none
  | .MV, [.reg rd, .reg rs1] =>
    some (.ADDI (toKrakenReg rd) (toKrakenReg rs1) (.int64 0))
  | .NOT, [.reg rd, .reg rs1] =>
    some (.XORI (toKrakenReg rd) (toKrakenReg rs1) (.int64 (-1)))
  | .NEG, [.reg rd, .reg rs1] =>
    some (.SUB (toKrakenReg rd) .x0 (toKrakenReg rs1))
  | .MUL, [.reg rd, .reg rs1, .reg rs2] =>
    some (.MUL (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .MULH, [.reg rd, .reg rs1, .reg rs2] =>
    some (.MULH (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .MULHU, [.reg rd, .reg rs1, .reg rs2] =>
    some (.MULHU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .MULHSU, [.reg rd, .reg rs1, .reg rs2] =>
    some (.MULHSU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .DIV, [.reg rd, .reg rs1, .reg rs2] =>
    some (.DIV (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .DIVU, [.reg rd, .reg rs1, .reg rs2] =>
    some (.DIVU (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | .REM, [.reg rd, .reg rs1, .reg rs2] =>
    some (.REM (toKrakenReg rd) (toKrakenReg rs1) (toKrakenReg rs2))
  | _, _ => none

/-- Translates a single Jasmin `AsmIR` instruction in the supported RV32IM subset into a
Kraken `Directive` (for single-instruction lowering). -/
def compileInstr : AsmIR → Option Kraken.RISCV.Directive
  | .label _ lbl => some (.label lbl)
  | .jmp (_, lbl) => some (.instr ⟨.JAL .x0 (.label lbl)⟩)
  | .jcc lbl ct => some (.instr ⟨condToKrakenBranch ct (.label lbl)⟩)
  | .asmOp op args => (compileAsmOp op args).map (fun kop => .instr ⟨kop⟩)
  | _ => none

private theorem evalOp_hasM_true (core : Riscv32Core) (op : RiscvOp) (args : List AsmArg)
    (js jm' : AsmMem (Mem 32))
    (hmop : op = .MUL ∨ op = .MULH ∨ op = .MULHU ∨ op = .MULHSU ∨
      op = .DIV ∨ op = .DIVU ∨ op = .REM ∨ op = .REMU)
    (hev : evalOp core op args js = .ok jm') :
    core.hasM = true := by
  cases hm : core.hasM
  · exfalso
    unfold evalOp execInstrOp evalInstrOp at hev
    rcases hmop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [riscvInstrDesc, rTypeInstr, hm, bind, Except.bind] at hev
  · rfl

private theorem step_asmOp_bisim [Kraken.Labels]
    (core : Riscv32Core)
    (op : RiscvOp) (args : List AsmArg) (kd : Kraken.RISCV.Directive)
    (hci : compileInstr (.asmOp op args) = some kd)
    (js : AsmMem (Mem 32)) (ks : MachineData 32)
    (hrel : StateRel js ks) (jm' : AsmMem (Mem 32))
    (hev : evalOp core op args js = .ok jm')
    (p : Std.Rco Int64) (npc : Int64) :
    (kd.interp (krakenCfg core) ks p
      (fun s' => .done ⟨s', npc⟩) (fun a s' => .done ⟨s', a⟩)).All
      (fun st => st.pc = npc ∧ StateRel jm' st.data ∧ FrameEq ks st.data) := by
  simp only [compileInstr, Option.map_eq_some_iff] at hci
  rcases hci with ⟨kop, hkop, rfl⟩
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All]
  revert hev
  unfold compileAsmOp at hkop
  split at hkop
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_ADD core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SUB core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLT core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLTU core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_AND core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_OR core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_XOR core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLL core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SRL core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SRA core _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_ADDI core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLTI core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLTIU core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_ANDI core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_ORI core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; split at hkop
    · next himm =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_XORI core _ _ _ himm js ks p npc hrel
      rw [h1] at hev; cases hev
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · rename_i rd rs1 sh; intro hev; split at hkop
    · next hsh =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SLLI core rd rs1 sh hsh js ks p npc hrel
      rw [h1] at hev; cases hev
      have hlt : sh.toNat < (krakenCfg core).bits := by
        have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
        simp; omega
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [hlt, decide_true, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · rename_i rd rs1 sh; intro hev; split at hkop
    · next hsh =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SRLI core rd rs1 sh hsh js ks p npc hrel
      rw [h1] at hev; cases hev
      have hlt : sh.toNat < (krakenCfg core).bits := by
        have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
        simp; omega
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [hlt, decide_true, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · rename_i rd rs1 sh; intro hev; split at hkop
    · next hsh =>
      cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_SRAI core rd rs1 sh hsh js ks p npc hrel
      rw [h1] at hev; cases hev
      have hlt : sh.toNat < (krakenCfg core).bits := by
        have : sh.toNat ≤ 31 := by simpa [riscvCheckCAimm] using hsh
        simp; omega
      dsimp only [kExecOp, Operation.interp] at hk1 ⊢
      simp only [hlt, decide_true, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
      exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
    · cases hkop
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_MV core _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_NOT core _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop; obtain ⟨js1, h1, hk1⟩ := equiv_NEG core _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .MUL _ js jm' (Or.inl rfl) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_MUL core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .MULH _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_MULH core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .MULHU _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_MULHU core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .MULHSU _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_MULHSU core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .DIV _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_DIV core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .DIVU _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_DIVU core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · intro hev; cases hkop
    have hm := evalOp_hasM_true core .REM _ js jm' (by simp) hev
    obtain ⟨js1, h1, hk1⟩ := equiv_REM core hm _ _ _ js ks p npc hrel
    rw [h1] at hev; cases hev
    dsimp only [kExecOp, Operation.interp] at hk1 ⊢
    simp only [krakenCfg, hm, MachineData.setReg, Kraken.Effects.All] at hk1 ⊢
    exact ⟨hk1.1, hk1.2, FrameEq.setReg ks _ _⟩
  · cases hkop

/-- Single-step forward simulation for any instruction accepted by `compileInstr` (straight-line
instructions + labels + local branches) in a well-formed Kraken `Program`, holding for ANY
`core : Riscv32Core` (including RV32I-only cores), preserving `gp`/`tp`/`csrs` (`FrameEq`), and
supporting both exported and non-exported Jasmin functions. -/
theorem step_bisim [LabelLayout] [AsmSyscallSem (Mem 32)]
    (core : Riscv32Core)
    (jprog : AsmProg) (fn : FunName) (jcode : AsmCode) (kprog : Kraken.RISCV.Program)
    [layout : Kraken.WellFormedLayout kprog]
    (hcomp : ∀ i, i < jcode.length →
      match jcode[i]?, kprog[i]? with
      | some ji, some kd => compileInstr ji = some kd
      | _, _ => False)
    (hlabels : ∀ lbl idx, findLabel lbl jcode = .ok idx →
      kprog.toExecutable.labels.label? lbl = some (kprog.toExecutable.addrOf (idx + 1)))
    (hlocal : ∀ (i : Nat) fn' lbl, jcode[i]? = some (AsmIR.jmp (fn', lbl)) →
      fn' = fn ∧ ∃ fd, getFundef jprog.funcs fn = some fd ∧ fd.body = jcode)
    (js : AsmState (Mem 32)) (ks : MachineData 32)
    (hfn : js.asmF = fn) (hcode : js.asmC = jcode)
    (hrel : StateRel js.asmM ks)
    (js' : AsmState (Mem 32))
    (hstep : fetchAndEval core jprog js = .ok js') :
    js'.asmF = fn ∧ js'.asmC = jcode ∧
    Eventually (step1 (krakenCfg core) kprog.toExecutable)
      (fun st => st.pc = kprog.toExecutable.addrOf js'.asmIp ∧
        StateRel js'.asmM st.data ∧ FrameEq ks st.data)
      ⟨ks, kprog.toExecutable.addrOf js.asmIp⟩ := by
  unfold fetchAndEval at hstep
  rw [hcode] at hstep
  cases hji : jcode[js.asmIp]? with
  | none => simp [hji] at hstep
  | some ji =>
    rw [hji] at hstep
    have hip : js.asmIp < jcode.length := by
      cases hlt : decide (js.asmIp < jcode.length)
      · rw [List.getElem?_eq_none (by simpa using hlt)] at hji; cases hji
      · simpa using hlt
    have hkd_ex : ∃ kd, kprog[js.asmIp]? = some kd ∧ compileInstr ji = some kd := by
      have hc := hcomp js.asmIp hip
      rw [hji] at hc
      cases hkd : kprog[js.asmIp]? with
      | none => rw [hkd] at hc; exact False.elim hc
      | some kd => rw [hkd] at hc; exact ⟨kd, rfl, hc⟩
    rcases hkd_ex with ⟨kd, hkd, hci⟩
    cases ji with
    | label lk lbl =>
      simp only [evalInstr] at hstep
      have hjs' := (Except.ok.inj hstep).symm
      subst hjs'
      simp only [compileInstr, Option.some.injEq] at hci
      subst hci
      refine ⟨hfn, hcode, ?_⟩
      apply eventually_of_interp (krakenCfg core) hkd
      simp [Directive.interp, Kraken.Effects.All, AsmState.writeIp, hrel, FrameEq.refl]
    | jmp dst =>
      rcases dst with ⟨fn', lbl⟩
      obtain ⟨rfl, fd, hgf, hbody⟩ := hlocal js.asmIp fn' lbl hji
      simp only [evalInstr, evalJMP, hgf, hbody] at hstep
      cases hfl : findLabel lbl jcode with
      | error e => simp [hfl, Functor.map, Except.map] at hstep
      | ok idx =>
        simp only [hfl, bind, Except.bind, pure, Except.pure] at hstep
        have hjs' := (Except.ok.inj hstep).symm
        subst hjs'
        simp only [compileInstr, Option.some.injEq] at hci
        subst hci
        refine ⟨rfl, rfl, ?_⟩
        apply eventually_of_interp (krakenCfg core) hkd
        have hlbl := hlabels lbl idx hfl
        dsimp only [Directive.interp, Instr.interp, Operation.interp]
        simp only [MachineData.setReg,
          ConstExpr.evalBranchTarget, ConstExpr.interp!, Kraken.Effects.All,
          Kraken.Labels.label!_of_label? hlbl, RegFile.set_x0]
        exact ⟨trivial, hrel, FrameEq.refl ks⟩
    | jcc lbl ct =>
      simp only [evalInstr, evalJcc, riscvEvalCond, bind, Except.bind] at hstep
      simp only [compileInstr, Option.some.injEq] at hci
      subst hci
      have hcond := @equiv_cond kprog.toExecutable.labels core ct (.label lbl) js.asmM ks
        ⟨kprog.toExecutable.addrOf js.asmIp, kprog.toExecutable.addrOf (js.asmIp + 1)⟩
        (kprog.toExecutable.addrOf (js.asmIp + 1)) hrel
      rcases hcond with ⟨b, hb, hkcond⟩
      simp only [riscvEvalCond, Except.ok.injEq] at hb
      rw [hb] at hstep
      by_cases hbval : b = true
      · simp only [hbval, ↓reduceIte] at hstep hkcond
        rw [hcode] at hstep
        cases hfl : findLabel lbl jcode with
        | error e => simp [hfl] at hstep
        | ok idx =>
          simp only [hfl, pure, Except.pure] at hstep
          have hjs' := (Except.ok.inj hstep).symm
          subst hjs'
          refine ⟨hfn, hcode, ?_⟩
          apply eventually_of_interp (krakenCfg core) hkd
          have hlbl := hlabels lbl idx hfl
          have hmono : ∀ (ef : Kraken.RISCV.Effects 32)
              (P Q : Kraken.RISCV.MachineState 32 → Prop),
              ef.All P → (∀ s, P s → Q s) → ef.All Q := by
            intro ef P Q hP hPQ
            induction ef <;> simp_all [Kraken.Effects.All]
          refine hmono _
            (fun st => st.pc = kprog.toExecutable.addrOf (idx + 1) ∧
              StateRel js.asmM st.data ∧ st.data = ks) _ ?_
            (fun st hst => ⟨hst.1, hst.2.1, hst.2.2 ▸ FrameEq.refl ks⟩)
          simpa [Directive.interp, Instr.interp, Kraken.Effects.All, kExecOp, AsmState.writeIp,
            ConstExpr.evalBranchTarget, ConstExpr.interp!,
            Kraken.Labels.label!_of_label? hlbl] using hkcond
      · simp only [hbval, pure, Except.pure] at hstep hkcond
        have hjs' := (Except.ok.inj hstep).symm
        subst hjs'
        refine ⟨hfn, hcode, ?_⟩
        apply eventually_of_interp (krakenCfg core) hkd
        have hmono : ∀ (ef : Kraken.RISCV.Effects 32)
            (P Q : Kraken.RISCV.MachineState 32 → Prop),
            ef.All P → (∀ s, P s → Q s) → ef.All Q := by
          intro ef P Q hP hPQ
          induction ef <;> simp_all [Kraken.Effects.All]
        refine hmono _
          (fun st => st.pc = kprog.toExecutable.addrOf (js.asmIp + 1) ∧
            StateRel js.asmM st.data ∧ st.data = ks) _ ?_
          (fun st hst => ⟨hst.1, hst.2.1, hst.2.2 ▸ FrameEq.refl ks⟩)
        simpa [Directive.interp, Instr.interp, Kraken.Effects.All, kExecOp,
          AsmState.writeIp] using hkcond
    | asmOp op args =>
      simp only [evalInstr, bind, Except.bind] at hstep
      cases hev : evalOp core op args js.asmM with
      | error e => simp [hev] at hstep
      | ok jm' =>
        simp only [hev, Except.ok.injEq] at hstep
        subst hstep
        refine ⟨hfn, hcode, ?_⟩
        apply eventually_of_interp (krakenCfg core) hkd
        exact @step_asmOp_bisim kprog.toExecutable.labels core op args kd hci js.asmM ks
          hrel jm' hev
          ⟨kprog.toExecutable.addrOf js.asmIp, kprog.toExecutable.addrOf (js.asmIp + 1)⟩
          (kprog.toExecutable.addrOf (js.asmIp + 1))
    | align | storeLabel _ _ | jmpi _ | jal _ _ | call _ | poppc
    | sysCall _ | declassifyVal | declassifyMem =>
      cases hci

private theorem asmsemN_endpc [LabelLayout] [AsmSyscallSem (Mem 32)]
    (core : Riscv32Core) (jprog : AsmProg) (endpc : FunName × Nat) (n : Nat)
    (js jsEnd : AsmState (Mem 32))
    (hrun : asmsemN core jprog endpc n js = .ok (.inr jsEnd)) :
    (jsEnd.asmF, jsEnd.asmIp) = endpc := by
  induction n generalizing js with
  | zero =>
    unfold asmsemN asmsemBody at hrun
    split at hrun
    · next hend =>
      simp only [Except.ok.injEq, Sum.inr.injEq] at hrun; subst hrun
      exact (eq_of_beq hend).symm
    · cases hfe : fetchAndEval core jprog js <;> simp [hfe, bind, Except.bind] at hrun
  | succ n ih =>
    unfold asmsemN at hrun
    cases hbody : asmsemBody core jprog endpc js with
    | error e => simp [hbody, bind, Except.bind] at hrun
    | ok res =>
      simp only [hbody, bind, Except.bind] at hrun
      cases res with
      | inr s' =>
        simp only [Except.ok.injEq, Sum.inr.injEq] at hrun; subst hrun
        unfold asmsemBody at hbody
        split at hbody
        · next hend =>
          simp only [Except.ok.injEq, Sum.inr.injEq] at hbody; subst hbody
          exact (eq_of_beq hend).symm
        · cases hfe : fetchAndEval core jprog js <;> simp [hfe, bind, Except.bind] at hbody
      | inl s' => exact ih s' hrun

/-- Multi-step forward simulation: if `asmsemN` reaches `endpc` in `n` steps yielding `jsEnd`,
then `(jsEnd.asmF, jsEnd.asmIp) = endpc` and Kraken's `Eventually (step1 ...)` reaches
`addrOf jsEnd.asmIp` in a state related by `StateRel jsEnd.asmM` with `FrameEq ks st.data`. -/
theorem asmsemN_bisim [LabelLayout] [AsmSyscallSem (Mem 32)]
    (core : Riscv32Core)
    (jprog : AsmProg) (fn : FunName) (jcode : AsmCode) (kprog : Kraken.RISCV.Program)
    [layout : Kraken.WellFormedLayout kprog]
    (hcomp : ∀ i, i < jcode.length →
      match jcode[i]?, kprog[i]? with
      | some ji, some kd => compileInstr ji = some kd
      | _, _ => False)
    (hlabels : ∀ lbl idx, findLabel lbl jcode = .ok idx →
      kprog.toExecutable.labels.label? lbl = some (kprog.toExecutable.addrOf (idx + 1)))
    (hlocal : ∀ (i : Nat) fn' lbl, jcode[i]? = some (AsmIR.jmp (fn', lbl)) →
      fn' = fn ∧ ∃ fd, getFundef jprog.funcs fn = some fd ∧ fd.body = jcode)
    (endpc : FunName × Nat) (n : Nat)
    (js : AsmState (Mem 32)) (ks : MachineData 32)
    (hfn : js.asmF = fn) (hcode : js.asmC = jcode)
    (hrel : StateRel js.asmM ks)
    (jsEnd : AsmState (Mem 32))
    (hrun : asmsemN core jprog endpc n js = .ok (.inr jsEnd)) :
    (jsEnd.asmF, jsEnd.asmIp) = endpc ∧
    Eventually (step1 (krakenCfg core) kprog.toExecutable)
      (fun st => st.pc = kprog.toExecutable.addrOf jsEnd.asmIp ∧
        StateRel jsEnd.asmM st.data ∧ FrameEq ks st.data)
      ⟨ks, kprog.toExecutable.addrOf js.asmIp⟩ := by
  induction n generalizing js ks with
  | zero =>
    unfold asmsemN asmsemBody at hrun
    split at hrun
    · next hend =>
      simp only [Except.ok.injEq, Sum.inr.injEq] at hrun
      subst hrun
      exact ⟨(eq_of_beq hend).symm, .done _ ⟨rfl, hrel, FrameEq.refl ks⟩⟩
    · cases hfe : fetchAndEval core jprog js <;>
        simp [hfe, bind, Except.bind] at hrun
  | succ n ih =>
    unfold asmsemN at hrun
    cases hbody : asmsemBody core jprog endpc js with
    | error e => simp [hbody, bind, Except.bind] at hrun
    | ok res =>
      simp only [hbody, bind, Except.bind] at hrun
      cases res with
      | inr s' =>
        simp only [Except.ok.injEq, Sum.inr.injEq] at hrun
        subst hrun
        unfold asmsemBody at hbody
        split at hbody
        · next hend =>
          simp only [Except.ok.injEq, Sum.inr.injEq] at hbody
          subst hbody
          exact ⟨(eq_of_beq hend).symm, .done _ ⟨rfl, hrel, FrameEq.refl ks⟩⟩
        · cases hfe : fetchAndEval core jprog js <;>
            simp [hfe, bind, Except.bind] at hbody
      | inl s' =>
        unfold asmsemBody at hbody
        split at hbody
        · simp at hbody
        · cases hfe : fetchAndEval core jprog js with
          | error e => simp [hfe, bind, Except.bind] at hbody
          | ok s1 =>
            simp only [hfe, bind, Except.bind, Except.ok.injEq, Sum.inl.injEq] at hbody
            subst hbody
            obtain ⟨hfn1, hcode1, hev1⟩ :=
              step_bisim core jprog fn jcode kprog hcomp hlabels hlocal js ks
                hfn hcode hrel s1 hfe
            refine ⟨asmsemN_endpc core jprog endpc n s1 jsEnd hrun, ?_⟩
            refine eventually_trans _ _ _ _ hev1 ?_
            intro st ⟨hpc1, hrel1, hfr1⟩
            rcases st with ⟨ks1, pc1⟩
            dsimp only at hpc1 hrel1 hfr1
            subst hpc1
            have ⟨_, hev2⟩ := ih s1 ks1 hfn1 hcode1 hrel1 hrun
            exact eventually_trans _ _ _ _ hev2 (fun st' ⟨hp, hr, hfr2⟩ =>
              .done _ ⟨hp, hr, hfr1.trans hfr2⟩)

/-! ## 10. Formal Discrepancy Witness #2 (Unaligned Access under Strict Kraken Config) -/

/-- Under Kraken's strict-alignment configuration (`hasZicclsm = false`), an unaligned `LW` at
address `1` traps with `.gp_unaligned`, whereas Jasmin's `LOAD Signed U32` (which uses `Eu 1`)
succeeds and returns the loaded 32-bit word. -/
theorem unaligned_load_discrepancy [Kraken.Labels] (core : Riscv32Core) (p : Std.Rco Int64)
    (npc : Int64) :
    let m : Mem 32 := Mem.storeBytes ∅ 1#32 [0x78, 0x56, 0x34, 0x12]
    let js : AsmMem (Mem 32) :=
      { asmRip := 0#32, asmMem := m, asmReg := fun r => if r == .X5 then 1#32 else 0#32 }
    let ks : MachineData 32 := { regs := { X5 := 1#32 }, dmem := m }
    evalOp core (.LOAD .signed .u32) [.reg .X6, .addr (mkLdstAddr .X5 0#32)] js =
      .ok (memWriteReg .msbMerge .X6 .u32 0x12345678#32 js) ∧
    Operation.interp (krakenCfgStrict core)
      (.LW (toKrakenReg .X6) (mkKrakenMemExpr .X5 0#32)) p ks
      (fun s' => .done ⟨s', npc⟩) (fun a s' => .done ⟨s', a⟩) =
      .gp_unaligned 1#32 4 := by
  intro m js ks
  constructor
  · have hm : CoreMem.read m .unaligned 1#32 .u32 = .ok 0x12345678#32 := by
      rw [coreMem_read_unaligned_eq_loadInt]
      have hget : ∀ i : Nat, i < 4 →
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
      rw [hload]
      rfl
    have haddr : decodeAddr js (mkLdstAddr .X5 0#32) = 1#32 := by
      simp [decodeAddr, decodeRegAddr, mkLdstAddr, js]
    have hchk : riscvCheckCAmem .ldst (mkLdstAddr .X5 0#32) = true := by
      simp [riscvCheckCAmem, mkLdstAddr, isLdstRegAddress]
    have hval : (riscvInstrDesc core (.LOAD .signed .u32)).idValid = true := rfl
    have hm' : CoreMem.read js.asmMem .unaligned 1#32 .u32 = .ok 0x12345678#32 := hm
    have hcmp32 : WSize.cmp .u32 .u32 = .eq := rfl
    unfold evalOp execInstrOp evalInstrOp
    rw [hval]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, riscvInstrDesc, checkIArgsKinds,
      checkArgsKinds, checkArgKinds, checkArgKind, akRegAddrLdst, hchk, List.length_cons,
      List.length_nil, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, evalArgsIn,
      evalArgInV, eu, ea, List.getElem?_cons_succ, List.getElem?_cons_zero, checkOreg, evalAsmArg,
      haddr, hm', List.mapM_cons, List.mapM_nil, bne_self_eq_false, Bool.or_self, bind,
      Except.bind, pure, Except.pure, liftSemi1, toWord, truncateWord, hcmp32, riscvExtendSemi,
      signExtend_u32_of_u32, zeroExtend_u32_of_u32, memWriteVals, memWriteVal, memWriteWord,
      List.foldlM_cons, List.foldlM_nil]
  · dsimp only [Operation.interp]
    simp [MachineData.load, krakenCfgStrict, mkKrakenMemExpr, MemExpr.eval,
      ConstExpr.interp!, RegFile.get, toKrakenReg, isAligned, ks]

end JasminRISCV.Bridge
