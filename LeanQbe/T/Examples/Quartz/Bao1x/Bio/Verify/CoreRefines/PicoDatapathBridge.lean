/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Regs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoCoreEval
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# M2: `qPicoRv32` Combinational Datapath, Memory, Multiplier & Register-File Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDatapathBridge`)

Proves exact equivalence between `qPicoRv32`'s execution datapath + S3 child units and
`BioIsa.Step`:
1. ALU / barrel shifter / comparator / branch & jump next-PC (`Alu.picoAluEval`) and
   `PicoFastMul.mulKindSpec` agree with `BioIsa.Step.execBioDatapathOp` (`Operation.interp
   Config.rv32imc`) across all 12 instruction classes.
2. Memory load extraction (`MemIf.memCombEval.mem_rdata_word` + `Fsm` sign/zero extension)
   and store lane replication / byte strobe (`mem_la_wdata`, `mem_la_wstrb`) agree with
   `BioIsa.Memory` and `BioIsa.Step.execBioDatapathOp` for both aligned and misaligned (`E6`)
   accesses.
3. S3 `PicoRegsBio` read, write, FIFO-read-mask (`E3`), quantum-read (`E2`), event-stall (`E7`),
   and writeback-stall signals agree with `BioIsa.Decode.{bioFifoRdMask,bioQuantaRd,bioEventRd}`
   and `BioIsa.Step.{readBioReg,applyDeviceWrite,checkReadBlock,checkWriteBlock}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_ofBool_eq_zero_bool)

public section

/-! ## 1. BitVec & `Int64` Arithmetic Helpers (`<= std3`) -/

private theorem bv32_setWidth_zeroExtend64 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi]

private theorem bv32_add_int64_setWidth (pc : BitVec 32) (imm64 : Int64) :
    ((Int64.ofBitVec (pc.zeroExtend 64) + imm64).toBitVec.setWidth 32) =
      pc + imm64.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have hpc : pc.toNat < 2 ^ 64 := Nat.lt_trans pc.isLt (by decide)
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.zeroExtend, Nat.mod_eq_of_lt hpc]
  have hdvd : (2 ^ 32 : Nat) ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private theorem bv32_mask_even_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and]

private theorem bv32_extract5_toNat_eq_mod32 (x : BitVec 32) :
    (x.extractLsb' 0 5).toNat = x.toNat % 32 := by
  simp [BitVec.extractLsb'_toNat]

private theorem bv32_ofBool_setWidth (b : Bool) :
    (BitVec.ofBool b).setWidth 32 = if b then 1#32 else 0#32 := by
  cases b <;> decide

private theorem bv32_ushiftRight_eq (a : BitVec 32) (n : Nat) :
    a.ushiftRight n = a >>> n := rfl

private theorem bv32_signExtend_32 (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem bv8_setWidth_zeroExtend (b : BitVec 8) :
    (b.zeroExtend 32).setWidth 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi]

private theorem bv16_setWidth_zeroExtend (h : BitVec 16) :
    (h.zeroExtend 32).setWidth 16 = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi]

private theorem bv32_app_zero24 (b : BitVec 8) :
    (0#24 ++ b : BitVec 32) = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  simp [BitVec.toNat_append, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

private theorem bv32_app_zero16 (h : BitVec 16) :
    (0#16 ++ h : BitVec 32) = h.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : h.toNat < 2 ^ 32 := Nat.lt_trans h.isLt (by decide)
  simp [BitVec.toNat_append, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

private theorem mem_loadInt_empty_pos (addr : BitVec 32) (n : Nat) (hn : 0 < n) :
    Mem.loadInt (∅ : Mem 32) addr n = none := by
  cases n with
  | zero => omega
  | succ k =>
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
    simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_read_access (cid : CoreId) (shared : BioSharedState)
    (addr sz : BitVec 32) (k : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr sz k) =
      evalBioEffects cid shared (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_require_write_access (cid : CoreId) (shared : BioSharedState)
    (addr sz : BitVec 32) (k : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr sz k) =
      evalBioEffects cid shared (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

private theorem evalBioEffects_load_empty (cid : CoreId) (shared : BioSharedState)
    (regs : RegFile 32) (addr : BitVec 32) (mw : MemWidth)
    (ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (MachineData.load { regs, dmem := ∅, csrs := {} } addr mw ret) =
      if !isAligned mw addr then none
      else
        let raw32 : BitVec 32 :=
          if mw.bits == 8 then (bioReadByte cid shared addr).zeroExtend 32
          else if mw.bits == 16 then (bioReadHalf cid shared addr).zeroExtend 32
          else bioReadWord32 cid shared addr
        evalBioEffects cid shared
          (ret (raw32.setWidth mw.bits) { regs, dmem := ∅, csrs := {} }) := by
  unfold MachineData.load
  cases (!isAligned mw addr)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalBioEffects_require_read_access]
    have hpos : 0 < mw.bytes := by cases mw <;> decide
    rw [mem_loadInt_empty_pos addr mw.bytes hpos]
    exact evalBioEffects_nonmem_load_ofBytes cid shared ∅ addr mw (fun v dmem =>
      ret v { regs, dmem, csrs := {} })
  · rfl

private theorem evalBioEffects_store_empty (cid : CoreId) (shared : BioSharedState)
    (regs : RegFile 32) (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    (ret : MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (MachineData.store { regs, dmem := ∅, csrs := {} } addr v ret) =
      if !isAligned mw addr then none
      else
        let shared' :=
          if mw.bits == 8 then bioWriteByte cid shared addr (v.setWidth 8)
          else if mw.bits == 16 then bioWriteHalf cid shared addr (v.setWidth 16)
          else bioWriteWord32 cid shared addr (v.setWidth 32)
        evalBioEffects cid shared' (ret { regs, dmem := ∅, csrs := {} }) := by
  unfold MachineData.store
  cases (!isAligned mw addr)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalBioEffects_require_write_access]
    have hpos : 0 < mw.bytes := by cases mw <;> decide
    rw [mem_loadInt_empty_pos addr mw.bytes hpos]
    exact evalBioEffects_nonmem_store_toBytes cid shared ∅ addr v (fun dmem =>
      ret { regs, dmem, csrs := {} })
  · rfl

private theorem bv_setWidth_self {w : Nat} (x : BitVec w) : x.setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem evalRegs_rd_map (evalRegs : RegFile 32) (rd : Reg) (v : BitVec 32) :
    Option.map (fun r => (evalRegs.set rd v).get r) (if rd == .x0 then none else some rd) =
      Option.map (fun _ => v) (if rd == .x0 then none else some rd) := by
  cases rd <;> rfl

private theorem branchKind_beq_eq (a b : PicoBranchKind) :
    (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem aluImmKind_beq_eq (a b : PicoAluImmKind) :
    (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem shiftImmKind_beq_eq (a b : PicoShiftImmKind) :
    (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem aluRegKind_beq_eq (a b : PicoAluRegKind) :
    (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem reg_beq_eq (a b : Reg) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-! ## 2. ALU, Shifter, Comparator, Jump & Multiply Datapath Bridges -/

/-- `LUI` datapath equivalence: `picoAluEval dec 0#32 dec.decoded_imm` matches `execBioDatapathOp`.
-/
theorem datapath_lui (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {rd : Reg} {imm64 : Int64}
    (hop : op = .LUI rd (.int64 imm64))
    (himm : dec.decoded_imm = (imm64.toBitVec.setWidth 32) <<< 12)
    (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
    (hsub : dec.aluReg.instr_sub = 0#1) :
    let rd? := if rd == .x0 then none else some rd
    let alu := picoAluEval dec 0#32 dec.decoded_imm
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => alu.alu_out), shared) := by
  subst hop
  have halu : (picoAluEval dec 0#32 dec.decoded_imm).alu_out =
      (imm64.toBitVec.setWidth 32) <<< 12 := by
    rw [picoAluEval_add dec 0#32 dec.decoded_imm hadd hsub, BitVec.zero_add, himm]
  dsimp only [execBioDatapathOp, Operation.interp, Config.rv32imc, Config.bits, Xlen.bits,
    ConstExpr.interp!, MachineData.setReg, evalBioEffects]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
  rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv32_signExtend_32, halu,
    evalRegs_rd_map]

/-- `AUIPC` datapath equivalence: `picoAluEval dec pc dec.decoded_imm` matches `execBioDatapathOp`.
-/
theorem datapath_auipc (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {rd : Reg} {imm64 : Int64}
    (hop : op = .AUIPC rd (.int64 imm64))
    (himm : dec.decoded_imm = (imm64.toBitVec.setWidth 32) <<< 12)
    (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
    (hsub : dec.aluReg.instr_sub = 0#1) :
    let rd? := if rd == .x0 then none else some rd
    let alu := picoAluEval dec pc dec.decoded_imm
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => alu.alu_out), shared) := by
  subst hop
  have halu : (picoAluEval dec pc dec.decoded_imm).alu_out =
      pc + ((imm64.toBitVec.setWidth 32) <<< 12) := by
    rw [picoAluEval_add dec pc dec.decoded_imm hadd hsub, himm]
  dsimp only [execBioDatapathOp, Operation.interp, Config.rv32imc, Config.bits, Xlen.bits,
    ConstExpr.interp!, MachineData.setReg, evalBioEffects]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
  rw [bv32_setWidth_zeroExtend64, bv32_setWidth_zeroExtend64, bv32_mask_even_idem,
    bv32_signExtend_32, halu, evalRegs_rd_map]

/-- `JAL` / `C.JAL` / `C.J` datapath equivalence. -/
theorem datapath_jal (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {rd : Reg} {imm64 : Int64}
    (hop : op = .JAL rd (.int64 imm64))
    (himm : (dec.decoded_imm_j_hi ++ 0#1 : BitVec 32) = imm64.toBitVec.setWidth 32) :
    let rd? := if rd == .x0 then none else some rd
    let linkPc := (pc + BitVec.ofNat 32 sz) &&& ~~~1#32
    let tgtPc := (pc + (dec.decoded_imm_j_hi ++ 0#1 : BitVec 32)) &&& ~~~1#32
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some (tgtPc, rd?.map (fun _ => linkPc), shared) := by
  subst hop
  dsimp only [execBioDatapathOp, Operation.interp, Config.rv32imc, Config.bits, Xlen.bits,
    ConstExpr.evalBranchTarget, MachineData.setReg, evalBioEffects]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
  rw [bv32_setWidth_zeroExtend64, bv32_setWidth_zeroExtend64, bv32_add_int64_setWidth,
    bv32_mask_even_idem, himm, evalRegs_rd_map]

/-- `JALR` / `C.JR` / `C.JALR` datapath equivalence. -/
theorem datapath_jalr (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {rd rs1 : Reg} {imm64 : Int64}
    (hop : op = .JALR rd rs1 (.int64 imm64))
    (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
    (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
    (hsub : dec.aluReg.instr_sub = 0#1) :
    let rd? := if rd == .x0 then none else some rd
    let linkPc := (pc + BitVec.ofNat 32 sz) &&& ~~~1#32
    let alu := picoAluEval dec (evalRegs.get rs1) dec.decoded_imm
    let tgtPc := alu.alu_out &&& ~~~1#32
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some (tgtPc, rd?.map (fun _ => linkPc), shared) := by
  subst hop
  have halu : (picoAluEval dec (evalRegs.get rs1) dec.decoded_imm).alu_out =
      evalRegs.get rs1 + imm64.toBitVec.setWidth 32 := by
    rw [picoAluEval_add dec _ _ hadd hsub, himm]
  dsimp only [execBioDatapathOp, Operation.interp, Config.rv32imc, Config.bits, Xlen.bits,
    ConstExpr.interp!, MachineData.setReg, evalBioEffects]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
  rw [bv32_setWidth_zeroExtend64, bv32_setWidth_zeroExtend64, bv32_setWidth_zeroExtend64,
    bv32_mask_even_idem, bv32_mask_even_idem, halu, evalRegs_rd_map]

/-- Branch comparator (`alu_out_0 != 0#1`) evaluates to the exact RISC-V branch condition. -/
theorem picoAluEval_branch_cond (dec : PicoDecState) (k : PicoBranchKind)
    (a b : BitVec 32) (hfl : PicoBranchFlags dec k) :
    ((picoAluEval dec a b).alu_out_0 != 0#1) =
      match k with
      | .beq  => a == b
      | .bne  => a != b
      | .blt  => a.slt b
      | .bge  => !(a.slt b)
      | .bltu => a.ult b
      | .bgeu => !(a.ult b) := by
  rcases hfl with ⟨hbeq, hbne, _, hbge, _, hbgeu, hslt, hsltu, _, _⟩
  cases k <;>
    simp [picoAluEval, hbeq, hbne, hbge, hbgeu, hslt, hsltu,
      branchKind_beq_eq, bv1_ofBool_eq_zero_bool, bne]

/-- Branch comparator (`alu_out_0`) + next-PC equivalence for all 6 branch instructions
(`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, plus compressed `C.BEQZ`/`C.BNEZ`). -/
theorem datapath_branch (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {k : PicoBranchKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hop : op = k.toOp rs1 rs2 imm64)
    (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoBranchFlags dec k) :
    let alu := picoAluEval dec (evalRegs.get rs1) (evalRegs.get rs2)
    let nextPc :=
      if alu.alu_out_0 != 0#1 then (pc + dec.decoded_imm) &&& ~~~1#32
      else (pc + BitVec.ofNat 32 sz) &&& ~~~1#32
    execBioDatapathOp cid shared evalRegs pc op sz none =
      some (nextPc, none, shared) := by
  subst hop
  have hc := picoAluEval_branch_cond dec k (evalRegs.get rs1) (evalRegs.get rs2) hfl
  cases k <;>
  · dsimp only [PicoBranchKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits, ConstExpr.evalBranchTarget]
    dsimp only at hc
    rw [← hc]
    cases ((picoAluEval dec (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 != 0#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [evalBioEffects, Option.map]
      rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem]
    · simp only [↓reduceIte]
      dsimp only [evalBioEffects, Option.map]
      rw [bv32_setWidth_zeroExtend64, bv32_add_int64_setWidth, bv32_mask_even_idem, himm]

/-- Non-shift ALU-immediate evaluator agreement (`ADDI`, `SLTI`, `SLTIU`, `XORI`, `ORI`, `ANDI`). -/
theorem picoAluEval_aluImm_out (dec : PicoDecState) (k : PicoAluImmKind)
    (a imm : BitVec 32) (hfl : PicoAluImmFlags dec k) :
    (picoAluEval dec a imm).alu_out =
      match k with
      | .addi  => a + imm
      | .slti  => if a.slt imm then 1#32 else 0#32
      | .sltiu => if a.ult imm then 1#32 else 0#32
      | .xori  => a ^^^ imm
      | .ori   => a ||| imm
      | .andi  => a &&& imm := by
  rcases hfl with ⟨hadd, hsub, hcmp, hbeq, hbne, hbge, hbgeu, hslt, hsltu,
    hxori, hxor, hori, hor, handi, hand, hslli, hsll, hsrli, hsrl, hsrai, hsra⟩
  cases k <;>
    simp [picoAluEval, hadd, hsub, hcmp, hbeq, hbne, hbge, hbgeu, hslt, hsltu,
      hxori, hxor, hori, hor, handi, hand,
      aluImmKind_beq_eq, bv32_ofBool_setWidth]

/-- Non-shift ALU-immediate datapath equivalence (`ADDI`, `SLTI`, `SLTIU`, `XORI`, `ORI`, `ANDI`,
plus compressed `C.ADDI`/`C.ADDI4SPN`/`C.ADDI16SP`/`C.LI`/`C.ANDI`). -/
theorem datapath_aluImm (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {k : PicoAluImmKind} {rd rs1 : Reg} {imm64 : Int64}
    (hop : op = k.toOp rd rs1 imm64)
    (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoAluImmFlags dec k) :
    let rd? := if rd == .x0 then none else some rd
    let alu := picoAluEval dec (evalRegs.get rs1) dec.decoded_imm
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => alu.alu_out), shared) := by
  subst hop
  have halu := picoAluEval_aluImm_out dec k (evalRegs.get rs1) dec.decoded_imm hfl
  cases k <;>
  · dsimp only [PicoAluImmKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits, MachineData.setReg, evalBioEffects]
    simp only [ConstExpr.interp!, isFenceOp, Bool.false_eq_true, ↓reduceIte]
    dsimp only at halu
    rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, halu, evalRegs_rd_map]
    simp only [himm]
    try rfl

/-- Immediate barrel-shift evaluator agreement (`SLLI`, `SRLI`, `SRAI`). -/
theorem picoAluEval_shiftImm_out (dec : PicoDecState) (k : PicoShiftImmKind)
    (a : BitVec 32) (sh : BitVec 5) (hfl : PicoShiftImmFlags dec k) :
    (picoAluEval dec a (sh.setWidth 32)).alu_out =
      match k with
      | .slli => a <<< sh.toNat
      | .srli => a.ushiftRight sh.toNat
      | .srai => a.sshiftRight sh.toNat := by
  rcases hfl with ⟨hadd, hcmp, hxori, hxor, hori, hor, handi, hand,
    hslli, hsll, hsrli, hsrl, hsrai, hsra⟩
  have hmod : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt sh.isLt
  cases k <;>
    simp [picoAluEval, hadd, hcmp, hxori, hxor, hori, hor, handi, hand,
      hslli, hsll, hsrli, hsrl, hsrai, hsra, shiftImmKind_beq_eq, hmod]

/-- Immediate barrel-shift datapath equivalence (`SLLI`, `SRLI`, `SRAI`, plus compressed
`C.SLLI`/`C.SRLI`/`C.SRAI`). -/
theorem datapath_shiftImm (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {k : PicoShiftImmKind} {rd rs1 : Reg} {sh : BitVec 5}
    (hop : op = k.toOp rd rs1 sh.toNat)
    (hsh : dec.decoded_rs2 = sh)
    (hfl : PicoShiftImmFlags dec k) :
    let rd? := if rd == .x0 then none else some rd
    let alu := picoAluEval dec (evalRegs.get rs1) (dec.decoded_rs2.setWidth 32)
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => alu.alu_out), shared) := by
  subst hop
  have halu := picoAluEval_shiftImm_out dec k (evalRegs.get rs1) sh hfl
  have hdec : decide (sh.toNat < 32) = true := decide_eq_true sh.isLt
  cases k <;>
  · dsimp only [PicoShiftImmKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [hdec]
    dsimp only [MachineData.setReg, evalBioEffects]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    dsimp only at halu
    rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, hsh, halu, evalRegs_rd_map]

/-- Register-register ALU & barrel-shift evaluator agreement (`ADD..AND`). -/
theorem picoAluEval_aluReg_out (dec : PicoDecState) (k : PicoAluRegKind)
    (a b : BitVec 32) (hfl : PicoAluRegFlags dec k) :
    (picoAluEval dec a b).alu_out =
      match k with
      | .add  => a + b
      | .sub  => a - b
      | .sll  => a <<< (b.toNat % 32)
      | .slt  => if a.slt b then 1#32 else 0#32
      | .sltu => if a.ult b then 1#32 else 0#32
      | .xor  => a ^^^ b
      | .srl  => a.ushiftRight (b.toNat % 32)
      | .sra  => a.sshiftRight (b.toNat % 32)
      | .or   => a ||| b
      | .and  => a &&& b := by
  rcases hfl with ⟨hadd, hsub, hcmp, hbeq, hbne, hbge, hbgeu, hslt, hsltu,
    hxori, hxor, hori, hor, handi, hand, hslli, hsll, hsrli, hsrl, hsrai, hsra⟩
  cases k <;>
    simp [picoAluEval, hadd, hsub, hcmp, hbeq, hbne, hbge, hbgeu, hslt, hsltu,
      hxori, hxor, hori, hor, handi, hand, hslli, hsll, hsrli, hsrl, hsrai, hsra,
      aluRegKind_beq_eq, bv32_ofBool_setWidth]

/-- Register-register ALU & barrel-shift datapath equivalence (`ADD`, `SUB`, `SLL`, `SLT`,
`SLTU`, `XOR`, `SRL`, `SRA`, `OR`, `AND`, plus compressed `C.MV`/`C.ADD`/`C.SUB..C.AND`). -/
theorem datapath_aluReg (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {dec : PicoDecState} {op : Operation}
    {k : PicoAluRegKind} {rd rs1 rs2 : Reg}
    (hop : op = k.toOp rd rs1 rs2)
    (hfl : PicoAluRegFlags dec k) :
    let rd? := if rd == .x0 then none else some rd
    let alu := picoAluEval dec (evalRegs.get rs1) (evalRegs.get rs2)
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => alu.alu_out), shared) := by
  subst hop
  have halu := picoAluEval_aluReg_out dec k (evalRegs.get rs1) (evalRegs.get rs2) hfl
  cases k <;>
  · dsimp only [PicoAluRegKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits, MachineData.setReg, evalBioEffects]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    dsimp only at halu
    rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, halu, evalRegs_rd_map]

/-- `Zmmul` (`MUL`, `MULH`, `MULHSU`, `MULHU`) datapath equivalence connecting S3's
`PicoFastMul.mulKindSpec` directly to `BioIsa.Step.execBioDatapathOp`. -/
theorem datapath_mul (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) {op : Operation}
    {k : MulKind} {rd rs1 rs2 : Reg}
    (hop : op = mulKindToOp k rd rs1 rs2) :
    let rd? := if rd == .x0 then none else some rd
    let prod := mulKindSpec k (evalRegs.get rs1) (evalRegs.get rs2)
    execBioDatapathOp cid shared evalRegs pc op sz rd? =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, rd?.map (fun _ => prod), shared) := by
  subst hop
  cases k <;>
  · dsimp only [mulKindToOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits, MachineData.setReg, evalBioEffects]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, evalRegs_rd_map,
      picoFastMul_mulKindSpec_eq_kraken]

/-- Canonical `FENCE` (`rd = x0`, as guaranteed by `bioRefinableInstr`) datapath equivalence. -/
theorem datapath_fence (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) (pred succ : BitVec 4) :
    execBioDatapathOp cid shared evalRegs pc (.FENCE pred succ) sz none =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none, shared) := by
  dsimp only [execBioDatapathOp, Operation.interp, Config.rv32imc, Config.bits, Xlen.bits,
    evalBioEffects, Option.map]
  rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem]

/-! ## 3. Memory Load & Store Datapath Bridges (Aligned & Misaligned `E6`) -/

/-- `mem_wordsize` selected by `Fsm.fsmExecMemEval` for load kind `k`. -/
@[expose] def loadWordsize : PicoLoadKind → BitVec 2
  | .lb | .lbu => 2#2
  | .lh | .lhu => 1#2
  | .lw        => 0#2

/-- `mem_wordsize` selected by `Fsm.fsmExecMemEval` for store kind `k`. -/
@[expose] def storeWordsize : PicoStoreKind → BitVec 2
  | .sb => 2#2
  | .sh => 1#2
  | .sw => 0#2

/-- Sign/zero extension applied by `Fsm.fsmExecMemEval` (`lVal`) to `mem_rdata_word` for load `k`.
-/
@[expose] def picoLoadExtend (k : PicoLoadKind) (w : BitVec 32) : BitVec 32 :=
  match k with
  | .lb        => (w.extractLsb' 0 8).signExtend 32
  | .lh        => (w.extractLsb' 0 16).signExtend 32
  | .lw | .lbu | .lhu => w

private theorem memComb_rByte_eq_bioReadByte (cid : CoreId) (shared : BioSharedState)
    (addr : BitVec 32) :
    let rdata := bioReadWord32 cid shared addr
    let rByte :=
      if (addr.extractLsb' 0 2).extractLsb' 1 1 != 0#1 then
        if (addr.extractLsb' 0 2).extractLsb' 0 1 != 0#1 then rdata.extractLsb' 24 8
        else rdata.extractLsb' 16 8
      else
        if (addr.extractLsb' 0 2).extractLsb' 0 1 != 0#1 then rdata.extractLsb' 8 8
        else rdata.extractLsb' 0 8
    rByte = bioReadByte cid shared addr := by
  dsimp only [bioReadByte]
  rcases QuartzSimp.bv2_cases (addr.extractLsb' 0 2) with h | h | h | h <;> rw [h] <;> rfl

private theorem memComb_rHalf_eq_bioReadHalf (cid : CoreId) (shared : BioSharedState)
    (addr : BitVec 32) :
    let rdata := bioReadWord32 cid shared addr
    let rHalf :=
      if addr.extractLsb' 1 1 != 0#1 then rdata.extractLsb' 16 16 else rdata.extractLsb' 0 16
    rHalf = bioReadHalf cid shared addr := by
  dsimp only [bioReadHalf]
  have h1 : (addr.extractLsb' 1 1 != 0#1) = addr.getLsbD 1 := by
    rw [QuartzSimp.bv1_extract_eq_ofBool, QuartzSimp.bv1_ofBool_ne_zero]
  rw [h1]

/-- Exact equivalence between `MemIf.memCombEval.mem_rdata_word` + `picoLoadExtend` and
`BioIsa.Memory` load operations (`bioReadByte`, `bioReadHalf`, `bioReadWord32`). -/
theorem memComb_load_val_eq (cid : CoreId) (shared : BioSharedState)
    (inp : MemCombIn) (k : PicoLoadKind)
    (hws : inp.mem.mem_wordsize = loadWordsize k)
    (hrd : inp.mem_rdata = bioReadWord32 cid shared inp.reg_op1) :
    picoLoadExtend k (memCombEval inp).mem_rdata_word =
      match k with
      | .lb  => (bioReadByte cid shared inp.reg_op1).signExtend 32
      | .lh  => (bioReadHalf cid shared inp.reg_op1).signExtend 32
      | .lw  => bioReadWord32 cid shared inp.reg_op1
      | .lbu => (bioReadByte cid shared inp.reg_op1).zeroExtend 32
      | .lhu => (bioReadHalf cid shared inp.reg_op1).zeroExtend 32 := by
  have hb := memComb_rByte_eq_bioReadByte cid shared inp.reg_op1
  have hh := memComb_rHalf_eq_bioReadHalf cid shared inp.reg_op1
  cases k with
  | lb =>
    simp only [picoLoadExtend, memCombEval, hws, loadWordsize, hrd]
    dsimp only at hb
    rw [hb, BitVec.cast_eq]
    exact congrArg (BitVec.signExtend 32) (extract_append_lo 0#24 _)
  | lh =>
    simp only [picoLoadExtend, memCombEval, hws, loadWordsize, hrd]
    dsimp only at hh
    rw [hh, BitVec.cast_eq]
    exact congrArg (BitVec.signExtend 32) (extract_append_lo 0#16 _)
  | lw =>
    simp [picoLoadExtend, memCombEval, hws, loadWordsize, hrd]
  | lbu =>
    simp only [picoLoadExtend, memCombEval, hws, loadWordsize, hrd]
    dsimp only at hb
    rw [hb, BitVec.cast_eq]
    exact bv32_app_zero24 _
  | lhu =>
    simp only [picoLoadExtend, memCombEval, hws, loadWordsize, hrd]
    dsimp only at hh
    rw [hh, BitVec.cast_eq]
    exact bv32_app_zero16 _

/-- Complete `LB`/`LH`/`LW`/`LBU`/`LHU` datapath equivalence (including both aligned accesses
via `Operation.interp .rv32imc` and misaligned accesses via `execMisalignedFallback`, `E6`). -/
theorem datapath_load (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) (inp : MemCombIn)
    {op : Operation} {k : PicoLoadKind} {rd rs1 : Reg} {imm64 : Int64}
    (hop : op = k.toOp rd rs1 imm64)
    (haddr : inp.reg_op1 = evalRegs.get rs1 + imm64.toBitVec.setWidth 32)
    (hws : inp.mem.mem_wordsize = loadWordsize k)
    (hrd : inp.mem_rdata = bioReadWord32 cid shared inp.reg_op1) :
    let rd? := if rd == .x0 then none else some rd
    let lVal := picoLoadExtend k (memCombEval inp).mem_rdata_word
    ∃ wbVal?,
      execBioDatapathOp cid shared evalRegs pc op sz rd? =
        some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, wbVal?, shared) ∧
      (∀ r, rd? = some r → wbVal? = some lVal) := by
  subst hop
  let lVal := picoLoadExtend k (memCombEval inp).mem_rdata_word
  have hlv := memComb_load_val_eq cid shared inp k hws hrd
  rw [haddr] at hlv
  cases k with
  | lb =>
    refine ⟨(if rd == .x0 then none else some rd).map (fun _ => lVal), ?_, ?_⟩
    · dsimp only [PicoLoadKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
        Config.bits, Xlen.bits]
      rw [evalBioEffects_load_empty]
      dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, MachineData.setReg,
        evalBioEffects]
      simp only [isAligned_W8, Bool.not_true, Bool.false_eq_true, beq_self_eq_true,
        isFenceOp, ↓reduceIte]
      rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv8_setWidth_zeroExtend,
        evalRegs_rd_map]
      exact congrArg (fun x => some (_, Option.map (fun _ => x) _, _)) hlv.symm
    · intro r hr; rw [hr]; rfl
  | lbu =>
    refine ⟨(if rd == .x0 then none else some rd).map (fun _ => lVal), ?_, ?_⟩
    · dsimp only [PicoLoadKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
        Config.bits, Xlen.bits]
      rw [evalBioEffects_load_empty]
      dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, MachineData.setReg,
        evalBioEffects]
      simp only [isAligned_W8, Bool.not_true, Bool.false_eq_true, beq_self_eq_true,
        isFenceOp, ↓reduceIte]
      rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv8_setWidth_zeroExtend,
        evalRegs_rd_map]
      exact congrArg (fun x => some (_, Option.map (fun _ => x) _, _)) hlv.symm
    · intro r hr; rw [hr]; rfl
  | lh =>
    dsimp only [PicoLoadKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_load_empty]
    cases (!isAligned .W16 _)
    · refine ⟨(if rd == .x0 then none else some rd).map (fun _ => lVal), ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, MachineData.setReg,
          evalBioEffects]
        have h16_8 : (16 == 8) = false := rfl
        simp only [h16_8, beq_self_eq_true, isFenceOp, Bool.false_eq_true, ↓reduceIte]
        rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv16_setWidth_zeroExtend,
          evalRegs_rd_map]
        exact congrArg (fun x => some (_, Option.map (fun _ => x) _, _)) hlv.symm
      · intro r hr; rw [hr]; rfl
    · refine ⟨some lVal, ?_, fun _ _ => rfl⟩
      simp only [↓reduceIte]
      dsimp only [execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      exact congrArg (fun x => some (_, some x, _)) hlv.symm
  | lhu =>
    dsimp only [PicoLoadKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_load_empty]
    cases (!isAligned .W16 _)
    · refine ⟨(if rd == .x0 then none else some rd).map (fun _ => lVal), ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, MachineData.setReg,
          evalBioEffects]
        have h16_8 : (16 == 8) = false := rfl
        simp only [h16_8, beq_self_eq_true, isFenceOp, Bool.false_eq_true, ↓reduceIte]
        rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv16_setWidth_zeroExtend,
          evalRegs_rd_map]
        exact congrArg (fun x => some (_, Option.map (fun _ => x) _, _)) hlv.symm
      · intro r hr; rw [hr]; rfl
    · refine ⟨some lVal, ?_, fun _ _ => rfl⟩
      simp only [↓reduceIte]
      dsimp only [execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      exact congrArg (fun x => some (_, some x, _)) hlv.symm
  | lw =>
    dsimp only [PicoLoadKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_load_empty]
    cases (!isAligned .W32 _)
    · refine ⟨(if rd == .x0 then none else some rd).map (fun _ => lVal), ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, MachineData.setReg,
          evalBioEffects]
        have h32_8 : (32 == 8) = false := rfl
        have h32_16 : (32 == 16) = false := rfl
        simp only [h32_8, h32_16, isFenceOp, Bool.false_eq_true, ↓reduceIte]
        rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv32_signExtend_32,
          bv_setWidth_self, evalRegs_rd_map]
        exact congrArg (fun x => some (_, Option.map (fun _ => x) _, _)) hlv.symm
      · intro r hr; rw [hr]; rfl
    · refine ⟨some lVal, ?_, fun _ _ => rfl⟩
      simp only [↓reduceIte]
      dsimp only [execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      exact congrArg (fun x => some (_, some x, _)) hlv.symm

/-- Exact equivalence between `MemIf.memCombEval`'s `(mem_la_wdata, mem_la_wstrb)` and
`BioIsa.Memory`'s `bioWriteByte`/`bioWriteHalf`/`bioWriteWord32`. -/
theorem memComb_store_eq (cid : CoreId) (shared : BioSharedState)
    (inp : MemCombIn) (k : PicoStoreKind)
    (hws : inp.mem.mem_wordsize = storeWordsize k) :
    let mc := memCombEval inp
    bioWriteMasked cid shared inp.reg_op1 mc.mem_la_wdata mc.mem_la_wstrb =
      match k with
      | .sb => bioWriteByte cid shared inp.reg_op1 (inp.reg_op2.setWidth 8)
      | .sh => bioWriteHalf cid shared inp.reg_op1 (inp.reg_op2.setWidth 16)
      | .sw => bioWriteWord32 cid shared inp.reg_op1 inp.reg_op2 := by
  cases k with
  | sb =>
    simp only [memCombEval, hws, storeWordsize, bioWriteByte]
    have hsw : inp.reg_op2.extractLsb' 0 8 = inp.reg_op2.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    have hln : ((inp.reg_op1.extractLsb' 0 2).setWidth 4).toNat =
        (inp.reg_op1.extractLsb' 0 2).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
      omega
    simp only [BitVec.cast_eq, hsw, hln]
    rfl
  | sh =>
    simp only [memCombEval, hws, storeWordsize, bioWriteHalf]
    have hsw : inp.reg_op2.extractLsb' 0 16 = inp.reg_op2.setWidth 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    have h1 : (inp.reg_op1.extractLsb' 1 1 != 0#1) = inp.reg_op1.getLsbD 1 := by
      rw [QuartzSimp.bv1_extract_eq_ofBool, QuartzSimp.bv1_ofBool_ne_zero]
    simp only [BitVec.cast_eq, hsw, h1]
    rfl
  | sw =>
    simp [memCombEval, hws, storeWordsize, bioWriteWord32]

/-- Complete `SB`/`SH`/`SW` datapath equivalence (including both aligned and misaligned `E6`
stores). -/
theorem datapath_store (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc : BitVec 32) (sz : Nat) (inp : MemCombIn)
    {op : Operation} {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hop : op = k.toOp rs1 rs2 imm64)
    (haddr : inp.reg_op1 = evalRegs.get rs1 + imm64.toBitVec.setWidth 32)
    (hdata : inp.reg_op2 = evalRegs.get rs2)
    (hws : inp.mem.mem_wordsize = storeWordsize k) :
    let mc := memCombEval inp
    execBioDatapathOp cid shared evalRegs pc op sz none =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none,
            bioWriteMasked cid shared inp.reg_op1 mc.mem_la_wdata mc.mem_la_wstrb) := by
  subst hop
  have hst := memComb_store_eq cid shared inp k hws
  rw [haddr, hdata] at hst
  cases k with
  | sb =>
    dsimp only [PicoStoreKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_store_empty]
    dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, evalBioEffects, Option.map]
    simp only [isAligned_W8, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv_setWidth_self, haddr, hst]
  | sh =>
    dsimp only [PicoStoreKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_store_empty]
    cases (!isAligned .W16 _)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, evalBioEffects, Option.map]
      have h16_8 : (16 == 8) = false := rfl
      simp only [h16_8, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv_setWidth_self, haddr, hst]
    · simp only [↓reduceIte]
      dsimp only [execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      rw [haddr, hst]
  | sw =>
    dsimp only [PicoStoreKind.toOp, execBioDatapathOp, Operation.interp, Config.rv32imc,
      Config.bits, Xlen.bits]
    rw [evalBioEffects_store_empty]
    cases (!isAligned .W32 _)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [MemExpr.eval, ConstExpr.interp!, MemWidth.bits, evalBioEffects, Option.map]
      have h32_8 : (32 == 8) = false := rfl
      have h32_16 : (32 == 16) = false := rfl
      simp only [h32_8, h32_16, Bool.false_eq_true, ↓reduceIte]
      rw [bv32_setWidth_zeroExtend64, bv32_mask_even_idem, bv_setWidth_self, bv_setWidth_self,
        haddr, hst]
    · simp only [↓reduceIte]
      dsimp only [execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      rw [haddr, hst]

/-! ## 4. S3 `PicoRegsBio` ↔ `BioIsa` Register-File & Device-Port Bridge -/

/-- Abstract `BioRegs` (`x1..x15`) extracted from `picorv32_regs_bio.regs` (using S3's inverted
index `readReg regs i = regs[15 - i]`). -/
@[expose] def absBioRegs (regs : QVec (BitVec 32) 15) : BioRegs :=
  { X1  := readReg regs 1#4,  X2  := readReg regs 2#4,  X3  := readReg regs 3#4
  , X4  := readReg regs 4#4,  X5  := readReg regs 5#4,  X6  := readReg regs 6#4
  , X7  := readReg regs 7#4,  X8  := readReg regs 8#4,  X9  := readReg regs 9#4
  , X10 := readReg regs 10#4, X11 := readReg regs 11#4, X12 := readReg regs 12#4
  , X13 := readReg regs 13#4, X14 := readReg regs 14#4, X15 := readReg regs 15#4 }

/-- `absBioRegs` lookup equals `readReg` for every `r ∈ x0..x15`. -/
theorem absBioRegs_get (regs : QVec (BitVec 32) 15) (r : Reg) (hr : r.toNat < 16) :
    (absBioRegs regs).get r = readReg regs (r.toBitVec5.extractLsb' 0 4) := by
  cases r
  · exact (readReg_zero regs).symm
  all_goals first | rfl | exact absurd hr (by decide)

/-- `absBioRegs` commutes with `writeReg` for every `r ∈ x0..x15`. -/
theorem absBioRegs_writeReg (regs : QVec (BitVec 32) 15) (r : Reg) (hr : r.toNat < 16)
    (v : BitVec 32) :
    absBioRegs (writeReg regs (r.toBitVec5.extractLsb' 0 4) v) = (absBioRegs regs).set r v := by
  apply BioRegs.ext
  intro r' hr'
  rw [absBioRegs_get _ r' hr']
  by_cases h0 : r = .x0
  · subst h0
    rw [BioRegs.set_x0, absBioRegs_get _ r' hr']
    exact congrArg (fun x => readReg x _) (writeReg_zero regs v)
  · by_cases heq : r = r'
    · subst heq
      rw [BioRegs.get_set_same _ h0 hr' v]
      have hne0 : r.toBitVec5.extractLsb' 0 4 ≠ 0#4 := by
        cases r
        · exact absurd rfl h0
        all_goals first | decide | exact absurd hr (by decide)
      exact readReg_writeReg_same regs _ hne0 v
    · rw [BioRegs.get_set_of_ne _ heq v, absBioRegs_get _ r' hr']
      have hne4 : r.toBitVec5.extractLsb' 0 4 ≠ r'.toBitVec5.extractLsb' 0 4 := by
        intro he
        apply heq
        cases r <;> cases r' <;>
          first | rfl | exact absurd hr (by decide) | exact absurd hr' (by decide) |
                  exact absurd he (by decide)
      exact readReg_writeReg_other regs _ _ hne4 v

/-- Architectural wiring of the external BIO device inputs into `PicoRegsBioIn`. -/
@[expose] def RegsBioEnvWired (cid : CoreId) (shared : BioSharedState) (env : BioCoreEnv)
    (inp : PicoRegsBioIn) : Prop :=
  inp.regfifo_rdata_0 = (shared.fifos.get ⟨0, by decide⟩).peek ∧
  inp.regfifo_rdata_1 = (shared.fifos.get ⟨1, by decide⟩).peek ∧
  inp.regfifo_rdata_2 = (shared.fifos.get ⟨2, by decide⟩).peek ∧
  inp.regfifo_rdata_3 = (shared.fifos.get ⟨3, by decide⟩).peek ∧
  inp.gpio_pins = shared.gpio.visibleInPins ∧
  inp.aggregated_events = shared.aggregatedEvents ∧
  inp.core_id = BitVec.ofNat 2 cid.val ∧
  inp.clk_count = env.clkCount

/-- Exact agreement between S3's `picoRegsBioLookup` and `BioIsa.Step.readBioReg` across all 32
register indices `x0..x31` (GPRs `x0..x15` and BIO devices `x16..x31`). -/
theorem picoRegsBioLookup_eq_readBioReg (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hregs : absBioRegs rst.regs = core.regs)
    (hgm : rst.gpio_mask = core.gpioMask)
    (hem : rst.event_mask = core.eventMask)
    (hwired : RegsBioEnvWired cid shared env inp)
    (r : Reg) :
    picoRegsBioLookup rst inp ((0#1 ++ r.toBitVec5).cast (by decide)) =
      readBioReg cid core shared env r := by
  rcases hwired with ⟨hf0, hf1, hf2, hf3, hgp, hev, hcid, hcc⟩
  cases r with
  | x0 => exact readReg_zero rst.regs
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [readBioReg]
    rw [← hregs]; rfl
  | x16 => exact hf0
  | x17 => exact hf1
  | x18 => exact hf2
  | x19 => exact hf3
  | x20 => rfl
  | x21 => exact hgp
  | x22 | x23 | x24 | x25 => rfl
  | x26 => exact hgm
  | x27 => exact hem
  | x28 | x29 => rfl
  | x30 => exact hev
  | x31 =>
    show inp.core_id ++ inp.clk_count = BitVec.ofNat 2 cid.val ++ env.clkCount
    rw [hcid, hcc]

/-- Exact agreement between S3's `regfifo_rd` output and `BioIsa.Decode.bioFifoRdMask`
(faithfully preserving E3 `raddr2` clobber when `raddr1 == raddr2 ∈ x16..x19` and `ren2 = false`).
-/
theorem picoRegsBio_regfifo_rd_eq_bioFifoRdMask (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (d : DecodedBioInstr)
    (hra1 : inp.raddr1 = (0#1 ++ d.raddr1.toBitVec5).cast (by decide))
    (hra2 : inp.raddr2 = (0#1 ++ d.raddr2.toBitVec5).cast (by decide))
    (hr1 : inp.ren1 = BitVec.ofBool d.ren1)
    (hr2 : inp.ren2 = BitVec.ofBool d.ren2) :
    (picoRegsBioEvalOut rst inp).regfifo_rd = bioFifoRdMask d := by
  dsimp only [picoRegsBioEvalOut, bioFifoRdMask]
  rw [hra1, hra2, hr1, hr2]
  generalize d.raddr1 = r1
  generalize d.raddr2 = r2
  generalize d.ren1 = e1
  generalize d.ren2 = e2
  cases e1 <;> cases e2 <;>
  · cases r1 <;> cases r2 <;> rfl

/-- Exact agreement between S3's `quanta_rd` condition (`raddr1 == 20 ∨ raddr2 == 20`) and
`BioIsa.Decode.bioQuantaRd` (`E2`). -/
theorem picoRegsBio_quantaRd_eq_bioQuantaRd (d : DecodedBioInstr) :
    ((((0#1 ++ d.raddr1.toBitVec5).cast (by decide) : BitVec 6) == 20#6) ||
     (((0#1 ++ d.raddr2.toBitVec5).cast (by decide) : BitVec 6) == 20#6)) = bioQuantaRd d := by
  unfold bioQuantaRd
  have h1 : ∀ r : Reg,
      (((0#1 ++ r.toBitVec5).cast (by decide) : BitVec 6) == 20#6) = (r == .x20) := by
    intro r; cases r <;> rfl
  rw [h1, h1]

/-- Exact agreement between S3's `stalling_for_event` output and `BioIsa.Step.checkReadBlock`'s
event-stall condition (`E7`). -/
theorem picoRegsBio_stalling_for_event_eq_bioEvent (core : BioCoreState)
    (shared : BioSharedState)
    (rst : PicoRegsBioState) (inp : PicoRegsBioIn) (d : DecodedBioInstr)
    (hem : rst.event_mask = core.eventMask)
    (hev : inp.aggregated_events = shared.aggregatedEvents)
    (hra1 : inp.raddr1 = (0#1 ++ d.raddr1.toBitVec5).cast (by decide))
    (hra2 : inp.raddr2 = (0#1 ++ d.raddr2.toBitVec5).cast (by decide))
    (hr1 : inp.ren1 = BitVec.ofBool d.ren1)
    (hr2 : inp.ren2 = BitVec.ofBool d.ren2) :
    ((picoRegsBioEvalOut rst inp).stalling_for_event != 0#1) =
      (bioEventRd d && (core.eventMask != 0#32) &&
        ((core.eventMask &&& shared.aggregatedEvents) == 0#32)) := by
  have h30 : ∀ r : Reg,
      (((0#1 ++ r.toBitVec5).cast (by decide) : BitVec 6) == 30#6) = (r == .x30) := by
    intro r; cases r <;> rfl
  simp only [picoRegsBioEvalOut, bioEventRd, hem, hev, hra1, hra2, hr1, hr2, h30,
    QuartzSimp.bv1_ofBool_ne_zero]
  cases ((core.eventMask &&& shared.aggregatedEvents) == 0#32) <;>
    cases (core.eventMask != 0#32) <;>
    cases ((d.ren1 && (d.raddr1 == .x30)) || (d.ren2 && (d.raddr2 == .x30))) <;> rfl

/-- Shared-state side effects of committing `PicoRegsBioOut`'s write strobes in `bio_bdma.sv`
(single-core non-contested cycle: FIFO pushes, GPIO set/clr, GPDIR set/clr, event set/clr). -/
@[expose] def applyHwWriteOutputs (shared : BioSharedState) (out : PicoRegsBioOut) :
    BioSharedState :=
  let pushIf (fs : Vec4 BioFifo) (fid : FifoId) : Vec4 BioFifo :=
    if out.regfifo_wr.getLsbD fid.val then fs.set fid ((fs.get fid).push out.regfifo_wdata) else fs
  let fs0 := pushIf shared.fifos ⟨0, by decide⟩
  let fs1 := pushIf fs0 ⟨1, by decide⟩
  let fs2 := pushIf fs1 ⟨2, by decide⟩
  let fs3 := pushIf fs2 ⟨3, by decide⟩
  let gpioOut' :=
    let g1 := if out.gpio_set_valid != 0#1 then shared.gpio.out ||| out.gpio_set
              else shared.gpio.out
    if out.gpio_clr_valid != 0#1 then g1 &&& ~~~out.gpio_clr else g1
  let gpioDir' :=
    let d1 := if out.gpdir_set_valid != 0#1 then shared.gpio.dir ||| out.gpdir_set
              else shared.gpio.dir
    if out.gpdir_clr_valid != 0#1 then d1 &&& ~~~out.gpdir_clr else d1
  let gpio1 :=
    if (out.gpio_set_valid != 0#1) || (out.gpio_clr_valid != 0#1) then
      shared.gpio.withOut gpioOut'
    else shared.gpio
  let gpio2 :=
    if (out.gpdir_set_valid != 0#1) || (out.gpdir_clr_valid != 0#1) then
      gpio1.withDir gpioDir'
    else gpio1
  let ev1 := if out.event_set_valid != 0#1 then shared.eventBits ||| out.event_set
             else shared.eventBits
  let ev2 := if out.event_clr_valid != 0#1 then ev1 &&& ~~~out.event_clr else ev1
  { shared with fifos := fs3, gpio := gpio2, eventBits := ev2 }

private theorem gpio_x21_masked_eq (old m wd : BitVec 32) :
    (old ||| (m &&& wd)) &&& ~~~(m &&& ~~~wd) = (old &&& ~~~m) ||| (wd &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases old.getLsbD i <;> cases m.getLsbD i <;> cases wd.getLsbD i <;> rfl

private theorem picoRegsBio_write_strobes (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (rd : Reg)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide)) :
    let out := picoRegsBioEvalOut rst inp
    out.regfifo_wr.getLsbD 0 = (rd == .x16) ∧
    out.regfifo_wr.getLsbD 1 = (rd == .x17) ∧
    out.regfifo_wr.getLsbD 2 = (rd == .x18) ∧
    out.regfifo_wr.getLsbD 3 = (rd == .x19) ∧
    (out.gpio_set_valid != 0#1) = ((rd == .x21) || (rd == .x22)) ∧
    (out.gpio_clr_valid != 0#1) = ((rd == .x21) || (rd == .x23)) ∧
    (out.gpdir_set_valid != 0#1) = (rd == .x24) ∧
    (out.gpdir_clr_valid != 0#1) = (rd == .x25) ∧
    (out.event_set_valid != 0#1) = (rd == .x28) ∧
    (out.event_clr_valid != 0#1) = (rd == .x29) := by
  dsimp only [picoRegsBioEvalOut]
  rw [hwen, hwa]
  cases rd <;> decide

private theorem picoRegsBio_quanta_halt_write (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (rd : Reg)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide))
    (hr1 : inp.raddr1 ≠ 20#6) (hr2 : inp.raddr2 ≠ 20#6) :
    ((picoRegsBioEvalOut rst inp).quanta_halt != 0#1) = (rd == .x20) := by
  have hb1 : (inp.raddr1 == 20#6) = false := beq_false_of_ne hr1
  have hb2 : (inp.raddr2 == 20#6) = false := beq_false_of_ne hr2
  dsimp only [picoRegsBioEvalOut]
  rw [hwen, hwa, hb1, hb2]
  cases rd <;> decide

private theorem picoRegsBio_evalNext_regs_eq (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (rd : Reg) (wdata : BitVec 32)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide))
    (hwd : inp.wdata = wdata) :
    (picoRegsBioEvalNext rst inp).regs =
      if rd != .x0 && decide (rd.toNat < 16) then
        writeReg rst.regs (rd.toBitVec5.extractLsb' 0 4) wdata
      else rst.regs := by
  dsimp only [picoRegsBioEvalNext]
  rw [hwen, hwa, hwd]
  cases rd with
  | x0 => rfl
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31 =>
    rfl

private theorem picoRegsBio_evalNext_masks_eq (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    (rd : Reg) (wdata : BitVec 32)
    (hrst : inp.reset_n = 1#1)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide))
    (hwd : inp.wdata = wdata) :
    (picoRegsBioEvalNext rst inp).gpio_mask = (if rd == .x26 then wdata else rst.gpio_mask) ∧
    (picoRegsBioEvalNext rst inp).event_mask = (if rd == .x27 then wdata else rst.event_mask) := by
  dsimp only [picoRegsBioEvalNext]
  rw [hrst, hwen, hwa, hwd]
  cases rd <;> exact ⟨rfl, rfl⟩

/-- Exact equivalence between stepping `PicoRegsBio` (`picoRegsBioEvalNext` + `applyHwWriteOutputs`)
on writeback to `rd : Reg` and `BioIsa.Step.applyDeviceWrite` across all 32 registers `x0..x31`.
-/
theorem picoRegsBio_write_eq_applyDeviceWrite (core : BioCoreState) (shared : BioSharedState)
    (rst : PicoRegsBioState) (inp : PicoRegsBioIn) (rd : Reg) (wdata : BitVec 32)
    (hregs : absBioRegs rst.regs = core.regs)
    (hgm : rst.gpio_mask = core.gpioMask)
    (hem : rst.event_mask = core.eventMask)
    (hrst : inp.reset_n = 1#1)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide))
    (hwd : inp.wdata = wdata) :
    let rst' := picoRegsBioEvalNext rst inp
    let out  := picoRegsBioEvalOut rst inp
    let res  := applyDeviceWrite core shared rd wdata
    absBioRegs rst'.regs = res.1.regs ∧
    rst'.gpio_mask = res.1.gpioMask ∧
    rst'.event_mask = res.1.eventMask ∧
    applyHwWriteOutputs shared out = res.2 := by
  have ⟨hw0, hw1, hw2, hw3, hgs, hgc, hds, hdc, hes, hec⟩ :=
    picoRegsBio_write_strobes rst inp rd hwen hwa
  have hregsNext := picoRegsBio_evalNext_regs_eq rst inp rd wdata hwen hwa hwd
  have ⟨hgmNext, hemNext⟩ := picoRegsBio_evalNext_masks_eq rst inp rd wdata hrst hwen hwa hwd
  have hwdOut : (picoRegsBioEvalOut rst inp).regfifo_wdata = wdata := hwd
  have hgsD : (picoRegsBioEvalOut rst inp).gpio_set = core.gpioMask &&& wdata := by
    dsimp only [picoRegsBioEvalOut]; rw [hgm, hwd]
  have hgcD : (picoRegsBioEvalOut rst inp).gpio_clr = core.gpioMask &&& ~~~wdata := by
    dsimp only [picoRegsBioEvalOut]; rw [hgm, hwd]
  have hdsD : (picoRegsBioEvalOut rst inp).gpdir_set = core.gpioMask &&& wdata := by
    dsimp only [picoRegsBioEvalOut]; rw [hgm, hwd]
  have hdcD : (picoRegsBioEvalOut rst inp).gpdir_clr = core.gpioMask &&& wdata := by
    dsimp only [picoRegsBioEvalOut]; rw [hgm, hwd]
  have hesD : (picoRegsBioEvalOut rst inp).event_set = wdata.extractLsb' 0 24 := by
    dsimp only [picoRegsBioEvalOut]; rw [hwd]
  have hecD : (picoRegsBioEvalOut rst inp).event_clr = wdata.extractLsb' 0 24 := by
    dsimp only [picoRegsBioEvalOut]; rw [hwd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hregsNext]
    cases rd with
    | x0 => exact hregs
    | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
      dsimp only [applyDeviceWrite]
      rw [← hregs]
      exact absBioRegs_writeReg rst.regs _ (by decide) wdata
    | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29
    | x30 | x31 =>
      exact hregs
  · rw [hgmNext, hgm]
    cases rd <;> rfl
  · rw [hemNext, hem]
    cases rd <;> rfl
  · dsimp only [applyHwWriteOutputs]
    rw [hw0, hw1, hw2, hw3, hgs, hgc, hds, hdc, hes, hec]
    cases rd with
    | x16 | x17 | x18 | x19 =>
      rw [hwdOut]; rfl
    | x21 =>
      rw [hgsD, hgcD]
      dsimp only [applyDeviceWrite]
      simp only [reg_beq_eq, decide_true, decide_false, reduceCtorEq, Bool.or_true,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [gpio_x21_masked_eq]
    | x22 =>
      rw [hgsD]; rfl
    | x23 =>
      rw [hgcD]; rfl
    | x24 =>
      rw [hdsD]; rfl
    | x25 =>
      rw [hdcD]; rfl
    | x28 =>
      rw [hesD]; rfl
    | x29 =>
      rw [hecD]; rfl
    | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
    | x20 | x26 | x27 | x30 | x31 =>
      rfl

/-- Hardware writeback stall condition in `bio_bdma.sv` lines 695-702 (for `quantaRd = false`). -/
@[expose] def hwWriteStall (shared : BioSharedState) (env : BioCoreEnv)
    (out : PicoRegsBioOut) : Bool :=
  (out.regfifo_wr.getLsbD 0 && !(shared.fifos.get ⟨0, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 1 && !(shared.fifos.get ⟨1, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 2 && !(shared.fifos.get ⟨2, by decide⟩).writable) ||
  (out.regfifo_wr.getLsbD 3 && !(shared.fifos.get ⟨3, by decide⟩).writable) ||
  ((out.quanta_halt != 0#1) && !env.quantum)

/-- Exact agreement between `hwWriteStall` and `(BioIsa.Step.checkWriteBlock shared env rd).isSome`
when `raddr1 ≠ x20` and `raddr2 ≠ x20` (as guaranteed by `bioRefinableInstr`). -/
theorem hwWriteStall_eq_checkWriteBlock (shared : BioSharedState) (env : BioCoreEnv)
    (rst : PicoRegsBioState) (inp : PicoRegsBioIn) (rd : Reg)
    (hwen : inp.wen = BitVec.ofBool (rd != .x0))
    (hwa : inp.waddr = (0#1 ++ rd.toBitVec5).cast (by decide))
    (hr1 : inp.raddr1 ≠ 20#6) (hr2 : inp.raddr2 ≠ 20#6) :
    hwWriteStall shared env (picoRegsBioEvalOut rst inp) =
      (checkWriteBlock shared env rd).isSome := by
  have ⟨hw0, hw1, hw2, hw3, _, _, _, _, _, _⟩ :=
    picoRegsBio_write_strobes rst inp rd hwen hwa
  have hqh := picoRegsBio_quanta_halt_write rst inp rd hwen hwa hr1 hr2
  dsimp only [hwWriteStall]
  rw [hw0, hw1, hw2, hw3, hqh]
  cases rd with
  | x16 =>
    dsimp only [checkWriteBlock]
    cases (shared.fifos.get ⟨0, by decide⟩).writable <;> rfl
  | x17 =>
    dsimp only [checkWriteBlock]
    cases (shared.fifos.get ⟨1, by decide⟩).writable <;> rfl
  | x18 =>
    dsimp only [checkWriteBlock]
    cases (shared.fifos.get ⟨2, by decide⟩).writable <;> rfl
  | x19 =>
    dsimp only [checkWriteBlock]
    cases (shared.fifos.get ⟨3, by decide⟩).writable <;> rfl
  | x20 =>
    dsimp only [checkWriteBlock]
    cases env.quantum <;> rfl
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31 =>
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
