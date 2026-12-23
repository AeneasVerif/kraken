/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Baochip-1x BIO PicoRV32 Module-Step Proofs: Reset, SP Init & Worked `OP-REG` Execution
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.StepProofs`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` (`<= std3`) behavioral theorems directly
over the live `1,202`-FF Quartz sequential module `Core.qPicoRv32.stepFn`:

1. **Exact Compositional Step Bridge (`picoRv32Step_eq`)**:
   Proves exact equivalence between `qPicoRv32.stepFn` and its 9 clean sub-evaluators
   (`wbCombEval`, `memCombEval`, `instrTrapLive`, `picoAluEval`, `picoRegsBioEvalStep`,
   `picoFastMulEvalStep`, `stepCpuFsmEval`, `stepDecodeLive`, `stepMemIfEval`).
2. **Synchronous Reset (`qPicoRv32_reset_step`)**:
   From any state `st` and any input with `inp.resetn = 0#1`, proves exact next values of all
   resettable flops across `core.exec`, `core.mem`, `core.dec`, `cpuregs`, and `pcpi_mul`
   (including `latched_store = 1`, `latched_rd = 2`, `reg_out = stackAddr = 0x0000_0fff`).
3. **Post-Reset SP Initialization (`qPicoRv32_post_reset_sp_init`)**:
   On the first post-reset cycle (`resetn = 1#1, mem_ready = 0#1`), proves `x2 (sp) := 0x0000_0fff`
   is committed to `cpuregs.regs` and the core enters `FetchReadyState s1 0#30`.
4. **Worked 6-Cycle `OP-REG` Execution (`qPicoRv32_exec_opReg`)**:
   From any `FetchReadyState s0 pc30`, for all 10 RV32I register-register ALU ops (`ADD`, `SUB`,
   `SLL`, `SLT`, `SLTU`, `XOR`, `SRL`, `SRA`, `OR`, `AND`) with `rd, rs1, rs2 < 16`, proves the
   exact cycle-by-cycle `fetch → fetch → ld_rs1 → exec → fetch → fetch` trajectory on
   `qPicoRv32.stepFn`, bus fetch outputs, architectural register update (with `x0` immutability),
   PC advancement `pc + 4`, and `trap = 0`.
5. **Non-Vacuity Witness (`qPicoRv32_exec_opReg_nonvacuous`)**:
   Concrete end-to-end execution from reset → SP init (`x2 = 0xfff`) → `ADD x3, x2, x2` →
   `x3 = 0x1ffe`, `x2 = 0xfff`, `pc = 4`, `trap = 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.StepProofs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_and_eq_ofBool bv1_not_eq_ofBool
  bv1_or_eq_ofBool)

public section

/-! ## 1. BitVec & `BitVec 1` Normalization Helpers -/

private theorem bv_zext32_toNat (x : BitVec 5) : (x.zeroExtend 32).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv_mul64_eq (x y : BitVec 64) :
    BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]

private theorem bv4_concat_assoc (a b c d : BitVec 1) :
    (a ++ (b ++ (c ++ d)) : BitVec 4) = a ++ b ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [BitVec.getLsbD_append] <;> rfl
  | k + 4, hi => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem bv1_ofBool_bne_self (x : BitVec 1) : BitVec.ofBool (x != 0#1) = x := by
  rcases bv1_cases x with rfl | rfl <;> rfl

private theorem bv_ite_ofBool (c a b : Bool) :
    (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
      BitVec.ofBool (if c = true then a else b) := by
  cases c <;> rfl

private theorem bv_clrPhw_eq (lb rstn phw q : BitVec 1) :
    (if ((lb != 0#1) || !(rstn != 0#1)) = true then BitVec.ofBool true
     else if (!(phw != 0#1)) = true then BitVec.ofBool false else q) =
      BitVec.ofBool (if ((lb != 0#1) || !(rstn != 0#1)) = true then true
        else if (!(phw != 0#1)) = true then false else (q != 0#1)) := by
  rcases bv1_cases q with rfl | rfl <;>
    simp only [show (0#1 : BitVec 1) = BitVec.ofBool false from rfl,
      show (1#1 : BitVec 1) = BitVec.ofBool true from rfl, bv_ite_ofBool] <;> rfl

private theorem bv_ite_bne_zero (c : Bool) (a b : BitVec 1) :
    ((if c = true then a else b) != 0#1) = (if c = true then (a != 0#1) else (b != 0#1)) := by
  cases c <;> rfl

/-! ## 2. Pure Lean Sub-Evaluators & Exact Live `QFns` Bridges -/

/-- Pure evaluator matching `Fsm.wbCombFn`. -/
@[expose] def wbCombEval (inp : WbCombIn) : WbCombOut :=
  let rstn := inp.resetn != 0#1
  let ex := inp.exec; let d := inp.dec; let cl := d.cls
  let regPc := ex.reg_pc_hi ++ 0#1
  let nextPcHi :=
    if (ex.latched_store != 0#1) && (ex.latched_branch != 0#1) then ex.reg_out.extractLsb' 1 31
    else ex.reg_next_pc_hi
  let inFetch := ex.cpu_state == cpuStateFetch
  let inLdRs1 := ex.cpu_state == cpuStateLdRs1
  let wrEnRaw := inFetch && ((ex.latched_branch != 0#1) || (ex.latched_store != 0#1))
  let linkPc := regPc + (if ex.latched_compr != 0#1 then 2#32 else 4#32)
  let stVal := if ex.latched_stalu != 0#1 then ex.alu_out_q else ex.reg_out
  let wrData :=
    if ex.latched_branch != 0#1 then linkPc
    else if ex.latched_store != 0#1 then stVal else 0#32
  let ren2Mask :=
    !(cl.is_slli_srli_srai != 0#1) && !(cl.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) &&
    !(cl.is_lui_auipc_jal != 0#1) && !(cl.is_lb_lh_lw_lbu_lhu != 0#1)
  { next_pc_hi := nextPcHi
    cpuregs_wen := BitVec.ofBool (rstn && wrEnRaw && (ex.latched_rd != 0#5))
    cpuregs_ren1 := BitVec.ofBool (rstn && inLdRs1)
    cpuregs_ren2 := BitVec.ofBool (rstn && inLdRs1 && ren2Mask)
    cpuregs_waddr := 0#1 ++ ex.latched_rd
    cpuregs_raddr1 := 0#1 ++ d.decoded_rs1
    cpuregs_raddr2 := 0#1 ++ d.decoded_rs2
    cpuregs_wdata := wrData }

theorem wbCombLive_eq (inp : WbCombIn) :
    WbCombOut.ofQ (evalQFns Fsm.wbCombFn (WbCombIn.toQ inp)) = wbCombEval inp := by
  unfold evalQFns Fsm.wbCombFn Fsm.wbComb wbCombEval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    WbCombOut.qtype, WbCombIn.toQ, WbCombOut.ofQ, PicoExecState.toQ, PicoDecState.toQ,
    PicoClassFlags.toQ]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool,
    bv1_ofBool_bne_zero, Bool.and_assoc]
  rfl

/-- Exact bridge from `Alu.picoAluFn` to `Alu.picoAluEval`. -/
theorem picoAluLive_eq (inp : PicoAluIn) :
    PicoAluOut.ofQ (evalQFns Alu.picoAluFn (PicoAluIn.toQ inp)) =
      picoAluEval inp.dec inp.reg_op1 inp.reg_op2 := by
  unfold evalQFns Alu.picoAluFn Alu.picoAlu picoAluEval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    PicoAluOut.qtype, PicoAluIn.toQ, PicoAluOut.ofQ, PicoDecState.toQ,
    PicoInstrFlow.toQ, PicoInstrAluImm.toQ, PicoInstrAluReg.toQ, PicoClassFlags.toQ]
  have hOfB : ∀ (c : Bool) (a b : Bool),
      (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
        BitVec.ofBool (if c = true then a else b) := by
    intro c a b; cases c <;> rfl
  have hBf : (QExpr.bfalse : QExpr QType.interp QType.interpFn .bool).interp =
      BitVec.ofBool false := rfl
  simp only [bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero, hBf, hOfB,
    bv_zext32_toNat, Bool.or_assoc]
  rfl

/-- Pure evaluator matching `MemIf.memCombFn`. -/
@[expose] noncomputable def memCombEval (inp : MemCombIn) : MemCombOut :=
  let rstn := inp.resetn != 0#1; let m := inp.mem
  let op1 := inp.reg_op1; let op2 := inp.reg_op2
  let rdata := inp.mem_rdata; let npHi := inp.next_pc_hi
  let clrPhw :=
    if (inp.latched_branch != 0#1) || !rstn then true
    else if !(m.prefetched_high_word != 0#1) then false
    else (m.clear_prefetched_high_word_q != 0#1)
  let doInst := (m.mem_do_prefetch != 0#1) || (m.mem_do_rinst != 0#1)
  let laFirst := doInst && (npHi.extractLsb' 0 1 != 0#1) && !(m.mem_la_secondword != 0#1)
  let usePhw := laFirst && (m.prefetched_high_word != 0#1) && !clrPhw
  let xfer :=
    ((m.mem_valid != 0#1) && (inp.mem_ready != 0#1)) || (usePhw && (m.mem_do_rinst != 0#1))
  let effFirst := if !(m.last_mem_valid != 0#1) then laFirst else (m.mem_la_firstword_reg != 0#1)
  let laFirstXfer := xfer && effFirst
  let rdataNoShuf := if xfer then rdata else m.mem_rdata_q
  let rdataLatched :=
    if usePhw then 0#16 ++ m.mem_16bit_buffer
    else if m.mem_la_secondword != 0#1 then rdataNoShuf.extractLsb' 0 16 ++ m.mem_16bit_buffer
    else if laFirst then 0#16 ++ rdataNoShuf.extractLsb' 16 16
    else rdataNoShuf
  let is32Bit := rdataLatched.extractLsb' 0 2 == 3#2
  let mDone :=
    rstn &&
    ((xfer && (m.mem_state != 0#2) &&
        ((m.mem_do_rinst != 0#1) || (m.mem_do_rdata != 0#1) || (m.mem_do_wdata != 0#1))) ||
      ((m.mem_state == 3#2) && (m.mem_do_rinst != 0#1))) &&
    (!laFirst || (!is32Bit && xfer))
  let laWrite := rstn && (m.mem_state == 0#2) && (m.mem_do_wdata != 0#1)
  let laRead :=
    rstn &&
    ((!usePhw && (m.mem_state == 0#2) && (doInst || (m.mem_do_rdata != 0#1))) ||
      (xfer && effFirst && !(m.mem_la_secondword != 0#1) && is32Bit))
  let laAddr :=
    if doInst then (npHi.extractLsb' 1 30 + (BitVec.ofBool laFirstXfer).zeroExtend 30) ++ 0#2
    else op1.extractLsb' 2 30 ++ 0#2
  let ws := m.mem_wordsize
  let laWdata :=
    if ws == 1#2 then op2.extractLsb' 0 16 ++ op2.extractLsb' 0 16
    else if ws == 2#2 then
      op2.extractLsb' 0 8 ++ (op2.extractLsb' 0 8 ++
        (op2.extractLsb' 0 8 ++ op2.extractLsb' 0 8))
    else op2
  let bStrb := 1#4 <<< ((op1.extractLsb' 0 2).zeroExtend 4).toNat
  let laWstrb :=
    if ws == 0#2 then 0xf#4
    else if ws == 1#2 then (if op1.extractLsb' 1 1 != 0#1 then 0xc#4 else 0x3#4)
    else if ws == 2#2 then bStrb
    else 0#4
  let rHalf :=
    if op1.extractLsb' 1 1 != 0#1 then rdata.extractLsb' 16 16 else rdata.extractLsb' 0 16
  let sel := op1.extractLsb' 0 2
  let rByte :=
    if sel.extractLsb' 1 1 != 0#1 then
      (if sel.extractLsb' 0 1 != 0#1 then rdata.extractLsb' 24 8 else rdata.extractLsb' 16 8)
    else
      (if sel.extractLsb' 0 1 != 0#1 then rdata.extractLsb' 8 8 else rdata.extractLsb' 0 8)
  let rWord :=
    if ws == 1#2 then 0#16 ++ rHalf
    else if ws == 2#2 then 0#24 ++ rByte
    else rdata
  { clear_prefetched_high_word := BitVec.ofBool clrPhw
    mem_la_firstword := BitVec.ofBool laFirst
    mem_la_use_prefetched_high_word := BitVec.ofBool usePhw
    mem_xfer := BitVec.ofBool xfer
    mem_done := BitVec.ofBool mDone
    mem_la_read := BitVec.ofBool laRead
    mem_la_write := BitVec.ofBool laWrite
    mem_la_addr := laAddr
    mem_la_wdata := laWdata
    mem_la_wstrb := laWstrb
    mem_rdata_latched := rdataLatched
    mem_rdata_word := rWord }

theorem memCombLive_eq (inp : MemCombIn) :
    MemCombOut.ofQ (evalQFns MemIf.memCombFn (MemCombIn.toQ inp)) = memCombEval inp := by
  unfold evalQFns MemIf.memCombFn MemIf.memComb memCombEval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    MemCombOut.qtype, MemCombIn.toQ, MemCombOut.ofQ, PicoMemState.toQ]
  have hBt : (QExpr.btrue : QExpr QType.interp QType.interpFn .bool).interp =
      BitVec.ofBool true := rfl
  have hBf : (QExpr.bfalse : QExpr QType.interp QType.interpFn .bool).interp =
      BitVec.ofBool false := rfl
  simp only [hBt, hBf, bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv_ite_bne_zero,
    bv1_ofBool_bne_zero, Bool.and_assoc, Bool.or_assoc, bv_clrPhw_eq]
  rfl

/-- Pure evaluator matching `Fsm.fsmFetchFn`. -/
@[expose] def fsmFetchEval (inp : StepFsmIn) : FsmFetchOut :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem; let fl := d.flow
  let regNextPc := ex.reg_next_pc_hi ++ 0#1
  let branchTgt :=
    (if ex.latched_stalu != 0#1 then ex.alu_out_q else ex.reg_out) &&& 0xfffffffe#32
  let curPc :=
    if (ex.latched_branch != 0#1) && (ex.latched_store != 0#1) then branchTgt else regNextPc
  let incPc := curPc + (if d.compressed_instr != 0#1 then 2#32 else 4#32)
  let jalPc := curPc + (d.decoded_imm_j_hi ++ 0#1)
  let fTrig := d.decoder_trigger != 0#1
  let fJal := fTrig && (fl.instr_jal != 0#1)
  let fStep := fTrig && !(fl.instr_jal != 0#1)
  let fNextPcHi :=
    if fJal then jalPc.extractLsb' 1 31
    else if fStep then incPc.extractLsb' 1 31
    else curPc.extractLsb' 1 31
  { cur_pc_hi := curPc.extractLsb' 1 31
    next_pc_hi := fNextPcHi
    jal := BitVec.ofBool fJal
    do_rinst := if fTrig then fl.instr_jal else 1#1
    do_pref := if fStep then BitVec.ofBool (!(fl.instr_jalr != 0#1)) else m.mem_do_prefetch
    cpu_state := if fStep then cpuStateLdRs1 else ex.cpu_state }

theorem fsmFetchLive_eq (inp : StepFsmIn) :
    FsmFetchOut.ofQ (evalQFns Fsm.fsmFetchFn (StepFsmIn.toQ inp)) = fsmFetchEval inp := by
  unfold evalQFns Fsm.fsmFetchFn fsmFetchEval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    StepFsmIn.toQ, FsmFetchOut.ofQ, PicoExecState.toQ, PicoDecState.toQ,
    PicoMemState.toQ, PicoInstrFlow.toQ]
  simp only [bv1_and_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero]
  rfl

/-- Pure evaluator matching `Fsm.fsmLdRs1Fn`. -/
@[expose] noncomputable def fsmLdRs1Eval (inp : StepFsmIn) : FsmLdRs1Out :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let fl := d.flow; let cl := d.cls
  let regPc := ex.reg_pc_hi ++ 0#1
  let rs1 := if d.decoded_rs1 != 0#5 then inp.cpuregs_rdata1 else 0#32
  let rs2 := if d.decoded_rs2 != 0#5 then inp.cpuregs_rdata2 else 0#32
  let pcpiReady := inp.pcpi_mul_ready != 0#1
  let pcpiWr := if pcpiReady then inp.pcpi_mul_wr else 0#1
  let bTrap := inp.instr_trap != 0#1
  let bLui := !bTrap && (cl.is_lui_auipc_jal != 0#1)
  let bLoad := !bTrap && !bLui && (cl.is_lb_lh_lw_lbu_lhu != 0#1)
  let bImm := !bTrap && !bLui && !bLoad &&
    ((cl.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) || (cl.is_slli_srli_srai != 0#1))
  let bDef := !bTrap && !bLui && !bLoad && !bImm
  let trapFin := bTrap && pcpiReady
  let trapFail :=
    bTrap && !pcpiReady && ((ex.pcpi_timeout != 0#1) || (fl.instr_ecall_ebreak != 0#1))
  let op1 := if bLui then (if fl.instr_lui != 0#1 then 0#32 else regPc) else rs1
  let op2 :=
    if bTrap || bDef then rs2
    else if bLui then d.decoded_imm
    else if bImm then
      (if cl.is_slli_srli_srai != 0#1 then d.decoded_rs2.zeroExtend 32 else d.decoded_imm)
    else 0#32
  let doRinst :=
    if trapFin || bLoad || (bDef && (cl.is_sb_sh_sw != 0#1)) then 1#1
    else if bLui || bImm || (bDef && !(cl.is_sb_sh_sw != 0#1)) then m.mem_do_prefetch
    else m.mem_do_rinst
  let nxtState :=
    if trapFin then cpuStateFetch
    else if trapFail then cpuStateTrap
    else if bTrap then ex.cpu_state
    else if bLoad then cpuStateLdmem
    else if bDef && (cl.is_sb_sh_sw != 0#1) then cpuStateStmem
    else cpuStateExec
  { reg_op1 := op1
    reg_op2 := op2
    reg_sh := rs2.extractLsb' 0 5
    pcpi_valid :=
      if bTrap then
        BitVec.ofBool (!(pcpiReady || (ex.pcpi_timeout != 0#1) || (fl.instr_ecall_ebreak != 0#1)))
      else ex.pcpi_valid
    reg_out := inp.pcpi_mul_rd
    latched_store := if trapFin then pcpiWr else ex.latched_store
    do_rinst := doRinst
    cpu_state := nxtState }

theorem fsmLdRs1Live_eq (inp : StepFsmIn) :
    FsmLdRs1Out.ofQ (evalQFns Fsm.fsmLdRs1Fn (StepFsmIn.toQ inp)) = fsmLdRs1Eval inp := by
  unfold evalQFns Fsm.fsmLdRs1Fn fsmLdRs1Eval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    StepFsmIn.toQ, FsmLdRs1Out.ofQ, PicoExecState.toQ, PicoDecState.toQ,
    PicoMemState.toQ, PicoInstrFlow.toQ, PicoClassFlags.toQ]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
    Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Pure evaluator matching `Fsm.fsmExecMemFn`. -/
@[expose] def fsmExecMemEval (inp : StepFsmIn) : FsmExecMemOut :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let fl := d.flow; let dm := d.mem; let cl := d.cls
  let regPc := ex.reg_pc_hi ++ 0#1
  let defTrig := (m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1)
  let eBr := cl.is_beq_bne_blt_bge_bltu_bgeu != 0#1
  let eBrTaken := eBr && (inp.alu_out_0 != 0#1)
  let eState :=
    if eBr then (if inp.mem_done != 0#1 then cpuStateFetch else ex.cpu_state) else cpuStateFetch
  let canAct := !(m.mem_do_prefetch != 0#1) || (inp.mem_done != 0#1)
  let sLaunch := canAct && !(m.mem_do_wdata != 0#1)
  let sFin := canAct && !(m.mem_do_prefetch != 0#1) && (inp.mem_done != 0#1)
  let sWsVal :=
    if dm.instr_sb != 0#1 then 2#2 else if dm.instr_sh != 0#1 then 1#2
    else if dm.instr_sw != 0#1 then 0#2 else m.mem_wordsize
  let lLaunch := canAct && !(m.mem_do_rdata != 0#1)
  let lFin := canAct && !(m.mem_do_prefetch != 0#1) && (inp.mem_done != 0#1)
  let lWsVal :=
    if (dm.instr_lb != 0#1) || (dm.instr_lbu != 0#1) then 2#2
    else if (dm.instr_lh != 0#1) || (dm.instr_lhu != 0#1) then 1#2
    else if dm.instr_lw != 0#1 then 0#2 else m.mem_wordsize
  let rword := inp.mem_rdata_word
  let lLo8 := rword.extractLsb' 0 8
  let lMid8 :=
    if (ex.latched_is_lu != 0#1) || (ex.latched_is_lh != 0#1) then rword.extractLsb' 8 8
    else if ex.latched_is_lb != 0#1 then (rword.extractLsb' 7 1).signExtend 8 else 0#8
  let lHi16 :=
    if ex.latched_is_lu != 0#1 then rword.extractLsb' 16 16
    else if ex.latched_is_lh != 0#1 then (rword.extractLsb' 15 1).signExtend 16
    else if ex.latched_is_lb != 0#1 then (rword.extractLsb' 7 1).signExtend 16 else 0#16
  let lVal := lHi16 ++ (lMid8 ++ lLo8)
  let addrSum := ex.reg_op1 + d.decoded_imm
  { e_reg_out := regPc + d.decoded_imm
    e_lat_rd := if eBr then 0#5 else ex.latched_rd
    e_lat_store := if eBr then inp.alu_out_0 else 1#1
    e_lat_branch := if eBr then inp.alu_out_0 else fl.instr_jalr
    e_lat_stalu := if eBr then ex.latched_stalu else 1#1
    e_cpu_state := eState
    e_dec_trig := if eBrTaken then 0#1 else BitVec.ofBool defTrig
    e_set_rinst := BitVec.ofBool eBrTaken
    s_ws := if sLaunch then sWsVal else m.mem_wordsize
    s_op1 := if sLaunch then addrSum else ex.reg_op1
    s_launch := BitVec.ofBool sLaunch
    s_cpu_state := if sFin then cpuStateFetch else ex.cpu_state
    s_dec_trig := if sFin then 1#1 else BitVec.ofBool defTrig
    s_dec_pseudo := BitVec.ofBool sFin
    l_ws := if lLaunch then lWsVal else m.mem_wordsize
    l_op1 := if lLaunch then addrSum else ex.reg_op1
    l_launch := BitVec.ofBool lLaunch
    l_lat_lu := if lLaunch then cl.is_lbu_lhu_lw else ex.latched_is_lu
    l_lat_lh := if lLaunch then dm.instr_lh else ex.latched_is_lh
    l_lat_lb := if lLaunch then dm.instr_lb else ex.latched_is_lb
    l_reg_out := lVal
    l_cpu_state := if lFin then cpuStateFetch else ex.cpu_state
    l_dec_trig := if lFin then 1#1 else BitVec.ofBool defTrig
    l_dec_pseudo := BitVec.ofBool lFin }

theorem fsmExecMemLive_eq (inp : StepFsmIn) :
    FsmExecMemOut.ofQ (evalQFns Fsm.fsmExecMemFn (StepFsmIn.toQ inp)) = fsmExecMemEval inp := by
  unfold evalQFns Fsm.fsmExecMemFn fsmExecMemEval
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    StepFsmIn.toQ, FsmExecMemOut.ofQ, PicoExecState.toQ, PicoDecState.toQ,
    PicoMemState.toQ, PicoInstrFlow.toQ, PicoInstrMem.toQ, PicoClassFlags.toQ]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool,
    bv1_ofBool_bne_zero, Bool.and_assoc]
  rfl

/-- Pure evaluator matching `Fsm.stepCpuFsmFn`. -/
@[expose] noncomputable def stepCpuFsmEval (inp : StepFsmIn) : StepFsmOut :=
  let rstn := inp.resetn != 0#1
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let f := fsmFetchEval inp
  let l1 := fsmLdRs1Eval inp
  let em := fsmExecMemEval inp
  let isTrap := ex.cpu_state == cpuStateTrap
  let isFetch := ex.cpu_state == cpuStateFetch
  let isLdRs1 := ex.cpu_state == cpuStateLdRs1
  let isExec := ex.cpu_state == cpuStateExec
  let isStmem := ex.cpu_state == cpuStateStmem
  let isLdmem := ex.cpu_state == cpuStateLdmem
  let tcDec :=
    if ex.pcpi_timeout_counter != 0#4 then ex.pcpi_timeout_counter - 1#4
    else ex.pcpi_timeout_counter
  let tcNext :=
    if rstn && (ex.pcpi_valid != 0#1) && !(inp.pcpi_mul_wait != 0#1) then tcDec else 0xf#4
  let toNext := BitVec.ofBool (rstn && (ex.pcpi_timeout_counter == 0#4))
  let defTrig := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1))
  let clrMemDo := !rstn || (inp.mem_done != 0#1)
  let doPrefPre := if isFetch then f.do_pref else m.mem_do_prefetch
  let doRinstPre :=
    if isFetch then f.do_rinst else if isLdRs1 then l1.do_rinst else m.mem_do_rinst
  let execNext : PicoExecState :=
    { reg_pc_hi := if !rstn then progAddrResetHi else if isFetch then f.cur_pc_hi else ex.reg_pc_hi
      reg_next_pc_hi :=
        if !rstn then progAddrResetHi else if isFetch then f.next_pc_hi else ex.reg_next_pc_hi
      reg_op1 :=
        if !rstn then ex.reg_op1
        else if isLdRs1 then l1.reg_op1
        else if isStmem then em.s_op1
        else if isLdmem then em.l_op1 else ex.reg_op1
      reg_op2 := if !rstn then ex.reg_op2 else if isLdRs1 then l1.reg_op2 else ex.reg_op2
      reg_out :=
        if !rstn then stackAddr
        else if isLdRs1 then l1.reg_out
        else if isExec then em.e_reg_out
        else if isLdmem then em.l_reg_out else 0#32
      reg_sh := if isLdRs1 then l1.reg_sh else 0#5
      alu_out_q := inp.alu_out
      dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
      pcpi_insn := ex.pcpi_insn
      pcpi_valid := if !rstn then 0#1 else if isLdRs1 then l1.pcpi_valid else ex.pcpi_valid
      pcpi_timeout_counter := tcNext
      pcpi_timeout := toNext
      trap := BitVec.ofBool (rstn && isTrap)
      cpu_state :=
        if !rstn then cpuStateFetch
        else if isFetch then f.cpu_state
        else if isLdRs1 then l1.cpu_state
        else if isExec then em.e_cpu_state
        else if isStmem then em.s_cpu_state
        else if isLdmem then em.l_cpu_state else ex.cpu_state
      latched_store :=
        if !rstn then 1#1
        else if isFetch then 0#1
        else if isLdRs1 then l1.latched_store
        else if isExec then em.e_lat_store
        else if isLdmem then 1#1 else ex.latched_store
      latched_stalu :=
        if !rstn then 0#1 else if isFetch then 0#1
        else if isExec then em.e_lat_stalu else ex.latched_stalu
      latched_branch :=
        if !rstn then 0#1 else if isFetch then f.jal
        else if isExec then em.e_lat_branch else ex.latched_branch
      latched_compr :=
        if !rstn then ex.latched_compr else if isFetch then d.compressed_instr else ex.latched_compr
      latched_is_lu :=
        if !rstn then 0#1 else if isFetch then 0#1
        else if isLdmem then em.l_lat_lu else ex.latched_is_lu
      latched_is_lh :=
        if !rstn then 0#1 else if isFetch then 0#1
        else if isLdmem then em.l_lat_lh else ex.latched_is_lh
      latched_is_lb :=
        if !rstn then 0#1 else if isFetch then 0#1
        else if isLdmem then em.l_lat_lb else ex.latched_is_lb
      latched_rd :=
        if !rstn then 2#5 else if isFetch then d.decoded_rd
        else if isExec then em.e_lat_rd else ex.latched_rd }
  { exec := execNext
    next_mem_wordsize :=
      if !rstn then m.mem_wordsize
      else if isFetch then 0#2
      else if isStmem then em.s_ws
      else if isLdmem then em.l_ws else m.mem_wordsize
    next_mem_do_prefetch := if clrMemDo then 0#1 else doPrefPre
    next_mem_do_rinst :=
      if rstn && isExec && (em.e_set_rinst != 0#1) then 1#1
      else if clrMemDo then 0#1 else doRinstPre
    next_mem_do_rdata :=
      if rstn && isLdmem && (em.l_launch != 0#1) then 1#1
      else if clrMemDo then 0#1 else m.mem_do_rdata
    next_mem_do_wdata :=
      if rstn && isStmem && (em.s_launch != 0#1) then 1#1
      else if clrMemDo then 0#1 else m.mem_do_wdata
    next_decoder_trigger :=
      if !rstn then defTrig
      else if isExec then em.e_dec_trig
      else if isStmem then em.s_dec_trig
      else if isLdmem then em.l_dec_trig else defTrig
    next_decoder_pseudo :=
      if !rstn then 0#1
      else if isStmem then em.s_dec_pseudo
      else if isLdmem then em.l_dec_pseudo else 0#1 }

theorem stepCpuFsmLive_eq (inp : StepFsmIn) :
    StepFsmOut.ofQ (evalQFns Fsm.stepCpuFsmFn (StepFsmIn.toQ inp)) = stepCpuFsmEval inp := by
  have hF : (Fsm.fsmFetchFn QType.interp QType.interpFn).interp =
      fun x => FsmFetchOut.toQ (fsmFetchEval (StepFsmIn.ofQ x)) := by
    funext x
    have := fsmFetchLive_eq (StepFsmIn.ofQ x)
    rw [StepFsmIn.toQ_ofQ] at this
    exact (FsmFetchOut.toQ_ofQ _).symm.trans (congrArg FsmFetchOut.toQ this)
  have hL : (Fsm.fsmLdRs1Fn QType.interp QType.interpFn).interp =
      fun x => FsmLdRs1Out.toQ (fsmLdRs1Eval (StepFsmIn.ofQ x)) := by
    funext x
    have := fsmLdRs1Live_eq (StepFsmIn.ofQ x)
    rw [StepFsmIn.toQ_ofQ] at this
    exact (FsmLdRs1Out.toQ_ofQ _).symm.trans (congrArg FsmLdRs1Out.toQ this)
  have hE : (Fsm.fsmExecMemFn QType.interp QType.interpFn).interp =
      fun x => FsmExecMemOut.toQ (fsmExecMemEval (StepFsmIn.ofQ x)) := by
    funext x
    have := fsmExecMemLive_eq (StepFsmIn.ofQ x)
    rw [StepFsmIn.toQ_ofQ] at this
    exact (FsmExecMemOut.toQ_ofQ _).symm.trans (congrArg FsmExecMemOut.toQ this)
  unfold evalQFns Fsm.stepCpuFsmFn
  rw [bindQFns_interp, hF, bindQFns_interp, hL, bindQFns_interp, hE]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse, StepFsmOut.qtype, PicoExecState.qtype, StepFsmOut.ofQ,
    FsmFetchOut.toQ, FsmLdRs1Out.toQ, FsmExecMemOut.toQ, PicoExecState.ofQ]
  simp only [StepFsmIn.ofQ_toQ]
  dsimp only [StepFsmIn.toQ, PicoExecState.toQ, PicoDecState.toQ, PicoMemState.toQ,
    QType.structGetAt]
  unfold stepCpuFsmEval
  dsimp only
  generalize fsmFetchEval inp = vf
  generalize fsmLdRs1Eval inp = vl
  generalize fsmExecMemEval inp = ve
  have hTo : (if (!(inp.resetn != 0#1)) = true then 0#1
      else BitVec.ofBool (inp.exec.pcpi_timeout_counter == 0#4)) =
      BitVec.ofBool ((inp.resetn != 0#1) && (inp.exec.pcpi_timeout_counter == 0#4)) := by
    rcases bv1_cases inp.resetn with h | h <;> (rw [h]; rfl)
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool,
    bv1_ofBool_bne_zero, Bool.and_assoc, hTo]
  rfl

/-- Pure evaluator matching `MemIf.stepMemIfFn`. -/
@[expose] noncomputable def stepMemIfEval (inp : StepMemIfIn) : PicoMemState :=
  let rstn := inp.resetn != 0#1; let m := inp.mem; let mc := inp.mc
  let rdata := inp.mem_rdata
  let firstRegNext :=
    if !rstn then 0#1
    else if !(m.last_mem_valid != 0#1) then mc.mem_la_firstword
    else m.mem_la_firstword_reg
  let lastValidNext :=
    BitVec.ofBool (rstn && (m.mem_valid != 0#1) && !(inp.mem_ready != 0#1))
  let doInst := (m.mem_do_prefetch != 0#1) || (m.mem_do_rinst != 0#1)
  let rdataQNext :=
    expandRvcMemLive m.mem_rdata_q mc.mem_rdata_latched mc.mem_xfer mc.mem_done
      (BitVec.ofBool doInst)
  let rstOrTrap := !rstn || (inp.trap != 0#1)
  let laAny := (mc.mem_la_read != 0#1) || (mc.mem_la_write != 0#1)
  let addrNormal := if laAny then mc.mem_la_addr.extractLsb' 2 30 else m.mem_addr_hi
  let wstrbPre :=
    if laAny then (if mc.mem_la_write != 0#1 then mc.mem_la_wstrb else 0#4) else m.mem_wstrb
  let wdataNormal := if mc.mem_la_write != 0#1 then mc.mem_la_wdata else m.mem_wdata
  let s0Rd := doInst || (m.mem_do_rdata != 0#1)
  let s0Valid0 :=
    if s0Rd then BitVec.ofBool (!(mc.mem_la_use_prefetched_high_word != 0#1)) else m.mem_valid
  let s0Instr0 := if s0Rd then BitVec.ofBool doInst else m.mem_instr
  let s0Wstrb := if s0Rd then 0#4 else wstrbPre
  let s0State0 := if s0Rd then 1#2 else m.mem_state
  let s0Valid := if m.mem_do_wdata != 0#1 then 1#1 else s0Valid0
  let s0Instr := if m.mem_do_wdata != 0#1 then 0#1 else s0Instr0
  let s0State := if m.mem_do_wdata != 0#1 then 2#2 else s0State0
  let s1Cont := (mc.mem_xfer != 0#1) && (mc.mem_la_read != 0#1)
  let s1End := (mc.mem_xfer != 0#1) && !(mc.mem_la_read != 0#1)
  let s1SaveHi :=
    !(m.mem_do_rdata != 0#1) &&
      ((rdata.extractLsb' 0 2 != 3#2) || (m.mem_la_secondword != 0#1))
  let s1Valid := if s1Cont then 1#1 else if s1End then 0#1 else m.mem_valid
  let s1SecW := if s1Cont then 1#1 else if s1End then 0#1 else m.mem_la_secondword
  let s1Buf16 :=
    if s1Cont && !(mc.mem_la_use_prefetched_high_word != 0#1) then rdata.extractLsb' 16 16
    else if s1End && s1SaveHi then rdata.extractLsb' 16 16
    else m.mem_16bit_buffer
  let s1Phw :=
    if s1End && !(m.mem_do_rdata != 0#1) then BitVec.ofBool s1SaveHi else m.prefetched_high_word
  let s1State :=
    if s1End then (if (m.mem_do_rinst != 0#1) || (m.mem_do_rdata != 0#1) then 0#2 else 3#2)
    else m.mem_state
  let s2Valid := if mc.mem_xfer != 0#1 then 0#1 else m.mem_valid
  let s2State := if mc.mem_xfer != 0#1 then 0#2 else m.mem_state
  let s3State := if m.mem_do_rinst != 0#1 then 0#2 else m.mem_state
  let validNorm :=
    if m.mem_state == 0#2 then s0Valid
    else if m.mem_state == 1#2 then s1Valid
    else if m.mem_state == 2#2 then s2Valid
    else m.mem_valid
  let instrNorm := if m.mem_state == 0#2 then s0Instr else m.mem_instr
  let wstrbNorm := if m.mem_state == 0#2 then s0Wstrb else wstrbPre
  let stateNorm :=
    if m.mem_state == 0#2 then s0State
    else if m.mem_state == 1#2 then s1State
    else if m.mem_state == 2#2 then s2State
    else s3State
  let secWNorm := if m.mem_state == 1#2 then s1SecW else m.mem_la_secondword
  let buf16Norm := if m.mem_state == 1#2 then s1Buf16 else m.mem_16bit_buffer
  let phwNorm := if m.mem_state == 1#2 then s1Phw else m.prefetched_high_word
  let validNext :=
    if rstOrTrap then (if !rstn || (inp.mem_ready != 0#1) then 0#1 else m.mem_valid) else validNorm
  let stateNext := if rstOrTrap then (if !rstn then 0#2 else m.mem_state) else stateNorm
  let phwPre := if rstOrTrap then 0#1 else phwNorm
  let phwNext := if mc.clear_prefetched_high_word != 0#1 then 0#1 else phwPre
  { mem_valid := validNext
    mem_instr := if rstOrTrap then m.mem_instr else instrNorm
    mem_addr_hi := if rstOrTrap then m.mem_addr_hi else addrNormal
    mem_wdata := if rstOrTrap then m.mem_wdata else wdataNormal
    mem_wstrb := if rstOrTrap then m.mem_wstrb else wstrbNorm
    mem_state := stateNext
    mem_wordsize := inp.next_mem_wordsize
    mem_rdata_q := rdataQNext
    mem_do_prefetch := inp.next_mem_do_prefetch
    mem_do_rinst := inp.next_mem_do_rinst
    mem_do_rdata := inp.next_mem_do_rdata
    mem_do_wdata := inp.next_mem_do_wdata
    mem_la_secondword := if rstOrTrap then 0#1 else secWNorm
    mem_la_firstword_reg := firstRegNext
    last_mem_valid := lastValidNext
    prefetched_high_word := phwNext
    clear_prefetched_high_word_q := mc.clear_prefetched_high_word
    mem_16bit_buffer := if rstOrTrap then m.mem_16bit_buffer else buf16Norm }

theorem stepMemIfLive_eq (inp : StepMemIfIn) :
    PicoMemState.ofQ (evalQFns MemIf.stepMemIfFn (StepMemIfIn.toQ inp)) = stepMemIfEval inp := by
  have hEx : (Decode.expandRvcMemFn QType.interp QType.interpFn).interp =
      fun x =>
        let r := ExpandRvcMemIn.ofQ x
        expandRvcMemLive r.cur_rdata_q r.mem_rdata_latched r.mem_xfer r.mem_done r.mem_do_inst := by
    funext x
    unfold expandRvcMemLive evalQFns
    have h0 : ExpandRvcMemIn.toQ (ExpandRvcMemIn.ofQ x) = x := ExpandRvcMemIn.toQ_ofQ x
    exact congrArg (Decode.expandRvcMemFn QType.interp QType.interpFn).interp h0.symm
  unfold evalQFns MemIf.stepMemIfFn
  rw [bindQFns_interp, hEx]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse, PicoMemState.qtype, ExpandRvcMemIn.qtype,
    StepMemIfIn.toQ, PicoMemState.toQ, PicoMemState.ofQ, MemCombOut.toQ,
    ExpandRvcMemIn.ofQ_toQ, ExpandRvcMemIn.ofQ]
  unfold stepMemIfEval
  dsimp only
  have hLv : (if (!(inp.resetn != 0#1)) = true then 0#1
      else BitVec.ofBool ((inp.mem.mem_valid != 0#1) && !(inp.mem_ready != 0#1))) =
      BitVec.ofBool ((inp.resetn != 0#1) && (inp.mem.mem_valid != 0#1) &&
        !(inp.mem_ready != 0#1)) := by
    rcases bv1_cases inp.resetn with h | h <;> rcases bv1_cases inp.mem.mem_valid with h2 | h2 <;>
      rcases bv1_cases inp.mem_ready with h3 | h3 <;> (rw [h, h2, h3]; rfl)
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
    Bool.and_assoc, Bool.or_assoc, hLv]
  rfl

/-- Exact bridge from `PicoRegsBio.picoRegsBioStepFn` to `PicoRegsBio.picoRegsBioEvalStep`. -/
theorem picoRegsBioStepLive_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    let r := evalQFns PicoRegsBio.picoRegsBioStepFn (PicoRegsBioState.toQ st, PicoRegsBioIn.toQ inp)
    (PicoRegsBioState.ofQ r.1, PicoRegsBioOut.ofQ r.2) = picoRegsBioEvalStep st inp := by
  unfold evalQFns PicoRegsBio.picoRegsBioStepFn PicoRegsBio.stepPicoRegsBio
    PicoRegsBio.picoRegsBioNext PicoRegsBio.picoRegsBioOut PicoRegsBio.picoRegsBioReadData
    picoRegsBioEvalStep picoRegsBioEvalNext picoRegsBioEvalOut picoRegsBioLookup
    readReg writeReg regStorageIdx
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.plug, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default,
    QType.defaultStruct, QExpr.btrue, QExpr.bfalse, PicoRegsBioState.qtype, PicoRegsBioOut.qtype,
    PicoRegsBioState.toQ, PicoRegsBioState.ofQ, PicoRegsBioIn.toQ, PicoRegsBioOut.ofQ]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool,
    bv1_ofBool_bne_zero, Bool.and_assoc]
  dsimp only [BitVec.cast]
  congr 1; congr 1
  · exact bv4_concat_assoc _ _ _ _
  · exact bv4_concat_assoc _ _ _ _

/-- Exact bridge from `PicoFastMul.picoFastMulStepFn` to `PicoFastMul.picoFastMulEvalStep`. -/
theorem picoFastMulStepLive_eq (st : PicoFastMulState) (inp : PicoFastMulIn) :
    let r := evalQFns PicoFastMul.picoFastMulStepFn (PicoFastMulState.toQ st, PicoFastMulIn.toQ inp)
    (PicoFastMulState.ofQ r.1, PicoFastMulOut.ofQ r.2) = picoFastMulEvalStep st inp := by
  unfold evalQFns PicoFastMul.picoFastMulStepFn PicoFastMul.stepPicoFastMul
    PicoFastMul.picoFastMulNext PicoFastMul.picoFastMulOut
    picoFastMulEvalStep picoFastMulEvalNext picoFastMulEvalOut isPcpiMulOpcode
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    PicoFastMulState.toQ, PicoFastMulState.ofQ, PicoFastMulIn.toQ, PicoFastMulOut.ofQ]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
    bv_mul64_eq, Bool.and_assoc, Bool.or_assoc]
  rfl

/-! ## 3. Live `qPicoRv32.stepFn` Wrapper & Compositional Step Theorem -/

/-- Live typed single-cycle step on `Core.qPicoRv32.stepFn`. -/
@[expose] def picoRv32Step (st : PicoRv32State) (inp : PicoRv32In) :
    PicoRv32State × PicoRv32Out :=
  let r := Core.qPicoRv32.stepFn (PicoRv32State.toQ st) (PicoRv32In.toQ inp)
  (PicoRv32State.ofQ r.1, PicoRv32Out.ofQ r.2)

/-- Pure composed single-cycle evaluator matching `qPicoRv32.stepFn` bit-for-bit. -/
@[expose] noncomputable def picoRv32StepEval (st : PicoRv32State) (inp : PicoRv32In) :
    PicoRv32State × PicoRv32Out :=
  let m := st.core.mem; let d := st.core.dec; let ex := st.core.exec
  let wb := wbCombEval { resetn := inp.resetn, exec := ex, dec := d }
  let mc := memCombEval {
    resetn := inp.resetn, mem := m, next_pc_hi := wb.next_pc_hi,
    reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2,
    latched_branch := ex.latched_branch,
    mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata }
  let iTrap := instrTrapLive d
  let alu := picoAluEval d ex.reg_op1 ex.reg_op2
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
      ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
      raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
      regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
      regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
      gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
      core_id := inp.core_id, clk_count := inp.clk_count }
  let (regsNext, regsOut) := picoRegsBioEvalStep st.cpuregs regsIn
  let mulIn : PicoFastMulIn :=
    { resetn := inp.resetn, pcpi_valid := ex.pcpi_valid, pcpi_insn := ex.pcpi_insn
      pcpi_rs1 := ex.reg_op1, pcpi_rs2 := ex.reg_op2 }
  let (mulNext, mulOut) := picoFastMulEvalStep st.pcpi_mul mulIn
  let fsmOut := stepCpuFsmEval {
    resetn := inp.resetn, exec := ex, dec := d, mem := m,
    instr_trap := iTrap, alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0,
    mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word,
    cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2,
    pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd,
    pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
  let decOut := stepDecodeLive {
    resetn := inp.resetn, dec := d, pcpi_insn := ex.pcpi_insn,
    mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched,
    mem_do_rinst_done := m.mem_do_rinst &&& mc.mem_done,
    next_decoder_trigger := fsmOut.next_decoder_trigger,
    next_decoder_pseudo := fsmOut.next_decoder_pseudo }
  let memNext := stepMemIfEval {
    resetn := inp.resetn, trap := ex.trap,
    mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata,
    mem := m, mc := mc,
    next_mem_wordsize := fsmOut.next_mem_wordsize,
    next_mem_do_prefetch := fsmOut.next_mem_do_prefetch,
    next_mem_do_rinst := fsmOut.next_mem_do_rinst,
    next_mem_do_rdata := fsmOut.next_mem_do_rdata,
    next_mem_do_wdata := fsmOut.next_mem_do_wdata }
  let stNext : PicoRv32State :=
    { core := { mem := memNext, dec := decOut.dec,
                exec := { fsmOut.exec with pcpi_insn := decOut.pcpi_insn } }
      cpuregs := regsNext, pcpi_mul := mulNext }
  let out : PicoRv32Out :=
    { trap := ex.trap, mem_valid := m.mem_valid, mem_instr := m.mem_instr
      mem_addr := m.mem_addr_hi ++ 0#2, mem_wdata := m.mem_wdata, mem_wstrb := m.mem_wstrb
      mem_la_read := mc.mem_la_read, mem_la_write := mc.mem_la_write
      mem_la_addr := mc.mem_la_addr, mem_la_wdata := mc.mem_la_wdata
      mem_la_wstrb := mc.mem_la_wstrb, regfifo_rd := regsOut.regfifo_rd
      regfifo_wdata := regsOut.regfifo_wdata, regfifo_wr := regsOut.regfifo_wr
      quanta_halt := regsOut.quanta_halt, gpio_set := regsOut.gpio_set
      gpio_clr := regsOut.gpio_clr, gpdir_set := regsOut.gpdir_set
      gpdir_clr := regsOut.gpdir_clr, gpio_set_valid := regsOut.gpio_set_valid
      gpio_clr_valid := regsOut.gpio_clr_valid, gpdir_set_valid := regsOut.gpdir_set_valid
      gpdir_clr_valid := regsOut.gpdir_clr_valid
      stalling_for_event := regsOut.stalling_for_event
      event_set := regsOut.event_set, event_set_valid := regsOut.event_set_valid
      event_clr := regsOut.event_clr, event_clr_valid := regsOut.event_clr_valid
      dbg_pc := ex.dbg_pc_hi ++ 0#1 }
  (stNext, out)

/-- **Exact Top-Level Step Bridge (`picoRv32Step_eq`):**
The live `1,202`-FF Quartz sequential module `Core.qPicoRv32.stepFn` agrees identically with
`picoRv32StepEval`. -/
theorem picoRv32Step_eq (st : PicoRv32State) (inp : PicoRv32In) :
    picoRv32Step st inp = picoRv32StepEval st inp := by
  have hWb : (Fsm.wbCombFn QType.interp QType.interpFn).interp =
      fun x => WbCombOut.toQ (wbCombEval (WbCombIn.ofQ x)) := by
    funext x
    have := wbCombLive_eq (WbCombIn.ofQ x); rw [WbCombIn.toQ_ofQ] at this
    exact (WbCombOut.toQ_ofQ _).symm.trans (congrArg WbCombOut.toQ this)
  have hMc : (MemIf.memCombFn QType.interp QType.interpFn).interp =
      fun x => MemCombOut.toQ (memCombEval (MemCombIn.ofQ x)) := by
    funext x
    have := memCombLive_eq (MemCombIn.ofQ x); rw [MemCombIn.toQ_ofQ] at this
    exact (MemCombOut.toQ_ofQ _).symm.trans (congrArg MemCombOut.toQ this)
  have hTr : (Decode.instrTrapFn QType.interp QType.interpFn).interp =
      fun x => instrTrapLive (PicoDecState.ofQ x) := by
    funext x; unfold instrTrapLive evalQFns; rw [PicoDecState.toQ_ofQ]
  have hAlu : (Alu.picoAluFn QType.interp QType.interpFn).interp =
      fun x =>
        let r := PicoAluIn.ofQ x
        PicoAluOut.toQ (picoAluEval r.dec r.reg_op1 r.reg_op2) := by
    funext x
    have := picoAluLive_eq (PicoAluIn.ofQ x); rw [PicoAluIn.toQ_ofQ] at this
    exact (PicoAluOut.toQ_ofQ _).symm.trans (congrArg PicoAluOut.toQ this)
  have hRegs : (PicoRegsBio.picoRegsBioStepFn QType.interp QType.interpFn).interp =
      fun x =>
        let r := picoRegsBioEvalStep (PicoRegsBioState.ofQ x.1) (PicoRegsBioIn.ofQ x.2)
        (PicoRegsBioState.toQ r.1, PicoRegsBioOut.toQ r.2) := by
    funext x
    have := picoRegsBioStepLive_eq (PicoRegsBioState.ofQ x.1) (PicoRegsBioIn.ofQ x.2)
    rw [PicoRegsBioState.toQ_ofQ, PicoRegsBioIn.toQ_ofQ] at this
    dsimp only at this
    have h1 := congrArg (fun p => PicoRegsBioState.toQ p.1) this
    have h2 := congrArg (fun p => PicoRegsBioOut.toQ p.2) this
    rw [PicoRegsBioState.toQ_ofQ] at h1; rw [PicoRegsBioOut.toQ_ofQ] at h2
    exact Prod.ext h1 h2
  have hMul : (PicoFastMul.picoFastMulStepFn QType.interp QType.interpFn).interp =
      fun x =>
        let r := picoFastMulEvalStep (PicoFastMulState.ofQ x.1) (PicoFastMulIn.ofQ x.2)
        (PicoFastMulState.toQ r.1, PicoFastMulOut.toQ r.2) := by
    funext x
    have := picoFastMulStepLive_eq (PicoFastMulState.ofQ x.1) (PicoFastMulIn.ofQ x.2)
    rw [PicoFastMulState.toQ_ofQ, PicoFastMulIn.toQ_ofQ] at this
    dsimp only at this
    have h1 := congrArg (fun p => PicoFastMulState.toQ p.1) this
    have h2 := congrArg (fun p => PicoFastMulOut.toQ p.2) this
    rw [PicoFastMulState.toQ_ofQ] at h1; rw [PicoFastMulOut.toQ_ofQ] at h2
    exact Prod.ext h1 h2
  have hFsm : (Fsm.stepCpuFsmFn QType.interp QType.interpFn).interp =
      fun x => StepFsmOut.toQ (stepCpuFsmEval (StepFsmIn.ofQ x)) := by
    funext x
    have := stepCpuFsmLive_eq (StepFsmIn.ofQ x); rw [StepFsmIn.toQ_ofQ] at this
    exact (StepFsmOut.toQ_ofQ _).symm.trans (congrArg StepFsmOut.toQ this)
  have hDec : (Decode.stepDecodeFn QType.interp QType.interpFn).interp =
      fun x => StepDecodeOut.toQ (stepDecodeLive (StepDecodeIn.ofQ x)) := by
    funext x; unfold stepDecodeLive evalQFns
    rw [StepDecodeIn.toQ_ofQ, StepDecodeOut.toQ_ofQ]
  have hMem : (MemIf.stepMemIfFn QType.interp QType.interpFn).interp =
      fun x => PicoMemState.toQ (stepMemIfEval (StepMemIfIn.ofQ x)) := by
    funext x
    have := stepMemIfLive_eq (StepMemIfIn.ofQ x); rw [StepMemIfIn.toQ_ofQ] at this
    exact (PicoMemState.toQ_ofQ _).symm.trans (congrArg PicoMemState.toQ this)
  unfold picoRv32Step Core.qPicoRv32 mkSeq QSeqModule.stepFn Core.picoRv32StepFn
  rw [bindQFns_interp, hWb, bindQFns_interp, hMc, bindQFns_interp, hTr, bindQFns_interp, hAlu,
      bindQFns_interp, hRegs, bindQFns_interp, hMul, bindQFns_interp, hFsm, bindQFns_interp, hDec,
      bindQFns_interp, hMem]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    PicoRv32State.qtype, PicoLocalState.qtype, PicoRv32Out.qtype, PicoExecState.qtype,
    WbCombIn.qtype, MemCombIn.qtype, PicoAluIn.qtype, PicoRegsBioIn.qtype, PicoFastMulIn.qtype,
    StepFsmIn.qtype, StepDecodeIn.qtype, StepMemIfIn.qtype,
    PicoRv32State.toQ, PicoRv32State.ofQ, PicoRv32In.toQ, PicoRv32Out.ofQ,
    PicoLocalState.toQ, PicoLocalState.ofQ,
    WbCombIn.ofQ, WbCombOut.toQ, MemCombIn.ofQ, MemCombOut.toQ,
    PicoAluIn.ofQ, PicoAluOut.toQ, PicoRegsBioIn.ofQ, PicoRegsBioOut.toQ,
    PicoFastMulIn.ofQ, PicoFastMulOut.toQ, StepFsmIn.ofQ, StepFsmOut.toQ,
    StepDecodeIn.ofQ, StepDecodeOut.toQ, StepMemIfIn.ofQ]
  simp only [PicoRegsBioState.ofQ_toQ, PicoFastMulState.ofQ_toQ,
    PicoExecState.ofQ_toQ, PicoDecState.ofQ_toQ, PicoMemState.ofQ_toQ]
  unfold picoRv32StepEval
  dsimp only [PicoExecState.toQ, PicoExecState.ofQ, PicoMemState.toQ, PicoMemState.ofQ,
    PicoDecState.toQ, PicoDecState.ofQ, PicoInstrFlow.toQ, PicoInstrFlow.ofQ,
    PicoInstrMem.toQ, PicoInstrMem.ofQ, PicoInstrAluImm.toQ, PicoInstrAluImm.ofQ,
    PicoInstrAluReg.toQ, PicoInstrAluReg.ofQ, PicoClassFlags.toQ, PicoClassFlags.ofQ,
    QType.structUpdAt, QType.structGetAt]
  rfl

/-! ## 4. Synchronous Reset & Post-Reset SP Initialization (`qPicoRv32.stepFn`) -/

/-- Predicate characterizing a clean fetch-ready state at 4-byte-aligned PC `pc30 ++ 0#2`
(reached immediately after reset + 1 post-reset SP-init cycle with `pc30 = 0#30`). -/
@[expose] def FetchReadyState (s : PicoRv32State) (pc30 : BitVec 30) : Prop :=
  s.core.exec.cpu_state = cpuStateFetch ∧
  s.core.exec.trap = 0#1 ∧
  s.core.exec.reg_next_pc_hi = pc30 ++ 0#1 ∧
  s.core.exec.latched_store = 0#1 ∧
  s.core.exec.latched_branch = 0#1 ∧
  s.core.exec.latched_stalu = 0#1 ∧
  s.core.exec.pcpi_valid = 0#1 ∧
  s.core.dec.decoder_trigger = 0#1 ∧
  s.core.dec.decoder_pseudo_trigger = 0#1 ∧
  s.core.mem.mem_state = 0#2 ∧
  s.core.mem.mem_valid = 0#1 ∧
  s.core.mem.mem_do_prefetch = 0#1 ∧
  s.core.mem.mem_do_rinst = 1#1 ∧
  s.core.mem.mem_do_rdata = 0#1 ∧
  s.core.mem.mem_do_wdata = 0#1 ∧
  s.core.mem.mem_la_secondword = 0#1 ∧
  s.core.mem.prefetched_high_word = 0#1 ∧
  s.core.mem.clear_prefetched_high_word_q = 0#1 ∧
  s.core.mem.last_mem_valid = 0#1 ∧
  s.pcpi_mul.active = 0#2

private theorem memCombEval_reset_clrPhw (m : PicoMemState) (np : BitVec 31)
    (op1 op2 : BitVec 32) (lb rdy : BitVec 1) (rd : BitVec 32) :
    (memCombEval ⟨0#1, m, np, op1, op2, lb, rdy, rd⟩).clear_prefetched_high_word = 1#1 := by
  unfold memCombEval; dsimp only
  simp only [show (0#1 != 0#1) = false from rfl, Bool.not_false, Bool.or_true, ↓reduceIte]; rfl

private theorem mul_active_idle (stM : PicoFastMulState) (i r1 r2 : BitVec 32)
    (hAct : stM.active = 0#2) :
    (picoFastMulEvalStep stM {
      resetn := 1#1, pcpi_valid := 0#1, pcpi_insn := i,
      pcpi_rs1 := r1, pcpi_rs2 := r2 }).1.active = 0#2 := by
  cases stM; dsimp only at hAct ⊢; subst hAct
  unfold picoFastMulEvalStep picoFastMulEvalNext; dsimp only
  simp only [show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    Bool.false_and, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem mul_upd_active_idle (stM : PicoFastMulState) (i r1 r2 : BitVec 32) :
    let m' := (picoFastMulEvalStep { stM with active := 0#2 } {
      resetn := 1#1, pcpi_valid := 0#1, pcpi_insn := i,
      pcpi_rs1 := r1, pcpi_rs2 := r2 }).1
    m' = { m' with active := 0#2 } := by
  have h := mul_active_idle { stM with active := 0#2 } i r1 r2 rfl
  generalize (picoFastMulEvalStep _ _).1 = m' at h ⊢
  cases m'; dsimp only at h ⊢; rw [h]

/-- **Synchronous Reset Theorem (`qPicoRv32_reset_step`):**
Asserting active-low `inp.resetn = 0#1` from ANY state `st` puts every resettable flop across
`core.exec`, `core.mem`, `core.dec`, `cpuregs`, and `pcpi_mul` into its exact silicon reset value
(including arming `latched_store = 1`, `latched_rd = 2`, `reg_out = stackAddr` for SP init). -/
theorem qPicoRv32_reset_step (st : PicoRv32State) (inp : PicoRv32In)
    (hRst : inp.resetn = 0#1) :
    let (s', out) := picoRv32Step st inp
    s'.core.exec.cpu_state = cpuStateFetch ∧
    s'.core.exec.reg_pc_hi = 0#31 ∧
    s'.core.exec.reg_next_pc_hi = 0#31 ∧
    s'.core.exec.trap = 0#1 ∧
    s'.core.exec.pcpi_valid = 0#1 ∧
    s'.core.exec.pcpi_timeout = 0#1 ∧
    s'.core.exec.pcpi_timeout_counter = 0xf#4 ∧
    s'.core.exec.latched_store = 1#1 ∧
    s'.core.exec.latched_stalu = 0#1 ∧
    s'.core.exec.latched_branch = 0#1 ∧
    s'.core.exec.latched_rd = 2#5 ∧
    s'.core.exec.reg_out = stackAddr ∧
    (st.core.exec.cpu_state ≠ cpuStateLdRs1 → s'.core.exec.reg_sh = 0#5) ∧
    s'.core.mem.mem_state = 0#2 ∧
    s'.core.mem.mem_valid = 0#1 ∧
    s'.core.mem.mem_do_prefetch = 0#1 ∧
    s'.core.mem.mem_do_rinst = 0#1 ∧
    s'.core.mem.mem_do_rdata = 0#1 ∧
    s'.core.mem.mem_do_wdata = 0#1 ∧
    s'.core.mem.mem_la_secondword = 0#1 ∧
    s'.core.mem.mem_la_firstword_reg = 0#1 ∧
    s'.core.mem.last_mem_valid = 0#1 ∧
    s'.core.mem.prefetched_high_word = 0#1 ∧
    s'.core.mem.clear_prefetched_high_word_q = 1#1 ∧
    s'.core.dec.decoder_trigger = 0#1 ∧
    s'.core.dec.decoder_pseudo_trigger = 0#1 ∧
    s'.cpuregs.regs = st.cpuregs.regs ∧
    s'.cpuregs.gpio_mask = 0xffffffff#32 ∧
    s'.cpuregs.event_mask = 0#32 ∧
    s'.pcpi_mul.active = 0#2 ∧
    s'.pcpi_mul.shift_out = 0#1 ∧
    out.mem_la_read = 0#1 ∧
    out.mem_la_write = 0#1 := by
  cases inp; dsimp only at hRst; subst hRst
  rw [picoRv32Step_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl,
    by dsimp only [picoRv32StepEval, stepMemIfEval]; rw [memCombEval_reset_clrPhw]; rfl,
    by dsimp only [picoRv32StepEval, stepMemIfEval]; rw [memCombEval_reset_clrPhw],
    by dsimp only [picoRv32StepEval]; rw [stepDecodeLive_eq]
       dsimp only [stepCpuFsmEval, memCombEval]
       simp only [show (0#1 != 0#1) = false from rfl, show BitVec.ofBool false = 0#1 from rfl,
         Bool.false_and, Bool.and_false]; rfl,
    by dsimp only [picoRv32StepEval]; rw [stepDecodeLive_eq]; rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro hNe
  dsimp only [picoRv32StepEval, stepCpuFsmEval]
  simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]

private theorem mkIn_eq (inp : PicoRv32In) {r1 r2 : BitVec 1}
    (h1 : inp.resetn = r1) (h2 : inp.mem_ready = r2) :
    inp = { inp with resetn := r1, mem_ready := r2 } := by
  cases inp; dsimp only at h1 h2; rw [h1, h2]

private theorem mkIn_rdata_eq (inp : PicoRv32In) {r1 r2 : BitVec 1} {rd : BitVec 32}
    (h1 : inp.resetn = r1) (h2 : inp.mem_ready = r2) (h3 : inp.mem_rdata = rd) :
    inp = { inp with resetn := r1, mem_ready := r2, mem_rdata := rd } := by
  cases inp; dsimp only at h1 h2 h3; rw [h1, h2, h3]

private theorem post_reset_sp_init_lit (m : PicoMemState) (d : PicoDecState) (ex : PicoExecState)
    (regs0 : QVec (BitVec 32) 15) (gm em : BitVec 32) (mul : PicoFastMulState)
    (inp1 : PicoRv32In) :
    let sR0 : PicoRv32State :=
      { core := {
          mem := { m with
            mem_state := 0#2, mem_valid := 0#1, mem_do_prefetch := 0#1, mem_do_rinst := 0#1
            mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
            last_mem_valid := 0#1, prefetched_high_word := 0#1 }
          dec := { d with decoder_trigger := 0#1 }
          exec := { ex with
            cpu_state := cpuStateFetch, reg_next_pc_hi := 0#31, trap := 0#1, pcpi_valid := 0#1
            latched_store := 1#1, latched_stalu := 0#1, latched_branch := 0#1
            latched_rd := 2#5, reg_out := stackAddr } }
        cpuregs := ⟨regs0, gm, em⟩
        pcpi_mul := { mul with active := 0#2 } }
    let i1 : PicoRv32In := { inp1 with resetn := 1#1, mem_ready := 0#1 }
    let s1 := (picoRv32Step sR0 i1).1
    s1.cpuregs.regs = writeReg regs0 2#4 stackAddr ∧ FetchReadyState s1 0#30 := by
  intro sR0 i1 s1
  rw [show s1 = (picoRv32StepEval sR0 i1).1 from congrArg Prod.fst (picoRv32Step_eq sR0 i1)]
  refine ⟨
    by dsimp only [picoRv32StepEval, wbCombEval, picoRegsBioEvalStep, picoRegsBioEvalNext, sR0, i1]
       rw [show (0#1 ++ 2#5 : BitVec 6) = 2#6 by decide,
           show (2#6 : BitVec 6).extractLsb' 4 2 = 0#2 by decide,
           show (2#6 : BitVec 6).extractLsb' 0 4 = 2#4 by decide]; rfl,
    rfl, rfl,
    by exact (by decide : ((0#31 ++ 0#1 : BitVec 32).extractLsb' 1 31) = 0#30 ++ 0#1),
    rfl, rfl, rfl, rfl,
    by dsimp only [picoRv32StepEval, sR0, i1]; rw [stepDecodeLive_eq]; rfl,
    by dsimp only [picoRv32StepEval, sR0, i1]; rw [stepDecodeLive_eq]; rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mul_active_idle _ _ _ _ rfl⟩

/-- **Post-Reset SP Initialization Theorem (`qPicoRv32_post_reset_sp_init`):**
One cycle after `qPicoRv32_reset_step` with `inp1.resetn = 1#1` and `inp1.mem_ready = 0#1`,
the core commits `x2 (sp) := stackAddr = 0x0000_0fff` to `cpuregs.regs` and enters
`FetchReadyState s1 0#30`. -/
theorem qPicoRv32_post_reset_sp_init (st : PicoRv32State) (inpR inp1 : PicoRv32In)
    (hRst : inpR.resetn = 0#1) (hRun : inp1.resetn = 1#1) (hRdy : inp1.mem_ready = 0#1) :
    let sR := (picoRv32Step st inpR).1
    let s1 := (picoRv32Step sR inp1).1
    s1.cpuregs.regs = writeReg st.cpuregs.regs 2#4 stackAddr ∧
    FetchReadyState s1 0#30 := by
  dsimp only
  have hR := qPicoRv32_reset_step st inpR hRst
  dsimp only at hR
  generalize (picoRv32Step st inpR).1 = sR0 at hR ⊢
  rcases hR with ⟨hCs, _, hNpc, hTrap, hPv, _, _, hLs, hLsa, hLb, hLrd, hRout, _,
    hMs, hMv, hPref, hRinst, hRdata, hWdata, hSec, _, hLmv, hPhw, _, hDt, _,
    hRegs, _, _, hAct, _, _, _⟩
  have hS : sR0 = {
      core := {
        mem := { sR0.core.mem with
          mem_state := 0#2, mem_valid := 0#1, mem_do_prefetch := 0#1, mem_do_rinst := 0#1
          mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
          last_mem_valid := 0#1, prefetched_high_word := 0#1 }
        dec := { sR0.core.dec with decoder_trigger := 0#1 }
        exec := { sR0.core.exec with
          cpu_state := cpuStateFetch, reg_next_pc_hi := 0#31, trap := 0#1, pcpi_valid := 0#1
          latched_store := 1#1, latched_stalu := 0#1, latched_branch := 0#1
          latched_rd := 2#5, reg_out := stackAddr } }
      cpuregs := ⟨st.cpuregs.regs, sR0.cpuregs.gpio_mask, sR0.cpuregs.event_mask⟩
      pcpi_mul := { sR0.pcpi_mul with active := 0#2 } } := by
    rcases sR0 with ⟨⟨m, d, ex⟩, regs, mul⟩
    refine congr (congr (congrArg PicoRv32State.mk ?_) ?_) ?_
    · refine congr (congr (congrArg PicoLocalState.mk ?_) ?_) ?_
      · cases m; dsimp only at hMs hMv hPref hRinst hRdata hWdata hSec hLmv hPhw ⊢
        rw [hMs, hMv, hPref, hRinst, hRdata, hWdata, hSec, hLmv, hPhw]
      · cases d; dsimp only at hDt ⊢; rw [hDt]
      · cases ex; dsimp only at hCs hNpc hTrap hPv hLs hLsa hLb hLrd hRout ⊢
        rw [hCs, hNpc, hTrap, hPv, hLs, hLsa, hLb, hLrd, hRout]
    · cases regs; dsimp only at hRegs ⊢; rw [hRegs]
    · cases mul; dsimp only at hAct ⊢; rw [hAct]
  rw [hS, mkIn_eq inp1 hRun hRdy]
  exact post_reset_sp_init_lit sR0.core.mem sR0.core.dec sR0.core.exec st.cpuregs.regs
    sR0.cpuregs.gpio_mask sR0.cpuregs.event_mask sR0.pcpi_mul inp1

/-! ## 5. Worked 6-Cycle `OP-REG` Execution Theorem (`qPicoRv32_exec_opReg`) -/

/-- Pure RV32I register-register ALU result for all 10 `OP` encodings (`ADD`..`AND`). -/
@[expose] def opRegSpec (f7 : BitVec 7) (f3 : BitVec 3) (v1 v2 : BitVec 32) : BitVec 32 :=
  let shamt := (v2.extractLsb' 0 5).toNat
  if f3 == 0#3 then (if f7 == 0x20#7 then v1 - v2 else v1 + v2)
  else if f3 == 1#3 then v1 <<< shamt
  else if f3 == 2#3 then (BitVec.ofBool (v1.slt v2)).setWidth 32
  else if f3 == 3#3 then (BitVec.ofBool (v1.ult v2)).setWidth 32
  else if f3 == 4#3 then v1 ^^^ v2
  else if f3 == 5#3 then (if f7 == 0x20#7 then v1.sshiftRight shamt else v1 >>> shamt)
  else if f3 == 6#3 then v1 ||| v2
  else v1 &&& v2

private theorem reg5_lo16_hi2 (r : BitVec 5) (h : r.extractLsb' 4 1 = 0#1) :
    (0#1 ++ r : BitVec 6).extractLsb' 4 2 = 0#2 ∧
    (0#1 ++ r : BitVec 6).extractLsb' 0 4 = r.extractLsb' 0 4 := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ =>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      have h0 := congrArg (fun x => x.getLsbD 0) h
      simp only [BitVec.getLsbD_extractLsb', show 0 < 1 by decide, decide_true,
        Bool.true_and, Nat.add_zero] at h0
      exact h0
    | 1, _ => simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl
    | k + 2, hi => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 k))
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide)]

private theorem pc_cat_eq (pc30 : BitVec 30) :
    (pc30 ++ 0#1 ++ 0#1 : BitVec 32) = pc30 ++ 0#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  match i with
  | 0 => simp only [BitVec.getLsbD_append]; rfl
  | 1 => simp only [BitVec.getLsbD_append]; rfl
  | k + 2 =>
    simp only [BitVec.getLsbD_append, Nat.not_lt.mpr (Nat.le_add_left 1 (k + 1)),
      Nat.not_lt.mpr (Nat.le_add_left 2 k), show k + 2 - 1 = k + 1 from rfl,
      show k + 1 - 1 = k from rfl, show k + 2 - 2 = k from rfl,
      Nat.not_lt.mpr (Nat.le_add_left 1 k), ↓reduceIte]

private theorem pc_add4_eq (pc30 : BitVec 30) :
    (pc30 ++ 0#2 : BitVec 32) + 4#32 = (pc30 + 1#30) ++ 0#2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_add]
  rw [show (0#2 : BitVec 2).toNat = 0 from rfl, show (4#32 : BitVec 32).toNat = 4 from rfl,
    show (1#30 : BitVec 30).toNat = 1 from rfl, Nat.or_zero, Nat.or_zero,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 from rfl,
    show (2 ^ 32 : Nat) = 2 ^ 30 * 4 from by decide,
    show pc30.toNat * 4 + 4 = (pc30.toNat + 1) * 4 by rw [Nat.add_mul, Nat.one_mul],
    Nat.mul_mod_mul_right]

private theorem pc_align_add4 (pc30 : BitVec 30) :
    ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31 ++ 0#1 =
      (pc30 ++ 0#2 : BitVec 32) + 4#32 := by
  rw [pc_cat_eq, pc_add4_eq, ← pc_cat_eq (pc30 + 1#30)]
  rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]

private theorem pc_add4_bit1 (pc30 : BitVec 30) :
    (((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31).extractLsb' 0 1 = 0#1 := by
  rw [pc_cat_eq, pc_add4_eq, ← pc_cat_eq (pc30 + 1#30)]
  rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self,
    DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self]

private def zeroFlow : PicoInstrFlow :=
  ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩

private def zeroAi : PicoInstrAluImm :=
  ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩

private def opRegAluReg (f7 : BitVec 7) (f3 : BitVec 3) : PicoInstrAluReg :=
  { instr_add := BitVec.ofBool ((f3 == 0#3) && (f7 == 0#7))
    instr_sub := BitVec.ofBool ((f3 == 0#3) && (f7 == 0x20#7))
    instr_sll := BitVec.ofBool ((f3 == 1#3) && (f7 == 0#7))
    instr_slt := BitVec.ofBool ((f3 == 2#3) && (f7 == 0#7))
    instr_sltu := BitVec.ofBool ((f3 == 3#3) && (f7 == 0#7))
    instr_xor := BitVec.ofBool ((f3 == 4#3) && (f7 == 0#7))
    instr_srl := BitVec.ofBool ((f3 == 5#3) && (f7 == 0#7))
    instr_sra := BitVec.ofBool ((f3 == 5#3) && (f7 == 0x20#7))
    instr_or := BitVec.ofBool ((f3 == 6#3) && (f7 == 0#7))
    instr_and := BitVec.ofBool ((f3 == 7#3) && (f7 == 0#7)) }

private def mkDec2F (d : PicoDecState) (rd : BitVec 5) : PicoDecState :=
  { d with
    decoder_trigger := 1#1, decoder_pseudo_trigger := 0#1
    compressed_instr := 0#1, decoded_rd := rd
    flow := { d.flow with instr_jal := 0#1, instr_jalr := 0#1 } }

private def mkDec3F (d : PicoDecState) (rs1 rs2 : BitVec 5) (ar : PicoInstrAluReg) :
    PicoDecState :=
  { d with
    decoder_trigger := 0#1, decoded_rs1 := rs1, decoded_rs2 := rs2
    flow := zeroFlow, aluImm := zeroAi, aluReg := ar
    cls := { d.cls with
      is_lui_auipc_jal := 0#1, is_lb_lh_lw_lbu_lhu := 0#1
      is_slli_srli_srai := 0#1, is_jalr_addi_slti_sltiu_xori_ori_andi := 0#1
      is_sb_sh_sw := 0#1, is_beq_bne_blt_bge_bltu_bgeu := 0#1 } }

private def mkDec4 (d : PicoDecState) (ar : PicoInstrAluReg) : PicoDecState :=
  { d with
    decoder_trigger := 0#1, flow := zeroFlow, aluImm := zeroAi, aluReg := ar
    cls := { d.cls with
      is_beq_bne_blt_bge_bltu_bgeu := 0#1
      is_lui_auipc_jal_jalr_addi_add_sub := ar.instr_add ||| ar.instr_sub
      is_slti_blt_slt := ar.instr_slt
      is_sltiu_bltu_sltu := ar.instr_sltu
      is_compare := ar.instr_slt ||| ar.instr_sltu } }

private def mkSt0 (s : PicoRv32State) (pc30 : BitVec 30) : PicoRv32State :=
  { core := {
      mem := { s.core.mem with
        mem_state := 0#2, mem_valid := 0#1, mem_do_prefetch := 0#1, mem_do_rinst := 1#1
        mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
        prefetched_high_word := 0#1, clear_prefetched_high_word_q := 0#1, last_mem_valid := 0#1 }
      dec := { s.core.dec with decoder_trigger := 0#1, decoder_pseudo_trigger := 0#1 }
      exec := { s.core.exec with
        cpu_state := cpuStateFetch, trap := 0#1, reg_next_pc_hi := pc30 ++ 0#1
        latched_store := 0#1, latched_branch := 0#1, latched_stalu := 0#1, pcpi_valid := 0#1 } }
    cpuregs := s.cpuregs
    pcpi_mul := { s.pcpi_mul with active := 0#2 } }

private def mkSt1 (s : PicoRv32State) (pc30 : BitVec 30) (regs : QVec (BitVec 32) 15) :
    PicoRv32State :=
  { core := {
      mem := { s.core.mem with
        mem_state := 1#2, mem_valid := 1#1, mem_instr := 1#1, mem_addr_hi := pc30
        mem_do_prefetch := 0#1, mem_do_rinst := 1#1, mem_do_rdata := 0#1, mem_do_wdata := 0#1
        mem_la_secondword := 0#1, mem_la_firstword_reg := 0#1, last_mem_valid := 0#1
        prefetched_high_word := 0#1, clear_prefetched_high_word_q := 0#1 }
      dec := { s.core.dec with decoder_trigger := 0#1, decoder_pseudo_trigger := 0#1 }
      exec := { s.core.exec with
        cpu_state := cpuStateFetch, trap := 0#1, reg_next_pc_hi := pc30 ++ 0#1
        latched_store := 0#1, latched_branch := 0#1, latched_stalu := 0#1, pcpi_valid := 0#1 } }
    cpuregs := { s.cpuregs with regs := regs }
    pcpi_mul := { s.pcpi_mul with active := 0#2 } }

private def mkSt2 (s : PicoRv32State) (pc30 : BitVec 30) (w : BitVec 32) (dec : PicoDecState)
    (regs : QVec (BitVec 32) 15) : PicoRv32State :=
  { core := {
      mem := { s.core.mem with
        mem_rdata_q := w, mem_state := 0#2, mem_valid := 0#1, mem_do_prefetch := 0#1
        mem_do_rinst := 0#1, mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
        prefetched_high_word := 0#1, clear_prefetched_high_word_q := 0#1, last_mem_valid := 0#1 }
      dec := dec
      exec := { s.core.exec with
        cpu_state := cpuStateFetch, trap := 0#1, reg_next_pc_hi := pc30 ++ 0#1
        latched_store := 0#1, latched_branch := 0#1, latched_stalu := 0#1, pcpi_valid := 0#1 } }
    cpuregs := { s.cpuregs with regs := regs }
    pcpi_mul := { s.pcpi_mul with active := 0#2 } }

private def mkSt3 (s : PicoRv32State) (pc30 : BitVec 30) (rd : BitVec 5) (dec : PicoDecState)
    (regs : QVec (BitVec 32) 15) : PicoRv32State :=
  { core := {
      mem := { s.core.mem with
        mem_state := 0#2, mem_valid := 0#1, mem_do_prefetch := 1#1, mem_do_rinst := 0#1
        mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
        prefetched_high_word := 0#1, clear_prefetched_high_word_q := 0#1, last_mem_valid := 0#1 }
      dec := dec
      exec := { s.core.exec with
        cpu_state := cpuStateLdRs1, trap := 0#1, reg_pc_hi := pc30 ++ 0#1
        reg_next_pc_hi := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
        latched_store := 0#1, latched_branch := 0#1, latched_stalu := 0#1, latched_rd := rd
        pcpi_valid := 0#1 } }
    cpuregs := { s.cpuregs with regs := regs }
    pcpi_mul := { s.pcpi_mul with active := 0#2 } }

private def mkSt4 (s : PicoRv32State) (pc30 : BitVec 30) (rd : BitVec 5) (v1 v2 : BitVec 32)
    (ar : PicoInstrAluReg) (regs : QVec (BitVec 32) 15) : PicoRv32State :=
  { core := {
      mem := { s.core.mem with
        mem_valid := 1#1, mem_state := 1#2, mem_do_prefetch := 1#1, mem_do_rinst := 1#1
        mem_do_rdata := 0#1, mem_do_wdata := 0#1, mem_la_secondword := 0#1
        prefetched_high_word := 0#1, clear_prefetched_high_word_q := 0#1 }
      dec := mkDec4 s.core.dec ar
      exec := { s.core.exec with
        cpu_state := cpuStateExec, trap := 0#1, reg_pc_hi := pc30 ++ 0#1
        reg_next_pc_hi := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
        reg_op1 := v1, reg_op2 := v2, latched_store := 0#1, latched_branch := 0#1
        latched_stalu := 0#1, latched_rd := rd, pcpi_valid := 0#1 } }
    cpuregs := { s.cpuregs with regs := regs }
    pcpi_mul := { s.pcpi_mul with active := 0#2 } }

private def mkSt5 (s : PicoRv32State) (pc30 : BitVec 30) (rd : BitVec 5) (res : BitVec 32)
    (regs : QVec (BitVec 32) 15) : PicoRv32State :=
  { core := {
      mem := s.core.mem
      dec := { s.core.dec with decoder_trigger := 0#1 }
      exec := { s.core.exec with
        cpu_state := cpuStateFetch, trap := 0#1, reg_pc_hi := pc30 ++ 0#1
        reg_next_pc_hi := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
        alu_out_q := res, latched_store := 1#1, latched_stalu := 1#1
        latched_branch := 0#1, latched_rd := rd } }
    cpuregs := { s.cpuregs with regs := regs }
    pcpi_mul := s.pcpi_mul }

private theorem picoAluEval_opReg (d : PicoDecState) (v1 v2 : BitVec 32)
    (f7 : BitVec 7) (f3 : BitVec 3)
    (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3))) :
    (picoAluEval (mkDec4 d (opRegAluReg f7 f3)) v1 v2).alu_out = opRegSpec f7 f3 v1 v2 := by
  rcases hCase with rfl | ⟨rfl, rfl | rfl⟩
  · rcases DecodeProofs.bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · rfl

private theorem mem1_upd_eq {m : PicoMemState} {st : BitVec 2} {ma : BitVec 30}
    {v i pr ri rd wd sw fwr lmv phw cph : BitVec 1}
    (h1 : m.mem_state = st) (h2 : m.mem_valid = v) (h3 : m.mem_instr = i)
    (h4 : m.mem_addr_hi = ma) (h5 : m.mem_do_prefetch = pr) (h6 : m.mem_do_rinst = ri)
    (h7 : m.mem_do_rdata = rd) (h8 : m.mem_do_wdata = wd) (h9 : m.mem_la_secondword = sw)
    (h10 : m.mem_la_firstword_reg = fwr) (h11 : m.last_mem_valid = lmv)
    (h12 : m.prefetched_high_word = phw) (h13 : m.clear_prefetched_high_word_q = cph) :
    m = { m with
      mem_state := st, mem_valid := v, mem_instr := i, mem_addr_hi := ma
      mem_do_prefetch := pr, mem_do_rinst := ri, mem_do_rdata := rd, mem_do_wdata := wd
      mem_la_secondword := sw, mem_la_firstword_reg := fwr, last_mem_valid := lmv
      prefetched_high_word := phw, clear_prefetched_high_word_q := cph } := by
  cases m; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem mem2_upd_eq {m : PicoMemState} {rq : BitVec 32} {st : BitVec 2}
    {v pr ri rd wd sw phw cph lmv : BitVec 1}
    (h1 : m.mem_rdata_q = rq) (h2 : m.mem_state = st) (h3 : m.mem_valid = v)
    (h4 : m.mem_do_prefetch = pr) (h5 : m.mem_do_rinst = ri) (h6 : m.mem_do_rdata = rd)
    (h7 : m.mem_do_wdata = wd) (h8 : m.mem_la_secondword = sw)
    (h9 : m.prefetched_high_word = phw) (h10 : m.clear_prefetched_high_word_q = cph)
    (h11 : m.last_mem_valid = lmv) :
    m = { m with
      mem_rdata_q := rq, mem_state := st, mem_valid := v, mem_do_prefetch := pr
      mem_do_rinst := ri, mem_do_rdata := rd, mem_do_wdata := wd, mem_la_secondword := sw
      prefetched_high_word := phw, clear_prefetched_high_word_q := cph
      last_mem_valid := lmv } := by
  cases m; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem dec0_upd_eq {d : PicoDecState} {dt dpt : BitVec 1}
    (h1 : d.decoder_trigger = dt) (h2 : d.decoder_pseudo_trigger = dpt) :
    d = { d with decoder_trigger := dt, decoder_pseudo_trigger := dpt } := by
  cases d; dsimp only at h1 h2 ⊢; rw [h1, h2]

private theorem dec4_upd_eq {d : PicoDecState} {dt : BitVec 1}
    (h1 : d.decoder_trigger = dt) :
    d = { d with decoder_trigger := dt } := by
  cases d; dsimp only at h1 ⊢; rw [h1]

private theorem dec3F_upd_eq {d : PicoDecState} {rs1 rs2 : BitVec 5} {ar : PicoInstrAluReg}
    (hDt : d.decoder_trigger = 0#1) (hRs1 : d.decoded_rs1 = rs1) (hRs2 : d.decoded_rs2 = rs2)
    (hFl : d.flow = zeroFlow) (hAi : d.aluImm = zeroAi) (hAr : d.aluReg = ar)
    (h1 : d.cls.is_lui_auipc_jal = 0#1) (h2 : d.cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (h3 : d.cls.is_slli_srli_srai = 0#1)
    (h4 : d.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
    (h5 : d.cls.is_sb_sh_sw = 0#1) (h6 : d.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1) :
    d = mkDec3F d rs1 rs2 ar := by
  rcases d with ⟨dRd, dRs1, dRs2, dImm, dImmJ, dDt, dDpt, dCi, dFl, dMem, dAi, dAr, dCls⟩
  cases dCls; dsimp only [mkDec3F] at hDt hRs1 hRs2 hFl hAi hAr h1 h2 h3 h4 h5 h6 ⊢
  rw [hDt, hRs1, hRs2, hFl, hAi, hAr, h1, h2, h3, h4, h5, h6]

private theorem exec0_upd_eq {e : PicoExecState} {cs : BitVec 6} {npc : BitVec 31}
    {tr ls lb lsa pv : BitVec 1}
    (h1 : e.cpu_state = cs) (h2 : e.trap = tr) (h3 : e.reg_next_pc_hi = npc)
    (h4 : e.latched_store = ls) (h5 : e.latched_branch = lb)
    (h6 : e.latched_stalu = lsa) (h7 : e.pcpi_valid = pv) :
    e = { e with
      cpu_state := cs, trap := tr, reg_next_pc_hi := npc, latched_store := ls
      latched_branch := lb, latched_stalu := lsa, pcpi_valid := pv } := by
  cases e; dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢; rw [h1, h2, h3, h4, h5, h6, h7]

private theorem exec2_upd_eq {e : PicoExecState} {cs : BitVec 6} {pc npc : BitVec 31}
    {tr ls lb lsa pv : BitVec 1} {lrd : BitVec 5}
    (h1 : e.cpu_state = cs) (h2 : e.trap = tr) (h3 : e.reg_pc_hi = pc)
    (h4 : e.reg_next_pc_hi = npc) (h5 : e.latched_store = ls) (h6 : e.latched_branch = lb)
    (h7 : e.latched_stalu = lsa) (h8 : e.latched_rd = lrd) (h9 : e.pcpi_valid = pv) :
    e = { e with
      cpu_state := cs, trap := tr, reg_pc_hi := pc, reg_next_pc_hi := npc
      latched_store := ls, latched_branch := lb, latched_stalu := lsa
      latched_rd := lrd, pcpi_valid := pv } := by
  cases e; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem exec3_upd_eq {e : PicoExecState} {cs : BitVec 6} {pc npc : BitVec 31}
    {op1 op2 : BitVec 32} {tr ls lb lsa pv : BitVec 1} {lrd : BitVec 5}
    (h1 : e.cpu_state = cs) (h2 : e.trap = tr) (h3 : e.reg_pc_hi = pc)
    (h4 : e.reg_next_pc_hi = npc) (h5 : e.reg_op1 = op1) (h6 : e.reg_op2 = op2)
    (h7 : e.latched_store = ls) (h8 : e.latched_branch = lb)
    (h9 : e.latched_stalu = lsa) (h10 : e.latched_rd = lrd) (h11 : e.pcpi_valid = pv) :
    e = { e with
      cpu_state := cs, trap := tr, reg_pc_hi := pc, reg_next_pc_hi := npc
      reg_op1 := op1, reg_op2 := op2, latched_store := ls, latched_branch := lb
      latched_stalu := lsa, latched_rd := lrd, pcpi_valid := pv } := by
  cases e; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem exec4_upd_eq {e : PicoExecState} {cs : BitVec 6} {pc npc : BitVec 31}
    {aq : BitVec 32} {tr ls lsa lb : BitVec 1} {lrd : BitVec 5}
    (h1 : e.cpu_state = cs) (h2 : e.trap = tr) (h3 : e.reg_pc_hi = pc)
    (h4 : e.reg_next_pc_hi = npc) (h5 : e.alu_out_q = aq) (h6 : e.latched_store = ls)
    (h7 : e.latched_stalu = lsa) (h8 : e.latched_branch = lb) (h9 : e.latched_rd = lrd) :
    e = { e with
      cpu_state := cs, trap := tr, reg_pc_hi := pc, reg_next_pc_hi := npc
      alu_out_q := aq, latched_store := ls, latched_stalu := lsa
      latched_branch := lb, latched_rd := lrd } := by
  cases e; dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem opReg_cycle0 (s0 : PicoRv32State) (pc30 : BitVec 30) (inp0 : PicoRv32In) :
    let (s1, out0) := picoRv32Step (mkSt0 s0 pc30) { inp0 with resetn := 1#1, mem_ready := 0#1 }
    out0.mem_la_read = 1#1 ∧ out0.mem_la_addr = pc30 ++ 0#2 ∧
    s1 = mkSt1 s1 pc30 s0.cpuregs.regs := by
  have hPcBit0 : (pc30 ++ 0#1 : BitVec 31).extractLsb' 0 1 = 0#1 := by
    rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have hPcHi30 : (pc30 ++ 0#1 : BitVec 31).extractLsb' 1 30 = pc30 := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]
  have hLaAddr0 : (pc30 ++ 0#2 : BitVec 32).extractLsb' 2 30 = pc30 := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 2 - 2 = 0 by rfl, bv_extract_self]
  have hPcE : ((pc30 ++ 0#1) ++ 0#1 : BitVec 32).extractLsb' 1 31 = pc30 ++ 0#1 := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]
  let m0 := (mkSt0 s0 pc30).core.mem
  have hMc0 : let mi0 : MemCombIn := {
      resetn := 1#1, mem := m0, next_pc_hi := pc30 ++ 0#1,
      reg_op1 := s0.core.exec.reg_op1, reg_op2 := s0.core.exec.reg_op2,
      latched_branch := 0#1, mem_ready := 0#1, mem_rdata := inp0.mem_rdata }
    let mc0 := memCombEval mi0
    mc0 = { clear_prefetched_high_word := 0#1, mem_la_firstword := 0#1
            mem_la_use_prefetched_high_word := 0#1, mem_xfer := 0#1, mem_done := 0#1
            mem_la_read := 1#1, mem_la_write := 0#1, mem_la_addr := pc30 ++ 0#2
            mem_la_wdata := mc0.mem_la_wdata, mem_la_wstrb := mc0.mem_la_wstrb
            mem_rdata_latched := s0.core.mem.mem_rdata_q
            mem_rdata_word := mc0.mem_rdata_word } := by
    unfold memCombEval m0 mkSt0; dsimp only; rw [hPcBit0, hPcHi30]
    simp only [show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
      show (0#2 == 0#2) = true from rfl, show (0#2 != 0#2) = false from rfl,
      show (0#2 == 3#2) = false from rfl, Bool.or_false, Bool.or_true, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofBool false).zeroExtend 30 = 0#30 from rfl, BitVec.add_zero]
    rfl
  dsimp only [m0, mkSt0] at hMc0
  rw [picoRv32Step_eq]; dsimp only [picoRv32StepEval, mkSt0]
  rw [show wbCombEval _ =
      WbCombOut.mk (pc30 ++ 0#1) 0#1 0#1 0#1 (0#1 ++ s0.core.exec.latched_rd)
        (0#1 ++ s0.core.dec.decoded_rs1) (0#1 ++ s0.core.dec.decoded_rs2) 0#32 from rfl]
  rw [hMc0]
  refine ⟨rfl, rfl, ?_⟩
  unfold mkSt1; dsimp only
  refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) (mul_upd_active_idle _ _ _ _)
  refine congr (congr (congrArg PicoLocalState.mk ?_) ?_) ?_
  · exact mem1_upd_eq rfl rfl rfl (by dsimp only [stepMemIfEval]; exact hLaAddr0)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact dec0_upd_eq (by rw [stepDecodeLive_eq]; rfl) (by rw [stepDecodeLive_eq]; rfl)
  · exact exec0_upd_eq rfl rfl hPcE rfl rfl rfl rfl

private theorem opReg_cycle1 (s1 : PicoRv32State) (pc30 : BitVec 30) (w : BitVec 32)
    (regs0 : QVec (BitVec 32) 15) (inp1 : PicoRv32In) (hw32 : w.extractLsb' 0 2 = 3#2) :
    let s1' := mkSt1 s1 pc30 regs0
    let (s2, out1) := picoRv32Step s1' { inp1 with resetn := 1#1, mem_ready := 1#1, mem_rdata := w }
    out1.mem_valid = 1#1 ∧ out1.mem_instr = 1#1 ∧ out1.mem_addr = pc30 ++ 0#2 ∧
    s2 = mkSt2 s2 pc30 w (stepDecodeLive {
      resetn := 1#1, dec := s1'.core.dec, pcpi_insn := s1.core.exec.pcpi_insn,
      mem_rdata_q := s1.core.mem.mem_rdata_q, mem_rdata_latched := w,
      mem_do_rinst_done := 1#1, next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec
      regs0 := by
  have hPcBit0 : (pc30 ++ 0#1 : BitVec 31).extractLsb' 0 1 = 0#1 := by
    rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have hPcE : ((pc30 ++ 0#1) ++ 0#1 : BitVec 32).extractLsb' 1 31 = pc30 ++ 0#1 := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]
  let m1 := (mkSt1 s1 pc30 regs0).core.mem
  have hMc1 : let mi1 : MemCombIn := {
      resetn := 1#1, mem := m1, next_pc_hi := pc30 ++ 0#1,
      reg_op1 := s1.core.exec.reg_op1, reg_op2 := s1.core.exec.reg_op2,
      latched_branch := 0#1, mem_ready := 1#1, mem_rdata := w }
    let mc1 := memCombEval mi1
    mc1 = { clear_prefetched_high_word := 0#1, mem_la_firstword := 0#1
            mem_la_use_prefetched_high_word := 0#1, mem_xfer := 1#1, mem_done := 1#1
            mem_la_read := 0#1, mem_la_write := 0#1, mem_la_addr := mc1.mem_la_addr
            mem_la_wdata := mc1.mem_la_wdata, mem_la_wstrb := mc1.mem_la_wstrb
            mem_rdata_latched := w, mem_rdata_word := mc1.mem_rdata_word } := by
    unfold memCombEval m1 mkSt1; dsimp only; rw [hPcBit0]
    simp only [show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
      show (1#2 != 0#2) = true from rfl, show (1#2 == 0#2) = false from rfl,
      show (1#2 == 3#2) = false from rfl, Bool.or_false, Bool.true_or, Bool.or_true,
      Bool.false_and, Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only [m1, mkSt1] at hMc1
  dsimp only
  rw [picoRv32Step_eq]; dsimp only [picoRv32StepEval, mkSt1]
  rw [show wbCombEval _ =
      WbCombOut.mk (pc30 ++ 0#1) 0#1 0#1 0#1 (0#1 ++ s1.core.exec.latched_rd)
        (0#1 ++ s1.core.dec.decoded_rs1) (0#1 ++ s1.core.dec.decoded_rs2) 0#32 from rfl]
  rw [hMc1]
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold mkSt2; dsimp only
  refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) (mul_upd_active_idle _ _ _ _)
  refine congr (congr (congrArg PicoLocalState.mk ?_) ?_) ?_
  · exact mem2_upd_eq (by dsimp only [stepMemIfEval]; exact expandRvcMemLive_word32 _ _ _ _ hw32)
      rfl rfl rfl rfl rfl rfl rfl (by dsimp only [stepMemIfEval]; rw [hw32]; rfl) rfl rfl
  · exact congrArg (fun x => (stepDecodeLive x).dec)
      (by rw [show (1#1 &&& 1#1 : BitVec 1) = 1#1 by decide]; rfl)
  · exact exec0_upd_eq rfl rfl hPcE rfl rfl rfl rfl

private theorem opReg_cycle2 (s2 : PicoRv32State) (pc30 : BitVec 30) (w : BitVec 32) (rd : BitVec 5)
    (dec2 dec1 : PicoDecState) (pcpi1 curMq1 : BitVec 32) (regs0 : QVec (BitVec 32) 15)
    (inp2 : PicoRv32In) (hw32 : w.extractLsb' 0 2 = 3#2)
    (hDec2 : mkDec2F dec2 rd = (stepDecodeLive {
      resetn := 1#1, dec := dec1, pcpi_insn := pcpi1, mem_rdata_q := curMq1,
      mem_rdata_latched := w, mem_do_rinst_done := 1#1,
      next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec) :
    let s3 := (picoRv32Step (mkSt2 s2 pc30 w (mkDec2F dec2 rd) regs0)
      { inp2 with resetn := 1#1, mem_ready := 0#1 }).1
    s3 = mkSt3 s3 pc30 rd (decodePipe2 dec1 pcpi1 curMq1 w).dec regs0 := by
  have hPcE : ((pc30 ++ 0#1) ++ 0#1 : BitVec 32).extractLsb' 1 31 = pc30 ++ 0#1 := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]
  have hD3 : (stepDecodeLive {
      resetn := 1#1, dec := mkDec2F dec2 rd, pcpi_insn := s2.core.exec.pcpi_insn,
      mem_rdata_q := w, mem_rdata_latched := w,
      mem_do_rinst_done := 0#1 &&& 0#1, next_decoder_trigger := 0#1,
      next_decoder_pseudo := 0#1 }).dec = (decodePipe2 dec1 pcpi1 curMq1 w).dec := by
    rw [show (0#1 &&& 0#1 : BitVec 1) = 0#1 by decide]
    unfold decodePipe2
    have hExpW : expandRvcMemLive curMq1 w 1#1 1#1 1#1 = w :=
      expandRvcMemLive_word32 _ _ _ _ hw32
    dsimp only; rw [hExpW, ← hDec2, stepDecodeLive_eq, stepDecodeLive_eq]
  let m2 := (mkSt2 s2 pc30 w (mkDec2F dec2 rd) regs0).core.mem
  have hMc2 : let mi2 : MemCombIn := {
      resetn := 1#1, mem := m2, next_pc_hi := pc30 ++ 0#1,
      reg_op1 := s2.core.exec.reg_op1, reg_op2 := s2.core.exec.reg_op2,
      latched_branch := 0#1, mem_ready := 0#1, mem_rdata := inp2.mem_rdata }
    let mc2 := memCombEval mi2
    mc2 = { clear_prefetched_high_word := 0#1, mem_la_firstword := 0#1
            mem_la_use_prefetched_high_word := 0#1, mem_xfer := 0#1, mem_done := 0#1
            mem_la_read := 0#1, mem_la_write := 0#1, mem_la_addr := mc2.mem_la_addr
            mem_la_wdata := mc2.mem_la_wdata, mem_la_wstrb := mc2.mem_la_wstrb
            mem_rdata_latched := w, mem_rdata_word := mc2.mem_rdata_word } := rfl
  dsimp only [m2, mkSt2] at hMc2
  dsimp only
  rw [show (picoRv32Step _ _).1 = (picoRv32StepEval _ _).1 from
    congrArg Prod.fst (picoRv32Step_eq _ _)]
  dsimp only [picoRv32StepEval, mkSt2, mkDec2F]
  rw [show wbCombEval _ =
      WbCombOut.mk (pc30 ++ 0#1) 0#1 0#1 0#1 (0#1 ++ s2.core.exec.latched_rd)
        (0#1 ++ dec2.decoded_rs1) (0#1 ++ dec2.decoded_rs2) 0#32 from rfl]
  rw [hMc2]
  unfold mkSt3; dsimp only
  refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) (mul_upd_active_idle _ _ _ _)
  refine congr (congr (congrArg PicoLocalState.mk rfl) hD3) ?_
  exact exec2_upd_eq rfl rfl hPcE rfl rfl rfl rfl rfl rfl

private theorem opReg_cycle3_dec (d : PicoDecState) (rs1 rs2 : BitVec 5) (ar : PicoInstrAluReg)
    (pi mq : BitVec 32) :
    let dec' := (stepDecodeLive {
      resetn := 1#1, dec := mkDec3F d rs1 rs2 ar, pcpi_insn := pi,
      mem_rdata_q := mq, mem_rdata_latched := mq,
      mem_do_rinst_done := 0#1 &&& 0#1, next_decoder_trigger := 0#1,
      next_decoder_pseudo := 0#1 }).dec
    dec' = mkDec4 dec' ar := by
  have h0or : ∀ x : BitVec 1, (0#1 ||| x) = x := fun x => by
    rcases bv1_cases x with rfl | rfl <;> rfl
  dsimp only [mkDec3F, mkDec4]; rw [stepDecodeLive_eq]; dsimp only [zeroFlow, zeroAi]
  simp only [show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (0#1 &&& 0#1 : BitVec 1) = 0#1 by decide, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, h0or]

private theorem opReg_cycle3 (s3 : PicoRv32State) (pc30 : BitVec 30) (rs1 rs2 rd : BitVec 5)
    (dec3 : PicoDecState) (ar : PicoInstrAluReg) (regs0 : QVec (BitVec 32) 15) (inp3 : PicoRv32In)
    (hRs1Lo : rs1.extractLsb' 4 1 = 0#1) (hRs2Lo : rs2.extractLsb' 4 1 = 0#1)
    (hTrap3 : instrTrapLive (mkDec3F dec3 rs1 rs2 ar) = 0#1) :
    let s4 := (picoRv32Step (mkSt3 s3 pc30 rd (mkDec3F dec3 rs1 rs2 ar) regs0)
      { inp3 with resetn := 1#1, mem_ready := 0#1 }).1
    let v1 := if rs1 != 0#5 then readReg regs0 (rs1.extractLsb' 0 4) else 0#32
    let v2 := if rs2 != 0#5 then readReg regs0 (rs2.extractLsb' 0 4) else 0#32
    s4 = mkSt4 s4 pc30 rd v1 v2 ar regs0 := by
  let nextPcHi : BitVec 31 := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
  have ⟨hRs1H, hRs1L⟩ := reg5_lo16_hi2 rs1 hRs1Lo
  have ⟨hRs2H, hRs2L⟩ := reg5_lo16_hi2 rs2 hRs2Lo
  let m3 := (mkSt3 s3 pc30 rd (mkDec3F dec3 rs1 rs2 ar) regs0).core.mem
  have hMc3 : let mi3 : MemCombIn := {
      resetn := 1#1, mem := m3, next_pc_hi := nextPcHi,
      reg_op1 := s3.core.exec.reg_op1, reg_op2 := s3.core.exec.reg_op2,
      latched_branch := 0#1, mem_ready := 0#1, mem_rdata := inp3.mem_rdata }
    let mc3 := memCombEval mi3
    mc3 = { clear_prefetched_high_word := 0#1, mem_la_firstword := 0#1
            mem_la_use_prefetched_high_word := 0#1, mem_xfer := 0#1, mem_done := 0#1
            mem_la_read := 1#1, mem_la_write := 0#1, mem_la_addr := mc3.mem_la_addr
            mem_la_wdata := mc3.mem_la_wdata, mem_la_wstrb := mc3.mem_la_wstrb
            mem_rdata_latched := s3.core.mem.mem_rdata_q
            mem_rdata_word := mc3.mem_rdata_word } := by
    unfold memCombEval m3 mkSt3; dsimp only [nextPcHi]; rw [pc_add4_bit1 pc30]; rfl
  dsimp only [m3, mkSt3] at hMc3
  dsimp only
  rw [show (picoRv32Step _ _).1 = (picoRv32StepEval _ _).1 from
    congrArg Prod.fst (picoRv32Step_eq _ _)]
  dsimp only [picoRv32StepEval, mkSt3]
  rw [show wbCombEval _ =
      WbCombOut.mk nextPcHi 0#1 1#1 1#1 (0#1 ++ rd) (0#1 ++ rs1) (0#1 ++ rs2) 0#32 from rfl]
  rw [hMc3, hTrap3]
  unfold mkSt4; dsimp only
  refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) (mul_upd_active_idle _ _ _ _)
  refine congr (congr (congrArg PicoLocalState.mk rfl) ?_) ?_
  · exact opReg_cycle3_dec dec3 rs1 rs2 ar s3.core.exec.pcpi_insn s3.core.mem.mem_rdata_q
  · exact exec3_upd_eq rfl rfl rfl rfl
      (by dsimp only [stepCpuFsmEval, fsmLdRs1Eval, picoRegsBioEvalStep, picoRegsBioEvalOut,
            picoRegsBioLookup, mkDec3F]; rw [hRs1H, hRs1L]; rfl)
      (by dsimp only [stepCpuFsmEval, fsmLdRs1Eval, picoRegsBioEvalStep, picoRegsBioEvalOut,
            picoRegsBioLookup, mkDec3F]; rw [hRs2H, hRs2L]; rfl)
      rfl rfl rfl rfl rfl

private theorem opReg_cycle4 (s4 : PicoRv32State) (pc30 : BitVec 30) (rd : BitVec 5)
    (v1 v2 : BitVec 32) (f7 : BitVec 7) (f3 : BitVec 3) (regs0 : QVec (BitVec 32) 15)
    (inp4 : PicoRv32In) (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3))) :
    let s5 := (picoRv32Step (mkSt4 s4 pc30 rd v1 v2 (opRegAluReg f7 f3) regs0)
      { inp4 with resetn := 1#1, mem_ready := 0#1 }).1
    s5 = mkSt5 s5 pc30 rd (opRegSpec f7 f3 v1 v2) regs0 := by
  let nextPcHi : BitVec 31 := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
  let m4 := (mkSt4 s4 pc30 rd v1 v2 (opRegAluReg f7 f3) regs0).core.mem
  have hMc4 : (memCombEval {
      resetn := 1#1, mem := m4, next_pc_hi := nextPcHi, reg_op1 := v1, reg_op2 := v2,
      latched_branch := 0#1, mem_ready := 0#1, mem_rdata := inp4.mem_rdata }).mem_done = 0#1 := by
    unfold memCombEval m4 mkSt4; dsimp only [nextPcHi]; rw [pc_add4_bit1 pc30]; rfl
  have hAlu := picoAluEval_opReg s4.core.dec v1 v2 f7 f3 hCase
  dsimp only [m4, mkSt4] at hMc4
  dsimp only
  rw [show (picoRv32Step _ _).1 = (picoRv32StepEval _ _).1 from
    congrArg Prod.fst (picoRv32Step_eq _ _)]
  dsimp only [picoRv32StepEval, mkSt4]
  rw [show wbCombEval _ =
      WbCombOut.mk nextPcHi 0#1 0#1 0#1 (0#1 ++ rd)
        (0#1 ++ s4.core.dec.decoded_rs1) (0#1 ++ s4.core.dec.decoded_rs2) 0#32 from rfl]
  unfold mkSt5; dsimp only
  refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) rfl
  refine congr (congr (congrArg PicoLocalState.mk rfl) ?_) ?_
  · exact dec4_upd_eq (by
      rw [stepDecodeLive_eq]; dsimp only [stepCpuFsmEval, fsmExecMemEval, mkDec4]; rw [hMc4]; rfl)
  · exact exec4_upd_eq rfl rfl rfl rfl hAlu rfl rfl rfl rfl

private theorem opReg_cycle5 (s5 : PicoRv32State) (pc30 : BitVec 30) (rd : BitVec 5)
    (res : BitVec 32) (regs0 : QVec (BitVec 32) 15) (inp5 : PicoRv32In)
    (hRdLo : rd.extractLsb' 4 1 = 0#1) :
    let s6 := (picoRv32Step (mkSt5 s5 pc30 rd res regs0)
      { inp5 with resetn := 1#1, mem_ready := 0#1 }).1
    let nextPcHi : BitVec 31 := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
    s6.core.exec.cpu_state = cpuStateFetch ∧ s6.core.exec.trap = 0#1 ∧
    s6.core.exec.latched_store = 0#1 ∧
    s6.core.exec.reg_pc_hi = nextPcHi ∧ s6.core.exec.reg_next_pc_hi = nextPcHi ∧
    s6.cpuregs.regs =
      if rd != 0#5 then writeReg regs0 (rd.extractLsb' 0 4) res else regs0 := by
  let nextPcHi : BitVec 31 := ((pc30 ++ 0#1 ++ 0#1 : BitVec 32) + 4#32).extractLsb' 1 31
  have ⟨hRdH, hRdL⟩ := reg5_lo16_hi2 rd hRdLo
  have hPcE : (nextPcHi ++ 0#1 : BitVec 32).extractLsb' 1 31 = nextPcHi := by
    rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 1 - 1 = 0 by rfl, bv_extract_self]
  dsimp only
  rw [show (picoRv32Step _ _).1 = (picoRv32StepEval _ _).1 from
    congrArg Prod.fst (picoRv32Step_eq _ _)]
  refine ⟨rfl, rfl, rfl, hPcE, hPcE, ?_⟩
  dsimp only [picoRv32StepEval, wbCombEval, picoRegsBioEvalStep, picoRegsBioEvalNext, mkSt5]
  rw [hRdH, hRdL]
  simp only [show (1#1 != 0#1) = true from rfl, show (0#1 != 0#1) = false from rfl,
    show (cpuStateFetch == cpuStateFetch) = true from rfl, show (0#2 == 0#2) = true from rfl,
    Bool.false_or, Bool.true_and, Bool.and_true, bv1_ofBool_bne_zero, Bool.false_eq_true,
    ↓reduceIte]

private theorem opReg_stage1_eq (dec1 : PicoDecState) (pcpi1 curMq1 w : BitVec 32) (rd : BitVec 5)
    (hop : w.extractLsb' 0 7 = opReg) (hrd : w.extractLsb' 7 5 = rd)
    (hw32 : w.extractLsb' 0 2 = 3#2) :
    let dec2 := (stepDecodeLive {
      resetn := 1#1, dec := dec1, pcpi_insn := pcpi1, mem_rdata_q := curMq1,
      mem_rdata_latched := w, mem_do_rinst_done := 1#1,
      next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec
    dec2 = mkDec2F dec2 rd := by
  dsimp only
  have hF : let dec2 := (stepDecodeLive {
      resetn := 1#1, dec := dec1, pcpi_insn := pcpi1, mem_rdata_q := curMq1,
      mem_rdata_latched := w, mem_do_rinst_done := 1#1,
      next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec
    dec2.decoder_trigger = 1#1 ∧ dec2.decoder_pseudo_trigger = 0#1 ∧
    dec2.flow.instr_jal = 0#1 ∧ dec2.flow.instr_jalr = 0#1 ∧
    dec2.compressed_instr = 0#1 ∧ dec2.decoded_rd = rd := by
    rw [stepDecodeLive_eq]; dsimp only
    rw [decodeStage1Live_word32 w hw32]; dsimp only; rw [hop, hrd]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hF
  generalize (stepDecodeLive {
    resetn := 1#1, dec := dec1, pcpi_insn := pcpi1, mem_rdata_q := curMq1,
    mem_rdata_latched := w, mem_do_rinst_done := 1#1,
    next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec = d2 at hF ⊢
  rcases hF with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases d2 with ⟨dRd, dRs1, dRs2, dImm, dImmJ, dDt, dDpt, dCi, dFl, dMem, dAi, dAr, dCls⟩
  cases dFl; dsimp only [mkDec2F] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6]

private theorem opReg_instrTrap_zero (dec : PicoDecState) (f7 : BitVec 7) (f3 : BitVec 3)
    (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3)))
    (hFl : dec.flow = zeroFlow)
    (hMem : dec.mem = ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩)
    (hAi : dec.aluImm = zeroAi) (hAr : dec.aluReg = opRegAluReg f7 f3) :
    instrTrapLive dec = 0#1 := by
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hCase with rfl | ⟨rfl, rfl | rfl⟩
  · rcases DecodeProofs.bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · rfl

private theorem opReg_stage2_eq (dec1 : PicoDecState) (pcpi1 curMq1 w : BitVec 32)
    (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3)))
    (hop : w.extractLsb' 0 7 = opReg) (hF3 : w.extractLsb' 12 3 = f3)
    (hrs1 : w.extractLsb' 15 5 = rs1) (hrs2 : w.extractLsb' 20 5 = rs2)
    (hF7 : w.extractLsb' 25 7 = f7) (hw32 : w.extractLsb' 0 2 = 3#2) :
    let dec3 := (decodePipe2 dec1 pcpi1 curMq1 w).dec
    dec3 = mkDec3F dec3 rs1 rs2 (opRegAluReg f7 f3) ∧
    instrTrapLive (mkDec3F dec3 rs1 rs2 (opRegAluReg f7 f3)) = 0#1 := by
  dsimp only
  have hP := decodePipe2_word32 dec1 pcpi1 curMq1 w hw32
  rcases hP with ⟨_, _, hRs1, hRs2, _, _, _, hFl, hMem, hAi, hAr,
    hLaj, hLd, hSh, hJai, hSt, hBr, _, _⟩
  simp only [hop, hF3, hF7] at hFl hMem hAi hAr hLaj hLd hSh hJai hSt hBr
  rw [hrs1] at hRs1; rw [hrs2] at hRs2
  have hDt : (decodePipe2 dec1 pcpi1 curMq1 w).dec.decoder_trigger = 0#1 :=
    (decodePipe2_eq _ _ _ _).2.2.2.2.2.2.1
  have hFl0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.flow = zeroFlow := by rw [hFl]; rfl
  have hMem0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.mem =
      ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩ := by rw [hMem]; rfl
  have hAi0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.aluImm = zeroAi := by rw [hAi]; rfl
  have hAr0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.aluReg = opRegAluReg f7 f3 := by rw [hAr]; rfl
  have hLaj0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_lui_auipc_jal = 0#1 := by
    rw [hLaj]; rfl
  have hLd0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 := by
    rw [hLd]; rfl
  have hSh0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_slli_srli_srai = 0#1 := by
    rw [hSh]; rfl
  have hJai0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi =
      0#1 := by rw [hJai]; rfl
  have hSt0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_sb_sh_sw = 0#1 := by rw [hSt]; rfl
  have hBr0 : (decodePipe2 dec1 pcpi1 curMq1 w).dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hBr]; rfl
  have hTrap := opReg_instrTrap_zero _ f7 f3 hCase hFl0 hMem0 hAi0 hAr0
  have hEq := dec3F_upd_eq hDt hRs1 hRs2 hFl0 hAi0 hAr0 hLaj0 hLd0 hSh0 hJai0 hSt0 hBr0
  exact ⟨hEq, by rwa [← hEq]⟩

/-- **Worked 6-Cycle `OP-REG` Execution Theorem (`qPicoRv32_exec_opReg`):**
Starting from any `FetchReadyState s0 pc30`, executing ANY of the 10 RV32I register-register
ALU instructions `w = encR f7 rs2 rs1 f3 rd opReg` (with `rd, rs1, rs2 < 16`, i.e., core registers
`x0..x15`) across 6 clock cycles of `Core.qPicoRv32.stepFn`:
- Cycle 0 (`fetch`): drives `out0.mem_la_read = 1`, `out0.mem_la_addr = pc30 ++ 0#2`
- Cycle 1 (`fetch`): drives `out1.mem_valid = 1`, `out1.mem_instr = 1`, `out1.mem_addr = pc`,
  latches `w` (`mem_ready = 1`) and runs stage-1 decode
- Cycle 2 (`fetch → ld_rs1`): runs stage-2 decode, advances `reg_next_pc` to `pc + 4`
- Cycle 3 (`ld_rs1 → exec`): reads `rs1`/`rs2` from `cpuregs.regs`, populates derived class flags
- Cycle 4 (`exec → fetch`): computes `opRegSpec f7 f3 v1 v2` into `alu_out_q`, arms writeback
- Cycle 5 (`fetch`): writes `rd` in `cpuregs.regs` (preserving `x0`), commits `pc := pc + 4`,
  clears `latched_store = 0`, `trap = 0`. -/
theorem qPicoRv32_exec_opReg (s0 : PicoRv32State) (pc30 : BitVec 30)
    (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3)))
    (hRs1Lo : rs1.extractLsb' 4 1 = 0#1) (hRs2Lo : rs2.extractLsb' 4 1 = 0#1)
    (hRdLo : rd.extractLsb' 4 1 = 0#1)
    (hReady : FetchReadyState s0 pc30)
    (inp0 inp1 inp2 inp3 inp4 inp5 : PicoRv32In)
    (hR0 : inp0.resetn = 1#1 ∧ inp0.mem_ready = 0#1)
    (hR1 : inp1.resetn = 1#1 ∧ inp1.mem_ready = 1#1 ∧
      inp1.mem_rdata = encR f7 rs2 rs1 f3 rd opReg)
    (hR2 : inp2.resetn = 1#1 ∧ inp2.mem_ready = 0#1)
    (hR3 : inp3.resetn = 1#1 ∧ inp3.mem_ready = 0#1)
    (hR4 : inp4.resetn = 1#1 ∧ inp4.mem_ready = 0#1)
    (hR5 : inp5.resetn = 1#1 ∧ inp5.mem_ready = 0#1) :
    let r0 := picoRv32Step s0 inp0;   let s1 := r0.1; let out0 := r0.2
    let r1 := picoRv32Step s1 inp1;   let s2 := r1.1; let out1 := r1.2
    let r2 := picoRv32Step s2 inp2;   let s3 := r2.1
    let r3 := picoRv32Step s3 inp3;   let s4 := r3.1
    let r4 := picoRv32Step s4 inp4;   let s5 := r4.1
    let r5 := picoRv32Step s5 inp5;   let s6 := r5.1
    let v1 := if rs1 != 0#5 then readReg s0.cpuregs.regs (rs1.extractLsb' 0 4) else 0#32
    let v2 := if rs2 != 0#5 then readReg s0.cpuregs.regs (rs2.extractLsb' 0 4) else 0#32
    -- Bus fetch handshakes
    out0.mem_la_read = 1#1 ∧
    out0.mem_la_addr = pc30 ++ 0#2 ∧
    out1.mem_valid = 1#1 ∧
    out1.mem_instr = 1#1 ∧
    out1.mem_addr = pc30 ++ 0#2 ∧
    -- Exact CPU FSM state trajectory: fetch → fetch → ld_rs1 → exec → fetch → fetch
    s1.core.exec.cpu_state = cpuStateFetch ∧
    s2.core.exec.cpu_state = cpuStateFetch ∧
    s3.core.exec.cpu_state = cpuStateLdRs1 ∧
    s4.core.exec.cpu_state = cpuStateExec ∧
    s5.core.exec.cpu_state = cpuStateFetch ∧
    s6.core.exec.cpu_state = cpuStateFetch ∧
    -- Architectural post-writeback state
    s6.core.exec.trap = 0#1 ∧
    s6.core.exec.latched_store = 0#1 ∧
    s6.core.exec.reg_pc_hi ++ 0#1 = (pc30 ++ 0#2) + 4#32 ∧
    s6.core.exec.reg_next_pc_hi ++ 0#1 = (pc30 ++ 0#2) + 4#32 ∧
    s6.cpuregs.regs =
      if rd != 0#5 then
        writeReg s0.cpuregs.regs (rd.extractLsb' 0 4) (opRegSpec f7 f3 v1 v2)
      else s0.cpuregs.regs := by
  dsimp only
  let w : BitVec 32 := encR f7 rs2 rs1 f3 rd opReg
  have ⟨hop, hrd, hF3, hrs1, hrs2, hF7⟩ :
      w.extractLsb' 0 7 = opReg ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = f7 :=
    encR_fields f7 rs2 rs1 f3 rd opReg
  have hw32 : w.extractLsb' 0 2 = 3#2 := by
    have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
    rw [hop] at this; exact this.symm
  have hS0 : s0 = mkSt0 s0 pc30 := by
    rcases hReady with ⟨hCs0, hTr0, hNpc0, hLs0, hLb0, hLsa0, hPv0, hDt0, hDpt0,
      hMs0, hMv0, hPr0, hRi0, hRd0, hWd0, hSec0, hPhw0, hCph0, hLmv0, hAct0⟩
    rcases s0 with ⟨⟨m, d, ex⟩, regs, mul⟩
    unfold mkSt0
    refine congr (congr (congrArg PicoRv32State.mk ?_) rfl) ?_
    · refine congr (congr (congrArg PicoLocalState.mk ?_) ?_) ?_
      · cases m; dsimp only at hMs0 hMv0 hPr0 hRi0 hRd0 hWd0 hSec0 hPhw0 hCph0 hLmv0 ⊢
        rw [hMs0, hMv0, hPr0, hRi0, hRd0, hWd0, hSec0, hPhw0, hCph0, hLmv0]
      · cases d; dsimp only at hDt0 hDpt0 ⊢; rw [hDt0, hDpt0]
      · cases ex; dsimp only at hCs0 hTr0 hNpc0 hLs0 hLb0 hLsa0 hPv0 ⊢
        rw [hCs0, hTr0, hNpc0, hLs0, hLb0, hLsa0, hPv0]
    · cases mul; dsimp only at hAct0 ⊢; rw [hAct0]
  have hC0 := opReg_cycle0 s0 pc30 inp0
  rw [← hS0, ← mkIn_eq inp0 hR0.1 hR0.2] at hC0
  generalize picoRv32Step s0 inp0 = r0 at hC0 ⊢
  rcases r0 with ⟨s1, out0⟩; dsimp only at hC0 ⊢; rcases hC0 with ⟨hO0Rd, hO0Ad, hS1⟩
  have hC1 := opReg_cycle1 s1 pc30 w s0.cpuregs.regs inp1 hw32
  dsimp only at hC1
  rw [← hS1, ← mkIn_rdata_eq inp1 hR1.1 hR1.2.1 hR1.2.2] at hC1
  generalize picoRv32Step s1 inp1 = r1 at hC1 ⊢
  rcases r1 with ⟨s2, out1⟩; dsimp only at hC1 ⊢; rcases hC1 with ⟨hO1V, hO1I, hO1A, hS2⟩
  let dec1 := s1.core.dec
  let dec2 := (stepDecodeLive {
    resetn := 1#1, dec := dec1, pcpi_insn := s1.core.exec.pcpi_insn,
    mem_rdata_q := s1.core.mem.mem_rdata_q, mem_rdata_latched := w,
    mem_do_rinst_done := 1#1, next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }).dec
  have hD2F : dec2 = mkDec2F dec2 rd :=
    opReg_stage1_eq dec1 s1.core.exec.pcpi_insn s1.core.mem.mem_rdata_q w rd hop hrd hw32
  have hS2F : s2 = mkSt2 s2 pc30 w (mkDec2F dec2 rd) s0.cpuregs.regs := by
    refine hS2.trans ?_; rw [← hD2F]
  have hC2 := opReg_cycle2 s2 pc30 w rd dec2 dec1 s1.core.exec.pcpi_insn s1.core.mem.mem_rdata_q
    s0.cpuregs.regs inp2 hw32 hD2F.symm
  rw [← hS2F, ← mkIn_eq inp2 hR2.1 hR2.2] at hC2
  generalize (picoRv32Step s2 inp2).1 = s3 at hC2 ⊢; dsimp only at hC2 ⊢
  let dec3 := (decodePipe2 dec1 s1.core.exec.pcpi_insn s1.core.mem.mem_rdata_q w).dec
  have ⟨hD3F, hTrap3⟩ : dec3 = mkDec3F dec3 rs1 rs2 (opRegAluReg f7 f3) ∧
      instrTrapLive (mkDec3F dec3 rs1 rs2 (opRegAluReg f7 f3)) = 0#1 :=
    opReg_stage2_eq dec1 s1.core.exec.pcpi_insn s1.core.mem.mem_rdata_q w
      f7 rs2 rs1 f3 hCase hop hF3 hrs1 hrs2 hF7 hw32
  have hS3F : s3 = mkSt3 s3 pc30 rd (mkDec3F dec3 rs1 rs2 (opRegAluReg f7 f3))
      s0.cpuregs.regs := by
    refine hC2.trans ?_; rw [← hD3F]
  have hC3 := opReg_cycle3 s3 pc30 rs1 rs2 rd dec3 (opRegAluReg f7 f3) s0.cpuregs.regs inp3
    hRs1Lo hRs2Lo hTrap3
  rw [← hS3F, ← mkIn_eq inp3 hR3.1 hR3.2] at hC3
  generalize (picoRv32Step s3 inp3).1 = s4 at hC3 ⊢; dsimp only at hC3 ⊢
  let v1 := if rs1 != 0#5 then readReg s0.cpuregs.regs (rs1.extractLsb' 0 4) else 0#32
  let v2 := if rs2 != 0#5 then readReg s0.cpuregs.regs (rs2.extractLsb' 0 4) else 0#32
  have hC4 := opReg_cycle4 s4 pc30 rd v1 v2 f7 f3 s0.cpuregs.regs inp4 hCase
  rw [← hC3, ← mkIn_eq inp4 hR4.1 hR4.2] at hC4
  generalize (picoRv32Step s4 inp4).1 = s5 at hC4 ⊢; dsimp only at hC4 ⊢
  have hC5 := opReg_cycle5 s5 pc30 rd (opRegSpec f7 f3 v1 v2) s0.cpuregs.regs inp5 hRdLo
  rw [← hC4, ← mkIn_eq inp5 hR5.1 hR5.2] at hC5
  generalize (picoRv32Step s5 inp5).1 = s6 at hC5 ⊢; dsimp only at hC5 ⊢
  rcases hC5 with ⟨hCs6, hTr6, hLs6, hPc6, hNpc6, hRegs6⟩
  exact ⟨hO0Rd, hO0Ad, hO1V, hO1I, hO1A,
    by rw [hS1]; rfl, by rw [hS2]; rfl, by rw [hC2]; rfl, by rw [hC3]; rfl, by rw [hC4]; rfl,
    hCs6, hTr6, hLs6, by rw [hPc6]; exact pc_align_add4 pc30,
    by rw [hNpc6]; exact pc_align_add4 pc30, hRegs6⟩

/-- **Non-Vacuity Witness (`qPicoRv32_exec_opReg_nonvacuous`):**
Concrete end-to-end execution starting from an arbitrary initial state `st0`:
reset (`resetn = 0`) → SP init (`x2 := 0x0000_0fff`) → 6-cycle execution of `ADD x3, x2, x2`
yields `x3 = 0x0000_1ffe`, `x2 = 0x0000_0fff`, `pc = 4`, `trap = 0`. -/
theorem qPicoRv32_exec_opReg_nonvacuous (st0 : PicoRv32State) :
    let mkIn (rstn rdy : BitVec 1) (rdata : BitVec 32) : PicoRv32In :=
      { resetn := rstn, mem_ready := rdy, mem_rdata := rdata
        regfifo_rdata_0 := 0#32, regfifo_rdata_1 := 0#32, regfifo_rdata_2 := 0#32
        regfifo_rdata_3 := 0#32, gpio_pins := 0#32, aggregated_events := 0#32
        core_id := 0#2, clk_count := 0#30 }
    let sR := (picoRv32Step st0 (mkIn 0#1 0#1 0#32)).1
    let s0 := (picoRv32Step sR  (mkIn 1#1 0#1 0#32)).1
    let s1 := (picoRv32Step s0  (mkIn 1#1 0#1 0#32)).1
    let s2 := (picoRv32Step s1  (mkIn 1#1 1#1 (encR 0#7 2#5 2#5 0#3 3#5 opReg))).1
    let s3 := (picoRv32Step s2  (mkIn 1#1 0#1 0#32)).1
    let s4 := (picoRv32Step s3  (mkIn 1#1 0#1 0#32)).1
    let s5 := (picoRv32Step s4  (mkIn 1#1 0#1 0#32)).1
    let s6 := (picoRv32Step s5  (mkIn 1#1 0#1 0#32)).1
    readReg s6.cpuregs.regs 3#4 = 0x00001ffe#32 ∧
    readReg s6.cpuregs.regs 2#4 = 0x00000fff#32 ∧
    s6.core.exec.reg_pc_hi ++ 0#1 = 4#32 ∧
    s6.core.exec.trap = 0#1 := by
  intro mkIn sR s0 s1 s2 s3 s4 s5 s6
  have ⟨hSpRegs, hReady⟩ :=
    qPicoRv32_post_reset_sp_init st0 (mkIn 0#1 0#1 0#32) (mkIn 1#1 0#1 0#32) rfl rfl rfl
  have hExec := qPicoRv32_exec_opReg s0 0#30 0#7 2#5 2#5 0#3 3#5 (Or.inl rfl) rfl rfl rfl hReady
    (mkIn 1#1 0#1 0#32) (mkIn 1#1 1#1 (encR 0#7 2#5 2#5 0#3 3#5 opReg))
    (mkIn 1#1 0#1 0#32) (mkIn 1#1 0#1 0#32) (mkIn 1#1 0#1 0#32) (mkIn 1#1 0#1 0#32)
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  dsimp only at hExec
  rcases hExec with ⟨_, _, _, _, _, _, _, _, _, _, _, hTr, _, hPc, _, hRegs⟩
  have hRead2 : readReg s0.cpuregs.regs 2#4 = 0x00000fff#32 := by
    rw [hSpRegs]; unfold readReg writeReg regStorageIdx
    exact QVec.getD_set_eq _ _ _ (by decide)
  rw [hRegs]
  simp only [show (3#5 != 0#5) = true from rfl, show (2#5 != 0#5) = true from rfl,
      show (3#5).extractLsb' 0 4 = 3#4 from rfl, show (2#5).extractLsb' 0 4 = 2#4 from rfl,
      ↓reduceIte, hRead2]
  have hVal : opRegSpec 0#7 0#3 0x00000fff#32 0x00000fff#32 = 0x00001ffe#32 := rfl
  rw [hVal]
  refine ⟨?_, ?_, hPc, hTr⟩
  · unfold readReg writeReg regStorageIdx
    exact QVec.getD_set_eq _ _ _ (by decide)
  · unfold readReg writeReg regStorageIdx
    rw [QVec.getD_set_ne _ _ _ (by decide)]
    exact hRead2

/-! ## 6. R96 Silicon-Exact Regression Theorems (`pcpi_timeout` & Ungated `regfifo_wdata`) -/

/-- **`pcpi_timeout` Exact Silicon Update (`qPicoRv32_pcpi_timeout_step`):**
Directly on `Core.qPicoRv32.stepFn`, `pcpi_timeout` updates unconditionally to
`resetn && (pcpi_timeout_counter == 0#4)` — independent of `pcpi_valid` and `pcpi_mul_wait` —
matching `picorv32.v:1517,1558` and fabricated silicon `pcpi_timeout_reg` (`SDFKCNQD`). -/
theorem qPicoRv32_pcpi_timeout_step (st : PicoRv32State) (inp : PicoRv32In) :
    (picoRv32Step st inp).1.core.exec.pcpi_timeout =
      BitVec.ofBool ((inp.resetn != 0#1) && (st.core.exec.pcpi_timeout_counter == 0#4)) := by
  rw [picoRv32Step_eq]
  rfl

/-- **Ungated `regfifo_wdata` Silicon Refinement (`qPicoRv32_regfifo_wdata_ungated`):**
Directly on `Core.qPicoRv32.stepFn`, `out.regfifo_wdata` (= `cpuregs_wdata`) drops the outer
`cpu_state == cpuStateFetch` gate (matching fabricated silicon `picorv32_..._120..123`). -/
theorem qPicoRv32_regfifo_wdata_ungated (st : PicoRv32State) (inp : PicoRv32In) :
    let ex := st.core.exec
    let linkPc := (ex.reg_pc_hi ++ 0#1) + (if ex.latched_compr != 0#1 then 2#32 else 4#32)
    let stVal := if ex.latched_stalu != 0#1 then ex.alu_out_q else ex.reg_out
    (picoRv32Step st inp).2.regfifo_wdata =
      if ex.latched_branch != 0#1 then linkPc
      else if ex.latched_store != 0#1 then stVal else 0#32 := by
  rw [picoRv32Step_eq]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.StepProofs
