/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeEval

/-!
# Pure Lean Single-Cycle Evaluators & `evalQFns` Bridges for `qPicoRv32`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoCoreEval`)

Provides exact pure-record Lean evaluators for every remaining `QFns` unit of `qPicoRv32`:
- `Alu.picoAluFn` ↔ `Alu.picoAluEval`
- `MemIf.memCombFn` / `MemIf.stepMemIfFn` ↔ `memCombEval` / `stepMemIfEval`
- `Fsm.wbCombFn` / `Fsm.fsmFetchFn` / `Fsm.fsmLdRs1Fn` / `Fsm.fsmExecMemFn` / `Fsm.stepCpuFsmFn`
- `Core.qPicoRv32.stepFn` ↔ `picoRv32EvalStep`

All bridge theorems are kernel-checked (`<= std3`), enabling M2 (`PicoDatapathBridge`) and M3
(`CoreRefinesBioMachine`) to reason over pure Lean records without unfolding PHOAS terms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core

public section

/-! ## 1. Pure Evaluators for `MemIf`, `Fsm`, and Top-Level `Core` -/

/-- Pure Lean evaluator for `MemIf.memCombFn`. -/
@[expose] noncomputable def memCombEval (inp : MemCombIn) : MemCombOut :=
  let rstn := inp.resetn != 0#1
  let m := inp.mem
  let op1 := inp.reg_op1
  let op2 := inp.reg_op2
  let rdata := inp.mem_rdata
  let npHi := inp.next_pc_hi
  let clrPhw : BitVec 1 :=
    if (inp.latched_branch != 0#1) || !rstn then 1#1
    else if !(m.prefetched_high_word != 0#1) then 0#1
    else m.clear_prefetched_high_word_q
  let doInst := (m.mem_do_prefetch != 0#1) || (m.mem_do_rinst != 0#1)
  let laFirst := doInst && (npHi.extractLsb' 0 1 != 0#1) && !(m.mem_la_secondword != 0#1)
  let usePhw := laFirst && (m.prefetched_high_word != 0#1) && !(clrPhw != 0#1)
  let xfer := ((m.mem_valid != 0#1) && (inp.mem_ready != 0#1)) ||
              (usePhw && (m.mem_do_rinst != 0#1))
  let effFirst : BitVec 1 :=
    if !(m.last_mem_valid != 0#1) then BitVec.ofBool laFirst else m.mem_la_firstword_reg
  let laFirstXfer := xfer && (effFirst != 0#1)
  let rdataNoShuf := if xfer then rdata else m.mem_rdata_q
  let rdataLatched : BitVec 32 :=
    if usePhw then (0#16 ++ m.mem_16bit_buffer).cast (by decide)
    else if m.mem_la_secondword != 0#1 then
      (rdataNoShuf.extractLsb' 0 16 ++ m.mem_16bit_buffer).cast (by decide)
    else if laFirst then (0#16 ++ rdataNoShuf.extractLsb' 16 16).cast (by decide)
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
      (xfer && (effFirst != 0#1) && !(m.mem_la_secondword != 0#1) && is32Bit))
  let laAddr : BitVec 32 :=
    if doInst then
      ((npHi.extractLsb' 1 30 + (BitVec.ofBool laFirstXfer).setWidth 30) ++ 0#2).cast (by decide)
    else (op1.extractLsb' 2 30 ++ 0#2).cast (by decide)
  let ws := m.mem_wordsize
  let laWdata : BitVec 32 :=
    if ws == 1#2 then (op2.extractLsb' 0 16 ++ op2.extractLsb' 0 16).cast (by decide)
    else if ws == 2#2 then
      (op2.extractLsb' 0 8 ++ (op2.extractLsb' 0 8 ++
        (op2.extractLsb' 0 8 ++ op2.extractLsb' 0 8))).cast (by decide)
    else op2
  let bStrb : BitVec 4 := 1#4 <<< ((op1.extractLsb' 0 2).setWidth 4).toNat
  let laWstrb : BitVec 4 :=
    if ws == 0#2 then 0xf#4
    else if ws == 1#2 then (if op1.extractLsb' 1 1 != 0#1 then 0xc#4 else 0x3#4)
    else if ws == 2#2 then bStrb
    else 0#4
  let rHalf :=
    if op1.extractLsb' 1 1 != 0#1 then rdata.extractLsb' 16 16 else rdata.extractLsb' 0 16
  let rByte :=
    if (op1.extractLsb' 0 2).extractLsb' 1 1 != 0#1 then
      if (op1.extractLsb' 0 2).extractLsb' 0 1 != 0#1 then rdata.extractLsb' 24 8
      else rdata.extractLsb' 16 8
    else
      if (op1.extractLsb' 0 2).extractLsb' 0 1 != 0#1 then rdata.extractLsb' 8 8
      else rdata.extractLsb' 0 8
  let rWord : BitVec 32 :=
    if ws == 1#2 then (0#16 ++ rHalf).cast (by decide)
    else if ws == 2#2 then (0#24 ++ rByte).cast (by decide)
    else rdata
  { clear_prefetched_high_word := clrPhw
  , mem_la_firstword := BitVec.ofBool laFirst
  , mem_la_use_prefetched_high_word := BitVec.ofBool usePhw
  , mem_xfer := BitVec.ofBool xfer
  , mem_done := BitVec.ofBool mDone
  , mem_la_read := BitVec.ofBool laRead
  , mem_la_write := BitVec.ofBool laWrite
  , mem_la_addr := laAddr
  , mem_la_wdata := laWdata
  , mem_la_wstrb := laWstrb
  , mem_rdata_latched := rdataLatched
  , mem_rdata_word := rWord }

/-- Pure Lean evaluator for `MemIf.stepMemIfFn`. -/
@[expose] noncomputable def stepMemIfEval (inp : StepMemIfIn) : PicoMemState :=
  let rstn := inp.resetn != 0#1
  let m := inp.mem
  let mc := inp.mc
  let rdata := inp.mem_rdata
  let firstRegNext :=
    if !rstn then 0#1
    else if !(m.last_mem_valid != 0#1) then mc.mem_la_firstword
    else m.mem_la_firstword_reg
  let lastValidNext :=
    if !rstn then 0#1 else BitVec.ofBool ((m.mem_valid != 0#1) && !(inp.mem_ready != 0#1))
  let doInst := (m.mem_do_prefetch != 0#1) || (m.mem_do_rinst != 0#1)
  let rdataQNext := expandRvcMemEval
    { cur_rdata_q := m.mem_rdata_q
    , mem_rdata_latched := mc.mem_rdata_latched
    , mem_xfer := mc.mem_xfer
    , mem_done := mc.mem_done
    , mem_do_inst := BitVec.ofBool doInst }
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
    !(m.mem_do_rdata != 0#1) && ((rdata.extractLsb' 0 2 != 3#2) || (m.mem_la_secondword != 0#1))
  let s1Valid := if s1Cont then 1#1 else if s1End then 0#1 else m.mem_valid
  let s1SecW := if s1Cont then 1#1 else if s1End then 0#1 else m.mem_la_secondword
  let s1Buf16 :=
    if s1Cont && !(mc.mem_la_use_prefetched_high_word != 0#1) then rdata.extractLsb' 16 16
    else if s1End && s1SaveHi then rdata.extractLsb' 16 16
    else m.mem_16bit_buffer
  let s1Phw :=
    if s1End && !(m.mem_do_rdata != 0#1) then BitVec.ofBool s1SaveHi
    else m.prefetched_high_word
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
  let stateNext :=
    if rstOrTrap then (if !rstn then 0#2 else m.mem_state) else stateNorm
  let phwPre := if rstOrTrap then 0#1 else phwNorm
  let phwNext := if mc.clear_prefetched_high_word != 0#1 then 0#1 else phwPre
  { mem_valid := validNext
  , mem_instr := if rstOrTrap then m.mem_instr else instrNorm
  , mem_addr_hi := if rstOrTrap then m.mem_addr_hi else addrNormal
  , mem_wdata := if rstOrTrap then m.mem_wdata else wdataNormal
  , mem_wstrb := if rstOrTrap then m.mem_wstrb else wstrbNorm
  , mem_state := stateNext
  , mem_wordsize := inp.next_mem_wordsize
  , mem_rdata_q := rdataQNext
  , mem_do_prefetch := inp.next_mem_do_prefetch
  , mem_do_rinst := inp.next_mem_do_rinst
  , mem_do_rdata := inp.next_mem_do_rdata
  , mem_do_wdata := inp.next_mem_do_wdata
  , mem_la_secondword := if rstOrTrap then 0#1 else secWNorm
  , mem_la_firstword_reg := firstRegNext
  , last_mem_valid := lastValidNext
  , prefetched_high_word := phwNext
  , clear_prefetched_high_word_q := mc.clear_prefetched_high_word
  , mem_16bit_buffer := if rstOrTrap then m.mem_16bit_buffer else buf16Norm }

/-- Pure Lean evaluator for `Fsm.wbCombFn`. -/
@[expose] def wbCombEval (inp : WbCombIn) : WbCombOut :=
  let rstn := inp.resetn != 0#1
  let ex := inp.exec
  let d := inp.dec
  let cl := d.cls
  let regPc : BitVec 32 := (ex.reg_pc_hi ++ 0#1).cast (by decide)
  let nextPcHi :=
    if (ex.latched_store != 0#1) && (ex.latched_branch != 0#1) then ex.reg_out.extractLsb' 1 31
    else ex.reg_next_pc_hi
  let inFetch := ex.cpu_state == cpuStateFetch
  let inLdRs1 := ex.cpu_state == cpuStateLdRs1
  let wrEnRaw := inFetch && ((ex.latched_branch != 0#1) || (ex.latched_store != 0#1))
  let linkPc := regPc + (if ex.latched_compr != 0#1 then 2#32 else 4#32)
  let stVal := if ex.latched_stalu != 0#1 then ex.alu_out_q else ex.reg_out
  let wrData :=
    if ex.latched_branch != 0#1 then linkPc else if ex.latched_store != 0#1 then stVal else 0#32
  let ren2Mask :=
    !(cl.is_slli_srli_srai != 0#1) && !(cl.is_jalr_addi_slti_sltiu_xori_ori_andi != 0#1) &&
    !(cl.is_lui_auipc_jal != 0#1) && !(cl.is_lb_lh_lw_lbu_lhu != 0#1)
  { next_pc_hi := nextPcHi
  , cpuregs_wen := BitVec.ofBool (rstn && wrEnRaw && (ex.latched_rd != 0#5))
  , cpuregs_ren1 := BitVec.ofBool (rstn && inLdRs1)
  , cpuregs_ren2 := BitVec.ofBool (rstn && inLdRs1 && ren2Mask)
  , cpuregs_waddr := (0#1 ++ ex.latched_rd).cast (by decide)
  , cpuregs_raddr1 := (0#1 ++ d.decoded_rs1).cast (by decide)
  , cpuregs_raddr2 := (0#1 ++ d.decoded_rs2).cast (by decide)
  , cpuregs_wdata := wrData }

/-- Pure Lean evaluator for `Fsm.fsmFetchFn`. -/
@[expose] def fsmFetchEval (inp : StepFsmIn) : FsmFetchOut :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem; let fl := d.flow
  let regNextPc : BitVec 32 := (ex.reg_next_pc_hi ++ 0#1).cast (by decide)
  let branchTgt :=
    (if ex.latched_stalu != 0#1 then ex.alu_out_q else ex.reg_out) &&& 0xfffffffe#32
  let curPc :=
    if (ex.latched_branch != 0#1) && (ex.latched_store != 0#1) then branchTgt else regNextPc
  let incPc := curPc + (if d.compressed_instr != 0#1 then 2#32 else 4#32)
  let jalPc := curPc + (d.decoded_imm_j_hi ++ 0#1).cast (by decide)
  let fTrig := d.decoder_trigger != 0#1
  let fJal := fTrig && (fl.instr_jal != 0#1)
  let fStep := fTrig && !(fl.instr_jal != 0#1)
  let fNextPcHi :=
    if fJal then jalPc.extractLsb' 1 31
    else if fStep then incPc.extractLsb' 1 31
    else curPc.extractLsb' 1 31
  { cur_pc_hi := curPc.extractLsb' 1 31
  , next_pc_hi := fNextPcHi
  , jal := BitVec.ofBool fJal
  , do_rinst := if fTrig then fl.instr_jal else 1#1
  , do_pref := if fStep then BitVec.ofBool (!(fl.instr_jalr != 0#1)) else m.mem_do_prefetch
  , cpu_state := if fStep then cpuStateLdRs1 else ex.cpu_state }

/-- Pure Lean evaluator for `Fsm.fsmLdRs1Fn`. -/
@[expose] noncomputable def fsmLdRs1Eval (inp : StepFsmIn) : FsmLdRs1Out :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let fl := d.flow; let cl := d.cls
  let regPc : BitVec 32 := (ex.reg_pc_hi ++ 0#1).cast (by decide)
  let rs1 := if d.decoded_rs1 != 0#5 then inp.cpuregs_rdata1 else 0#32
  let rs2 := if d.decoded_rs2 != 0#5 then inp.cpuregs_rdata2 else 0#32
  let pcpiReady := inp.pcpi_mul_ready != 0#1
  let pcpiWr := if pcpiReady then inp.pcpi_mul_wr else 0#1
  let bTrap := inp.instr_trap != 0#1
  let bLui := !bTrap && (cl.is_lui_auipc_jal != 0#1)
  let bLoad := !bTrap && !bLui && (cl.is_lb_lh_lw_lbu_lhu != 0#1)
  let bImm :=
    !bTrap && !bLui && !bLoad &&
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
      (if cl.is_slli_srli_srai != 0#1 then d.decoded_rs2.setWidth 32 else d.decoded_imm)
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
  , reg_op2 := op2
  , reg_sh := rs2.extractLsb' 0 5
  , pcpi_valid :=
      if bTrap then
        BitVec.ofBool (!(pcpiReady || (ex.pcpi_timeout != 0#1) || (fl.instr_ecall_ebreak != 0#1)))
      else ex.pcpi_valid
  , reg_out := inp.pcpi_mul_rd
  , latched_store := if trapFin then pcpiWr else ex.latched_store
  , do_rinst := doRinst
  , cpu_state := nxtState }

/-- Pure Lean evaluator for `Fsm.fsmExecMemFn`. -/
@[expose] def fsmExecMemEval (inp : StepFsmIn) : FsmExecMemOut :=
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let fl := d.flow; let dm := d.mem; let cl := d.cls
  let regPc : BitVec 32 := (ex.reg_pc_hi ++ 0#1).cast (by decide)
  let defTrig := (m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1)
  let eBr := cl.is_beq_bne_blt_bge_bltu_bgeu != 0#1
  let eBrTaken := eBr && (inp.alu_out_0 != 0#1)
  let eState :=
    if eBr then (if inp.mem_done != 0#1 then cpuStateFetch else ex.cpu_state)
    else cpuStateFetch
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
  let lMid8 : BitVec 8 :=
    if (ex.latched_is_lu != 0#1) || (ex.latched_is_lh != 0#1) then rword.extractLsb' 8 8
    else if ex.latched_is_lb != 0#1 then (rword.extractLsb' 7 1).signExtend 8 else 0#8
  let lHi16 : BitVec 16 :=
    if ex.latched_is_lu != 0#1 then rword.extractLsb' 16 16
    else if ex.latched_is_lh != 0#1 then (rword.extractLsb' 15 1).signExtend 16
    else if ex.latched_is_lb != 0#1 then (rword.extractLsb' 7 1).signExtend 16 else 0#16
  let lVal : BitVec 32 :=
    (lHi16 ++ ((lMid8 ++ lLo8).cast (by decide) : BitVec 16)).cast (by decide)
  let addrSum := ex.reg_op1 + d.decoded_imm
  { e_reg_out := regPc + d.decoded_imm
  , e_lat_rd := if eBr then 0#5 else ex.latched_rd
  , e_lat_store := if eBr then inp.alu_out_0 else 1#1
  , e_lat_branch := if eBr then inp.alu_out_0 else fl.instr_jalr
  , e_lat_stalu := if eBr then ex.latched_stalu else 1#1
  , e_cpu_state := eState
  , e_dec_trig := if eBrTaken then 0#1 else BitVec.ofBool defTrig
  , e_set_rinst := BitVec.ofBool eBrTaken
  , s_ws := if sLaunch then sWsVal else m.mem_wordsize
  , s_op1 := if sLaunch then addrSum else ex.reg_op1
  , s_launch := BitVec.ofBool sLaunch
  , s_cpu_state := if sFin then cpuStateFetch else ex.cpu_state
  , s_dec_trig := if sFin then 1#1 else BitVec.ofBool defTrig
  , s_dec_pseudo := BitVec.ofBool sFin
  , l_ws := if lLaunch then lWsVal else m.mem_wordsize
  , l_op1 := if lLaunch then addrSum else ex.reg_op1
  , l_launch := BitVec.ofBool lLaunch
  , l_lat_lu := if lLaunch then cl.is_lbu_lhu_lw else ex.latched_is_lu
  , l_lat_lh := if lLaunch then dm.instr_lh else ex.latched_is_lh
  , l_lat_lb := if lLaunch then dm.instr_lb else ex.latched_is_lb
  , l_reg_out := lVal
  , l_cpu_state := if lFin then cpuStateFetch else ex.cpu_state
  , l_dec_trig := if lFin then 1#1 else BitVec.ofBool defTrig
  , l_dec_pseudo := BitVec.ofBool lFin }

/-- Pure Lean evaluator for `Fsm.stepCpuFsmFn`. -/
@[expose] noncomputable def stepCpuFsmEval (inp : StepFsmIn) : StepFsmOut :=
  let rstn := inp.resetn != 0#1
  let ex := inp.exec; let d := inp.dec; let m := inp.mem
  let f := fsmFetchEval inp
  let l1 := fsmLdRs1Eval inp
  let em := fsmExecMemEval inp
  let isTrap  := ex.cpu_state == cpuStateTrap
  let isFetch := ex.cpu_state == cpuStateFetch
  let isLdRs1 := ex.cpu_state == cpuStateLdRs1
  let isExec  := ex.cpu_state == cpuStateExec
  let isStmem := ex.cpu_state == cpuStateStmem
  let isLdmem := ex.cpu_state == cpuStateLdmem
  let tcDec :=
    if ex.pcpi_timeout_counter != 0#4 then ex.pcpi_timeout_counter - 1#4
    else ex.pcpi_timeout_counter
  let tcNext :=
    if rstn && (ex.pcpi_valid != 0#1) && !(inp.pcpi_mul_wait != 0#1) then tcDec else 0xf#4
  let toNext := if !rstn then 0#1 else BitVec.ofBool (ex.pcpi_timeout_counter == 0#4)
  let defTrig := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (inp.mem_done != 0#1))
  let clrMemDo := !rstn || (inp.mem_done != 0#1)
  let doPrefPre := if isFetch then f.do_pref else m.mem_do_prefetch
  let doRinstPre :=
    if isFetch then f.do_rinst else if isLdRs1 then l1.do_rinst else m.mem_do_rinst
  let execNext : PicoExecState :=
    { reg_pc_hi :=
        if !rstn then progAddrResetHi
        else if isFetch then f.cur_pc_hi else ex.reg_pc_hi
    , reg_next_pc_hi :=
        if !rstn then progAddrResetHi
        else if isFetch then f.next_pc_hi else ex.reg_next_pc_hi
    , reg_op1 :=
        if !rstn then ex.reg_op1
        else if isLdRs1 then l1.reg_op1
        else if isStmem then em.s_op1
        else if isLdmem then em.l_op1 else ex.reg_op1
    , reg_op2 := if !rstn then ex.reg_op2 else if isLdRs1 then l1.reg_op2 else ex.reg_op2
    , reg_out :=
        if !rstn then stackAddr
        else if isLdRs1 then l1.reg_out
        else if isExec then em.e_reg_out
        else if isLdmem then em.l_reg_out else 0#32
    , reg_sh := if isLdRs1 then l1.reg_sh else 0#5
    , alu_out_q := inp.alu_out
    , dbg_pc_hi := ex.reg_pc_hi.extractLsb' 0 11
    , pcpi_insn := ex.pcpi_insn
    , pcpi_valid :=
        if !rstn then 0#1 else if isLdRs1 then l1.pcpi_valid else ex.pcpi_valid
    , pcpi_timeout_counter := tcNext
    , pcpi_timeout := toNext
    , trap := BitVec.ofBool (rstn && isTrap)
    , cpu_state :=
        if !rstn then cpuStateFetch
        else if isFetch then f.cpu_state
        else if isLdRs1 then l1.cpu_state
        else if isExec then em.e_cpu_state
        else if isStmem then em.s_cpu_state
        else if isLdmem then em.l_cpu_state else ex.cpu_state
    , latched_store :=
        if !rstn then 1#1
        else if isFetch then 0#1
        else if isLdRs1 then l1.latched_store
        else if isExec then em.e_lat_store
        else if isLdmem then 1#1 else ex.latched_store
    , latched_stalu :=
        if !rstn then 0#1
        else if isFetch then 0#1
        else if isExec then em.e_lat_stalu else ex.latched_stalu
    , latched_branch :=
        if !rstn then 0#1
        else if isFetch then f.jal
        else if isExec then em.e_lat_branch else ex.latched_branch
    , latched_compr :=
        if !rstn then ex.latched_compr
        else if isFetch then d.compressed_instr else ex.latched_compr
    , latched_is_lu :=
        if !rstn then 0#1
        else if isFetch then 0#1
        else if isLdmem then em.l_lat_lu else ex.latched_is_lu
    , latched_is_lh :=
        if !rstn then 0#1
        else if isFetch then 0#1
        else if isLdmem then em.l_lat_lh else ex.latched_is_lh
    , latched_is_lb :=
        if !rstn then 0#1
        else if isFetch then 0#1
        else if isLdmem then em.l_lat_lb else ex.latched_is_lb
    , latched_rd :=
        if !rstn then 2#5
        else if isFetch then d.decoded_rd
        else if isExec then em.e_lat_rd else ex.latched_rd }
  { exec := execNext
  , next_mem_wordsize :=
      if !rstn then m.mem_wordsize
      else if isFetch then 0#2
      else if isStmem then em.s_ws
      else if isLdmem then em.l_ws else m.mem_wordsize
  , next_mem_do_prefetch := if clrMemDo then 0#1 else doPrefPre
  , next_mem_do_rinst :=
      if rstn && isExec && (em.e_set_rinst != 0#1) then 1#1
      else if clrMemDo then 0#1 else doRinstPre
  , next_mem_do_rdata :=
      if rstn && isLdmem && (em.l_launch != 0#1) then 1#1
      else if clrMemDo then 0#1 else m.mem_do_rdata
  , next_mem_do_wdata :=
      if rstn && isStmem && (em.s_launch != 0#1) then 1#1
      else if clrMemDo then 0#1 else m.mem_do_wdata
  , next_decoder_trigger :=
      if !rstn then defTrig
      else if isExec then em.e_dec_trig
      else if isStmem then em.s_dec_trig
      else if isLdmem then em.l_dec_trig else defTrig
  , next_decoder_pseudo :=
      if !rstn then 0#1
      else if isStmem then em.s_dec_pseudo
      else if isLdmem then em.l_dec_pseudo else 0#1 }

/-- Pure single-cycle evaluator matching `qPicoRv32.stepFn` (`1,202` FF). -/
@[expose] noncomputable def picoRv32EvalStep (st : PicoRv32State) (inp : PicoRv32In) :
    PicoRv32State × PicoRv32Out :=
  let core := st.core
  let m := core.mem; let d := core.dec; let ex := core.exec
  let wb := wbCombEval { resetn := inp.resetn, exec := ex, dec := d }
  let mc := memCombEval
    { resetn := inp.resetn, mem := m, next_pc_hi := wb.next_pc_hi
    , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
    , latched_branch := ex.latched_branch
    , mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata }
  let iTrap := instrTrapEval d
  let alu := picoAluEval d ex.reg_op1 ex.reg_op2
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn
    , wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata
    , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
    , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
    , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
    , core_id := inp.core_id, clk_count := inp.clk_count }
  let regsNext := picoRegsBioEvalNext st.cpuregs regsIn
  let regsOut := picoRegsBioEvalOut st.cpuregs regsIn
  let mulIn : PicoFastMulIn :=
    { resetn := inp.resetn, pcpi_valid := ex.pcpi_valid
    , pcpi_insn := ex.pcpi_insn, pcpi_rs1 := ex.reg_op1, pcpi_rs2 := ex.reg_op2 }
  let mulNext := picoFastMulEvalNext st.pcpi_mul mulIn
  let mulOut := picoFastMulEvalOut st.pcpi_mul
  let fsmOut := stepCpuFsmEval
    { resetn := inp.resetn, exec := ex, dec := d, mem := m
    , instr_trap := iTrap, alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
    , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
    , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
    , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
    , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
  let decOut := stepDecodeEval
    { resetn := inp.resetn, dec := d, pcpi_insn := ex.pcpi_insn
    , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
    , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
    , next_decoder_trigger := fsmOut.next_decoder_trigger
    , next_decoder_pseudo := fsmOut.next_decoder_pseudo }
  let memNext := stepMemIfEval
    { resetn := inp.resetn, trap := ex.trap
    , mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata
    , mem := m, mc := mc
    , next_mem_wordsize := fsmOut.next_mem_wordsize
    , next_mem_do_prefetch := fsmOut.next_mem_do_prefetch
    , next_mem_do_rinst := fsmOut.next_mem_do_rinst
    , next_mem_do_rdata := fsmOut.next_mem_do_rdata
    , next_mem_do_wdata := fsmOut.next_mem_do_wdata }
  let execNext : PicoExecState := { fsmOut.exec with pcpi_insn := decOut.pcpi_insn }
  let stNext : PicoRv32State :=
    { core := { mem := memNext, dec := decOut.dec, exec := execNext }
    , cpuregs := regsNext
    , pcpi_mul := mulNext }
  let out : PicoRv32Out :=
    { trap := ex.trap
    , mem_valid := m.mem_valid, mem_instr := m.mem_instr
    , mem_addr := (m.mem_addr_hi ++ 0#2).cast (by decide)
    , mem_wdata := m.mem_wdata, mem_wstrb := m.mem_wstrb
    , mem_la_read := mc.mem_la_read, mem_la_write := mc.mem_la_write
    , mem_la_addr := mc.mem_la_addr, mem_la_wdata := mc.mem_la_wdata
    , mem_la_wstrb := mc.mem_la_wstrb
    , regfifo_rd := regsOut.regfifo_rd, regfifo_wdata := regsOut.regfifo_wdata
    , regfifo_wr := regsOut.regfifo_wr, quanta_halt := regsOut.quanta_halt
    , gpio_set := regsOut.gpio_set, gpio_clr := regsOut.gpio_clr
    , gpdir_set := regsOut.gpdir_set, gpdir_clr := regsOut.gpdir_clr
    , gpio_set_valid := regsOut.gpio_set_valid, gpio_clr_valid := regsOut.gpio_clr_valid
    , gpdir_set_valid := regsOut.gpdir_set_valid, gpdir_clr_valid := regsOut.gpdir_clr_valid
    , stalling_for_event := regsOut.stalling_for_event
    , event_set := regsOut.event_set, event_set_valid := regsOut.event_set_valid
    , event_clr := regsOut.event_clr, event_clr_valid := regsOut.event_clr_valid
    , dbg_pc := (ex.dbg_pc_hi ++ 0#1).cast (by decide) }
  (stNext, out)

/-! ## 2. Exact `evalQFns` & `qPicoRv32.stepFn` Equivalence Bridges (`<= std3`) -/

private theorem bv1_and_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by revert a b; decide

private theorem bv1_or_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by revert a b; decide

private theorem bv1_not_ne0 (a : BitVec 1) :
    (a == 0#1) = !(a != 0#1) := by revert a; decide

private theorem bv1_ofBool_ne0 (b : Bool) :
    (BitVec.ofBool b != 0#1) = b := by cases b <;> decide

private theorem bv_not_beq_bne {w : Nat} (a b : BitVec w) :
    (!(a == b)) = (a != b) := rfl

private theorem bv_setWidth_32_extract5_toNat (x : BitVec 32) :
    ((x.extractLsb' 0 5).setWidth 32).toNat = (x.extractLsb' 0 5).toNat := by
  simp [BitVec.toNat_setWidth]; omega

private theorem bv1_aluOut0_eq (b1 b2 b3 b4 b5 b6 eq lts ltu : Bool) :
    (if b1 = true then BitVec.ofBool eq
     else if b2 = true then BitVec.ofBool (!eq)
     else if b3 = true then BitVec.ofBool (!lts)
     else if b4 = true then BitVec.ofBool (!ltu)
     else if b5 = true then BitVec.ofBool lts
     else if b6 = true then BitVec.ofBool ltu
     else 0#1) =
    BitVec.ofBool
      (if b1 = true then eq
       else if b2 = true then !eq
       else if b3 = true then !lts
       else if b4 = true then !ltu
       else if b5 = true then lts
       else if b6 = true then ltu
       else false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

/-- Exact bridge between `evalQFns Alu.picoAluFn` and `Alu.picoAluEval`. -/
theorem evalQFns_picoAluFn (inp : PicoAluIn) :
    evalQFns Alu.picoAluFn inp.toQ = (picoAluEval inp.dec inp.reg_op1 inp.reg_op2).toQ := by
  rcases inp with ⟨⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
    ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩,
    ⟨ai1, ai2, ai3, ai4, ai5, ai6, ai7, ai8, ai9⟩,
    ⟨ar1, ar2, ar3, ar4, ar5, ar6, ar7, ar8, ar9, ar10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩, op1, op2⟩
  dsimp only [evalQFns, Alu.picoAluFn, Alu.picoAlu, picoAluEval,
    PicoAluIn.toQ, PicoAluOut.toQ, PicoDecState.toQ, PicoInstrFlow.toQ, PicoInstrMem.toQ,
    PicoInstrAluImm.toQ, PicoInstrAluReg.toQ, PicoClassFlags.toQ,
    PicoAluIn.qtype, PicoAluOut.qtype, PicoDecState.qtype, PicoInstrFlow.qtype, PicoInstrMem.qtype,
    PicoInstrAluImm.qtype, PicoInstrAluReg.qtype, PicoClassFlags.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0, bv_setWidth_32_extract5_toNat,
    Bool.or_assoc]
  erw [bv1_aluOut0_eq]
  rfl

/-- Exact bridge between `evalQFns MemIf.memCombFn` and `memCombEval`. -/
theorem evalQFns_memCombFn (inp : MemCombIn) :
    evalQFns MemIf.memCombFn inp.toQ = (memCombEval inp).toQ := by
  rcases inp with ⟨rstn, ⟨mv, mi, mah, mwd, mws, mst, mwsz, mrq, mdp, mdr, mdrd, mdw,
    m2w, m1wr, lmv, phw, cphwq, b16⟩, nphi, op1, op2, lbr, mrdy, mrdata⟩
  dsimp only [evalQFns, MemIf.memCombFn, MemIf.memComb, memCombEval,
    MemCombIn.toQ, MemCombOut.toQ, PicoMemState.toQ,
    MemCombIn.qtype, MemCombOut.qtype, PicoMemState.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0, bv_not_beq_bne,
    BitVec.cast_eq, Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Exact bridge between `evalQFns MemIf.stepMemIfFn` and `stepMemIfEval`. -/
theorem evalQFns_stepMemIfFn (inp : StepMemIfIn) :
    evalQFns MemIf.stepMemIfFn inp.toQ = (stepMemIfEval inp).toQ := by
  rcases inp with ⟨rstn, trap, mrdy, mrdata, m, mc, nws, ndp, ndri, ndrd, ndwd⟩
  unfold evalQFns MemIf.stepMemIfFn
  rw [bindQFns_interp]
  have hexp : ∀ x : ExpandRvcMemIn,
      (Decode.expandRvcMemFn QType.interp QType.interpFn).interp x.toQ = expandRvcMemEval x :=
    evalQFns_expandRvcMemFn
  simp only [QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, StepMemIfIn.toQ]
  rcases m with ⟨mv, mi, mah, mwd, mws, mst, mwsz, mrq, mdp, mdr, mdrd, mdw,
    m2w, m1wr, lmv, phw, cphwq, b16⟩
  rcases mc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  dsimp only [stepMemIfEval, PicoMemState.toQ, MemCombOut.toQ,
    PicoMemState.qtype, MemCombOut.qtype,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [QExpr.interp, bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0,
    bv_not_beq_bne, Bool.and_assoc, Bool.or_assoc]
  have h1 := hexp (ExpandRvcMemIn.mk mrq c11 c4 c5 (BitVec.ofBool (mdp != 0#1 || mdr != 0#1)))
  dsimp only [ExpandRvcMemIn.toQ] at h1
  erw [h1]
  rfl

/-- Exact bridge between `evalQFns Fsm.wbCombFn` and `wbCombEval`. -/
theorem evalQFns_wbCombFn (inp : WbCombIn) :
    evalQFns Fsm.wbCombFn inp.toQ = (wbCombEval inp).toQ := by
  rcases inp with ⟨rstn, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15, e16, e17, e18, e19, e20, e21, e22⟩,
    ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci, fl, mm, ai, ar,
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩⟩
  dsimp only [evalQFns, Fsm.wbCombFn, Fsm.wbComb, wbCombEval,
    WbCombIn.toQ, WbCombOut.toQ, PicoExecState.toQ, PicoDecState.toQ, PicoClassFlags.toQ,
    WbCombIn.qtype, WbCombOut.qtype, PicoExecState.qtype, PicoDecState.qtype, PicoClassFlags.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0, bv_not_beq_bne,
    BitVec.cast_eq, Bool.and_assoc]
  rfl

/-- Exact bridge between `evalQFns Fsm.fsmFetchFn` and `fsmFetchEval`. -/
theorem evalQFns_fsmFetchFn (inp : StepFsmIn) :
    evalQFns Fsm.fsmFetchFn inp.toQ = (fsmFetchEval inp).toQ := by
  rcases inp with ⟨rstn, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15, e16, e17, e18, e19, e20, e21, e22⟩,
    ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
      ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩, mm, ai, ar, cl⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩,
    it, ao, ao0, md, mrw, r1, r2, mw, mrd, mwt, mry⟩
  dsimp only [evalQFns, Fsm.fsmFetchFn, fsmFetchEval,
    StepFsmIn.toQ, FsmFetchOut.toQ, PicoExecState.toQ, PicoDecState.toQ, PicoInstrFlow.toQ,
    PicoMemState.toQ,
    StepFsmIn.qtype, FsmFetchOut.qtype, PicoExecState.qtype, PicoDecState.qtype,
    PicoInstrFlow.qtype, PicoMemState.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_ofBool, bv1_ofBool_ne0, bv1_not_ne0, BitVec.cast_eq]
  rfl

/-- Exact bridge between `evalQFns Fsm.fsmLdRs1Fn` and `fsmLdRs1Eval`. -/
theorem evalQFns_fsmLdRs1Fn (inp : StepFsmIn) :
    evalQFns Fsm.fsmLdRs1Fn inp.toQ = (fsmLdRs1Eval inp).toQ := by
  rcases inp with ⟨rstn, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15, e16, e17, e18, e19, e20, e21, e22⟩,
    ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
      ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩, mm, ai, ar,
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩,
    it, ao, ao0, md, mrw, r1, r2, mw, mrd, mwt, mry⟩
  dsimp only [evalQFns, Fsm.fsmLdRs1Fn, fsmLdRs1Eval,
    StepFsmIn.toQ, FsmLdRs1Out.toQ, PicoExecState.toQ, PicoDecState.toQ, PicoInstrFlow.toQ,
    PicoClassFlags.toQ, PicoMemState.toQ,
    StepFsmIn.qtype, FsmLdRs1Out.qtype, PicoExecState.qtype, PicoDecState.qtype,
    PicoInstrFlow.qtype, PicoClassFlags.qtype, PicoMemState.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0, bv_not_beq_bne,
    BitVec.cast_eq, Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Exact bridge between `evalQFns Fsm.fsmExecMemFn` and `fsmExecMemEval`. -/
theorem evalQFns_fsmExecMemFn (inp : StepFsmIn) :
    evalQFns Fsm.fsmExecMemFn inp.toQ = (fsmExecMemEval inp).toQ := by
  rcases inp with ⟨rstn, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15, e16, e17, e18, e19, e20, e21, e22⟩,
    ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci,
      ⟨fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8, fl9, fl10, fl11, fl12⟩,
      ⟨dm1, dm2, dm3, dm4, dm5, dm6, dm7, dm8⟩, ai, ar,
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩,
    it, ao, ao0, md, mrw, r1, r2, mw, mrd, mwt, mry⟩
  dsimp only [evalQFns, Fsm.fsmExecMemFn, fsmExecMemEval,
    StepFsmIn.toQ, FsmExecMemOut.toQ, PicoExecState.toQ, PicoDecState.toQ, PicoInstrFlow.toQ,
    PicoInstrMem.toQ, PicoClassFlags.toQ, PicoMemState.toQ,
    StepFsmIn.qtype, FsmExecMemOut.qtype, PicoExecState.qtype, PicoDecState.qtype,
    PicoInstrFlow.qtype, PicoInstrMem.qtype, PicoClassFlags.qtype, PicoMemState.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0,
    BitVec.cast_eq, Bool.and_assoc]
  rfl

/-- Exact bridge between `evalQFns Fsm.stepCpuFsmFn` and `stepCpuFsmEval`. -/
theorem evalQFns_stepCpuFsmFn (inp : StepFsmIn) :
    evalQFns Fsm.stepCpuFsmFn inp.toQ = (stepCpuFsmEval inp).toQ := by
  have hf := evalQFns_fsmFetchFn inp
  have hl1 := evalQFns_fsmLdRs1Fn inp
  have hem := evalQFns_fsmExecMemFn inp
  dsimp only [evalQFns] at hf hl1 hem ⊢
  unfold Fsm.stepCpuFsmFn
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp]
  dsimp only [QFns.interp]
  generalize hF : (Fsm.fsmFetchFn QType.interp QType.interpFn).interp = fetchF
  generalize hL : (Fsm.fsmLdRs1Fn QType.interp QType.interpFn).interp = ldRs1F
  generalize hE : (Fsm.fsmExecMemFn QType.interp QType.interpFn).interp = execMemF
  rw [hF] at hf; rw [hL] at hl1; rw [hE] at hem
  clear hF hL hE
  dsimp only [stepCpuFsmEval]
  let P : StepFsmOut.qtype.interp → Prop :=
    fun r => r = (stepCpuFsmEval inp).toQ
  change P _
  repeat (first
    | (apply QuartzSimp.qLet; intro _ _)
    | (apply QuartzSimp.qBind; intro _ _))
  all_goals
    change _ = (stepCpuFsmEval inp).toQ
    dsimp only [stepCpuFsmEval]
    rcases inp with ⟨rstn, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
      e15, e16, e17, e18, e19, e20, e21, e22⟩,
      ⟨rd, rs1, rs2, dimm, dimmj, dt, dpt, ci, fl, mm, ai, ar, cl⟩,
      ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩,
      it, ao, ao0, md, mrw, r1, r2, mw, mrd, mwt, mry⟩
    subst_vars
    simp only [QExpr.interp, hf, hl1, hem]
    generalize fsmFetchEval _ = fV
    generalize fsmLdRs1Eval _ = l1V
    generalize fsmExecMemEval _ = emV
    rcases fV with ⟨f1, f2, f3, f4, f5, f6⟩
    rcases l1V with ⟨l1_1, l1_2, l1_3, l1_4, l1_5, l1_6, l1_7, l1_8⟩
    rcases emV with ⟨em1, em2, em3, em4, em5, em6, em7, em8, em9, em10, em11, em12,
      em13, em14, em15, em16, em17, em18, em19, em20, em21, em22, em23, em24⟩
    dsimp only [StepFsmIn.toQ, StepFsmOut.toQ, FsmFetchOut.toQ, FsmLdRs1Out.toQ, FsmExecMemOut.toQ,
      PicoExecState.toQ, PicoDecState.toQ, PicoMemState.toQ,
      StepFsmIn.qtype, StepFsmOut.qtype, FsmFetchOut.qtype, FsmLdRs1Out.qtype, FsmExecMemOut.qtype,
      PicoExecState.qtype, PicoDecState.qtype, PicoMemState.qtype,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QType.interp, QExpr.bfalse, QExpr.btrue]
    simp only [bv1_and_ofBool, bv1_or_ofBool, bv1_ofBool_ne0, bv1_not_ne0, bv_not_beq_bne,
      Bool.and_assoc]

/-- **Master Single-Cycle Step Bridge:** `qPicoRv32.stepFn` agrees identically with the pure
record step function `picoRv32EvalStep` on all states (`1,202` FF) and inputs. -/
theorem qPicoRv32_stepFn_eq (st : PicoRv32State) (inp : PicoRv32In) :
    qPicoRv32.stepFn st.toQ inp.toQ =
      ((picoRv32EvalStep st inp).1.toQ, (picoRv32EvalStep st inp).2.toQ) := by
  rcases st with ⟨⟨m, d, ex⟩, cpuregs, mul⟩
  rcases inp with ⟨rstn, mrdy, mrdata, rf0, rf1, rf2, rf3, gp, ev, cid, cc⟩
  unfold QSeqModule.stepFn qPicoRv32 mkSeq picoRv32StepFn
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp,
      bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
  dsimp only [QFns.interp]
  generalize hWbF : (Fsm.wbCombFn QType.interp QType.interpFn).interp = wbF
  generalize hMcF : (MemIf.memCombFn QType.interp QType.interpFn).interp = mcF
  generalize hTrF : (Decode.instrTrapFn QType.interp QType.interpFn).interp = trF
  generalize hAlF : (Alu.picoAluFn QType.interp QType.interpFn).interp = aluF
  generalize hRgF : (picoRegsBioStepFn QType.interp QType.interpFn).interp = rgF
  generalize hMlF : (picoFastMulStepFn QType.interp QType.interpFn).interp = mlF
  generalize hFsF : (Fsm.stepCpuFsmFn QType.interp QType.interpFn).interp = fsF
  generalize hDcF : (Decode.stepDecodeFn QType.interp QType.interpFn).interp = dcF
  generalize hMmF : (MemIf.stepMemIfFn QType.interp QType.interpFn).interp = mmF
  have hwbF : ∀ x : WbCombIn, wbF x.toQ = (wbCombEval x).toQ := fun x => by
    rw [← hWbF]; exact evalQFns_wbCombFn x
  have hmcF : ∀ x : MemCombIn, mcF x.toQ = (memCombEval x).toQ := fun x => by
    rw [← hMcF]; exact evalQFns_memCombFn x
  have htrF : ∀ x : PicoDecState, trF x.toQ = instrTrapEval x := fun x => by
    rw [← hTrF]; exact evalQFns_instrTrapFn x
  have haluF : ∀ x : PicoAluIn, aluF x.toQ = (picoAluEval x.dec x.reg_op1 x.reg_op2).toQ :=
    fun x => by rw [← hAlF]; exact evalQFns_picoAluFn x
  have hrgF : ∀ (s : PicoRegsBioState) (i : PicoRegsBioIn),
      rgF (s.toQ, i.toQ) = ((picoRegsBioEvalNext s i).toQ, (picoRegsBioEvalOut s i).toQ) :=
    fun s i => by rw [← hRgF]; exact qPicoRegsBio_stepFn_eq s i
  have hmlF : ∀ (s : PicoFastMulState) (i : PicoFastMulIn),
      mlF (s.toQ, i.toQ) = ((picoFastMulEvalNext s i).toQ, (picoFastMulEvalOut s).toQ) :=
    fun s i => by rw [← hMlF]; exact qPicoFastMul_stepFn_eq s i
  have hfsF : ∀ x : StepFsmIn, fsF x.toQ = (stepCpuFsmEval x).toQ := fun x => by
    rw [← hFsF]; exact evalQFns_stepCpuFsmFn x
  have hdcF : ∀ x : StepDecodeIn, dcF x.toQ = (stepDecodeEval x).toQ := fun x => by
    rw [← hDcF]; exact evalQFns_stepDecodeFn x
  have hmmF : ∀ x : StepMemIfIn, mmF x.toQ = (stepMemIfEval x).toQ := fun x => by
    rw [← hMmF]; exact evalQFns_stepMemIfFn x
  clear hWbF hMcF hTrF hAlF hRgF hMlF hFsF hDcF hMmF
  let P : (PicoRv32State.qtype.interp × PicoRv32Out.qtype.interp) → Prop :=
    fun r => r =
      ((picoRv32EvalStep ⟨⟨m, d, ex⟩, cpuregs, mul⟩
          ⟨rstn, mrdy, mrdata, rf0, rf1, rf2, rf3, gp, ev, cid, cc⟩).1.toQ,
       (picoRv32EvalStep ⟨⟨m, d, ex⟩, cpuregs, mul⟩
          ⟨rstn, mrdy, mrdata, rf0, rf1, rf2, rf3, gp, ev, cid, cc⟩).2.toQ)
  change P _
  -- Peel `let` / `bind` sequentially so every sub-record stays O(1)
  apply QuartzSimp.qLet; intro stQ hstQ
  apply QuartzSimp.qLet; intro inpQ hinpQ
  apply QuartzSimp.qLet; intro coreQ hcoreQ
  apply QuartzSimp.qLet; intro mQ hmQ
  apply QuartzSimp.qLet; intro dQ hdQ
  apply QuartzSimp.qLet; intro exQ hexQ
  have hstEq : stQ = ((m.toQ, d.toQ, ex.toQ, ()), cpuregs.toQ, mul.toQ, ()) := hstQ
  have hinpEq : inpQ = (rstn, mrdy, mrdata, rf0, rf1, rf2, rf3, gp, ev, cid, cc, ()) := hinpQ
  have hmEq : mQ = m.toQ := by rw [hmQ, hcoreQ, hstEq]; rfl
  have hdEq : dQ = d.toQ := by rw [hdQ, hcoreQ, hstEq]; rfl
  have hexEq : exQ = ex.toQ := by rw [hexQ, hcoreQ, hstEq]; rfl
  apply QuartzSimp.qBind; intro wbQ hwbQ
  let wbIn : WbCombIn := { resetn := rstn, exec := ex, dec := d }
  let wb : WbCombOut := wbCombEval wbIn
  have hwbEq : wbQ = wb.toQ := by
    rw [hwbQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hexEq, hdEq]
    exact hwbF wbIn
  apply QuartzSimp.qBind; intro mcQ hmcQ
  let mcIn : MemCombIn :=
    { resetn := rstn, mem := m, next_pc_hi := wb.next_pc_hi
    , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
    , latched_branch := ex.latched_branch, mem_ready := mrdy, mem_rdata := mrdata }
  let mc : MemCombOut := memCombEval mcIn
  have hmcEq : mcQ = mc.toQ := by
    rw [hmcQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hmEq, hwbEq, hexEq]
    rcases wb with ⟨_, _, _, _, _, _, _, _⟩
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact hmcF mcIn
  apply QuartzSimp.qLet; intro iTrapQ hiTrapQ
  let iTrap : BitVec 1 := instrTrapEval d
  have hiTrapEq : iTrapQ = iTrap := by
    rw [hiTrapQ]; dsimp only [QExpr.interp]; rw [hdEq]; exact htrF d
  apply QuartzSimp.qBind; intro aluQ haluQ
  let aluIn : PicoAluIn := { dec := d, reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2 }
  let alu : PicoAluOut := picoAluEval d ex.reg_op1 ex.reg_op2
  have haluEq : aluQ = alu.toQ := by
    rw [haluQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hdEq, hexEq]
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact haluF aluIn
  apply QuartzSimp.qBind; intro regsInQ hregsInQ
  let regsIn : PicoRegsBioIn :=
    { reset_n := rstn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata
    , regfifo_rdata_0 := rf0, regfifo_rdata_1 := rf1
    , regfifo_rdata_2 := rf2, regfifo_rdata_3 := rf3
    , gpio_pins := gp, aggregated_events := ev, core_id := cid, clk_count := cc }
  have hregsInEq : regsInQ = regsIn.toQ := by
    rw [hregsInQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hwbEq]
    rcases wb with ⟨_, _, _, _, _, _, _, _⟩; rfl
  apply QuartzSimp.qLet; intro regsPairQ hregsPairQ
  apply QuartzSimp.qLet; intro regsNextQ hregsNextQ
  apply QuartzSimp.qLet; intro regsOutQ hregsOutQ
  let regsNext := picoRegsBioEvalNext cpuregs regsIn
  let regsOut := picoRegsBioEvalOut cpuregs regsIn
  have hregsPairEq : regsPairQ = (regsNext.toQ, regsOut.toQ) := by
    rw [hregsPairQ]; dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    rw [hstEq, hregsInEq]; exact hrgF cpuregs regsIn
  have hregsNextEq : regsNextQ = regsNext.toQ := by rw [hregsNextQ, hregsPairEq]; rfl
  have hregsOutEq : regsOutQ = regsOut.toQ := by rw [hregsOutQ, hregsPairEq]; rfl
  apply QuartzSimp.qBind; intro mulInQ hmulInQ
  let mulIn : PicoFastMulIn :=
    { resetn := rstn, pcpi_valid := ex.pcpi_valid, pcpi_insn := ex.pcpi_insn
    , pcpi_rs1 := ex.reg_op1, pcpi_rs2 := ex.reg_op2 }
  have hmulInEq : mulInQ = mulIn.toQ := by
    rw [hmulInQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hexEq]
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl
  apply QuartzSimp.qLet; intro mulPairQ hmulPairQ
  apply QuartzSimp.qLet; intro mulNextQ hmulNextQ
  apply QuartzSimp.qLet; intro mulOutQ hmulOutQ
  let mulNext := picoFastMulEvalNext mul mulIn
  let mulOut := picoFastMulEvalOut mul
  have hmulPairEq : mulPairQ = (mulNext.toQ, mulOut.toQ) := by
    rw [hmulPairQ]; dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    rw [hstEq, hmulInEq]; exact hmlF mul mulIn
  have hmulNextEq : mulNextQ = mulNext.toQ := by rw [hmulNextQ, hmulPairEq]; rfl
  have hmulOutEq : mulOutQ = mulOut.toQ := by rw [hmulOutQ, hmulPairEq]; rfl
  apply QuartzSimp.qBind; intro fsmOutQ hfsmOutQ
  let fsmIn : StepFsmIn :=
    { resetn := rstn, exec := ex, dec := d, mem := m
    , instr_trap := iTrap, alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
    , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
    , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
    , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
    , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
  let fsmOut := stepCpuFsmEval fsmIn
  have hfsmOutEq : fsmOutQ = fsmOut.toQ := by
    rw [hfsmOutQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hexEq, hdEq, hmEq, hiTrapEq, haluEq, hmcEq, hregsOutEq, hmulOutEq]
    rcases alu with ⟨_, _⟩
    rcases mc with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases regsOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases mulOut with ⟨_, _, _, _⟩
    exact hfsF fsmIn
  apply QuartzSimp.qBind; intro decOutQ hdecOutQ
  let decIn : StepDecodeIn :=
    { resetn := rstn, dec := d, pcpi_insn := ex.pcpi_insn
    , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
    , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
    , next_decoder_trigger := fsmOut.next_decoder_trigger
    , next_decoder_pseudo := fsmOut.next_decoder_pseudo }
  let decOut := stepDecodeEval decIn
  have hdecOutEq : decOutQ = decOut.toQ := by
    rw [hdecOutQ]; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QPath.upd,
      QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hdEq, hexEq, hmEq, hmcEq, hfsmOutEq]
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases mc with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases fsmOut with ⟨_, _, _, _, _, _, _, _⟩
    simp only [bv1_and_ofBool]
    exact hdcF decIn
  apply QuartzSimp.qBind; intro memNextQ hmemNextQ
  let memIn : StepMemIfIn :=
    { resetn := rstn, trap := ex.trap, mem_ready := mrdy, mem_rdata := mrdata, mem := m, mc := mc
    , next_mem_wordsize := fsmOut.next_mem_wordsize
    , next_mem_do_prefetch := fsmOut.next_mem_do_prefetch
    , next_mem_do_rinst := fsmOut.next_mem_do_rinst
    , next_mem_do_rdata := fsmOut.next_mem_do_rdata
    , next_mem_do_wdata := fsmOut.next_mem_do_wdata }
  let memNext := stepMemIfEval memIn
  have hmemNextEq : memNextQ = memNext.toQ := by
    rw [hmemNextQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hinpEq, hexEq, hmEq, hmcEq, hfsmOutEq]
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases fsmOut with ⟨_, _, _, _, _, _, _, _⟩
    exact hmmF memIn
  apply QuartzSimp.qBind; intro execNextQ hexecNextQ
  let execNext : PicoExecState := { fsmOut.exec with pcpi_insn := decOut.pcpi_insn }
  have hexecNextEq : execNextQ = execNext.toQ := by
    rw [hexecNextQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt]
    rw [hfsmOutEq, hdecOutEq]
    rcases fsmOut with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      _, _, _, _, _, _, _⟩
    rcases decOut with ⟨_, _⟩
    rfl
  apply QuartzSimp.qBind; intro stNextQ hstNextQ
  let stNext : PicoRv32State :=
    { core := { mem := memNext, dec := decOut.dec, exec := execNext }
    , cpuregs := regsNext, pcpi_mul := mulNext }
  have hstNextEq : stNextQ = stNext.toQ := by
    rw [hstNextQ]; dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hmemNextEq, hdecOutEq, hexecNextEq, hregsNextEq, hmulNextEq]
    rcases decOut with ⟨_, _⟩; rfl
  apply QuartzSimp.qBind; intro outQ houtQ
  let out : PicoRv32Out :=
    { trap := ex.trap, mem_valid := m.mem_valid, mem_instr := m.mem_instr
    , mem_addr := (m.mem_addr_hi ++ 0#2).cast (by decide)
    , mem_wdata := m.mem_wdata, mem_wstrb := m.mem_wstrb
    , mem_la_read := mc.mem_la_read, mem_la_write := mc.mem_la_write
    , mem_la_addr := mc.mem_la_addr, mem_la_wdata := mc.mem_la_wdata
    , mem_la_wstrb := mc.mem_la_wstrb
    , regfifo_rd := regsOut.regfifo_rd, regfifo_wdata := regsOut.regfifo_wdata
    , regfifo_wr := regsOut.regfifo_wr, quanta_halt := regsOut.quanta_halt
    , gpio_set := regsOut.gpio_set, gpio_clr := regsOut.gpio_clr
    , gpdir_set := regsOut.gpdir_set, gpdir_clr := regsOut.gpdir_clr
    , gpio_set_valid := regsOut.gpio_set_valid, gpio_clr_valid := regsOut.gpio_clr_valid
    , gpdir_set_valid := regsOut.gpdir_set_valid, gpdir_clr_valid := regsOut.gpdir_clr_valid
    , stalling_for_event := regsOut.stalling_for_event
    , event_set := regsOut.event_set, event_set_valid := regsOut.event_set_valid
    , event_clr := regsOut.event_clr, event_clr_valid := regsOut.event_clr_valid
    , dbg_pc := (ex.dbg_pc_hi ++ 0#1).cast (by decide) }
  have houtEq : outQ = out.toQ := by
    rw [houtQ]; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QPath.upd,
      QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    rw [hexEq, hmEq, hmcEq, hregsOutEq]
    rcases ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases mc with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases regsOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [BitVec.cast_eq]
    rfl
  dsimp only [P, QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hstNextEq, houtEq]
  rfl

/-- Next-state projection of `qPicoRv32.stepFn` in structured record form. -/
theorem qPicoRv32_stepFn_next (st : PicoRv32State) (inp : PicoRv32In) :
    PicoRv32State.ofQ (qPicoRv32.stepFn st.toQ inp.toQ).1 = (picoRv32EvalStep st inp).1 := by
  rw [qPicoRv32_stepFn_eq]
  exact PicoRv32State.ofQ_toQ _

/-- Output projection of `qPicoRv32.stepFn` in structured record form. -/
theorem qPicoRv32_stepFn_out (st : PicoRv32State) (inp : PicoRv32In) :
    PicoRv32Out.ofQ (qPicoRv32.stepFn st.toQ inp.toQ).2 = (picoRv32EvalStep st inp).2 := by
  rw [qPicoRv32_stepFn_eq]
  exact PicoRv32Out.ofQ_toQ _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
