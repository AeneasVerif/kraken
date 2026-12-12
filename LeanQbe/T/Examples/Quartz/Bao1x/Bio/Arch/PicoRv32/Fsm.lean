/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Main CPU State Machine & Writeback Control
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm`)

Cycle-exact and register-exact Quartz specification of the PicoRV32 main `cpu_state` FSM and
register-file/PCPI writeback control (`picorv32.v` lines 376-397, 1268, 1364-1389, 1460-1484,
1489-2063) in the BIO silicon configuration (`ENABLE_REGS_16_31 = 1`, `ENABLE_REGS_DUALPORT = 1`,
`BARREL_SHIFTER = 1`, `COMPRESSED_ISA = 1`, `CATCH_MISALIGN = 0`, `CATCH_ILLINSN = 1`,
`ENABLE_FAST_MUL = 1`, `ENABLE_PCPI = 0`, `ENABLE_IRQ = 0`, `ENABLE_COUNTERS = 0`,
`ENABLE_TRACE = 0`, `PROGADDR_RESET = 0`, `STACKADDR = 0x0000_0fff`).

Modularly factored into per-state `QFns` (`wbCombFn`, `fsmFetchFn`, `fsmLdRs1Fn`,
`fsmExecMemFn`, composed into `stepCpuFsmFn`) so each sub-function is individually readable,
proof-friendly, and passes `QFns.wf_of_roundtrip` / `fast_quartz_wf` well under default depth.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. FSM Combinational, Per-State, and Sequential Port Records -/

-- Inputs to `wbComb` (feeds `memComb`, `cpuregs`, and `pcpi_mul`).
quartz_struct! WbCombIn where
  resetn : BitVec 1
  exec   : PicoExecState
  dec    : PicoDecState

-- Outputs of `wbComb`.
quartz_struct! WbCombOut where
  next_pc_hi     : BitVec 31
  cpuregs_wen    : BitVec 1
  cpuregs_ren1   : BitVec 1
  cpuregs_ren2   : BitVec 1
  cpuregs_waddr  : BitVec 6
  cpuregs_raddr1 : BitVec 6
  cpuregs_raddr2 : BitVec 6
  cpuregs_wdata  : BitVec 32

-- Inputs to `stepCpuFsm`.
quartz_struct! StepFsmIn where
  resetn         : BitVec 1
  exec           : PicoExecState
  dec            : PicoDecState
  mem            : PicoMemState
  instr_trap     : BitVec 1
  alu_out        : BitVec 32
  alu_out_0      : BitVec 1
  mem_done       : BitVec 1
  mem_rdata_word : BitVec 32
  cpuregs_rdata1 : BitVec 32
  cpuregs_rdata2 : BitVec 32
  pcpi_mul_wr    : BitVec 1
  pcpi_mul_rd    : BitVec 32
  pcpi_mul_wait  : BitVec 1
  pcpi_mul_ready : BitVec 1

-- Outputs of `stepCpuFsm` (`exec` has `pcpi_insn` unchanged; `Core` merges `stepDecode.pcpi_insn`).
quartz_struct! StepFsmOut where
  exec                 : PicoExecState
  next_mem_wordsize    : BitVec 2
  next_mem_do_prefetch : BitVec 1
  next_mem_do_rinst    : BitVec 1
  next_mem_do_rdata    : BitVec 1
  next_mem_do_wdata    : BitVec 1
  next_decoder_trigger : BitVec 1
  next_decoder_pseudo  : BitVec 1

-- Per-state candidate outputs for `cpu_state_fetch`.
quartz_struct! FsmFetchOut where
  cur_pc_hi  : BitVec 31
  next_pc_hi : BitVec 31
  jal        : BitVec 1
  do_rinst   : BitVec 1
  do_pref    : BitVec 1
  cpu_state  : BitVec 6

-- Per-state candidate outputs for `cpu_state_ld_rs1`.
quartz_struct! FsmLdRs1Out where
  reg_op1       : BitVec 32
  reg_op2       : BitVec 32
  reg_sh        : BitVec 5
  pcpi_valid    : BitVec 1
  reg_out       : BitVec 32
  latched_store : BitVec 1
  do_rinst      : BitVec 1
  cpu_state     : BitVec 6

-- Per-state candidate outputs for `cpu_state_exec`, `cpu_state_stmem`, and `cpu_state_ldmem`.
quartz_struct! FsmExecMemOut where
  e_reg_out     : BitVec 32
  e_lat_rd      : BitVec 5
  e_lat_store   : BitVec 1
  e_lat_branch  : BitVec 1
  e_lat_stalu   : BitVec 1
  e_cpu_state   : BitVec 6
  e_dec_trig    : BitVec 1
  e_set_rinst   : BitVec 1
  s_ws          : BitVec 2
  s_op1         : BitVec 32
  s_launch      : BitVec 1
  s_cpu_state   : BitVec 6
  s_dec_trig    : BitVec 1
  s_dec_pseudo  : BitVec 1
  l_ws          : BitVec 2
  l_op1         : BitVec 32
  l_launch      : BitVec 1
  l_lat_lu      : BitVec 1
  l_lat_lh      : BitVec 1
  l_lat_lb      : BitVec 1
  l_reg_out     : BitVec 32
  l_cpu_state   : BitVec 6
  l_dec_trig    : BitVec 1
  l_dec_pseudo  : BitVec 1

/-! ## 2. Combinational Writeback & Child-Port Control (`picorv32.v` L1268, L1364-1472) -/

/-- Combinational `next_pc` and `cpuregs` read/write control (`picorv32.v` L1268, L1364-1472). -/
@[expose] def wbComb {var fn}
    (inp : QExpr var fn WbCombIn.qtype) : QEExpr var fn WbCombOut.qtype :=
  (quartz|
    let inp := $inp
    let rstn := inp.resetn; let ex := inp.exec; let d := inp.dec; let cl := d.cls
    let regPc := ex.reg_pc_hi ++ 0#1
    let nextPcHi :=
      if ex.latched_store && ex.latched_branch then ex.reg_out[31:1] else ex.reg_next_pc_hi
    let inFetch := ex.cpu_state == $cpuStateFetch
    let inLdRs1 := ex.cpu_state == $cpuStateLdRs1
    let wrEnRaw := inFetch && (ex.latched_branch || ex.latched_store)
    let linkPc  := regPc + (if ex.latched_compr then 2#32 else 4#32)
    let stVal   := if ex.latched_stalu then ex.alu_out_q else ex.reg_out
    -- `picorv32.v:1349` sets `cpuregs_write_data = 'bx` outside `cpu_state_fetch`; fabricated
    -- silicon (`picorv32_..._120..123`) drops the outer `inFetch` gate so ungated `cpuregs`
    -- outputs (`regfifo_wdata`, `gpio_*`, `event_*`) match silicon bit-for-bit unconditionally.
    let wrData  :=
      if ex.latched_branch then linkPc else if ex.latched_store then stVal else 0#32
    let ren2Mask :=
      !cl.is_slli_srli_srai && !cl.is_jalr_addi_slti_sltiu_xori_ori_andi &&
      !cl.is_lui_auipc_jal && !cl.is_lb_lh_lw_lbu_lhu
    { next_pc_hi     := nextPcHi
    , cpuregs_wen    := rstn && wrEnRaw && (ex.latched_rd != 0#5)
    , cpuregs_ren1   := rstn && inLdRs1
    , cpuregs_ren2   := rstn && inLdRs1 && ren2Mask
    , cpuregs_waddr  := 0#1 ++ ex.latched_rd
    , cpuregs_raddr1 := 0#1 ++ d.decoded_rs1
    , cpuregs_raddr2 := 0#1 ++ d.decoded_rs2
    , cpuregs_wdata  := wrData : WbCombOut })

/-- Closed `QFns` wrapper for `wbComb`. -/
@[expose] def wbCombFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn WbCombIn.qtype WbCombOut.qtype :=
  (quartz|
    fn wb_comb (arg : WbCombIn.qtype) : WbCombOut.qtype :=
      $(wbComb (quartz| arg)))

theorem wbCombFn_wf : QFns.Wf wbCombFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 3. Per-State Helpers (`fsmFetchFn`, `fsmLdRs1Fn`, `fsmExecMemFn`) -/

/-- `cpu_state_fetch` next-state candidate (`picorv32.v` lines 1579-1665). -/
@[expose] def fsmFetchFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepFsmIn.qtype FsmFetchOut.qtype :=
  (quartz|
    fn fsm_fetch (inp : StepFsmIn.qtype) : FsmFetchOut.qtype :=
      let ex := inp.exec; let d := inp.dec; let m := inp.mem; let fl := d.flow
      let regNextPc := ex.reg_next_pc_hi ++ 0#1
      let branchTgt := (if ex.latched_stalu then ex.alu_out_q else ex.reg_out) &&& 0xfffffffe#32
      let curPc := if ex.latched_branch && ex.latched_store then branchTgt else regNextPc
      let incPc := curPc + (if d.compressed_instr then 2#32 else 4#32)
      let jalPc := curPc + (d.decoded_imm_j_hi ++ 0#1)
      let fTrig := d.decoder_trigger
      let fJal  := fTrig && fl.instr_jal
      let fStep := fTrig && !fl.instr_jal
      let fNextPcHi :=
        if fJal then jalPc[31:1]
        else if fStep then incPc[31:1]
        else curPc[31:1]
      { cur_pc_hi  := curPc[31:1]
      , next_pc_hi := fNextPcHi
      , jal        := fJal
      , do_rinst   := if fTrig then fl.instr_jal else true
      , do_pref    := if fStep then !fl.instr_jalr else m.mem_do_prefetch
      , cpu_state  := if fStep then $cpuStateLdRs1 else ex.cpu_state : FsmFetchOut })

theorem fsmFetchFn_wf : QFns.Wf fsmFetchFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- `cpu_state_ld_rs1` next-state candidate (`picorv32.v` lines 1667-1845). -/
@[expose] def fsmLdRs1Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepFsmIn.qtype FsmLdRs1Out.qtype :=
  (quartz|
    fn fsm_ld_rs1 (inp : StepFsmIn.qtype) : FsmLdRs1Out.qtype :=
      let ex := inp.exec; let d := inp.dec; let m := inp.mem
      let fl := d.flow; let cl := d.cls
      let regPc := ex.reg_pc_hi ++ 0#1
      let rs1 := if d.decoded_rs1 != 0#5 then inp.cpuregs_rdata1 else 0#32
      let rs2 := if d.decoded_rs2 != 0#5 then inp.cpuregs_rdata2 else 0#32
      let pcpiReady := inp.pcpi_mul_ready
      let pcpiWr := if pcpiReady then inp.pcpi_mul_wr else false
      let bTrap := inp.instr_trap
      let bLui  := !bTrap && cl.is_lui_auipc_jal
      let bLoad := !bTrap && !bLui && cl.is_lb_lh_lw_lbu_lhu
      let bImm  := !bTrap && !bLui && !bLoad &&
                   (cl.is_jalr_addi_slti_sltiu_xori_ori_andi || cl.is_slli_srli_srai)
      let bDef  := !bTrap && !bLui && !bLoad && !bImm
      let trapFin  := bTrap && pcpiReady
      let trapFail := bTrap && !pcpiReady && (ex.pcpi_timeout || fl.instr_ecall_ebreak)
      let op1 := if bLui then (if fl.instr_lui then 0#32 else regPc) else rs1
      let op2 :=
        if bTrap || bDef then rs2
        else if bLui then d.decoded_imm
        else if bImm then (if cl.is_slli_srli_srai then zext(32, d.decoded_rs2) else d.decoded_imm)
        else 0#32
      let doRinst :=
        if trapFin || bLoad || (bDef && cl.is_sb_sh_sw) then true
        else if bLui || bImm || (bDef && !cl.is_sb_sh_sw) then m.mem_do_prefetch
        else m.mem_do_rinst
      let nxtState :=
        if trapFin then $cpuStateFetch
        else if trapFail then $cpuStateTrap
        else if bTrap then ex.cpu_state
        else if bLoad then $cpuStateLdmem
        else if bDef && cl.is_sb_sh_sw then $cpuStateStmem
        else $cpuStateExec
      { reg_op1       := op1
      , reg_op2       := op2
      -- `reg_sh <= 'bx` (`picorv32.v:1491`); silicon drives `rs2[4:0]` unconditionally in `ld_rs1`.
      , reg_sh        := rs2[4:0]
      , pcpi_valid    := if bTrap then !(pcpiReady || ex.pcpi_timeout || fl.instr_ecall_ebreak)
                         else ex.pcpi_valid
      -- `reg_out <= 'bx` (`picorv32.v:1492`); silicon drives `pcpi_mul_rd` in `ld_rs1`.
      , reg_out       := inp.pcpi_mul_rd
      , latched_store := if trapFin then pcpiWr else ex.latched_store
      , do_rinst      := doRinst
      , cpu_state     := nxtState : FsmLdRs1Out })

theorem fsmLdRs1Fn_wf : QFns.Wf fsmLdRs1Fn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- `cpu_state_exec`, `cpu_state_stmem`, and `cpu_state_ldmem` candidates (`picorv32.v`
L1893-2000). -/
@[expose] def fsmExecMemFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepFsmIn.qtype FsmExecMemOut.qtype :=
  (quartz|
    fn fsm_exec_mem (inp : StepFsmIn.qtype) : FsmExecMemOut.qtype :=
      let ex := inp.exec; let d := inp.dec; let m := inp.mem
      let fl := d.flow; let dm := d.mem; let cl := d.cls
      let regPc := ex.reg_pc_hi ++ 0#1
      let defTrig := m.mem_do_rinst && inp.mem_done
      -- EXEC (L1893-1915)
      let eBr := cl.is_beq_bne_blt_bge_bltu_bgeu
      let eBrTaken := eBr && inp.alu_out_0
      let eState :=
        if eBr then (if inp.mem_done then $cpuStateFetch else ex.cpu_state)
        else $cpuStateFetch
      -- STMEM (L1942-1966)
      let canAct := !m.mem_do_prefetch || inp.mem_done
      let sLaunch := canAct && !m.mem_do_wdata
      let sFin := canAct && !m.mem_do_prefetch && inp.mem_done
      let sWsVal :=
        if dm.instr_sb then 2#2 else if dm.instr_sh then 1#2
        else if dm.instr_sw then 0#2 else m.mem_wordsize
      -- LDMEM (L1968-2000)
      let lLaunch := canAct && !m.mem_do_rdata
      let lFin := canAct && !m.mem_do_prefetch && inp.mem_done
      let lWsVal :=
        if dm.instr_lb || dm.instr_lbu then 2#2
        else if dm.instr_lh || dm.instr_lhu then 1#2
        else if dm.instr_lw then 0#2 else m.mem_wordsize
      -- Silicon byte-lane refinement of `picorv32.v:1492,2044` (`reg_out <= 'bx`, `parallel_case`).
      let rword := inp.mem_rdata_word
      let lLo8  := rword[7:0]
      let lMid8 :=
        if ex.latched_is_lu || ex.latched_is_lh then rword[15:8]
        else if ex.latched_is_lb then sext(8, rword[7]) else 0#8
      let lHi16 :=
        if ex.latched_is_lu then rword[31:16]
        else if ex.latched_is_lh then sext(16, rword[15])
        else if ex.latched_is_lb then sext(16, rword[7]) else 0#16
      let lVal  := lHi16 ++ lMid8 ++ lLo8
      let addrSum := ex.reg_op1 + d.decoded_imm
      { e_reg_out    := regPc + d.decoded_imm
      , e_lat_rd     := if eBr then 0#5 else ex.latched_rd
      , e_lat_store  := if eBr then inp.alu_out_0 else true
      , e_lat_branch := if eBr then inp.alu_out_0 else fl.instr_jalr
      , e_lat_stalu  := if eBr then ex.latched_stalu else true
      , e_cpu_state  := eState
      , e_dec_trig   := if eBrTaken then false else defTrig
      , e_set_rinst  := eBrTaken
      , s_ws         := if sLaunch then sWsVal else m.mem_wordsize
      , s_op1        := if sLaunch then addrSum else ex.reg_op1
      , s_launch     := sLaunch
      , s_cpu_state  := if sFin then $cpuStateFetch else ex.cpu_state
      , s_dec_trig   := if sFin then true else defTrig
      , s_dec_pseudo := sFin
      , l_ws         := if lLaunch then lWsVal else m.mem_wordsize
      , l_op1        := if lLaunch then addrSum else ex.reg_op1
      , l_launch     := lLaunch
      , l_lat_lu     := if lLaunch then cl.is_lbu_lhu_lw else ex.latched_is_lu
      , l_lat_lh     := if lLaunch then dm.instr_lh else ex.latched_is_lh
      , l_lat_lb     := if lLaunch then dm.instr_lb else ex.latched_is_lb
      , l_reg_out    := lVal
      , l_cpu_state  := if lFin then $cpuStateFetch else ex.cpu_state
      , l_dec_trig   := if lFin then true else defTrig
      , l_dec_pseudo := lFin : FsmExecMemOut })

theorem fsmExecMemFn_wf : QFns.Wf fsmExecMemFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 4. Main `cpu_state` Composition (`stepCpuFsmFn`) -/

/-- Composed main `cpu_state` sequential transition (`picorv32.v` lines 1489-2063). -/
@[expose] def stepCpuFsmFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepFsmIn.qtype StepFsmOut.qtype :=
  (quartz|
    use fetchFn   := fsmFetchFn
    use ldRs1Fn   := fsmLdRs1Fn
    use execMemFn := fsmExecMemFn
    fn step_cpu_fsm (inp : StepFsmIn.qtype) : StepFsmOut.qtype :=
      let rstn := inp.resetn; let ex := inp.exec; let d := inp.dec; let m := inp.mem
      let f  := fetchFn(inp)
      let l1 := ldRs1Fn(inp)
      let em := execMemFn(inp)
      let isTrap  := ex.cpu_state == $cpuStateTrap
      let isFetch := ex.cpu_state == $cpuStateFetch
      let isLdRs1 := ex.cpu_state == $cpuStateLdRs1
      let isExec  := ex.cpu_state == $cpuStateExec
      let isStmem := ex.cpu_state == $cpuStateStmem
      let isLdmem := ex.cpu_state == $cpuStateLdmem
      let tcDec := if ex.pcpi_timeout_counter != 0#4 then ex.pcpi_timeout_counter - 1#4
                   else ex.pcpi_timeout_counter
      let tcNext := if rstn && ex.pcpi_valid && !inp.pcpi_mul_wait then tcDec else 0xf#4
      -- `picorv32.v:1517,1558`: `pcpi_timeout <= !pcpi_timeout_counter` is outside the
      -- `pcpi_valid` branch (cleared only by `!resetn`), matching silicon `pcpi_timeout_reg`.
      let toNext := if !rstn then false else (ex.pcpi_timeout_counter == 0#4)
      let defTrig := m.mem_do_rinst && inp.mem_done
      let clrMemDo := !rstn || inp.mem_done
      let doPrefPre := if isFetch then f.do_pref else m.mem_do_prefetch
      let doRinstPre :=
        if isFetch then f.do_rinst else if isLdRs1 then l1.do_rinst else m.mem_do_rinst
      let execNext : PicoExecState :=
        { reg_pc_hi :=
            if !rstn then $progAddrResetHi
            else if isFetch then f.cur_pc_hi else ex.reg_pc_hi
        , reg_next_pc_hi :=
            if !rstn then $progAddrResetHi
            else if isFetch then f.next_pc_hi else ex.reg_next_pc_hi
        , reg_op1 :=
            if !rstn then ex.reg_op1
            else if isLdRs1 then l1.reg_op1
            else if isStmem then em.s_op1
            else if isLdmem then em.l_op1 else ex.reg_op1
        , reg_op2 := if !rstn then ex.reg_op2 else if isLdRs1 then l1.reg_op2 else ex.reg_op2
        , reg_out :=
            if !rstn then $stackAddr
            else if isLdRs1 then l1.reg_out
            else if isExec then em.e_reg_out
            else if isLdmem then em.l_reg_out else 0#32
        -- `reg_sh` is unreset in `picorv32.v:1491,1545-1572` and silicon (`SDFQD`/`MB4SRLSDFQD`).
        , reg_sh := if isLdRs1 then l1.reg_sh else 0#5
        , alu_out_q := inp.alu_out
        , dbg_pc_hi := ex.reg_pc_hi[10:0]
        , pcpi_insn := ex.pcpi_insn
        , pcpi_valid := if !rstn then false else if isLdRs1 then l1.pcpi_valid else ex.pcpi_valid
        , pcpi_timeout_counter := tcNext
        , pcpi_timeout := toNext
        , trap := rstn && isTrap
        , cpu_state :=
            if !rstn then $cpuStateFetch
            else if isFetch then f.cpu_state
            else if isLdRs1 then l1.cpu_state
            else if isExec then em.e_cpu_state
            else if isStmem then em.s_cpu_state
            else if isLdmem then em.l_cpu_state else ex.cpu_state
        , latched_store :=
            if !rstn then true
            else if isFetch then false
            else if isLdRs1 then l1.latched_store
            else if isExec then em.e_lat_store
            else if isLdmem then true else ex.latched_store
        , latched_stalu :=
            if !rstn then false
            else if isFetch then false
            else if isExec then em.e_lat_stalu else ex.latched_stalu
        , latched_branch :=
            if !rstn then false
            else if isFetch then f.jal
            else if isExec then em.e_lat_branch else ex.latched_branch
        , latched_compr :=
            if !rstn then ex.latched_compr
            else if isFetch then d.compressed_instr else ex.latched_compr
        , latched_is_lu :=
            if !rstn then false
            else if isFetch then false
            else if isLdmem then em.l_lat_lu else ex.latched_is_lu
        , latched_is_lh :=
            if !rstn then false
            else if isFetch then false
            else if isLdmem then em.l_lat_lh else ex.latched_is_lh
        , latched_is_lb :=
            if !rstn then false
            else if isFetch then false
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
      , next_mem_do_prefetch := if clrMemDo then false else doPrefPre
      , next_mem_do_rinst :=
          if rstn && isExec && em.e_set_rinst then true
          else if clrMemDo then false else doRinstPre
      , next_mem_do_rdata :=
          if rstn && isLdmem && em.l_launch then true
          else if clrMemDo then false else m.mem_do_rdata
      , next_mem_do_wdata :=
          if rstn && isStmem && em.s_launch then true
          else if clrMemDo then false else m.mem_do_wdata
      , next_decoder_trigger :=
          if !rstn then defTrig
          else if isExec then em.e_dec_trig
          else if isStmem then em.s_dec_trig
          else if isLdmem then em.l_dec_trig else defTrig
      , next_decoder_pseudo :=
          if !rstn then false
          else if isStmem then em.s_dec_pseudo
          else if isLdmem then em.l_dec_pseudo else false : StepFsmOut })

/-- Modular PHOAS well-formedness of `stepCpuFsmFn`. -/
theorem stepCpuFsmFn_wf : QFns.Wf stepCpuFsmFn := by
  intro var1 var2 fn1 fn2
  unfold stepCpuFsmFn
  refine QFnsRel.bindClosed fsmFetchFn_wf fun _ _ =>
    QFnsRel.bindClosed fsmLdRs1Fn_wf fun _ _ =>
    QFnsRel.bindClosed fsmExecMemFn_wf fun _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
