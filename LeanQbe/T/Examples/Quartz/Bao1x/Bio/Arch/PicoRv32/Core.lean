/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Core Quartz Model (`1,202` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core`)

Top-level single-clock sequential Quartz model `qPicoRv32` of the BIO-modified `picorv32` core
(`baochip-1x` @ `86d5293`, `picorv32.v` lines 77-2255, instantiated 4× as `mach_0..3__core` in
`bio_bdma.sv` lines 1870-1962).

Composes 8 individually well-formed `QFns` units via `FastWf.QFnsRel.bindClosed*`:
1. `Fsm.wbCombFn` — combinational `next_pc` & `cpuregs` writeback / read enables
2. `MemIf.memCombFn` — combinational look-ahead memory interface & RV32C fetch latch
3. `Decode.instrTrapFn` — combinational `instr_trap` predicate
4. `Alu.picoAluFn` — combinational ALU / barrel shifter / comparator
5. `PicoRegsBio.picoRegsBioStepFn` — `picorv32_regs_bio` child (`544` FF)
6. `PicoFastMul.picoFastMulStepFn` — `picorv32_pcpi_fast_mul` child (`133` FF)
7. `Fsm.stepCpuFsmFn` — main `cpu_state` FSM (`263` FF exec/PC/latched regs)
8. `Decode.stepDecodeFn` & `MemIf.stepMemIfFn` — decoder (`133` FF) & memory FSM (`129` FF)

Total fabricated state: `525 + 544 + 133 = 1,202` FF exact (`hasNoPadding = true`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. Composed Single-Cycle Step Function (`1,202` FF) -/

/-- Closed `QFns` single-cycle step function for `picorv32` in the BIO silicon configuration
(`525` FF local + `544` FF `cpuregs` + `133` FF `pcpi_mul` = `1,202` FF exact). -/
@[expose] def picoRv32StepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PicoRv32State.qtype PicoRv32In.qtype)
                (.pair PicoRv32State.qtype PicoRv32Out.qtype) :=
  (quartz|
    use wbFn      := Fsm.wbCombFn
    use memCombFn := MemIf.memCombFn
    use trapFn    := Decode.instrTrapFn
    use aluFn     := Alu.picoAluFn
    use regsFn    := PicoRegsBio.picoRegsBioStepFn
    use mulFn     := PicoFastMul.picoFastMulStepFn
    use fsmFn     := Fsm.stepCpuFsmFn
    use decFn     := Decode.stepDecodeFn
    use memStepFn := MemIf.stepMemIfFn
    fn step_picorv32 (arg : .pair PicoRv32State.qtype PicoRv32In.qtype) :
        .pair PicoRv32State.qtype PicoRv32Out.qtype :=
      let (st, inp) := arg
      let core := st.core
      let m := core.mem; let d := core.dec; let ex := core.exec
      -- Wave 1: combinational views (`wbComb`, `memComb`, `instrTrap`, `picoAlu`)
      let wb := wbFn({ resetn := inp.resetn, exec := ex, dec := d : Fsm.WbCombIn })
      let mc := memCombFn({
        resetn := inp.resetn, mem := m, next_pc_hi := wb.next_pc_hi,
        reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2,
        latched_branch := ex.latched_branch,
        mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata : MemIf.MemCombIn })
      let iTrap := trapFn(d)
      let alu := aluFn({ dec := d, reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2 : Alu.PicoAluIn })
      -- Wave 2: child modules (`cpuregs` 544 FF, `pcpi_mul` 133 FF)
      let regsIn : PicoRegsBioIn :=
        { reset_n           := inp.resetn
        , wen               := wb.cpuregs_wen
        , ren1              := wb.cpuregs_ren1
        , ren2              := wb.cpuregs_ren2
        , waddr             := wb.cpuregs_waddr
        , raddr1            := wb.cpuregs_raddr1
        , raddr2            := wb.cpuregs_raddr2
        , wdata             := wb.cpuregs_wdata
        , regfifo_rdata_0   := inp.regfifo_rdata_0
        , regfifo_rdata_1   := inp.regfifo_rdata_1
        , regfifo_rdata_2   := inp.regfifo_rdata_2
        , regfifo_rdata_3   := inp.regfifo_rdata_3
        , gpio_pins         := inp.gpio_pins
        , aggregated_events := inp.aggregated_events
        , core_id           := inp.core_id
        , clk_count         := inp.clk_count }
      let (regsNext, regsOut) := regsFn(st.cpuregs, regsIn)
      let mulIn : PicoFastMulIn :=
        { resetn     := inp.resetn
        , pcpi_valid := ex.pcpi_valid
        , pcpi_insn  := ex.pcpi_insn
        , pcpi_rs1   := ex.reg_op1
        , pcpi_rs2   := ex.reg_op2 }
      let (mulNext, mulOut) := mulFn(st.pcpi_mul, mulIn)
      -- Wave 3: core sequential state transitions (`Fsm`, `Decode`, `MemIf`)
      let fsmOut := fsmFn({
        resetn := inp.resetn, exec := ex, dec := d, mem := m,
        instr_trap := iTrap, alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0,
        mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word,
        cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2,
        pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd,
        pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready : Fsm.StepFsmIn })
      let decOut := decFn({
        resetn := inp.resetn, dec := d, pcpi_insn := ex.pcpi_insn,
        mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched,
        mem_do_rinst_done := m.mem_do_rinst && mc.mem_done,
        next_decoder_trigger := fsmOut.next_decoder_trigger,
        next_decoder_pseudo := fsmOut.next_decoder_pseudo : Decode.StepDecodeIn })
      let memNext := memStepFn({
        resetn := inp.resetn, trap := ex.trap,
        mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata,
        mem := m, mc := mc,
        next_mem_wordsize := fsmOut.next_mem_wordsize,
        next_mem_do_prefetch := fsmOut.next_mem_do_prefetch,
        next_mem_do_rinst := fsmOut.next_mem_do_rinst,
        next_mem_do_rdata := fsmOut.next_mem_do_rdata,
        next_mem_do_wdata := fsmOut.next_mem_do_wdata : MemIf.StepMemIfIn })
      let execNext : PicoExecState := { fsmOut.exec with pcpi_insn := decOut.pcpi_insn }
      let stNext : PicoRv32State :=
        { core := { mem := memNext, dec := decOut.dec, exec := execNext : PicoLocalState }
        , cpuregs := regsNext
        , pcpi_mul := mulNext }
      -- Wave 4: active RTL output pins
      let out : PicoRv32Out :=
        { trap               := ex.trap
        , mem_valid          := m.mem_valid
        , mem_instr          := m.mem_instr
        , mem_addr           := m.mem_addr_hi ++ 0#2
        , mem_wdata          := m.mem_wdata
        , mem_wstrb          := m.mem_wstrb
        , mem_la_read        := mc.mem_la_read
        , mem_la_write       := mc.mem_la_write
        , mem_la_addr        := mc.mem_la_addr
        , mem_la_wdata       := mc.mem_la_wdata
        , mem_la_wstrb       := mc.mem_la_wstrb
        , regfifo_rd         := regsOut.regfifo_rd
        , regfifo_wdata      := regsOut.regfifo_wdata
        , regfifo_wr         := regsOut.regfifo_wr
        , quanta_halt        := regsOut.quanta_halt
        , gpio_set           := regsOut.gpio_set
        , gpio_clr           := regsOut.gpio_clr
        , gpdir_set          := regsOut.gpdir_set
        , gpdir_clr          := regsOut.gpdir_clr
        , gpio_set_valid     := regsOut.gpio_set_valid
        , gpio_clr_valid     := regsOut.gpio_clr_valid
        , gpdir_set_valid    := regsOut.gpdir_set_valid
        , gpdir_clr_valid    := regsOut.gpdir_clr_valid
        , stalling_for_event := regsOut.stalling_for_event
        , event_set          := regsOut.event_set
        , event_set_valid    := regsOut.event_set_valid
        , event_clr          := regsOut.event_clr
        , event_clr_valid    := regsOut.event_clr_valid
        , dbg_pc             := ex.dbg_pc_hi ++ 0#1 }
      (stNext, out))

/-- Standalone sequential Quartz module for `picorv32` in the BIO silicon configuration
(`1,202` FF exact = `525` local + `544` `cpuregs` + `133` `pcpi_mul`). -/
@[expose] def qPicoRv32 :
    QSeqModule PicoRv32In.qtype PicoRv32State.qtype PicoRv32Out.qtype :=
  mkSeq "picorv32" (picoRv32StepFn _ _)

/-! ## 2. O(1) Modular Well-Formedness Proofs (`<= std3`) -/

/-- Modular PHOAS well-formedness of `picoRv32StepFn` via batched `QFnsRel.bindClosed5` +
nested `bindClosed` + `fast_quartz_wf`. -/
theorem picoRv32StepFn_wf : QFns.Wf picoRv32StepFn := by
  intro var1 var2 fn1 fn2
  unfold picoRv32StepFn
  refine FastWf.QFnsRel.bindClosed5
    Fsm.wbCombFn_wf MemIf.memCombFn_wf Decode.instrTrapFn_wf Alu.picoAluFn_wf
    PicoRegsBio.picoRegsBioStepFn_wf
    fun _ _ _ _ _ _ _ _ _ _ =>
  QFnsRel.bindClosed PicoFastMul.picoFastMulStepFn_wf fun _ _ =>
  QFnsRel.bindClosed Fsm.stepCpuFsmFn_wf fun _ _ =>
  QFnsRel.bindClosed Decode.stepDecodeFn_wf fun _ _ =>
  QFnsRel.bindClosed MemIf.stepMemIfFn_wf fun _ _ => ?_
  fast_quartz_wf

/-- Sequential module well-formedness of `qPicoRv32` (`1,202` FF). -/
theorem qPicoRv32_wf : qPicoRv32.Wf :=
  ⟨picoRv32StepFn_wf, QSeqModule.wf_bads_nil⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
