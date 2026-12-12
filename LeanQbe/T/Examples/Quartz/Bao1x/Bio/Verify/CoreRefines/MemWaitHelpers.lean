/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MulRefines

/-!
# M3 Shard 4a: Load/Store Bus-Cycle & Wait-State Helpers (`MemWaitHelpers`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MemWaitHelpers`)

Proves single-instruction multi-cycle refinement from `CleanBoundary.readyLdRs1` (unblocked read
phase) for all memory instructions (both 32-bit RV32I and 16-bit RV32C, both aligned and
misaligned `CATCH_MISALIGN = 0` per E6):
1. Loads (`LB`, `LH`, `LW`, `LBU`, `LHU`, `C.LW`, `C.LWSP`): `ld_rs1` → 1–2 cycles prefetch
   completion + Stage-1 of `nextPc` → data-read bus launch + Stage-2 of `nextPc` → data-read
   completion + Stage-3 (`DecAllAgrees`) landing in `cpuStateFetch` with
   `FetchMemInv.prefetchedStage2` + `FetchWbState.normal`, dispatched via `writeback_dispatch`.
2. Stores (`SB`, `SH`, `SW`, `C.SW`, `C.SWSP`): `ld_rs1` → 1–2 cycles prefetch completion +
   Stage-1 → data-write bus launch + Stage-2 → data-write completion committing `bioWriteMasked`
   + Stage-3, landing directly in `CleanBoundary.fetchWait` (`FetchMemInv.prefetchedStage2`) at
   `nextPc` under `StepPrecond`'s non-self-modifying sequential-prefetch guard.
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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

public section

/-! ## 1. `cpuStateLdmem` / `cpuStateStmem` Step Projections & Bus-Cycle Lemmas -/

theorem picoRv32EvalStep_ldmem_proj (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateLdmem)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hpmul : q.pcpi_mul.active = 0#2) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ex := q.core.exec; let d := q.core.dec; let m := q.core.mem
    let wb := wbCombEval { resetn := 1#1, exec := ex, dec := d }
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := wb.next_pc_hi
      , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
      , latched_branch := ex.latched_branch
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata }
    let alu := picoAluEval d ex.reg_op1 ex.reg_op2
    let regsOut := picoRegsBioEvalOut q.cpuregs
      { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
      , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
      , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
      , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
      , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
      , aggregated_events := inp.aggregated_events, core_id := inp.core_id
      , clk_count := inp.clk_count }
    let mulOut := picoFastMulEvalOut q.pcpi_mul
    let fsmIn : StepFsmIn :=
      { resetn := 1#1, exec := ex, dec := d, mem := m
      , instr_trap := instrTrapEval d
      , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
      , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
      , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
    let em := fsmExecMemEval fsmIn
    let q' := (picoRv32EvalStep q inp).1
    q'.pcpi_mul.active = 0#2 ∧
    q'.core.exec.trap = 0#1 ∧
    q'.core.exec.pcpi_valid = 0#1 ∧
    q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
    q'.core.exec.pcpi_timeout = 0#1 ∧
    q'.core.exec.cpu_state = em.l_cpu_state ∧
    q'.core.exec.reg_next_pc_hi = ex.reg_next_pc_hi ∧
    q'.core.exec.reg_op1 = em.l_op1 ∧
    q'.core.exec.reg_out = em.l_reg_out ∧
    q'.core.exec.latched_store = 1#1 ∧
    q'.core.exec.latched_stalu = ex.latched_stalu ∧
    q'.core.exec.latched_branch = ex.latched_branch ∧
    q'.core.exec.latched_is_lu = em.l_lat_lu ∧
    q'.core.exec.latched_is_lh = em.l_lat_lh ∧
    q'.core.exec.latched_is_lb = em.l_lat_lb ∧
    q'.core.exec.latched_rd = ex.latched_rd ∧
    q'.core.dec = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.l_dec_trig
      , next_decoder_pseudo := em.l_dec_pseudo }).dec ∧
    q'.core.exec.pcpi_insn = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.l_dec_trig
      , next_decoder_pseudo := em.l_dec_pseudo }).pcpi_insn ∧
    q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := ex.trap
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata
      , mem := m, mc := mc, next_mem_wordsize := em.l_ws
      , next_mem_do_prefetch := if mc.mem_done != 0#1 then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if mc.mem_done != 0#1 then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata :=
          if em.l_launch != 0#1 then 1#1 else if mc.mem_done != 0#1 then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_wdata } := by
  dsimp only [picoRv32EvalStep]
  rw [stepCpuFsmEval_ldmem_eq _ rfl hcs hpv hptc]
  dsimp only
  have hmul : (picoFastMulEvalNext q.pcpi_mul
      { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
      , pcpi_insn := q.core.exec.pcpi_insn
      , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 }).active = 0#2 := by
    simp [picoFastMulEvalNext, hpmul, hpv]
  exact ⟨hmul, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

theorem picoRv32EvalStep_stmem_proj (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (memReady : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateStmem)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hpmul : q.pcpi_mul.active = 0#2) :
    let inp := mkPicoCoreIn cid q shared env memReady
    let ex := q.core.exec; let d := q.core.dec; let m := q.core.mem
    let wb := wbCombEval { resetn := 1#1, exec := ex, dec := d }
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := wb.next_pc_hi
      , reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2
      , latched_branch := ex.latched_branch
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata }
    let alu := picoAluEval d ex.reg_op1 ex.reg_op2
    let regsOut := picoRegsBioEvalOut q.cpuregs
      { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
      , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
      , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
      , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
      , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
      , aggregated_events := inp.aggregated_events, core_id := inp.core_id
      , clk_count := inp.clk_count }
    let mulOut := picoFastMulEvalOut q.pcpi_mul
    let fsmIn : StepFsmIn :=
      { resetn := 1#1, exec := ex, dec := d, mem := m
      , instr_trap := instrTrapEval d
      , alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0
      , mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word
      , cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2
      , pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd
      , pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready }
    let em := fsmExecMemEval fsmIn
    let q' := (picoRv32EvalStep q inp).1
    q'.pcpi_mul.active = 0#2 ∧
    q'.core.exec.trap = 0#1 ∧
    q'.core.exec.pcpi_valid = 0#1 ∧
    q'.core.exec.pcpi_timeout_counter ≠ 0#4 ∧
    q'.core.exec.pcpi_timeout = 0#1 ∧
    q'.core.exec.cpu_state = em.s_cpu_state ∧
    q'.core.exec.reg_next_pc_hi = ex.reg_next_pc_hi ∧
    q'.core.exec.reg_op1 = em.s_op1 ∧
    q'.core.exec.reg_op2 = ex.reg_op2 ∧
    q'.core.exec.latched_store = ex.latched_store ∧
    q'.core.exec.latched_branch = ex.latched_branch ∧
    q'.core.dec = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.s_dec_trig
      , next_decoder_pseudo := em.s_dec_pseudo }).dec ∧
    q'.core.exec.pcpi_insn = (stepDecodeEval
      { resetn := 1#1, dec := d, pcpi_insn := ex.pcpi_insn
      , mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched
      , mem_do_rinst_done := BitVec.ofBool ((m.mem_do_rinst != 0#1) && (mc.mem_done != 0#1))
      , next_decoder_trigger := em.s_dec_trig
      , next_decoder_pseudo := em.s_dec_pseudo }).pcpi_insn ∧
    q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := ex.trap
      , mem_ready := BitVec.ofBool memReady, mem_rdata := inp.mem_rdata
      , mem := m, mc := mc, next_mem_wordsize := em.s_ws
      , next_mem_do_prefetch := if mc.mem_done != 0#1 then 0#1 else m.mem_do_prefetch
      , next_mem_do_rinst := if mc.mem_done != 0#1 then 0#1 else m.mem_do_rinst
      , next_mem_do_rdata := if mc.mem_done != 0#1 then 0#1 else m.mem_do_rdata
      , next_mem_do_wdata :=
          if em.s_launch != 0#1 then 1#1 else if mc.mem_done != 0#1 then 0#1
            else m.mem_do_wdata } := by
  dsimp only [picoRv32EvalStep]
  rw [stepCpuFsmEval_stmem_eq _ rfl hcs hpv hptc]
  dsimp only
  have hmul : (picoFastMulEvalNext q.pcpi_mul
      { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid
      , pcpi_insn := q.core.exec.pcpi_insn
      , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 }).active = 0#2 := by
    simp [picoFastMulEvalNext, hpmul, hpv]
  exact ⟨hmul, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv32_align4_lit (x : BitVec 32) :
    (x.extractLsb' 2 30 ++ 0#2 : BitVec 32) = x &&& ~~~3#32 := by
  have h := bv32_align4_eq_extract_app x
  rw [BitVec.cast_eq] at h
  exact h

/-- Load data-bus launch (`mem_state: 0 → 1`, `mem_do_rdata = 1`, `mem_do_prefetch = mem_do_rinst =
0`):
issues data read at `addr &&& ~~~3#32` with `mem_instr = 0`, `mem_wstrb = 0`, preserving
`PhwInvNext`. -/
theorem mem_load_bus_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr op2 rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 1#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := ws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 0#1 ∧
    m'.mem_addr_hi = addr.extractLsb' 2 30 ∧ m'.mem_wstrb = 0#4 ∧
    m'.mem_wordsize = ws ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 1#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_la_addr = addr &&& ~~~3#32 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, bv32_align4_lit]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
    Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨bv32_extract_align4_hi addr, ⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- Load data-bus completion (`mem_state: 1 → 0`, `mem_do_rdata = 1`, arbitrary `last_mem_valid`):
completes transfer, returns to idle `mem_state = 0`, and preserves `PhwInvNext`. -/
theorem mem_load_bus_finish (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr op2 rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 1#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := ws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 1#1 ∧
    m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hfw, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hrd, hsec,
    bv1_ofBool_f, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_false,
    Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- Store data-bus launch (`mem_state: 0 → 2`, `mem_do_wdata = 1`): latches `mem_addr_hi`,
`mem_wdata = mc.mem_la_wdata`, `mem_wstrb = mc.mem_la_wstrb ≠ 0#4`, preserving `PhwInvNext`. -/
theorem mem_store_bus_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr val rdata : BitVec 32) (k : PicoStoreKind)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 1#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hws : m.mem_wordsize = storeWordsize k)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 2#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 0#1 ∧
    m'.mem_addr_hi = addr.extractLsb' 2 30 ∧
    m'.mem_wdata = mc.mem_la_wdata ∧ m'.mem_wstrb = mc.mem_la_wstrb ∧
    m'.mem_wstrb ≠ 0#4 ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 1#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  have hstrbNz : (memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }).mem_la_wstrb ≠ 0#4 := by
    dsimp only [memCombEval]; rw [hws]
    cases k with
    | sw => dsimp only [storeWordsize]; simp only [bv2_eq_00, ↓reduceIte]; decide
    | sh =>
      dsimp only [storeWordsize]
      simp only [bv2_eq_10, bv2_eq_11, Bool.false_eq_true, ↓reduceIte]
      cases (addr.extractLsb' 1 1 != 0#1) <;> decide
    | sb =>
      dsimp only [storeWordsize]
      simp only [bv2_eq_20, bv2_eq_21, bv2_eq_22, Bool.false_eq_true, ↓reduceIte]
      rcases QuartzSimp.bv2_cases (addr.extractLsb' 0 2) with h | h | h | h <;>
        (rw [h]; decide)
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  rw [hmc_def] at hstrbNz
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 1#1 ∧
      mc.mem_la_addr = addr &&& ~~~3#32 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, bv32_align4_lit]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hc7, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
    bv1_ofBool_f, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.and_false, Bool.or_false,
    Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    true_and]
  refine ⟨bv32_extract_align4_hi addr, hstrbNz, ⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- Store data-bus completion (`mem_state: 2 → 0`, `mem_do_wdata = 1`, arbitrary `last_mem_valid`):
completes bus write and returns to idle `mem_state = 0`, preserving `PhwInvNext`. -/
theorem mem_store_bus_finish (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr val rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 2#2) (hval : m.mem_valid = 1#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 1#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := ws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 1#1 ∧
    m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 1#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hfw, bv2_eq_20, bv2_eq_23, bv2_ne_20]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hsec,
    bv1_ofBool_f, bv2_eq_20, bv2_eq_21, bv2_eq_22, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
    Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- Extracted `stepMemIfEval` wait helper for `PrefetchActive.fetching1` (`mem_ready = false`). -/
private theorem stepMemIfEval_mem_wait_f1 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1) (hrd0 : m.mem_do_rdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1)
    (hfw : m.mem_la_firstword_reg = BitVec.ofBool (nextPc.getLsbD 1))
    (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30)
    (hnophw : nextPc.getLsbD 1 = true → m.prefetched_high_word = 0#1)
    (hc0 : mcV.clear_prefetched_high_word = 0#1)
    (hc1 : mcV.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1))
    (hc3 : mcV.mem_xfer = 0#1) (hc5 : mcV.mem_la_read = 0#1) (hc6 : mcV.mem_la_write = 0#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := rdata, mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    PrefetchActive cid shared nextPc m' ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
      m'.mem_la_secondword = m.mem_la_secondword := by
  dsimp only [stepMemIfEval]
  rw [hc0, hc1, hc3, hc5, hc6]
  simp only [hmst, hmval, hins, hpr, hri, hrd0, hsec, hfw,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ite_self]
  exact ⟨.fetching1 rfl rfl rfl rfl rfl rfl rfl rfl rfl haddr (Or.inr rfl) hnophw,
    trivial, trivial, trivial⟩

/-- Extracted `stepMemIfEval` wait helper for `PrefetchActive.fetching2` (`mem_ready = false`). -/
private theorem stepMemIfEval_mem_wait_f2 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (h1 : nextPc.getLsbD 1 = true)
    (h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1) (hrd0 : m.mem_do_rdata = 0#1)
    (hsec : m.mem_la_secondword = 1#1)
    (haddr : m.mem_addr_hi = (nextPc + 2#32).extractLsb' 2 30)
    (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc)
    (hc0 : mcV.clear_prefetched_high_word = 0#1)
    (hc3 : mcV.mem_xfer = 0#1) (hc5 : mcV.mem_la_read = 0#1) (hc6 : mcV.mem_la_write = 0#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := rdata, mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    PrefetchActive cid shared nextPc m' ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
      m'.mem_la_secondword = m.mem_la_secondword := by
  dsimp only [stepMemIfEval]
  rw [hc0, hc3, hc5, hc6]
  simp only [hmst, hmval, hins, hpr, hri, hrd0, hsec,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl rfl haddr hbuf (Or.inr rfl),
    trivial, trivial, trivial⟩

/-- Load data-bus wait (`mem_state: 1 → 1`, `mem_do_rdata = 1`, `mem_ready = false`). -/
private theorem mem_load_bus_wait (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr op2 rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 0#1)
    (haddr : m.mem_addr_hi = addr.extractLsb' 2 30) (hwstrb : m.mem_wstrb = 0#4)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 1#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := BitVec.ofBool false, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := ws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 0#1 ∧
    m'.mem_addr_hi = addr.extractLsb' 2 30 ∧ m'.mem_wstrb = 0#4 ∧
    m'.mem_wordsize = ws ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 1#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := BitVec.ofBool false, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hins, haddr, hwstrb, hpr, hri, hrd, hsec, hfw,
    bv1_ofBool_f, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self, true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- Store data-bus wait (`mem_state: 2 → 2`, `mem_do_wdata = 1`, `mem_ready = false`). -/
private theorem mem_store_bus_wait (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr val rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 2#2) (hval : m.mem_valid = 1#1) (hins : m.mem_instr = 0#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 1#1)
    (hsec : m.mem_la_secondword = 0#1) (hfw : m.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid shared nextPc m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
      , mem_ready := BitVec.ofBool false, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := ws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 }
    mc.mem_done = 0#1 ∧
    m'.mem_state = 2#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 0#1 ∧
    m'.mem_addr_hi = m.mem_addr_hi ∧ m'.mem_wdata = m.mem_wdata ∧ m'.mem_wstrb = m.mem_wstrb ∧
    m'.mem_wordsize = ws ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 1#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.mem_la_firstword_reg = 0#1 ∧
    PhwInvNext cid shared nextPc m' := by
  dsimp only
  rcases hphw with ⟨⟨hcl, hphw1⟩, hphw2⟩
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := addr, reg_op2 := val, latched_branch := 0#1
    , mem_ready := BitVec.ofBool false, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with hc0 | hc0 <;>
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, bv2_eq_20, bv2_eq_23, bv2_ne_20]
  rcases hmc with ⟨hc0, hc1, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hins, hpr, hri, hsec, hfw,
    bv1_ofBool_f, bv2_eq_20, bv2_eq_21, bv2_eq_22, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero,
    Bool.or_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ite_self, true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1
  exact ⟨hph0, rfl, hbuf0⟩

/-- One `mem_ready = false` prefetch wait cycle in `cpuStateLdmem` (`fetching1`/`fetching2`). -/
theorem ldmem_prefetch_wait_stutter (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) (nextPc w : BitVec 32) (rd : Reg) (v1 : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdmem)
    (hbr : q.core.exec.latched_branch = 0#1) (hsa : q.core.exec.latched_stalu = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = rd.toBitVec5) (hop1 : q.core.exec.reg_op1 = v1)
    (hall : DecAllAgrees q.core.dec w) (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hpa : PrefetchActive cid sh1 nextPc q.core.mem)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q sh1 env false = (q', sh1) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateLdmem ∧
      q'.core.exec.latched_branch = 0#1 ∧ q'.core.exec.latched_stalu = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.latched_rd = rd.toBitVec5 ∧ q'.core.exec.reg_op1 = v1 ∧
      DecAllAgrees q'.core.dec w ∧ q'.core.dec.decoder_trigger = 0#1 ∧
      FetchNoQuantaRd q'.core.dec ∧
      PrefetchActive cid sh1 nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q sh1 env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q sh1 env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_ldmem_proj cid q sh1 env false hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hnpc', hop1', _, _, hsa', hlb',
    _, _, _, hrd', hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := BitVec.ofBool false
    , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }
  have hmc0 : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      (q.core.mem.mem_la_secondword = 0#1 →
        mc.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1)) := by
    cases hpa with
    | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hmval.symm.trans hbus.1) (by decide)
    | fetching1 hmst hmval _ hpr hri hrd0 hwr0 hsec hfw _ hcl hnophw =>
      have hbit1 := bv32_bit1_extract_br nextPc
      have huseF : (nextPc[1] && (q.core.mem.prefetched_high_word != 0#1)) = false := by
        rw [← BitVec.getLsbD_eq_getElem]
        cases hp1 : nextPc.getLsbD 1
        · rfl
        · simp [hnophw hp1]
      dsimp only [mc, memCombEval]; rw [hbit1]
      rcases hcl with hc | hc <;>
        simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, hfw, huseF, bv2_eq_10, bv2_eq_13,
          bv2_ne_10]
    | fetching2 _ _ hmst hmval _ hpr hri hrd0 hwr0 hsec _ _ hcl =>
      dsimp only [mc, memCombEval]
      rcases hcl with hc | hc <;>
        simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc0 with ⟨hc0, hc3, hc4, hc5, hc6, hc1⟩
  have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa.mem_flags
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hbr]; exact hc4
  have hcsEq : q'.core.exec.cpu_state = cpuStateLdmem := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hpr1, hcs]; simp
  have hop1Eq : q'.core.exec.reg_op1 = v1 := by
    rw [hop1']; dsimp only [fsmExecMemEval]; rw [hpr1, hmcDone', hop1]; rfl
  have hall' : DecAllAgrees q'.core.dec w := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_idle_preserves_all rfl rfl rfl (by dsimp only; rw [hmcDone']; simp)
      (Or.inl hdt) hall).1
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hpr1, hri1, hmcDone']; simp
  have hnqr' : FetchNoQuantaRd q'.core.dec :=
    ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata
      , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hmcDone']
    have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
        (fsmExecMemEval inp).l_launch = 0#1 := fun inp hp hm => by
      dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
    have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
        (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp hp hm => by
      dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
    rw [hlL0 _ hpr1 rfl, hlWs0 _ hpr1 rfl, hwb_np, hbr, hrm.2.2.2.2.1, hpr1, hri1, hrd0, hwr0]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte, mc]
  have hpa' : PrefetchActive cid sh1 nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
    rw [hmemEq]
    cases hpa with
    | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hmval.symm.trans hbus.1) (by decide)
    | fetching1 hmst hmval hins hpr hri hrd0 _ hsec hfw haddr _ hnophw =>
      exact stepMemIfEval_mem_wait_f1 cid sh1 nextPc _ q.core.mem mc hmst hmval hins
        hpr hri hrd0 hsec hfw haddr hnophw hc0 (hc1 hsec) hc3 hc5 hc6
    | fetching2 h1 h32 hmst hmval hins hpr hri hrd0 _ hsec haddr hbuf _ =>
      exact stepMemIfEval_mem_wait_f2 cid sh1 nextPc _ q.core.mem mc h1 h32 hmst hmval
        hins hpr hri hrd0 hsec haddr hbuf hc0 hc3 hc5 hc6
  exact ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
    by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hlb'.trans hbr,
    hsa'.trans hsa, hnpc'.trans hnpc, hrd'.trans hrd, hop1Eq, hall', hdt', hnqr',
    hpa'.1, hpa'.2.1, hpa'.2.2.1, hpa'.2.2.2⟩

/-- One `mem_ready = false` data-read wait cycle in `cpuStateLdmem`. -/
theorem ldmem_data_wait_stutter (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) (k : PicoLoadKind) (rd : Reg)
    (nextPc addr : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdmem)
    (hbr : q.core.exec.latched_branch = 0#1) (hsa : q.core.exec.latched_stalu = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = rd.toBitVec5) (hop1 : q.core.exec.reg_op1 = addr)
    (hlu : q.core.exec.latched_is_lu = BitVec.ofBool (k == .lbu || k == .lhu || k == .lw))
    (hlh : q.core.exec.latched_is_lh = BitVec.ofBool (k == .lh))
    (hlb : q.core.exec.latched_is_lb = BitVec.ofBool (k == .lb))
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid sh1 nextPc))
    (hpcpi : q.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc))
    (hdt : q.core.dec.decoder_trigger = 0#1) (hnqr : FetchNoQuantaRd q.core.dec)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hmins : q.core.mem.mem_instr = 0#1)
    (hmaddr : q.core.mem.mem_addr_hi = addr.extractLsb' 2 30)
    (hmwstrb : q.core.mem.mem_wstrb = 0#4) (hmws : q.core.mem.mem_wordsize = loadWordsize k)
    (hmpr : q.core.mem.mem_do_prefetch = 0#1) (hmri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 1#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hmsec : q.core.mem.mem_la_secondword = 0#1) (hmfw : q.core.mem.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid sh1 nextPc q.core.mem) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q sh1 env false = (q', sh1) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateLdmem ∧
      q'.core.exec.latched_branch = 0#1 ∧ q'.core.exec.latched_stalu = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.latched_rd = rd.toBitVec5 ∧ q'.core.exec.reg_op1 = addr ∧
      q'.core.exec.latched_is_lu = BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) ∧
      q'.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) ∧
      q'.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) ∧
      DecStage2Agrees q'.core.dec (picoLatchedWord cid sh1 nextPc) ∧
      q'.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) ∧
      q'.core.dec.decoder_trigger = 0#1 ∧ FetchNoQuantaRd q'.core.dec ∧
      q'.core.mem.mem_state = 1#2 ∧ q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 0#1 ∧
      q'.core.mem.mem_addr_hi = addr.extractLsb' 2 30 ∧ q'.core.mem.mem_wstrb = 0#4 ∧
      q'.core.mem.mem_wordsize = loadWordsize k ∧
      q'.core.mem.mem_do_prefetch = 0#1 ∧ q'.core.mem.mem_do_rinst = 0#1 ∧
      q'.core.mem.mem_do_rdata = 1#1 ∧ q'.core.mem.mem_do_wdata = 0#1 ∧
      q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.mem_la_firstword_reg = 0#1 ∧
      PhwInvNext cid sh1 nextPc q'.core.mem := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q sh1 env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q sh1 env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_ldmem_proj cid q sh1 env false hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hnpc', hop1', _, _, hsa', hlb',
    hlu', hlh', hlbL', hrd', hdec', hpcpi', hmem'⟩
  have hbw := mem_load_bus_wait cid sh1 nextPc q.core.mem
    (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    addr q.core.exec.reg_op2 (mkPicoCoreIn cid q sh1 env false).mem_rdata (loadWordsize k)
    hmst hmval hmins hmaddr hmwstrb hmpr hmri hmrd hmwr hmsec hmfw hphw
  dsimp only at hbw
  rcases hbw with ⟨hmcDone, hmst', hmval', hmins', hmaddr', hmwstrb', hmws', hmpr', hmri',
    hmrd', hmwr', hmsec', hmfw', hphw'⟩
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }).mem_done = 0#1 := by
    rw [hop1, hbr]; exact hmcDone
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1
  have hcsEq : q'.core.exec.cpu_state = cpuStateLdmem := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hmpr, hmcDone', hcs]; rfl
  have hop1Eq : q'.core.exec.reg_op1 = addr := by
    rw [hop1']; dsimp only [fsmExecMemEval]; rw [hmrd, hop1]; simp
  have hluEq : q'.core.exec.latched_is_lu = BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) := by
    rw [hlu']; dsimp only [fsmExecMemEval]; rw [hmrd, hlu]; simp
  have hlhEq : q'.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) := by
    rw [hlh']; dsimp only [fsmExecMemEval]; rw [hmrd, hlh]; simp
  have hlbLEq : q'.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) := by
    rw [hlbL']; dsimp only [fsmExecMemEval]; rw [hmrd, hlb]; simp
  have hdecAll' : DecAllAgrees q'.core.dec (picoLatchedWord cid sh1 nextPc) := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
      (by simp [hmri]) (Or.inl hdt) hs2).1
  have hpcpiEq : q'.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
    dsimp only [q']; rw [hpcpi']
    exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
      (by simp [hmri]) (Or.inl hdt) hs2).2.trans hpcpi
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hmpr, hmcDone']; simp
  have hnqr' : FetchNoQuantaRd q'.core.dec := by
    have ⟨_, hrs1, hrs2, _⟩ := decStage2_eq_all_fields hs2
    exact ⟨by rw [hdecAll'.2.1, ← hrs1]; exact hnqr.1,
      by rw [hdecAll'.2.2.1, ← hrs2]; exact hnqr.2⟩
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata
      , mem := q.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q.core.mem
          , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
          , reg_op1 := addr, reg_op2 := q.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := BitVec.ofBool false
          , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }
      , next_mem_wordsize := loadWordsize k
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hmcDone']
    have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
        (fsmExecMemEval inp).l_launch = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; simp
    have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
        (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; simp
    rw [hlL0 _ hmrd, hlWs0 _ hmrd, hmws, hop1, hbr, hrm.2.2.2.2.1, hmpr, hmri, hmrd, hmwr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  rw [← hmemEq] at hmst' hmval' hmins' hmaddr' hmwstrb' hmws' hmpr' hmri' hmrd' hmwr' hmsec' hmfw'
  rw [← hmemEq] at hphw'
  exact ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
    by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hlb'.trans hbr,
    hsa'.trans hsa, hnpc'.trans hnpc, hrd'.trans hrd, hop1Eq, hluEq, hlhEq, hlbLEq,
    hdecAll'.toStage2, hpcpiEq, hdt', hnqr', hmst', hmval', hmins', hmaddr', hmwstrb', hmws',
    hmpr', hmri', hmrd', hmwr', hmsec', hmfw', hphw'⟩

/-- One `mem_ready = false` prefetch wait cycle in `cpuStateStmem` (`fetching1`/`fetching2`). -/
theorem stmem_prefetch_wait_stutter (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) (nextPc w v1 sval : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateStmem)
    (hls : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hop1 : q.core.exec.reg_op1 = v1) (hop2 : q.core.exec.reg_op2 = sval)
    (hall : DecAllAgrees q.core.dec w) (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hpa : PrefetchActive cid sh1 nextPc q.core.mem)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q sh1 env false = (q', sh1) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateStmem ∧
      q'.core.exec.latched_store = 0#1 ∧ q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.reg_op1 = v1 ∧ q'.core.exec.reg_op2 = sval ∧
      DecAllAgrees q'.core.dec w ∧ q'.core.dec.decoder_trigger = 0#1 ∧
      FetchNoQuantaRd q'.core.dec ∧
      PrefetchActive cid sh1 nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q sh1 env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q sh1 env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_stmem_proj cid q sh1 env false hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hnpc', hop1', hop2', hls', hlb',
    hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := BitVec.ofBool false
    , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }
  have hmc0 : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 ∧
      (q.core.mem.mem_la_secondword = 0#1 →
        mc.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1)) := by
    cases hpa with
    | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hmval.symm.trans hbus.1) (by decide)
    | fetching1 hmst hmval _ hpr hri hrd0 hwr0 hsec hfw _ hcl hnophw =>
      have hbit1 := bv32_bit1_extract_br nextPc
      have huseF : (nextPc[1] && (q.core.mem.prefetched_high_word != 0#1)) = false := by
        rw [← BitVec.getLsbD_eq_getElem]
        cases hp1 : nextPc.getLsbD 1
        · rfl
        · simp [hnophw hp1]
      dsimp only [mc, memCombEval]; rw [hbit1]
      rcases hcl with hc | hc <;>
        simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, hfw, huseF, bv2_eq_10, bv2_eq_13,
          bv2_ne_10]
    | fetching2 _ _ hmst hmval _ hpr hri hrd0 hwr0 hsec _ _ hcl =>
      dsimp only [mc, memCombEval]
      rcases hcl with hc | hc <;>
        simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc0 with ⟨hc0, hc3, hc4, hc5, hc6, hc1⟩
  have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa.mem_flags
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hbr]; exact hc4
  have hcsEq : q'.core.exec.cpu_state = cpuStateStmem := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hpr1, hcs]; simp
  have hop1Eq : q'.core.exec.reg_op1 = v1 := by
    rw [hop1']; dsimp only [fsmExecMemEval]; rw [hpr1, hmcDone', hop1]; rfl
  have hall' : DecAllAgrees q'.core.dec w := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_idle_preserves_all rfl rfl rfl (by dsimp only; rw [hmcDone']; simp)
      (Or.inl hdt) hall).1
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hpr1, hri1, hmcDone']; simp
  have hnqr' : FetchNoQuantaRd q'.core.dec :=
    ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata
      , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hmcDone']
    have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
        (fsmExecMemEval inp).s_launch = 0#1 := fun inp hp hm => by
      dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
    have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
        (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp hp hm => by
      dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
    rw [hsL0 _ hpr1 rfl, hsWs0 _ hpr1 rfl, hwb_np, hbr, hrm.2.2.2.2.1, hpr1, hri1, hrd0, hwr0]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte, mc]
  have hpa' : PrefetchActive cid sh1 nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
    rw [hmemEq]
    cases hpa with
    | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hmval.symm.trans hbus.1) (by decide)
    | fetching1 hmst hmval hins hpr hri hrd0 _ hsec hfw haddr _ hnophw =>
      exact stepMemIfEval_mem_wait_f1 cid sh1 nextPc _ q.core.mem mc hmst hmval hins
        hpr hri hrd0 hsec hfw haddr hnophw hc0 (hc1 hsec) hc3 hc5 hc6
    | fetching2 h1 h32 hmst hmval hins hpr hri hrd0 _ hsec haddr hbuf _ =>
      exact stepMemIfEval_mem_wait_f2 cid sh1 nextPc _ q.core.mem mc h1 h32 hmst hmval
        hins hpr hri hrd0 hsec haddr hbuf hc0 hc3 hc5 hc6
  exact ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
    by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hls'.trans hls,
    hlb'.trans hbr, hnpc'.trans hnpc, hop1Eq, hop2'.trans hop2, hall', hdt', hnqr',
    hpa'.1, hpa'.2.1, hpa'.2.2.1, hpa'.2.2.2⟩

/-- One `mem_ready = false` data-write wait cycle in `cpuStateStmem` (performs ZERO memory write
to `sh1`). -/
theorem stmem_data_wait_stutter (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) (nextPc addr sval : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateStmem)
    (hls : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hop1 : q.core.exec.reg_op1 = addr) (hop2 : q.core.exec.reg_op2 = sval)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid sh1 nextPc))
    (hpcpi : q.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc))
    (hdt : q.core.dec.decoder_trigger = 0#1) (hnqr : FetchNoQuantaRd q.core.dec)
    (hmst : q.core.mem.mem_state = 2#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hmins : q.core.mem.mem_instr = 0#1)
    (hmpr : q.core.mem.mem_do_prefetch = 0#1) (hmri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 1#1)
    (hmsec : q.core.mem.mem_la_secondword = 0#1) (hmfw : q.core.mem.mem_la_firstword_reg = 0#1)
    (hphw : PhwInvNext cid sh1 nextPc q.core.mem) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q sh1 env false = (q', sh1) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateStmem ∧
      q'.core.exec.latched_store = 0#1 ∧ q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.reg_op1 = addr ∧ q'.core.exec.reg_op2 = sval ∧
      DecStage2Agrees q'.core.dec (picoLatchedWord cid sh1 nextPc) ∧
      q'.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) ∧
      q'.core.dec.decoder_trigger = 0#1 ∧ FetchNoQuantaRd q'.core.dec ∧
      q'.core.mem.mem_state = 2#2 ∧ q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 0#1 ∧
      q'.core.mem.mem_addr_hi = q.core.mem.mem_addr_hi ∧
      q'.core.mem.mem_wdata = q.core.mem.mem_wdata ∧
      q'.core.mem.mem_wstrb = q.core.mem.mem_wstrb ∧
      q'.core.mem.mem_do_prefetch = 0#1 ∧ q'.core.mem.mem_do_rinst = 0#1 ∧
      q'.core.mem.mem_do_rdata = 0#1 ∧ q'.core.mem.mem_do_wdata = 1#1 ∧
      q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.mem_la_firstword_reg = 0#1 ∧
      PhwInvNext cid sh1 nextPc q'.core.mem := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q sh1 env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q sh1 env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_stmem_proj cid q sh1 env false hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hnpc', hop1', hop2', hls', hlb',
    hdec', hpcpi', hmem'⟩
  have hbw := mem_store_bus_wait cid sh1 nextPc q.core.mem
    (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    addr sval (mkPicoCoreIn cid q sh1 env false).mem_rdata q.core.mem.mem_wordsize
    hmst hmval hmins hmpr hmri hmrd hmwr hmsec hmfw hphw
  dsimp only at hbw
  rcases hbw with ⟨hmcDone, hmst', hmval', hmins', hmaddr', hmwdata', hmwstrb', _, hmpr', hmri',
    hmrd', hmwr', hmsec', hmfw', hphw'⟩
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }).mem_done = 0#1 := by
    rw [hop1, hop2, hbr]; exact hmcDone
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q sh1 env false)).1
  have hcsEq : q'.core.exec.cpu_state = cpuStateStmem := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hmpr, hmcDone', hcs]; rfl
  have hop1Eq : q'.core.exec.reg_op1 = addr := by
    rw [hop1']; dsimp only [fsmExecMemEval]; rw [hmwr, hop1]; simp
  have hdecAll' : DecAllAgrees q'.core.dec (picoLatchedWord cid sh1 nextPc) := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
      (by simp [hmri]) (Or.inl hdt) hs2).1
  have hpcpiEq : q'.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
    dsimp only [q']; rw [hpcpi']
    exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
      (by simp [hmri]) (Or.inl hdt) hs2).2.trans hpcpi
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hmpr, hmcDone']; simp
  have hnqr' : FetchNoQuantaRd q'.core.dec := by
    have ⟨_, hrs1, hrs2, _⟩ := decStage2_eq_all_fields hs2
    exact ⟨by rw [hdecAll'.2.1, ← hrs1]; exact hnqr.1,
      by rw [hdecAll'.2.2.1, ← hrs2]; exact hnqr.2⟩
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata
      , mem := q.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q.core.mem
          , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
          , reg_op1 := addr, reg_op2 := sval
          , latched_branch := 0#1, mem_ready := BitVec.ofBool false
          , mem_rdata := (mkPicoCoreIn cid q sh1 env false).mem_rdata }
      , next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 } := by
    dsimp only [q']; rw [hmem', hmcDone']
    have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
        (fsmExecMemEval inp).s_launch = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; simp
    have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
        (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; simp
    rw [hsL0 _ hmwr, hsWs0 _ hmwr, hop1, hop2, hbr, hrm.2.2.2.2.1, hmpr, hmri, hmrd, hmwr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  rw [← hmemEq] at hmst' hmval' hmins' hmaddr' hmwdata' hmwstrb' hmpr' hmri' hmrd' hmwr' hmsec'
  rw [← hmemEq] at hmfw' hphw'
  exact ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
    by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hls'.trans hls,
    hlb'.trans hbr, hnpc'.trans hnpc, hop1Eq, hop2'.trans hop2, hdecAll'.toStage2, hpcpiEq,
    hdt', hnqr', hmst', hmval', hmins', hmaddr', hmwdata', hmwstrb', hmpr', hmri', hmrd', hmwr',
    hmsec', hmfw', hphw'⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
