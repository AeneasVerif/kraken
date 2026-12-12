/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MulRefines

/-!
# M3 Shard 4: Loads & Stores Refinement (`MemRefines`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MemRefines`)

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

private theorem picoRv32EvalStep_ldmem_proj (cid : CoreId) (q : PicoRv32State)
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

private theorem picoRv32EvalStep_stmem_proj (cid : CoreId) (q : PicoRv32State)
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
private theorem mem_load_bus_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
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
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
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
  refine ⟨bv32_extract_align4_hi addr, ⟨Or.inr rfl, hphw1⟩, fun h1 h32 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1 h32
  exact ⟨hph0, rfl, hbuf0⟩

/-- Load data-bus completion (`mem_state: 1 → 0`, `mem_do_rdata = 1`): completes transfer, returns
to idle `mem_state = 0`, and preserves `PhwInvNext` (since `s1Phw` ignores data reads!). -/
private theorem mem_load_bus_finish (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr op2 rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 1#2) (hval : m.mem_valid = 1#1)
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
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hrd, hsec, hlmv,
    bv1_ofBool_f, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_false,
    Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 h32 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1 h32
  exact ⟨hph0, rfl, hbuf0⟩

/-- Store data-bus launch (`mem_state: 0 → 2`, `mem_do_wdata = 1`): latches `mem_addr_hi`,
`mem_wdata = mc.mem_la_wdata`, `mem_wstrb = mc.mem_la_wstrb ≠ 0#4`, preserving `PhwInvNext`. -/
private theorem mem_store_bus_launch (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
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
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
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
  refine ⟨bv32_extract_align4_hi addr, hstrbNz, ⟨Or.inr rfl, hphw1⟩, fun h1 h32 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1 h32
  exact ⟨hph0, rfl, hbuf0⟩

/-- Store data-bus completion (`mem_state: 2 → 0`, `mem_do_wdata = 1`): completes bus write and
returns to idle `mem_state = 0`, preserving `PhwInvNext`. -/
private theorem mem_store_bus_finish (cid : CoreId) (shared : BioSharedState) (nextPc : BitVec 32)
    (m : PicoMemState) (nextPcHi : BitVec 31) (addr val rdata : BitVec 32) (ws : BitVec 2)
    (hst : m.mem_state = 2#2) (hval : m.mem_valid = 1#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 1#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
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
      simp [hc0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, bv2_eq_20, bv2_eq_23, bv2_ne_20]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hsec, hlmv,
    bv1_ofBool_f, bv2_eq_20, bv2_eq_21, bv2_eq_22, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
    Bool.or_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    true_and]
  refine ⟨⟨Or.inr rfl, hphw1⟩, fun h1 h32 => ?_⟩
  obtain ⟨hph0, _, hbuf0⟩ := hphw2 h1 h32
  exact ⟨hph0, rfl, hbuf0⟩

/-! ## 2. Load Refinement (`load_refines_stepCore`) -/

private theorem ldmem_ws_eq_any {dec : PicoDecState} {k : PicoLoadKind} (ws : BitVec 2)
    (hfl : PicoLoadFlags dec k) :
    (if (dec.mem.instr_lb != 0#1) || (dec.mem.instr_lbu != 0#1) then 2#2
     else if (dec.mem.instr_lh != 0#1) || (dec.mem.instr_lhu != 0#1) then 1#2
     else if dec.mem.instr_lw != 0#1 then 0#2 else ws) = loadWordsize k := by
  rcases hfl with ⟨hlb, hlh, hlw, hlbu, hlhu, _⟩
  cases k <;> simp [loadWordsize, hlb, hlh, hlw, hlbu, hlhu, QuartzSimp.bv1_ofBool_ne_zero]

private theorem ldmem_lval_eq {k : PicoLoadKind} (w : BitVec 32) :
    let isLu := BitVec.ofBool (k == .lbu || k == .lhu || k == .lw)
    let isLh := BitVec.ofBool (k == .lh)
    let isLb := BitVec.ofBool (k == .lb)
    let lLo8 := w.extractLsb' 0 8
    let lMid8 : BitVec 8 :=
      if (isLu != 0#1) || (isLh != 0#1) then w.extractLsb' 8 8
      else if isLb != 0#1 then (w.extractLsb' 7 1).signExtend 8 else 0#8
    let lHi16 : BitVec 16 :=
      if isLu != 0#1 then w.extractLsb' 16 16
      else if isLh != 0#1 then (w.extractLsb' 15 1).signExtend 16
      else if isLb != 0#1 then (w.extractLsb' 7 1).signExtend 16 else 0#16
    ((lHi16 ++ ((lMid8 ++ lLo8).cast (by decide) : BitVec 16)).cast (by decide) : BitVec 32) =
      picoLoadExtend k w := by
  have hred : ∀ (k : PicoLoadKind),
      (BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) != 0#1) =
        (match k with | .lbu | .lhu | .lw => true | _ => false) ∧
      (BitVec.ofBool (k == .lh) != 0#1) = (match k with | .lh => true | _ => false) ∧
      (BitVec.ofBool (k == .lb) != 0#1) = (match k with | .lb => true | _ => false) := by
    intro k'; cases k' <;> decide
  obtain ⟨hlu, hlh, hlb⟩ := hred k
  dsimp only [picoLoadExtend]
  rw [hlu, hlh, hlb]
  cases k <;> (
    simp only [Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
    by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [h16, h8]
      · have hsub : i - 8 < 8 := by omega
        have hadd : 8 + (i - 8) = i := by omega
        simp [h16, h8, hsub, hadd]
        try (intro h0; simp [h0])
    · have hsub : i - 16 < 16 := by omega
      have h8 : ¬(i < 8) := by omega
      have hadd : 16 + (i - 16) = i := by omega
      simp [h16, h8, hsub, hadd]
      try (intro h0; simp [h0]))

private theorem load_ldmem3_to_fetchWb (cid : CoreId) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv) (d : DecodedBioInstr)
    (k : PicoLoadKind) (rd rs1 : Reg) (imm64 : Int64)
    (pc32 w : BitVec 32) (evalRegs : RegFile 32)
    (hevenNext : (pc32 + BitVec.ofNat 32 d.size).getLsbD 0 = false)
    (hnpcMask : (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32 = pc32 + BitVec.ofNat 32 d.size)
    (hrdEq : d.rd = (if rd == .x0 then none else some rd))
    (hop : d.instr.op = k.toOp rd rs1 imm64)
    (himm : (picoDecodeAll w).decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoLoadFlags (picoDecodeAll w) k)
    (hnqrNextSh1 : NoQuantaRdAt cid sh1 (pc32 + BitVec.ofNat 32 d.size)) :
    let nextPc := pc32 + BitVec.ofNat 32 d.size
    ∀ (qA : PicoRv32State),
      RegsAndMulInv qA core →
      qA.core.exec.cpu_state = cpuStateLdmem →
      qA.core.exec.latched_branch = 0#1 →
      qA.core.exec.latched_stalu = 0#1 →
      qA.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 →
      qA.core.exec.latched_rd = rd.toBitVec5 →
      qA.core.exec.reg_op1 = evalRegs.get rs1 →
      DecAllAgrees qA.core.dec w →
      FetchNoQuantaRd qA.core.dec →
      PrefetchActive cid sh1 nextPc qA.core.mem →
      (memCombEval
        { resetn := 1#1, mem := qA.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        }).mem_done = 1#1 →
      ∃ qD : PicoRv32State,
        runPicoCore cid qA sh1 env 3 = (qD, sh1) ∧
        RegsAndMulInv qD core ∧
        qD.core.exec.cpu_state = cpuStateFetch ∧
        qD.core.exec.latched_branch = 0#1 ∧
        FetchNoQuantaRd qD.core.dec ∧
        ∃ wbVal?,
          execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, wbVal?, sh1) ∧
          (∀ r, d.rd = some r → wbVal? = some qD.core.exec.reg_out) ∧
          FetchWbState cid sh1 qD rd qD.core.exec.reg_out nextPc := by
  intro nextPc qA hrmA hcsA hbrA hsaA hnpcA hrdA hop1A hallA hnqrA hpaA hmdA
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  have ⟨hprA, hriA, hrdA0, hwrA0⟩ := hpaA.mem_flags
  have hflA : PicoLoadFlags qA.core.dec k := by
    rcases hallA with ⟨_, _, _, _, _, _, _, hmemA, _, _, hclA⟩
    rcases hfl with ⟨f1, f2, f3, f4, f5, f6⟩
    exact ⟨by rw [hmemA]; exact f1, by rw [hmemA]; exact f2, by rw [hmemA]; exact f3,
      by rw [hmemA]; exact f4, by rw [hmemA]; exact f5, by rw [hclA]; exact f6⟩
  have himmA : qA.core.dec.decoded_imm = imm64.toBitVec.setWidth 32 :=
    hallA.2.2.2.1.trans himm
  -- Cycle A→B: prefetch finishes (Stage 1 of `nextPc`), `lLaunch = 1` sets `mem_do_rdata := 1`,
  -- `reg_op1 := addr`
  have ⟨_, _, _, hfrdA, _, _, _, hstA, hregsB, hshWrA⟩ :=
    nonFetchLdRs1_no_stall cid qA sh1 env true (by rw [hcsA]; decide) (by rw [hcsA]; decide) hnqrA
  have hnowrA := hpaA.no_bus_write (q := qA) (inp := mkPicoCoreIn cid qA sh1 env true) true
  have hstepA : stepPicoCore cid qA sh1 env true =
      ((picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrA, hfrdA, popMaskedFifos_zero, hshWrA]
  have hpA := picoRv32EvalStep_ldmem_proj cid qA sh1 env true hcsA
    hrmA.2.2.2.2.2.1 hrmA.2.2.2.2.2.2.1 hrmA.2.2.2.1
  rcases hpA with ⟨hpmB, htrB, hpvB, htcB, htoB, hcsB, hnpcB, hop1B, _, _, hsaB, hlbB,
    hluB, hlhB, hlbLoadB, hrdB, hdecB, _, hmemB⟩
  have hwbA_np :
    (wbCombEval { resetn := 1#1, exec := qA.core.exec, dec := qA.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by dsimp only [wbCombEval]; rw [hbrA, hnpcA]; simp
  have hrdataA : (mkPicoCoreIn cid qA sh1 env true).mem_rdata =
      bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have hpsA := mem_prefetch_step cid sh1 nextPc qA.core.mem qA.core.exec.reg_op1
    qA.core.exec.reg_op2 (loadWordsize k) 0#1 0#1 1#1 0#1 hevenNext hpaA
  dsimp only at hpsA
  cases hpsA with
  | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmdA) (by decide)
  | done hdoneA _ hrlatA hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw =>
    let qB := (picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1
    have hrmB : RegsAndMulInv qB core :=
      ⟨by rw [hregsB]; exact hrmA.1, by rw [hregsB]; exact hrmA.2.1,
        by rw [hregsB]; exact hrmA.2.2.1, hpmB, htrB, hpvB, htcB, htoB⟩
    have hcsBEq : qB.core.exec.cpu_state = cpuStateLdmem := by
      rw [hcsB]; dsimp only [fsmExecMemEval]; rw [hprA, hcsA]; simp
    have hop1BEq : qB.core.exec.reg_op1 = addr := by
      rw [hop1B]; dsimp only [fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hdoneA, hrdA0, hop1A, himmA]; simp [addr]
    have hluBEq : qB.core.exec.latched_is_lu =
      BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) := by
      rw [hluB]; dsimp only [fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hdoneA, hrdA0, hflA.2.2.2.2.2]; simp
    have hlhBEq : qB.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) := by
      rw [hlhB]; dsimp only [fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hdoneA, hrdA0, hflA.2.1]; simp
    have hlbLoadBEq : qB.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) := by
      rw [hlbLoadB]; dsimp only [fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hdoneA, hrdA0, hflA.1]; simp
    have hdecBS1 : DecStage1Agrees qB.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qB]; rw [hdecB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, ← hrlatA]
      exact stepDecodeEval_stage1_agrees _ rfl (by dsimp only; rw [hriA, hdoneA]; rfl)
    have hdtB : qB.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qB]; rw [hdecB]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hprA, hriA, hdoneA]; rfl
    have hdptB : qB.core.dec.decoder_pseudo_trigger = 0#1 := by
      dsimp only [qB]; rw [hdecB]; dsimp only [stepDecodeEval, fsmExecMemEval]; rw [hprA]; simp
    have hnqrB : FetchNoQuantaRd qB.core.dec :=
      dec_raddr_ne_20_of_stage1 hdecBS1 hnqrNextSh1.1 hnqrNextSh1.2
    have hmemBEq : qB.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := qA.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qA.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qB]; rw [hmemB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hrmA.2.2.2.2.1]
      have hlL : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_rdata = 0#1 →
          (fsmExecMemEval inp).l_launch = 1#1 := fun inp hmd hrdI => by
        dsimp only [fsmExecMemEval]; rw [hmd, hrdI]; simp
      have hlWs : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_rdata = 0#1 →
          PicoLoadFlags inp.dec k → (fsmExecMemEval inp).l_ws = loadWordsize k :=
        fun inp hmd hrdI hflI => by
          dsimp only [fsmExecMemEval]; rw [hmd, hrdI]
          simpa only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.or_true,
            Bool.not_false, Bool.and_true,
              ↓reduceIte] using ldmem_ws_eq_any inp.mem.mem_wordsize hflI
      rw [hlL _ hdoneA hrdA0, hlWs _ hdoneA hrdA0 hflA, hdoneA]
      simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]
    have hmBws : qB.core.mem.mem_wordsize = loadWordsize k := by rw [hmemBEq]; rfl
    rw [← hmemBEq] at hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw
    -- Cycle B→C: data-read bus launch (`mem_state: 0 → 1`) + Stage-2 of `nextPc`
    have ⟨_, _, _, hfrdB, _, _, _, hstB, hregsC, hshWrB⟩ :=
      nonFetchLdRs1_no_stall cid qB sh1 env true (by rw [hcsBEq]; decide) (by rw [hcsBEq]; decide)
        hnqrB
    have hnowrB : ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_wstrb != 0#4 && true) =
        false := by dsimp only [picoRv32EvalStep]; simp [hmBval]
    have hstepB : stepPicoCore cid qB sh1 env true =
        ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1, sh1) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrB, hfrdB, popMaskedFifos_zero, hshWrB]
    have hpB := picoRv32EvalStep_ldmem_proj cid qB sh1 env true hcsBEq
      hrmB.2.2.2.2.2.1 hrmB.2.2.2.2.2.2.1 hrmB.2.2.2.1
    rcases hpB with ⟨hpmC, htrC, hpvC, htcC, htoC, hcsC, hnpcC, hop1C, _, _, hsaC, hlbC,
      hluC, hlhC, hlbLoadC, hrdC, hdecC, hpcpiC, hmemC⟩
    have hbl := mem_load_bus_launch cid sh1 nextPc qB.core.mem
      (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
      addr qB.core.exec.reg_op2 (mkPicoCoreIn cid qB sh1 env true).mem_rdata (loadWordsize k)
      hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBphw
    dsimp only at hbl
    rcases hbl with ⟨hmcBDone, hmCst, hmCval, _, hmCaddr, hmCwstrb, hmCws, hmCpr, hmCri,
      hmCrd, hmCwr, hmCsec, hmClmv, hmCphw⟩
    have hbrB : qB.core.exec.latched_branch = 0#1 := hlbB.trans hbrA
    have hmcBDone' : (memCombEval
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := qB.core.exec.reg_op1, reg_op2 := qB.core.exec.reg_op2
        , latched_branch := qB.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }).mem_done = 0#1 := by
      rw [hop1BEq, hbrB, bv1_ofBool_t]; exact hmcBDone
    let qC := (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1
    have hrmC : RegsAndMulInv qC core :=
      ⟨by rw [hregsC]; exact hrmB.1, by rw [hregsC]; exact hrmB.2.1,
        by rw [hregsC]; exact hrmB.2.2.1, hpmC, htrC, hpvC, htcC, htoC⟩
    have hcsCEq : qC.core.exec.cpu_state = cpuStateLdmem := by
      rw [hcsC]; dsimp only [fsmExecMemEval]; rw [hmcBDone', hcsBEq]; simp
    have hop1CEq : qC.core.exec.reg_op1 = addr := by
      rw [hop1C]; dsimp only [fsmExecMemEval]; rw [hmBrd, hop1BEq]; simp
    have hluCEq : qC.core.exec.latched_is_lu =
      BitVec.ofBool (k == .lbu || k == .lhu || k == .lw) := by
      rw [hluC]; dsimp only [fsmExecMemEval]; rw [hmBrd, hluBEq]; simp
    have hlhCEq : qC.core.exec.latched_is_lh = BitVec.ofBool (k == .lh) := by
      rw [hlhC]; dsimp only [fsmExecMemEval]; rw [hmBrd, hlhBEq]; simp
    have hlbLoadCEq : qC.core.exec.latched_is_lb = BitVec.ofBool (k == .lb) := by
      rw [hlbLoadC]; dsimp only [fsmExecMemEval]; rw [hmBrd, hlbLoadBEq]; simp
    have hdecCS2 : DecStage2Agrees qC.core.dec (picoLatchedWord cid sh1 nextPc) ∧
        qC.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qC]; rw [hdecC, hpcpiC]
      exact stepDecodeEval_stage2_agrees _ (picoLatchedWord cid sh1 nextPc) rfl (by simp [hmBri])
        hdtB hdptB hdecBS1 hmBrq
    have hdtC : qC.core.dec.decoder_trigger = 0#1 := by
      dsimp only [qC]; rw [hdecC]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmcBDone', hmBri]; simp
    have hnqrC : FetchNoQuantaRd qC.core.dec := by
      dsimp only [NoQuantaRdAt] at hnqrNextSh1
      rw [picoDecodeAll_eq_direct] at hnqrNextSh1
      exact ⟨by rw [hdecCS2.1.2.1]; exact hnqrNextSh1.1,
        by rw [hdecCS2.1.2.2.1]; exact hnqrNextSh1.2⟩
    have hmemCEq : qC.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata
        , mem := qB.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qB.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := qB.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 1#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qC]; rw [hmemC, hmcBDone']
      have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      rw [hlL0 _ hmBrd, hlWs0 _ hmBrd, hmBws, hop1BEq, hbrB, hrmB.2.2.2.2.1, bv1_ofBool_t,
        hmBpr, hmBri, hmBrd, hmBwr]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← hmemCEq] at hmCst hmCval hmCaddr hmCwstrb hmCws hmCpr hmCri hmCrd hmCwr hmCsec hmClmv
    rw [← hmemCEq] at hmCphw
    -- Cycle C→D: data-read bus finishes (`mem_state: 1 → 0`) + Stage-3 (`DecAllAgrees`) →
    -- `cpuStateFetch`!
    have ⟨_, _, _, hfrdC, _, _, _, hstC, hregsD, hshWrC⟩ :=
      nonFetchLdRs1_no_stall cid qC sh1 env true (by rw [hcsCEq]; decide) (by rw [hcsCEq]; decide)
        hnqrC
    have hnowrC : ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb != 0#4 && true) =
        false := by dsimp only [picoRv32EvalStep]; simp [hmCwstrb]
    have hstepC : stepPicoCore cid qC sh1 env true =
        ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1, sh1) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstC]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrC, hfrdC, popMaskedFifos_zero, hshWrC]
    have hpC := picoRv32EvalStep_ldmem_proj cid qC sh1 env true hcsCEq
      hrmC.2.2.2.2.2.1 hrmC.2.2.2.2.2.2.1 hrmC.2.2.2.1
    rcases hpC with ⟨hpmD, htrD, hpvD, htcD, htoD, hcsD, hnpcD, _, hroutD, hlsD, hsaD, hlbD,
      _, _, _, hrdD, hdecD, hpcpiD, hmemD⟩
    have hbf := mem_load_bus_finish cid sh1 nextPc qC.core.mem
      (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      addr qC.core.exec.reg_op2 (mkPicoCoreIn cid qC sh1 env true).mem_rdata (loadWordsize k)
      hmCst hmCval hmCpr hmCri hmCrd hmCwr hmCsec hmClmv hmCphw
    dsimp only at hbf
    rcases hbf with ⟨hmcCDone, hmDst, hmDval, hmDpr, hmDri, hmDrd, hmDwr, hmDsec, hmDlmv, hmDphw⟩
    have hbrC : qC.core.exec.latched_branch = 0#1 := hlbC.trans hbrB
    have hmcCDone' : (memCombEval
        { resetn := 1#1, mem := qC.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
        , reg_op1 := qC.core.exec.reg_op1, reg_op2 := qC.core.exec.reg_op2
        , latched_branch := qC.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }).mem_done = 1#1 := by
      rw [hop1CEq, hbrC, bv1_ofBool_t]; exact hmcCDone
    let qD := (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1
    have hrmD : RegsAndMulInv qD core :=
      ⟨by rw [hregsD]; exact hrmC.1, by rw [hregsD]; exact hrmC.2.1,
        by rw [hregsD]; exact hrmC.2.2.1, hpmD, htrD, hpvD, htcD, htoD⟩
    have hcsDEq : qD.core.exec.cpu_state = cpuStateFetch := by
      rw [hcsD]; dsimp only [fsmExecMemEval]; rw [hmCpr, hmcCDone']; rfl
    have hbrD : qD.core.exec.latched_branch = 0#1 := hlbD.trans hbrC
    have hsaD' : qD.core.exec.latched_stalu = 0#1 := hsaD.trans (hsaC.trans (hsaB.trans hsaA))
    have hdecDAll' : DecAllAgrees qD.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]; rw [hdecD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).1
    have hpcpiDEq : qD.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]; rw [hpcpiD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).2.trans hdecCS2.2
    have hdtD : qD.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qD]; rw [hdecD]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr, hmcCDone']; rfl
    have hdptD : qD.core.dec.decoder_pseudo_trigger = 1#1 := by
      dsimp only [qD]; rw [hdecD]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr, hmcCDone']; rfl
    have hnqrD : FetchNoQuantaRd qD.core.dec :=
      ⟨by rw [hdecDAll'.2.1]; exact hnqrNextSh1.1, by rw [hdecDAll'.2.2.1]; exact hnqrNextSh1.2⟩
    have hmemDEq : qD.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata
        , mem := qC.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qC.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := qC.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
        , next_mem_wordsize := loadWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qD]; rw [hmemD, hmcCDone']
      have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_rdata = 1#1 →
          (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      rw [hlL0 _ hmCrd, hlWs0 _ hmCrd, hmCws, hop1CEq, hbrC, hrmC.2.2.2.2.1, bv1_ofBool_t]
      simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true,
        ↓reduceIte]
    rw [← hmemDEq] at hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hmDphw
    let mcInC : MemCombIn :=
      { resetn := 1#1, mem := qC.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      , reg_op1 := qC.core.exec.reg_op1, reg_op2 := qC.core.exec.reg_op2
      , latched_branch := qC.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
    have hroutDEq : qD.core.exec.reg_out = picoLoadExtend k (memCombEval mcInC).mem_rdata_word := by
      rw [hroutD]; dsimp only [fsmExecMemEval]
      rw [hluCEq, hlhCEq, hlbLoadCEq]
      exact ldmem_lval_eq _
    have hrdataC_eq : mcInC.mem_rdata = bioReadWord32 cid sh1 mcInC.reg_op1 := by
      dsimp only [mcInC, mkPicoCoreIn]
      rw [hmCaddr, bioReadWord32_of_extract, hop1CEq]
    have ⟨wbVal?, hdpLoad, hwbValEq⟩ := datapath_load cid sh1 evalRegs pc32 d.size mcInC
      hop hop1CEq hmCws hrdataC_eq
    have hrun3 : runPicoCore cid qA sh1 env 3 = (qD, sh1) := by
      change runPicoCore cid qA sh1 env (1 + (1 + 1)) = (qD, sh1)
      rw [runPicoCore_add, runPicoCore_one, hstepA]; dsimp only
      rw [runPicoCore_add, runPicoCore_one, hstepB]; exact hstepC
    refine ⟨qD, hrun3, hrmD, hcsDEq, hbrD, hnqrD, wbVal?, ?_, ?_, ?_⟩
    · dsimp only [execBioDatapath]; rw [hrdEq, hdpLoad, hnpcMask]
    · intro r hr; rw [hroutDEq]; exact hwbValEq r (by rw [← hrdEq]; exact hr)
    · exact .normal hlsD hbrD (hrdD.trans (hrdC.trans (hrdB.trans hrdA)))
        (by rw [hsaD']; rfl) (hnpcD.trans (hnpcC.trans (hnpcB.trans hnpcA))) hevenNext
        (.prefetchedStage2 hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hdtD hdptD
          hdecDAll' hpcpiDEq hmDphw)

/-- Single-instruction refinement for all 5 load instructions (`LB`, `LH`, `LW`, `LBU`, `LHU`,
plus compressed `C.LW`/`C.LWSP`, both aligned and misaligned E6) from `CleanBoundary.readyLdRs1`
(unblocked read phase). -/
theorem load_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : PicoLoadKind} {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (_hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared env d = none)
    (hop : d.instr.op = k.toOp rd rs1 imm64)
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 1#1)
    (hfl : PicoLoadFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k' ≥ 1, ∃ q', runPicoCore cid q shared env k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even heven0 hbd
  have hnpcMask : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd; rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hrdEq : d.rd = (if rd == .x0 then none else some rd) := by
    dsimp only [bioDecode] at hdec
    cases h32 : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) <;> rw [h32] at hdec
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdec
      cases hd : decode16 .RV32 (bioFetchHalf cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec; cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; dsimp only at hop ⊢; rw [hop]; cases k <;> rfl
    · simp only [↓reduceIte] at hdec
      cases hd : decode32 .RV32 (bioFetchWord32 cid shared pc32) with
      | none => rw [hd] at hdec; cases hdec
      | some ins =>
        rw [hd] at hdec; cases hs : isBioSupportedOp ins.op <;> simp [hs] at hdec
        subst hdec; dsimp only at hop ⊢; rw [hop]; cases k <;> rfl
  have hvol : hasSideEffectOrVolatileRead d = true := by
    dsimp only [hasSideEffectOrVolatileRead]
    have hlo : isLoadOp d.instr.op = true := by rw [hop]; cases k <;> rfl
    rw [hlo]; simp
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have ⟨hd_rd, _, _, _, hd_fl, hd_lui, hd_ld, _, _, _, _, hd_trap⟩ := decStage2_eq_all_fields hs2
  have htrap0q : instrTrapEval q.core.dec = 0#1 := hd_trap.trans htrap0
  have hjalr0q : q.core.dec.flow.instr_jalr = 0#1 := by rw [hd_fl]; exact hjalr0
  have hlui0q : q.core.dec.cls.is_lui_auipc_jal = 0#1 := hd_lui.trans hlui0
  have hld1q : q.core.dec.cls.is_lb_lh_lw_lbu_lhu = 1#1 := hd_ld.trans hld1
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by rw [hpr, hjalr0q]; rfl
  -- Cycle 1: `ld_rs1` → `ldmem` launching prefetch of `nextPc`
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, _, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, _, hnpc1, hop1_1, _,
    _, hlb1, hrd1, _, hsa1, _, _, _, hdec1, _, hmem1⟩
  have hwb1_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc']; simp
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  dsimp only at hlaunch
  rcases hlaunch with ⟨hmc1Done, _, hpa1Raw, _, _⟩
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hrm1 : RegsAndMulInv q1 core := by
    refine ⟨by rw [hregs1]; exact hrm.1, by rw [hregs1]; exact hrm.2.1,
      by rw [hregs1]; exact hrm.2.2.1, hpm1, htr1, ?_, htc1, hto1⟩
    rw [hpv1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q]; exact hrm.2.2.2.2.2.1
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateLdmem := by
    rw [hcs1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hlui0q, hld1q]; rfl
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hlui0q, hr1Val, hr1Eq]; rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]; rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q1]; rw [hdec1]; dsimp only [stepDecodeEval]; simp [hri]
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hmeqSh1 : InstrMemEqAt cid shared sh1 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      nextPc
  have hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeqSh1]; exact hnqrNext
  have hpa1 : PrefetchActive cid sh1 nextPc q1.core.mem := by
    have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 → inp.dec.cls.is_lui_auipc_jal = 0#1 →
        inp.dec.cls.is_lb_lh_lw_lbu_lhu = 1#1 → (fsmLdRs1Eval inp).do_rinst = 1#1 :=
      fun inp ht hl hld => by dsimp only [fsmLdRs1Eval]; rw [ht, hl, hld]; rfl
    have hmc1' : (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
      rw [hwb1_np, hbr, bv1_ofBool_t]; exact hmc1Done
    dsimp only [q1]; rw [hmem1, hmc1', hdoR _ htrap0q hlui0q hld1q, hwb1_np, hbr, hrm.2.2.2.2.1,
      bv1_ofBool_t]
    simp only [hpr1, hmrd, hmwr, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact prefetchActive_of_mem hmeqSh1 (hpa1Raw rfl)
  -- Helper: from `ldmem` at the prefetch-done cycle (`mc.mem_done = 1`), run 3 cycles to
  -- `FetchWbState`!
  have hldmem3 := load_ldmem3_to_fetchWb cid core sh1 env d k rd rs1 imm64 pc32 w evalRegs
    hevenNext hnpcMask hrdEq hop himm hfl hnqrNextSh1
  -- Dispatch prefetch of `nextPc` from `q1` (1 cycle if aligned/RVC, 2 cycles if unaligned 32-bit)
  have hps1 := mem_prefetch_step cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa1
  dsimp only at hps1
  have hfinish : ∃ kPre ≥ 1, ∃ qD : PicoRv32State,
      runPicoCore cid q shared env kPre = (qD, sh1) ∧
      RegsAndMulInv qD core ∧
      qD.core.exec.cpu_state = cpuStateFetch ∧
      qD.core.exec.latched_branch = 0#1 ∧
      FetchNoQuantaRd qD.core.dec ∧
      ∃ wbVal?,
        execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, wbVal?, sh1) ∧
        (∀ r, d.rd = some r → wbVal? = some qD.core.exec.reg_out) ∧
        FetchWbState cid sh1 qD rd qD.core.exec.reg_out nextPc := by
    cases hps1 with
    | done hmd1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨qD, hrun3, hrmD, hcsD, hbrD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩ :=
        hldmem3 q1 hrm1 hcs1Eq (hlb1.trans hbr) (hsa1.trans hsa) (hnpc1.trans hnpc')
          (hrd1.trans (hrd.trans (hd_rd.trans hrdDec))) hop1Eq hdec1All hnqr1 hpa1 hmd1
      refine ⟨4, by decide, qD, ?_, hrmD, hcsD, hbrD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
      change runPicoCore cid q shared env (1 + 3) = (qD, sh1)
      rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun3
    | needSecond hmd0 _ hpa2 =>
      -- Extra 1 wait cycle in `ldmem` while prefetch moves to `fetching2`
      have ⟨_, _, _, hfrd1, _, _, _, hst1, hregs2, hshWr1⟩ :=
        nonFetchLdRs1_no_stall cid q1 sh1 env true (by rw [hcs1Eq]; decide) (by rw [hcs1Eq]; decide)
          hnqr1
      have hnowr1 := hpa1.no_bus_write (q := q1) (inp := mkPicoCoreIn cid q1 sh1 env true) true
      have hstep2 : stepPicoCore cid q1 sh1 env true =
          ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
        rw [stepPicoCore_eq_eval]; dsimp only; rw [hst1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr1, hfrd1, popMaskedFifos_zero,
          hshWr1]
      have hp2 := picoRv32EvalStep_ldmem_proj cid q1 sh1 env true hcs1Eq
        hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
      rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hnpc2, hop1_2, _, _, hsa2, hlb2,
        _, _, _, hrd2, hdec2, _, hmem2⟩
      have hwb2_np :
        (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
            dsimp only [wbCombEval]; rw [hlb1.trans hbr, hnpc1.trans hnpc']; simp
      have hrdata2 : (mkPicoCoreIn cid q1 sh1 env true).mem_rdata =
          bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
      have ⟨hpr1', hri1', hrd1', hwr1'⟩ := hpa1.mem_flags
      have hbr1Eq : q1.core.exec.latched_branch = 0#1 := hlb1.trans hbr
      have hmd0' : (memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
          , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }).mem_done = 0#1 := by
        rw [hwb2_np, hbr1Eq, bv1_ofBool_t, hrdata2]; exact hmd0
      let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1
      have hrm2 : RegsAndMulInv q2 core :=
        ⟨by rw [hregs2]; exact hrm1.1, by rw [hregs2]; exact hrm1.2.1,
          by rw [hregs2]; exact hrm1.2.2.1, hpm2, htr2, hpv2, htc2, hto2⟩
      have hcs2Eq : q2.core.exec.cpu_state = cpuStateLdmem := by
        rw [hcs2]; dsimp only [fsmExecMemEval]; rw [hpr1', hcs1Eq]; simp
      have hop1_2Eq : q2.core.exec.reg_op1 = evalRegs.get rs1 := by
        rw [hop1_2]; dsimp only [fsmExecMemEval]; rw [hpr1', hmd0', hop1Eq]; rfl
      have hall2 : DecAllAgrees q2.core.dec w := by
        dsimp only [q2]; rw [hdec2]
        exact (stepDecodeEval_idle_preserves_all rfl rfl rfl (by dsimp only; rw [hmd0']; simp)
          (Or.inl hdt1) hdec1All).1
      have hnqr2 : FetchNoQuantaRd q2.core.dec :=
        fetchNoQuantaRd_of_stage2 hall2.toStage2 hdec href
      have hpa2Pair : PrefetchActive cid sh1 nextPc q2.core.mem ∧
          q2.core.mem.mem_la_secondword = 1#1 := by
        have hmeq : q2.core.mem = stepMemIfEval
            { resetn := 1#1, trap := 0#1, mem_ready := 1#1
            , mem_rdata := bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
            , mem := q1.core.mem
            , mc := memCombEval
                { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                  bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
            , next_mem_wordsize := q1.core.mem.mem_wordsize
            , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q2]; rw [hmem2, hmd0']
          have hlL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
              (fsmExecMemEval inp).l_launch = 0#1 := fun inp hp hm => by
            dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
          have hlWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
              (fsmExecMemEval inp).l_ws = inp.mem.mem_wordsize := fun inp hp hm => by
            dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
          rw [hlL0 _ hpr1' rfl, hlWs0 _ hpr1' rfl, hwb2_np, hbr1Eq, hrm1.2.2.2.2.1,
            bv1_ofBool_t, hrdata2, hpr1', hri1', hrd1', hwr1']
          simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        rw [hmeq]; exact hpa2 rfl rfl rfl rfl
      have hmd2 : (memCombEval
          { resetn := 1#1, mem := q2.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := q2.core.exec.reg_op1, reg_op2 := q2.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := bioReadWord32 cid sh1 ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          }).mem_done = 1#1 := by
        cases hpa2' : hpa2Pair.1 with
        | phwPending _ _ _ _ _ _ _ _ hsec0 _ _ _ _ _ =>
          exact absurd (hsec0.symm.trans hpa2Pair.2) (by decide)
        | fetching1 _ _ _ _ _ _ _ hsec0 _ _ _ _ =>
          exact absurd (hsec0.symm.trans hpa2Pair.2) (by decide)
        | fetching2 _ _ hstf hvalf _ hprf hrif hrdf hwrf hsecf _ _ hclf =>
          dsimp only [memCombEval]
          rcases hclf with hc0 | hc0 <;> simp [hc0, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf]
      have ⟨qD, hrun3, hrmD, hcsD, hbrD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩ :=
        hldmem3 q2 hrm2 hcs2Eq (hlb2.trans hbr1Eq) (hsa2.trans (hsa1.trans hsa))
          (hnpc2.trans (hnpc1.trans hnpc'))
          (hrd2.trans (hrd1.trans (hrd.trans (hd_rd.trans hrdDec)))) hop1_2Eq hall2 hnqr2
          hpa2Pair.1 hmd2
      refine ⟨5, by decide, qD, ?_, hrmD, hcsD, hbrD, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
      change runPicoCore cid q shared env (1 + (1 + 3)) = (qD, sh1)
      rw [runPicoCore_add, runPicoCore_one, hstep1]; dsimp only
      rw [runPicoCore_add, runPicoCore_one, hstep2]; exact hrun3
  rcases hfinish with ⟨kPre, hkPre, qD, hrunD, hrmD, hcsD, _, hnqrD, wbVal?, hdpL, hwbEq, hwbD⟩
  have hrdMatch : (d.rd = none ∧ rd = .x0) ∨
    (d.rd = some rd ∧ wbVal? = some qD.core.exec.reg_out) := by
    by_cases hrd0 : rd = .x0
    · subst hrd0; exact Or.inl ⟨hrdEq, rfl⟩
    · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
      have hne : d.rd = some rd := by rw [hrdEq, hbeq]; rfl
      exact Or.inr ⟨hne, hwbEq rd hne⟩
  exact writeback_dispatch cid q qD core shared sh1 env hkPre htrap hpwb hdec href hcrb rfl
    hrunD hrmD hcsD hnqrD hwbD hdpL hrdMatch (fun _ => rfl) hnqrNext
    (fun _ hpure => absurd (hvol.symm.trans hpure) (by decide))

/-! ## 3. Store Refinement (`store_refines_stepCore`) -/

private theorem stmem_ws_eq_any {dec : PicoDecState} {k : PicoStoreKind} (ws : BitVec 2)
    (hfl : PicoStoreFlags dec k) :
    (if dec.mem.instr_sb != 0#1 then 2#2
     else if dec.mem.instr_sh != 0#1 then 1#2
     else if dec.mem.instr_sw != 0#1 then 0#2 else ws) = storeWordsize k := by
  rcases hfl with ⟨hsb, hsh, hsw⟩
  cases k <;> simp [storeWordsize, hsb, hsh, hsw, QuartzSimp.bv1_ofBool_ne_zero]

private def bioStoreWrite (k : PicoStoreKind) (cid : CoreId) (sh1 : BioSharedState)
    (addr sval : BitVec 32) : BioSharedState :=
  match k with
  | .sb => bioWriteByte cid sh1 addr (sval.setWidth 8)
  | .sh => bioWriteHalf cid sh1 addr (sval.setWidth 16)
  | .sw => bioWriteWord32 cid sh1 addr sval

private theorem store_stmem3_to_fetchWait (cid : CoreId) (core : BioCoreState)
    (sh1 : BioSharedState) (env : BioCoreEnv)
    (k : PicoStoreKind) (rs1 : Reg) (imm64 : Int64)
    (nextPc w sval : BitVec 32) (evalRegs : RegFile 32)
    (hevenNext : nextPc.getLsbD 0 = false)
    (hnpcMask : nextPc &&& ~~~1#32 = nextPc)
    (himm : (picoDecodeAll w).decoded_imm = imm64.toBitVec.setWidth 32)
    (hfl : PicoStoreFlags (picoDecodeAll w) k)
    (hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc)
    (hmeq12In : InstrMemEqAt cid sh1
      (bioStoreWrite k cid sh1 (evalRegs.get rs1 + imm64.toBitVec.setWidth 32) sval) nextPc) :
    ∀ (qA : PicoRv32State),
      RegsAndMulInv qA core →
      qA.core.exec.cpu_state = cpuStateStmem →
      qA.core.exec.latched_store = 0#1 →
      qA.core.exec.latched_branch = 0#1 →
      qA.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 →
      qA.core.exec.reg_op1 = evalRegs.get rs1 →
      qA.core.exec.reg_op2 = sval →
      DecAllAgrees qA.core.dec w →
      FetchNoQuantaRd qA.core.dec →
      PrefetchActive cid sh1 nextPc qA.core.mem →
      (memCombEval
        { resetn := 1#1, mem := qA.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        }).mem_done = 1#1 →
      ∃ qD : PicoRv32State,
        runPicoCore cid qA sh1 env 3 =
          (qD, bioStoreWrite k cid sh1 (evalRegs.get rs1 + imm64.toBitVec.setWidth 32) sval) ∧
        CleanBoundary cid qD { core with pc := nextPc }
          (bioStoreWrite k cid sh1 (evalRegs.get rs1 + imm64.toBitVec.setWidth 32) sval) := by
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  let sh2 := bioStoreWrite k cid sh1 addr sval
  intro qA hrmA hcsA hlsA hbrA hnpcA hop1A hop2A hallA hnqrA hpaA hmdA
  have ⟨hprA, hriA, hrdA0, hwrA0⟩ := hpaA.mem_flags
  have hflA : PicoStoreFlags qA.core.dec k := by
    rcases hallA with ⟨_, _, _, _, _, _, _, hmemA, _, _, _⟩
    rcases hfl with ⟨f1, f2, f3⟩
    exact ⟨by rw [hmemA]; exact f1, by rw [hmemA]; exact f2, by rw [hmemA]; exact f3⟩
  have himmA : qA.core.dec.decoded_imm = imm64.toBitVec.setWidth 32 :=
    hallA.2.2.2.1.trans himm
  -- Cycle A→B: prefetch finishes (Stage 1 of `nextPc`), `sLaunch = 1` sets `mem_do_wdata := 1`,
  -- `reg_op1 := addr`
  have ⟨_, _, _, hfrdA, _, _, _, hstA, hregsB, hshWrA⟩ :=
    nonFetchLdRs1_no_stall cid qA sh1 env true (by rw [hcsA]; decide) (by rw [hcsA]; decide) hnqrA
  have hnowrA := hpaA.no_bus_write (q := qA) (inp := mkPicoCoreIn cid qA sh1 env true) true
  have hstepA : stepPicoCore cid qA sh1 env true =
      ((picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrA, hfrdA, popMaskedFifos_zero, hshWrA]
  have hpA := picoRv32EvalStep_stmem_proj cid qA sh1 env true hcsA
    hrmA.2.2.2.2.2.1 hrmA.2.2.2.2.2.2.1 hrmA.2.2.2.1
  rcases hpA with ⟨hpmB, htrB, hpvB, htcB, htoB, hcsB, hnpcB, hop1B, hop2B, hlsB, hlbB,
    hdecB, _, hmemB⟩
  have hwbA_np :
    (wbCombEval { resetn := 1#1, exec := qA.core.exec, dec := qA.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by dsimp only [wbCombEval]; rw [hbrA, hnpcA]; simp
  have hrdataA : (mkPicoCoreIn cid qA sh1 env true).mem_rdata =
      bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have hpsA := mem_prefetch_step cid sh1 nextPc qA.core.mem qA.core.exec.reg_op1
    qA.core.exec.reg_op2 (storeWordsize k) 0#1 0#1 0#1 1#1 hevenNext hpaA
  dsimp only at hpsA
  cases hpsA with
  | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmdA) (by decide)
  | done hdoneA _ hrlatA hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw =>
    let qB := (picoRv32EvalStep qA (mkPicoCoreIn cid qA sh1 env true)).1
    have hrmB : RegsAndMulInv qB core :=
      ⟨by rw [hregsB]; exact hrmA.1, by rw [hregsB]; exact hrmA.2.1,
        by rw [hregsB]; exact hrmA.2.2.1, hpmB, htrB, hpvB, htcB, htoB⟩
    have hcsBEq : qB.core.exec.cpu_state = cpuStateStmem := by
      rw [hcsB]; dsimp only [fsmExecMemEval]; rw [hprA, hcsA]; simp
    have hop1BEq : qB.core.exec.reg_op1 = addr := by
      rw [hop1B]; dsimp only [fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hdoneA, hwrA0, hop1A, himmA]; simp [addr]
    have hop2BEq : qB.core.exec.reg_op2 = sval := hop2B.trans hop2A
    have hdecBS1 : DecStage1Agrees qB.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qB]; rw [hdecB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, ← hrlatA]
      exact stepDecodeEval_stage1_agrees _ rfl (by dsimp only; rw [hriA, hdoneA]; rfl)
    have hdtB : qB.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qB]; rw [hdecB]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hprA, hriA, hdoneA]; rfl
    have hdptB : qB.core.dec.decoder_pseudo_trigger = 0#1 := by
      dsimp only [qB]; rw [hdecB]; dsimp only [stepDecodeEval, fsmExecMemEval]; rw [hprA]; simp
    have hnqrB : FetchNoQuantaRd qB.core.dec :=
      dec_raddr_ne_20_of_stage1 hdecBS1 hnqrNextSh1.1 hnqrNextSh1.2
    have hmemBEq : qB.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := qA.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qA.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := qA.core.exec.reg_op1, reg_op2 := qA.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid sh1 ((qA.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
        , next_mem_wordsize := storeWordsize k
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 } := by
      dsimp only [qB]; rw [hmemB, hwbA_np, hbrA, bv1_ofBool_t, hrdataA, hrmA.2.2.2.2.1]
      have hsL : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_wdata = 0#1 →
          (fsmExecMemEval inp).s_launch = 1#1 := fun inp hmd hwrI => by
        dsimp only [fsmExecMemEval]; rw [hmd, hwrI]; simp
      have hsWs : ∀ inp : StepFsmIn, inp.mem_done = 1#1 → inp.mem.mem_do_wdata = 0#1 →
          PicoStoreFlags inp.dec k → (fsmExecMemEval inp).s_ws = storeWordsize k :=
        fun inp hmd hwrI hflI => by
          dsimp only [fsmExecMemEval]; rw [hmd, hwrI]
          simpa only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.or_true,
            Bool.not_false, Bool.and_true,
              ↓reduceIte] using stmem_ws_eq_any inp.mem.mem_wordsize hflI
      rw [hsL _ hdoneA hwrA0, hsWs _ hdoneA hwrA0 hflA, hdoneA]
      simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]
    have hmBws : qB.core.mem.mem_wordsize = storeWordsize k := by rw [hmemBEq]; rfl
    rw [← hmemBEq] at hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBrq hmBphw
    -- Cycle B→C: data-write bus launch (`mem_state: 0 → 2`) + Stage-2 of `nextPc`
    have ⟨_, _, _, hfrdB, _, _, _, hstB, hregsC, hshWrB⟩ :=
      nonFetchLdRs1_no_stall cid qB sh1 env true (by rw [hcsBEq]; decide) (by rw [hcsBEq]; decide)
        hnqrB
    have hnowrB : ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).2.mem_wstrb != 0#4 && true) =
        false := by dsimp only [picoRv32EvalStep]; simp [hmBval]
    have hstepB : stepPicoCore cid qB sh1 env true =
        ((picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1, sh1) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowrB, hfrdB, popMaskedFifos_zero, hshWrB]
    have hpB := picoRv32EvalStep_stmem_proj cid qB sh1 env true hcsBEq
      hrmB.2.2.2.2.2.1 hrmB.2.2.2.2.2.2.1 hrmB.2.2.2.1
    rcases hpB with ⟨hpmC, htrC, hpvC, htcC, htoC, hcsC, hnpcC, hop1C, hop2C, hlsC, hlbC,
      hdecC, hpcpiC, hmemC⟩
    have hbs := mem_store_bus_launch cid sh1 nextPc qB.core.mem
      (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
      addr sval (mkPicoCoreIn cid qB sh1 env true).mem_rdata k
      hmBst hmBval hmBpr hmBri hmBrd hmBwr hmBsec hmBlmv hmBws hmBphw
    dsimp only at hbs
    rcases hbs with ⟨hmcBDone, hmCst, hmCval, hmCins, hmCaddr, hmCwdata, hmCwstrb, hmCwstrbNz,
      hmCpr, hmCri, hmCrd, hmCwr, hmCsec, hmClmv, hmCphw⟩
    have hbrB : qB.core.exec.latched_branch = 0#1 := hlbB.trans hbrA
    have hmcBDone' : (memCombEval
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := qB.core.exec.reg_op1, reg_op2 := qB.core.exec.reg_op2
        , latched_branch := qB.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }).mem_done = 0#1 := by
      rw [hop1BEq, hop2BEq, hbrB, bv1_ofBool_t]; exact hmcBDone
    let qC := (picoRv32EvalStep qB (mkPicoCoreIn cid qB sh1 env true)).1
    have hrmC : RegsAndMulInv qC core :=
      ⟨by rw [hregsC]; exact hrmB.1, by rw [hregsC]; exact hrmB.2.1,
        by rw [hregsC]; exact hrmB.2.2.1, hpmC, htrC, hpvC, htcC, htoC⟩
    have hcsCEq : qC.core.exec.cpu_state = cpuStateStmem := by
      rw [hcsC]; dsimp only [fsmExecMemEval]; rw [hmcBDone', hcsBEq]; simp
    have hop1CEq : qC.core.exec.reg_op1 = addr := by
      rw [hop1C]; dsimp only [fsmExecMemEval]; rw [hmBwr, hop1BEq]; simp
    have hop2CEq : qC.core.exec.reg_op2 = sval := hop2C.trans hop2BEq
    have hdecCS2 : DecStage2Agrees qC.core.dec (picoLatchedWord cid sh1 nextPc) ∧
        qC.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qC]; rw [hdecC, hpcpiC]
      exact stepDecodeEval_stage2_agrees _ (picoLatchedWord cid sh1 nextPc) rfl (by simp [hmBri])
        hdtB hdptB hdecBS1 hmBrq
    have hdtC : qC.core.dec.decoder_trigger = 0#1 := by
      dsimp only [qC]; rw [hdecC]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmcBDone', hmBri]; simp
    have hnqrC : FetchNoQuantaRd qC.core.dec := by
      dsimp only [NoQuantaRdAt] at hnqrNextSh1
      rw [picoDecodeAll_eq_direct] at hnqrNextSh1
      exact ⟨by rw [hdecCS2.1.2.1]; exact hnqrNextSh1.1,
        by rw [hdecCS2.1.2.2.1]; exact hnqrNextSh1.2⟩
    have hmemCEq : qC.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata
        , mem := qB.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qB.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := sval
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
        , next_mem_wordsize := qB.core.mem.mem_wordsize
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 1#1 } := by
      dsimp only [qC]; rw [hmemC, hmcBDone']
      have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      rw [hsL0 _ hmBwr, hsWs0 _ hmBwr, hop1BEq, hop2BEq, hbrB, hrmB.2.2.2.2.1, bv1_ofBool_t,
        hmBpr, hmBri, hmBrd, hmBwr]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← hmemCEq] at hmCst hmCval hmCins hmCaddr hmCwdata hmCwstrb hmCwstrbNz hmCpr hmCri
    rw [← hmemCEq] at hmCrd hmCwr hmCsec hmClmv hmCphw
    -- Cycle C→D: bus write commits `bioWriteMasked` = `sh2`, `mem_state: 2 → 0`, Stage-3 →
    -- `fetchWait`!
    have ⟨_, _, _, hfrdC, _, _, _, hstC, hregsD, _⟩ :=
      nonFetchLdRs1_no_stall cid qC sh1 env true (by rw [hcsCEq]; decide) (by rw [hcsCEq]; decide)
        hnqrC
    have hshWrC2 : applyHwWriteOutputsFromCore sh2
        (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2 = sh2 := by
      let inpC := mkPicoCoreIn cid qC sh1 env true
      let wbC := wbCombEval { resetn := inpC.resetn, exec := qC.core.exec, dec := qC.core.dec }
      have hwenC : wbC.cpuregs_wen = 0#1 := by
        dsimp only [wbC, wbCombEval]; rw [hcsCEq]; simp [cpuStateStmem, cpuStateFetch]
      let regsInC : PicoRegsBioIn :=
        { reset_n := inpC.resetn, wen := wbC.cpuregs_wen, ren1 := wbC.cpuregs_ren1
        , ren2 := wbC.cpuregs_ren2, waddr := wbC.cpuregs_waddr, raddr1 := wbC.cpuregs_raddr1
        , raddr2 := wbC.cpuregs_raddr2, wdata := wbC.cpuregs_wdata
        , regfifo_rdata_0 := inpC.regfifo_rdata_0, regfifo_rdata_1 := inpC.regfifo_rdata_1
        , regfifo_rdata_2 := inpC.regfifo_rdata_2, regfifo_rdata_3 := inpC.regfifo_rdata_3
        , gpio_pins := inpC.gpio_pins, aggregated_events := inpC.aggregated_events
        , core_id := inpC.core_id, clk_count := inpC.clk_count }
      rw [applyHwWriteOutputsFromCore_eq_regsOut]
      exact applyHwWriteOutputs_wen_zero sh2 qC.cpuregs regsInC hwenC
    have hbusWrEq : bioWriteMasked cid sh1
        ((qC.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        qC.core.mem.mem_wdata qC.core.mem.mem_wstrb = sh2 := by
      let mcInB : MemCombIn :=
        { resetn := 1#1, mem := qB.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qB.core.exec, dec := qB.core.dec }).next_pc_hi
        , reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1
        , mem_ready := 1#1, mem_rdata := (mkPicoCoreIn cid qB sh1 env true).mem_rdata }
      rw [hmCaddr, bv32_align4_eq_extract_app, bioWriteMasked_align4, hmCwdata, hmCwstrb]
      have hms := memComb_store_eq cid sh1 mcInB k hmBws
      cases k <;> exact hms
    have hstepC : stepPicoCore cid qC sh1 env true =
        ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1, sh2) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstC]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [applyHwOutToShared]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcond : ((picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_valid != 0#1 &&
          !(picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_instr != 0#1 &&
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb != 0#4 && true) =
          true := by
        dsimp only [picoRv32EvalStep]
        have hnz : (qC.core.mem.mem_wstrb != 0#4) = true := by
          simp [bne, beq_false_of_ne hmCwstrbNz]
        simp [hmCval, hmCins, hnz]
      rw [hcond]
      simp only [↓reduceIte]
      have hbw : bioWriteMasked cid sh1
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_addr
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wdata
          (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).2.mem_wstrb = sh2 := hbusWrEq
      rw [hbw, hfrdC, popMaskedFifos_zero, hshWrC2]
    have hpC := picoRv32EvalStep_stmem_proj cid qC sh1 env true hcsCEq
      hrmC.2.2.2.2.2.1 hrmC.2.2.2.2.2.2.1 hrmC.2.2.2.1
    rcases hpC with ⟨hpmD, htrD, hpvD, htcD, htoD, hcsD, hnpcD, _, _, hlsD, hlbD,
      hdecD, hpcpiD, hmemD⟩
    have hbf := mem_store_bus_finish cid sh1 nextPc qC.core.mem
      (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
      addr sval (mkPicoCoreIn cid qC sh1 env true).mem_rdata qC.core.mem.mem_wordsize
      hmCst hmCval hmCpr hmCri hmCrd hmCwr hmCsec hmClmv hmCphw
    dsimp only at hbf
    rcases hbf with ⟨hmcCDone, hmDst, hmDval, hmDpr, hmDri, hmDrd, hmDwr, hmDsec, hmDlmv, hmDphw⟩
    have hbrC : qC.core.exec.latched_branch = 0#1 := hlbC.trans hbrB
    have hmcCDone' : (memCombEval
        { resetn := 1#1, mem := qC.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
        , reg_op1 := qC.core.exec.reg_op1, reg_op2 := qC.core.exec.reg_op2
        , latched_branch := qC.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }).mem_done = 1#1 := by
      rw [hop1CEq, hop2CEq, hbrC, bv1_ofBool_t]; exact hmcCDone
    let qD := (picoRv32EvalStep qC (mkPicoCoreIn cid qC sh1 env true)).1
    have hrmD : RegsAndMulInv qD core :=
      ⟨by rw [hregsD]; exact hrmC.1, by rw [hregsD]; exact hrmC.2.1,
        by rw [hregsD]; exact hrmC.2.2.1, hpmD, htrD, hpvD, htcD, htoD⟩
    have hcsDEq : qD.core.exec.cpu_state = cpuStateFetch := by
      rw [hcsD]; dsimp only [fsmExecMemEval]; rw [hmCpr, hmcCDone']; rfl
    have hdecDAll' : DecAllAgrees qD.core.dec (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]; rw [hdecD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).1
    have hpcpiDEq : qD.core.exec.pcpi_insn = picoExpandRvc (picoLatchedWord cid sh1 nextPc) := by
      dsimp only [qD]; rw [hpcpiD]
      exact (stepDecodeEval_derived_agrees _ (picoLatchedWord cid sh1 nextPc) rfl
        (by simp [hmCri]) (Or.inl hdtC) hdecCS2.1).2.trans hdecCS2.2
    have hdtD : qD.core.dec.decoder_trigger = 1#1 := by
      dsimp only [qD]; rw [hdecD]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr, hmcCDone']; rfl
    have hdptD : qD.core.dec.decoder_pseudo_trigger = 1#1 := by
      dsimp only [qD]; rw [hdecD]; dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hmCpr, hmcCDone']; rfl
    have hnqrD : FetchNoQuantaRd qD.core.dec :=
      ⟨by rw [hdecDAll'.2.1]; exact hnqrNextSh1.1, by rw [hdecDAll'.2.2.1]; exact hnqrNextSh1.2⟩
    have hmemDEq : qD.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata
        , mem := qC.core.mem
        , mc := memCombEval
            { resetn := 1#1, mem := qC.core.mem
            , next_pc_hi :=
              (wbCombEval { resetn := 1#1, exec := qC.core.exec, dec := qC.core.dec }).next_pc_hi
            , reg_op1 := addr, reg_op2 := sval
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata := (mkPicoCoreIn cid qC sh1 env true).mem_rdata }
        , next_mem_wordsize := qC.core.mem.mem_wordsize
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [qD]; rw [hmemD, hmcCDone']
      have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_launch = 0#1 := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_wdata = 1#1 →
          (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp h => by
        dsimp only [fsmExecMemEval]; rw [h]; simp
      rw [hsL0 _ hmCwr, hsWs0 _ hmCwr, hop1CEq, hop2CEq, hbrC, hrmC.2.2.2.2.1, bv1_ofBool_t]
      simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true,
        ↓reduceIte]
    rw [← hmemDEq] at hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hmDphw
    have hfmi1 : FetchMemInv cid sh1 nextPc qD.core.mem qD.core.dec qD.core.exec.pcpi_insn :=
      .prefetchedStage2 hmDst hmDval hmDpr hmDri hmDrd hmDwr hmDsec hmDlmv hdtD hdptD
        hdecDAll' hpcpiDEq hmDphw
    have hmeq12 : InstrMemEqAt cid sh1 sh2 nextPc := hmeq12In
    have hfmi2 : FetchMemInv cid sh2 nextPc qD.core.mem qD.core.dec qD.core.exec.pcpi_insn :=
      fetchMemInv_of_mem hmeq12 hfmi1
    have hrun3 : runPicoCore cid qA sh1 env 3 = (qD, sh2) := by
      change runPicoCore cid qA sh1 env (1 + (1 + 1)) = (qD, sh2)
      rw [runPicoCore_add, runPicoCore_one, hstepA]; dsimp only
      rw [runPicoCore_add, runPicoCore_one, hstepB]; exact hstepC
    refine ⟨qD, hrun3, .fetchWait hrmD hcsDEq (hlsD.trans (hlsC.trans (hlsB.trans hlsA)))
      (hlbD.trans hbrC)
        (by dsimp only; rw [hnpcMask]; exact hnpcD.trans (hnpcC.trans (hnpcB.trans hnpcA)))
      (by dsimp only; rw [hnpcMask]; exact hfmi2) hnqrD⟩

/-- Single-instruction refinement for all 3 store instructions (`SB`, `SH`, `SW`, plus compressed
`C.SW`/`C.SWSP`, both aligned and misaligned E6) from `CleanBoundary.readyLdRs1` (unblocked read
phase), under `StepPrecond`'s non-self-modifying sequential-prefetch guard. -/
theorem store_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared env d = none)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2
      = rs2.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hst1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      1#1)
    (hfl : PicoStoreFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k)
    (hnosm :
      let evalRegs := buildKrakenEvalRegs cid core shared env d
      let sh1 := popMaskedFifos shared (bioFifoRdMask d)
      let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
      let sh2 := match k with
        | .sb => bioWriteByte cid sh1 addr ((evalRegs.get rs2).setWidth 8)
        | .sh => bioWriteHalf cid sh1 addr ((evalRegs.get rs2).setWidth 16)
        | .sw => bioWriteWord32 cid sh1 addr (evalRegs.get rs2)
      let nextPc := (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size
      bioReadWord32 cid sh2 nextPc = bioReadWord32 cid sh1 nextPc ∧
      bioReadWord32 cid sh2 (nextPc + 2#32) = bioReadWord32 cid sh1 (nextPc + 2#32) ∧
      bioReadWord32 cid sh2 (nextPc + 4#32) = bioReadWord32 cid sh1 (nextPc + 4#32)) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k' ≥ 1, ∃ q', runPicoCore cid q shared env k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
  let sval := evalRegs.get rs2
  let sh2 := bioStoreWrite k cid sh1 addr sval
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even heven0 hbd
  have hnpcMask : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd; rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hr2Eq : d.raddr2 = rs2 := by
    have hp := picoDecode_ports_eq w hbd; rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
  have hrdNone : d.rd = none := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.2.2.2.2.1]; dsimp only [picoEffectiveRd]; rw [hst1]; simp
  have hnpc' : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 := by
    rw [hnpc, nextPc_of_decStage2 hs2 hdec]
  have ⟨_, _, _, _, hd_fl, hd_lui, hd_ld, hd_st, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have htrap0q : instrTrapEval q.core.dec = 0#1 := hd_trap.trans htrap0
  have hjalr0q : q.core.dec.flow.instr_jalr = 0#1 := by rw [hd_fl]; exact hjalr0
  have hlui0q : q.core.dec.cls.is_lui_auipc_jal = 0#1 := hd_lui.trans hlui0
  have hld0q : q.core.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 := hd_ld.trans hld0
  have himm0q : q.core.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1 := hd_immC.trans himm0
  have hsh0q : q.core.dec.cls.is_slli_srli_srai = 0#1 := hd_shC.trans hsh0
  have hst1q : q.core.dec.cls.is_sb_sh_sw = 1#1 := hd_st.trans hst1
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by rw [hpr, hjalr0q]; rfl
  -- Cycle 1: `ld_rs1` → `stmem` launching prefetch of `nextPc`
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, hr2Val, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, _, hnpc1, hop1_1, hop2_1,
    hls1, hlb1, _, _, _, _, _, _, hdec1, _, hmem1⟩
  have hwb1_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc']; simp
  have hlaunch := mem_prefetch_launch cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata q.core.mem.mem_wordsize
    1#1 hevenNext hmst hmval hpr1 hri hmrd hmwr hsec hlmv (phwInv_of_phwInvNext hphw hdec)
  dsimp only at hlaunch
  rcases hlaunch with ⟨hmc1Done, _, hpa1Raw, _, _⟩
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hrm1 : RegsAndMulInv q1 core := by
    refine ⟨by rw [hregs1]; exact hrm.1, by rw [hregs1]; exact hrm.2.1,
      by rw [hregs1]; exact hrm.2.2.1, hpm1, htr1, ?_, htc1, hto1⟩
    rw [hpv1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q]; exact hrm.2.2.2.2.2.1
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateStmem := by
    rw [hcs1]; dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hld0q, himm0q, hsh0q, hst1q]; rfl
  have hls1Eq : q1.core.exec.latched_store = 0#1 := by
    rw [hls1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hst]; rfl
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hlui0q, hr1Val, hr1Eq]; rfl
  have hop2Eq : q1.core.exec.reg_op2 = sval := by
    rw [hop2_1]; dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hld0q, himm0q, hsh0q, hr2Val, hr2Eq]; rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]; rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q1]; rw [hdec1]; dsimp only [stepDecodeEval]; simp [hri]
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hmeqSh1 : InstrMemEqAt cid shared sh1 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      nextPc
  have hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeqSh1]; exact hnqrNext
  have hpa1 : PrefetchActive cid sh1 nextPc q1.core.mem := by
    have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 → inp.dec.cls.is_lui_auipc_jal = 0#1 →
        inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
        inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1 →
        inp.dec.cls.is_slli_srli_srai = 0#1 → inp.dec.cls.is_sb_sh_sw = 1#1 →
        (fsmLdRs1Eval inp).do_rinst = 1#1 := fun inp ht hl hld hi hs hstI => by
      dsimp only [fsmLdRs1Eval]; rw [ht, hl, hld, hi, hs, hstI]; rfl
    have hmc1' : (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
      rw [hwb1_np, hbr, bv1_ofBool_t]; exact hmc1Done
    dsimp only [q1]; rw [hmem1, hmc1', hdoR _ htrap0q hlui0q hld0q himm0q hsh0q hst1q,
      hwb1_np, hbr, hrm.2.2.2.2.1, bv1_ofBool_t]
    simp only [hpr1, hmrd, hmwr, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact prefetchActive_of_mem hmeqSh1 (hpa1Raw rfl)
  -- Helper: from `stmem` at prefetch-done cycle (`mc.mem_done = 1`), run 3 cycles to
  -- `CleanBoundary.fetchWait`!
  have hstmem3 := store_stmem3_to_fetchWait cid core sh1 env k rs1 imm64 nextPc w sval evalRegs
    hevenNext hnpcMask himm hfl hnqrNextSh1 (by cases k <;> exact hnosm)
  -- Dispatch prefetch of `nextPc` from `q1` (1 or 2 cycles)
  have hps1 := mem_prefetch_step cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa1
  dsimp only at hps1
  have hfinish : ∃ k' ≥ 1, ∃ qD : PicoRv32State,
      runPicoCore cid q shared env k' = (qD, sh2) ∧
      CleanBoundary cid qD { core with pc := nextPc } sh2 := by
    cases hps1 with
    | done hmd1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨qD, hrun3, hcbD⟩ := hstmem3 q1 hrm1 hcs1Eq hls1Eq (hlb1.trans hbr)
        (hnpc1.trans hnpc') hop1Eq hop2Eq hdec1All hnqr1 hpa1 hmd1
      refine ⟨4, by decide, qD, ?_, hcbD⟩
      change runPicoCore cid q shared env (1 + 3) = (qD, sh2)
      rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun3
    | needSecond hmd0 _ hpa2 =>
      have ⟨_, _, _, hfrd1, _, _, _, hst1, hregs2, hshWr1⟩ :=
        nonFetchLdRs1_no_stall cid q1 sh1 env true (by rw [hcs1Eq]; decide) (by rw [hcs1Eq]; decide)
          hnqr1
      have hnowr1 := hpa1.no_bus_write (q := q1) (inp := mkPicoCoreIn cid q1 sh1 env true) true
      have hstep2 : stepPicoCore cid q1 sh1 env true =
          ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
        rw [stepPicoCore_eq_eval]; dsimp only; rw [hst1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr1, hfrd1, popMaskedFifos_zero,
          hshWr1]
      have hp2 := picoRv32EvalStep_stmem_proj cid q1 sh1 env true hcs1Eq
        hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
      rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hnpc2, hop1_2, hop2_2, hls2, hlb2,
        hdec2, _, hmem2⟩
      have hbr1Eq : q1.core.exec.latched_branch = 0#1 := hlb1.trans hbr
      have hwb2_np :
        (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
            dsimp only [wbCombEval]; rw [hbr1Eq, hnpc1.trans hnpc']; simp
      have hrdata2 : (mkPicoCoreIn cid q1 sh1 env true).mem_rdata =
          bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
      have ⟨hpr1', hri1', hrd1', hwr1'⟩ := hpa1.mem_flags
      have hmd0' : (memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
          , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }).mem_done = 0#1 := by
        rw [hwb2_np, hbr1Eq, bv1_ofBool_t, hrdata2]; exact hmd0
      let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1
      have hrm2 : RegsAndMulInv q2 core :=
        ⟨by rw [hregs2]; exact hrm1.1, by rw [hregs2]; exact hrm1.2.1,
          by rw [hregs2]; exact hrm1.2.2.1, hpm2, htr2, hpv2, htc2, hto2⟩
      have hcs2Eq : q2.core.exec.cpu_state = cpuStateStmem := by
        rw [hcs2]; dsimp only [fsmExecMemEval]; rw [hpr1', hcs1Eq]; simp
      have hop1_2Eq : q2.core.exec.reg_op1 = evalRegs.get rs1 := by
        rw [hop1_2]; dsimp only [fsmExecMemEval]; rw [hpr1', hmd0', hop1Eq]; rfl
      have hall2 : DecAllAgrees q2.core.dec w := by
        dsimp only [q2]; rw [hdec2]
        exact (stepDecodeEval_idle_preserves_all rfl rfl rfl (by dsimp only; rw [hmd0']; simp)
          (Or.inl hdt1) hdec1All).1
      have hnqr2 : FetchNoQuantaRd q2.core.dec :=
        fetchNoQuantaRd_of_stage2 hall2.toStage2 hdec href
      have hpa2Pair : PrefetchActive cid sh1 nextPc q2.core.mem ∧
          q2.core.mem.mem_la_secondword = 1#1 := by
        have hmeq : q2.core.mem = stepMemIfEval
            { resetn := 1#1, trap := 0#1, mem_ready := 1#1
            , mem_rdata := bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
            , mem := q1.core.mem
            , mc := memCombEval
                { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                  bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
            , next_mem_wordsize := q1.core.mem.mem_wordsize
            , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q2]; rw [hmem2, hmd0']
          have hsL0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
              (fsmExecMemEval inp).s_launch = 0#1 := fun inp hp hm => by
            dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
          have hsWs0 : ∀ inp : StepFsmIn, inp.mem.mem_do_prefetch = 1#1 → inp.mem_done = 0#1 →
              (fsmExecMemEval inp).s_ws = inp.mem.mem_wordsize := fun inp hp hm => by
            dsimp only [fsmExecMemEval]; rw [hp, hm]; rfl
          rw [hsL0 _ hpr1' rfl, hsWs0 _ hpr1' rfl, hwb2_np, hbr1Eq, hrm1.2.2.2.2.1,
            bv1_ofBool_t, hrdata2, hpr1', hri1', hrd1', hwr1']
          simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        rw [hmeq]; exact hpa2 rfl rfl rfl rfl
      have hmd2 : (memCombEval
          { resetn := 1#1, mem := q2.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := q2.core.exec.reg_op1, reg_op2 := q2.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := bioReadWord32 cid sh1 ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          }).mem_done = 1#1 := by
        cases hpa2' : hpa2Pair.1 with
        | phwPending _ _ _ _ _ _ _ _ hsec0 _ _ _ _ _ =>
          exact absurd (hsec0.symm.trans hpa2Pair.2) (by decide)
        | fetching1 _ _ _ _ _ _ _ hsec0 _ _ _ _ =>
          exact absurd (hsec0.symm.trans hpa2Pair.2) (by decide)
        | fetching2 _ _ hstf hvalf _ hprf hrif hrdf hwrf hsecf _ _ hclf =>
          dsimp only [memCombEval]
          rcases hclf with hc0 | hc0 <;> simp [hc0, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf]
      have ⟨qD, hrun3, hcbD⟩ := hstmem3 q2 hrm2 hcs2Eq (hls2.trans hls1Eq) (hlb2.trans hbr1Eq)
        (hnpc2.trans (hnpc1.trans hnpc')) hop1_2Eq (hop2_2.trans hop2Eq) hall2 hnqr2 hpa2Pair.1 hmd2
      refine ⟨5, by decide, qD, ?_, hcbD⟩
      change runPicoCore cid q shared env (1 + (1 + 3)) = (qD, sh2)
      rw [runPicoCore_add, runPicoCore_one, hstep1]; dsimp only
      rw [runPicoCore_add, runPicoCore_one, hstep2]; exact hrun3
  rcases hfinish with ⟨k', hk', qD, hrunD, hcbD⟩
  -- Connect to `stepCore` via M2's `datapath_store`
  let dummyMcIn : MemCombIn :=
    { resetn := 1#1, mem := { q.core.mem with mem_wordsize := storeWordsize k }
    , next_pc_hi := 0#31, reg_op1 := addr, reg_op2 := sval, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := 0#32 }
  have hdpSt : execBioDatapath cid sh1 evalRegs pc32 d = some (nextPc, none, sh2) := by
    dsimp only [execBioDatapath]
    rw [hrdNone, datapath_store cid sh1 evalRegs pc32 d.size dummyMcIn hop rfl rfl rfl, hnpcMask]
    have heq := memComb_store_eq cid sh1 dummyMcIn k rfl
    cases k <;> exact congrArg (fun s => some (nextPc, none, s)) heq
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hcrb]
  dsimp only
  rw [hdpSt, hrdNone]
  dsimp only
  refine ⟨k', hk', qD, hrunD, .clean rfl rfl ?_⟩
  have hcoreEq : ({ core with pc := nextPc } : BioCoreState) =
      { pc := nextPc, regs := core.regs, gpioMask := core.gpioMask, eventMask := core.eventMask
      , trapped := false, pendingWb := none } := by
    cases core; simp at htrap hpwb ⊢; exact ⟨htrap, hpwb⟩
  rw [hcoreEq] at hcbD
  exact hcbD

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
