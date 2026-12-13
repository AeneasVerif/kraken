/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.MemRefines

/-!
# M3 Shard 5: Device Stalls, `PendingWb`, Trapped Core, & Illegal-Instruction Trap
(`DeviceTrapRefines`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.DeviceTrapRefines`)

Completes all non-compute transitions of `BioIsa.Step.stepCore`:
1. `trapped_refines_stepCore`: a trapped core (`CoreBoundaryRel.trapped`) stays trapped forever
   with zero shared-state mutation (`1` cycle).
2. `pendingWb_refines_stepCore`: a stalled side-effecting/volatile writeback
   (`CoreBoundaryRel.pendingWb`) either stays frozen (`fetchWb_blocked_freeze`) or commits to
   `CleanBoundary` (`fetchWb_commit`) in `1` cycle.
3. `stalledPureWb_refines_stepCore`: a stalled pure-read writeback (`CleanBoundary.stalledPureWb`)
   either stays frozen or commits in `1` cycle.
4. `readBlock_refines_stepCore`: a read-phase-blocked instruction in `CleanBoundary.readyLdRs1`
   freezes `(q, shared)` in `1` cycle (`ldRs1_blocked_freeze`).
5. `illegal_refines_stepCore`: any illegal/unsupported instruction (`bioDecode = none`) under
   `StepPrecond` transitions from `CleanBoundary.readyLdRs1` into `CoreBoundaryRel.trapped`
   with zero shared-state mutation (in `1` cycle for `ECALL`/`EBREAK`/`C.EBREAK` or `18` cycles
   via the PCPI timeout counter for all other illegal encodings).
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

/-! ## 1. Trapped Core Refinement (`trapped_refines_stepCore_stream`, `trapped_refines_stepCore`) -/

private theorem stepMemIfEval_wstrb_zero (inp : StepMemIfIn)
    (hrst : inp.resetn = 1#1)
    (hmws : inp.mem.mem_wstrb = 0#4)
    (hmdw : inp.mem.mem_do_wdata = 0#1)
    (hlw : inp.mc.mem_la_write = 0#1) :
    (stepMemIfEval inp).mem_wstrb = 0#4 := by
  dsimp only [stepMemIfEval]
  rw [hrst, hmws, hlw]
  have _ := hmdw
  simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.not_true,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- Single `aclk` cycle in `cpuStateTrap` for ANY `(env, mr)`: asserts `q'.core.exec.trap = 1#1`
(`out.trap` on host `SFR_DBG0..3[16]`), keeps `cpuStateTrap`, preserves `cpuregs`,
`FetchNoQuantaRd`, `mem_wstrb = 0`, `mem_do_rinst = 0`, `mem_do_wdata = 0`, and leaves `shared`
untouched. Used both for trapped stuttering and the 1-cycle trap-output latch in `illegal_*`. -/
private theorem trap_step_one (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (mr : Bool)
    (hcs : q.core.exec.cpu_state = cpuStateTrap)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hmws : q.core.mem.mem_wstrb = 0#4)
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmdw : q.core.mem.mem_do_wdata = 0#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared) ∧
      q'.cpuregs = q.cpuregs ∧
      q'.core.exec.trap = 1#1 ∧
      q'.core.exec.cpu_state = cpuStateTrap ∧
      FetchNoQuantaRd q'.core.dec ∧
      q'.core.mem.mem_wstrb = 0#4 ∧
      q'.core.mem.mem_do_rinst = 0#1 ∧
      q'.core.mem.mem_do_wdata = 0#1 := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env mr (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr)).2.mem_wstrb != 0#4 && mr) =
      false := by dsimp only [picoRv32EvalStep]; simp [hmws]
  let inp := mkPicoCoreIn cid q shared env mr
  let q' := (picoRv32EvalStep q inp).1
  have hstep : stepPicoCore cid q shared env mr = (q', shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ mr hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have htrCs := stepCpuFsmEval_trap_cpu_state
    { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
    , instr_trap := instrTrapEval q.core.dec
    , alu_out := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out
    , alu_out_0 := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
    , mem_done := (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
        , mem_rdata := inp.mem_rdata }).mem_done
    , mem_rdata_word := (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
        , mem_rdata := inp.mem_rdata }).mem_rdata_word
    , cpuregs_rdata1 := (picoRegsBioEvalOut q.cpuregs
        { reset_n := 1#1
        , wen := (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_wen
        , ren1 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_ren1
        , ren2 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_ren2
        , waddr :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_waddr
        , raddr1 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_raddr1
        , raddr2 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_raddr2
        , wdata :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_wdata
        , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
        , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
        , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
        , core_id := inp.core_id, clk_count := inp.clk_count }).rdata1
    , cpuregs_rdata2 := (picoRegsBioEvalOut q.cpuregs
        { reset_n := 1#1
        , wen := (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_wen
        , ren1 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_ren1
        , ren2 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_ren2
        , waddr :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_waddr
        , raddr1 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_raddr1
        , raddr2 :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_raddr2
        , wdata :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_wdata
        , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
        , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
        , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
        , core_id := inp.core_id, clk_count := inp.clk_count }).rdata2
    , pcpi_mul_wr := (picoFastMulEvalOut q.pcpi_mul).pcpi_wr
    , pcpi_mul_rd := (picoFastMulEvalOut q.pcpi_mul).pcpi_rd
    , pcpi_mul_wait := (picoFastMulEvalOut q.pcpi_mul).pcpi_wait
    , pcpi_mul_ready := (picoFastMulEvalOut q.pcpi_mul).pcpi_ready } rfl hcs
  have hnqr' : FetchNoQuantaRd q'.core.dec := by
    dsimp only [FetchNoQuantaRd, q', picoRv32EvalStep, stepDecodeEval]
    simp [hri, hnqr.1, hnqr.2]
  have hmws' : q'.core.mem.mem_wstrb = 0#4 := by
    apply stepMemIfEval_wstrb_zero _ rfl hmws hmdw
    dsimp only [memCombEval]; rw [hmdw]; simp
  have hri' : q'.core.mem.mem_do_rinst = 0#1 := by
    dsimp only [q', picoRv32EvalStep, stepMemIfEval, stepCpuFsmEval]
    rw [hcs, hri]; simp [cpuStateTrap, cpuStateFetch, cpuStateLdRs1, cpuStateExec]
  have hmdw' : q'.core.mem.mem_do_wdata = 0#1 := by
    dsimp only [q', picoRv32EvalStep, stepMemIfEval, stepCpuFsmEval]
    rw [hcs, hmdw]; simp [cpuStateTrap, cpuStateStmem]
  exact ⟨q', hstep, hregs', htrCs.2, htrCs.1, hnqr', hmws', hri', hmdw'⟩

/-- Stream refinement for a trapped core (`CoreBoundaryRel.trapped`): stays trapped with
`out.trap = 1#1`, preserved architectural registers/masks, `FetchNoQuantaRd`, and zero shared-state
mutation on every `aclk` cycle over arbitrary `(envs, readys)`. -/
theorem trapped_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (htrap : core.trapped = true)
    (hregs : absBioRegs q.cpuregs.regs = core.regs)
    (hgm : q.cpuregs.gpio_mask = core.gpioMask)
    (hem : q.cpuregs.event_mask = core.eventMask)
    (_htrapOut : q.core.exec.trap = 1#1)
    (hcs : q.core.exec.cpu_state = cpuStateTrap)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hmws : q.core.mem.mem_wstrb = 0#4)
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmdw : q.core.mem.mem_do_wdata = 0#1) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨q', hstep, hregs', htr', hcs', hnqr', hmws', hri', hmdw'⟩ :=
    trap_step_one cid q shared (envs t0) (readys t0) hcs hnqr hmws hri hmdw
  refine ⟨1, t0, t0, q', ?_⟩
  dsimp only [stepCore]; rw [htrap]; simp only [↓reduceIte]
  exact ⟨streamStepContract_of_one trivial, hstep,
    .trapped htrap (by rw [hregs']; exact hregs) (by rw [hregs']; exact hgm)
      (by rw [hregs']; exact hem) htr' hcs' hnqr' hmws' hri' hmdw'⟩

theorem trapped_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (htrap : core.trapped = true)
    (hregs : absBioRegs q.cpuregs.regs = core.regs)
    (hgm : q.cpuregs.gpio_mask = core.gpioMask)
    (hem : q.cpuregs.event_mask = core.eventMask)
    (htrapOut : q.core.exec.trap = 1#1)
    (hcs : q.core.exec.cpu_state = cpuStateTrap)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hmws : q.core.mem.mem_wstrb = 0#4)
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmdw : q.core.mem.mem_do_wdata = 0#1) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    trapped_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hregs hgm hem
      htrapOut hcs hnqr hmws hri hmdw
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- A trapped core (`CoreBoundaryRel.trapped`) stays trapped with `out.trap = 1#1` and zero
shared-state change on every `aclk` cycle (constant `env`, `mem_ready = true` corollary of
`trapped_refines_stepCore_stream`). -/
theorem trapped_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = true)
    (hregs : absBioRegs q.cpuregs.regs = core.regs)
    (hgm : q.cpuregs.gpio_mask = core.gpioMask)
    (hem : q.cpuregs.event_mask = core.eventMask)
    (htrapOut : q.core.exec.trap = 1#1)
    (hcs : q.core.exec.cpu_state = cpuStateTrap)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hmws : q.core.mem.mem_wstrb = 0#4)
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmdw : q.core.mem.mem_do_wdata = 0#1) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    trapped_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hregs hgm hem htrapOut hcs hnqr hmws hri hmdw
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-! ## 2. `PendingWb`, `StalledPureWb`, & Read-Phase-Blocked Refinements -/

/-- Stream refinement for `CoreBoundaryRel.pendingWb` (`1` cycle over arbitrary `(envs, readys)`).
-/
theorem pendingWb_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat) {wb : PendingWb}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = some wb)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q wb.rd wb.wdata wb.nextPc)
    (hnqrNext : NoQuantaRdAt cid shared wb.nextPc) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  have hstepEnv : ({ clkCount := (envs t0).clkCount, quantum := (envs t0).quantum } : BioCoreEnv) =
      env := rfl
  refine ⟨1, t0, t0, ?_⟩
  cases hblk : checkWriteBlock shared env wb.rd with
  | some reason =>
    have hfrz := fetchWb_blocked_freeze cid q shared env (readys t0) wb.rd wb.wdata wb.nextPc
      hcs hnqr hwb hblk
    refine ⟨q, ?_⟩
    dsimp only; rw [hstepEnv]
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hblk]; dsimp only
    exact ⟨streamStepContract_of_one
        (blockBoundaryPost_of_checkWriteBlock hblk (fetchWbState_coreAtWbCommit hcs hwb)),
      hfrz, .pendingWb htrap hpwb hrm hcs hnqr hwb⟩
  | none =>
    have ⟨q', hstep, hcb⟩ := fetchWb_commit_any_mr cid q core shared env (readys t0) wb.rd
      wb.wdata wb.nextPc hrm hcs hnqr hwb (fun _ => hnqrNext) hblk
    have htr1 : (applyDeviceWrite core shared wb.rd wb.wdata).1.trapped = false := by
      cases wb.rd <;> simpa [applyDeviceWrite] using htrap
    refine ⟨q', ?_⟩
    dsimp only; rw [hstepEnv]
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hblk]; dsimp only
    exact ⟨streamStepContract_of_one trivial, hstep, .clean htr1 rfl hcb⟩

theorem pendingWb_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {wb : PendingWb}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = some wb)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q wb.rd wb.wdata wb.nextPc)
    (hnqrNext : NoQuantaRdAt cid shared wb.nextPc) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    pendingWb_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
      hnqr hwb hnqrNext
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Refinement for `CoreBoundaryRel.pendingWb` (`1` cycle: constant `env`, `mem_ready = true`
corollary of `pendingWb_refines_stepCore_stream`). -/
theorem pendingWb_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {wb : PendingWb}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = some wb)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q wb.rd wb.wdata wb.nextPc)
    (hnqrNext : NoQuantaRdAt cid shared wb.nextPc) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    pendingWb_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hnqr hwb hnqrNext
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-- Stream refinement for `CleanBoundary.stalledPureWb` (`1` cycle over arbitrary `(envs, readys)`,
with NO phantom event-read precondition since `bioEventRd d = false` follows from `hpure`). -/
theorem stalledPureWb_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hpure : hasSideEffectOrVolatileRead d = false)
    (hrdEq : d.rd = some rd)
    (hdp : ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
      execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
        (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh'))
    (hnpc : q.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  have hmask0 : bioFifoRdMask d = 0#4 := bioFifoRdMask_zero_of_pure hpure
  have hev : bioEventRd d = false := bioEventRd_false_of_pure hpure
  have hcrb : checkReadBlock core shared env d = none := by
    have hnq : bioQuantaRd d = false := bioRefinableInstr_noQuantaRd href
    dsimp only [checkReadBlock, firstEmptyFifo]
    rw [hnq, hmask0, hev]; simp
  have hstepEnv : ({ clkCount := (envs t0).clkCount, quantum := (envs t0).quantum } : BioCoreEnv) =
      env := rfl
  refine ⟨1, t0, t0, ?_⟩
  cases hblk : checkWriteBlock shared env rd with
  | some reason =>
    have hfrz := fetchWb_blocked_freeze cid q shared env (readys t0) rd wdata nextPc hcs hnqr hwb
      hblk
    refine ⟨q, ?_⟩
    dsimp only; rw [hstepEnv]
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]; dsimp only; rw [hcrb]; dsimp only
    rw [hmask0, popMaskedFifos_zero, hdp shared env, hrdEq]; dsimp only
    rw [hblk]; dsimp only; rw [hpure]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨streamStepContract_of_one
      (blockBoundaryPost_of_checkWriteBlock hblk (fetchWbState_coreAtWbCommit hcs hwb)), hfrz,
      .clean htrap hpwb (.stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb)⟩
  | none =>
    have hnqrN : q.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid shared nextPc := fun h0 => by
      rw [hnpc h0]; exact hnqrNext
    have ⟨q', hstep, hcb⟩ := fetchWb_commit_any_mr cid q core shared env (readys t0) rd wdata
      nextPc hrm hcs hnqr hwb hnqrN hblk
    have htr1 : (applyDeviceWrite core shared rd wdata).1.trapped = false := by
      cases rd <;> simpa [applyDeviceWrite] using htrap
    have hpwb1 : (applyDeviceWrite core shared rd wdata).1.pendingWb = none := by
      cases rd <;> simpa [applyDeviceWrite] using hpwb
    refine ⟨q', ?_⟩
    dsimp only; rw [hstepEnv]
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]; dsimp only; rw [hcrb]; dsimp only
    rw [hmask0, popMaskedFifos_zero, hdp shared env, hrdEq]; dsimp only
    rw [hblk]; dsimp only
    refine ⟨streamStepContract_of_one trivial, hstep, .clean htr1 hpwb1 ?_⟩
    have hcoreEq : ({ (applyDeviceWrite core shared rd wdata).1 with
          pc := nextPc, pendingWb := none } : BioCoreState) =
          { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc } := by
      cases h1 : (applyDeviceWrite core shared rd wdata).1
      rw [h1] at hpwb1; dsimp only at hpwb1; simp [hpwb1]
    have hcb' : CleanBoundary cid q'
        { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none }
        (applyDeviceWrite core shared rd wdata).2 := hcb
    rw [hcoreEq] at hcb'
    exact hcb'

theorem stalledPureWb_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hpure : hasSideEffectOrVolatileRead d = false)
    (hrdEq : d.rd = some rd)
    (hdp : ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
      execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
        (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh'))
    (hnpc : q.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    stalledPureWb_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm
      hcs hnqr hdec href hpure hrdEq hdp hnpc hwb hnqrNext
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Refinement for `CleanBoundary.stalledPureWb` (`1` cycle: constant `env`, `mem_ready = true`
corollary of `stalledPureWb_refines_stepCore_stream`). -/
theorem stalledPureWb_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hpure : hasSideEffectOrVolatileRead d = false)
    (hrdEq : d.rd = some rd)
    (hdp : ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
      execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
        (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh'))
    (hnpc : q.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    stalledPureWb_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb hnqrNext
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-- Stream refinement for a read-phase-blocked instruction (`checkReadBlock = some _`) starting in
`CleanBoundary.readyLdRs1` (`1` cycle freeze over arbitrary `(envs, readys)`). -/
theorem readBlock_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat) {d : DecodedBioInstr} {reason : BlockReason}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hcb : CleanBoundary cid q core shared)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hblk : checkReadBlock core shared (envs t0) d = some reason) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  have hstepEnv : ({ clkCount := (envs t0).clkCount, quantum := (envs t0).quantum } : BioCoreEnv) =
      envs t0 := rfl
  have hfrz := ldRs1_blocked_freeze cid q core shared (envs t0) (readys t0) hrm hcs hs2 hnoj hdec
    href hblk
  refine ⟨1, t0, t0, q, ?_⟩
  dsimp only; rw [hstepEnv]
  dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]; dsimp only; rw [hblk]
  exact ⟨streamStepContract_of_one
    (blockBoundaryPost_of_checkReadBlock (bioRefinableInstr_noQuantaRd href) hblk hcs),
    hfrz, .clean htrap hpwb hcb⟩

theorem readBlock_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {reason : BlockReason}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hcb : CleanBoundary cid q core shared)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hblk : checkReadBlock core shared (envs t0) d = some reason) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    readBlock_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
      hs2 hnoj hcb hdec href hblk
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Refinement for a read-phase-blocked instruction (`checkReadBlock = some _`) starting in
`CleanBoundary.readyLdRs1` (constant `env`, `mem_ready = true` corollary of
`readBlock_refines_stepCore_stream`). -/
theorem readBlock_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr} {reason : BlockReason}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hcb : CleanBoundary cid q core shared)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hblk : checkReadBlock core shared env d = some reason) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    readBlock_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hs2 hnoj hcb hdec href hblk
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-! ## 3. Illegal-Instruction Trap Refinement (`illegal_refines_stepCore`) -/

private theorem bv6_ne_of_bv5_ne {x a : BitVec 5} (h : x ≠ a) :
    ((0#1 ++ x).cast (by decide) : BitVec 6) ≠ ((0#1 ++ a).cast (by decide) : BitVec 6) := by
  intro heq
  apply h
  apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_shiftLeft, Nat.zero_or] at hnat
  exact hnat

/-- For any illegal instruction whose phantom operand fields avoid `{x16..x20, x30}`,
`picoRegsBioEvalOut` asserts zero read/write/quantum/event stall strobes in `cpuStateLdRs1`. -/
private theorem illegal_ldRs1_no_stall (rst : PicoRegsBioState) (inp : PicoRegsBioIn)
    {r1 r2 : BitVec 5}
    (hwen : inp.wen = 0#1)
    (ha1 : inp.raddr1 = (0#1 ++ r1).cast (by decide))
    (ha2 : inp.raddr2 = (0#1 ++ r2).cast (by decide))
    (hsafe :
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    let out := picoRegsBioEvalOut rst inp
    out.regfifo_rd = 0#4 ∧ out.regfifo_wr = 0#4 ∧
    out.quanta_halt = 0#1 ∧ out.stalling_for_event = 0#1 := by
  rcases hsafe with ⟨h1_20, h2_20, h1_30, h2_30, h1_16, h1_17, h1_18, h1_19,
    h2_16, h2_17, h2_18, h2_19⟩
  have c1_16 : (inp.raddr1 == 16#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_16)
  have c1_17 : (inp.raddr1 == 17#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_17)
  have c1_18 : (inp.raddr1 == 18#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_18)
  have c1_19 : (inp.raddr1 == 19#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_19)
  have c1_20 : (inp.raddr1 == 20#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_20)
  have c1_30 : (inp.raddr1 == 30#6) = false :=
    beq_false_of_ne (by rw [ha1]; exact bv6_ne_of_bv5_ne h1_30)
  have c2_16 : (inp.raddr2 == 16#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_16)
  have c2_17 : (inp.raddr2 == 17#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_17)
  have c2_18 : (inp.raddr2 == 18#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_18)
  have c2_19 : (inp.raddr2 == 19#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_19)
  have c2_20 : (inp.raddr2 == 20#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_20)
  have c2_30 : (inp.raddr2 == 30#6) = false :=
    beq_false_of_ne (by rw [ha2]; exact bv6_ne_of_bv5_ne h2_30)
  dsimp only [picoRegsBioEvalOut]
  rw [hwen, c1_16, c1_17, c1_18, c1_19, c1_20, c1_30, c2_16, c2_17, c2_18, c2_19, c2_20, c2_30]
  simp

/-- Single cycle of an illegal instruction in `cpuStateLdRs1` for arbitrary `(env, mr)`:
either traps immediately (`ecall_ebreak = 1 ∨ pcpi_timeout = 1`) or stays in `cpuStateLdRs1`,
preserving `cpuregs`, `mem_wstrb = 0#4`, `mem_do_rinst = 0#1`, `mem_do_wdata = 0#1`, `active = 0#2`,
`DecAllAgrees`, and `shared` unchanged. -/
private theorem illegal_ldRs1_step_one (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool) (w : BitVec 32)
    (htrap0 : q.core.exec.trap = 0#1)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hact : q.pcpi_mul.active = 0#2)
    (hmulNone : decodeMulKind q.core.exec.pcpi_insn = none)
    (hnoBusWr : q.core.mem.mem_valid = 0#1 ∨ q.core.mem.mem_wstrb = 0#4)
    (hwstrb0_or_launch :
      q.core.mem.mem_wstrb = 0#4 ∨
      (q.core.mem.mem_state = 0#2 ∧ q.core.mem.mem_do_prefetch = 1#1))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hs2 : DecStage2Agrees q.core.dec w)
    (htrap1 : instrTrapEval q.core.dec = 1#1)
    (hsafe :
      let r1 := (picoDecodeAll w).decoded_rs1
      let r2 := (picoDecodeAll w).decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    let ex := q.core.exec
    let willTrap := (ex.pcpi_timeout != 0#1) || (q.core.dec.flow.instr_ecall_ebreak != 0#1)
    let tcDec :=
      if ex.pcpi_timeout_counter != 0#4 then ex.pcpi_timeout_counter - 1#4
      else ex.pcpi_timeout_counter
    let tcNext := if ex.pcpi_valid != 0#1 then tcDec else 0xf#4
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared) ∧
      q'.cpuregs = q.cpuregs ∧
      q'.pcpi_mul.active = 0#2 ∧
      q'.core.exec.trap = 0#1 ∧
      q'.core.exec.cpu_state = (if willTrap then cpuStateTrap else cpuStateLdRs1) ∧
      q'.core.exec.pcpi_valid = BitVec.ofBool (!willTrap) ∧
      q'.core.exec.pcpi_timeout_counter = tcNext ∧
      q'.core.exec.pcpi_timeout = BitVec.ofBool (ex.pcpi_timeout_counter == 0#4) ∧
      q'.core.exec.pcpi_insn = ex.pcpi_insn ∧
      DecAllAgrees q'.core.dec w ∧
      q'.core.dec.decoder_trigger = 0#1 ∧
      q'.core.mem.mem_wstrb = 0#4 ∧
      q'.core.mem.mem_do_rinst = 0#1 ∧
      q'.core.mem.mem_do_rdata = 0#1 ∧
      q'.core.mem.mem_do_wdata = 0#1 := by
  let inp := mkPicoCoreIn cid q shared env mr
  let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
  have hwen : wb.cpuregs_wen = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateLdRs1, cpuStateFetch]
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have ⟨_, hd_rs1, hd_rs2, _⟩ := decStage2_eq_all_fields hs2
  have ⟨hfr, hfw, hqh, hse⟩ := illegal_ldRs1_no_stall q.cpuregs regsIn hwen
    (by dsimp only [regsIn, wb, wbCombEval]; rw [hd_rs1])
    (by dsimp only [regsIn, wb, wbCombEval]; rw [hd_rs2]) hsafe
  have hstF : hwCoreStall shared env (picoRv32EvalStep q inp).2 = false := by
    dsimp only [hwCoreStall, picoRv32EvalStep]
    change (((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_rd.getLsbD 0 && _) || _ || _ || _ ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_wr.getLsbD 0 && _) || _ || _ || _ ||
      (((picoRegsBioEvalOut q.cpuregs regsIn).quanta_halt != 0#1) && !env.quantum) ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).stalling_for_event != 0#1)) = false
    rw [hfr, hfw, hqh, hse]; simp
  have hnowr : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && mr) = false := by
    dsimp only [picoRv32EvalStep]
    rcases hnoBusWr with hv | hw
    · simp [hv]
    · simp [hw]
  have hfr' : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 := hfr
  have hstep : stepPicoCore cid q shared env mr = ((picoRv32EvalStep q inp).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ mr hnowr, hfr', popMaskedFifos_zero,
      applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) (applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen)
  have hregs' : (picoRv32EvalStep q inp).1.cpuregs = q.cpuregs :=
    picoRegsBioEvalNext_wen_zero q.cpuregs regsIn rfl hwen
  have hmulIdle := picoFastMul_idle_non_mul q.pcpi_mul
    { resetn := 1#1, pcpi_valid := q.core.exec.pcpi_valid, pcpi_insn := q.core.exec.pcpi_insn
    , pcpi_rs1 := q.core.exec.reg_op1, pcpi_rs2 := q.core.exec.reg_op2 } hact (Or.inr hmulNone)
  simp only [qPicoFastMul_stepFn_next, qPicoFastMul_stepFn_out] at hmulIdle
  rcases hmulIdle with ⟨_, hmr0, hmw0, hact'⟩
  have hlaw0 : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
      , mem_rdata := inp.mem_rdata }).mem_la_write = 0#1 := by
    dsimp only [memCombEval]; rw [hmwr]; simp
  have hrst : inp.resetn = 1#1 := rfl
  have hrdy : inp.mem_ready = BitVec.ofBool mr := rfl
  refine ⟨(picoRv32EvalStep q inp).1, hstep, hregs', ?_⟩
  dsimp only [picoRv32EvalStep]
  rw [hrst, hrdy, stepCpuFsmEval_ldRs1_eq _ rfl hcs]
  dsimp only [fsmLdRs1Eval]
  rw [hmr0, hmw0, htrap1, hcs, hri, hmrd, hmwr]
  simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self, bv1_ofBool_f, true_and]
  have hdAg := stepDecodeEval_derived_agrees
    { resetn := 1#1, dec := q.core.dec, pcpi_insn := q.core.exec.pcpi_insn
    , mem_rdata_q := q.core.mem.mem_rdata_q
    , mem_rdata_latched := (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
        , mem_rdata := inp.mem_rdata }).mem_rdata_latched
    , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }
    w rfl rfl (Or.inl hdt) hs2
  refine ⟨hact', hdAg.2, hdAg.1, rfl, ?_, rfl, rfl, rfl⟩
  rcases hwstrb0_or_launch with hw0 | ⟨hmst0, hmpr1⟩
  · exact stepMemIfEval_wstrb_zero _ rfl hw0 hmwr hlaw0
  · dsimp only [stepMemIfEval]; rw [htrap0, hmst0, hmpr1]; simp

/-- Countdown induction over arbitrary `(envs, readys)`: starting in `cpuStateLdRs1` with
`pcpi_valid = 1`, `pcpi_timeout = 0`, `pcpi_timeout_counter = tc`, reaches strengthened
`CoreBoundaryRel.trapped` (with `out.trap = 1#1`, preserved regs/masks, `FetchNoQuantaRd`) in
`tc.toNat + 3` cycles with zero shared-state change. -/
private theorem illegal_timeout_countdown_stream (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (w : BitVec 32)
    (htrapC : core.trapped = true)
    (hsafe :
      let r1 := (picoDecodeAll w).decoded_rs1
      let r2 := (picoDecodeAll w).decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    ∀ (n : Nat) (t : Nat) (q : PicoRv32State),
      q.core.exec.pcpi_timeout_counter.toNat = n →
      absBioRegs q.cpuregs.regs = core.regs →
      q.cpuregs.gpio_mask = core.gpioMask →
      q.cpuregs.event_mask = core.eventMask →
      q.core.exec.trap = 0#1 →
      q.core.exec.cpu_state = cpuStateLdRs1 →
      q.core.exec.pcpi_valid = 1#1 →
      q.core.exec.pcpi_timeout = 0#1 →
      q.pcpi_mul.active = 0#2 →
      decodeMulKind q.core.exec.pcpi_insn = none →
      q.core.mem.mem_wstrb = 0#4 →
      q.core.mem.mem_do_rinst = 0#1 →
      q.core.mem.mem_do_rdata = 0#1 →
      q.core.mem.mem_do_wdata = 0#1 →
      q.core.dec.decoder_trigger = 0#1 →
      DecAllAgrees q.core.dec w →
      instrTrapEval q.core.dec = 1#1 →
      q.core.dec.flow.instr_ecall_ebreak = 0#1 →
      ∃ k ≥ 1, ∃ q', runPicoCoreStream cid q shared envs readys t k = (q', shared) ∧
        CoreBoundaryRel cid q' core shared := by
  intro n
  induction n with
  | zero =>
    intro t q htc0 hregs hgm hem htr0 hcs hpv hto0 hact hmulN hmws hri hmrd hmwr hdt hall
      htrap1 hec0
    have htcEq0 : q.core.exec.pcpi_timeout_counter = 0#4 := BitVec.eq_of_toNat_eq htc0
    -- Cycle 1 (`t`): `tc = 0#4` sets `pcpi_timeout := 1#1`
    obtain ⟨q1, hstep1, hregs1, hact1, htr1, hcs1, _, _, hto1, hpcpi1, hall1, hdt1, hmws1, hri1,
        hmrd1, hmwr1⟩ :=
      illegal_ldRs1_step_one cid q shared (envs t) (readys t) w htr0 hcs hact hmulN (Or.inr hmws)
        (Or.inl hmws) hri hmrd hmwr hdt hall.toStage2 htrap1 hsafe
    simp only [hto0, hec0, htcEq0, QuartzSimp.bv1_zero_ne_zero, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, bv1_ofBool_t] at hcs1 hto1
    -- Cycle 2 (`t + 1`): `pcpi_timeout = 1#1` transitions to `cpuStateTrap`
    have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
      (instrTrapEval_of_stage2 hall1.toStage2).trans
        ((instrTrapEval_of_stage2 hall.toStage2).symm.trans htrap1)
    obtain ⟨q2, hstep2, hregs2, _, _, hcs2, _, _, _, _, hall2, _, hmws2, hri2, _, hmwr2⟩ :=
      illegal_ldRs1_step_one cid q1 shared (envs (t + 1)) (readys (t + 1)) w htr1 hcs1 hact1
        (by rw [hpcpi1]; exact hmulN) (Or.inr hmws1) (Or.inl hmws1) hri1 hmrd1 hmwr1 hdt1
        hall1.toStage2 htrap1_1 hsafe
    simp only [hto1, QuartzSimp.bv1_one_ne_zero, Bool.true_or, ↓reduceIte] at hcs2
    have hnqr2 : FetchNoQuantaRd q2.core.dec :=
      ⟨by rw [hall2.2.1]; exact hsafe.1, by rw [hall2.2.2.1]; exact hsafe.2.1⟩
    -- Cycle 3 (`t + 2`): latch `q3.core.exec.trap = 1#1` (`out.trap` visible to host!)
    obtain ⟨q3, hstep3, hregs3, htr3, hcs3, hnqr3, hmws3, hri3, hmwr3⟩ :=
      trap_step_one cid q2 shared (envs (t + 1 + 1)) (readys (t + 1 + 1)) hcs2 hnqr2 hmws2 hri2
        hmwr2
    refine ⟨1 + (1 + 1), by decide, q3, ?_,
      .trapped htrapC (by rw [hregs3, hregs2, hregs1]; exact hregs)
        (by rw [hregs3, hregs2, hregs1]; exact hgm)
        (by rw [hregs3, hregs2, hregs1]; exact hem)
        htr3 hcs3 hnqr3 hmws3 hri3 hmwr3⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep2]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep3
  | succ m ih =>
    intro t q htcm hregs hgm hem htr0 hcs hpv hto0 hact hmulN hmws hri hmrd hmwr hdt hall
      htrap1 hec0
    have htcNe0 : q.core.exec.pcpi_timeout_counter ≠ 0#4 := by
      intro h; rw [h] at htcm; simp at htcm
    have htcEqF : (q.core.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne htcNe0
    have htcNeT : (q.core.exec.pcpi_timeout_counter != 0#4) = true := by simp [bne, htcEqF]
    obtain ⟨q1, hstep1, hregs1, hact1, htr1, hcs1, hpv1, htc1, hto1, hpcpi1, hall1, hdt1, hmws1,
        hri1, hmrd1, hmwr1⟩ :=
      illegal_ldRs1_step_one cid q shared (envs t) (readys t) w htr0 hcs hact hmulN (Or.inr hmws)
        (Or.inl hmws) hri hmrd hmwr hdt hall.toStage2 htrap1 hsafe
    simp only [hto0, hec0, hpv, htcEqF, htcNeT, QuartzSimp.bv1_one_ne_zero,
      QuartzSimp.bv1_zero_ne_zero, Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      bv1_ofBool_f, bv1_ofBool_t] at hcs1 hpv1 htc1 hto1
    have htc1Nat : q1.core.exec.pcpi_timeout_counter.toNat = m := by
      rw [htc1]
      have hlt : q.core.exec.pcpi_timeout_counter.toNat < 16 :=
        q.core.exec.pcpi_timeout_counter.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
      (instrTrapEval_of_stage2 hall1.toStage2).trans
        ((instrTrapEval_of_stage2 hall.toStage2).symm.trans htrap1)
    have hec0_1 : q1.core.dec.flow.instr_ecall_ebreak = 0#1 := by
      rw [hall1.2.2.2.2.2.2.1, ← hall.2.2.2.2.2.2.1]; exact hec0
    have ⟨k2, hk2, q', hrun2, hrel2⟩ := ih (t + 1) q1 htc1Nat
      (by rw [hregs1]; exact hregs) (by rw [hregs1]; exact hgm) (by rw [hregs1]; exact hem)
      htr1 hcs1 hpv1 hto1 hact1 (by rw [hpcpi1]; exact hmulN) hmws1 hri1 hmrd1 hmwr1 hdt1 hall1
      htrap1_1 hec0_1
    refine ⟨1 + k2, by omega, q', ?_, hrel2⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; exact hrun2

private theorem illegal_not_jalr (w : BitVec 32)
    (htrap1 : instrTrapEval (picoDecodeAll w) = 1#1) :
    (picoDecodeAll w).flow.instr_jalr = 0#1 := by
  dsimp only [instrTrapEval] at htrap1
  rcases QuartzSimp.bv1_cases (picoDecodeAll w).flow.instr_jalr with h | h
  · exact h
  · exfalso
    rw [h] at htrap1
    simp [QuartzSimp.bv1_one_ne_zero] at htrap1

/-- Stream illegal-instruction refinement (`bioDecode = none`) from `CleanBoundary.readyLdRs1`
over arbitrary `(envs, readys)`: enters strengthened `CoreBoundaryRel.trapped` (with
`out.trap = 1#1`, preserved regs/masks, `FetchNoQuantaRd`) in `2` cycles for
`ECALL`/`EBREAK`/`C.EBREAK` or `19` cycles otherwise, with zero shared-state change. -/
theorem illegal_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hdecNone : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = none)
    (hsafe :
      let dec := picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))
      let r1 := dec.decoded_rs1
      let r2 := dec.decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  have hbdNone : bioDecode (w.extractLsb' 0 16) w = none := by
    rw [bioDecode_picoLatchedWord]; exact hdecNone
  have hiff := picoDecode_legality_iff w
  rw [hbdNone] at hiff
  obtain ⟨htrapAll, hmulNone⟩ := hiff.mp rfl
  have htrap1q : instrTrapEval q.core.dec = 1#1 := (instrTrapEval_of_stage2 hs2).trans htrapAll
  have hjalr0 : q.core.dec.flow.instr_jalr = 0#1 := by
    have ⟨_, _, _, _, hd_fl, _⟩ := decStage2_eq_all_fields hs2
    rw [hd_fl]; exact illegal_not_jalr w htrapAll
  have hpr1 : q.core.mem.mem_do_prefetch = 1#1 := by rw [hpr, hjalr0]; rfl
  -- Cycle 1 (`t0`): either enters `cpuStateTrap` (`ecall`/`ebreak`) or arms `pcpi_valid = 1`
  obtain ⟨q1, hstep1, hregs1, hact1, htr1, hcs1, hpv1, htc1, hto1, hpcpi1, hall1, hdt1, hmws1,
      hri1, hmrd1, hmwr1⟩ :=
    illegal_ldRs1_step_one cid q shared (envs t0) (readys t0) w hrm.2.2.2.2.1 hcs hrm.2.2.2.1
      (by rw [hpcpi]; exact hmulNone) (Or.inl hmval) (Or.inr ⟨hmst, hpr1⟩) hri hmrd hmwr hdt hs2
      htrap1q hsafe
  rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_ecall_ebreak with hec | hec
  · -- Non-`ecall`/`ebreak` illegal instruction: countdown from `0xf#4` + 1-cycle trap latch
    have htcF : (q.core.exec.pcpi_timeout_counter == 0#4) = false :=
      beq_false_of_ne hrm.2.2.2.2.2.2.1
    simp only [hrm.2.2.2.2.2.2.2, hec, hrm.2.2.2.2.2.1, htcF, QuartzSimp.bv1_zero_ne_zero,
      Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_f,
      bv1_ofBool_t] at hcs1 hpv1 htc1 hto1
    have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
      (instrTrapEval_of_stage2 hall1.toStage2).trans htrapAll
    have hec1 : q1.core.dec.flow.instr_ecall_ebreak = 0#1 := by
      have ⟨_, _, _, _, hd_fl, _⟩ := decStage2_eq_all_fields hs2
      rw [hall1.2.2.2.2.2.2.1, ← hd_fl]; exact hec
    have ⟨k2, hk2, q', hrun2, hrel2⟩ := illegal_timeout_countdown_stream cid
      { pc := core.pc, regs := core.regs, gpioMask := core.gpioMask, eventMask := core.eventMask
      , trapped := true, pendingWb := none }
      shared envs readys w rfl hsafe 15 (t0 + 1) q1 (by rw [htc1]; rfl)
      (by rw [hregs1]; exact hrm.1) (by rw [hregs1]; exact hrm.2.1)
      (by rw [hregs1]; exact hrm.2.2.1) htr1 hcs1 hpv1 hto1 hact1
      (by rw [hpcpi1, hpcpi]; exact hmulNone) hmws1 hri1 hmrd1 hmwr1 hdt1 hall1 htrap1_1 hec1
    refine ⟨1 + k2, t0, t0, q', ?_⟩
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone]; dsimp only
    refine ⟨streamStepContract_of_ldRs1 htrap hcs (by omega) (Nat.le_refl _) (by omega) trivial
      (by rintro ⟨_, h | h⟩ <;> cases h), ?_, hrel2⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; exact hrun2
  · -- `ECALL` / `EBREAK` / `C.EBREAK`: enters `cpuStateTrap` in 1 cycle + 1 cycle trap latch!
    simp only [hec, QuartzSimp.bv1_one_ne_zero, Bool.or_true, ↓reduceIte] at hcs1
    have hnqr1 : FetchNoQuantaRd q1.core.dec :=
      ⟨by rw [hall1.2.1]; exact hsafe.1, by rw [hall1.2.2.1]; exact hsafe.2.1⟩
    obtain ⟨q2, hstep2, hregs2, htr2, hcs2, hnqr2, hmws2, hri2, hmwr2⟩ :=
      trap_step_one cid q1 shared (envs (t0 + 1)) (readys (t0 + 1)) hcs1 hnqr1 hmws1 hri1 hmwr1
    refine ⟨1 + 1, t0, t0, q2, ?_⟩
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone]; dsimp only
    refine ⟨streamStepContract_of_ldRs1 htrap hcs (by decide) (Nat.le_refl _) (by omega) trivial
      (by rintro ⟨_, h | h⟩ <;> cases h), ?_,
      .trapped rfl (by rw [hregs2, hregs1]; exact hrm.1)
        (by rw [hregs2, hregs1]; exact hrm.2.1) (by rw [hregs2, hregs1]; exact hrm.2.2.1)
        htr2 hcs2 hnqr2 hmws2 hri2 hmwr2⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep2

/-- Backwards-compatible projection of `illegal_refines_stepCore_stream_explicit`. -/
theorem illegal_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hdecNone : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = none)
    (hsafe :
      let dec := picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))
      let r1 := dec.decoded_rs1
      let r2 := dec.decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    illegal_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
      hs2 hpcpi hmst hmval hpr hri hmrd hmwr hdt hdecNone hsafe
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Illegal-instruction refinement (`bioDecode = none`) from `CleanBoundary.readyLdRs1` (constant
`env`, `mem_ready = true` corollary of `illegal_refines_stepCore_stream`). -/
theorem illegal_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hdecNone : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = none)
    (hsafe :
      let dec := picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))
      let r1 := dec.decoded_rs1
      let r2 := dec.decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    illegal_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hs2 hpcpi hmst hmval hpr hri hmrd hmwr hdt hdecNone hsafe
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
