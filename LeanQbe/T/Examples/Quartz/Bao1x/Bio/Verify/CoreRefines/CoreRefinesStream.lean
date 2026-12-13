/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec

/-!
# M3 Stream Machinery: Arbitrary Bus Wait States & Per-Cycle Varying Environments
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesStream`)

Provides silicon-realizable stream primitives closing Audit R99 `P1-4` (arbitrary `mem_ready = 0`
wait states across all bus phases) and `P1-5` (arbitrary per-cycle `envs : Nat → BioCoreEnv` with
advancing `core_clk_count` and 1-cycle `quantum` pulses):

1. Exact irrelevance lemmas on `stepPicoCore`:
   - `stepPicoCore_memReady_irrel`: `mem_valid = 0#1` cycles are independent of `memReady`.
   - `stepPicoCore_clkCount_irrel`: non-`cpuStateLdRs1` cycles are independent of `env.clkCount`.
   - `stepPicoCore_quantum_irrel`: non-writeback cycles with `FetchNoQuantaRd` are independent of
     `env.quantum`.
   - `stepPicoCore_env_irrel`: non-read, non-writeback cycles are independent of `env`.
2. `runPicoCoreStream_wait_until_ready`: generic `BusLive` wait-stutter induction skipping any
   finite number of `readys t = false` bus wait cycles while preserving a state invariant `P`.
3. `fetchWb_commit_any_mr`: `fetchWb_commit` generalized to arbitrary `memReady : Bool`.
4. `fetchWait_to_ready_stream`: 7-node fetch DAG convergence under arbitrary `(envs, readys)` with
   `BusLive readys`.
5. `writeback_dispatch_stream`: unified writeback dispatch sampling `(envs tRd).clkCount` at the
   read cycle and `(envs tWb).quantum` at the writeback cycle under arbitrary `readys`.
6. `exec_alu_step_to_fetchWb_any_mr`: ALU `cpuStateExec → cpuStateFetch` step for arbitrary
   `memReady : Bool` and `env : BioCoreEnv`.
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

/-! ## 1. `stepPicoCore` & `BioIsa` Irrelevance Lemmas -/

private theorem bv6_ne20_of_bv5_ne20_s {x : BitVec 5} (h : x ≠ 20#5) :
    ((0#1 ++ x).cast (by decide) : BitVec 6) ≠ 20#6 := by
  intro heq; apply h
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_shiftLeft, Nat.zero_or] at hn
  exact hn

private theorem memCombEval_memReady_irrel (inp : MemCombIn) (r : BitVec 1)
    (hval0 : inp.mem.mem_valid = 0#1) :
    memCombEval { inp with mem_ready := r } = memCombEval { inp with mem_ready := 1#1 } := by
  dsimp only [memCombEval]
  simp only [hval0, QuartzSimp.bv1_zero_ne_zero, Bool.false_and]

private theorem stepMemIfEval_memReady_irrel (inp : StepMemIfIn) (r : BitVec 1)
    (hval0 : inp.mem.mem_valid = 0#1) :
    stepMemIfEval { inp with mem_ready := r } = stepMemIfEval { inp with mem_ready := 1#1 } := by
  dsimp only [stepMemIfEval]
  simp only [hval0, QuartzSimp.bv1_zero_ne_zero, Bool.false_and, QuartzSimp.bv1_one_ne_zero,
    Bool.or_true, ↓reduceIte, ite_self]

/-- On any cycle with `mem_valid = 0#1`, `stepPicoCore` is completely independent of `memReady`. -/
theorem stepPicoCore_memReady_irrel (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (mr : Bool) (hval0 : q.core.mem.mem_valid = 0#1) :
    stepPicoCore cid q shared env mr = stepPicoCore cid q shared env true := by
  rw [stepPicoCore_eq_eval, stepPicoCore_eq_eval]
  have hev : picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr) =
      picoRv32EvalStep q (mkPicoCoreIn cid q shared env true) := by
    let inp1 := mkPicoCoreIn cid q shared env mr
    let inp2 := mkPicoCoreIn cid q shared env true
    let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
    have hmc : memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
        , mem_rdata := inp1.mem_rdata } =
      memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := 1#1
        , mem_rdata := inp1.mem_rdata } :=
      memCombEval_memReady_irrel
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool mr
        , mem_rdata := inp1.mem_rdata }
        (BitVec.ofBool mr) hval0
    dsimp only [picoRv32EvalStep, mkPicoCoreIn]
    dsimp only [inp1, wb, mkPicoCoreIn] at hmc
    have hmem : ∀ (mc : MemCombOut) (nws : BitVec 2) (npr nri nrd nwr : BitVec 1)
        (rdata : BitVec 32),
        stepMemIfEval
          { resetn := 1#1, trap := q.core.exec.trap, mem_ready := BitVec.ofBool mr
          , mem_rdata := rdata, mem := q.core.mem, mc := mc, next_mem_wordsize := nws
          , next_mem_do_prefetch := npr, next_mem_do_rinst := nri
          , next_mem_do_rdata := nrd, next_mem_do_wdata := nwr } =
        stepMemIfEval
          { resetn := 1#1, trap := q.core.exec.trap, mem_ready := 1#1
          , mem_rdata := rdata, mem := q.core.mem, mc := mc, next_mem_wordsize := nws
          , next_mem_do_prefetch := npr, next_mem_do_rinst := nri
          , next_mem_do_rdata := nrd, next_mem_do_wdata := nwr } :=
      fun mc nws npr nri nrd nwr rdata =>
        stepMemIfEval_memReady_irrel
          { resetn := 1#1, trap := q.core.exec.trap, mem_ready := BitVec.ofBool mr
          , mem_rdata := rdata, mem := q.core.mem, mc := mc, next_mem_wordsize := nws
          , next_mem_do_prefetch := npr, next_mem_do_rinst := nri
          , next_mem_do_rdata := nrd, next_mem_do_wdata := nwr }
          (BitVec.ofBool mr) hval0
    rw [bv1_ofBool_t, hmc, hmem]
  dsimp only
  rw [hev]
  have hvalOut : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).2.mem_valid = 0#1 := by
    dsimp only [picoRv32EvalStep]; exact hval0
  dsimp only [applyHwOutToShared]
  simp only [hvalOut, QuartzSimp.bv1_zero_ne_zero, Bool.false_and]

private theorem stepCpuFsmEval_rdata_irrel (inp : StepFsmIn) (r1 r2 : BitVec 32)
    (hnotLd : inp.exec.cpu_state ≠ cpuStateLdRs1) :
    stepCpuFsmEval { inp with cpuregs_rdata1 := r1, cpuregs_rdata2 := r2 } =
      stepCpuFsmEval inp := by
  have hne : (inp.exec.cpu_state == cpuStateLdRs1) = false := beq_false_of_ne hnotLd
  dsimp only [stepCpuFsmEval]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- On any cycle outside `cpuStateLdRs1`, `stepPicoCore` is completely independent of
`env.clkCount`. -/
theorem stepPicoCore_clkCount_irrel (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (c : BitVec 30) (mr : Bool)
    (hnotLd : q.core.exec.cpu_state ≠ cpuStateLdRs1) :
    stepPicoCore cid q shared { env with clkCount := c } mr =
      stepPicoCore cid q shared env mr := by
  rw [stepPicoCore_eq_eval, stepPicoCore_eq_eval]
  have hev : picoRv32EvalStep q (mkPicoCoreIn cid q shared { env with clkCount := c } mr) =
      picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr) := by
    have hfsm : ∀ (r1 r2 r1' r2' : BitVec 32) (it : BitVec 1) (ao : BitVec 32)
        (ao0 md : BitVec 1) (mrw : BitVec 32) (mw : BitVec 1) (mrd : BitVec 32)
        (mwt mry : BitVec 1),
        stepCpuFsmEval
          { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
          , instr_trap := it, alu_out := ao, alu_out_0 := ao0
          , mem_done := md, mem_rdata_word := mrw
          , cpuregs_rdata1 := r1, cpuregs_rdata2 := r2
          , pcpi_mul_wr := mw, pcpi_mul_rd := mrd
          , pcpi_mul_wait := mwt, pcpi_mul_ready := mry } =
        stepCpuFsmEval
          { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
          , instr_trap := it, alu_out := ao, alu_out_0 := ao0
          , mem_done := md, mem_rdata_word := mrw
          , cpuregs_rdata1 := r1', cpuregs_rdata2 := r2'
          , pcpi_mul_wr := mw, pcpi_mul_rd := mrd
          , pcpi_mul_wait := mwt, pcpi_mul_ready := mry } := by
      intro r1 r2 r1' r2' it ao ao0 md mrw mw mrd mwt mry
      exact stepCpuFsmEval_rdata_irrel
        { resetn := 1#1, exec := q.core.exec, dec := q.core.dec, mem := q.core.mem
        , instr_trap := it, alu_out := ao, alu_out_0 := ao0
        , mem_done := md, mem_rdata_word := mrw
        , cpuregs_rdata1 := r1', cpuregs_rdata2 := r2'
        , pcpi_mul_wr := mw, pcpi_mul_rd := mrd
        , pcpi_mul_wait := mwt, pcpi_mul_ready := mry } r1 r2 hnotLd
    dsimp only [picoRv32EvalStep, mkPicoCoreIn, picoRegsBioEvalNext, picoRegsBioEvalOut]
    rw [hfsm]
  dsimp only
  rw [hev]
  rfl

/-- On any non-writeback cycle with `FetchNoQuantaRd q.core.dec`, `stepPicoCore` is completely
independent of `env.quantum`. -/
theorem stepPicoCore_quantum_irrel (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (qt : Bool) (mr : Bool)
    (hnoWb : q.core.exec.cpu_state ≠ cpuStateFetch ∨
      (q.core.exec.latched_store = 0#1 ∧ q.core.exec.latched_branch = 0#1))
    (hnqr : FetchNoQuantaRd q.core.dec) :
    stepPicoCore cid q shared { env with quantum := qt } mr =
      stepPicoCore cid q shared env mr := by
  rw [stepPicoCore_eq_eval, stepPicoCore_eq_eval]
  have hmk : mkPicoCoreIn cid q shared { env with quantum := qt } mr =
      mkPicoCoreIn cid q shared env mr := rfl
  rw [hmk]
  have hwen0 : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).cpuregs_wen =
      0#1 := by
    dsimp only [wbCombEval]
    rcases hnoWb with hne | ⟨hs, hb⟩
    · simp [beq_false_of_ne hne]
    · simp [hs, hb]
  have hqh0 : (picoRv32EvalStep q (mkPicoCoreIn cid q shared env mr)).2.quanta_halt = 0#1 := by
    have ha1 : ((0#1 ++ q.core.dec.decoded_rs1 : BitVec 6) == 20#6) = false := by
      have h := bv6_ne20_of_bv5_ne20_s hnqr.1
      rw [BitVec.cast_eq] at h
      exact beq_false_of_ne h
    have ha2 : ((0#1 ++ q.core.dec.decoded_rs2 : BitVec 6) == 20#6) = false := by
      have h := bv6_ne20_of_bv5_ne20_s hnqr.2
      rw [BitVec.cast_eq] at h
      exact beq_false_of_ne h
    dsimp only [picoRv32EvalStep, picoRegsBioEvalOut, mkPicoCoreIn]
    rw [hwen0]
    dsimp only [wbCombEval]
    simp [BitVec.cast_eq, ha1, ha2]
  dsimp only [hwCoreStall]
  rw [hqh0]
  simp

/-- On any non-read, non-writeback cycle with `FetchNoQuantaRd`, `stepPicoCore` is completely
independent of `env`. -/
theorem stepPicoCore_env_irrel (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env1 env2 : BioCoreEnv) (mr : Bool)
    (hnotLd : q.core.exec.cpu_state ≠ cpuStateLdRs1)
    (hnoWb : q.core.exec.cpu_state ≠ cpuStateFetch ∨
      (q.core.exec.latched_store = 0#1 ∧ q.core.exec.latched_branch = 0#1))
    (hnqr : FetchNoQuantaRd q.core.dec) :
    stepPicoCore cid q shared env1 mr = stepPicoCore cid q shared env2 mr := by
  have h1 := stepPicoCore_clkCount_irrel cid q shared env1 env2.clkCount mr hnotLd
  have h2 := stepPicoCore_quantum_irrel cid q shared { env1 with clkCount := env2.clkCount }
    env2.quantum mr hnoWb hnqr
  have heq : ({ { env1 with clkCount := env2.clkCount } with quantum := env2.quantum } :
      BioCoreEnv) = env2 := by
    cases env2; rfl
  rw [heq] at h2
  exact h1.symm.trans h2.symm

theorem bioRefinableInstr_noQuantaRd {d : DecodedBioInstr}
    (href : bioRefinableInstr d = true) : bioQuantaRd d = false := by
  dsimp only [bioRefinableInstr] at href
  revert href; cases bioQuantaRd d <;> simp

theorem checkReadBlock_env_irrel (core : BioCoreState) (shared : BioSharedState)
    (env1 env2 : BioCoreEnv) {d : DecodedBioInstr} (hnq : bioQuantaRd d = false) :
    checkReadBlock core shared env1 d = checkReadBlock core shared env2 d := by
  dsimp only [checkReadBlock]; rw [hnq]; rfl

theorem buildKrakenEvalRegs_quantum_irrel (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env1 env2 : BioCoreEnv) (d : DecodedBioInstr)
    (hclk : env1.clkCount = env2.clkCount) :
    buildKrakenEvalRegs cid core shared env1 d = buildKrakenEvalRegs cid core shared env2 d := by
  have hread : ∀ r, readBioReg cid core shared env1 r = readBioReg cid core shared env2 r := by
    intro r; cases r <;> first | rfl | (dsimp only [readBioReg]; rw [hclk])
  dsimp only [buildKrakenEvalRegs]; rw [hread d.raddr1, hread d.raddr2]

theorem checkWriteBlock_clkCount_irrel (shared : BioSharedState) (env1 env2 : BioCoreEnv)
    (rd : Reg) (hqt : env1.quantum = env2.quantum) :
    checkWriteBlock shared env1 rd = checkWriteBlock shared env2 rd := by
  cases rd <;> simp [checkWriteBlock, hqt]

/-! ## 2. Generic `BusLive` Wait-Until-Ready Induction -/

/-- Under `BusLive readys`, any invariant `P` preserved by `memReady = false` wait stutters
advances in `d ≥ 0` cycles to a state `qR` satisfying `P qR ∧ readys (t0 + d) = true` with
`shared` untouched. -/
theorem runPicoCoreStream_wait_until_ready (cid : CoreId) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (hlive : BusLive readys)
    (P : PicoRv32State → Prop)
    (hstut : ∀ (q : PicoRv32State) (t : Nat), P q → readys t = false →
      ∃ q', stepPicoCore cid q shared (envs t) false = (q', shared) ∧ P q')
    (q0 : PicoRv32State) (t0 : Nat) (hP0 : P q0) :
    ∃ (d : Nat) (qR : PicoRv32State),
      runPicoCoreStream cid q0 shared envs readys t0 d = (qR, shared) ∧
      P qR ∧ readys (t0 + d) = true := by
  obtain ⟨n, hn⟩ := hlive t0
  induction n generalizing q0 t0 with
  | zero =>
    exact ⟨0, q0, rfl, hP0, hn⟩
  | succ m ih =>
    cases hr : readys t0 with
    | true =>
      exact ⟨0, q0, rfl, hP0, hr⟩
    | false =>
      obtain ⟨q1, hstep, hP1⟩ := hstut q0 t0 hP0 hr
      have hn' : readys ((t0 + 1) + m) = true := by
        have : (t0 + 1) + m = t0 + (m + 1) := by omega
        rw [this]; exact hn
      obtain ⟨d, qR, hrun, hPR, hR⟩ := ih q1 (t0 + 1) hP1 hn'
      refine ⟨1 + d, qR, ?_, hPR, ?_⟩
      · rw [runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep]; exact hrun
      · have : t0 + (1 + d) = t0 + 1 + d := by omega
        rw [this]; exact hR

/-! ## 3. Writeback Commit for Arbitrary `memReady : Bool` (`fetchWb_commit_any_mr`) -/

private theorem bv32_bit1_extract_s (pc : BitVec 32) :
    ((pc.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc.getLsbD 1 := by
  have hb : (pc.extractLsb' 1 31).extractLsb' 0 1 = BitVec.ofBool (pc.getLsbD 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  rw [hb]; cases pc.getLsbD 1 <;> rfl

/-- Generalized writeback commit: when `checkWriteBlock shared env rd = none`, one cycle of
`stepPicoCore cid q shared env mr` commits `applyDeviceWrite core shared rd wdata` and lands in
`CleanBoundary` at `nextPc` for **any** `mr : Bool` (both `true` and `false`!). -/
theorem fetchWb_commit_any_mr (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool) (rd : Reg) (wdata nextPc : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : q.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid shared nextPc)
    (hunblk : checkWriteBlock shared env rd = none) :
    let (core1, shared1) := applyDeviceWrite core shared rd wdata
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared1) ∧
      CleanBoundary cid q' { core1 with pc := nextPc, pendingWb := none } shared1 := by
  cases mr with
  | true =>
    exact fetchWb_commit cid q core shared env rd wdata nextPc hrm hcs hnqr hwb hnqrNext hunblk
  | false =>
    cases hwb with
    | jal hst1 hbr hrd hval hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
      rw [stepPicoCore_memReady_irrel cid q shared env false hmval]
      exact fetchWb_commit cid q core shared env rd wdata nextPc hrm hcs hnqr
        (.jal hst1 hbr hrd hval hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt)
        hnqrNext hunblk
    | jalr hst1 hbr hsa hrd hval htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
      rw [stepPicoCore_memReady_irrel cid q shared env false hmval]
      exact fetchWb_commit cid q core shared env rd wdata nextPc hrm hcs hnqr
        (.jalr hst1 hbr hsa hrd hval htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt)
        hnqrNext hunblk
    | normal hst1 hbr hrd hval hnpc heven hfmi =>
      have hwb0 : FetchWbState cid shared q rd wdata nextPc :=
        .normal hst1 hbr hrd hval hnpc heven hfmi
      cases hfmi with
      | idle _ hmval _ _ _ _ _ _
      | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _
      | prefetchedRaw _ _ hmval _ _ _ _ _ _ _ _
      | prefetchedStage1 _ hmval _ _ _ _ _ _ _ _ _ _ _
      | prefetchedStage2 _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
        rw [stepPicoCore_memReady_irrel cid q shared env false hmval]
        exact fetchWb_commit cid q core shared env rd wdata nextPc hrm hcs hnqr hwb0 hnqrNext hunblk
      | fetching1 hmst hmval hins hri hrd0 hwr0 hsec hfw haddr hdt hcl hnophw =>
        let inp := mkPicoCoreIn cid q shared env false
        let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
        let regsIn : PicoRegsBioIn :=
          { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
          , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
          , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
          , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
          , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
          , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
          , core_id := inp.core_id, clk_count := inp.clk_count }
        have ⟨hwen, _, _, hwa, hwd⟩ := wbComb_of_fetchWbState cid shared q rd wdata nextPc hcs hwb0
        have ⟨hst, hfrd⟩ := fetchWb_stall_eq cid q shared env false rd wdata nextPc hcs hnqr hwb0
        rw [hunblk] at hst; dsimp only [Option.isSome] at hst
        have hmem_no_w : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
            !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
            (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && false) = false := by simp
        have ⟨hregs', hgm', hem', hsh'⟩ := picoRegsBio_write_eq_applyDeviceWrite core shared
          q.cpuregs regsIn rd wdata hrm.1 hrm.2.1 hrm.2.2.1 rfl hwen hwa hwd
        have hstep : stepPicoCore cid q shared env false =
            ((picoRv32EvalStep q inp).1, (applyDeviceWrite core shared rd wdata).2) := by
          rw [stepPicoCore_eq_eval]
          change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q
            else (picoRv32EvalStep q inp).1,
            applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
              (hwCoreStall shared env (picoRv32EvalStep q inp).2) false) = _
          rw [hst]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [applyHwOutToShared_no_bus_write cid shared _ false hmem_no_w, hfrd,
            popMaskedFifos_zero, applyHwWriteOutputsFromCore_eq_regsOut]
          exact congrArg (Prod.mk _) hsh'
        have hpc_eq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
        have hpc_lo : ((nextPc.extractLsb' 1 31 ++ 0#1).cast (by decide) : BitVec 32) = nextPc :=
          bv32_even_hi_lo heven
        have hp := picoRv32EvalStep_fetch_proj cid q shared env false hcs hrm.2.2.2.2.2.1
          hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
        rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
          hpcpi', hdec', hmem'⟩
        have hwb_np : wb.next_pc_hi = nextPc.extractLsb' 1 31 := by
          dsimp only [wb, wbCombEval]; rw [hbr, hnpc]; simp
        have hbit1 := bv32_bit1_extract_s nextPc
        have huseF : (nextPc[1] && (q.core.mem.prefetched_high_word != 0#1)) = false := by
          rw [← BitVec.getLsbD_eq_getElem]
          cases hp1 : nextPc.getLsbD 1
          · rfl
          · simp [hnophw hp1]
        let mc := memCombEval
          { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
          , mem_rdata := inp.mem_rdata }
        have hmc : mc.clear_prefetched_high_word = 0#1 ∧
            mc.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1) ∧
            mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
            mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
          dsimp only [mc, memCombEval]; rw [hbr, hwb_np, hbit1]
          rcases hcl with hc | hc <;>
            simp [hc, hmst, hmval, hri, hrd0, hwr0, hsec, hfw, huseF, bv2_eq_10, bv2_eq_13,
              bv2_ne_10]
        rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
        dsimp only [mc, wb, inp] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
        refine ⟨(picoRv32EvalStep q inp).1, hstep, .fetchWait
          ⟨hregs', hgm', hem', hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_⟩
        · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
        · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
        · rw [hnpc']; dsimp only [fsmFetchEval]; rw [hdt, hbr, hnpc, hpc_lo, hpc_eq]; rfl
        · rw [hmem', hdec', hpcpi']
          dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
          simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
          simp only [hbr, hrm.2.2.2.2.1, hmst, hmval, hins, hri, hrd0, hwr0, hsec, hfw, hdt,
            hpc_eq, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
            QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
            Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, ite_self]
          exact FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl rfl haddr rfl (Or.inr rfl) hnophw
        · rw [hdec']
          dsimp only [FetchNoQuantaRd, stepDecodeEval]
          simp only [hc4]
          simp only [hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          exact hnqr
      | fetching2 h1 h32 hmst hmval hins hri hrd0 hwr0 hsec haddr hbuf hcl hdt =>
        let inp := mkPicoCoreIn cid q shared env false
        let wb := wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }
        let regsIn : PicoRegsBioIn :=
          { reset_n := 1#1, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
          , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
          , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
          , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
          , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
          , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
          , core_id := inp.core_id, clk_count := inp.clk_count }
        have ⟨hwen, _, _, hwa, hwd⟩ := wbComb_of_fetchWbState cid shared q rd wdata nextPc hcs hwb0
        have ⟨hst, hfrd⟩ := fetchWb_stall_eq cid q shared env false rd wdata nextPc hcs hnqr hwb0
        rw [hunblk] at hst; dsimp only [Option.isSome] at hst
        have hmem_no_w : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
            !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
            (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && false) = false := by simp
        have ⟨hregs', hgm', hem', hsh'⟩ := picoRegsBio_write_eq_applyDeviceWrite core shared
          q.cpuregs regsIn rd wdata hrm.1 hrm.2.1 hrm.2.2.1 rfl hwen hwa hwd
        have hstep : stepPicoCore cid q shared env false =
            ((picoRv32EvalStep q inp).1, (applyDeviceWrite core shared rd wdata).2) := by
          rw [stepPicoCore_eq_eval]
          change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q
            else (picoRv32EvalStep q inp).1,
            applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
              (hwCoreStall shared env (picoRv32EvalStep q inp).2) false) = _
          rw [hst]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [applyHwOutToShared_no_bus_write cid shared _ false hmem_no_w, hfrd,
            popMaskedFifos_zero, applyHwWriteOutputsFromCore_eq_regsOut]
          exact congrArg (Prod.mk _) hsh'
        have hpc_eq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
        have hpc_lo : ((nextPc.extractLsb' 1 31 ++ 0#1).cast (by decide) : BitVec 32) = nextPc :=
          bv32_even_hi_lo heven
        have hp := picoRv32EvalStep_fetch_proj cid q shared env false hcs hrm.2.2.2.2.2.1
          hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
        rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
          hpcpi', hdec', hmem'⟩
        have hwb_np : wb.next_pc_hi = nextPc.extractLsb' 1 31 := by
          dsimp only [wb, wbCombEval]; rw [hbr, hnpc]; simp
        let mc := memCombEval
          { resetn := 1#1, mem := q.core.mem, next_pc_hi := wb.next_pc_hi
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
          , mem_rdata := inp.mem_rdata }
        have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
            mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
            mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
          dsimp only [mc, memCombEval]; rw [hbr, hwb_np]
          rcases hcl with hc | hc <;>
            simp [hc, hmst, hmval, hri, hrd0, hwr0, hsec, bv2_eq_10, bv2_eq_13, bv2_ne_10]
        rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
        dsimp only [mc, wb, inp] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
        have hmeq : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2 nextPc :=
          instrMemEqAt_of_all cid
            (fun a => bioReadWord32_applyDeviceWrite cid core shared rd wdata a)
            nextPc
        refine ⟨(picoRv32EvalStep q inp).1, hstep, .fetchWait
          ⟨hregs', hgm', hem', hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_⟩
        · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
        · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
        · rw [hnpc']; dsimp only [fsmFetchEval]; rw [hdt, hbr, hnpc, hpc_lo, hpc_eq]; rfl
        · rw [hmem', hdec', hpcpi']
          dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
          simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
          simp only [hbr, hrm.2.2.2.2.1, hmst, hmval, hins, hri, hrd0, hwr0, hsec, hdt, hpc_eq,
            bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
            QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.and_true,
            Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          exact fetchMemInv_of_mem hmeq
            (FetchMemInv.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl haddr hbuf (Or.inr rfl) rfl)
        · rw [hdec']
          dsimp only [FetchNoQuantaRd, stepDecodeEval]
          simp only [hc4]
          simp only [hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          exact hnqr

/-! ## 4. 7-Node Fetch DAG Under Arbitrary `(envs, readys)` (`fetchWait_to_ready_stream`) -/

/-- One `memReady = false` wait cycle in `CleanBoundary.fetchWait` (`fetching1`/`fetching2`)
preserves `fetchWait`, `mem_valid = 1#1 ∧ mem_instr = 1#1`, and `fetchRank` for any `env`. -/
theorem fetchWait_wait_stutter_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env false = (q', shared) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateFetch ∧
      q'.core.exec.latched_store = 0#1 ∧
      q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
      FetchMemInv cid shared (core.pc &&& ~~~1#32)
        q'.core.mem q'.core.dec q'.core.exec.pcpi_insn ∧
      FetchNoQuantaRd q'.core.dec ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      fetchRank q'.core.mem q'.core.dec = fetchRank q.core.mem q.core.dec := by
  obtain ⟨q', hstep, hcb'⟩ :=
    stepPicoCore_wait_stutter cid q core shared env hrm hcs hst hbr hnpc hfmi hnqr hbus
  have hdt_mst : q.core.dec.decoder_trigger = 0#1 ∧ q.core.mem.mem_state = 1#2 ∧
      (((core.pc &&& ~~~1#32).getLsbD 1 = true → q.core.mem.prefetched_high_word = 0#1) ∨
       q.core.mem.mem_la_secondword = 1#1) := by
    cases hfmi with
    | idle _ hval _ _ _ _ _ _
    | phwPending _ _ hval _ _ _ _ _ _ _ _ _ _ _
    | prefetchedRaw _ _ hval _ _ _ _ _ _ _ _
    | prefetchedStage1 _ hval _ _ _ _ _ _ _ _ _ _ _
    | prefetchedStage2 _ hval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hval.symm.trans hbus.1) (by decide)
    | fetching1 hmst _ _ _ _ _ _ _ _ hdt _ hnophw => exact ⟨hdt, hmst, Or.inl hnophw⟩
    | fetching2 _ _ hmst _ _ _ _ _ hsec _ _ _ hdt => exact ⟨hdt, hmst, Or.inr hsec⟩
  rcases hdt_mst with ⟨hdt, hmst, hnoUse⟩
  have hq'Eq : q' = (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1 :=
    (Prod.mk.inj (hstep.symm.trans
      (fetchWait_step_no_shared cid q shared env (core.pc &&& ~~~1#32) false hcs hst hbr hfmi
        hnqr).1)).1
  have hwbNp : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      (core.pc &&& ~~~1#32).extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hst, hbr, hnpc]; rfl
  have hmcXfer : ∀ mr : BitVec 32, (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := mr }).mem_xfer = 0#1 := by
    intro mr; dsimp only [memCombEval]; rw [hbr, hwbNp, bv1_ofBool_f]
    rcases hnoUse with hnophw | hsec
    · rw [bv32_bit1_extract_s]
      cases hp1 : (core.pc &&& ~~~1#32).getLsbD 1
      · simp
      · simp [hnophw hp1]
    · simp [hsec]
  have hmcDone : ∀ mr : BitVec 32, (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := mr }).mem_done = 0#1 := by
    intro mr; dsimp only [memCombEval]; rw [hbr, hwbNp, bv1_ofBool_f]
    rcases hnoUse with hnophw | hsec
    · rw [bv32_bit1_extract_s]
      cases hp1 : (core.pc &&& ~~~1#32).getLsbD 1
      · simp [hmst]
      · simp [hmst, hnophw hp1]
    · simp [hmst, hsec]
  have hcs' : q'.core.exec.cpu_state = cpuStateFetch := by
    rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
    dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
  have hst' : q'.core.exec.latched_store = 0#1 := by
    rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
  have hbr' : q'.core.exec.latched_branch = 0#1 := by
    rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
    dsimp only [fsmFetchEval]; rw [hdt]; rfl
  have hv' : q'.core.mem.mem_valid = 1#1 := by
    rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
    rw [hmcXfer, hrm.2.2.2.2.1, hmst, hbus.1]; simp
  have hi' : q'.core.mem.mem_instr = 1#1 := by
    rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
    rw [hrm.2.2.2.2.1, hmst, hbus.2]; simp
  have hrank' : fetchRank q'.core.mem q'.core.dec = fetchRank q.core.mem q.core.dec := by
    have hms' : q'.core.mem.mem_state = 1#2 := by
      rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
      rw [hmcXfer, hrm.2.2.2.2.1, hmst]; simp
    have hsec' : q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
      rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
      rw [hmcXfer, hrm.2.2.2.2.1, hmst]; simp
    have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
      rw [hq'Eq]; dsimp only [picoRv32EvalStep]
      rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
      dsimp only [stepDecodeEval, mkPicoCoreIn]
      rw [hmcDone _]; simp
    dsimp only [fetchRank]; rw [hdt, hdt', hmst, hms', hsec']; simp
  cases hcb' with
  | fetchWait hrm' hcs'' hst'' hbr'' hnpc' hfmi' hnqr' =>
    exact ⟨q', hstep, hrm', hcs'', hst'', hbr'', hnpc', hfmi', hnqr', hv', hi', hrank'⟩
  | readyLdRs1 _ hcs'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hcs'] at hcs''; exact absurd hcs'' (by decide)
  | readyJal _ _ hbr'' _ _ _ _ =>
    rw [hbr'] at hbr''; exact absurd hbr'' (by decide)
  | stalledPureWb _ _ _ _ _ _ _ _ _ hwb' =>
    cases hwb' with
    | normal hst'' _ _ _ _ _ _ => rw [hst'] at hst''; exact absurd hst'' (by decide)
    | jal _ hbr'' _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hbr'] at hbr''; exact absurd hbr'' (by decide)
    | jalr hst'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst'] at hst''; exact absurd hst'' (by decide)

/-- Every `CleanBoundary.fetchWait` state advances under arbitrary per-cycle `envs` and any
`BusLive` `readys` stream (with arbitrary `mem_ready = false` wait states on `fetching1` and
`fetching2`) in `k > 0` cycles (with zero shared-state change) to either `CleanBoundary.readyLdRs1`
or `CleanBoundary.readyJal`. -/
theorem fetchWait_to_ready_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32)) :
    ∃ k : Nat, ∃ q' : PicoRv32State,
      0 < k ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      CleanBoundary cid q' core shared ∧
      (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
        (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) := by
  suffices h : ∀ bound : Nat, ∀ (q : PicoRv32State) (t : Nat),
      fetchRank q.core.mem q.core.dec ≤ bound →
      RegsAndMulInv q core →
      q.core.exec.cpu_state = cpuStateFetch →
      q.core.exec.latched_store = 0#1 →
      q.core.exec.latched_branch = 0#1 →
      q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 →
      FetchMemInv cid shared (core.pc &&& ~~~1#32) q.core.mem q.core.dec q.core.exec.pcpi_insn →
      FetchNoQuantaRd q.core.dec →
      ∃ k : Nat, ∃ q' : PicoRv32State,
        0 < k ∧
        runPicoCoreStream cid q shared envs readys t k = (q', shared) ∧
        CleanBoundary cid q' core shared ∧
        (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) from
    h (fetchRank q.core.mem q.core.dec) q t0 (Nat.le_refl _) hrm hcs hst hbr hnpc hfmi hnqr
  intro bound
  induction bound with
  | zero =>
    intro q t hle hrm hcs hst hbr hnpc hfmi hnqr
    have hval0 : q.core.mem.mem_valid = 0#1 := by
      cases hfmi with
      | idle _ hv _ _ _ _ _ _
      | phwPending _ _ hv _ _ _ _ _ _ _ _ _ _ _
      | prefetchedRaw _ _ hv _ _ _ _ _ _ _ _
      | prefetchedStage1 _ hv _ _ _ _ _ _ _ _ _ _ _
      | prefetchedStage2 _ hv _ _ _ _ _ _ _ _ _ _ _ => exact hv
      | fetching1 hmst _ _ _ _ _ hsec _ _ hdt _ _ =>
        dsimp only [fetchRank] at hle
        rw [hdt, hmst, hsec] at hle
        simp at hle
      | fetching2 _ _ hmst _ _ _ _ _ hsec _ _ _ hdt =>
        dsimp only [fetchRank] at hle
        rw [hdt, hmst, hsec] at hle
        simp at hle
    have hstep1 : stepPicoCore cid q shared (envs t) (readys t) =
        ((picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t) true)).1, shared) ∧
        (picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t) true)).1.cpuregs = q.cpuregs := by
      rw [stepPicoCore_memReady_irrel cid q shared (envs t) (readys t) hval0]
      exact fetchWait_step_no_shared cid q shared (envs t) (core.pc &&& ~~~1#32) true hcs hst hbr
        hfmi hnqr
    have hadv := fetchMem_advance_one cid q shared (envs t) (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcs hbr hrm.2.2.2.2.1 hnpc hrm.2.2.2.1 hrm.2.2.2.2.2.1
      hrm.2.2.2.2.2.2.1 hfmi
    have hpost := fetchAdvancePost_to_cleanBoundary cid q
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t) true)).1 core shared
      (by rw [hstep1.2]; exact hrm.1) (by rw [hstep1.2]; exact hrm.2.1)
      (by rw [hstep1.2]; exact hrm.2.2.1) hnqr hnqrPc hfmi hadv
    rcases hpost with ⟨hlt, _, _⟩ | ⟨_, hcb, hst'⟩
    · omega
    · exact ⟨1, _, by decide, hstep1.1, hcb, hst'⟩
  | succ m ih =>
    intro q t hle hrm hcs hst hbr hnpc hfmi hnqr
    -- Skip any `readys = false` wait cycles if currently in `fetching1`/`fetching2`, else `d = 0`
    have hready : ∃ (d : Nat) (qR : PicoRv32State),
        runPicoCoreStream cid q shared envs readys t d = (qR, shared) ∧
        RegsAndMulInv qR core ∧
        qR.core.exec.cpu_state = cpuStateFetch ∧
        qR.core.exec.latched_store = 0#1 ∧
        qR.core.exec.latched_branch = 0#1 ∧
        qR.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
        FetchMemInv cid shared (core.pc &&& ~~~1#32)
          qR.core.mem qR.core.dec qR.core.exec.pcpi_insn ∧
        FetchNoQuantaRd qR.core.dec ∧
        fetchRank qR.core.mem qR.core.dec ≤ m + 1 ∧
        (qR.core.mem.mem_valid = 0#1 ∨ readys (t + d) = true) := by
      cases hv : q.core.mem.mem_valid with
      | _ =>
        by_cases hv0 : q.core.mem.mem_valid = 0#1
        · exact ⟨0, q, rfl, hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hle, Or.inl hv0⟩
        · have hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1 := by
            cases hfmi with
            | idle _ h0 _ _ _ _ _ _
            | phwPending _ _ h0 _ _ _ _ _ _ _ _ _ _ _
            | prefetchedRaw _ _ h0 _ _ _ _ _ _ _ _
            | prefetchedStage1 _ h0 _ _ _ _ _ _ _ _ _ _ _
            | prefetchedStage2 _ h0 _ _ _ _ _ _ _ _ _ _ _ => exact absurd h0 hv0
            | fetching1 _ h1 hins _ _ _ _ _ _ _ _ _ => exact ⟨h1, hins⟩
            | fetching2 _ _ _ h1 hins _ _ _ _ _ _ _ _ => exact ⟨h1, hins⟩
          let P : PicoRv32State → Prop := fun qx =>
            RegsAndMulInv qx core ∧ qx.core.exec.cpu_state = cpuStateFetch ∧
            qx.core.exec.latched_store = 0#1 ∧ qx.core.exec.latched_branch = 0#1 ∧
            qx.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
            FetchMemInv cid shared (core.pc &&& ~~~1#32)
              qx.core.mem qx.core.dec qx.core.exec.pcpi_insn ∧
            FetchNoQuantaRd qx.core.dec ∧
            qx.core.mem.mem_valid = 1#1 ∧ qx.core.mem.mem_instr = 1#1 ∧
            fetchRank qx.core.mem qx.core.dec ≤ m + 1
          obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs
            readys hlive P
            (fun qx tx hPx _ => by
              rcases hPx with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
              obtain ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', hrk⟩ :=
                fetchWait_wait_stutter_stream cid qx core shared (envs tx) r1 r2 r3 r4 r5 r6 r7
                  ⟨r8, r9⟩
              exact ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', by rw [hrk]; exact r10⟩)
            q t ⟨hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hbus.1, hbus.2, hle⟩
          rcases hPR with ⟨r1, r2, r3, r4, r5, r6, r7, _, _, r10⟩
          exact ⟨d, qR, hrunD, r1, r2, r3, r4, r5, r6, r7, r10, Or.inr hR⟩
    rcases hready with ⟨d, qR, hrunD, hrmR, hcsR, hstR, hbrR, hnpcR, hfmiR, hnqrR, hleR, hvr⟩
    have hstep1 : stepPicoCore cid qR shared (envs (t + d)) (readys (t + d)) =
        ((picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1, shared) ∧
        (picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1.cpuregs =
          qR.cpuregs := by
      rcases hvr with hv0 | hrt
      · rw [stepPicoCore_memReady_irrel cid qR shared (envs (t + d)) (readys (t + d)) hv0]
        exact fetchWait_step_no_shared cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32) true
          hcsR hstR hbrR hfmiR hnqrR
      · rw [hrt]
        exact fetchWait_step_no_shared cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32) true
          hcsR hstR hbrR hfmiR hnqrR
    let q1 := (picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1
    have hadv := fetchMem_advance_one cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcsR hbrR hrmR.2.2.2.2.1 hnpcR hrmR.2.2.2.1 hrmR.2.2.2.2.2.1
      hrmR.2.2.2.2.2.2.1 hfmiR
    have hpost := fetchAdvancePost_to_cleanBoundary cid qR q1 core shared
      (by rw [hstep1.2]; exact hrmR.1) (by rw [hstep1.2]; exact hrmR.2.1)
      (by rw [hstep1.2]; exact hrmR.2.2.1) hnqrR hnqrPc hfmiR hadv
    rcases hpost with ⟨_, _, hlt, hcs1, hst1, hbr1, hnpc1, hfmi1, hnqr1, hrm1⟩ | ⟨_, hcb1, hst1⟩
    · obtain ⟨k2, q', hk2, hrun2, hcb', hst'⟩ :=
        ih q1 (t + d + 1) (by omega) hrm1 hcs1 hst1 hbr1 hnpc1 hfmi1 hnqr1
      refine ⟨d + 1 + k2, q', by omega, ?_, hcb', hst'⟩
      rw [runPicoCoreStream_add, runPicoCoreStream_add, hrunD]
      dsimp only
      rw [runPicoCoreStream_one, hstep1.1]
      exact hrun2
    · refine ⟨d + 1, q1, by omega, ?_, hcb1, hst1⟩
      rw [runPicoCoreStream_add, hrunD]
      dsimp only
      rw [runPicoCoreStream_one, hstep1.1]

/-! ## 5. Unified Stream Writeback Dispatch & Explicit Timing Contract -/

/-- `q` is parked at a writeback/JAL commit boundary (`cpu_state = cpuStateFetch` with
`latched_store = 1 ∨ latched_branch = 1`), i.e., `pendingWb`, `stalledPureWb`, or `readyJal`. -/
@[expose] def CoreAtWbCommit (q : PicoRv32State) : Prop :=
  q.core.exec.cpu_state = cpuStateFetch ∧
  (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)

/-- Exact post-step hardware boundary after any blocked architectural step:
- writeback blocks (`.blocked .quantum`, `.blocked (.fifoFull _)`, `.blockedWriteback _`) land
  at `CoreAtWbCommit q'` (next step takes exact `k = 1, tRd = t0, tWb = t0`);
- read blocks (`.blocked (.fifoEmpty _)`, `.blocked .eventWait`) land at
  `q'.core.exec.cpu_state = cpuStateLdRs1` (next step reads at `tRd = t0`). -/
@[expose, reducible] def BlockBoundaryPost (status : StepStatus) (q' : PicoRv32State) : Prop :=
  match status with
  | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => CoreAtWbCommit q'
  | .blocked (.fifoEmpty _) | .blocked .event => q'.core.exec.cpu_state = cpuStateLdRs1
  | _ => True

/-- Explicit per-step timing, sampling, and post-block boundary contract (closing R2 M2 & R3 M5). -/
@[expose, reducible] def StreamStepContract (q q' : PicoRv32State) (core : BioCoreState)
    (status : StepStatus) (t0 k tRd tWb : Nat) : Prop :=
  k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
  ((core.trapped = true ∨ CoreAtWbCommit q) → k = 1 ∧ tRd = t0 ∧ tWb = t0) ∧
  (q.core.exec.cpu_state = cpuStateLdRs1 → tRd = t0) ∧
  BlockBoundaryPost status q' ∧
  ((∃ r, status = .blocked r ∨ status = .blockedWriteback r) → tWb = t0 + k - 1)

theorem streamStepContract_of_ldRs1 {q q' : PicoRv32State} {core : BioCoreState}
    {status : StepStatus} {t0 k tWb : Nat}
    (htrap : core.trapped = false) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hk : k ≥ 1) (hlo : t0 ≤ tWb) (hhi : tWb < t0 + k)
    (hbp : BlockBoundaryPost status q')
    (hblk : (∃ r, status = .blocked r ∨ status = .blockedWriteback r) → tWb = t0 + k - 1) :
    StreamStepContract q q' core status t0 k t0 tWb :=
  ⟨hk, Nat.le_refl _, hlo, hhi,
   fun h => by
     rcases h with h | ⟨hc, _⟩
     · rw [htrap] at h; cases h
     · rw [hcs] at hc; exact absurd hc (by decide),
   fun _ => rfl, hbp, hblk⟩

theorem streamStepContract_of_one {q q' : PicoRv32State} {core : BioCoreState}
    {status : StepStatus} {t0 : Nat} (hbp : BlockBoundaryPost status q') :
    StreamStepContract q q' core status t0 1 t0 t0 :=
  ⟨by decide, Nat.le_refl _, Nat.le_refl _, by omega, fun _ => ⟨rfl, rfl, rfl⟩,
   fun _ => rfl, hbp, fun _ => by omega⟩

theorem fetchWbState_coreAtWbCommit {cid shared q rd wdata nextPc}
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hwb : FetchWbState cid shared q rd wdata nextPc) :
    CoreAtWbCommit q := by
  refine ⟨hcs, ?_⟩
  cases hwb with
  | normal hst _ _ _ _ _ _ => exact Or.inl hst
  | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr hbr
  | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inl hst

theorem blockBoundaryPost_of_checkWriteBlock {sh env rd reason q'}
    (hblk : checkWriteBlock sh env rd = some reason)
    (hwb : CoreAtWbCommit q') :
    BlockBoundaryPost (.blocked reason) q' := by
  cases rd <;> simp [checkWriteBlock] at hblk
  all_goals (rcases hblk with ⟨_, rfl⟩; exact hwb)

theorem blockBoundaryPost_of_checkReadBlock {core sh env d reason q'}
    (hnq : bioQuantaRd d = false)
    (hblk : checkReadBlock core sh env d = some reason)
    (hcs : q'.core.exec.cpu_state = cpuStateLdRs1) :
    BlockBoundaryPost (.blocked reason) q' := by
  dsimp only [checkReadBlock] at hblk
  rw [hnq] at hblk; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hblk
  cases hf : firstEmptyFifo sh (bioFifoRdMask d) with
  | some fid => rw [hf] at hblk; cases hblk; exact hcs
  | none =>
    rw [hf] at hblk; dsimp only at hblk
    split at hblk <;> cases hblk; exact hcs

/-- Strengthened stream writeback dispatch exposing `k = kPre + 1` (`tWb = t0 + k - 1`) and
`BlockBoundaryPost status q'` (proving writeback stalls land in `CoreAtWbCommit q'`). -/
theorem writeback_dispatch_stream_explicit (cid : CoreId) (q q2 : PicoRv32State)
    (core : BioCoreState) (shared sh1 : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 tRd : Nat)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32} {wbVal? : Option (BitVec 32)}
    {kPre : Nat}
    (_hkPre : kPre ≥ 1) (htRdLo : t0 ≤ tRd) (htRdHi : tRd < t0 + kPre)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared (envs tRd) d = none)
    (hsh1 : sh1 = popMaskedFifos shared (bioFifoRdMask d))
    (hrun : runPicoCoreStream cid q shared envs readys t0 kPre = (q2, sh1))
    (hrm2 : RegsAndMulInv q2 core)
    (hcs2 : q2.core.exec.cpu_state = cpuStateFetch)
    (hnqr2 : FetchNoQuantaRd q2.core.dec)
    (hwb2 : FetchWbState cid sh1 q2 rd wdata nextPc)
    (hdpNow : execBioDatapath cid sh1 (buildKrakenEvalRegs cid core shared (envs tRd) d)
      (core.pc &&& ~~~1#32) d = some (nextPc, wbVal?, sh1))
    (hrdMatch : (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ wbVal? = some wdata))
    (hnpcGuard : q2.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
          (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh')) :
    let tWb := t0 + kPre
    let stepEnv : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let (core', shared', status) := stepCore cid core shared stepEnv
    ∃ (k : Nat) (q' : PicoRv32State),
      k = kPre + 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      BlockBoundaryPost status q' ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let tWb := t0 + kPre
  let stepEnv : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
  have hcrbStep : checkReadBlock core shared stepEnv d = none := by
    rw [checkReadBlock_env_irrel core shared stepEnv (envs tRd) (bioRefinableInstr_noQuantaRd href)]
    exact hcrb
  have hdpStep : execBioDatapath cid sh1 (buildKrakenEvalRegs cid core shared stepEnv d)
      (core.pc &&& ~~~1#32) d = some (nextPc, wbVal?, sh1) := by
    rw [buildKrakenEvalRegs_quantum_irrel cid core shared stepEnv (envs tRd) d rfl]
    exact hdpNow
  have hnqrNextSh1 : q2.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid sh1 nextPc := by
    intro hbr0
    rw [hnpcGuard hbr0]
    have hmeq : InstrMemEqAt cid shared sh1 ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) :=
      instrMemEqAt_of_all cid
        (fun a => by rw [hsh1]; exact bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a) _
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq]; exact hnqrNext
  dsimp only [stepCore]
  rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]; dsimp only
  rw [hcrbStep]; dsimp only
  rw [← hsh1, hdpStep]
  rcases hrdMatch with ⟨hrdN, rfl⟩ | ⟨hrdS, hwbS⟩
  · rw [hrdN]; dsimp only
    have hcommit := fetchWb_commit_any_mr cid q2 core sh1 (envs tWb) (readys tWb) .x0 wdata nextPc
      hrm2 hcs2 hnqr2 hwb2 hnqrNextSh1 rfl
    obtain ⟨q3, hstep3, hcb3⟩ := hcommit
    refine ⟨kPre + 1, q3, rfl, htRdLo, by omega, by omega, trivial, ?_, .clean rfl rfl ?_⟩
    · rw [runPicoCoreStream_add, hrun]; dsimp only; rw [runPicoCoreStream_one]; exact hstep3
    · have hcb3' : CleanBoundary cid q3
          { core with pc := nextPc, pendingWb := none } sh1 := hcb3
      have heqC : ({ core with pc := nextPc, pendingWb := none } : BioCoreState) =
          { pc := nextPc, regs := core.regs, gpioMask := core.gpioMask
          , eventMask := core.eventMask, trapped := false, pendingWb := none } := by
        cases core; dsimp only at htrap; simp [htrap]
      rw [heqC] at hcb3'; exact hcb3'
  · rw [hrdS, hwbS]; dsimp only
    cases hblk : checkWriteBlock sh1 stepEnv rd with
    | none =>
      have hblkWb : checkWriteBlock sh1 (envs tWb) rd = none := by
        rw [checkWriteBlock_clkCount_irrel sh1 (envs tWb) stepEnv rd rfl]; exact hblk
      have hcommit := fetchWb_commit_any_mr cid q2 core sh1 (envs tWb) (readys tWb) rd wdata nextPc
        hrm2 hcs2 hnqr2 hwb2 hnqrNextSh1 hblkWb
      obtain ⟨q3, hstep3, hcb3⟩ := hcommit
      have htr3 : (applyDeviceWrite core sh1 rd wdata).1.trapped = false := by
        cases rd <;> simpa [applyDeviceWrite] using htrap
      have hpwb3 : (applyDeviceWrite core sh1 rd wdata).1.pendingWb = none := by
        cases rd <;> simpa [applyDeviceWrite] using hpwb
      dsimp only
      refine ⟨kPre + 1, q3, rfl, htRdLo, by omega, by omega, trivial, ?_, .clean htr3 hpwb3 ?_⟩
      · rw [runPicoCoreStream_add, hrun]; dsimp only; rw [runPicoCoreStream_one]; exact hstep3
      · have heqC : ({ (applyDeviceWrite core sh1 rd wdata).1 with
            pc := nextPc, pendingWb := none } : BioCoreState) =
            { (applyDeviceWrite core sh1 rd wdata).1 with pc := nextPc } := by
          cases h1 : (applyDeviceWrite core sh1 rd wdata).1
          rw [h1] at hpwb3; dsimp only at hpwb3; simp [hpwb3]
        have hcb3' : CleanBoundary cid q3
            { (applyDeviceWrite core sh1 rd wdata).1 with pc := nextPc, pendingWb := none }
            (applyDeviceWrite core sh1 rd wdata).2 := hcb3
        rw [heqC] at hcb3'; exact hcb3'
    | some reason =>
      have hblkWb : checkWriteBlock sh1 (envs tWb) rd = some reason := by
        rw [checkWriteBlock_clkCount_irrel sh1 (envs tWb) stepEnv rd rfl]; exact hblk
      have hfrz := fetchWb_blocked_freeze cid q2 sh1 (envs tWb) (readys tWb) rd wdata nextPc
        hcs2 hnqr2 hwb2 hblkWb
      have hrunFrz : runPicoCoreStream cid q shared envs readys t0 (kPre + 1) = (q2, sh1) := by
        rw [runPicoCoreStream_add, hrun]; dsimp only; rw [runPicoCoreStream_one]; exact hfrz
      have hwbC : CoreAtWbCommit q2 := fetchWbState_coreAtWbCommit hcs2 hwb2
      cases hpure : hasSideEffectOrVolatileRead d with
      | true =>
        simp only [↓reduceIte]
        exact ⟨kPre + 1, q2, rfl, htRdLo, by omega, by omega, hwbC, hrunFrz,
          .pendingWb rfl rfl hrm2 hcs2 hnqr2 hwb2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hshEq : sh1 = shared := by
          rw [hsh1, bioFifoRdMask_zero_of_pure hpure, popMaskedFifos_zero]
        subst hshEq
        exact ⟨kPre + 1, q2, rfl, htRdLo, by omega, by omega,
          blockBoundaryPost_of_checkWriteBlock hblk hwbC, hrunFrz,
          .clean htrap hpwb (.stalledPureWb hrm2 hcs2 hnqr2 hdec href hpure hrdS
            (hpureDp hrdS hpure) hnpcGuard hwb2)⟩

/-- Unified stream writeback dispatch (backwards-compatible projection of
`writeback_dispatch_stream_explicit`). -/
theorem writeback_dispatch_stream (cid : CoreId) (q q2 : PicoRv32State) (core : BioCoreState)
    (shared sh1 : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool)
    (t0 tRd : Nat)
    {d : DecodedBioInstr} {rd : Reg} {wdata nextPc : BitVec 32} {wbVal? : Option (BitVec 32)}
    {kPre : Nat}
    (_hkPre : kPre ≥ 1) (htRdLo : t0 ≤ tRd) (htRdHi : tRd < t0 + kPre)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hcrb : checkReadBlock core shared (envs tRd) d = none)
    (hsh1 : sh1 = popMaskedFifos shared (bioFifoRdMask d))
    (hrun : runPicoCoreStream cid q shared envs readys t0 kPre = (q2, sh1))
    (hrm2 : RegsAndMulInv q2 core)
    (hcs2 : q2.core.exec.cpu_state = cpuStateFetch)
    (hnqr2 : FetchNoQuantaRd q2.core.dec)
    (hwb2 : FetchWbState cid sh1 q2 rd wdata nextPc)
    (hdpNow : execBioDatapath cid sh1 (buildKrakenEvalRegs cid core shared (envs tRd) d)
      (core.pc &&& ~~~1#32) d = some (nextPc, wbVal?, sh1))
    (hrdMatch : (d.rd = none ∧ rd = .x0) ∨ (d.rd = some rd ∧ wbVal? = some wdata))
    (hnpcGuard : q2.core.exec.latched_branch = 0#1 →
      nextPc = (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d)
          (core.pc &&& ~~~1#32) d = some (nextPc, some wdata, sh')) :
    let tWb := t0 + kPre
    let stepEnv : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let (core', shared', _) := stepCore cid core shared stepEnv
    ∃ (k : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, q', hk, h1, h2, h3, _, hrun', hrel'⟩ :=
    writeback_dispatch_stream_explicit cid q q2 core shared sh1 envs readys t0 tRd _hkPre htRdLo
      htRdHi htrap hpwb hdec href hcrb hsh1 hrun hrm2 hcs2 hnqr2 hwb2 hdpNow hrdMatch hnpcGuard
      hnqrNext hpureDp
  exact ⟨k, q', by omega, h1, h2, h3, hrun', hrel'⟩

/-! ## 6. ALU `cpuStateExec → cpuStateFetch` for Arbitrary `memReady` & `env` -/

private theorem stepMemIfEval_wait_fetching1 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (d' : PicoDecState) (pi' : BitVec 32)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
    (hrd0 : m.mem_do_rdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1)
    (hfw : m.mem_la_firstword_reg = BitVec.ofBool (nextPc.getLsbD 1))
    (haddr : m.mem_addr_hi = nextPc.extractLsb' 2 30)
    (hnophw : nextPc.getLsbD 1 = true → m.prefetched_high_word = 0#1)
    (hc0 : mcV.clear_prefetched_high_word = 0#1)
    (hc1 : mcV.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1))
    (hc3 : mcV.mem_xfer = 0#1) (hc5 : mcV.mem_la_read = 0#1) (hc6 : mcV.mem_la_write = 0#1)
    (hdt' : d'.decoder_trigger = 0#1) :
    FetchMemInv cid shared nextPc
      (stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
        , mem_rdata := rdata, mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
        , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }) d' pi' := by
  dsimp only [stepMemIfEval]
  rw [hc0, hc1, hc3, hc5, hc6]
  simp only [hmst, hmval, hins, hpr, hri, hrd0, hsec, hfw,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.and_true, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ite_self]
  exact FetchMemInv.fetching1 rfl rfl rfl rfl rfl rfl rfl rfl haddr hdt' (Or.inr rfl) hnophw

private theorem stepMemIfEval_wait_fetching2 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (d' : PicoDecState) (pi' : BitVec 32)
    (h1 : nextPc.getLsbD 1 = true)
    (h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
    (hrd0 : m.mem_do_rdata = 0#1)
    (hsec : m.mem_la_secondword = 1#1)
    (haddr : m.mem_addr_hi = (nextPc + 2#32).extractLsb' 2 30)
    (hbuf : m.mem_16bit_buffer = bioFetchHalf cid shared nextPc)
    (hc0 : mcV.clear_prefetched_high_word = 0#1)
    (hc3 : mcV.mem_xfer = 0#1) (hc5 : mcV.mem_la_read = 0#1) (hc6 : mcV.mem_la_write = 0#1)
    (hdt' : d'.decoder_trigger = 0#1) :
    FetchMemInv cid shared nextPc
      (stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
        , mem_rdata := rdata, mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
        , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }) d' pi' := by
  dsimp only [stepMemIfEval]
  rw [hc0, hc3, hc5, hc6]
  simp only [hmst, hmval, hins, hpr, hri, hrd0, hsec,
    bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
    QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact FetchMemInv.fetching2 h1 h32 rfl rfl rfl rfl rfl rfl rfl haddr hbuf (Or.inr rfl) hdt'

/-- Generalized `exec_alu_step_to_fetchWb` supporting arbitrary `mr : Bool` (`memReady = false`
preserves `FetchMemInv.fetching1`/`fetching2` while still advancing `cpuStateExec → cpuStateFetch`
and latching `alu_out_q`!). -/
theorem exec_alu_step_to_fetchWb_any_mr (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool)
    (nextPc : BitVec 32) (rd : Reg)
    (heven : nextPc.getLsbD 0 = false)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = rd.toBitVec5)
    (hnotBr : q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hnotJalr : q.core.dec.flow.instr_jalr = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hpa : PrefetchActive cid shared nextPc q.core.mem)
    (hnqrNext : NoQuantaRdAt cid shared nextPc) :
    let aluOut := (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateFetch ∧
      q'.core.exec.latched_branch = 0#1 ∧
      FetchNoQuantaRd q'.core.dec ∧
      FetchWbState cid shared q' rd aluOut nextPc := by
  cases mr with
  | true =>
    exact exec_alu_step_to_fetchWb cid q core shared env nextPc rd heven hrm hcs hbr hnpc hrd
      hnotBr hnotJalr hdt hnqr hpa hnqrNext
  | false =>
    cases hpa with
    | phwPending h1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw hlmv hphw hclr hbuf =>
      rw [stepPicoCore_memReady_irrel cid q shared env false hmval]
      exact exec_alu_step_to_fetchWb cid q core shared env nextPc rd heven hrm hcs hbr hnpc hrd
        hnotBr hnotJalr hdt hnqr
        (.phwPending h1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw hlmv hphw hclr hbuf) hnqrNext
    | fetching1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw haddr hcl hnophw =>
      have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
        nonFetchLdRs1_no_stall cid q shared env false (by rw [hcs]; decide) (by rw [hcs]; decide)
          hnqr
      have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_valid != 0#1 &&
          !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_instr != 0#1 &&
          (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_wstrb != 0#4 &&
          false) = false := by simp
      have hstep : stepPicoCore cid q shared env false =
          ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1, shared) := by
        rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid shared _ false hnowr, hfrd, popMaskedFifos_zero,
          hshWr]
      have hp := picoRv32EvalStep_exec_proj cid q shared env false hcs hrm.2.2.2.2.2.1
        hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
      rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', _, hnpc', _, _, _, halu', hls', hsa',
        hlb', hrd', _, hdec', hpcpi', hmem'⟩
      have hwb_np :
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
        dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
      have hbit1 := bv32_bit1_extract_s nextPc
      have huseF : (nextPc[1] && (q.core.mem.prefetched_high_word != 0#1)) = false := by
        rw [← BitVec.getLsbD_eq_getElem]
        cases hp1 : nextPc.getLsbD 1
        · rfl
        · simp [hnophw hp1]
      let mc := memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := BitVec.ofBool false
        , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧
          mc.mem_la_firstword = BitVec.ofBool (nextPc.getLsbD 1) ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
        dsimp only [mc, memCombEval]; rw [hbit1]
        rcases hcl with hc | hc <;>
          simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, hfw, huseF, bv2_eq_10, bv2_eq_13,
            bv2_ne_10]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
      let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
      have hcsEq : q'.core.exec.cpu_state = cpuStateFetch := by
        rw [hcs']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hlsEq : q'.core.exec.latched_store = 1#1 := by
        rw [hls']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hsaEq : q'.core.exec.latched_stalu = 1#1 := by
        rw [hsa']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hlbEq : q'.core.exec.latched_branch = 0#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hnotBr, hnotJalr]; rfl
      have hrdEq : q'.core.exec.latched_rd = rd.toBitVec5 := by
        rw [hrd']; dsimp only [fsmExecMemEval]; rw [hnotBr, hrd]; rfl
      refine ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
        by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hlbEq, ?_, ?_⟩
      · rw [hdec']; dsimp only [FetchNoQuantaRd, stepDecodeEval]
        rw [hwb_np, hbr]; change (_ ∧ _)
        rw [show (memCombEval _).mem_done = 0#1 from hc4]
        simp [hri, hnqr.1, hnqr.2]
      · refine .normal hlsEq hlbEq hrdEq (by rw [hsaEq, halu']; rfl) (hnpc'.trans hnpc) heven ?_
        have hmemEq : q'.core.mem = stepMemIfEval
            { resetn := 1#1, trap := q.core.exec.trap, mem_ready := BitVec.ofBool false
            , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata
            , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
            , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q']; rw [hmem', hwb_np, hbr]
          change stepMemIfEval _ = stepMemIfEval _
          have hset0 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
              (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
            dsimp only [fsmExecMemEval]; rw [h]; rfl
          rw [hset0 _ hnotBr, show (memCombEval _).mem_done = 0#1 from hc4]
          simp [hpr, hri, hrd0, hwr0, mc]
        have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q']; rw [hdec', hwb_np, hbr]
          dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [show (memCombEval _).mem_done = 0#1 from hc4]
          simp [hnotBr, hri]
        rw [hmemEq, hrm.2.2.2.2.1]
        exact stepMemIfEval_wait_fetching1 cid shared nextPc _ q.core.mem mc q'.core.dec
          q'.core.exec.pcpi_insn hmst hmval hins hpr hri hrd0 hsec hfw haddr hnophw
          hc0 hc1 hc3 hc5 hc6 hdt'
    | fetching2 h1 h32 hmst hmval hins hpr hri hrd0 hwr0 hsec haddr hbuf hcl =>
      have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
        nonFetchLdRs1_no_stall cid q shared env false (by rw [hcs]; decide) (by rw [hcs]; decide)
          hnqr
      have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_valid != 0#1 &&
          !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_instr != 0#1 &&
          (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_wstrb != 0#4 &&
          false) = false := by simp
      have hstep : stepPicoCore cid q shared env false =
          ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1, shared) := by
        rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid shared _ false hnowr, hfrd, popMaskedFifos_zero,
          hshWr]
      have hp := picoRv32EvalStep_exec_proj cid q shared env false hcs hrm.2.2.2.2.2.1
        hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
      rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', _, hnpc', _, _, _, halu', hls', hsa',
        hlb', hrd', _, hdec', hpcpi', hmem'⟩
      have hwb_np :
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
        dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
      let mc := memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := BitVec.ofBool false
        , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
        dsimp only [mc, memCombEval]
        rcases hcl with hc | hc <;>
          simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, bv2_eq_10, bv2_eq_13, bv2_ne_10]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
      let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
      have hcsEq : q'.core.exec.cpu_state = cpuStateFetch := by
        rw [hcs']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hlsEq : q'.core.exec.latched_store = 1#1 := by
        rw [hls']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hsaEq : q'.core.exec.latched_stalu = 1#1 := by
        rw [hsa']; dsimp only [fsmExecMemEval]; rw [hnotBr]; rfl
      have hlbEq : q'.core.exec.latched_branch = 0#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hnotBr, hnotJalr]; rfl
      have hrdEq : q'.core.exec.latched_rd = rd.toBitVec5 := by
        rw [hrd']; dsimp only [fsmExecMemEval]; rw [hnotBr, hrd]; rfl
      refine ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
        by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hlbEq, ?_, ?_⟩
      · rw [hdec']; dsimp only [FetchNoQuantaRd, stepDecodeEval]
        rw [hwb_np, hbr]; change (_ ∧ _)
        rw [show (memCombEval _).mem_done = 0#1 from hc4]
        simp [hri, hnqr.1, hnqr.2]
      · refine .normal hlsEq hlbEq hrdEq (by rw [hsaEq, halu']; rfl) (hnpc'.trans hnpc) heven ?_
        have hmemEq : q'.core.mem = stepMemIfEval
            { resetn := 1#1, trap := q.core.exec.trap, mem_ready := BitVec.ofBool false
            , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata
            , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
            , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q']; rw [hmem', hwb_np, hbr]
          change stepMemIfEval _ = stepMemIfEval _
          have hset0 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
              (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
            dsimp only [fsmExecMemEval]; rw [h]; rfl
          rw [hset0 _ hnotBr, show (memCombEval _).mem_done = 0#1 from hc4]
          simp [hpr, hri, hrd0, hwr0, mc]
        have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q']; rw [hdec', hwb_np, hbr]
          dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [show (memCombEval _).mem_done = 0#1 from hc4]
          simp [hnotBr, hri]
        rw [hmemEq, hrm.2.2.2.2.1]
        exact stepMemIfEval_wait_fetching2 cid shared nextPc _ q.core.mem mc q'.core.dec
          q'.core.exec.pcpi_insn h1 h32 hmst hmval hins hpr hri hrd0 hsec haddr hbuf
          hc0 hc3 hc5 hc6 hdt'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
