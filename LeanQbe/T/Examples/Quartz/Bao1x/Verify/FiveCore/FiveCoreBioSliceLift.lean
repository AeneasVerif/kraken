/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioImemLoadHw
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge

/-!
# FiveCore `CoreSlice` (`1,426`-FF) Bridge, Periodic-Orbit Lift & Concrete Witness
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioSliceLift`)

Supporting bridge module for `FiveCoreBioHardwareBridge` providing:
1. `CoreSliceLocalOrIdleOk`, `sliceEffectiveReady`, `sliceEffectiveReadysStream`, and
   `CoreSliceStreamOk`: sound relaxation of `CoreSliceLocalCycleOk` on `mem_valid = 0#1` cycles
   (covering both Core 0 Phase 0a's empty-FIFO stall and Core 3's `srli x11, x31, 15` transient
   `ext_addr = 1#1` on `mem_valid = 0#1` cycles) plus `coreSlice_imem_refines_stepPicoCore_orIdle`.
2. `fetchWait_to_ready_sh_const`: `fetchWait_to_ready_stream` strengthened with intermediate
   shared-state constancy (`∀ j ≤ k, sh_j = shared`) for unique first-`READY` cycle handoff.
3. Exact `st100.rams` word characterization (`fiveCore_st100_rams_mem_eq`), fast kernel-reducible
   `CoreSlice` evaluator (`perCoreGlueEvalStep`, `bioram1kx32StepFast`, `stepSliceFast`),
   initial `bioram1kx32.q` erasure (`runSliceFast_ramQ_irrel_4`), and periodic-orbit theorem
   (`coreSliceStreamOk_of_periodic`).
4. Constructive kernel proof `fiveCore_deadbeef_all5_coreSliceStreamOk` establishing all 5
   `CoreSliceStreamOk` hypotheses for `fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline` on
   `fiveCoreDeadBeefInitRams` and `x = 10#32`.

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

public section

/-! ## 1. Pure-Lean `PerCoreGlue` & Read-Only-Fast `bioram1kx32` Evaluators (`<= std3`) -/

private def perCoreGlueEvalStep (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    PerCoreGlueState × PerCoreGlueOut :=
  let extclkSel :=
    (inp.gpio_in_sync1 >>> (inp.extclk_gpio_aclk.setWidth 32).toNat).extractLsb' 0 1
  let rdEmpty := BitVec.ofBool ((inp.mach_regfifo_rd &&& ~~~inp.regfifo_readable) == 0#4)
  let wrFull := BitVec.ofBool ((inp.mach_regfifo_wr &&& ~~~inp.regfifo_writable) == 0#4)
  let stall := (inp.quanta_halt &&& BitVec.ofBool (st.quantum == 0#1)) |||
    (BitVec.ofBool (rdEmpty == 0#1) ||| (BitVec.ofBool (wrFull == 0#1) |||
      (inp.stalling_for_event ||| BitVec.ofBool (st.en_sync == 0#1))))
  let quantumNext :=
    if inp.use_extclk_aclk != 0#1 then extclkSel &&& BitVec.ofBool (st.extclk_selected_q == 0#1)
    else inp.penable
  let hostMemWrD := st.psel_sync1 &&& (st.pwrite_sync1 &&& st.penable_sync1)
  let hostMemRd := st.psel_sync1 &&& (BitVec.ofBool (st.pwrite_sync1 == 0#1) &&& st.penable_sync1)
  let hostMemAddr := st.host_mem_addr_sync1
  let hostWrPulse := hostMemWrD &&& BitVec.ofBool (st.host_mem_wr == 0#1)
  let imemWrMode := st.en_sync
  let coreRamWrEn := BitVec.ofBool (BitVec.ofBool (inp.mem_wstrb == 0#4) == 0#1) &&& inp.mem_valid
  let ramWrEn := if imemWrMode != 0#1 then coreRamWrEn else st.host_mem_wr_stb
  let ramWrMask := if imemWrMode != 0#1 then inp.mem_wstrb else 0xf#4
  let ramWrData := if imemWrMode != 0#1 then inp.mem_wdata else st.host_mem_wdata
  let ramAddr := if imemWrMode != 0#1 then inp.mem_addr.extractLsb' 2 10 else hostMemAddr
  let imemWrN := BitVec.ofBool ((ramWrEn &&&
    (BitVec.ofBool (st.ext_addr == 0#1) ||| BitVec.ofBool (imemWrMode == 0#1))) == 0#1)
  let imemWrMaskN := ~~~ramWrMask
  let imemCeN := BitVec.ofBool
    ((inp.mem_valid ||| (st.psel_sync1 &&& BitVec.ofBool (imemWrMode == 0#1))) == 0#1)
  let extAddrLa := BitVec.ofBool (BitVec.ofBool (inp.mem_la_addr.extractLsb' 28 4 == 0#4) == 0#1)
  let memReady := st.mem_valid_d &&& (BitVec.ofBool (st.dead_cycle == 0#1) &&& inp.mem_valid)
  let mergedMemReady :=
    if st.ext_addr != 0#1 then inp.dma_ready &&& BitVec.ofBool (inp.dma_owner == inp.core_id)
    else memReady
  let mergedMemRdata := if st.ext_addr != 0#1 then inp.dma_rdata else inp.ram_rd_data
  let memValidDNext :=
    (inp.mem_valid &&& BitVec.ofBool (st.ext_addr == 0#1)) ||| (inp.quanta_halt &&& st.mem_valid_d)
  let deadCycleNext := st.mem_valid_d &&& memReady
  let enSyncNext :=
    if BitVec.ofBool (inp.reset_n == 0#1) != 0#1 then 0#1
    else if inp.ctl_action_sync != 0#1 then inp.en else st.en_sync
  let clkCountNext :=
    if BitVec.ofBool (st.en_sync == 0#1) != 0#1 then 0#30 else st.core_clk_count + 1#30
  let clkdivReset := BitVec.ofBool (inp.reset_n == 0#1) |||
    (inp.clkdiv_restart &&& BitVec.ofBool (inp.cmatpg == 0#1))
  let coreResetn := (BitVec.ofBool (inp.a_restart == 0#1) &&& inp.reset_n) ||| inp.cmatpg
  let coreClkEn := BitVec.ofBool (stall == 0#1) ||| inp.cmatpg
  ( { quantum := quantumNext, extclk_selected_q := extclkSel
    , psel_sync0 := inp.apbs_imem_psel, psel_sync1 := st.psel_sync0
    , pwrite_sync0 := inp.apbs_imem_pwrite, pwrite_sync1 := st.pwrite_sync0
    , penable_sync0 := inp.apbs_imem_penable, penable_sync1 := st.penable_sync0
    , host_mem_wdata_sync0 := inp.apbs_imem_pwdata, host_mem_wdata_sync1 := st.host_mem_wdata_sync0
    , host_mem_addr_sync0 := inp.apbs_imem_paddr.extractLsb' 2 10
    , host_mem_addr_sync1 := st.host_mem_addr_sync0
    , host_mem_wr := hostMemWrD, host_mem_wr_stb := hostWrPulse
    , host_mem_wdata := if hostWrPulse != 0#1 then st.host_mem_wdata_sync1 else st.host_mem_wdata
    , host_mem_rdata_capture := inp.ram_rd_data
    , ext_addr := extAddrLa, mem_valid_d := memValidDNext, dead_cycle := deadCycleNext
    , en_sync := enSyncNext, core_clk_count := clkCountNext }
  , { extclk_selected := extclkSel, quantum := st.quantum, stall := stall
    , core_clk_en := coreClkEn, core_resetn := coreResetn, clkdiv_reset := clkdivReset
    , en_sync := st.en_sync, core_clk_count := st.core_clk_count, ext_addr := st.ext_addr
    , ext_addr_la := extAddrLa, mem_ready := memReady, merged_mem_ready := mergedMemReady
    , merged_mem_rdata := mergedMemRdata, imem_wr_mode := imemWrMode, ram_wr_en := ramWrEn
    , ram_wr_mask := ramWrMask, ram_wr_data := ramWrData, ram_addr := ramAddr
    , imem_wr_n := imemWrN, imem_wr_mask_n := imemWrMaskN, imem_ce_n := imemCeN
    , host_mem_wr_d := hostMemWrD, host_mem_rd := hostMemRd, host_mem_addr := hostMemAddr
    , host_mem_rdata_capture := st.host_mem_rdata_capture } )

private theorem qPerCoreGlue_stepFn_eq_eval (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1,
     PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2) =
    perCoreGlueEvalStep st inp := by
  cases st; cases inp; rfl

private def bioram1kx32StepFast (s : Bioram1kx32State) (cmd : Bioram1kx32Cmd) :
    Bioram1kx32State :=
  if cmd.cen = 0#1 then
    if cmd.gwen = 0#1 then
      let writeMask : BitVec 32 := ~~~cmd.wen
      { mem := fun idx =>
          if idx = cmd.a then (cmd.d &&& writeMask) ||| (s.mem idx &&& ~~~writeMask)
          else s.mem idx
      , q := s.mem cmd.a }
    else { mem := s.mem, q := s.mem cmd.a }
  else s

private theorem bioram1kx32StepFast_eq (s : Bioram1kx32State) (cmd : Bioram1kx32Cmd) :
    bioram1kx32StepFast s cmd = (bioram1kx32Step s cmd).1 := by
  unfold bioram1kx32StepFast bioram1kx32Step
  split
  · split
    · simp
    · simp only [Bioram1kx32State.mk.injEq, and_true]
      funext idx; split
      · change s.mem idx = (cmd.d &&& 0#32) ||| (s.mem idx &&& ~~~0#32)
        have h1 : cmd.d &&& 0#32 = 0#32 := BitVec.and_zero
        have h2 : s.mem idx &&& ~~~0#32 = s.mem idx := by
          rw [show (~~~0#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
        rw [h1, h2, BitVec.zero_or]
      · rfl
  · rfl

/-! ## 2. `CoreSliceLocalOrIdleOk`, `sliceEffectiveReady` & `CoreSlice` Simulation (`<= std3`) -/

/-- Local-IMEM or bus-idle (`mem_valid = 0#1`) cycle condition for `CoreSliceLocalState`.
Relaxes `CoreSliceLocalCycleOk` on `mem_valid = 0#1` cycles where `ext_addr` is harmless (e.g.,
Core 3's `srli x11, x31, 15`, where `mem_la_addr = op1[31:2] ++ 0#2` briefly carries
`x31 = 3#2 ++ clkCount` with top nibble `0xC..0xF ≠ 0#4` while no bus request is active). -/
@[expose] def CoreSliceLocalOrIdleOk (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) : Prop :=
  CoreSliceLocalCycleOk cid s sh ∨
  (s.pcSt.en_sync = 1#1 ∧ s.coreSt.core.mem.mem_valid = 0#1 ∧
   s.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
   (s.coreSt.core.mem.mem_state = 1#2 → s.coreSt.core.mem.prefetched_high_word = 0#1))

/-- Effective `mem_ready` Boolean for `stepPicoCore` simulation: equals `sliceLocalMemReady s`
whenever `mem_valid = 1#1`, and `true` whenever `mem_valid = 0#1` (sound by
`stepPicoCore_memReady_irrel`, so blocking/idle `mem_valid = 0#1` cycles never stall `BusLive`). -/
@[expose] def sliceEffectiveReady (s : CoreSliceLocalState) : Bool :=
  (s.coreSt.core.mem.mem_valid == 0#1) || sliceLocalMemReady s

/-- Concrete per-cycle effective `mem_ready` stream generated by `PerCoreGlue` along a closed-loop
run (`sliceLocalMemReady` on active `mem_valid = 1#1` cycles, `true` on idle `mem_valid = 0#1`
cycles). -/
@[expose] def sliceEffectiveReadysStream (cid : CoreId) (s : CoreSliceLocalState)
    (shared : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 : Nat) (t : Nat) : Bool :=
  let (st, _) := runCoreSliceClosedLoop cid s shared pins t0 (t - t0)
  sliceEffectiveReady st

/-- Non-vacuous closed-loop `CoreSlice` stream contract: bus liveness of
`sliceEffectiveReadysStream` plus `CoreSliceLocalOrIdleOk` on every cycle. -/
@[expose] def CoreSliceStreamOk (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 : Nat) : Prop :=
  BusLive (sliceEffectiveReadysStream cid s0 sh0 pins t0) ∧
  ∀ j, let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins t0 j
    CoreSliceLocalOrIdleOk cid sj shj

private theorem picoRv32EvalStep_memReady_irrel_val0 (q : PicoRv32State) (inp : PicoRv32In)
    (r2 : BitVec 1) (hv0 : q.core.mem.mem_valid = 0#1) :
    picoRv32EvalStep q inp = picoRv32EvalStep q { inp with mem_ready := r2 } := by
  have hmc : ∀ np,
      memCombEval
        { resetn := inp.resetn, mem := q.core.mem, next_pc_hi := np
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := inp.mem_ready
        , mem_rdata := inp.mem_rdata } =
      memCombEval
        { resetn := inp.resetn, mem := q.core.mem, next_pc_hi := np
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := r2
        , mem_rdata := inp.mem_rdata } := fun np => by
    dsimp only [memCombEval]
    simp only [hv0, QuartzSimp.bv1_zero_ne_zero, Bool.false_and]
  have hsm : ∀ mc nws npr nri nrd nwr,
      stepMemIfEval
        { resetn := inp.resetn, trap := q.core.exec.trap, mem_ready := inp.mem_ready
        , mem_rdata := inp.mem_rdata, mem := q.core.mem, mc := mc, next_mem_wordsize := nws
        , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
        , next_mem_do_wdata := nwr } =
      stepMemIfEval
        { resetn := inp.resetn, trap := q.core.exec.trap, mem_ready := r2
        , mem_rdata := inp.mem_rdata, mem := q.core.mem, mc := mc, next_mem_wordsize := nws
        , next_mem_do_prefetch := npr, next_mem_do_rinst := nri, next_mem_do_rdata := nrd
        , next_mem_do_wdata := nwr } := fun mc nws npr nri nrd nwr => by
    dsimp only [stepMemIfEval]
    simp only [hv0, QuartzSimp.bv1_zero_ne_zero, Bool.false_and, ite_self]
  dsimp only [picoRv32EvalStep]; rw [hmc, hsm]

private theorem pcGlue_stall_eq_hwCoreStall (st : PerCoreGlueState) (sh : BioSharedState)
    (cOut : PicoRv32Out) (inp : PerCoreGlueIn) (hEn : st.en_sync = 1#1)
    (hQh : inp.quanta_halt = cOut.quanta_halt) (hRd : inp.mach_regfifo_rd = cOut.regfifo_rd)
    (hWr : inp.mach_regfifo_wr = cOut.regfifo_wr)
    (hRb : inp.regfifo_readable = mkFifoFlags4 (fun i => (sh.fifos.get i).readable))
    (hWb : inp.regfifo_writable = mkFifoFlags4 (fun i => (sh.fifos.get i).writable))
    (hEv : inp.stalling_for_event = cOut.stalling_for_event) :
    ((perCoreGlueEvalStep st inp).2.stall != 0#1) =
      hwCoreStall sh (sliceEnvOf st) cOut := by
  have hmask : ∀ (req : BitVec 4) (b0 b1 b2 b3 : Bool),
      let m : BitVec 4 :=
        (BitVec.ofBool b3 ++ (BitVec.ofBool b2 ++
          (BitVec.ofBool b1 ++ BitVec.ofBool b0))).cast (by decide)
      ((req &&& ~~~m) != 0#4) =
        ((req.getLsbD 0 && !b0) || (req.getLsbD 1 && !b1) ||
         (req.getLsbD 2 && !b2) || (req.getLsbD 3 && !b3)) := by
    intro req b0 b1 b2 b3; revert req b0 b1 b2 b3; decide
  have hbv4 : ∀ x : BitVec 4,
      BitVec.ofBool (BitVec.ofBool (x == 0#4) == 0#1) = BitVec.ofBool (x != 0#4) := by decide
  have hbv1_or : ∀ a b : BitVec 1, ((a ||| b) != 0#1) = ((a != 0#1) || (b != 0#1)) := by decide
  have hbv1_ofB : ∀ b : Bool, (BitVec.ofBool b != 0#1) = b := by decide
  have hqh : ∀ a b : BitVec 1,
      ((a &&& BitVec.ofBool (b == 0#1)) != 0#1) = ((a != 0#1) && !(b != 0#1)) := by decide
  dsimp only [perCoreGlueEvalStep]
  rw [hEn, hQh, hRd, hWr, hRb, hWb, hEv]
  simp only [show ((1#1 : BitVec 1) == 0#1) = false from rfl, BitVec.ofBool_false,
    hbv4, hbv1_or, hbv1_ofB, hqh, mkFifoFlags4, hmask, hwCoreStall, sliceEnvOf,
    show ((0 : BitVec 1) != 0#1) = false from rfl, Bool.or_false]
  ac_rfl

private theorem coreSlice_step_rel_stepPicoCore_orIdle (cid : CoreId) (s : CoreSliceLocalState)
    (q : PicoRv32State) (sh : BioSharedState) (pins : CoreSliceHostPins)
    (hrelQ : PicoStateEqModLdmemRegOut s.coreSt q)
    (hOk : CoreSliceLocalOrIdleOk cid s sh) :
    let (s', sh', _) := stepCoreSliceClosedLoop cid s sh pins
    let (q', shP) := stepPicoCore cid q sh (sliceEnvOf s.pcSt) (sliceEffectiveReady s)
    PicoStateEqModLdmemRegOut s'.coreSt q' ∧ sh' = shP := by
  rcases hOk with hLoc | ⟨hEn, hv0, hnotLd, hphw⟩
  · have hstep := coreSlice_step_rel_stepPicoCore cid s q sh pins hrelQ hLoc.1 hLoc.2.1 hLoc.2.2
    by_cases hv : s.coreSt.core.mem.mem_valid = 0#1
    · have hqv : q.core.mem.mem_valid = 0#1 := by
        rcases hrelQ with rfl | ⟨_, _, _, rfl⟩ <;> exact hv
      have heff : sliceEffectiveReady s = true := by unfold sliceEffectiveReady; rw [hv]; rfl
      rw [heff, ← stepPicoCore_memReady_irrel cid q sh (sliceEnvOf s.pcSt) (sliceLocalMemReady s)
        hqv]
      exact hstep
    · have heff : sliceEffectiveReady s = sliceLocalMemReady s := by
        unfold sliceEffectiveReady; rw [beq_false_of_ne hv]; rfl
      rw [heff]; exact hstep
  · have hsq : s.coreSt = q := by
      rcases hrelQ with heq | ⟨hld, _, _, _⟩
      · exact heq
      · exact absurd hld hnotLd
    subst hsq
    have heff : sliceEffectiveReady s = true := by unfold sliceEffectiveReady; rw [hv0]; rfl
    rw [heff]
    dsimp only [stepCoreSliceClosedLoop]
    rw [stepCoreSliceFn_eq_eval, stepPicoCore_eq_eval]
    dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn]
    have hcoreEq :
        picoRv32EvalStep s.coreSt
          { resetn := (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| 0#1
          , mem_ready := if s.pcSt.ext_addr != 0#1 then
              pins.dma_ready &&& BitVec.ofBool (pins.dma_owner == BitVec.ofNat 2 cid.val)
            else s.pcSt.mem_valid_d &&& (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&&
              s.coreSt.core.mem.mem_valid)
          , mem_rdata := if s.pcSt.ext_addr != 0#1 then pins.dma_rdata
            else if (0#1 : BitVec 1) != 0#1 then s.imemSt.undft_q else s.ram.q
          , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
          , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
          , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
          , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
          , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
          , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count } =
        picoRv32EvalStep s.coreSt (mkPicoCoreIn cid s.coreSt sh (sliceEnvOf s.pcSt) true) := by
      rw [picoRv32EvalStep_memReady_irrel_val0 s.coreSt _ 0#1 hv0]
      rw [picoRv32EvalStep_rdata_irrel_of_not_ready s.coreSt _
        (bioReadWord32 cid sh ((s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)))
        rfl hnotLd hphw]
      exact picoRv32EvalStep_memReady_irrel_val0 s.coreSt _ 1#1 hv0
    rw [hcoreEq]
    let cOut := (picoRv32EvalStep s.coreSt
      (mkPicoCoreIn cid s.coreSt sh (sliceEnvOf s.pcSt) true)).2
    let pcIn0 : PerCoreGlueIn :=
      { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
      , ctl_action_sync := pins.ctl_action_sync, en := pins.en
      , clkdiv_restart := pins.clkdiv_restart, a_restart := 0#1
      , use_extclk_aclk := pins.use_extclk_aclk, extclk_gpio_aclk := pins.extclk_gpio
      , gpio_in_sync1 := pins.gpio_in_sync1, penable := pins.penable
      , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
      , mach_regfifo_wr := cOut.regfifo_wr
      , regfifo_readable := mkFifoFlags4 (fun i => (sh.fifos.get i).readable)
      , regfifo_writable := mkFifoFlags4 (fun i => (sh.fifos.get i).writable)
      , stalling_for_event := cOut.stalling_for_event
      , apbs_imem_psel := pins.apbs_imem.psel, apbs_imem_pwrite := pins.apbs_imem.pwrite
      , apbs_imem_penable := pins.apbs_imem.penable, apbs_imem_paddr := pins.apbs_imem.paddr
      , apbs_imem_pwdata := pins.apbs_imem.pwdata, mem_valid := cOut.mem_valid
      , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
      , mem_la_addr := cOut.mem_la_addr
      , ram_rd_data := if (0#1 : BitVec 1) != 0#1 then s.imemSt.undft_q else s.ram.q
      , dma_ready := pins.dma_ready, dma_owner := pins.dma_owner, dma_rdata := pins.dma_rdata }
    have hpc1 := congrArg Prod.snd (qPerCoreGlue_stepFn_eq_eval s.pcSt pcIn0)
    dsimp only at hpc1
    change PicoStateEqModLdmemRegOut _ _ ∧ _
    rw [show PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.pcSt.toQ pcIn0.toQ).2 =
        (perCoreGlueEvalStep s.pcSt pcIn0).2 from hpc1]
    have hstall := pcGlue_stall_eq_hwCoreStall s.pcSt sh cOut pcIn0 hEn rfl rfl rfl rfl rfl rfl
    have hce : ((1#1 &&& (perCoreGlueEvalStep s.pcSt pcIn0).2.core_clk_en) != 0#1) =
        !(hwCoreStall sh (sliceEnvOf s.pcSt) cOut) := by
      have hbv : ∀ x : BitVec 1,
          ((1#1 &&& (BitVec.ofBool (x == 0#1) ||| 0#1)) != 0#1) = !(x != 0#1) := by decide
      change ((1#1 &&& (BitVec.ofBool ((perCoreGlueEvalStep s.pcSt pcIn0).2.stall == 0#1) ||| 0#1))
        != 0#1) = _
      rw [hbv, hstall]
    have hmvOut : cOut.mem_valid = 0#1 := hv0
    have happly : ∀ mr : Bool,
        applyHwOutToShared cid sh cOut (hwCoreStall sh (sliceEnvOf s.pcSt) cOut) mr =
        applyHwOutToShared cid sh cOut (hwCoreStall sh (sliceEnvOf s.pcSt) cOut) true := by
      intro mr; dsimp only [applyHwOutToShared]; rw [hmvOut]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_and]
    rw [hstall, hce, happly]
    refine ⟨Or.inl ?_, rfl⟩
    cases hwCoreStall sh (sliceEnvOf s.pcSt) cOut <;> simp

private theorem runCoreSliceClosedLoop_add' (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 a b : Nat) :
    runCoreSliceClosedLoop cid s sh pins t0 (a + b) =
      let (s1, sh1) := runCoreSliceClosedLoop cid s sh pins t0 a
      runCoreSliceClosedLoop cid s1 sh1 pins (t0 + a) b := by
  induction a generalizing s sh t0 with
  | zero => simp [runCoreSliceClosedLoop]
  | succ m ih =>
    simp only [Nat.succ_add, runCoreSliceClosedLoop]
    rw [ih _ _ (t0 + 1), Nat.add_assoc, Nat.add_comm 1 m]

/-- Generalized multi-cycle `CoreSlice` ↔ `runPicoCoreStream` simulation under
`CoreSliceLocalOrIdleOk` and `sliceEffectiveReadysStream`. -/
theorem coreSlice_imem_refines_stepPicoCore_orIdle (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins) (t0 K : Nat)
    (hLocal : ∀ j < K,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins t0 j
      CoreSliceLocalOrIdleOk cid sj shj) :
    let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
    let (qK, shP) := runPicoCoreStream cid s0.coreSt sh0
      (sliceEnvsStream cid s0 sh0 pins t0) (sliceEffectiveReadysStream cid s0 sh0 pins t0) t0 K
    PicoStateEqModLdmemRegOut sK.coreSt qK ∧ shK = shP ∧
    (qK.core.exec.cpu_state ≠ cpuStateLdmem → sK.coreSt = qK) := by
  have hmain :
      let (sK, shK) := runCoreSliceClosedLoop cid s0 sh0 pins t0 K
      let (qK, shP) := runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins t0) (sliceEffectiveReadysStream cid s0 sh0 pins t0) t0 K
      PicoStateEqModLdmemRegOut sK.coreSt qK ∧ shK = shP := by
    induction K with
    | zero => exact ⟨Or.inl rfl, rfl⟩
    | succ m ih =>
      have hPrev := ih (fun j hj => hLocal j (Nat.lt_succ_of_lt hj))
      dsimp only at hPrev ⊢
      rw [runPicoCoreStream_add, runCoreSliceClosedLoop_add']
      dsimp only; rw [runPicoCoreStream_one]
      rcases hm : runCoreSliceClosedLoop cid s0 sh0 pins t0 m with ⟨sm, shm⟩
      rcases hp : runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins t0) (sliceEffectiveReadysStream cid s0 sh0 pins t0) t0 m
        with ⟨qm, shPm⟩
      rw [hm, hp] at hPrev; rcases hPrev with ⟨hrelM, rfl⟩
      have hLocM := hLocal m (Nat.lt_succ_self m); rw [hm] at hLocM
      have hEnvM : sliceEnvsStream cid s0 sh0 pins t0 (t0 + m) = sliceEnvOf sm.pcSt := by
        unfold sliceEnvsStream; rw [Nat.add_sub_cancel_left, hm]
      have hRdyM : sliceEffectiveReadysStream cid s0 sh0 pins t0 (t0 + m) =
          sliceEffectiveReady sm := by
        unfold sliceEffectiveReadysStream; rw [Nat.add_sub_cancel_left, hm]
      dsimp only [runCoreSliceClosedLoop]; rw [hEnvM, hRdyM]
      exact coreSlice_step_rel_stepPicoCore_orIdle cid sm qm shm (pins (t0 + m)) hrelM hLocM
  dsimp only at hmain ⊢; refine ⟨hmain.1, hmain.2, fun hne => ?_⟩
  rcases hmain.1 with heq | ⟨hld, _, r, hqEq⟩
  · exact heq
  · rw [hqEq] at hne; exact absurd hld hne

/-! ## 3. Shared-State-Constant Fetch Convergence (`<= std3`) -/

private theorem runPicoCoreStream_wait_sh_const (cid : CoreId) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (hlive : BusLive readys)
    (P : PicoRv32State → Prop)
    (hstut : ∀ (q : PicoRv32State) (t : Nat), P q → readys t = false →
      ∃ q', stepPicoCore cid q shared (envs t) false = (q', shared) ∧ P q')
    (q0 : PicoRv32State) (t0 : Nat) (hP0 : P q0) :
    ∃ (d : Nat) (qR : PicoRv32State),
      runPicoCoreStream cid q0 shared envs readys t0 d = (qR, shared) ∧
      (∀ j ≤ d, (runPicoCoreStream cid q0 shared envs readys t0 j).2 = shared) ∧
      P qR ∧ readys (t0 + d) = true := by
  obtain ⟨n, hn⟩ := hlive t0
  induction n generalizing q0 t0 with
  | zero =>
    exact ⟨0, q0, rfl, fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl, hP0, hn⟩
  | succ m ih =>
    cases hr : readys t0 with
    | true =>
      exact ⟨0, q0, rfl, fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl, hP0, hr⟩
    | false =>
      obtain ⟨q1, hstep, hP1⟩ := hstut q0 t0 hP0 hr
      obtain ⟨d, qR, hrun, hsh, hPR, hrR⟩ :=
        ih q1 (t0 + 1) hP1 (by rwa [Nat.add_assoc, Nat.add_comm 1 m])
      refine ⟨d + 1, qR, ?_, ?_, hPR, by rwa [Nat.add_assoc, Nat.add_comm 1 d] at hrR⟩
      · rw [Nat.add_comm d 1, runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep]; exact hrun
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          rw [Nat.add_comm j' 1, runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep]
          exact hsh j' (Nat.le_of_succ_le_succ hj)

/-- `fetchWait_to_ready_stream` strengthened with intermediate shared-state constancy
(`∀ j ≤ k, sh_j = shared`) so first-event-assertion cycles are uniquely determined. -/
theorem fetchWait_to_ready_sh_const (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32)) :
    ∃ k : Nat, ∃ q' : PicoRv32State,
      0 < k ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      (∀ j ≤ k, (runPicoCoreStream cid q shared envs readys t0 j).2 = shared) ∧
      CleanBoundary cid q' core shared ∧
      (q'.core.exec.cpu_state = cpuStateLdRs1 ∨
        (q'.core.exec.cpu_state = cpuStateFetch ∧ q'.core.exec.latched_branch = 1#1)) := by
  suffices h : ∀ bound : Nat, ∀ (q : PicoRv32State) (t : Nat),
      fetchRank q.core.mem q.core.dec ≤ bound →
      RegsAndMulInv q core → q.core.exec.cpu_state = cpuStateFetch →
      q.core.exec.latched_store = 0#1 → q.core.exec.latched_branch = 0#1 →
      q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 →
      FetchMemInv cid shared (core.pc &&& ~~~1#32) q.core.mem q.core.dec q.core.exec.pcpi_insn →
      FetchNoQuantaRd q.core.dec →
      ∃ k : Nat, ∃ q' : PicoRv32State,
        0 < k ∧ runPicoCoreStream cid q shared envs readys t k = (q', shared) ∧
        (∀ j ≤ k, (runPicoCoreStream cid q shared envs readys t j).2 = shared) ∧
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
      | idle _ hv _ _ _ _ _ _ | phwPending _ _ hv _ _ _ _ _ _ _ _ _ _ _
      | prefetchedRaw _ _ hv _ _ _ _ _ _ _ _ | prefetchedStage1 _ hv _ _ _ _ _ _ _ _ _ _ _
      | prefetchedStage2 _ hv _ _ _ _ _ _ _ _ _ _ _ => exact hv
      | fetching1 hmst _ _ _ _ _ hsec _ _ hdt _ _
      | fetching2 _ _ hmst _ _ _ _ _ hsec _ _ _ hdt =>
        dsimp only [fetchRank] at hle; rw [hdt, hmst, hsec] at hle; simp at hle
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
    rcases hpost with ⟨_, _, hlt, _⟩ | ⟨_, hcb, hst'⟩
    · exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.not_lt_zero _)
    · refine ⟨1, _, by decide, hstep1.1, fun j hj => ?_, hcb, hst'⟩
      cases j with
      | zero => rfl
      | succ j' =>
        have h0 : j' = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ hj)
        subst h0; rw [runPicoCoreStream_one, hstep1.1]
  | succ m ih =>
    intro q t hle hrm hcs hst hbr hnpc hfmi hnqr
    have hready : ∃ (d : Nat) (qR : PicoRv32State),
        runPicoCoreStream cid q shared envs readys t d = (qR, shared) ∧
        (∀ j ≤ d, (runPicoCoreStream cid q shared envs readys t j).2 = shared) ∧
        RegsAndMulInv qR core ∧ qR.core.exec.cpu_state = cpuStateFetch ∧
        qR.core.exec.latched_store = 0#1 ∧ qR.core.exec.latched_branch = 0#1 ∧
        qR.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
        FetchMemInv cid shared (core.pc &&& ~~~1#32)
          qR.core.mem qR.core.dec qR.core.exec.pcpi_insn ∧
        FetchNoQuantaRd qR.core.dec ∧ fetchRank qR.core.mem qR.core.dec ≤ m + 1 ∧
        (qR.core.mem.mem_valid = 0#1 ∨ readys (t + d) = true) := by
      by_cases hv0 : q.core.mem.mem_valid = 0#1
      · exact ⟨0, q, rfl, fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl,
          hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hle, Or.inl hv0⟩
      · have hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1 := by
          cases hfmi with
          | idle _ h0 _ _ _ _ _ _ | phwPending _ _ h0 _ _ _ _ _ _ _ _ _ _ _
          | prefetchedRaw _ _ h0 _ _ _ _ _ _ _ _ | prefetchedStage1 _ h0 _ _ _ _ _ _ _ _ _ _ _
          | prefetchedStage2 _ h0 _ _ _ _ _ _ _ _ _ _ _ => exact absurd h0 hv0
          | fetching1 _ h1 hins _ _ _ _ _ _ _ _ _
          | fetching2 _ _ _ h1 hins _ _ _ _ _ _ _ _ => exact ⟨h1, hins⟩
        let P : PicoRv32State → Prop := fun qx =>
          RegsAndMulInv qx core ∧ qx.core.exec.cpu_state = cpuStateFetch ∧
          qx.core.exec.latched_store = 0#1 ∧ qx.core.exec.latched_branch = 0#1 ∧
          qx.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
          FetchMemInv cid shared (core.pc &&& ~~~1#32)
            qx.core.mem qx.core.dec qx.core.exec.pcpi_insn ∧
          FetchNoQuantaRd qx.core.dec ∧ qx.core.mem.mem_valid = 1#1 ∧
          qx.core.mem.mem_instr = 1#1 ∧ fetchRank qx.core.mem qx.core.dec ≤ m + 1
        obtain ⟨d, qR, hrunD, hshD, hPR, hR⟩ := runPicoCoreStream_wait_sh_const cid shared envs
          readys hlive P (fun qx tx hPx _ => by
            rcases hPx with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
            obtain ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', hrk⟩ :=
              fetchWait_wait_stutter_stream cid qx core shared (envs tx) r1 r2 r3 r4 r5 r6 r7
                ⟨r8, r9⟩
            exact ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', by rw [hrk]; exact r10⟩)
          q t ⟨hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hbus.1, hbus.2, hle⟩
        rcases hPR with ⟨r1, r2, r3, r4, r5, r6, r7, _, _, r10⟩
        exact ⟨d, qR, hrunD, hshD, r1, r2, r3, r4, r5, r6, r7, r10, Or.inr hR⟩
    rcases hready with ⟨d, qR, hrunD, hshD, hrmR, hcsR, hstR, hbrR, hnpcR, hfmiR, hnqrR, hleR, hvr⟩
    have hstep1 : stepPicoCore cid qR shared (envs (t + d)) (readys (t + d)) =
        ((picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1, shared) ∧
        (picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1.cpuregs =
          qR.cpuregs := by
      rcases hvr with hv0 | hr1
      · rw [stepPicoCore_memReady_irrel cid qR shared (envs (t + d)) (readys (t + d)) hv0]
        exact fetchWait_step_no_shared cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32) true
          hcsR hstR hbrR hfmiR hnqrR
      · rw [hr1]
        exact fetchWait_step_no_shared cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32) true
          hcsR hstR hbrR hfmiR hnqrR
    let q1 := (picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1
    have hadv := fetchMem_advance_one cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcsR hbrR hrmR.2.2.2.2.1 hnpcR hrmR.2.2.2.1 hrmR.2.2.2.2.2.1
      hrmR.2.2.2.2.2.2.1 hfmiR
    have hpost := fetchAdvancePost_to_cleanBoundary cid qR q1 core shared
      (by rw [hstep1.2]; exact hrmR.1) (by rw [hstep1.2]; exact hrmR.2.1)
      (by rw [hstep1.2]; exact hrmR.2.2.1) hnqrR hnqrPc hfmiR hadv
    have hrunD1 : runPicoCoreStream cid q shared envs readys t (d + 1) = (q1, shared) := by
      rw [runPicoCoreStream_add, hrunD]; dsimp only; rw [runPicoCoreStream_one]; exact hstep1.1
    rcases hpost with ⟨_, _, hlt, hcs1, hst1, hbr1, hnpc1, hfmi1, hnqr1, hrm1⟩ | ⟨_, hcb1, hst1⟩
    · obtain ⟨k2, q2, hk2, hrun2, hsh2, hcb2, hst2⟩ :=
        ih q1 (t + (d + 1)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hleR))
          hrm1 hcs1 hst1 hbr1 hnpc1 hfmi1 hnqr1
      refine ⟨d + 1 + k2, q2, Nat.lt_of_lt_of_le (Nat.succ_pos d) (Nat.le_add_right _ _),
        by rw [runPicoCoreStream_add, hrunD1]; exact hrun2, fun j hj => ?_, hcb2, hst2⟩
      by_cases hjd : j ≤ d
      · exact hshD j hjd
      · have hjge : d + 1 ≤ j := Nat.lt_of_not_ge hjd
        have hj1 : j = d + 1 + (j - (d + 1)) := (Nat.add_sub_of_le hjge).symm
        rw [hj1, runPicoCoreStream_add, hrunD1]
        exact hsh2 (j - (d + 1)) (Nat.sub_le_of_le_add (by rwa [Nat.add_comm]))
    · refine ⟨d + 1, q1, Nat.succ_pos d, hrunD1, fun j hj => ?_, hcb1, hst1⟩
      by_cases hjd : j ≤ d
      · exact hshD j hjd
      · have hjeq : j = d + 1 := Nat.le_antisymm hj (Nat.lt_of_not_ge hjd)
        subst hjeq; rw [hrunD1]

/-! ## 4. Full-Memory `st100.rams` Characterization & Fast Periodic-Orbit Witness (`<= std3`) -/

/-- Arbitrary non-zero power-on SRAM pattern (`0xDEAD_BEEF#32` in every word of all 4 RAMs). -/
@[expose] def fiveCoreDeadBeefInitRams : BioRams4 :=
  fun _ => { mem := fun _ => 0xDEAD_BEEF#32, q := 0#32 }

private def apbIdleRec' : ApbSlaveIn :=
  { psel := 0#1, paddr := 0#12, penable := 0#1, pwrite := 0#1, pwdata := 0#32 }

private theorem bioClosedInApbImem_mk_self' (j : CoreId) (apb : ApbSlaveIn) :
    bioClosedInApbImem (mkBioClosedLoopApbImemIn j apb) j = apb := by
  rcases j with ⟨nj, hnj⟩; match nj, hnj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem bioClosedInApbImem_mk_ne' (j k : CoreId) (apb : ApbSlaveIn) (hne : k ≠ j) :
    bioClosedInApbImem (mkBioClosedLoopApbImemIn j apb) k = apbIdleRec' := by
  rcases j with ⟨nj, hnj⟩; rcases k with ⟨nk, hnk⟩
  have hnv : nk ≠ nj := fun h => hne (Fin.ext h)
  match nj, hnj, nk, hnk with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hnv
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

/-- Exact all-`1,024`-word characterization of `(st100.rams c).mem` after the `100`-cycle
`11,849`-FF `runBioBdmaClosedLoop` load from arbitrary `initRams : BioRams4`. -/
theorem fiveCore_st100_rams_mem_eq (initRams : BioRams4) (c : CoreId) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100
    (st100.rams c).mem = fun a =>
      (applyWordWritesOpt fiveCoreImemLoadList c a).getD ((initRams c).mem a) := by
  have hDrives : DrivesImemWordList fiveCoreImemLoadList fiveCoreImemLoadTrace := by
    intro idx hIdx
    have hLen : fiveCoreImemLoadList.length = 25 := rfl
    have hIdxLt : idx < 25 := hLen ▸ hIdx
    have h4Lt : ∀ d < 4, 4 * idx + d < 100 := fun d hd =>
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hIdxLt)) 4)
          (by decide))
    have h4Div : ∀ d < 4, (4 * idx + d) / 4 = idx := fun d hd => by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]
    have h4Mod : ∀ d < 4, (4 * idx + d) % 4 = d := fun d hd => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    have hGetD : fiveCoreImemLoadList.getD idx (⟨0, by decide⟩, 0#10, 0#32) =
        fiveCoreImemLoadList[idx] := by
      rw [List.getD_eq_getElem?_getD, getElem?_pos fiveCoreImemLoadList idx hIdx]; rfl
    rcases hE : fiveCoreImemLoadList[idx] with ⟨j, word, w⟩
    rw [hE] at hGetD; dsimp only
    refine ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, fun d hd k hne => ?_⟩
    · have hp := fiveCoreImemLoadTrace_pins (4 * idx + d)
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    · unfold fiveCoreImemLoadTrace
      simp only [h4Lt 0 (by decide), ↓reduceIte, h4Div 0 (by decide), h4Mod 0 (by decide), hGetD,
        show (0 : Nat) < 2 by decide]
      exact bioClosedInApbImem_mk_self' j _
    · unfold fiveCoreImemLoadTrace
      simp only [h4Lt 1 (by decide), ↓reduceIte, h4Div 1 (by decide), h4Mod 1 (by decide), hGetD,
        show (1 : Nat) < 2 by decide]
      exact bioClosedInApbImem_mk_self' j _
    · unfold fiveCoreImemLoadTrace
      simp only [h4Lt 2 (by decide), ↓reduceIte, h4Div 2 (by decide), h4Mod 2 (by decide), hGetD,
        show ¬((2 : Nat) < 2) by decide]
      exact congrArg (·.psel) (bioClosedInApbImem_mk_self' j _)
    · unfold fiveCoreImemLoadTrace
      simp only [h4Lt 3 (by decide), ↓reduceIte, h4Div 3 (by decide), h4Mod 3 (by decide), hGetD,
        show ¬((3 : Nat) < 2) by decide]
      exact congrArg (·.psel) (bioClosedInApbImem_mk_self' j _)
    · unfold fiveCoreImemLoadTrace
      simp only [h4Lt d hd, ↓reduceIte, h4Div d hd, hGetD]
      by_cases hp : (4 * idx + d) % 4 < 2
      · simp only [hp, ↓reduceIte, bioClosedInApbImem_mk_ne' j k _ hne]; rfl
      · simp only [hp, ↓reduceIte, bioClosedInApbImem_mk_ne' j k _ hne]; rfl
  have hLoad := runBioBdmaClosedLoop_load_wordList fiveCoreImemLoadList
    (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace
    (bioBdmaImemLoadInv_default initRams) hDrives
  have h100 : (4 * fiveCoreImemLoadList.length : Nat) = 100 := rfl
  have hEq : runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace
      (4 * fiveCoreImemLoadList.length) =
      runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams) fiveCoreImemLoadTrace 100 := by
    rw [h100]
  rw [hEq] at hLoad
  funext a; exact hLoad.2.1 c a

private noncomputable def stepSliceFast (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (pins : CoreSliceHostPins) : CoreSliceLocalState × BioSharedState :=
  let pcSt := s.pcSt
  let cSt := s.coreSt
  let memReady :=
    pcSt.mem_valid_d &&& (BitVec.ofBool (pcSt.dead_cycle == 0#1) &&& cSt.core.mem.mem_valid)
  let mergedReady :=
    if pcSt.ext_addr != 0#1 then
      pins.dma_ready &&& BitVec.ofBool (pins.dma_owner == BitVec.ofNat 2 cid.val)
    else memReady
  let mergedRdata := if pcSt.ext_addr != 0#1 then pins.dma_rdata else s.ram.q
  let (cRun, cOut) := picoRv32EvalStep cSt
    { resetn := 1#1, mem_ready := mergedReady, mem_rdata := mergedRdata
    , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := pcSt.core_clk_count }
  let pcIn : PerCoreGlueIn :=
    { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
    , ctl_action_sync := pins.ctl_action_sync, en := pins.en
    , clkdiv_restart := pins.clkdiv_restart, a_restart := 0#1
    , use_extclk_aclk := pins.use_extclk_aclk, extclk_gpio_aclk := pins.extclk_gpio
    , gpio_in_sync1 := pins.gpio_in_sync1, penable := pins.penable
    , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
    , mach_regfifo_wr := cOut.regfifo_wr
    , regfifo_readable := mkFifoFlags4 (fun i => (sh.fifos.get i).readable)
    , regfifo_writable := mkFifoFlags4 (fun i => (sh.fifos.get i).writable)
    , stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := pins.apbs_imem.psel, apbs_imem_pwrite := pins.apbs_imem.pwrite
    , apbs_imem_penable := pins.apbs_imem.penable, apbs_imem_paddr := pins.apbs_imem.paddr
    , apbs_imem_pwdata := pins.apbs_imem.pwdata, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := s.ram.q, dma_ready := pins.dma_ready
    , dma_owner := pins.dma_owner, dma_rdata := pins.dma_rdata }
  let (pcRun, pcOut) := perCoreGlueEvalStep pcSt pcIn
  let cNext := if (1#1 &&& pcOut.core_clk_en) != 0#1 then cRun else cSt
  let (imemRun, imemOut) := imemRamStepSpec s.imemSt
    { tick_clk_neg := pins.tick_aclk_neg, addr := pcOut.ram_addr, d := pcOut.ram_wr_data
    , wr_n := pcOut.imem_wr_n, ce_n := pcOut.imem_ce_n, wr_mask_n := pcOut.imem_wr_mask_n
    , rbs_ramtrm := pins.rbif_ramtrm, rb_q := s.ram.q }
  let ram' := bioram1kx32StepFast s.ram imemOut.mem
  let sh' := applyHwOutToShared cid sh cOut (pcOut.stall != 0#1) (pcOut.merged_mem_ready != 0#1)
  ({ coreSt := cNext, pcSt := pcRun, imemSt := imemRun, ram := ram' }, sh')

private noncomputable def runSliceFast (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) : Nat → CoreSliceLocalState × BioSharedState
  | 0 => (s, sh)
  | n + 1 =>
    let p := stepSliceFast cid s sh {}
    runSliceFast cid p.1 p.2 n

private theorem stepSliceFast_eq (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (pins : CoreSliceHostPins) :
    let (s', sh', _) := stepCoreSliceClosedLoop cid s sh pins
    (s', sh') = stepSliceFast cid s sh pins := by
  dsimp only [stepCoreSliceClosedLoop, stepSliceFast]
  rw [stepCoreSliceFn_eq_eval]
  dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn]
  have h1 : ((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| 0#1) = 1#1 := rfl
  have h2 : (if (0#1 : BitVec 1) != 0#1 then s.imemSt.undft_q else s.ram.q) = s.ram.q := rfl
  have h3 : (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false := rfl
  have h4 : ((0#1 &&& pins.tick_aclk_neg) != 0#1) = false := by
    have : (0#1 &&& pins.tick_aclk_neg) = 0#1 := BitVec.zero_and; rw [this]; rfl
  simp only [h1, h2, h3, h4, QuartzSimp.bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte]
  let cOut := (picoRv32EvalStep s.coreSt
    { resetn := 1#1
    , mem_ready := if s.pcSt.ext_addr != 0#1 then
        pins.dma_ready &&& BitVec.ofBool (pins.dma_owner == BitVec.ofNat 2 cid.val)
      else s.pcSt.mem_valid_d &&& (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&&
        s.coreSt.core.mem.mem_valid)
    , mem_rdata := if s.pcSt.ext_addr != 0#1 then pins.dma_rdata else s.ram.q
    , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count }).2
  let pcIn : PerCoreGlueIn :=
    { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
    , ctl_action_sync := pins.ctl_action_sync, en := pins.en
    , clkdiv_restart := pins.clkdiv_restart, a_restart := 0#1
    , use_extclk_aclk := pins.use_extclk_aclk, extclk_gpio_aclk := pins.extclk_gpio
    , gpio_in_sync1 := pins.gpio_in_sync1, penable := pins.penable
    , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
    , mach_regfifo_wr := cOut.regfifo_wr
    , regfifo_readable := mkFifoFlags4 (fun i => (sh.fifos.get i).readable)
    , regfifo_writable := mkFifoFlags4 (fun i => (sh.fifos.get i).writable)
    , stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := pins.apbs_imem.psel, apbs_imem_pwrite := pins.apbs_imem.pwrite
    , apbs_imem_penable := pins.apbs_imem.penable, apbs_imem_paddr := pins.apbs_imem.paddr
    , apbs_imem_pwdata := pins.apbs_imem.pwdata, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := s.ram.q, dma_ready := pins.dma_ready
    , dma_owner := pins.dma_owner, dma_rdata := pins.dma_rdata }
  have hpc1 := congrArg Prod.fst (qPerCoreGlue_stepFn_eq_eval s.pcSt pcIn)
  have hpc2 := congrArg Prod.snd (qPerCoreGlue_stepFn_eq_eval s.pcSt pcIn)
  dsimp only at hpc1 hpc2
  rw [show PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s.pcSt.toQ pcIn.toQ).1 =
        (perCoreGlueEvalStep s.pcSt pcIn).1 from hpc1,
      show PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.pcSt.toQ pcIn.toQ).2 =
        (perCoreGlueEvalStep s.pcSt pcIn).2 from hpc2,
      ← bioram1kx32StepFast_eq]

private theorem runSliceFast_eq (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (t0 n : Nat) :
    runCoreSliceClosedLoop cid s sh (fun _ => {}) t0 n = runSliceFast cid s sh n := by
  induction n generalizing s sh t0 with
  | zero => rfl
  | succ m ih =>
    dsimp only [runCoreSliceClosedLoop, runSliceFast]
    have hs := stepSliceFast_eq cid s sh {}
    rcases h1 : stepCoreSliceClosedLoop cid s sh {} with ⟨s1, sh1, _⟩
    rw [h1] at hs; dsimp only at hs
    rw [show (stepSliceFast cid s sh {}).1 = s1 from (congrArg Prod.fst hs).symm,
        show (stepSliceFast cid s sh {}).2 = sh1 from (congrArg Prod.snd hs).symm]
    exact ih _ _ (t0 + 1)

private theorem runSliceFast_add (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (a b : Nat) :
    runSliceFast cid s sh (a + b) =
      let p := runSliceFast cid s sh a
      runSliceFast cid p.1 p.2 b := by
  induction a generalizing s sh with
  | zero => simp [runSliceFast]
  | succ m ih => simp only [Nat.succ_add, runSliceFast]; exact ih _ _

-- ### Initial `bioram1kx32.q` Erasure (`k = 0..3`, exact bit-for-bit equality for all `k ≥ 4`)

private def SliceEqModCapQ (s1 s2 : CoreSliceLocalState) : Prop :=
  s1.coreSt = s2.coreSt ∧
  { s1.pcSt with host_mem_rdata_capture := 0#32 } =
    { s2.pcSt with host_mem_rdata_capture := 0#32 } ∧
  s1.imemSt = s2.imemSt ∧
  s1.ram.mem = s2.ram.mem

private theorem pcGlue_eq_mod_cap_fields {a b : PerCoreGlueState}
    (h : { a with host_mem_rdata_capture := 0#32 } = { b with host_mem_rdata_capture := 0#32 }) :
    b = { a with host_mem_rdata_capture := b.host_mem_rdata_capture } := by
  cases a; cases b; simp_all only [PerCoreGlueState.mk.injEq]

private theorem perCoreGlueEvalStep_modCap (st : PerCoreGlueState) (inp : PerCoreGlueIn)
    (h : BitVec 32) :
    let r1 := perCoreGlueEvalStep st inp
    let r2 := perCoreGlueEvalStep { st with host_mem_rdata_capture := h } inp
    r2.1 = r1.1 ∧ r2.2.stall = r1.2.stall ∧ r2.2.core_clk_en = r1.2.core_clk_en ∧
    r2.2.merged_mem_ready = r1.2.merged_mem_ready ∧ r2.2.ram_addr = r1.2.ram_addr ∧
    r2.2.ram_wr_data = r1.2.ram_wr_data ∧ r2.2.imem_wr_n = r1.2.imem_wr_n ∧
    r2.2.imem_ce_n = r1.2.imem_ce_n ∧ r2.2.imem_wr_mask_n = r1.2.imem_wr_mask_n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepSliceFast_modCap_eq (cid : CoreId) (s1 s2 : CoreSliceLocalState)
    (sh : BioSharedState) (hMod : SliceEqModCapQ s1 s2) (hQ : s1.ram.q = s2.ram.q) :
    stepSliceFast cid s1 sh {} = stepSliceFast cid s2 sh {} := by
  rcases s1 with ⟨c1, pc1, im1, ⟨rm1, rq1⟩⟩
  rcases s2 with ⟨c2, pc2, im2, ⟨rm2, rq2⟩⟩
  rcases hMod with ⟨rfl, hpc, rfl, rfl⟩
  dsimp only at hQ hpc; subst hQ
  have hpcEq := pcGlue_eq_mod_cap_fields hpc; rw [hpcEq]
  dsimp only [stepSliceFast]
  generalize picoRv32EvalStep c1
    { resetn := 1#1
    , mem_ready := if pc1.ext_addr != 0#1 then
        0#1 &&& BitVec.ofBool (0#2 == BitVec.ofNat 2 cid.val)
      else pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&& c1.core.mem.mem_valid)
    , mem_rdata := if pc1.ext_addr != 0#1 then 0#32 else rq1
    , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := pc1.core_clk_count } = cRes
  rcases cRes with ⟨cRun, cOut⟩
  have hp := perCoreGlueEvalStep_modCap pc1
    { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
    , ctl_action_sync := 0#1, en := 1#1, clkdiv_restart := 0#1, a_restart := 0#1
    , use_extclk_aclk := 0#1, extclk_gpio_aclk := 0#5, gpio_in_sync1 := 0#32, penable := 0#1
    , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
    , mach_regfifo_wr := cOut.regfifo_wr
    , regfifo_readable := mkFifoFlags4 (fun i => (sh.fifos.get i).readable)
    , regfifo_writable := mkFifoFlags4 (fun i => (sh.fifos.get i).writable)
    , stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := 0#1, apbs_imem_pwrite := 0#1, apbs_imem_penable := 0#1
    , apbs_imem_paddr := 0#12, apbs_imem_pwdata := 0#32, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := rq1
    , dma_ready := 0#1, dma_owner := 0#2, dma_rdata := 0#32 } pc2.host_mem_rdata_capture
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem perCoreGlueEvalStep_modCapQ (st : PerCoreGlueState) (inp : PerCoreGlueIn)
    (h q2 : BitVec 32) :
    let r1 := perCoreGlueEvalStep st inp
    let r2 := perCoreGlueEvalStep { st with host_mem_rdata_capture := h }
      { inp with ram_rd_data := q2 }
    { r1.1 with host_mem_rdata_capture := 0#32 } = { r2.1 with host_mem_rdata_capture := 0#32 } ∧
    r2.2.stall = r1.2.stall ∧ r2.2.core_clk_en = r1.2.core_clk_en ∧
    r2.2.merged_mem_ready = r1.2.merged_mem_ready ∧ r2.2.ram_addr = r1.2.ram_addr ∧
    r2.2.ram_wr_data = r1.2.ram_wr_data ∧ r2.2.imem_wr_n = r1.2.imem_wr_n ∧
    r2.2.imem_ce_n = r1.2.imem_ce_n ∧ r2.2.imem_wr_mask_n = r1.2.imem_wr_mask_n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepSliceFast_modCapQ_pres (cid : CoreId) (s1 s2 : CoreSliceLocalState)
    (sh : BioSharedState) (hMod : SliceEqModCapQ s1 s2)
    (hExt : s2.pcSt.ext_addr = 0#1) (hMr : sliceLocalMemReady s2 = false)
    (hNotLd : s2.coreSt.core.exec.cpu_state ≠ cpuStateLdmem)
    (hPhw : s2.coreSt.core.mem.mem_state = 1#2 → s2.coreSt.core.mem.prefetched_high_word = 0#1)
    (hEn : s2.pcSt.en_sync = 1#1) :
    let (s1', sh1') := stepSliceFast cid s1 sh {}
    let (s2', sh2') := stepSliceFast cid s2 sh {}
    SliceEqModCapQ s1' s2' ∧ sh1' = sh2' ∧
    (s2.coreSt.core.mem.mem_valid = 1#1 → s1'.ram.q = s2'.ram.q) := by
  rcases s1 with ⟨c1, pc1, im1, ⟨rm1, rq1⟩⟩
  rcases s2 with ⟨c2, pc2, im2, ⟨rm2, rq2⟩⟩
  rcases hMod with ⟨rfl, hpc, rfl, rfl⟩
  dsimp only at hpc
  have hpcEq := pcGlue_eq_mod_cap_fields hpc; rw [hpcEq] at hExt hMr hEn ⊢
  dsimp only [stepSliceFast, sliceLocalMemReady] at hExt hMr hNotLd hPhw hEn ⊢
  have hmr0 : pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&&
      c1.core.mem.mem_valid) = 0#1 :=
    (by decide : ∀ a b c : BitVec 1, ((a != 0#1) && (b == 0#1) && (c != 0#1)) = false →
      (a &&& (BitVec.ofBool (b == 0#1) &&& c)) = 0#1) _ _ _ hMr
  have hExtF : (pc1.ext_addr != 0#1) = false := by rw [hExt]; rfl
  have hcore :
      picoRv32EvalStep c1
        { resetn := 1#1
        , mem_ready := if pc1.ext_addr != 0#1 then
            0#1 &&& BitVec.ofBool (0#2 == BitVec.ofNat 2 cid.val)
          else pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&&
            c1.core.mem.mem_valid)
        , mem_rdata := if pc1.ext_addr != 0#1 then 0#32 else rq1
        , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
        , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
        , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
        , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
        , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
        , core_id := BitVec.ofNat 2 cid.val, clk_count := pc1.core_clk_count } =
      picoRv32EvalStep c1
        { resetn := 1#1
        , mem_ready := if pc1.ext_addr != 0#1 then
            0#1 &&& BitVec.ofBool (0#2 == BitVec.ofNat 2 cid.val)
          else pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&&
            c1.core.mem.mem_valid)
        , mem_rdata := if pc1.ext_addr != 0#1 then 0#32 else rq2
        , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
        , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
        , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
        , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
        , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
        , core_id := BitVec.ofNat 2 cid.val, clk_count := pc1.core_clk_count } := by
    simp only [hExtF, Bool.false_eq_true, ↓reduceIte]
    exact picoRv32EvalStep_rdata_irrel_of_not_ready c1 _ rq2 hmr0 hNotLd hPhw
  rw [hcore]
  have hmvEq : (picoRv32EvalStep c1
      { resetn := 1#1
      , mem_ready := if pc1.ext_addr != 0#1 then
          0#1 &&& BitVec.ofBool (0#2 == BitVec.ofNat 2 cid.val)
        else pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&&
          c1.core.mem.mem_valid)
      , mem_rdata := if pc1.ext_addr != 0#1 then 0#32 else rq2
      , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
      , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
      , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
      , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
      , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
      , core_id := BitVec.ofNat 2 cid.val, clk_count := pc1.core_clk_count }).2.mem_valid =
      c1.core.mem.mem_valid := rfl
  generalize picoRv32EvalStep c1
    { resetn := 1#1
    , mem_ready := if pc1.ext_addr != 0#1 then
        0#1 &&& BitVec.ofBool (0#2 == BitVec.ofNat 2 cid.val)
      else pc1.mem_valid_d &&& (BitVec.ofBool (pc1.dead_cycle == 0#1) &&&
        c1.core.mem.mem_valid)
    , mem_rdata := if pc1.ext_addr != 0#1 then 0#32 else rq2
    , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := pc1.core_clk_count } = cRes at hmvEq ⊢
  rcases cRes with ⟨cRun, cOut⟩
  let pcIn1 : PerCoreGlueIn :=
    { core_id := BitVec.ofNat 2 cid.val, reset_n := 1#1, cmatpg := 0#1
    , ctl_action_sync := 0#1, en := 1#1, clkdiv_restart := 0#1, a_restart := 0#1
    , use_extclk_aclk := 0#1, extclk_gpio_aclk := 0#5, gpio_in_sync1 := 0#32, penable := 0#1
    , quanta_halt := cOut.quanta_halt, mach_regfifo_rd := cOut.regfifo_rd
    , mach_regfifo_wr := cOut.regfifo_wr
    , regfifo_readable := mkFifoFlags4 (fun i => (sh.fifos.get i).readable)
    , regfifo_writable := mkFifoFlags4 (fun i => (sh.fifos.get i).writable)
    , stalling_for_event := cOut.stalling_for_event
    , apbs_imem_psel := 0#1, apbs_imem_pwrite := 0#1, apbs_imem_penable := 0#1
    , apbs_imem_paddr := 0#12, apbs_imem_pwdata := 0#32, mem_valid := cOut.mem_valid
    , mem_addr := cOut.mem_addr, mem_wdata := cOut.mem_wdata, mem_wstrb := cOut.mem_wstrb
    , mem_la_addr := cOut.mem_la_addr, ram_rd_data := rq1
    , dma_ready := 0#1, dma_owner := 0#2, dma_rdata := 0#32 }
  have hp := perCoreGlueEvalStep_modCapQ pc1 pcIn1 pc2.host_mem_rdata_capture rq2
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp only [pcIn1] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  change SliceEqModCapQ _ _ ∧ _
  rw [h2, h3, h4, h5, h6, h7, h8, h9]
  refine ⟨⟨rfl, h1, rfl, ?_⟩, rfl, fun hv1 => ?_⟩
  · dsimp only [bioram1kx32StepFast, imemRamStepSpec]
    split
    · split <;> rfl
    · rfl
  · dsimp only [bioram1kx32StepFast, imemRamStepSpec, perCoreGlueEvalStep, pcIn1]
    have hcen : BitVec.ofBool ((cOut.mem_valid |||
        (pc1.psel_sync1 &&& BitVec.ofBool (pc1.en_sync == 0#1))) == 0#1) = 0#1 := by
      rw [hmvEq, hv1, hEn]
      exact (by decide : ∀ x : BitVec 1,
        BitVec.ofBool ((1#1 ||| (x &&& BitVec.ofBool ((1#1 : BitVec 1) == 0#1))) == 0#1) = 0#1) _
    rw [hcen]; simp only [↓reduceIte]

-- ### `core_clk_count`-Independence & Periodic-Orbit Theorem (`CoreSliceStreamOk`)

private def withClk (s : CoreSliceLocalState) (c : BitVec 30) : CoreSliceLocalState :=
  { s with pcSt := { s.pcSt with core_clk_count := c } }

private theorem picoRegsBioLookup_clk_irrel (st : PicoRegsBioState)
    (rn wn r1 r2 : BitVec 1) (wa ra1 ra2 : BitVec 6) (wd f0 f1 f2 f3 gp ev : BitVec 32)
    (cid : BitVec 2) (c1 c2 : BitVec 30) (raddr : BitVec 6) (hne : raddr ≠ 31#6) :
    picoRegsBioLookup st
      { reset_n := rn, wen := wn, ren1 := r1, ren2 := r2, waddr := wa, raddr1 := ra1
      , raddr2 := ra2, wdata := wd, regfifo_rdata_0 := f0, regfifo_rdata_1 := f1
      , regfifo_rdata_2 := f2, regfifo_rdata_3 := f3, gpio_pins := gp
      , aggregated_events := ev, core_id := cid, clk_count := c1 } raddr =
    picoRegsBioLookup st
      { reset_n := rn, wen := wn, ren1 := r1, ren2 := r2, waddr := wa, raddr1 := ra1
      , raddr2 := ra2, wdata := wd, regfifo_rdata_0 := f0, regfifo_rdata_1 := f1
      , regfifo_rdata_2 := f2, regfifo_rdata_3 := f3, gpio_pins := gp
      , aggregated_events := ev, core_id := cid, clk_count := c2 } raddr := by
  dsimp only [picoRegsBioLookup]; simp [beq_false_of_ne hne]

private theorem bv6_ne31_of_bv5_ne31 {x : BitVec 5} (h : x ≠ 31#5) :
    ((0#1 ++ x).cast (by decide) : BitVec 6) ≠ 31#6 := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_shiftLeft, Nat.zero_or] at hn
  exact hn

private theorem stepSliceFast_clk_irrel (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (c : BitVec 30) (hEn : s.pcSt.en_sync = 1#1)
    (hr1 : s.coreSt.core.dec.decoded_rs1 ≠ 31#5) (hr2 : s.coreSt.core.dec.decoded_rs2 ≠ 31#5) :
    stepSliceFast cid (withClk s c) sh {} =
      let p := stepSliceFast cid s sh {}
      (withClk p.1 (c + 1#30), p.2) := by
  have h1 : ((0#1 ++ s.coreSt.core.dec.decoded_rs1).cast (by decide) : BitVec 6) ≠ 31#6 :=
    bv6_ne31_of_bv5_ne31 hr1
  have h2 : ((0#1 ++ s.coreSt.core.dec.decoded_rs2).cast (by decide) : BitVec 6) ≠ 31#6 :=
    bv6_ne31_of_bv5_ne31 hr2
  have hpico : ∀ (inp : PicoRv32In),
      picoRv32EvalStep s.coreSt { inp with clk_count := c } =
      picoRv32EvalStep s.coreSt inp := fun inp => by
    dsimp only [picoRv32EvalStep, wbCombEval, picoRegsBioEvalNext, picoRegsBioEvalOut]
    rw [picoRegsBioLookup_clk_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c inp.clk_count _ h1,
        picoRegsBioLookup_clk_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c inp.clk_count _ h2]
  dsimp only [stepSliceFast, withClk]
  let inp0 : PicoRv32In :=
    { resetn := 1#1
    , mem_ready := if s.pcSt.ext_addr != 0#1 then
        (0#1 : BitVec 1) &&& BitVec.ofBool ((0#2 : BitVec 2) == BitVec.ofNat 2 cid.val)
      else s.pcSt.mem_valid_d &&& (BitVec.ofBool (s.pcSt.dead_cycle == 0#1) &&&
        s.coreSt.core.mem.mem_valid)
    , mem_rdata := if s.pcSt.ext_addr != 0#1 then 0#32 else s.ram.q
    , regfifo_rdata_0 := (sh.fifos.get ⟨0, by decide⟩).peek
    , regfifo_rdata_1 := (sh.fifos.get ⟨1, by decide⟩).peek
    , regfifo_rdata_2 := (sh.fifos.get ⟨2, by decide⟩).peek
    , regfifo_rdata_3 := (sh.fifos.get ⟨3, by decide⟩).peek
    , gpio_pins := sh.gpio.visibleInPins, aggregated_events := sh.aggregatedEvents
    , core_id := BitVec.ofNat 2 cid.val, clk_count := s.pcSt.core_clk_count }
  have hp0 : picoRv32EvalStep s.coreSt { inp0 with clk_count := c } =
      picoRv32EvalStep s.coreSt inp0 := hpico inp0
  rw [show picoRv32EvalStep s.coreSt { inp0 with clk_count := c } =
      picoRv32EvalStep s.coreSt inp0 from hp0]
  have hpc : ∀ pcIn : PerCoreGlueIn,
      perCoreGlueEvalStep { s.pcSt with core_clk_count := c } pcIn =
        ({ (perCoreGlueEvalStep s.pcSt pcIn).1 with core_clk_count := c + 1#30 },
         { (perCoreGlueEvalStep s.pcSt pcIn).2 with core_clk_count := c }) := fun pcIn => by
    dsimp only [perCoreGlueEvalStep]; rw [hEn]
    simp only [show ((1#1 : BitVec 1) == 0#1) = false from rfl, BitVec.ofBool_false]
    rfl
  rw [hpc]

private def sliceLocalOrIdleOkB (cid : CoreId) (s : CoreSliceLocalState) (sh : BioSharedState) :
    Bool :=
  let addr : BitVec 32 := (s.coreSt.core.mem.mem_addr_hi ++ 0#2).cast (by decide)
  let rdataOk := s.ram.q == bioReadWord32 cid sh addr
  let waitOk := (!sliceLocalMemReady s) &&
    (s.coreSt.core.mem.mem_state != 1#2 || s.coreSt.core.mem.prefetched_high_word == 0#1) &&
    (s.coreSt.core.exec.cpu_state != cpuStateLdmem ||
      (s.coreSt.core.exec.latched_branch == 0#1 && s.coreSt.core.mem.mem_do_rinst == 0#1))
  (s.pcSt.en_sync == 1#1 && s.pcSt.ext_addr == 0#1 && (rdataOk || waitOk)) ||
  (s.pcSt.en_sync == 1#1 && s.coreSt.core.mem.mem_valid == 0#1 &&
    s.coreSt.core.exec.cpu_state != cpuStateLdmem &&
    (s.coreSt.core.mem.mem_state != 1#2 || s.coreSt.core.mem.prefetched_high_word == 0#1))

private theorem sliceLocalOrIdleOk_of_bool {cid : CoreId} {s : CoreSliceLocalState}
    {sh : BioSharedState} (h : sliceLocalOrIdleOkB cid s sh = true) :
    CoreSliceLocalOrIdleOk cid s sh := by
  unfold sliceLocalOrIdleOkB at h; unfold CoreSliceLocalOrIdleOk CoreSliceLocalCycleOk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hen, hext⟩, hrd | ⟨⟨hwait, hphw⟩, hld⟩⟩ | ⟨⟨⟨hen, hv0⟩, hnotLd⟩, hphw⟩
  · exact Or.inl ⟨hen, hext, Or.inl hrd⟩
  · refine Or.inl ⟨hen, hext, Or.inr ⟨hwait, fun h1 => ?_, fun h2 => ?_⟩⟩
    · rcases hphw with hne | heq
      · exact absurd h1 hne
      · exact heq
    · rcases hld with hne | heq
      · exact absurd h2 hne
      · exact heq
  · refine Or.inr ⟨hen, hv0, hnotLd, fun h1 => ?_⟩
    rcases hphw with hne | heq
    · exact absurd h1 hne
    · exact heq

private def sliceTailStepOkB (cid : CoreId) (s : CoreSliceLocalState) (sh : BioSharedState) :
    Bool :=
  sliceLocalOrIdleOkB cid s sh && s.pcSt.en_sync == 1#1 &&
  s.coreSt.core.dec.decoded_rs1 != 31#5 && s.coreSt.core.dec.decoded_rs2 != 31#5 &&
  (s.coreSt.core.mem.mem_wstrb == 0#4 || s.coreSt.core.mem.mem_valid == 0#1)

private def gpioEqB (a b : GpioState) : Bool :=
  a.out == b.out && a.dir == b.dir && a.outSnapped == b.outSnapped &&
  a.dirSnapped == b.dirSnapped && a.rawInPins == b.rawInPins && a.inSnapped == b.inSnapped &&
  a.outInvert == b.outInvert && a.oeInvert == b.oeInvert && a.inInvert == b.inInvert &&
  a.snapOut == b.snapOut && a.snapOutWhich == b.snapOutWhich && a.snapIn == b.snapIn &&
  a.snapInWhich == b.snapInWhich

private theorem gpioEqB_sound {a b : GpioState} (h : gpioEqB a b = true) : a = b := by
  cases a; cases b; unfold gpioEqB at h; simp_all

private def fifoEqB (a b : BioFifo) : Bool :=
  a.entries == b.entries && a.lastRead == b.lastRead

private theorem fifoEqB_sound {a b : BioFifo} (h : fifoEqB a b = true) : a = b := by
  cases a; cases b; unfold fifoEqB at h; simp_all

private def slicePeriodMatchB (sA : CoreSliceLocalState) (shA : BioSharedState)
    (sB : CoreSliceLocalState) (shB : BioSharedState) : Bool :=
  (PicoRv32State.qtype.pack sA.coreSt.toQ == PicoRv32State.qtype.pack sB.coreSt.toQ) &&
  (PerCoreGlueState.qtype.pack ({ sA.pcSt with core_clk_count := 0#30 }).toQ ==
   PerCoreGlueState.qtype.pack ({ sB.pcSt with core_clk_count := 0#30 }).toQ) &&
  (sA.imemSt.undft_q == sB.imemSt.undft_q) && (sA.ram.q == sB.ram.q) &&
  (shA.eventBits == shB.eventBits) && gpioEqB shA.gpio shB.gpio &&
  fifoEqB (shA.fifos.get 0) (shB.fifos.get 0) &&
  fifoEqB (shA.fifos.get 1) (shB.fifos.get 1) &&
  fifoEqB (shA.fifos.get 2) (shB.fifos.get 2) &&
  fifoEqB (shA.fifos.get 3) (shB.fifos.get 3)

private theorem stepSliceFast_noStore_preserves_mem (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (hEn : s.pcSt.en_sync = 1#1)
    (hNoSt : s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1) :
    let (s', sh') := stepSliceFast cid s sh {}
    s'.ram.mem = s.ram.mem ∧ sh'.imems = sh.imems ∧ sh'.extMem = sh.extMem ∧
    sh'.filter = sh.filter ∧ sh'.irqCfg = sh.irqCfg ∧ sh'.fifoEvents = sh.fifoEvents := by
  dsimp only [stepSliceFast]
  have hwrn : ∀ pcIn : PerCoreGlueIn,
      pcIn.mem_wstrb = s.coreSt.core.mem.mem_wstrb → pcIn.mem_valid = s.coreSt.core.mem.mem_valid →
      (perCoreGlueEvalStep s.pcSt pcIn).2.imem_wr_n = 1#1 := fun pcIn hws hmv => by
    dsimp only [perCoreGlueEvalStep]; rw [hEn, hws, hmv]
    rcases hNoSt with h | h <;> simp [h]
  have hramMem : ∀ cmd : Bioram1kx32Cmd, cmd.gwen = 1#1 →
      (bioram1kx32StepFast s.ram cmd).mem = s.ram.mem := fun cmd hgw => by
    dsimp only [bioram1kx32StepFast]; rw [hgw]
    split
    · simp only [show ((1#1 : BitVec 1) = 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    · rfl
  have hshEq : ∀ (cOut : PicoRv32Out) (st mr : Bool),
      cOut.mem_valid = s.coreSt.core.mem.mem_valid →
      cOut.mem_wstrb = s.coreSt.core.mem.mem_wstrb →
      let sh' := applyHwOutToShared cid sh cOut st mr
      sh'.imems = sh.imems ∧ sh'.extMem = sh.extMem ∧ sh'.filter = sh.filter ∧
      sh'.irqCfg = sh.irqCfg ∧ sh'.fifoEvents = sh.fifoEvents := fun cOut st mr hmv hws => by
    dsimp only [applyHwOutToShared]
    rw [hmv, hws]
    rcases hNoSt with h | h <;>
      (simp only [h, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  refine ⟨hramMem _ (by dsimp only [imemRamStepSpec]; exact hwrn _ rfl rfl),
    (hshEq _ _ _ rfl rfl).1, (hshEq _ _ _ rfl rfl).2.1, (hshEq _ _ _ rfl rfl).2.2.1,
    (hshEq _ _ _ rfl rfl).2.2.2.1, (hshEq _ _ _ rfl rfl).2.2.2.2⟩

private theorem applyHwOutToShared_imems_frame (cid : CoreId) (sh : BioSharedState)
    (im2 : Vec4 Imem) (cOut : PicoRv32Out) (st mr : Bool)
    (hNoSt : cOut.mem_wstrb = 0#4 ∨ cOut.mem_valid = 0#1) :
    applyHwOutToShared cid { sh with imems := im2 } cOut st mr =
      { applyHwOutToShared cid sh cOut st mr with imems := im2 } := by
  dsimp only [applyHwOutToShared]
  have hnb : ((cOut.mem_valid != 0#1) && !(cOut.mem_instr != 0#1) &&
      (cOut.mem_wstrb != 0#4) && mr) = false := by
    rcases hNoSt with h | h <;> simp [h]
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rfl

private theorem stepSliceFast_imems_frame (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (im2 : Vec4 Imem) (hNoSt : s.coreSt.core.mem.mem_wstrb = 0#4 ∨
      s.coreSt.core.mem.mem_valid = 0#1) :
    stepSliceFast cid s { sh with imems := im2 } {} =
      let p := stepSliceFast cid s sh {}
      (p.1, { p.2 with imems := im2 }) := by
  dsimp only [stepSliceFast]
  exact Prod.ext rfl (applyHwOutToShared_imems_frame cid sh im2 _ _ _ hNoSt)

private noncomputable def checkPreGo (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) : Nat → Bool × CoreSliceLocalState × BioSharedState
  | 0 => (true, s, sh)
  | n + 1 =>
    if sliceLocalOrIdleOkB cid s sh &&
       (s.coreSt.core.mem.mem_wstrb == 0#4 || s.coreSt.core.mem.mem_valid == 0#1) then
      let p := stepSliceFast cid s sh {}
      checkPreGo cid p.1 p.2 n
    else (false, s, sh)

private noncomputable def checkTailGo (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (anyR : Bool) : Nat → Bool × Bool × CoreSliceLocalState × BioSharedState
  | 0 => (true, anyR, s, sh)
  | n + 1 =>
    if sliceTailStepOkB cid s sh then
      let r := anyR || sliceEffectiveReady s
      let p := stepSliceFast cid s sh {}
      checkTailGo cid p.1 p.2 r n
    else (false, anyR, s, sh)

private noncomputable def checkPeriodic (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (tStart per : Nat) : Bool :=
  let (okPre, sA, shA) := checkPreGo cid s0 sh0 tStart
  if !okPre then false
  else
    let (okTail, anyR, sB, shB) := checkTailGo cid sA shA false per
    okTail && anyR && slicePeriodMatchB sA shA sB shB

private theorem checkPreGo_sound (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (n : Nat) (h : (checkPreGo cid s0 sh0 n).1 = true) :
    (checkPreGo cid s0 sh0 n).2 = runSliceFast cid s0 sh0 n ∧
    ∀ j < n, let p := runSliceFast cid s0 sh0 j
      CoreSliceLocalOrIdleOk cid p.1 p.2 ∧
      (p.1.coreSt.core.mem.mem_wstrb = 0#4 ∨ p.1.coreSt.core.mem.mem_valid = 0#1) := by
  induction n generalizing s0 sh0 with
  | zero => exact ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    dsimp only [checkPreGo] at h ⊢
    cases hok : (sliceLocalOrIdleOkB cid s0 sh0 &&
        (s0.coreSt.core.mem.mem_wstrb == 0#4 || s0.coreSt.core.mem.mem_valid == 0#1)) with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      have ⟨hEnd, hAll⟩ := ih _ _ h
      refine ⟨hEnd, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨sliceLocalOrIdleOk_of_bool hok.1, hok.2⟩
      | succ j' => exact hAll j' (Nat.lt_of_succ_lt_succ hj)

private theorem checkTailGo_sound (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (anyR : Bool) (n : Nat)
    (h : (checkTailGo cid s0 sh0 anyR n).1 = true) :
    (checkTailGo cid s0 sh0 anyR n).2.2 = runSliceFast cid s0 sh0 n ∧
    (∀ j < n, let p := runSliceFast cid s0 sh0 j
      CoreSliceLocalOrIdleOk cid p.1 p.2 ∧ p.1.pcSt.en_sync = 1#1 ∧
      p.1.coreSt.core.dec.decoded_rs1 ≠ 31#5 ∧ p.1.coreSt.core.dec.decoded_rs2 ≠ 31#5 ∧
      (p.1.coreSt.core.mem.mem_wstrb = 0#4 ∨ p.1.coreSt.core.mem.mem_valid = 0#1)) ∧
    ((runSliceFast cid s0 sh0 n).1.ram.mem = s0.ram.mem ∧
     (runSliceFast cid s0 sh0 n).2.imems = sh0.imems ∧
     (runSliceFast cid s0 sh0 n).2.extMem = sh0.extMem ∧
     (runSliceFast cid s0 sh0 n).2.filter = sh0.filter ∧
     (runSliceFast cid s0 sh0 n).2.irqCfg = sh0.irqCfg ∧
     (runSliceFast cid s0 sh0 n).2.fifoEvents = sh0.fifoEvents) ∧
    ((checkTailGo cid s0 sh0 anyR n).2.1 = true →
      anyR = true ∨ ∃ r < n, sliceEffectiveReady (runSliceFast cid s0 sh0 r).1 = true) := by
  induction n generalizing s0 sh0 anyR with
  | zero =>
    exact ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl⟩
  | succ m ih =>
    dsimp only [checkTailGo] at h ⊢
    cases hok : sliceTailStepOkB cid s0 sh0 with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte] at h ⊢
      have hT := hok
      unfold sliceTailStepOkB at hT
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hT
      rcases hT with ⟨⟨⟨⟨hlocB, hEn⟩, hr1⟩, hr2⟩, hNoSt⟩
      have hPres := stepSliceFast_noStore_preserves_mem cid s0 sh0 hEn hNoSt
      have ⟨hEnd, hAll, hMem, hRdy⟩ := ih _ _ (anyR || sliceEffectiveReady s0) h
      refine ⟨hEnd, fun j hj => ?_, ?_, fun hR => ?_⟩
      · cases j with
        | zero => exact ⟨sliceLocalOrIdleOk_of_bool hlocB, hEn, hr1, hr2, hNoSt⟩
        | succ j' => exact hAll j' (Nat.lt_of_succ_lt_succ hj)
      · exact ⟨hMem.1.trans hPres.1, hMem.2.1.trans hPres.2.1, hMem.2.2.1.trans hPres.2.2.1,
          hMem.2.2.2.1.trans hPres.2.2.2.1, hMem.2.2.2.2.1.trans hPres.2.2.2.2.1,
          hMem.2.2.2.2.2.trans hPres.2.2.2.2.2⟩
      · rcases hRdy hR with hOr | ⟨r, hr, hsr⟩
        · simp only [Bool.or_eq_true] at hOr
          rcases hOr with hA | hNow
          · exact Or.inl hA
          · exact Or.inr ⟨0, Nat.succ_pos m, hNow⟩
        · exact Or.inr ⟨r + 1, Nat.succ_lt_succ hr, hsr⟩

private theorem slicePeriodMatch_sound {sA sB : CoreSliceLocalState} {shA shB : BioSharedState}
    (hm : slicePeriodMatchB sA shA sB shB = true)
    (hMem : sB.ram.mem = sA.ram.mem) (hIm : shB.imems = shA.imems)
    (hEx : shB.extMem = shA.extMem) (hFl : shB.filter = shA.filter)
    (hIr : shB.irqCfg = shA.irqCfg) (hFe : shB.fifoEvents = shA.fifoEvents) :
    sB = withClk sA sB.pcSt.core_clk_count ∧ shB = shA := by
  rcases sA with ⟨ca, pa, ⟨ima⟩, ⟨rma, rqa⟩⟩
  rcases sB with ⟨cb, pb, ⟨imb⟩, ⟨rmb, rqb⟩⟩
  unfold slicePeriodMatchB at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hpc⟩, him⟩, hrq⟩, hev⟩, hgp⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩
  have hCore : ca = cb := by
    rw [← PicoRv32State.ofQ_toQ ca, ← PicoRv32State.ofQ_toQ cb, QType.pack_inj hc]
  have hPc0 : { pa with core_clk_count := 0#30 } = { pb with core_clk_count := 0#30 } := by
    have hq := QType.pack_inj hpc
    have := congrArg PerCoreGlueState.ofQ hq
    simpa [PerCoreGlueState.ofQ_toQ] using this
  have hPc : pb = { pa with core_clk_count := pb.core_clk_count } := by
    cases pa; cases pb; simp_all only [PerCoreGlueState.mk.injEq]
  have hSh : shB = shA := by
    cases shA; cases shB; rename_i fa _ _ _ _ _ _ _ fb _ _ _ _ _ _ _
    cases fa; cases fb; simp only [Vec4.get] at hf0 hf1 hf2 hf3
    simp only [BioSharedState.mk.injEq, Vec4.mk.injEq]
    exact ⟨⟨(fifoEqB_sound hf0).symm, (fifoEqB_sound hf1).symm,
            (fifoEqB_sound hf2).symm, (fifoEqB_sound hf3).symm⟩,
      (gpioEqB_sound hgp).symm, hev.symm, hFe, hIm, hEx, hFl, hIr⟩
  refine ⟨?_, hSh⟩
  simp only [withClk, CoreSliceLocalState.mk.injEq, ImemRamState.mk.injEq,
    Bioram1kx32State.mk.injEq]
  exact ⟨hCore.symm, hPc, him.symm, hMem, hrq.symm⟩

private theorem runSliceFast_clk_irrel (cid : CoreId) (s : CoreSliceLocalState)
    (sh : BioSharedState) (k : Nat) (c : BitVec 30)
    (hTail : ∀ j < k, let p := runSliceFast cid s sh j
      p.1.pcSt.en_sync = 1#1 ∧ p.1.coreSt.core.dec.decoded_rs1 ≠ 31#5 ∧
      p.1.coreSt.core.dec.decoded_rs2 ≠ 31#5) :
    runSliceFast cid (withClk s c) sh k =
      let p := runSliceFast cid s sh k
      (withClk p.1 (c + BitVec.ofNat 30 k), p.2) := by
  induction k generalizing s sh c with
  | zero => simp [runSliceFast, withClk]
  | succ m ih =>
    have h0 := hTail 0 (Nat.succ_pos m)
    dsimp only [runSliceFast] at h0 ⊢
    rw [stepSliceFast_clk_irrel cid s sh c h0.1 h0.2.1 h0.2.2]
    dsimp only
    rw [ih _ _ (c + 1#30) (fun j hj => hTail (j + 1) (Nat.succ_lt_succ hj))]
    dsimp only; congr 1; unfold withClk; congr 1
    simp only [PerCoreGlueState.mk.injEq, true_and]
    rw [BitVec.add_assoc]; congr 1
    rw [show (1#30 : BitVec 30) = BitVec.ofNat 30 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

private theorem coreSliceStreamOk_of_periodic (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (t0 tStart per : Nat) (hPer : 0 < per)
    (hChk : checkPeriodic cid s0 sh0 tStart per = true) :
    CoreSliceStreamOk cid s0 sh0 (fun _ => {}) t0 ∧
    ∀ j, let s := (runSliceFast cid s0 sh0 j).1
      s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1 := by
  unfold checkPeriodic at hChk
  rcases hPre : checkPreGo cid s0 sh0 tStart with ⟨okPre, sA, shA⟩
  rw [hPre] at hChk; dsimp only at hChk
  cases okPre with
  | false => simp at hChk
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
    rcases hTail : checkTailGo cid sA shA false per with ⟨okTail, anyR, sB, shB⟩
    rw [hTail] at hChk; dsimp only at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨hokT, hanyR⟩, hMatch⟩
    have ⟨hPreEnd, hPreOk⟩ := checkPreGo_sound cid s0 sh0 tStart (by rw [hPre])
    rw [hPre] at hPreEnd; dsimp only at hPreEnd
    have ⟨hTailEnd, hTailOk, hTailMem, hTailRdy⟩ :=
      checkTailGo_sound cid sA shA false per (by rw [hTail]; exact hokT)
    rw [hTail] at hTailEnd hTailRdy
    have ⟨rRdy, hrLt, hRdyAt⟩ : ∃ r < per,
        sliceEffectiveReady (runSliceFast cid sA shA r).1 = true := by
      rcases hTailRdy hanyR with hF | hEx
      · cases hF
      · exact hEx
    have hMemEq : sB.ram.mem = sA.ram.mem ∧ shB.imems = shA.imems ∧ shB.extMem = shA.extMem ∧
        shB.filter = shA.filter ∧ shB.irqCfg = shA.irqCfg ∧ shB.fifoEvents = shA.fifoEvents := by
      rw [← hTailEnd] at hTailMem; exact hTailMem
    have ⟨hsB, hshB⟩ := slicePeriodMatch_sound hMatch hMemEq.1 hMemEq.2.1 hMemEq.2.2.1
      hMemEq.2.2.2.1 hMemEq.2.2.2.2.1 hMemEq.2.2.2.2.2
    have hTailClk : ∀ j < per, let p := runSliceFast cid sA shA j
        p.1.pcSt.en_sync = 1#1 ∧ p.1.coreSt.core.dec.decoded_rs1 ≠ 31#5 ∧
        p.1.coreSt.core.dec.decoded_rs2 ≠ 31#5 := fun j hj =>
      ⟨(hTailOk j hj).2.1, (hTailOk j hj).2.2.1, (hTailOk j hj).2.2.2.1⟩
    have hIter : ∀ q : Nat, ∃ c : BitVec 30,
        runSliceFast cid sA shA (q * per) = (withClk sA c, shA) := by
      intro q; induction q with
      | zero => exact ⟨sA.pcSt.core_clk_count, by simp [runSliceFast, withClk]⟩
      | succ m ih =>
        rcases ih with ⟨cm, hcm⟩
        rw [Nat.succ_mul, runSliceFast_add, hcm]
        dsimp only
        rw [runSliceFast_clk_irrel cid sA shA per cm hTailClk, ← hTailEnd, hsB, hshB]
        exact ⟨cm + BitVec.ofNat 30 per, by rfl⟩
    have hOrbit : ∀ j : Nat, tStart ≤ j → ∃ c : BitVec 30,
        let p := runSliceFast cid sA shA ((j - tStart) % per)
        runSliceFast cid s0 sh0 j = (withClk p.1 c, p.2) := by
      intro j hj
      have hdiv : j = tStart + ((j - tStart) / per * per + (j - tStart) % per) := by
        rw [Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le hj]
      have hdiv' : runSliceFast cid s0 sh0 j =
          runSliceFast cid s0 sh0 (tStart + ((j - tStart) / per * per + (j - tStart) % per)) :=
        congrArg (runSliceFast cid s0 sh0) hdiv
      rw [hdiv', runSliceFast_add, ← hPreEnd, runSliceFast_add]
      obtain ⟨cq, hcq⟩ := hIter ((j - tStart) / per)
      rw [hcq]; dsimp only
      rw [runSliceFast_clk_irrel cid sA shA ((j - tStart) % per) cq
        (fun i hi => hTailClk i (Nat.lt_trans hi (Nat.mod_lt _ hPer)))]
      exact ⟨cq + BitVec.ofNat 30 ((j - tStart) % per), rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t
      let q := (t - t0) + tStart
      have hge : t - t0 ≤ tStart + q * per + rRdy :=
        Nat.le_trans (Nat.le_add_right _ tStart)
          (Nat.le_trans (Nat.le_mul_of_pos_right q hPer)
            (Nat.le_trans (Nat.le_add_left _ tStart) (Nat.le_add_right _ rRdy)))
      have hgeT : t ≤ t0 + (tStart + q * per + rRdy) := by
        by_cases ht : t ≤ t0
        · exact Nat.le_trans ht (Nat.le_add_right _ _)
        · have hlt := Nat.lt_of_not_ge ht
          calc t = t0 + (t - t0) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
            _ ≤ t0 + (tStart + q * per + rRdy) := Nat.add_le_add_left hge t0
      refine ⟨t0 + tStart + q * per + rRdy - t, ?_⟩
      unfold sliceEffectiveReadysStream
      rw [runSliceFast_eq]
      have hsub : t + (t0 + tStart + q * per + rRdy - t) - t0 = tStart + q * per + rRdy := by
        rw [Nat.add_assoc t0, Nat.add_assoc t0, Nat.add_sub_of_le hgeT, Nat.add_sub_cancel_left]
      rw [hsub]
      obtain ⟨c, hc⟩ := hOrbit (tStart + q * per + rRdy)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      rw [hc]
      have hmod : (tStart + q * per + rRdy - tStart) % per = rRdy := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]
      rw [hmod]; exact hRdyAt
    · intro j
      rw [runSliceFast_eq]
      by_cases hlt : j < tStart
      · exact (hPreOk j hlt).1
      · obtain ⟨c, hc⟩ := hOrbit j (Nat.le_of_not_lt hlt)
        rw [hc]
        exact (hTailOk ((j - tStart) % per) (Nat.mod_lt _ hPer)).1
    · intro j
      by_cases hlt : j < tStart
      · exact (hPreOk j hlt).2
      · obtain ⟨c, hc⟩ := hOrbit j (Nat.le_of_not_lt hlt)
        rw [hc]
        exact (hTailOk ((j - tStart) % per) (Nat.mod_lt _ hPer)).2.2.2.2

private theorem runSliceFast_imems_frame (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (im2 : Vec4 Imem) (n : Nat)
    (hNoSt : ∀ j < n, let s := (runSliceFast cid s0 sh0 j).1
      s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1) :
    runSliceFast cid s0 { sh0 with imems := im2 } n =
      let p := runSliceFast cid s0 sh0 n
      (p.1, { p.2 with imems := im2 }) := by
  induction n generalizing s0 sh0 with
  | zero => rfl
  | succ m ih =>
    dsimp only [runSliceFast]
    rw [stepSliceFast_imems_frame cid s0 sh0 im2 (hNoSt 0 (Nat.succ_pos m))]
    dsimp only
    exact ih _ _ (fun j hj => hNoSt (j + 1) (Nat.succ_lt_succ hj))

private theorem lift_streamOk_imems (cid : CoreId) (s0 : CoreSliceLocalState)
    (sh0 : BioSharedState) (im2 : Vec4 Imem) (t0 : Nat)
    (hRd : ∀ a : BitVec 10, (im2.get cid).readWord a = (sh0.imems.get cid).readWord a)
    (hOk : CoreSliceStreamOk cid s0 sh0 (fun _ => {}) t0)
    (hNoSt : ∀ j, let s := (runSliceFast cid s0 sh0 j).1
      s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1) :
    CoreSliceStreamOk cid s0 { sh0 with imems := im2 } (fun _ => {}) t0 := by
  have hImPres : ∀ j, (runSliceFast cid s0 sh0 j).2.imems = sh0.imems := by
    intro j
    have hF := runSliceFast_imems_frame cid s0 sh0 sh0.imems j (fun i _ => hNoSt i)
    have hsh0 : { sh0 with imems := sh0.imems } = sh0 := by cases sh0; rfl
    rw [hsh0] at hF
    exact congrArg (fun p => p.2.imems) hF
  have hRw : ∀ (sh : BioSharedState) (addr : BitVec 32),
      sh.imems = sh0.imems →
      bioReadWord32 cid { sh with imems := im2 } addr = bioReadWord32 cid sh addr := by
    intro sh addr hEq
    unfold bioReadWord32
    cases routeAddr sh.filter addr with
    | localRam w => dsimp only; rw [hRd w, ← hEq]
    | bdmaPeri _ _ => rfl
    | bdmaMem _ _ => rfl
    | bdmaUnmapped => rfl
  refine ⟨fun t => ?_, fun j => ?_⟩
  · obtain ⟨d, hd⟩ := hOk.1 t
    refine ⟨d, ?_⟩
    unfold sliceEffectiveReadysStream at hd ⊢
    rw [runSliceFast_eq] at hd ⊢
    rw [runSliceFast_imems_frame cid s0 sh0 im2 _ (fun i _ => hNoSt i)]
    exact hd
  · have hj := hOk.2 j
    rw [runSliceFast_eq] at hj ⊢
    rw [runSliceFast_imems_frame cid s0 sh0 im2 j (fun i _ => hNoSt i)]
    dsimp only at hj ⊢
    rcases hj with ⟨hen, hext, h3⟩ | hIdle
    · refine Or.inl ⟨hen, hext, ?_⟩
      rcases h3 with hr | hwait
      · exact Or.inl (hr.trans (hRw _ _ (hImPres j)).symm)
      · exact Or.inr hwait
    · exact Or.inr hIdle

-- ### Concrete `fiveCoreDeadBeefInitRams` + `x = 10#32` Non-Vacuity Witnesses (`<= std3`)

private def mkDeadBeefRam (c : CoreId) : Bioram1kx32State :=
  { mem := fun a => (applyWordWritesOpt fiveCoreImemLoadList c a).getD 0xDEAD_BEEF#32
  , q := 0#32 }

private def localImemRange (r : Bioram1kx32State) (start : Nat) :
    Nat → List (BitVec 10 × BitVec 32)
  | 0 => []
  | n + 1 => (BitVec.ofNat 10 start, r.mem (BitVec.ofNat 10 start)) ::
      localImemRange r (start + 1) n

private theorem lookup_localImemRange (r : Bioram1kx32State) (start n : Nat) (a : BitVec 10)
    (hLo : start ≤ a.toNat) (hHi : a.toNat < start + n) (hBnd : start + n ≤ 1024) :
    List.lookup a (localImemRange r start n) = some (r.mem a) := by
  induction n generalizing start with
  | zero => exact absurd hHi (Nat.not_lt.mpr (by rwa [Nat.add_zero]))
  | succ m ih =>
    dsimp only [localImemRange, List.lookup]
    have hStLt : start < 2 ^ 10 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ m) (Nat.lt_succ_self _)) hBnd
    by_cases hEq : a.toNat = start
    · have hbv : a = BitVec.ofNat 10 start := BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_ofNat, hEq, Nat.mod_eq_of_lt hStLt])
      rw [hbv]; simp
    · have hne : (a == BitVec.ofNat 10 start) = false := beq_false_of_ne fun h => by
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStLt] at hn
        exact hEq hn
      rw [hne]
      exact ih (start + 1) (Nat.lt_of_le_of_ne hLo (Ne.symm hEq))
        (by rwa [Nat.add_assoc, Nat.add_comm 1 m])
        (by rwa [Nat.add_assoc, Nat.add_comm 1 m])

private def mkDeadBeefImem (c : CoreId) : Imem :=
  ⟨localImemRange (mkDeadBeefRam c) 0 1024⟩

private theorem mkDeadBeefImem_readWord (c : CoreId) (a : BitVec 10) :
    (mkDeadBeefImem c).readWord a = (mkDeadBeefRam c).mem a := by
  unfold mkDeadBeefImem WordMem.readWord
  rw [lookup_localImemRange _ 0 1024 a (Nat.zero_le _) a.isLt (Nat.le_refl _)]

private def deadBeefSh0 : BioSharedState :=
  { ({} : BioSharedState) with
    imems := { e0 := mkDeadBeefImem 0, e1 := mkDeadBeefImem 1
             , e2 := mkDeadBeefImem 2, e3 := mkDeadBeefImem 3 } }

private def deadBeefShReady : BioSharedState :=
  { deadBeefSh0 with eventBits := deadBeefSh0.eventBits ||| 2#24 }

private def deadBeefShSeed : BioSharedState :=
  { deadBeefShReady with
    fifos := deadBeefShReady.fifos.set 0 ((deadBeefShReady.fifos.get 0).push 10#32) }

private def deadBeefSh1 : BioSharedState :=
  let a := { deadBeefShSeed with
    fifos := deadBeefShSeed.fifos.set 0 (deadBeefShSeed.fifos.get 0).pop.2 }
  { a with fifos := a.fifos.set 1 ((a.fifos.get 1).push (bioCore0Spec 10#32)) }

private def deadBeefSh2 : BioSharedState :=
  let a := { deadBeefSh1 with fifos := deadBeefSh1.fifos.set 1 (deadBeefSh1.fifos.get 1).pop.2 }
  { a with fifos := a.fifos.set 2 ((a.fifos.get 2).push (bioCore1Spec (bioCore0Spec 10#32))) }

private def deadBeefSh3 : BioSharedState :=
  let a := { deadBeefSh2 with fifos := deadBeefSh2.fifos.set 2 (deadBeefSh2.fifos.get 2).pop.2 }
  let y2 := bioCore2Spec (bioCore1Spec (bioCore0Spec 10#32))
  { a with fifos := a.fifos.set 3 ((a.fifos.get 3).push y2) }

/-- Default enabled `PerCoreGlueState` (`en_sync = 1#1`, all other flops reset to `0`). -/
@[expose] def fiveCoreWitnessPcInit : PerCoreGlueState :=
  { PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) with en_sync := 1#1 }

private noncomputable def mkDeadBeefSlice (c : CoreId) : CoreSliceLocalState :=
  { coreSt := (picoRv32EvalStep witnessQ0 witnessRstInp).1
  , pcSt := fiveCoreWitnessPcInit, imemSt := { undft_q := 0#32 }, ram := mkDeadBeefRam c }

private theorem deadBeefSh0_imems_get (c : CoreId) :
    deadBeefSh0.imems.get c = mkDeadBeefImem c := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem imemsOfBioRams4_deadBeef_readWord (c : CoreId) (a : BitVec 10) :
    let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
      fiveCoreImemLoadTrace 100
    ((imemsOfBioRams4 st100.rams).get c).readWord a = (deadBeefSh0.imems.get c).readWord a := by
  dsimp only
  rw [imemsOfBioRams4_readWord, deadBeefSh0_imems_get, mkDeadBeefImem_readWord]
  exact congrFun (fiveCore_st100_rams_mem_eq fiveCoreDeadBeefInitRams c) a

private theorem runSliceFast_ramQ_irrel_4 (cid : CoreId) (sh : BioSharedState) (anyQ : BitVec 32)
    (h012 :
      let s0 := mkDeadBeefSlice cid
      let (s1, sh1) := stepSliceFast cid s0 sh {}
      let (s2, _) := stepSliceFast cid s1 sh1 {}
      (s0.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s0 = false ∧
       s0.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
       (s0.coreSt.core.mem.mem_state = 1#2 → s0.coreSt.core.mem.prefetched_high_word = 0#1) ∧
       s0.pcSt.en_sync = 1#1) ∧
      (s1.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s1 = false ∧
       s1.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
       (s1.coreSt.core.mem.mem_state = 1#2 → s1.coreSt.core.mem.prefetched_high_word = 0#1) ∧
       s1.pcSt.en_sync = 1#1) ∧
      (s2.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s2 = false ∧
       s2.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
       (s2.coreSt.core.mem.mem_state = 1#2 → s2.coreSt.core.mem.prefetched_high_word = 0#1) ∧
       s2.pcSt.en_sync = 1#1 ∧ s2.coreSt.core.mem.mem_valid = 1#1)) :
    let sQ : CoreSliceLocalState :=
      { mkDeadBeefSlice cid with ram := { (mkDeadBeefSlice cid).ram with q := anyQ } }
    (∀ j, (runSliceFast cid sQ sh j).2 = (runSliceFast cid (mkDeadBeefSlice cid) sh j).2 ∧
      sliceEffectiveReady (runSliceFast cid sQ sh j).1 =
        sliceEffectiveReady (runSliceFast cid (mkDeadBeefSlice cid) sh j).1 ∧
      (runSliceFast cid sQ sh j).1.coreSt = (runSliceFast cid (mkDeadBeefSlice cid) sh j).1.coreSt ∧
      (CoreSliceLocalOrIdleOk cid (runSliceFast cid (mkDeadBeefSlice cid) sh j).1
          (runSliceFast cid (mkDeadBeefSlice cid) sh j).2 →
        CoreSliceLocalOrIdleOk cid (runSliceFast cid sQ sh j).1 (runSliceFast cid sQ sh j).2)) ∧
    (∀ j ≥ 4, runSliceFast cid sQ sh j = runSliceFast cid (mkDeadBeefSlice cid) sh j) := by
  let s0 := mkDeadBeefSlice cid
  let sQ : CoreSliceLocalState := { s0 with ram := { s0.ram with q := anyQ } }
  rcases h01 : stepSliceFast cid s0 sh {} with ⟨s1, sh1⟩
  rcases h02 : stepSliceFast cid s1 sh1 {} with ⟨s2, sh2⟩
  dsimp only at h012
  rw [h01] at h012; dsimp only at h012; rw [h02] at h012; dsimp only at h012
  rcases h012 with ⟨⟨h0e, h0m, h0l, h0p, h0n⟩, ⟨h1e, h1m, h1l, h1p, h1n⟩,
    ⟨h2e, h2m, h2l, h2p, h2n, h2v⟩⟩
  have hMod0 : SliceEqModCapQ sQ s0 := ⟨rfl, rfl, rfl, rfl⟩
  have hSt0 := stepSliceFast_modCapQ_pres cid sQ s0 sh hMod0 h0e h0m h0l h0p h0n
  rcases hQ1 : stepSliceFast cid sQ sh {} with ⟨sQ1, shQ1⟩
  rw [hQ1, h01] at hSt0; dsimp only at hSt0; rcases hSt0 with ⟨hMod1, rfl, _⟩
  have hSt1 := stepSliceFast_modCapQ_pres cid sQ1 s1 shQ1 hMod1 h1e h1m h1l h1p h1n
  rcases hQ2 : stepSliceFast cid sQ1 shQ1 {} with ⟨sQ2, shQ2⟩
  rw [hQ2, h02] at hSt1; dsimp only at hSt1; rcases hSt1 with ⟨hMod2, rfl, _⟩
  have hSt2 := stepSliceFast_modCapQ_pres cid sQ2 s2 shQ2 hMod2 h2e h2m h2l h2p h2n
  rcases hQ3 : stepSliceFast cid sQ2 shQ2 {} with ⟨sQ3, shQ3⟩
  rcases h03 : stepSliceFast cid s2 shQ2 {} with ⟨s3, sh3⟩
  rw [hQ3, h03] at hSt2; dsimp only at hSt2; rcases hSt2 with ⟨hMod3, rfl, hq3fn⟩
  have hq3 : sQ3.ram.q = s3.ram.q := hq3fn h2v
  have hSt3 : stepSliceFast cid sQ3 shQ3 {} = stepSliceFast cid s3 shQ3 {} :=
    stepSliceFast_modCap_eq cid sQ3 s3 shQ3 hMod3 hq3
  have hEqGe4 : ∀ j ≥ 4, runSliceFast cid sQ sh j = runSliceFast cid s0 sh j := by
    intro j hj
    have hj4 : j = 4 + (j - 4) := (Nat.add_sub_of_le hj).symm
    rw [hj4, runSliceFast_add, runSliceFast_add]
    have h4 : runSliceFast cid sQ sh 4 = runSliceFast cid s0 sh 4 := by
      dsimp only [runSliceFast]; rw [hQ1, h01, hQ2, h02, hQ3, h03, hSt3]
    rw [h4]
  have hModEff : ∀ a b : CoreSliceLocalState, SliceEqModCapQ a b →
      sliceEffectiveReady a = sliceEffectiveReady b := by
    intro a b ⟨hc, hpc, _, _⟩
    have hp := pcGlue_eq_mod_cap_fields hpc
    dsimp only [sliceEffectiveReady, sliceLocalMemReady]; rw [hc, hp]
  have hModWaitOk : ∀ (a b : CoreSliceLocalState) (shx : BioSharedState),
      SliceEqModCapQ a b → b.pcSt.en_sync = 1#1 → b.pcSt.ext_addr = 0#1 →
      sliceLocalMemReady b = false → b.coreSt.core.exec.cpu_state ≠ cpuStateLdmem →
      (b.coreSt.core.mem.mem_state = 1#2 → b.coreSt.core.mem.prefetched_high_word = 0#1) →
      CoreSliceLocalOrIdleOk cid a shx := by
    intro a b shx ⟨hc, hpc, _, _⟩ hen hext hmr hnl hphw
    have hp := pcGlue_eq_mod_cap_fields hpc
    refine Or.inl ⟨?_, ?_, Or.inr ⟨?_, ?_, fun hld => absurd hld (by rw [hc]; exact hnl)⟩⟩
    · rw [hp] at hen; exact hen
    · rw [hp] at hext; exact hext
    · dsimp only [sliceLocalMemReady] at hmr ⊢; rw [hc]; rw [hp] at hmr; exact hmr
    · rw [hc]; exact hphw
  refine ⟨fun j => ?_, hEqGe4⟩
  match j with
  | 0 =>
    exact ⟨rfl, hModEff sQ s0 hMod0, rfl,
      fun _ => hModWaitOk sQ s0 sh hMod0 h0n h0e h0m h0l h0p⟩
  | 1 =>
    dsimp only [runSliceFast]; rw [hQ1, h01]
    exact ⟨rfl, hModEff sQ1 s1 hMod1, hMod1.1,
      fun _ => hModWaitOk sQ1 s1 shQ1 hMod1 h1n h1e h1m h1l h1p⟩
  | 2 =>
    dsimp only [runSliceFast]; rw [hQ1, h01, hQ2, h02]
    exact ⟨rfl, hModEff sQ2 s2 hMod2, hMod2.1,
      fun _ => hModWaitOk sQ2 s2 shQ2 hMod2 h2n h2e h2m h2l h2p⟩
  | 3 =>
    dsimp only [runSliceFast]; rw [hQ1, h01, hQ2, h02, hQ3, h03]
    refine ⟨rfl, hModEff sQ3 s3 hMod3, hMod3.1, fun hok => ?_⟩
    rcases hMod3 with ⟨hc, hpc, _, _⟩
    have hp := pcGlue_eq_mod_cap_fields hpc
    rcases hok with ⟨hen, hext, h3⟩ | ⟨hen, hv0, hnl, hphw⟩
    · refine Or.inl ⟨by rw [hp] at hen; exact hen, by rw [hp] at hext; exact hext, ?_⟩
      rcases h3 with hr | ⟨hmr, hph, hld⟩
      · exact Or.inl (by rw [hq3, hc]; exact hr)
      · exact Or.inr ⟨by dsimp only [sliceLocalMemReady] at hmr ⊢; rw [hc]; rw [hp] at hmr
                         exact hmr, by rw [hc]; exact hph, by rw [hc]; exact hld⟩
    · exact Or.inr ⟨by rw [hp] at hen; exact hen, by rw [hc]; exact hv0,
        by rw [hc]; exact hnl, by rw [hc]; exact hphw⟩
  | n + 4 =>
    have hEq := hEqGe4 (n + 4) (Nat.le_add_left 4 n)
    rw [hEq]; exact ⟨rfl, rfl, rfl, id⟩

private theorem deadBeef_all5_checkPeriodic :
    checkPeriodic 0 (mkDeadBeefSlice 0) deadBeefSh0 9 1 = true ∧
    checkPeriodic 0 (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 8).1 deadBeefShSeed 29 7 =
      true ∧
    checkPeriodic 1 (mkDeadBeefSlice 1) deadBeefSh1 23 7 = true ∧
    checkPeriodic 2 (mkDeadBeefSlice 2) deadBeefSh2 33 7 = true ∧
    checkPeriodic 3 (mkDeadBeefSlice 3) deadBeefSh3 39 7 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private noncomputable def checkInit012B (cid : CoreId) (sh : BioSharedState) : Bool :=
  let s0 := mkDeadBeefSlice cid
  let p1 := stepSliceFast cid s0 sh {}
  let p2 := stepSliceFast cid p1.1 p1.2 {}
  let ok01 (s : CoreSliceLocalState) : Bool :=
    s.pcSt.ext_addr == 0#1 && !sliceLocalMemReady s &&
    s.coreSt.core.exec.cpu_state != cpuStateLdmem &&
    (s.coreSt.core.mem.mem_state != 1#2 || s.coreSt.core.mem.prefetched_high_word == 0#1) &&
    s.pcSt.en_sync == 1#1
  ok01 s0 && ok01 p1.1 && ok01 p2.1 && p2.1.coreSt.core.mem.mem_valid == 1#1

private theorem deadBeef_all4_init012 :
    checkInit012B 0 deadBeefSh0 = true ∧ checkInit012B 1 deadBeefSh1 = true ∧
    checkInit012B 2 deadBeefSh2 = true ∧ checkInit012B 3 deadBeefSh3 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem deadBeef_init012_props {cid : CoreId} {sh : BioSharedState}
    (h : checkInit012B cid sh = true) :
    let s0 := mkDeadBeefSlice cid
    let (s1, sh1) := stepSliceFast cid s0 sh {}
    let (s2, _) := stepSliceFast cid s1 sh1 {}
    (s0.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s0 = false ∧
     s0.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
     (s0.coreSt.core.mem.mem_state = 1#2 → s0.coreSt.core.mem.prefetched_high_word = 0#1) ∧
     s0.pcSt.en_sync = 1#1) ∧
    (s1.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s1 = false ∧
     s1.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
     (s1.coreSt.core.mem.mem_state = 1#2 → s1.coreSt.core.mem.prefetched_high_word = 0#1) ∧
     s1.pcSt.en_sync = 1#1) ∧
    (s2.pcSt.ext_addr = 0#1 ∧ sliceLocalMemReady s2 = false ∧
     s2.coreSt.core.exec.cpu_state ≠ cpuStateLdmem ∧
     (s2.coreSt.core.mem.mem_state = 1#2 → s2.coreSt.core.mem.prefetched_high_word = 0#1) ∧
     s2.pcSt.en_sync = 1#1 ∧ s2.coreSt.core.mem.mem_valid = 1#1) := by
  unfold checkInit012B at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩⟩,
    ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩⟩, c6⟩
  refine ⟨⟨a1, a2, a3, fun h => by rcases a4 with hn | he; exact absurd h hn; exact he, a5⟩,
    ⟨b1, b2, b3, fun h => by rcases b4 with hn | he; exact absurd h hn; exact he, b5⟩,
    ⟨c1, c2, c3, fun h => by rcases c4 with hn | he; exact absurd h hn; exact he, c5, c6⟩⟩

private theorem deadBeef_core0a_firstEv1 :
    (∀ j < 8, (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 j).2.eventBits.getLsbD 1 = false) ∧
    (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 8).2.eventBits.getLsbD 1 = true := by
  have h8 : ∀ j : Fin 8,
      (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 j.val).2.eventBits.getLsbD 1 = false := by
    decide +kernel
  exact ⟨fun j hj => h8 ⟨j, hj⟩, by decide +kernel⟩

private theorem qRst_witness_eq :
    PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1 =
    (picoRv32EvalStep witnessQ0 witnessRstInp).1 := by
  have h := congrArg (fun p => PicoRv32State.ofQ p.1) (qPicoRv32_stepFn_eq witnessQ0 witnessRstInp)
  simpa [QSeqModule.stepFn, PicoRv32State.ofQ_toQ] using h

private theorem lift_streamOk_anyQ (cid : CoreId) (sh : BioSharedState) (anyQ : BitVec 32)
    (h012 : checkInit012B cid sh = true)
    (hOk0 : CoreSliceStreamOk cid (mkDeadBeefSlice cid) sh (fun _ => {}) 0)
    (hNoSt0 : ∀ j, let s := (runSliceFast cid (mkDeadBeefSlice cid) sh j).1
      s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1) :
    let sQ : CoreSliceLocalState :=
      { mkDeadBeefSlice cid with ram := { (mkDeadBeefSlice cid).ram with q := anyQ } }
    CoreSliceStreamOk cid sQ sh (fun _ => {}) 0 ∧
    ∀ j, let s := (runSliceFast cid sQ sh j).1
      s.coreSt.core.mem.mem_wstrb = 0#4 ∨ s.coreSt.core.mem.mem_valid = 0#1 := by
  have hIr := (runSliceFast_ramQ_irrel_4 cid sh anyQ (deadBeef_init012_props h012)).1
  refine ⟨⟨fun t => ?_, fun j => ?_⟩, fun j => ?_⟩
  · obtain ⟨d, hd⟩ := hOk0.1 t
    refine ⟨d, ?_⟩
    unfold sliceEffectiveReadysStream at hd ⊢
    rw [runSliceFast_eq] at hd ⊢
    dsimp only at hd ⊢
    rw [(hIr (t + d - 0)).2.1]; exact hd
  · have hj := hOk0.2 j
    rw [runSliceFast_eq] at hj ⊢
    exact (hIr j).2.2.2 hj
  · dsimp only; rw [(hIr j).2.2.1]; exact hNoSt0 j

/-- **Constructive Concrete `CoreSliceStreamOk` Witness (`fiveCore_deadbeef_all5_coreSliceStreamOk`,
`<= std3`):** Proves ALL 5 `CoreSliceStreamOk` hypotheses of
`fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline` on `fiveCoreDeadBeefInitRams`, `x = 10#32`,
`witnessQ0`, `witnessRstInp`, `fiveCoreWitnessPcInit`, `{ undft_q := 0#32 }`, and `fun _ => {}`! -/
theorem fiveCore_deadbeef_all5_coreSliceStreamOk :
    let st100 :=
      runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
        fiveCoreImemLoadTrace 100
    let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
    let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
    let shSeed : BioSharedState :=
      { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
    let sh1a : BioSharedState :=
      { shSeed with fifos := shSeed.fifos.set 0 (shSeed.fifos.get 0).pop.2 }
    let sh1 : BioSharedState :=
      { sh1a with fifos := sh1a.fifos.set 1 ((sh1a.fifos.get 1).push (bioCore0Spec 10#32)) }
    let sh2a : BioSharedState :=
      { sh1 with fifos := sh1.fifos.set 1 (sh1.fifos.get 1).pop.2 }
    let y1 := bioCore1Spec (bioCore0Spec 10#32)
    let sh2 : BioSharedState :=
      { sh2a with fifos := sh2a.fifos.set 2 ((sh2a.fifos.get 2).push y1) }
    let sh3a : BioSharedState :=
      { sh2 with fifos := sh2.fifos.set 2 (sh2.fifos.get 2).pop.2 }
    let y2 := bioCore2Spec y1
    let sh3 : BioSharedState :=
      { sh3a with fifos := sh3a.fifos.set 3 ((sh3a.fifos.get 3).push y2) }
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
    let s0Init : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams 0 }
    let s1Init : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams 1 }
    let s2Init : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams 2 }
    let s3Init : CoreSliceLocalState :=
      { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
      , imemSt := { undft_q := 0#32 }, ram := st100.rams 3 }
    CoreSliceStreamOk 0 s0Init sh0 (fun _ => {}) 0 ∧
    (∀ k0a : Nat,
      (∀ j < k0a,
        (runCoreSliceClosedLoop 0 s0Init sh0 (fun _ => {}) 0 j).2.eventBits.getLsbD 1 = false) →
      (runCoreSliceClosedLoop 0 s0Init sh0 (fun _ => {}) 0 k0a).2.eventBits.getLsbD 1 = true →
      CoreSliceStreamOk 0 (runCoreSliceClosedLoop 0 s0Init sh0 (fun _ => {}) 0 k0a).1
        shSeed (fun _ => {}) (0 + k0a)) ∧
    CoreSliceStreamOk 1 s1Init sh1 (fun _ => {}) 0 ∧
    CoreSliceStreamOk 2 s2Init sh2 (fun _ => {}) 0 ∧
    CoreSliceStreamOk 3 s3Init sh3 (fun _ => {}) 0 := by
  dsimp only
  let imReal := imemsOfBioRams4 (runBioBdmaClosedLoop
    (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams) fiveCoreImemLoadTrace 100).rams
  have hRamEq : ∀ c : CoreId,
      ((runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
        fiveCoreImemLoadTrace 100).rams c) =
      { (mkDeadBeefSlice c).ram with
        q := ((runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
          fiveCoreImemLoadTrace 100).rams c).q } := fun c => by
    have hm := fiveCore_st100_rams_mem_eq fiveCoreDeadBeefInitRams c
    dsimp only at hm
    cases h : (runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
      fiveCoreImemLoadTrace 100).rams c
    rw [h] at hm; simp only [mkDeadBeefSlice, mkDeadBeefRam, Bioram1kx32State.mk.injEq, and_true]
    exact hm
  have hSliceEq : ∀ c : CoreId,
      ({ coreSt := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
       , pcSt := fiveCoreWitnessPcInit, imemSt := { undft_q := 0#32 }
       , ram := (runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
           fiveCoreImemLoadTrace 100).rams c } : CoreSliceLocalState) =
      { mkDeadBeefSlice c with
        ram := { (mkDeadBeefSlice c).ram with
          q := ((runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
            fiveCoreImemLoadTrace 100).rams c).q } } := fun c => by
    dsimp only [mkDeadBeefSlice]
    rw [qRst_witness_eq]; congr 1; exact hRamEq c
  have hPer := deadBeef_all5_checkPeriodic
  have hIn := deadBeef_all4_init012
  have ⟨hOk0a0, hNs0a0⟩ := coreSliceStreamOk_of_periodic 0 (mkDeadBeefSlice 0) deadBeefSh0 0 9 1
    (by decide) hPer.1
  have ⟨hOk0b0, hNs0b0⟩ := coreSliceStreamOk_of_periodic 0
    (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 8).1 deadBeefShSeed 8 29 7
    (by decide) hPer.2.1
  have ⟨hOk10, hNs10⟩ := coreSliceStreamOk_of_periodic 1 (mkDeadBeefSlice 1) deadBeefSh1 0 23 7
    (by decide) hPer.2.2.1
  have ⟨hOk20, hNs20⟩ := coreSliceStreamOk_of_periodic 2 (mkDeadBeefSlice 2) deadBeefSh2 0 33 7
    (by decide) hPer.2.2.2.1
  have ⟨hOk30, hNs30⟩ := coreSliceStreamOk_of_periodic 3 (mkDeadBeefSlice 3) deadBeefSh3 0 39 7
    (by decide) hPer.2.2.2.2
  let st100 := runBioBdmaClosedLoop (fiveCoreInitBioFullState fiveCoreDeadBeefInitRams)
    fiveCoreImemLoadTrace 100
  have ⟨hOk0aQ, hNs0aQ⟩ := lift_streamOk_anyQ 0 deadBeefSh0 (st100.rams 0).q hIn.1 hOk0a0 hNs0a0
  have ⟨hOk1Q, hNs1Q⟩ := lift_streamOk_anyQ 1 deadBeefSh1 (st100.rams 1).q hIn.2.1 hOk10 hNs10
  have ⟨hOk2Q, hNs2Q⟩ := lift_streamOk_anyQ 2 deadBeefSh2 (st100.rams 2).q hIn.2.2.1 hOk20 hNs20
  have ⟨hOk3Q, hNs3Q⟩ := lift_streamOk_anyQ 3 deadBeefSh3 (st100.rams 3).q hIn.2.2.2 hOk30 hNs30
  have hRd : ∀ c a, (imReal.get c).readWord a = (deadBeefSh0.imems.get c).readWord a := fun c a =>
    imemsOfBioRams4_deadBeef_readWord c a
  rw [hSliceEq 0, hSliceEq 1, hSliceEq 2, hSliceEq 3]
  refine ⟨lift_streamOk_imems 0 _ deadBeefSh0 imReal 0 (hRd 0) hOk0aQ hNs0aQ, ?_,
    lift_streamOk_imems 1 _ deadBeefSh1 imReal 0 (hRd 1) hOk1Q hNs1Q,
    lift_streamOk_imems 2 _ deadBeefSh2 imReal 0 (hRd 2) hOk2Q hNs2Q,
    lift_streamOk_imems 3 _ deadBeefSh3 imReal 0 (hRd 3) hOk3Q hNs3Q⟩
  intro k0a hBefore hAt
  have hSh0R : ({ ({} : BioSharedState) with imems := imReal } : BioSharedState) =
      { deadBeefSh0 with imems := imReal } := rfl
  have hIr0 := runSliceFast_ramQ_irrel_4 0 deadBeefSh0 (st100.rams 0).q
    (deadBeef_init012_props hIn.1)
  let s0Q : CoreSliceLocalState :=
    { mkDeadBeefSlice 0 with ram := { (mkDeadBeefSlice 0).ram with q := (st100.rams 0).q } }
  have hEvEq : ∀ j,
      (runCoreSliceClosedLoop 0 s0Q { deadBeefSh0 with imems := imReal }
        (fun _ => {}) 0 j).2.eventBits =
      (runSliceFast 0 (mkDeadBeefSlice 0) deadBeefSh0 j).2.eventBits := fun j => by
    rw [runSliceFast_eq, runSliceFast_imems_frame 0 s0Q deadBeefSh0 imReal j (fun i _ => hNs0aQ i)]
    dsimp only
    exact congrArg BioSharedState.eventBits (hIr0.1 j).1
  change ∀ j < k0a,
    (runCoreSliceClosedLoop 0 s0Q { ({} : BioSharedState) with imems := imReal }
      (fun _ => {}) 0 j).2.eventBits.getLsbD 1 = false at hBefore
  change (runCoreSliceClosedLoop 0 s0Q { ({} : BioSharedState) with imems := imReal }
    (fun _ => {}) 0 k0a).2.eventBits.getLsbD 1 = true at hAt
  rw [hSh0R] at hBefore hAt
  have hk8 : k0a = 8 := by
    by_cases hlt : k0a < 8
    · rw [hEvEq k0a, deadBeef_core0a_firstEv1.1 k0a hlt] at hAt; cases hAt
    · by_cases hgt : 8 < k0a
      · have h8 := hBefore 8 hgt
        rw [hEvEq 8, deadBeef_core0a_firstEv1.2] at h8; cases h8
      · exact Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
  subst hk8
  change CoreSliceStreamOk 0
    (runCoreSliceClosedLoop 0 s0Q { ({} : BioSharedState) with imems := imReal }
      (fun _ => {}) 0 8).1 { deadBeefShSeed with imems := imReal } (fun _ => {}) 8
  rw [hSh0R, runSliceFast_eq,
      runSliceFast_imems_frame 0 s0Q deadBeefSh0 imReal 8 (fun i _ => hNs0aQ i)]
  dsimp only
  rw [hIr0.2 8 (by decide)]
  exact lift_streamOk_imems 0 _ deadBeefShSeed imReal 8 (hRd 0) hOk0b0 hNs0b0

/-! ## 5. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.coreSlice_imem_refines_stepPicoCore_orIdle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreSlice_imem_refines_stepPicoCore_orIdle

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_deadbeef_all5_coreSliceStreamOk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_deadbeef_all5_coreSliceStreamOk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
