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

/-! ## 1. Trapped Core Refinement (`trapped_refines_stepCore`) -/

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

/-- A trapped core (`CoreBoundaryRel.trapped`) stays trapped with zero shared-state change on
every `aclk` cycle (whether `hwCoreStall` is `true` or `false`). -/
theorem trapped_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = true)
    (hcs : q.core.exec.cpu_state = cpuStateTrap)
    (hmws : q.core.mem.mem_wstrb = 0#4)
    (hmdw : q.core.mem.mem_do_wdata = 0#1) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let inp := mkPicoCoreIn cid q shared env true
  let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
  have hwen : wb.cpuregs_wen = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateTrap, cpuStateFetch]
  have hr1 : wb.cpuregs_ren1 = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateTrap, cpuStateLdRs1]
  have hr2 : wb.cpuregs_ren2 = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateTrap, cpuStateLdRs1]
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have hfrd : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 :=
    (picoRegsBio_ren_zero_no_read_stall q.cpuregs regsIn hr1 hr2).1
  have hshWr : applyHwWriteOutputsFromCore shared (picoRv32EvalStep q inp).2 = shared := by
    rw [applyHwWriteOutputsFromCore_eq_regsOut]
    exact applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen
  have hnowr : ((picoRv32EvalStep q inp).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q inp).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && true) = false := by
    dsimp only [picoRv32EvalStep]; simp [hmws]
  dsimp only [stepCore]
  rw [htrap]
  simp only [↓reduceIte]
  cases hst : hwCoreStall shared env (picoRv32EvalStep q inp).2 with
  | true =>
    refine ⟨1, by decide, q, ?_, .trapped htrap hcs hmws hmdw⟩
    rw [runPicoCore_one, stepPicoCore_eq_eval]
    change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q else _,
      applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
        (hwCoreStall shared env (picoRv32EvalStep q inp).2) true) = _
    rw [hst]; simp only [↓reduceIte, applyHwOutToShared]
    rw [hfrd, popMaskedFifos_zero]
  | false =>
    let q' := (picoRv32EvalStep q inp).1
    have hstep : stepPicoCore cid q shared env true = (q', shared) := by
      rw [stepPicoCore_eq_eval]
      change (if hwCoreStall shared env (picoRv32EvalStep q inp).2 = true then q else q',
        applyHwOutToShared cid shared (picoRv32EvalStep q inp).2
          (hwCoreStall shared env (picoRv32EvalStep q inp).2) true) = _
      rw [hst]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
    have hcs' : q'.core.exec.cpu_state = cpuStateTrap := by
      dsimp only [q', picoRv32EvalStep]
      exact (stepCpuFsmEval_trap_cpu_state _ rfl hcs).1
    have hmdw' : q'.core.mem.mem_do_wdata = 0#1 := by
      dsimp only [q', picoRv32EvalStep, stepMemIfEval, stepCpuFsmEval]
      rw [hcs, hmdw]; simp [cpuStateTrap, cpuStateStmem]
    have hmws' : q'.core.mem.mem_wstrb = 0#4 := by
      apply stepMemIfEval_wstrb_zero _ rfl hmws hmdw
      dsimp only [memCombEval]; rw [hmdw]; simp
    exact ⟨1, by decide, q', hstep, .trapped htrap hcs' hmws' hmdw'⟩

/-! ## 2. `PendingWb`, `StalledPureWb`, & Read-Phase-Blocked Refinements -/

/-- Refinement for `CoreBoundaryRel.pendingWb` (`1` cycle: either writeback-blocked freeze or
`fetchWb_commit` to `CleanBoundary`). -/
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
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hblk : checkWriteBlock shared env wb.rd with
  | some reason =>
    have hfrz := fetchWb_blocked_freeze cid q shared env true wb.rd wb.wdata wb.nextPc hcs hnqr hwb
      hblk
    exact ⟨1, by decide, q, hfrz, .pendingWb htrap hpwb hrm hcs hnqr hwb⟩
  | none =>
    have ⟨q', hstep, hcb⟩ := fetchWb_commit cid q core shared env wb.rd wb.wdata wb.nextPc
      hrm hcs hnqr hwb (fun _ => hnqrNext) hblk
    have htr1 : (applyDeviceWrite core shared wb.rd wb.wdata).1.trapped = false := by
      cases wb.rd <;> simpa [applyDeviceWrite] using htrap
    exact ⟨1, by decide, q', hstep, .clean htr1 rfl hcb⟩

/-- Refinement for `CleanBoundary.stalledPureWb` (`1` cycle: either writeback-blocked freeze or
`fetchWb_commit` to `CleanBoundary`). -/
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
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hevUnblk : bioEventRd d = true → checkReadBlock core shared env d = none) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  have hmask0 : bioFifoRdMask d = 0#4 := bioFifoRdMask_zero_of_pure hpure
  have hcrb : checkReadBlock core shared env d = none := by
    cases hev : bioEventRd d with
    | true => exact hevUnblk hev
    | false =>
      have hnq : bioQuantaRd d = false := by
        dsimp only [bioRefinableInstr] at href
        revert href; cases bioQuantaRd d <;> simp
      dsimp only [checkReadBlock, firstEmptyFifo]
      rw [hnq, hmask0, hev]; simp
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hcrb]
  dsimp only
  rw [hmask0, popMaskedFifos_zero, hdp shared env, hrdEq]
  dsimp only
  cases hblk : checkWriteBlock shared env rd with
  | some reason =>
    dsimp only
    rw [hpure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfrz := fetchWb_blocked_freeze cid q shared env true rd wdata nextPc hcs hnqr hwb hblk
    exact ⟨1, by decide, q, hfrz,
      .clean htrap hpwb (.stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb)⟩
  | none =>
    dsimp only
    have hnqrN : q.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid shared nextPc := fun h0 => by
      rw [hnpc h0]; exact hnqrNext
    have ⟨q', hstep, hcb⟩ := fetchWb_commit cid q core shared env rd wdata nextPc
      hrm hcs hnqr hwb hnqrN hblk
    have htr1 : (applyDeviceWrite core shared rd wdata).1.trapped = false := by
      cases rd <;> simpa [applyDeviceWrite] using htrap
    have hpwb1 : (applyDeviceWrite core shared rd wdata).1.pendingWb = none := by
      cases rd <;> simpa [applyDeviceWrite] using hpwb
    refine ⟨1, by decide, q', hstep, .clean htr1 hpwb1 ?_⟩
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

/-- Refinement for a read-phase-blocked instruction (`checkReadBlock = some _`) starting in
`CleanBoundary.readyLdRs1` (`1` cycle freeze via `ldRs1_blocked_freeze`). -/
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
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hblk]
  have hfrz := ldRs1_blocked_freeze cid q core shared env true hrm hcs hs2 hnoj hdec href hblk
  exact ⟨1, by decide, q, hfrz, .clean htrap hpwb hcb⟩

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

/-- Single cycle of an illegal instruction in `cpuStateLdRs1` (either trapping immediately when
`ecall_ebreak = 1 ∨ pcpi_timeout = 1`, or staying in `cpuStateLdRs1` with `pcpi_valid = 1` and
decrementing `pcpi_timeout_counter` while keeping `mem_wstrb = 0#4`, `mem_do_wdata = 0#1`,
`mem_do_rinst = 0#1`, `active = 0#2`, and `shared` unchanged). -/
private theorem illegal_ldRs1_step_one (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (w : BitVec 32)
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
      stepPicoCore cid q shared env true = (q', shared) ∧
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
  let inp := mkPicoCoreIn cid q shared env true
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
      (picoRv32EvalStep q inp).2.mem_wstrb != 0#4 && true) = false := by
    dsimp only [picoRv32EvalStep]
    rcases hnoBusWr with hv | hw
    · simp [hv]
    · simp [hw]
  have hfr' : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 := hfr
  have hstep : stepPicoCore cid q shared env true = ((picoRv32EvalStep q inp).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfr', popMaskedFifos_zero,
      applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) (applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen)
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
      , latched_branch := q.core.exec.latched_branch, mem_ready := 1#1
      , mem_rdata := inp.mem_rdata }).mem_la_write = 0#1 := by
    dsimp only [memCombEval]; rw [hmwr]; simp
  have hrst : inp.resetn = 1#1 := rfl
  have hrdy : inp.mem_ready = 1#1 := rfl
  refine ⟨(picoRv32EvalStep q inp).1, hstep, ?_⟩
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
        , latched_branch := q.core.exec.latched_branch, mem_ready := 1#1
        , mem_rdata := inp.mem_rdata }).mem_rdata_latched
    , mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }
    w rfl rfl (Or.inl hdt) hs2
  refine ⟨hact', hdAg.2, hdAg.1, rfl, ?_, rfl, rfl, rfl⟩
  rcases hwstrb0_or_launch with hw0 | ⟨hmst0, hmpr1⟩
  · exact stepMemIfEval_wstrb_zero _ rfl hw0 hmwr hlaw0
  · dsimp only [stepMemIfEval]; rw [htrap0, hmst0, hmpr1]; simp

/-- Countdown induction: starting in `cpuStateLdRs1` with `pcpi_valid = 1`, `pcpi_timeout = 0`,
`pcpi_timeout_counter = tc`, `instr_ecall_ebreak = 0`, `decodeMulKind = none`, `mem_wstrb = 0`,
reaches `CoreBoundaryRel.trapped` in `tc.toNat + 2` cycles with zero shared-state change. -/
private theorem illegal_timeout_countdown (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (w : BitVec 32)
    (htrapC : core.trapped = true)
    (hsafe :
      let r1 := (picoDecodeAll w).decoded_rs1
      let r2 := (picoDecodeAll w).decoded_rs2
      r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
      r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
      r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) :
    ∀ (n : Nat) (q : PicoRv32State),
      q.core.exec.pcpi_timeout_counter.toNat = n →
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
      ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared) ∧
        CoreBoundaryRel cid q' core shared := by
  intro n
  induction n with
  | zero =>
    intro q htc0 htr0 hcs hpv hto0 hact hmulN hmws hri hmrd hmwr hdt hall htrap1 hec0
    have htcEq0 : q.core.exec.pcpi_timeout_counter = 0#4 :=
      BitVec.eq_of_toNat_eq htc0
    -- Cycle 1: `tc = 0#4` sets `pcpi_timeout := 1#1`
    obtain ⟨q1, hstep1, hact1, htr1, hcs1, _, _, hto1, hpcpi1, hall1, hdt1, hmws1, hri1,
        hmrd1, hmwr1⟩ :=
      illegal_ldRs1_step_one cid q shared env w htr0 hcs hact hmulN (Or.inr hmws) (Or.inl hmws)
        hri hmrd hmwr hdt hall.toStage2 htrap1 hsafe
    simp only [hto0, hec0, htcEq0, QuartzSimp.bv1_zero_ne_zero, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, bv1_ofBool_t] at hcs1 hto1
    -- Cycle 2: `pcpi_timeout = 1#1` transitions to `cpuStateTrap`!
    have htrap1_1 : instrTrapEval q1.core.dec = 1#1 :=
      (instrTrapEval_of_stage2 hall1.toStage2).trans
        ((instrTrapEval_of_stage2 hall.toStage2).symm.trans htrap1)
    obtain ⟨q2, hstep2, _, _, hcs2, _, _, _, _, _, _, hmws2, _, _, hmwr2⟩ :=
      illegal_ldRs1_step_one cid q1 shared env w htr1 hcs1 hact1 (by rw [hpcpi1]; exact hmulN)
        (Or.inr hmws1) (Or.inl hmws1) hri1 hmrd1 hmwr1 hdt1 hall1.toStage2 htrap1_1 hsafe
    simp only [hto1, QuartzSimp.bv1_one_ne_zero, Bool.true_or, ↓reduceIte] at hcs2
    refine ⟨2, by decide, q2, ?_, .trapped htrapC hcs2 hmws2 hmwr2⟩
    change runPicoCore cid q shared env (1 + 1) = (q2, shared)
    rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hstep2
  | succ m ih =>
    intro q htcm htr0 hcs hpv hto0 hact hmulN hmws hri hmrd hmwr hdt hall htrap1 hec0
    have htcNe0 : q.core.exec.pcpi_timeout_counter ≠ 0#4 := by
      intro h; rw [h] at htcm; simp at htcm
    have htcEqF : (q.core.exec.pcpi_timeout_counter == 0#4) = false := beq_false_of_ne htcNe0
    have htcNeT : (q.core.exec.pcpi_timeout_counter != 0#4) = true := by simp [bne, htcEqF]
    obtain ⟨q1, hstep1, hact1, htr1, hcs1, hpv1, htc1, hto1, hpcpi1, hall1, hdt1, hmws1, hri1,
        hmrd1, hmwr1⟩ :=
      illegal_ldRs1_step_one cid q shared env w htr0 hcs hact hmulN (Or.inr hmws) (Or.inl hmws)
        hri hmrd hmwr hdt hall.toStage2 htrap1 hsafe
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
    have ⟨k2, hk2, q', hrun2, hrel2⟩ := ih q1 htc1Nat htr1 hcs1 hpv1 hto1 hact1
      (by rw [hpcpi1]; exact hmulN) hmws1 hri1 hmrd1 hmwr1 hdt1 hall1 htrap1_1 hec0_1
    refine ⟨1 + k2, by omega, q', ?_, hrel2⟩
    rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun2

private theorem illegal_not_jalr (w : BitVec 32)
    (htrap1 : instrTrapEval (picoDecodeAll w) = 1#1) :
    (picoDecodeAll w).flow.instr_jalr = 0#1 := by
  dsimp only [instrTrapEval] at htrap1
  rcases QuartzSimp.bv1_cases (picoDecodeAll w).flow.instr_jalr with h | h
  · exact h
  · exfalso
    rw [h] at htrap1
    simp [QuartzSimp.bv1_one_ne_zero] at htrap1

/-- Illegal-instruction refinement (`bioDecode = none`) from `CleanBoundary.readyLdRs1` under
`StepPrecond`'s non-blocking phantom-operand guard: enters `CoreBoundaryRel.trapped` with zero
shared-state change (`1` cycle for `ECALL`/`EBREAK`/`C.EBREAK`, `18` cycles otherwise). -/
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
  -- Run Cycle 1: either traps immediately (`ecall`/`ebreak`) or arms `pcpi_valid = 1, tc = 0xf`
  obtain ⟨q1, hstep1, hact1, htr1, hcs1, hpv1, htc1, hto1, hpcpi1, hall1, hdt1, hmws1, hri1,
      hmrd1, hmwr1⟩ :=
    illegal_ldRs1_step_one cid q shared env w hrm.2.2.2.2.1 hcs hrm.2.2.2.1
      (by rw [hpcpi]; exact hmulNone) (Or.inl hmval) (Or.inr ⟨hmst, hpr1⟩) hri hmrd hmwr hdt hs2
      htrap1q hsafe
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdecNone]
  dsimp only
  rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_ecall_ebreak with hec | hec
  · -- Non-`ecall`/`ebreak` illegal instruction: countdown from `0xf#4` to trap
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
    have ⟨k2, hk2, q', hrun2, hrel2⟩ := illegal_timeout_countdown cid
      { pc := core.pc, regs := core.regs, gpioMask := core.gpioMask, eventMask := core.eventMask
      , trapped := true, pendingWb := none }
      shared env w rfl hsafe 15 q1 (by rw [htc1]; rfl) htr1 hcs1 hpv1 hto1 hact1
      (by rw [hpcpi1, hpcpi]; exact hmulNone) hmws1 hri1 hmrd1 hmwr1 hdt1 hall1 htrap1_1 hec1
    refine ⟨1 + k2, by omega, q', ?_, hrel2⟩
    rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun2
  · -- `ECALL` / `EBREAK` / `C.EBREAK`: traps immediately in 1 cycle!
    simp only [hec, QuartzSimp.bv1_one_ne_zero, Bool.or_true, ↓reduceIte] at hcs1
    exact ⟨1, by decide, q1, hstep1, .trapped rfl hcs1 hmws1 hmwr1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
