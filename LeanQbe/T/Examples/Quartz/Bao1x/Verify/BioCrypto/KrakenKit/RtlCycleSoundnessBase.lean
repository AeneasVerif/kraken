/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Fetch-DAG & Writeback Exact `qPicoRv32` RTL Cycle Lemmas (`KrakenKit.RtlCycleSoundnessBase`)

Proves exact `runPicoCore` (`qPicoRv32.stepFn`, `mem_ready = true`) clock-cycle counts for:
1. `fetchWait_exact_cycles`: exact cycles (`1..5`) from every `FetchMemInv` node to `ReadyBoundary`.
2. `fetchWb_commit_exact`: exact cycles (`1..5`) from every `FetchWbState` node to `ReadyBoundary`.
3. `jal_exact_cycles`, `alu_exact_cycles`, `jalr_exact_cycles`, `branch_exact_cycles`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv32_bit1_extract bv32_getElem1_eq)

@[expose] public section

/-! ## 1. Unaligned-32-Bit Predicate & `ReadyBoundary` -/

/-- True iff the instruction at `pc` straddles two 32-bit words (`pc % 4 == 2` and 32-bit). -/
def isUnaligned32At (cid : CoreId) (shared : BioSharedState) (pc : BitVec 32) : Bool :=
  pc.getLsbD 1 && ((bioFetchHalf cid shared pc).extractLsb' 0 2 == 3#2)

theorem isUnaligned32At_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc : BitVec 32}
    (heq : bioReadWord32 cid sh2 pc = bioReadWord32 cid sh1 pc) :
    isUnaligned32At cid sh2 pc = isUnaligned32At cid sh1 pc := by
  dsimp only [isUnaligned32At]
  rw [bioFetchHalf_eq_of_mem heq]

/-- Decoded, ready-to-execute hardware boundary (`readyLdRs1` or `readyJal`), excluding
in-flight `fetchWait` and non-`JAL` writeback stalls. -/
def ReadyBoundary (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) : Prop :=
  core.trapped = false ∧ core.pendingWb = none ∧
  (q.core.exec.cpu_state = cpuStateLdRs1 ∨
    (q.core.exec.cpu_state = cpuStateFetch ∧
     q.core.exec.latched_store = 0#1 ∧
     q.core.exec.latched_branch = 1#1 ∧
     (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jal = 1#1)) ∧
  CleanBoundary cid q core shared

theorem ReadyBoundary.toCoreBoundaryRel {cid : CoreId} {q : PicoRv32State}
    {core : BioCoreState} {shared : BioSharedState}
    (h : ReadyBoundary cid q core shared) :
    CoreBoundaryRel cid q core shared :=
  .clean h.1 h.2.1 h.2.2.2

/-- Exact `runPicoCore` cycles from a `CleanBoundary.fetchWait` state to `ReadyBoundary`. -/
def fetchWaitCycles (cid : CoreId) (shared : BioSharedState) (pc32 : BitVec 32)
    (m : PicoMemState) (d : PicoDecState) : Nat :=
  let u32 := isUnaligned32At cid shared pc32
  if d.decoder_trigger != 0#1 then 1
  else if m.mem_state == 3#2 then 2
  else if m.mem_state == 1#2 then
    if m.mem_la_secondword != 0#1 then 2
    else if u32 then 3 else 2
  else if m.mem_do_prefetch != 0#1 || m.mem_do_rinst != 0#1 then
    if u32 then 4 else 3
  else if u32 then 5 else 4

theorem fetchWaitCycles_of_mem {cid : CoreId} {sh1 sh2 : BioSharedState} {pc32 : BitVec 32}
    {m : PicoMemState} {d : PicoDecState}
    (heq : bioReadWord32 cid sh2 pc32 = bioReadWord32 cid sh1 pc32) :
    fetchWaitCycles cid sh2 pc32 m d = fetchWaitCycles cid sh1 pc32 m d := by
  dsimp only [fetchWaitCycles]
  rw [isUnaligned32At_of_mem heq]

/-! ## 2. Exact Fetch-DAG Cycle Theorem (`fetchWait_exact_cycles`) -/

private theorem lo2_zero16_r (h : BitVec 16) :
    (0#16 ++ h : BitVec 32).extractLsb' 0 2 = h.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h16 : i < 16 := by omega
  simp [hi, h16]

private theorem fetchWait_dec_phwPending (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (h1 : pc32.getLsbD 1 = true) (hst : q.core.mem.mem_state = 1#2)
    (hval : q.core.mem.mem_valid = 0#1) (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hphw : q.core.mem.prefetched_high_word = 1#1)
    (hclr : q.core.mem.clear_prefetched_high_word_q = 0#1)
    (hbuf : q.core.mem.mem_16bit_buffer = bioFetchHalf cid shared pc32)
    (hdt0 : q.core.dec.decoder_trigger = 0#1) :
    let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
    fetchWaitCycles cid shared pc32 q.core.mem q.core.dec =
      1 + fetchWaitCycles cid shared pc32 q'.core.mem q'.core.dec := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr, hnpc]
    simp
  have hbit1 := bv32_bit1_extract pc32
  have h1' := bv32_getElem1_eq h1
  dsimp only
  rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t]
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := pc32.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
  · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
    have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
        mc.mem_la_use_prefetched_high_word = 1#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      simp [hst, hval, hri, hrd, hwr, hsec, hlmv, hphw, hclr, hbuf, hbit1, h1',
        lo2_zero16_r, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10]
    rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    dsimp only [fetchWaitCycles, isUnaligned32At, stepDecodeEval, stepMemIfEval, fsmFetchEval]
    simp [hc3, hc4, hc5, h1, hbeq, hdt0, hst, hsec, htrap]
  · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
      beq_false_of_ne h32
    have hmc : mc.mem_done = 1#1 := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      simp [hst, hval, hri, hrd, hwr, hsec, hphw, hclr, hbuf, hbit1, h1',
        lo2_zero16_r, hbeq, bv2_eq_13, bv2_ne_10]
    dsimp only [fetchWaitCycles, isUnaligned32At, stepDecodeEval]
    simp [hmc, hbeq, hdt0, hst, hsec, hri]

private theorem fetchWait_dec_fetching1 (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 1#2) (hval : q.core.mem.mem_valid = 1#1)
    (hri : q.core.mem.mem_do_rinst = 1#1) (hrd : q.core.mem.mem_do_rdata = 0#1)
    (hwr : q.core.mem.mem_do_wdata = 0#1) (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hfw : q.core.mem.mem_la_firstword_reg = BitVec.ofBool (pc32.getLsbD 1))
    (haddr : q.core.mem.mem_addr_hi = pc32.extractLsb' 2 30)
    (hdt0 : q.core.dec.decoder_trigger = 0#1) (hcl : PhwClean q.core.mem)
    (hnophw : pc32.getLsbD 1 = true → q.core.mem.prefetched_high_word = 0#1) :
    let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
    fetchWaitCycles cid shared pc32 q.core.mem q.core.dec =
      1 + fetchWaitCycles cid shared pc32 q'.core.mem q'.core.dec := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr, hnpc]
    simp
  have hbit1 := bv32_bit1_extract pc32
  have hrd_eq : (mkPicoCoreIn cid q shared env true).mem_rdata = bioReadWord32 cid shared pc32 := by
    dsimp only [mkPicoCoreIn]
    rw [haddr, bioReadWord32_of_extract]
  dsimp only
  rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t]
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := pc32.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  cases hp1 : pc32.getLsbD 1 with
  | false =>
    have hp1' := bv32_getElem1_eq hp1
    have hmc : mc.mem_done = 1#1 := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      rcases hcl with h0 | h0 <;>
        simp [h0, hst, hval, hri, hrd, hwr, hsec, hbit1, hp1', bv2_eq_13, bv2_ne_10, ite_self]
    dsimp only [fetchWaitCycles, isUnaligned32At, stepDecodeEval]
    simp [hmc, hp1', hdt0, hst, hsec, hri]
  | true =>
    have hp1' := bv32_getElem1_eq hp1
    have hph0 : q.core.mem.prefetched_high_word = 0#1 := hnophw hp1
    have hhi16 : (bioReadWord32 cid shared pc32).extractLsb' 16 16 =
        bioFetchHalf cid shared pc32 := (bioReadHalf_of_unaligned hp1).symm
    by_cases h32 : (bioFetchHalf cid shared pc32).extractLsb' 0 2 = 3#2
    · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = true := by simp [h32]
      have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 1#1 ∧
          mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 1#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 := by
        rw [← hmc_def]
        dsimp only [memCombEval]
        simp [hst, hval, hri, hrd, hwr, hsec, hfw, hph0, hbit1, hp1', hrd_eq, hhi16,
          lo2_zero16_r, hbeq, bv2_eq_10, bv2_eq_13, bv2_ne_10, ite_self]
      rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
      dsimp only [fetchWaitCycles, isUnaligned32At, stepDecodeEval, stepMemIfEval, fsmFetchEval]
      simp [hc3, hc4, hc5, hp1, hbeq, hdt0, hst, hsec, htrap]
    · have hbeq : ((bioFetchHalf cid shared pc32).extractLsb' 0 2 == 3#2) = false :=
        beq_false_of_ne h32
      have hmc : mc.mem_done = 1#1 := by
        rw [← hmc_def]
        dsimp only [memCombEval]
        simp [hst, hval, hri, hrd, hwr, hsec, hph0, hbit1, hp1', hrd_eq, hhi16,
          lo2_zero16_r, hbeq, bv2_eq_13, bv2_ne_10]
      dsimp only [fetchWaitCycles, isUnaligned32At, stepDecodeEval]
      simp [hmc, hbeq, hdt0, hst, hsec, hri]

private theorem fetchWait_dec_idle (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch) (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1) (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2) (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hst : q.core.mem.mem_state = 0#2) (hval : q.core.mem.mem_valid = 0#1)
    (hrd : q.core.mem.mem_do_rdata = 0#1) (hwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt0 : q.core.dec.decoder_trigger = 0#1) (hcl : PhwClean q.core.mem) :
    let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
    fetchWaitCycles cid shared pc32 q.core.mem q.core.dec =
      1 + fetchWaitCycles cid shared pc32 q'.core.mem q'.core.dec := by
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      pc32.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr, hnpc]
    simp
  have hbit1 := bv32_bit1_extract pc32
  dsimp only
  rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t]
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := pc32.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
  cases hdo : ((q.core.mem.mem_do_prefetch != 0#1) || (q.core.mem.mem_do_rinst != 0#1)) with
  | false =>
    have hmc : mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hrd, hwr, hsec, hlmv, hdo]
    rcases hmc with ⟨hc2, hc4, hc5, hc6⟩
    dsimp only [fetchWaitCycles, stepDecodeEval, stepMemIfEval, fsmFetchEval]
    simp [hc4, hdt0, hst, hrd, hwr, hdo, htrap]
    cases isUnaligned32At cid shared pc32 <;> rfl
  | true =>
    have hmc : mc.mem_done = 0#1 ∧ mc.mem_la_write = 0#1 ∧
        (mc.mem_la_read = 1#1 ∨ mc.mem_la_use_prefetched_high_word = 1#1) := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      cases hp1 : pc32.getLsbD 1 with
      | false =>
        have hp1' := bv32_getElem1_eq hp1
        rcases hcl with h0 | h0 <;>
          simp [h0, hst, hval, hrd, hwr, hsec, hlmv, hdo, hbit1, hp1']
      | true =>
        have hp1' := bv32_getElem1_eq hp1
        rcases QuartzSimp.bv1_cases q.core.mem.prefetched_high_word with hph | hph
        · simp [hst, hval, hrd, hwr, hsec, hlmv, hdo, hbit1, hp1', hph]
        · have hclr : q.core.mem.clear_prefetched_high_word_q = 0#1 :=
            hcl.resolve_left (by
              rw [hph]
              decide)
          simp [hst, hval, hrd, hwr, hsec, hlmv, hdo, hbit1, hp1', hph, hclr]
    rcases hmc with ⟨hc4, hc6, hc5 | hc2⟩
    · dsimp only [fetchWaitCycles, stepDecodeEval, stepMemIfEval, fsmFetchEval]
      simp [hc4, hdt0, hst, hrd, hwr, hsec, hdo, htrap]
      cases isUnaligned32At cid shared pc32 <;> rfl
    · dsimp only [fetchWaitCycles, stepDecodeEval, stepMemIfEval, fsmFetchEval]
      simp [hc4, hdt0, hst, hrd, hwr, hsec, hdo, htrap]
      cases isUnaligned32At cid shared pc32 <;> rfl

/-- Every single-cycle advance of a `FetchMemInv` node with `decoder_trigger = 0#1` decrements
`fetchWaitCycles` by **exactly 1**. -/
private theorem fetchWait_step_dec_cycles (cid : CoreId) (q : PicoRv32State)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 : BitVec 32)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hbr : q.core.exec.latched_branch = 0#1)
    (htrap : q.core.exec.trap = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31)
    (hpmul : q.pcpi_mul.active = 0#2)
    (hpv : q.core.exec.pcpi_valid = 0#1)
    (hptc : q.core.exec.pcpi_timeout_counter ≠ 0#4)
    (hfmi : FetchMemInv cid shared pc32 q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hdt0 : q.core.dec.decoder_trigger = 0#1) :
    let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
    fetchWaitCycles cid shared pc32 q.core.mem q.core.dec =
      1 + fetchWaitCycles cid shared pc32 q'.core.mem q'.core.dec := by
  cases hfmi with
  | prefetchedStage1 _ _ _ _ _ _ _ _ hdt1 _ _ _ _ =>
    exact absurd (hdt0.symm.trans hdt1) (by decide)
  | prefetchedStage2 _ _ _ _ _ _ _ _ hdt1 _ _ _ _ =>
    exact absurd (hdt0.symm.trans hdt1) (by decide)
  | prefetchedRaw h1 hst hval hri hrd hwr hsec hlmv _ _ hphw =>
    rcases hphw with ⟨⟨hcl, _⟩, _⟩
    have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
    have hwb_np :
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
        pc32.extractLsb' 1 31 := by
      dsimp only [wbCombEval]
      rw [hbr, hnpc]
      simp
    have hbit1 := bv32_bit1_extract pc32
    have h1' := bv32_getElem1_eq h1
    have hmc : (memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := pc32.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 1#1 := by
      dsimp only [memCombEval]
      rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hri, hrd, hwr, hsec, hbit1, h1', bv2_ne_30]
    dsimp only
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t]
    dsimp only [fetchWaitCycles, stepDecodeEval]
    simp [hmc, hdt0, hst, hri]
  | fetching2 _ _ hst hval _ hri hrd hwr hsec _ _ hcl _ =>
    have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs hpv hptc hpmul
    have hwb_np :
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
        pc32.extractLsb' 1 31 := by
      dsimp only [wbCombEval]
      rw [hbr, hnpc]
      simp
    have hmc : (memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := pc32.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 1#1 := by
      dsimp only [memCombEval]
      rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hri, hrd, hwr, hsec, bv2_eq_13, bv2_ne_10]
    dsimp only
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t]
    dsimp only [fetchWaitCycles, stepDecodeEval]
    simp [hmc, hdt0, hst, hsec, hri]
  | phwPending h1 hst hval _ hri hrd hwr hsec _ hlmv hphw hclr hbuf _ =>
    exact fetchWait_dec_phwPending cid q shared env pc32 hcs hbr htrap hnpc hpmul hpv hptc
      h1 hst hval hri hrd hwr hsec hlmv hphw hclr hbuf hdt0
  | fetching1 hst hval _ hri hrd hwr hsec hfw haddr _ hcl hnophw =>
    exact fetchWait_dec_fetching1 cid q shared env pc32 hcs hbr htrap hnpc hpmul hpv hptc
      hst hval hri hrd hwr hsec hfw haddr hdt0 hcl hnophw
  | idle hst hval hrd hwr hsec hlmv _ hphw =>
    exact fetchWait_dec_idle cid q shared env pc32 hcs hbr htrap hnpc hpmul hpv hptc
      hst hval hrd hwr hsec hlmv hdt0 hphw.1

/-- Exact cycle count from any `CleanBoundary.fetchWait` state to `ReadyBoundary` under
`runPicoCore` (`mem_ready = true`), leaving `shared` unchanged. -/
theorem fetchWait_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32)) :
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env
        (fetchWaitCycles cid shared (core.pc &&& ~~~1#32) q.core.mem q.core.dec) = (q', shared) ∧
      ReadyBoundary cid q' core shared := by
  let pc32 := core.pc &&& ~~~1#32
  have haux : ∀ (n : Nat) (q : PicoRv32State),
      fetchWaitCycles cid shared pc32 q.core.mem q.core.dec = n →
      RegsAndMulInv q core →
      q.core.exec.cpu_state = cpuStateFetch →
      q.core.exec.latched_store = 0#1 →
      q.core.exec.latched_branch = 0#1 →
      q.core.exec.reg_next_pc_hi = pc32.extractLsb' 1 31 →
      FetchMemInv cid shared pc32 q.core.mem q.core.dec q.core.exec.pcpi_insn →
      FetchNoQuantaRd q.core.dec →
      ∃ q' : PicoRv32State,
        runPicoCore cid q shared env n = (q', shared) ∧ ReadyBoundary cid q' core shared := by
    intro n
    induction n with
    | zero =>
      intro q hn
      dsimp only [fetchWaitCycles] at hn
      split at hn <;> try omega
      split at hn <;> try omega
      split at hn <;> try omega
      · split at hn <;> try omega
        split at hn <;> omega
      · split at hn
        · split at hn <;> omega
        · split at hn <;> omega
    | succ m ih =>
      intro q hn hrm hcs hst hbr hnpc hfmi hnqr
      have heven : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
      have ⟨hstep, hregs'⟩ :=
        fetchWait_step_no_shared cid q shared env pc32 true hcs hst hbr hfmi hnqr
      have hadv := fetchMem_advance_one cid q shared env pc32 heven hcs hbr hrm.2.2.2.2.1
        hnpc hrm.2.2.2.1 hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi
      let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
      have hcb0 := fetchAdvancePost_to_cleanBoundary cid q q1 core shared
        (by
          rw [hregs']
          exact hrm.1) (by
          rw [hregs']
          exact hrm.2.1)
        (by
          rw [hregs']
          exact hrm.2.2.1) hnqr hnqrPc hfmi hadv
      rcases hcb0 with ⟨hdt0, _, _, hcs1, hst1, hbr1, hnpc1, hfmi1, hnqr1, hrm1⟩ |
          ⟨hdt1, hcb1, hcs1⟩
      · have hdec : fetchWaitCycles cid shared pc32 q.core.mem q.core.dec =
            1 + fetchWaitCycles cid shared pc32 q1.core.mem q1.core.dec :=
          fetchWait_step_dec_cycles cid q shared env pc32 hcs hbr hrm.2.2.2.2.1
            hnpc hrm.2.2.2.1 hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi hdt0
        have hm : fetchWaitCycles cid shared pc32 q1.core.mem q1.core.dec = m := by omega
        obtain ⟨q', hrun, hrdy⟩ := ih q1 hm hrm1 hcs1 hst1 hbr1 hnpc1 hfmi1 hnqr1
        refine ⟨q', ?_, hrdy⟩
        rw [show m + 1 = 1 + m by omega, runPicoCore_add]
        change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env m) = _
        rw [hstep]
        exact hrun
      · have hm0 : m = 0 := by
          dsimp only [fetchWaitCycles] at hn
          rw [hdt1] at hn
          simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte] at hn
          omega
        subst hm0
        refine ⟨q1, hstep, htrap, hpwb, ?_, hcb1⟩
        rcases hcs1 with hld | ⟨hf, hlb⟩
        · exact Or.inl hld
        · have hls0 : q1.core.exec.latched_store = 0#1 := by
            have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs
              hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
            exact hp.2.2.2.2.2.2.1
          have hjal1 : (picoDecodeAll (picoLatchedWord cid shared pc32)).flow.instr_jal = 1#1 := by
            have hqjal : q.core.dec.flow.instr_jal = 1#1 := by
              have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs
                hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
              have hlb' := hp.2.2.2.2.2.2.2.1
              dsimp only [q1] at hlb
              rw [hlb'] at hlb
              dsimp only [fsmFetchEval] at hlb
              rw [hdt1] at hlb
              rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_jal with h0 | h1
              · rw [h0] at hlb
                exact absurd hlb (by decide)
              · exact h1
            have hs1 : DecStage1Agrees q.core.dec (picoLatchedWord cid shared pc32) := by
              cases hfmi with
              | prefetchedStage1 _ _ _ _ _ _ _ _ _ _ _ hs1 _ => exact hs1
              | prefetchedStage2 _ _ _ _ _ _ _ _ _ _ hall _ _ => exact decStage1_of_all hall
              | idle _ _ _ _ _ _ h0 _ => exact absurd (h0.symm.trans hdt1) (by decide)
              | phwPending _ _ _ _ _ _ _ _ _ _ _ _ _ h0 =>
                exact absurd (h0.symm.trans hdt1) (by decide)
              | fetching1 _ _ _ _ _ _ _ _ _ h0 _ _ => exact absurd (h0.symm.trans hdt1) (by decide)
              | fetching2 _ _ _ _ _ _ _ _ _ _ _ _ h0 =>
                exact absurd (h0.symm.trans hdt1) (by decide)
              | prefetchedRaw _ _ _ _ _ _ _ _ _ h0 _ =>
                exact absurd (h0.symm.trans hdt1) (by decide)
            rw [picoDecodeAll_eq_direct]
            exact hs1.2.2.1.symm.trans hqjal
          exact Or.inr ⟨hf, hls0, hlb, hjal1⟩
  exact haux _ q rfl hrm hcs hst hbr hnpc hfmi hnqr

/-! ## 3. Exact Writeback-Commit Cycle Theorem (`fetchWb_commit_exact`) -/

/-- Exact `runPicoCore` cycles from an unblocked `FetchWbState` to `ReadyBoundary` at `nextPc`. -/
def fetchWbCycles (cid : CoreId) (shared : BioSharedState) (q : PicoRv32State)
    (nextPc : BitVec 32) : Nat :=
  let u32 := isUnaligned32At cid shared nextPc
  if q.core.exec.latched_branch == 0#1 then
    fetchWaitCycles cid shared nextPc q.core.mem q.core.dec
  else if q.core.exec.latched_store == 0#1 then
    if u32 then 4 else 3
  else
    if u32 then 5 else 4

/-- From ANY unblocked `FetchWbState` (`normal`, `jal`, or `jalr`), `runPicoCore` commits
`applyDeviceWrite` and reaches `ReadyBoundary` at `nextPc` in **exact** `fetchWbCycles` ticks! -/
theorem fetchWb_commit_exact (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (wdata nextPc : BitVec 32)
    (htrap : core.trapped = false)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hwb : FetchWbState cid shared q rd wdata nextPc)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hunblk : checkWriteBlock shared env rd = none) :
    let (core1, shared1) := applyDeviceWrite core shared rd wdata
    let core' := { core1 with pc := nextPc, pendingWb := none }
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env (fetchWbCycles cid shared q nextPc) = (q', shared1) ∧
      ReadyBoundary cid q' core' shared1 := by
  have htr1 : (applyDeviceWrite core shared rd wdata).1.trapped = false := by
    cases rd <;> simpa [applyDeviceWrite] using htrap
  have hmeq : InstrMemEqAt cid shared (applyDeviceWrite core shared rd wdata).2 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_applyDeviceWrite cid core shared rd wdata a)
      nextPc
  have hnqrNext1 : NoQuantaRdAt cid (applyDeviceWrite core shared rd wdata).2 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq]
    exact hnqrNext
  obtain ⟨q1, hstep1, hcb1⟩ := fetchWb_commit cid q core shared env rd wdata nextPc
    hrm hcs hnqr hwb (fun _ => hnqrNext) hunblk
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  have hq1Eq : q1 = (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1 := by
    have ⟨hst, _⟩ := fetchWb_stall_eq cid q shared env true rd wdata nextPc hcs hnqr hwb
    rw [hunblk] at hst
    rw [stepPicoCore_eq_eval] at hstep1
    dsimp only [Option.isSome] at hst
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hstep1
    exact (Prod.mk.inj hstep1).1.symm
  cases hwb with
  | normal _ hbr _ _ hnpc heven hfmi =>
    have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    dsimp only [fetchWbCycles]
    rw [hbr]
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases QuartzSimp.bv1_cases q.core.dec.decoder_trigger with hdt0 | hdt1
    · have hdec := fetchWait_step_dec_cycles cid q shared env nextPc hcs hbr hrm.2.2.2.2.1
        hnpc hrm.2.2.2.1 hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hfmi hdt0
      rw [← hq1Eq] at hdec
      have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
        rw [hq1Eq, hp.2.2.2.2.2.1]
        dsimp only [fsmFetchEval]
        rw [hdt0, hcs]
        rfl
      have hlb1 : q1.core.exec.latched_branch = 0#1 := by
        rw [hq1Eq, hp.2.2.2.2.2.2.2.1]
        dsimp only [fsmFetchEval]
        rw [hdt0]
        rfl
      have hls1 : q1.core.exec.latched_store = 0#1 := by
        rw [hq1Eq]
        exact hp.2.2.2.2.2.2.1
      cases hcb1 with
      | fetchWait hrm1 _ _ _ hnpc1 hfmi1 hnqr1 =>
        obtain ⟨q', hrun, hrdy⟩ := fetchWait_exact_cycles cid q1
          { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none }
          (applyDeviceWrite core shared rd wdata).2 env htr1 rfl hrm1 hcs1 hls1 hlb1 hnpc1 hfmi1
          hnqr1 (by
            dsimp only
            rw [hpcEq]
            exact hnqrNext1)
        refine ⟨q', ?_, hrdy⟩
        rw [hdec, runPicoCore_add]
        change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
        rw [hstep1]
        dsimp only
        rw [← fetchWaitCycles_of_mem hmeq.1, ← hpcEq]
        exact hrun
      | readyLdRs1 _ hcsL => exact absurd (hcs1.symm.trans hcsL) (by decide)
      | readyJal _ _ hlbJ => exact absurd (hlb1.symm.trans hlbJ) (by decide)
      | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
        cases hwbS with
        | normal hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
        | jal _ hlbS => exact absurd (hlb1.symm.trans hlbS) (by decide)
        | jalr hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
    · have hc1 : fetchWaitCycles cid shared nextPc q.core.mem q.core.dec = 1 := by
        dsimp only [fetchWaitCycles]
        rw [hdt1]
        simp
      rw [hc1]
      refine ⟨q1, hstep1, htr1, rfl, ?_, hcb1⟩
      rcases QuartzSimp.bv1_cases q.core.dec.flow.instr_jal with hjal0 | hjal1
      · left
        rw [hq1Eq, hp.2.2.2.2.2.1]
        dsimp only [fsmFetchEval]
        rw [hdt1, hjal0]
        rfl
      · right
        have hjalAll : (picoDecodeAll (picoLatchedWord cid (applyDeviceWrite core shared rd wdata).2
            (nextPc &&& ~~~1#32))).flow.instr_jal = 1#1 := by
          rw [hpcEq, picoLatchedWord_eq_of_mem hmeq, picoDecodeAll_eq_direct]
          have hs1 : DecStage1Agrees q.core.dec (picoLatchedWord cid shared nextPc) := by
            cases hfmi with
            | prefetchedStage1 _ _ _ _ _ _ _ _ _ _ _ hs1 _ => exact hs1
            | prefetchedStage2 _ _ _ _ _ _ _ _ _ _ hall _ _ => exact decStage1_of_all hall
            | idle _ _ _ _ _ _ h0 _ => exact absurd (h0.symm.trans hdt1) (by decide)
            | phwPending _ _ _ _ _ _ _ _ _ _ _ _ _ h0 =>
              exact absurd (h0.symm.trans hdt1) (by decide)
            | fetching1 _ _ _ _ _ _ _ _ _ h0 _ _ => exact absurd (h0.symm.trans hdt1) (by decide)
            | fetching2 _ _ _ _ _ _ _ _ _ _ _ _ h0 => exact absurd (h0.symm.trans hdt1) (by decide)
            | prefetchedRaw _ _ _ _ _ _ _ _ _ h0 _ => exact absurd (h0.symm.trans hdt1) (by decide)
          exact hs1.2.2.1.symm.trans hjal1
        refine ⟨?_, (by
            rw [hq1Eq]
            exact hp.2.2.2.2.2.2.1), ?_, hjalAll⟩
        · rw [hq1Eq, hp.2.2.2.2.2.1]
          dsimp only [fsmFetchEval]
          rw [hdt1, hjal1, hcs]
          rfl
        · rw [hq1Eq, hp.2.2.2.2.2.2.2.1]
          dsimp only [fsmFetchEval]
          rw [hdt1, hjal1]
          rfl
  | jal hst1 hbr _ _ hnpc heven hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    dsimp only [fetchWbCycles]
    rw [hbr, hst1]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
      rw [hq1Eq, hp.2.2.2.2.2.1]
      dsimp only [fsmFetchEval]
      rw [hdt, hcs]
      rfl
    have hls1 : q1.core.exec.latched_store = 0#1 := by
      rw [hq1Eq]
      exact hp.2.2.2.2.2.2.1
    have hlb1 : q1.core.exec.latched_branch = 0#1 := by
      rw [hq1Eq, hp.2.2.2.2.2.2.2.1]
      dsimp only [fsmFetchEval]
      rw [hdt]
      rfl
    have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
      rw [hq1Eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [stepDecodeEval, memCombEval]
      simp [hmst, hmval, hri, hpr, hmrd, hmwr, hsec]
    have hm1 : q1.core.mem.mem_state = 1#2 ∧ q1.core.mem.mem_la_secondword = 0#1 := by
      have hbit1 := bv32_bit1_extract nextPc
      have hwb_np :
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
        dsimp only [wbCombEval]
        rw [hst1, hnpc]
        simp
      generalize hmc_def : memCombEval
        { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 1#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
      have hmc : mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 := by
        rw [← hmc_def]
        dsimp only [memCombEval]
        simp [hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv, hbit1]
      rcases hmc with ⟨hc2, hc4, hc5, hc6⟩
      rw [hq1Eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hwb_np, hbr, bv1_ofBool_t, hmc_def]
      dsimp only [stepMemIfEval, fsmFetchEval]
      simp [hmst, hri, hpr, hmrd, hmwr, hsec, hrm.2.2.2.2.1]
    cases hcb1 with
    | fetchWait hrm1 _ _ _ hnpc1 hfmi1 hnqr1 =>
      obtain ⟨q', hrun, hrdy⟩ := fetchWait_exact_cycles cid q1
        { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none }
        (applyDeviceWrite core shared rd wdata).2 env htr1 rfl hrm1 hcs1 hls1 hlb1 hnpc1 hfmi1
        hnqr1 (by
          dsimp only
          rw [hpcEq]
          exact hnqrNext1)
      have hfwc : fetchWaitCycles cid (applyDeviceWrite core shared rd wdata).2
          (nextPc &&& ~~~1#32) q1.core.mem q1.core.dec =
          if isUnaligned32At cid shared nextPc then 3 else 2 := by
        rw [hpcEq, fetchWaitCycles_of_mem hmeq.1]
        dsimp only [fetchWaitCycles]
        rw [hdt1, hm1.1, hm1.2]
        simp
      have hsplit : (if isUnaligned32At cid shared nextPc then 4 else 3) =
          1 + (if isUnaligned32At cid shared nextPc then 3 else 2) := by
        cases isUnaligned32At cid shared nextPc <;> rfl
      refine ⟨q', ?_, hrdy⟩
      have h10 : (1#1 == 0#1) = false := rfl
      rw [h10]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsplit, runPicoCore_add]
      change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
      rw [hstep1]
      dsimp only
      rw [← hfwc]
      exact hrun
    | readyLdRs1 _ hcsL => exact absurd (hcs1.symm.trans hcsL) (by decide)
    | readyJal _ _ hlbJ => exact absurd (hlb1.symm.trans hlbJ) (by decide)
    | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
      cases hwbS with
      | normal hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
      | jal _ hlbS => exact absurd (hlb1.symm.trans hlbS) (by decide)
      | jalr hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
  | jalr hst1 hbr _ _ _ htgt hmst hmval hri hpr hmrd hmwr hsec hlmv hdt =>
    have heven : nextPc.getLsbD 0 = false := by
      rw [← htgt]
      exact bv32_mask_even_lsb0 _
    have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq heven
    dsimp only [fetchWbCycles]
    rw [hbr, hst1]
    have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
      rw [hq1Eq, hp.2.2.2.2.2.1]
      dsimp only [fsmFetchEval]
      rw [hdt, hcs]
      rfl
    have hls1 : q1.core.exec.latched_store = 0#1 := by
      rw [hq1Eq]
      exact hp.2.2.2.2.2.2.1
    have hlb1 : q1.core.exec.latched_branch = 0#1 := by
      rw [hq1Eq, hp.2.2.2.2.2.2.2.1]
      dsimp only [fsmFetchEval]
      rw [hdt]
      rfl
    have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
      rw [hq1Eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [stepDecodeEval, memCombEval]
      simp [hmst, hmval, hri, hpr, hmrd, hmwr, hsec]
    have hm1 : q1.core.mem.mem_state = 0#2 ∧ q1.core.mem.mem_do_rinst = 1#1 := by
      generalize hmc_def : memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 1#1, mem_ready := 1#1
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata } = mc
      have hmc : mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_done = 0#1 ∧
          mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
        rw [← hmc_def]
        dsimp only [memCombEval]
        simp [hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv]
      rcases hmc with ⟨hc2, hc4, hc5, hc6⟩
      rw [hq1Eq, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hbr, bv1_ofBool_t, hmc_def]
      dsimp only [stepMemIfEval, fsmFetchEval]
      simp [hc4, hmst, hri, hpr, hmrd, hmwr, hdt, hrm.2.2.2.2.1]
    cases hcb1 with
    | fetchWait hrm1 _ _ _ hnpc1 hfmi1 hnqr1 =>
      obtain ⟨q', hrun, hrdy⟩ := fetchWait_exact_cycles cid q1
        { (applyDeviceWrite core shared rd wdata).1 with pc := nextPc, pendingWb := none }
        (applyDeviceWrite core shared rd wdata).2 env htr1 rfl hrm1 hcs1 hls1 hlb1 hnpc1 hfmi1
        hnqr1 (by
          dsimp only
          rw [hpcEq]
          exact hnqrNext1)
      have hfwc : fetchWaitCycles cid (applyDeviceWrite core shared rd wdata).2
          (nextPc &&& ~~~1#32) q1.core.mem q1.core.dec =
          if isUnaligned32At cid shared nextPc then 4 else 3 := by
        rw [hpcEq, fetchWaitCycles_of_mem hmeq.1]
        dsimp only [fetchWaitCycles]
        rw [hdt1, hm1.1, hm1.2]
        simp
      have hsplit : (if isUnaligned32At cid shared nextPc then 5 else 4) =
          1 + (if isUnaligned32At cid shared nextPc then 4 else 3) := by
        cases isUnaligned32At cid shared nextPc <;> rfl
      refine ⟨q', ?_, hrdy⟩
      have h10 : (1#1 == 0#1) = false := rfl
      rw [h10]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsplit, runPicoCore_add]
      change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
      rw [hstep1]
      dsimp only
      rw [← hfwc]
      exact hrun
    | readyLdRs1 _ hcsL => exact absurd (hcs1.symm.trans hcsL) (by decide)
    | readyJal _ _ hlbJ => exact absurd (hlb1.symm.trans hlbJ) (by decide)
    | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
      cases hwbS with
      | normal hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
      | jal _ hlbS => exact absurd (hlb1.symm.trans hlbS) (by decide)
      | jalr hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
