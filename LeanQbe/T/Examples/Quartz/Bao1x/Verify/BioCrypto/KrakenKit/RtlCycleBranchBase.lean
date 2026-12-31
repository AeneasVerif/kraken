/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleFlowBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Exact `qPicoRv32` RTL Cycle Lemmas for Conditional Branches (`KrakenKit.RtlCycleBranchBase`)

Proves `branch_exact_cycles`: under `runPicoCore` (`qPicoRv32.stepFn`, `mem_ready = true`), every
non-degenerate conditional branch (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, `C.BEQZ`, `C.BNEZ`)
executes between consecutive `ReadyBoundary` states in:
- `3 + u32(nextPc)` cycles (not taken), or
- `5 + u32(nextPc) + u32(tgtPc)` cycles (taken).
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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv32_bit1_extract)

@[expose] public section

/-- From the `cpuStateFetch` state ready for `branch_taken_commit`, reaches `ReadyBoundary` at
`tgtPc = tgtRaw &&& ~~~1#32` in **exact** `3 + u32(tgtPc)` cycles. -/
private theorem branch_taken_commit_exact (cid : CoreId) (q1 : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (tgtRaw : BitVec 32)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm1 : RegsAndMulInv q1 core) (hcs1 : q1.core.exec.cpu_state = cpuStateFetch)
    (hls1 : q1.core.exec.latched_store = 1#1) (hlb1 : q1.core.exec.latched_branch = 1#1)
    (hsa1 : q1.core.exec.latched_stalu = 0#1) (hrd1 : q1.core.exec.latched_rd = 0#5)
    (hrout1 : q1.core.exec.reg_out = tgtRaw)
    (hm1st : q1.core.mem.mem_state = 0#2) (hm1val : q1.core.mem.mem_valid = 0#1)
    (hm1ri : q1.core.mem.mem_do_rinst = 1#1) (hm1pr : q1.core.mem.mem_do_prefetch = 0#1)
    (hm1rd : q1.core.mem.mem_do_rdata = 0#1) (hm1wr : q1.core.mem.mem_do_wdata = 0#1)
    (hm1sec : q1.core.mem.mem_la_secondword = 0#1) (hm1lmv : q1.core.mem.last_mem_valid = 0#1)
    (hdt1 : q1.core.dec.decoder_trigger = 0#1) (hnqr1 : FetchNoQuantaRd q1.core.dec)
    (hnqrTgt : NoQuantaRdAt cid shared (tgtRaw &&& ~~~1#32)) :
    let tgtPc := tgtRaw &&& ~~~1#32
    ∃ q' : PicoRv32State,
      runPicoCore cid q1 shared env (3 + if isUnaligned32At cid shared tgtPc then 1 else 0) =
        (q', shared) ∧
      ReadyBoundary cid q' { core with pc := tgtPc } shared := by
  let tgtPc := tgtRaw &&& ~~~1#32
  obtain ⟨q2, hstep2, hcb2⟩ := branch_taken_commit cid q1 core shared env tgtRaw hrm1 hcs1
    hls1 hlb1 hsa1 hrd1 hrout1 hm1st hm1val hm1ri hm1pr hm1rd hm1wr hm1sec hm1lmv hdt1 hnqr1
  have hq2Eq : q2 = (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).1 := by
    rw [stepPicoCore_eq_eval] at hstep2
    dsimp only at hstep2
    have hst2F : hwCoreStall shared env
        (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).2 = false := by
      let inp1 := mkPicoCoreIn cid q1 shared env true
      let wb1 := wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }
      have hwen1 : wb1.cpuregs_wen = 0#1 := by
        dsimp only [wb1, wbCombEval]
        rw [hrd1]
        simp
      have hr1_1 : wb1.cpuregs_ren1 = 0#1 := by
        dsimp only [wb1, wbCombEval]
        rw [hcs1]
        simp [cpuStateFetch, cpuStateLdRs1]
      have hr2_1 : wb1.cpuregs_ren2 = 0#1 := by
        dsimp only [wb1, wbCombEval]
        rw [hcs1]
        simp [cpuStateFetch, cpuStateLdRs1]
      have hzero := hwCoreStall_wen_zero_ren_zero q1.cpuregs
        { reset_n := 1#1, wen := wb1.cpuregs_wen, ren1 := wb1.cpuregs_ren1
        , ren2 := wb1.cpuregs_ren2, waddr := wb1.cpuregs_waddr, raddr1 := wb1.cpuregs_raddr1
        , raddr2 := wb1.cpuregs_raddr2, wdata := wb1.cpuregs_wdata
        , regfifo_rdata_0 := inp1.regfifo_rdata_0, regfifo_rdata_1 := inp1.regfifo_rdata_1
        , regfifo_rdata_2 := inp1.regfifo_rdata_2, regfifo_rdata_3 := inp1.regfifo_rdata_3
        , gpio_pins := inp1.gpio_pins, aggregated_events := inp1.aggregated_events
        , core_id := inp1.core_id, clk_count := inp1.clk_count }
        hwen1 hr1_1 hr2_1 (bv6_ne20_of_bv5_ne20 hnqr1.1) (bv6_ne20_of_bv5_ne20 hnqr1.2)
      rw [hwCoreStall_of_evalStep]
      dsimp only [hwWriteStall]
      rw [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2]
      simp
    rw [hst2F] at hstep2
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
    exact (Prod.mk.inj hstep2).1.symm
  have hp1 := picoRv32EvalStep_fetch_proj cid q1 shared env true hcs1
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp1 with ⟨_, _, _, _, _, hcs2p, hls2p, hlb2p, _, _, _, _, _, hdec2p, hmem2p⟩
  have hcs2 : q2.core.exec.cpu_state = cpuStateFetch := by
    rw [hq2Eq, hcs2p]
    dsimp only [fsmFetchEval]
    rw [hdt1, hcs1]
    rfl
  have hls2 : q2.core.exec.latched_store = 0#1 := by
    rw [hq2Eq]
    exact hls2p
  have hlb2 : q2.core.exec.latched_branch = 0#1 := by
    rw [hq2Eq, hlb2p]
    dsimp only [fsmFetchEval]
    rw [hdt1]
    rfl
  have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
    rw [hq2Eq, hdec2p]
    dsimp only [stepDecodeEval, memCombEval]
    simp [hm1st, hm1val, hm1ri, hm1pr, hm1rd, hm1wr, hm1sec]
  have hpcHi : tgtRaw.extractLsb' 1 31 = tgtPc.extractLsb' 1 31 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [tgtPc, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and, show 1 + i < 32 by omega]
    simp
  have hwb1_np :
      (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
      tgtPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hls1, hlb1, hrout1, hpcHi]
    rfl
  have hm2 : q2.core.mem.mem_state = 1#2 ∧ q2.core.mem.mem_la_secondword = 0#1 := by
    have hbit1 := bv32_bit1_extract tgtPc
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := q1.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
      , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
      , latched_branch := 1#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q1 shared env true).mem_rdata } = mc
    have hmc : mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_done = 0#1 ∧
        mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      simp [hm1st, hm1val, hm1ri, hm1pr, hm1rd, hm1wr, hm1sec, hm1lmv, hbit1]
    rcases hmc with ⟨_, _, _, _⟩
    rw [hq2Eq, hmem2p, hwb1_np, hlb1, bv1_ofBool_t, hmc_def]
    dsimp only [stepMemIfEval, fsmFetchEval]
    simp [hm1st, hm1ri, hm1pr, hm1rd, hm1wr, hm1sec, hrm1.2.2.2.2.1]
  cases hcb2 with
  | fetchWait hrm2 _ _ _ hnpc2 hfmi2 hnqr2 =>
    have hpcEq : tgtPc &&& ~~~1#32 = tgtPc := bv32_even_mask_eq (bv32_mask_even_lsb0 tgtRaw)
    obtain ⟨q', hrun3, hrdy⟩ := fetchWait_exact_cycles cid q2 { core with pc := tgtPc }
      shared env htrap hpwb hrm2 hcs2 hls2 hlb2 hnpc2 hfmi2 hnqr2
      (by
        dsimp only
        rw [hpcEq]
        exact hnqrTgt)
    have hfw2 : fetchWaitCycles cid shared (tgtPc &&& ~~~1#32) q2.core.mem q2.core.dec =
        2 + if isUnaligned32At cid shared tgtPc then 1 else 0 := by
      rw [hpcEq]
      dsimp only [fetchWaitCycles]
      rw [hdt2, hm2.1, hm2.2]
      cases isUnaligned32At cid shared tgtPc <;> rfl
    rw [hfw2] at hrun3
    refine ⟨q', ?_, hrdy⟩
    have hk : (3 + if isUnaligned32At cid shared tgtPc then 1 else 0) =
        1 + (2 + if isUnaligned32At cid shared tgtPc then 1 else 0) := by omega
    rw [hk, runPicoCore_add]
    change (let p := stepPicoCore cid q1 shared env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep2]
    exact hrun3
  | readyLdRs1 _ hcsL => exact absurd (hcs2.symm.trans hcsL) (by decide)
  | readyJal _ _ hlbJ => exact absurd (hlb2.symm.trans hlbJ) (by decide)
  | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
    cases hwbS with
    | normal hlsS => exact absurd (hls2.symm.trans hlsS) (by decide)
    | jal _ hlbS => exact absurd (hlb2.symm.trans hlbS) (by decide)
    | jalr hlsS => exact absurd (hls2.symm.trans hlsS) (by decide)

/-- From `cpuStateExec` with `latched_branch = 0#1` and `mem_done = 1#1` on sequential prefetch,
finishes conditional branch to `ReadyBoundary` in `2` (not taken) or `4 + u32(tgtPc)` (taken). -/
private theorem exec_branch_done_exact (cid : CoreId) (q0 : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 nextPc w : BitVec 32)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (heven0 : pc32.getLsbD 0 = false) (hevenNext : nextPc.getLsbD 0 = false)
    (hrm0 : RegsAndMulInv q0 core) (hcs0 : q0.core.exec.cpu_state = cpuStateExec)
    (hbr0 : q0.core.exec.latched_branch = 0#1) (hsa0 : q0.core.exec.latched_stalu = 0#1)
    (hpc0 : q0.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hnpc0 : q0.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hall0 : DecAllAgrees q0.core.dec w)
    (hisBr0 : q0.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hpa0 : PrefetchActive cid shared nextPc q0.core.mem)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hnqrTgt : NoQuantaRdAt cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32))
    (hmd1 : (memCombEval
      { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
      }).mem_done = 1#1) :
    let alu0 := (picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    let finalPc := if alu0 != 0#1 then tgtPc else nextPc
    let k := if alu0 != 0#1 then 4 + if isUnaligned32At cid shared tgtPc then 1 else 0 else 2
    ∃ q' : PicoRv32State,
      runPicoCore cid q0 shared env k = (q', shared) ∧
      ReadyBoundary cid q' { core with pc := finalPc } shared := by
  obtain ⟨q1, hstep1, huntaken, htaken⟩ := exec_branch_done_step_one cid q0 core shared env
    pc32 nextPc w heven0 hevenNext hrm0 hcs0 hbr0 hsa0 hpc0 hnpc0 hall0 hisBr0 hnqr0 hpa0
    hnqrNext hmd1
  have hq1Eq : q1 = (picoRv32EvalStep q0 (mkPicoCoreIn cid q0 shared env true)).1 := by
    have ⟨_, _, _, _, _, _, _, hstF, _, _⟩ :=
      nonFetchLdRs1_no_stall cid q0 shared env true (by
        rw [hcs0]
        decide) (by
        rw [hcs0]
        decide)
        hnqr0
    rw [stepPicoCore_eq_eval] at hstep1
    dsimp only at hstep1
    rw [hstF] at hstep1
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
    exact (Prod.mk.inj hstep1).1.symm
  have hp := picoRv32EvalStep_exec_proj cid q0 shared env true hcs0
    hrm0.2.2.2.2.2.1 hrm0.2.2.2.2.2.2.1 hrm0.2.2.2.1
  rcases hp with ⟨_, _, _, _, _, hcs1p, _, _, _, _, _, _, hls1p, _, hlb1p, _, _, hdec1p, _, _⟩
  have hwb_np :
      (wbCombEval { resetn := 1#1, exec := q0.core.exec, dec := q0.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]
    rw [hbr0, hnpc0]
    simp
  rcases QuartzSimp.bv1_cases
      (picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 with htk | htk
  · dsimp only
    rw [htk]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    have hcb1 := huntaken htk
    have hdt1 : q1.core.dec.decoder_trigger = 1#1 := by
      have ⟨_, hri1, _, _⟩ := hpa0.mem_flags
      rw [hq1Eq, hdec1p, hwb_np, hbr0, bv1_ofBool_t]
      dsimp only [stepDecodeEval, fsmExecMemEval, mkPicoCoreIn]
      rw [hisBr0, htk, hri1, hmd1]
      rfl
    have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
      rw [hq1Eq, hcs1p, hwb_np, hbr0, bv1_ofBool_t]
      dsimp only [fsmExecMemEval, mkPicoCoreIn]
      rw [hisBr0, hmd1]
      rfl
    have hls1 : q1.core.exec.latched_store = 0#1 := by
      rw [hq1Eq, hls1p]
      dsimp only [fsmExecMemEval]
      rw [hisBr0, htk]
      rfl
    have hlb1 : q1.core.exec.latched_branch = 0#1 := by
      rw [hq1Eq, hlb1p]
      dsimp only [fsmExecMemEval]
      rw [hisBr0, htk]
      rfl
    cases hcb1 with
    | fetchWait hrm1 _ _ _ hnpc1 hfmi1 hnqr1 =>
      have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
      obtain ⟨q', hrun2, hrdy⟩ := fetchWait_exact_cycles cid q1 { core with pc := nextPc }
        shared env htrap hpwb hrm1 hcs1 hls1 hlb1 hnpc1 hfmi1 hnqr1
        (by
          dsimp only
          rw [hpcEq]
          exact hnqrNext)
      have hfw1 : fetchWaitCycles cid shared (nextPc &&& ~~~1#32) q1.core.mem q1.core.dec = 1 := by
        dsimp only [fetchWaitCycles]
        rw [hdt1]
        rfl
      rw [hfw1] at hrun2
      refine ⟨q', ?_, hrdy⟩
      rw [show (2 : Nat) = 1 + 1 from rfl, runPicoCore_add]
      change (let p := stepPicoCore cid q0 shared env true; runPicoCore cid p.1 p.2 env 1) = _
      rw [hstep1]
      exact hrun2
    | readyLdRs1 _ hcsL => exact absurd (hcs1.symm.trans hcsL) (by decide)
    | readyJal _ _ hlbJ => exact absurd (hlb1.symm.trans hlbJ) (by decide)
    | stalledPureWb _ _ _ _ _ _ _ _ _ hwbS =>
      cases hwbS with
      | normal hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
      | jal _ hlbS => exact absurd (hlb1.symm.trans hlbS) (by decide)
      | jalr hlsS => exact absurd (hls1.symm.trans hlsS) (by decide)
  · dsimp only
    rw [htk]
    simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]
    rcases htaken htk with ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hm1st, hm1val, hm1ri,
      hm1pr, hm1rd, hm1wr, hm1sec, hm1lmv, hdt1, hnqr1⟩
    obtain ⟨q', hrun3, hrdy⟩ := branch_taken_commit_exact cid q1 core shared env
      (pc32 + (picoDecodeAll w).decoded_imm) htrap hpwb hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1
      hm1st hm1val hm1ri hm1pr hm1rd hm1wr hm1sec hm1lmv hdt1 hnqr1 hnqrTgt
    refine ⟨q', ?_, hrdy⟩
    have hk :
        (4 + if isUnaligned32At cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)
        then 1 else 0) =
        1 + (3 + if isUnaligned32At cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)
        then 1 else 0) := by omega
    rw [hk, runPicoCore_add]
    change (let p := stepPicoCore cid q0 shared env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep1]
    exact hrun3

/-- Taken-branch second `exec` cycle (`fetching2`, `latched_branch = 1#1`) → `branch_taken_commit`
→ `ReadyBoundary` in **exact** `4 + u32(tgtPc)` cycles. -/
private theorem exec_branch_fetching2_taken_exact (cid : CoreId) (q2 : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv) (pc32 nextPc w : BitVec 32)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (heven0 : pc32.getLsbD 0 = false) (hevenNext : nextPc.getLsbD 0 = false)
    (hrm2 : RegsAndMulInv q2 core) (hcs2 : q2.core.exec.cpu_state = cpuStateExec)
    (hlb2 : q2.core.exec.latched_branch = 1#1) (hsa2 : q2.core.exec.latched_stalu = 0#1)
    (hpc2 : q2.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hall2 : DecAllAgrees q2.core.dec w)
    (hisBr2 : q2.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hnqr2 : FetchNoQuantaRd q2.core.dec)
    (htk2 : (picoAluEval q2.core.dec q2.core.exec.reg_op1 q2.core.exec.reg_op2).alu_out_0 = 1#1)
    (hpa2 : PrefetchActive cid shared nextPc q2.core.mem)
    (hsec2 : q2.core.mem.mem_la_secondword = 1#1)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hnqrTgt : NoQuantaRdAt cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)) :
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    ∃ q' : PicoRv32State,
      runPicoCore cid q2 shared env (4 + if isUnaligned32At cid shared tgtPc then 1 else 0) =
        (q', shared) ∧
      ReadyBoundary cid q' { core with pc := tgtPc } shared := by
  cases hpa2 with
  | phwPending _ _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsec2) (by decide)
  | fetching1 _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsec2) (by decide)
  | fetching2 h1f h32f hstf hvalf hinsf hprf hrif hrdf hwrf hsecf haddrf hbuff _ =>
    have ⟨_, _, _, hfrd, _, _, _, hstF, hregs3, hshWr⟩ :=
      nonFetchLdRs1_no_stall cid q2 shared env true (by
        rw [hcs2]
        decide) (by
        rw [hcs2]
        decide)
        hnqr2
    have hnowr : ((picoRv32EvalStep q2 (mkPicoCoreIn cid q2 shared env true)).2.mem_valid != 0#1 &&
        !(picoRv32EvalStep q2 (mkPicoCoreIn cid q2 shared env true)).2.mem_instr != 0#1 &&
        (picoRv32EvalStep q2 (mkPicoCoreIn cid q2 shared env true)).2.mem_wstrb != 0#4 && true) =
        false := by
      dsimp only [picoRv32EvalStep]
      simp [hinsf]
    have hstep3 : stepPicoCore cid q2 shared env true =
        ((picoRv32EvalStep q2 (mkPicoCoreIn cid q2 shared env true)).1, shared) := by
      rw [stepPicoCore_eq_eval]
      dsimp only
      rw [hstF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
    have hp3 := picoRv32EvalStep_exec_proj cid q2 shared env true hcs2
      hrm2.2.2.2.2.2.1 hrm2.2.2.2.2.2.2.1 hrm2.2.2.2.1
    rcases hp3 with ⟨hpm3, htr3, hpv3, htc3, hto3, hcs3, _, _, _, _, hrout3, _,
      hls3, hsa3, hlb3, hrd3, _, hdec3, _, hmem3⟩
    have hrd_eq : (mkPicoCoreIn cid q2 shared env true).mem_rdata =
        bioReadWord32 cid shared (nextPc + 2#32) := by
      dsimp only [mkPicoCoreIn]
      rw [haddrf, bioReadWord32_of_extract]
    have hlw : ((bioReadWord32 cid shared (nextPc + 2#32)).extractLsb' 0 16 ++
        bioFetchHalf cid shared nextPc : BitVec 32) = picoLatchedWord cid shared nextPc := by
      dsimp only [picoLatchedWord, bioFetchWord32]
      have hne : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 != 3#2) = false := by simp [h32f]
      simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [bioReadHalf_add2_of_unaligned hevenNext h1f]
      rfl
    generalize hmc_def : memCombEval
      { resetn := 1#1, mem := q2.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q2.core.exec, dec := q2.core.dec }).next_pc_hi
      , reg_op1 := q2.core.exec.reg_op1, reg_op2 := q2.core.exec.reg_op2
      , latched_branch := q2.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid q2 shared env true).mem_rdata } = mc3
    have hmc3 : mc3.clear_prefetched_high_word = 1#1 ∧ mc3.mem_la_firstword = 0#1 ∧
        mc3.mem_la_use_prefetched_high_word = 0#1 ∧ mc3.mem_xfer = 1#1 ∧ mc3.mem_done = 1#1 ∧
        mc3.mem_la_read = 0#1 ∧ mc3.mem_la_write = 0#1 ∧
        mc3.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
      rw [← hmc_def]
      dsimp only [memCombEval]
      simp [hlb2, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf, hbuff, hrd_eq, hlw,
        bv2_eq_13, bv2_ne_10]
    rcases hmc3 with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    let q3 := (picoRv32EvalStep q2 (mkPicoCoreIn cid q2 shared env true)).1
    have hrm3 : RegsAndMulInv q3 core :=
      ⟨(by
          rw [hregs3]
          exact hrm2.1), (by
          rw [hregs3]
          exact hrm2.2.1),
        (by
            rw [hregs3]
            exact hrm2.2.2.1), hpm3, htr3, hpv3, htc3, hto3⟩
    have hcs3Eq : q3.core.exec.cpu_state = cpuStateFetch := by
      rw [hcs3, hmc_def]
      dsimp only [fsmExecMemEval]
      rw [hisBr2, hc4]
      rfl
    have hls3Eq : q3.core.exec.latched_store = 1#1 := by
      rw [hls3]
      dsimp only [fsmExecMemEval]
      rw [hisBr2, htk2]
      rfl
    have hlb3Eq : q3.core.exec.latched_branch = 1#1 := by
      rw [hlb3]
      dsimp only [fsmExecMemEval]
      rw [hisBr2, htk2]
      rfl
    have hsa3Eq : q3.core.exec.latched_stalu = 0#1 := by
      rw [hsa3]
      dsimp only [fsmExecMemEval]
      rw [hisBr2, hsa2]
      rfl
    have hrd3Eq : q3.core.exec.latched_rd = 0#5 := by
      rw [hrd3]
      dsimp only [fsmExecMemEval]
      rw [hisBr2]
      rfl
    have hrout3Eq : q3.core.exec.reg_out = pc32 + (picoDecodeAll w).decoded_imm := by
      rw [hrout3]
      dsimp only [fsmExecMemEval]
      rw [hpc2, bv32_even_hi_lo heven0, hall2.2.2.2.1]
    have hdt3Eq : q3.core.dec.decoder_trigger = 0#1 := by
      dsimp only [q3]
      rw [hdec3]
      dsimp only [stepDecodeEval, fsmExecMemEval]
      rw [hisBr2, htk2]
      rfl
    have hnqr3 : FetchNoQuantaRd q3.core.dec := by
      dsimp only [q3]
      rw [hdec3, hmc_def]
      apply dec_raddr_ne_20_of_stage1 _ hnqrNext.1 hnqrNext.2
      rw [← hc7]
      exact stepDecodeEval_stage1_agrees _ rfl (by
        dsimp only
        rw [hrif, hc4]
        rfl)
    have hmem3Props : q3.core.mem.mem_state = 0#2 ∧ q3.core.mem.mem_valid = 0#1 ∧
        q3.core.mem.mem_do_rinst = 1#1 ∧ q3.core.mem.mem_do_prefetch = 0#1 ∧
        q3.core.mem.mem_do_rdata = 0#1 ∧ q3.core.mem.mem_do_wdata = 0#1 ∧
        q3.core.mem.mem_la_secondword = 0#1 ∧ q3.core.mem.last_mem_valid = 0#1 := by
      dsimp only [q3]
      rw [hmem3, hmc_def, hrm2.2.2.2.2.1]
      dsimp only [stepMemIfEval, fsmExecMemEval]
      simp [hc3, hc4, hc5, hstf, hvalf, hrif, hisBr2, htk2]
    rcases hmem3Props with ⟨hm3st, hm3val, hm3ri, hm3pr, hm3rd, hm3wr, hm3sec, hm3lmv⟩
    obtain ⟨q', hrun4, hrdy⟩ := branch_taken_commit_exact cid q3 core shared env
      (pc32 + (picoDecodeAll w).decoded_imm) htrap hpwb hrm3 hcs3Eq hls3Eq hlb3Eq hsa3Eq hrd3Eq
      hrout3Eq hm3st hm3val hm3ri hm3pr hm3rd hm3wr hm3sec hm3lmv hdt3Eq hnqr3 hnqrTgt
    refine ⟨q', ?_, hrdy⟩
    have hk :
        (4 + if isUnaligned32At cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)
        then 1 else 0) =
        1 + (3 + if isUnaligned32At cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)
        then 1 else 0) := by omega
    rw [hk, runPicoCore_add]
    change (let p := stepPicoCore cid q2 shared env true; runPicoCore cid p.1 p.2 env _) = _
    rw [hstep3]
    exact hrun4

/-- Exact `runPicoCore` cycle count for ALL conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`,
`BLTU`, `BGEU`, `C.BEQZ`, `C.BNEZ`) from `CleanBoundary.readyLdRs1` (for non-degenerate branches
whose target differs from sequential fallthrough):
- Not taken: `3 + u32(nextPc)`.
- Taken: `5 + u32(nextPc) + u32(tgtPc)`. -/
theorem branch_exact_cycles (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {k : PicoBranchKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core) (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hsa : q.core.exec.latched_stalu = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi =
      ((core.pc &&& ~~~1#32) +
        (if q.core.dec.compressed_instr != 0#1 then 2#32 else 4#32)).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1) (hmrd : q.core.mem.mem_do_rdata = 0#1)
    (hmwr : q.core.mem.mem_do_wdata = 0#1) (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hlmv : q.core.mem.last_mem_valid = 0#1) (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hnqrTgt : NoQuantaRdAt cid shared
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (hcrb : checkReadBlock core shared env d = none)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1 =
      rs1.toBitVec5)
    (hrs2 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs2 =
      rs2.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm =
      imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      0#1)
    (hlui0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal =
      0#1)
    (hld0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu =
      0#1)
    (himm0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi
        =
      0#1)
    (hsh0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai =
      0#1)
    (hst0 :
      (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw = 0#1)
    (hbr1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hfl : PicoBranchFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k)
    (hNoDegBr : (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32) ≠
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size)) :
    let (core', shared', _) := stepCore cid core shared env
    let nextPc := (core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size
    let taken := core'.pc != nextPc
    let uNext := if isUnaligned32At cid shared nextPc then 1 else 0
    let uTgt := if isUnaligned32At cid shared core'.pc then 1 else 0
    let cyc := if taken then 5 + uNext + uTgt else 3 + uNext
    ∃ q' : PicoRv32State,
      runPicoCore cid q shared env cyc = (q', shared') ∧
      ReadyBoundary cid q' core' shared' := by
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]
    exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have hevenNext : nextPc.getLsbD 0 = false := bv32_add_sz_even heven0 hbd
  have hnpcMask := bv32_even_mask_eq hevenNext
  have hp := picoDecode_ports_eq w hbd
  have hr1Eq : d.raddr1 = rs1 := by rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have hr2Eq : d.raddr2 = rs2 := by rw [← hp.2.2.2.1, hrs2, reg_ofBitVec5_toBitVec5]
  have hrdNone : d.rd = none := by
    rw [← hp.2.2.2.2.2.2.1]
    dsimp only [picoEffectiveRd]
    rw [hbr1]
    rfl
  have hmeqN : InstrMemEqAt cid shared sh1 nextPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      nextPc
  let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
  have hmeqT : InstrMemEqAt cid shared sh1 tgtPc :=
    instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
      tgtPc
  have hnqrNext1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeqN]
    exact hnqrNext
  have hnqrTgt1 : NoQuantaRdAt cid sh1 tgtPc := by
    dsimp only [NoQuantaRdAt] at hnqrTgt ⊢
    rw [picoLatchedWord_eq_of_mem hmeqT]
    dsimp only [tgtPc, w, pc32]
    rw [himm]
    exact hnqrTgt
  obtain ⟨q1, hstep1, hrm1, hcs1, hbr1', hsa1, hpc1, hnpc1, _, hop1, hop2, hall1, hdt1, hnqr1,
      hpa1, _⟩ :=
    ldRs1_step_to_exec_prefetch cid q core shared env hrm hcs hst hbr hpc hnpc hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb
      htrap0 hjalr0 hld0 hst0
  have hsec1 : q1.core.mem.mem_la_secondword = 0#1 :=
    ldRs1_exec_prefetch_sec0 cid q q1 core shared env hrm hcs hbr hnpc hnoj hs2 hmst hmval hpr
      hri hmrd hmwr hsec hlmv hphw hdec href hcrb htrap0 hjalr0 hld0 hst0 hstep1
  have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2]
    exact hbr1
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1, hlui0, hr1Eq]
    rfl
  have hop2Eq : q1.core.exec.reg_op2 = evalRegs.get rs2 := by
    rw [hop2, hlui0, himm0, hsh0, hr2Eq]
    rfl
  have halu1 : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
      (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 := by
    rw [picoAluEval_of_decAll hall1, hop1Eq, hop2Eq]
  let alu0 := (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0
  let finalPc := if alu0 != 0#1 then tgtPc else nextPc
  have hdpNow : execBioDatapath cid sh1 evalRegs pc32 d = some (finalPc, none, sh1) := by
    dsimp only [execBioDatapath, finalPc, tgtPc, alu0, w, pc32, nextPc]
    rw [hrdNone, datapath_branch cid sh1 evalRegs pc32 d.size hop himm hfl, hnpcMask]
  have hstepCoreEq :
      stepCore cid core shared env = ({ core with pc := finalPc }, sh1, .stepped) := by
    dsimp only [stepCore]
    rw [htrap, hpwb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]
    dsimp only
    rw [hcrb]
    dsimp only
    rw [hdpNow, hrdNone]
  have hmd1 := prefetch_memDone_iff_not_u32 cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
    q1.core.exec.reg_op2 hpa1 hsec1
  have hrunFromExec :
      ∃ q' : PicoRv32State,
        runPicoCore cid q1 sh1 env
          ((if isUnaligned32At cid shared nextPc then 1 else 0) +
           (if alu0 != 0#1 then 4 + if isUnaligned32At cid shared tgtPc then 1 else 0 else 2)) =
          (q', sh1) ∧
        ReadyBoundary cid q' { core with pc := finalPc } sh1 := by
    cases hu : isUnaligned32At cid shared nextPc with
    | false =>
      rw [isUnaligned32At_of_mem hmeqN.1, hu] at hmd1
      obtain ⟨q', hrun, hrdy⟩ := exec_branch_done_exact cid q1 core sh1 env pc32 nextPc w
        htrap hpwb heven0 hevenNext hrm1 hcs1 hbr1' (hsa1.trans hsa) hpc1 hnpc1 hall1 hisBr1
        hnqr1 hpa1 hnqrNext1 hnqrTgt1 hmd1
      rw [halu1] at hrun hrdy
      rw [isUnaligned32At_of_mem hmeqT.1] at hrun
      refine ⟨q', ?_, hrdy⟩
      simpa [alu0, tgtPc] using hrun
    | true =>
      rw [isUnaligned32At_of_mem hmeqN.1, hu] at hmd1
      have ⟨_, _, _, hfrd2, _, _, _, hst2, hregs2, hshWr2⟩ :=
        nonFetchLdRs1_no_stall cid q1 sh1 env true (by
          rw [hcs1]
          decide) (by
          rw [hcs1]
          decide)
          hnqr1
      have hnowr2 := hpa1.no_bus_write (q := q1) (inp := mkPicoCoreIn cid q1 sh1 env true) true
      have hstep2 : stepPicoCore cid q1 sh1 env true =
          ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
        rw [stepPicoCore_eq_eval]
        dsimp only
        rw [hst2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr2, hfrd2, popMaskedFifos_zero,
          hshWr2]
      have hp2 := picoRv32EvalStep_exec_proj cid q1 sh1 env true hcs1
        hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
      rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hpc2, hnpc2, hop1_2, hop2_2,
        _, _, _, hsa2, hlb2, _, _, hdec2, _, hmem2⟩
      have hwb1_np :
          (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi =
            nextPc.extractLsb' 1 31 := by
        dsimp only [wbCombEval, nextPc, pc32]
        rw [hbr1', hnpc1]
        simp
      have ⟨hpr1', hri1', hrd1', hwr1'⟩ := hpa1.mem_flags
      let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1
      have hrm2 : RegsAndMulInv q2 core :=
        ⟨(by
            rw [hregs2]
            exact hrm1.1), (by
            rw [hregs2]
            exact hrm1.2.1),
          (by
              rw [hregs2]
              exact hrm1.2.2.1), hpm2, htr2, hpv2, htc2, hto2⟩
      have hcs2Eq : q2.core.exec.cpu_state = cpuStateExec := by
        rw [hcs2, hwb1_np, hbr1', bv1_ofBool_t]
        dsimp only [fsmExecMemEval, mkPicoCoreIn]
        rw [hisBr1, hmd1, hcs1]
        rfl
      have hsa2Eq : q2.core.exec.latched_stalu = 0#1 := by
        rw [hsa2]
        dsimp only [fsmExecMemEval]
        rw [hisBr1]
        exact hsa1.trans hsa
      have hall2 : DecAllAgrees q2.core.dec w := by
        dsimp only [q2]
        rw [hdec2, hwb1_np, hbr1', bv1_ofBool_t]
        exact (stepDecodeEval_idle_preserves_all rfl rfl rfl
          (by
            dsimp only [mkPicoCoreIn]
            rw [hmd1]
            simp) (Or.inl hdt1) hall1).1
      have hisBr2 : q2.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
        rw [hall2.2.2.2.2.2.2.2.2.2.2]
        exact hbr1
      have hnqr2 : FetchNoQuantaRd q2.core.dec :=
        fetchNoQuantaRd_of_stage2 hall2.toStage2 hdec href
      have hps := mem_prefetch_step cid sh1 nextPc q1.core.mem q1.core.exec.reg_op1
        q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa1
      dsimp only at hps
      cases hps with
      | done hdone1 => exact absurd (hdone1.symm.trans hmd1) (by decide)
      | needSecond _ _ hpa2Fn =>
        have hm2Eq : q2.core.mem = stepMemIfEval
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
          dsimp only [q2]
          rw [hmem2, hwb1_np, hbr1', bv1_ofBool_t, hrm1.2.2.2.2.1]
          dsimp only [mkPicoCoreIn]
          have hdone0 :
              (memCombEval
                { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                    bioReadWord32 cid sh1 ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
              ).mem_done = 0#1 := hmd1
          simp only [hdone0, hpr1', hri1', hrd1', hwr1', QuartzSimp.bv1_zero_ne_zero,
            Bool.false_eq_true, ↓reduceIte, ite_self]
        have ⟨hpa2, hsec2⟩ := hpa2Fn rfl rfl rfl rfl
        rw [← hm2Eq] at hpa2 hsec2
        have halu2 :
            (picoAluEval q2.core.dec q2.core.exec.reg_op1 q2.core.exec.reg_op2).alu_out_0 =
              alu0 := by
          rw [picoAluEval_of_decAll hall2, hop1_2, hop2_2, hop1Eq, hop2Eq]
        rcases QuartzSimp.bv1_cases alu0 with htk0 | htk1
        · have hlb2Eq : q2.core.exec.latched_branch = 0#1 := by
            rw [hlb2]
            dsimp only [fsmExecMemEval]
            rw [hisBr1, halu1]
            simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]
            exact htk0
          have hmd2 : (memCombEval
              { resetn := 1#1, mem := q2.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
              , reg_op1 := q2.core.exec.reg_op1, reg_op2 := q2.core.exec.reg_op2
              , latched_branch := 0#1, mem_ready := 1#1
              , mem_rdata :=
                  bioReadWord32 cid sh1 ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
              }).mem_done = 1#1 := by
            cases hpa2 with
            | phwPending _ _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsec2) (by decide)
            | fetching1 _ _ _ _ _ _ _ hsec0 => exact absurd (hsec0.symm.trans hsec2) (by decide)
            | fetching2 _ _ hstf hvalf _ hprf hrif hrdf hwrf hsecf _ _ hclf =>
              dsimp only [memCombEval]
              rcases hclf with hc0 | hc0 <;> simp [hc0, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf]
          obtain ⟨q', hrun3, hrdy⟩ := exec_branch_done_exact cid q2 core sh1 env pc32 nextPc w
            htrap hpwb heven0 hevenNext hrm2 hcs2Eq hlb2Eq hsa2Eq (hpc2.trans hpc1)
            (hnpc2.trans hnpc1) hall2 hisBr2 hnqr2 hpa2 hnqrNext1 hnqrTgt1 hmd2
          rw [halu2, htk0] at hrun3 hrdy
          refine ⟨q', ?_, ?_⟩
          · rw [show (if true = true then 1 else 0) = 1 from rfl, htk0, runPicoCore_add]
            change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env _) = _
            rw [hstep2]
            exact hrun3
          · dsimp only [finalPc]
            rw [htk0]
            exact hrdy
        · have hlb2Eq : q2.core.exec.latched_branch = 1#1 := by
            rw [hlb2]
            dsimp only [fsmExecMemEval]
            rw [hisBr1, halu1]
            simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte]
            exact htk1
          obtain ⟨q', hrun3, hrdy⟩ := exec_branch_fetching2_taken_exact cid q2 core sh1 env pc32
            nextPc w htrap hpwb heven0 hevenNext hrm2 hcs2Eq hlb2Eq hsa2Eq (hpc2.trans hpc1)
            hall2 hisBr2 hnqr2 (halu2.trans htk1) hpa2 hsec2 hnqrNext1 hnqrTgt1
          rw [isUnaligned32At_of_mem hmeqT.1] at hrun3
          refine ⟨q', ?_, ?_⟩
          · rw [show (if true = true then 1 else 0) = 1 from rfl, htk1, runPicoCore_add]
            change (let p := stepPicoCore cid q1 sh1 env true; runPicoCore cid p.1 p.2 env _) = _
            rw [hstep2]
            exact hrun3
          · dsimp only [finalPc]
            rw [htk1]
            exact hrdy
  rcases hrunFromExec with ⟨q', hrunE, hrdy⟩
  dsimp only
  rw [hstepCoreEq]
  dsimp only
  have htkEq : (finalPc != nextPc) = (alu0 != 0#1) := by
    dsimp only [finalPc]
    cases ha : (alu0 != 0#1) with
    | false => simp
    | true =>
      simp only [↓reduceIte, bne_iff_ne]
      dsimp only [tgtPc, nextPc, w, pc32]
      rw [himm]
      exact hNoDegBr
  have hcycEq :
      (if (finalPc != nextPc) = true then
          5 + (if isUnaligned32At cid shared nextPc then 1 else 0) +
              (if isUnaligned32At cid shared finalPc then 1 else 0)
       else 3 + if isUnaligned32At cid shared nextPc then 1 else 0) =
      1 + ((if isUnaligned32At cid shared nextPc then 1 else 0) +
           (if (alu0 != 0#1) = true then 4 + if isUnaligned32At cid shared tgtPc then 1 else 0
            else 2)) := by
    rw [htkEq]
    cases ha : (alu0 != 0#1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have hfp : finalPc = tgtPc := by
        dsimp only [finalPc]
        rw [ha]
        rfl
      rw [hfp]
      simp only [↓reduceIte]
      omega
  refine ⟨q', ?_, hrdy⟩
  rw [hcycEq, runPicoCore_add]
  change (let p := stepPicoCore cid q shared env true; runPicoCore cid p.1 p.2 env _) = _
  rw [hstep1]
  exact hrunE

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
