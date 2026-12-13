/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.BranchJumpRefines

/-!
# M3 Shard 2b: Stream Conditional Branch Refinement with Arbitrary Bus Wait States
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.BranchStreamRefines`)

Extends `BranchJumpRefines` to arbitrary per-cycle environments `envs : Nat → BioCoreEnv` and
arbitrary `BusLive` ready streams `readys : Nat → Bool` (`mem_ready = false` wait states on
instruction-prefetch and taken-branch drain cycles):

- `exec_branch_untaken_wait_stutter`: pure wait-stutter invariant for untaken branches in
  `cpuStateExec` (`PrefetchActive.fetching1`/`fetching2`).
- `TakenExecInv` + 4-state taken-branch drain (`M2`, `M0`, `M1_aligned`, `M1_eff0`): exact silicon
  model of `picorv32.v:413-448, 1268, 1898-1909` when `latched_branch` becomes `1` during a
  `mem_ready = 0` wait cycle in `cpuStateExec`.
- `branch_refines_stepCore_stream`: full stream refinement for all 6 RV32I + RV32C conditional
  branches (`BEQ..BGEU`, `C.BEQZ`, `C.BNEZ`).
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

/-- No E2 ungated `quanta_rd` (`raddr1/raddr2 = x20`) in raw 32-bit word `m`. -/
@[expose] def NoQuantaRdWord (m : BitVec 32) : Prop :=
  let dec := picoDecodeAll m
  dec.decoded_rs1 ≠ 20#5 ∧ dec.decoded_rs2 ≠ 20#5

private theorem branch_taken_commit_any_mr (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool) (tgtRaw : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hls : q.core.exec.latched_store = 1#1)
    (hlb : q.core.exec.latched_branch = 1#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hrd : q.core.exec.latched_rd = 0#5)
    (hrout : q.core.exec.reg_out = tgtRaw)
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hri : q.core.mem.mem_do_rinst = 1#1) (hpr : q.core.mem.mem_do_prefetch = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec) :
    let tgtPc := tgtRaw &&& ~~~1#32
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env mr = (q', shared) ∧
      CleanBoundary cid q' { core with pc := tgtPc } shared := by
  rw [stepPicoCore_memReady_irrel cid q shared env mr hmval]
  exact branch_taken_commit cid q core shared env tgtRaw hrm hcs hls hlb hsa hrd hrout hmst hmval
    hri hpr hmrd hmwr hsec hlmv hdt hnqr

/-- Common `cpuStateExec` invariant while a taken branch (`latched_branch = 1, latched_store = 1`)
waits for an in-flight instruction fetch (`mem_do_rinst = 1`) to complete before
`branch_taken_commit`. -/
private def TakenExecInv (core : BioCoreState) (q : PicoRv32State) (pc32 w : BitVec 32) : Prop :=
  RegsAndMulInv q core ∧
  q.core.exec.cpu_state = cpuStateExec ∧
  q.core.exec.latched_store = 1#1 ∧
  q.core.exec.latched_branch = 1#1 ∧
  q.core.exec.latched_stalu = 0#1 ∧
  q.core.exec.latched_rd = 0#5 ∧
  q.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
  q.core.exec.reg_out = pc32 + (picoDecodeAll w).decoded_imm ∧
  DecAllAgrees q.core.dec w ∧
  q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
  q.core.dec.decoder_trigger = 0#1 ∧
  FetchNoQuantaRd q.core.dec ∧
  (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0 = 1#1 ∧
  q.core.mem.mem_do_rinst = 1#1 ∧
  q.core.mem.mem_do_rdata = 0#1 ∧
  q.core.mem.mem_do_wdata = 0#1

private theorem tgtRaw_extract_hi (tgtRaw : BitVec 32) :
    tgtRaw.extractLsb' 1 31 = (tgtRaw &&& ~~~1#32).extractLsb' 1 31 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  have hlt : 1 + i < 32 := by omega
  simp [hlt]

private theorem stepMemIfEval_exec_wait_untaken_f1 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
    (hrd0 : m.mem_do_rdata = 0#1) (hsec : m.mem_la_secondword = 0#1)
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

private theorem stepMemIfEval_exec_wait_untaken_f2 (cid : CoreId) (shared : BioSharedState)
    (nextPc rdata : BitVec 32) (m : PicoMemState) (mcV : MemCombOut)
    (h1 : nextPc.getLsbD 1 = true)
    (h32 : (bioFetchHalf cid shared nextPc).extractLsb' 0 2 = 3#2)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hpr : m.mem_do_prefetch = 1#1) (hri : m.mem_do_rinst = 1#1)
    (hrd0 : m.mem_do_rdata = 0#1) (hsec : m.mem_la_secondword = 1#1)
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

/-- One `memReady = false` wait cycle for an untaken branch in `cpuStateExec` (`fetching1` or
`fetching2`): pure stutter preserving `PrefetchActive`, `mem_valid = 1`, and all exec/dec fields.
-/
private theorem exec_branch_untaken_wait_stutter (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    (pc32 nextPc w : BitVec 32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hpc : q.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hall : DecAllAgrees q.core.dec w)
    (hisBr : q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (htk0 : (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0 = 0#1)
    (hpa : PrefetchActive cid shared nextPc q.core.mem)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env false = (q', shared) ∧
      RegsAndMulInv q' core ∧
      q'.core.exec.cpu_state = cpuStateExec ∧
      q'.core.exec.latched_branch = 0#1 ∧
      q'.core.exec.latched_stalu = 0#1 ∧
      q'.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
      q'.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
      q'.core.exec.reg_op1 = q.core.exec.reg_op1 ∧
      q'.core.exec.reg_op2 = q.core.exec.reg_op2 ∧
      DecAllAgrees q'.core.dec w ∧
      q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
      q'.core.dec.decoder_trigger = 0#1 ∧
      FetchNoQuantaRd q'.core.dec ∧
      (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 = 0#1 ∧
      PrefetchActive cid shared nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q shared env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared env false hcs hrm.2.2.2.2.2.1
    hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', hnpc', hop1', hop2', _, _, _, hsa',
    hlb', _, _, hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := BitVec.ofBool false
    , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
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
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hbr]; exact hc4
  have hcsEq : q'.core.exec.cpu_state = cpuStateExec := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone', hcs]; rfl
  have hlbEq : q'.core.exec.latched_branch = 0#1 := by
    rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk0]; rfl
  have hsaEq : q'.core.exec.latched_stalu = 0#1 := by
    rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
  have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa.mem_flags
  have hall' : DecAllAgrees q'.core.dec w := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone']; simp [hri1]) (Or.inl hdt)
      hall.toStage2).1
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hmcDone']; simp [hisBr, htk0, hri1]
  have hisBr' : q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall'.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
  have hnqr' : FetchNoQuantaRd q'.core.dec :=
    ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have htk0' : (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 =
      0#1 := by
    rw [picoAluEval_of_decAll hall', hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk0
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata
      , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hbr]
    change stepMemIfEval _ = stepMemIfEval _
    have hset0 : ∀ inp : StepFsmIn, inp.alu_out_0 = 0#1 → (fsmExecMemEval inp).e_set_rinst = 0#1 :=
      fun inp h => by dsimp only [fsmExecMemEval]; rw [h]; simp
    rw [hset0 _ htk0, show (memCombEval _).mem_done = 0#1 from hc4]
    simp [hpr1, hri1, hrd0, hwr0, mc]
  have hpa' : PrefetchActive cid shared nextPc q'.core.mem ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword := by
    rw [hmemEq]
    cases hpa with
    | phwPending _ _ hmval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hmval.symm.trans hbus.1) (by decide)
    | fetching1 hmst hmval hins hpr hri hrd0 _ hsec hfw haddr _ hnophw =>
      exact stepMemIfEval_exec_wait_untaken_f1 cid shared nextPc _ q.core.mem mc hmst hmval hins
        hpr hri hrd0 hsec hfw haddr hnophw hc0 (hc1 hsec) hc3 hc5 hc6
    | fetching2 h1 h32 hmst hmval hins hpr hri hrd0 _ hsec haddr hbuf _ =>
      exact stepMemIfEval_exec_wait_untaken_f2 cid shared nextPc _ q.core.mem mc h1 h32 hmst hmval
        hins hpr hri hrd0 hsec haddr hbuf hc0 hc3 hc5 hc6
  exact ⟨q', hstep, ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
    by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩, hcsEq, hlbEq, hsaEq,
    hpc'.trans hpc, hnpc'.trans hnpc, hop1', hop2', hall', hisBr', hdt', hnqr', htk0', hpa'.1,
    hpa'.2.1, hpa'.2.2.1, hpa'.2.2.2⟩

/-- Extracted `stepMemIfEval` helper for taken-branch wait stutter (`mem_ready = 0`). -/
private theorem stepMemIfEval_taken_wait (tgtPc rdata : BitVec 32) (m : PicoMemState)
    (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1) (hins : m.mem_instr = 1#1)
    (hc1 : mcV.mem_la_firstword = BitVec.ofBool (tgtPc.getLsbD 1 && !(m.mem_la_secondword != 0#1)))
    (hc3 : mcV.mem_xfer = 0#1) (hc5 : mcV.mem_la_read = 0#1) (hc6 : mcV.mem_la_write = 0#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := rdata, mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := m.mem_do_prefetch, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    m'.mem_do_rinst = 1#1 ∧ m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
    m'.mem_addr_hi = m.mem_addr_hi ∧ m'.mem_16bit_buffer = m.mem_16bit_buffer ∧
    m'.mem_la_secondword = m.mem_la_secondword ∧ m'.last_mem_valid = 1#1 ∧
    m'.mem_la_firstword_reg =
      (if m.last_mem_valid != 0#1 then m.mem_la_firstword_reg
       else BitVec.ofBool (tgtPc.getLsbD 1 && !(m.mem_la_secondword != 0#1))) := by
  dsimp only [stepMemIfEval]
  rw [hc1, hc3, hc5, hc6]
  simp only [hmst, hmval, hins, bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11,
    QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false,
    Bool.and_true, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  cases (m.last_mem_valid != 0#1) <;> simp

/-- Extracted `stepMemIfEval` helper for taken-branch `s1` completion (`mDone = 1, laRead = 0`). -/
private theorem stepMemIfEval_taken_s1_done (rdata : BitVec 32) (m : PicoMemState)
    (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1)
    (hri : m.mem_do_rinst = 1#1) (hmrd : m.mem_do_rdata = 0#1)
    (hc3 : mcV.mem_xfer = 1#1) (hlr0 : mcV.mem_la_read = 0#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_rinst = 1#1 ∧ m'.mem_do_prefetch = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 := by
  dsimp only [stepMemIfEval]
  rw [hc3, hlr0]
  simp [hmst, hmval, hri, hmrd, bv2_eq_10]

/-- Extracted `stepMemIfEval` helper for taken-branch `s1 → M2` (`mDone = 0, laRead = 1`). -/
private theorem stepMemIfEval_taken_s1_m2 (rdata : BitVec 32) (m : PicoMemState)
    (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hins : m.mem_instr = 1#1)
    (hc2 : mcV.mem_la_use_prefetched_high_word = 0#1)
    (hc3 : mcV.mem_xfer = 1#1) (hc6 : mcV.mem_la_write = 0#1) (hlr1 : mcV.mem_la_read = 1#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := m.mem_do_prefetch, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    m'.mem_do_rinst = 1#1 ∧ m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_state = 1#2 ∧ m'.mem_valid = 1#1 ∧ m'.mem_instr = 1#1 ∧
    m'.mem_la_secondword = 1#1 ∧
    m'.mem_addr_hi = mcV.mem_la_addr.extractLsb' 2 30 ∧
    m'.mem_16bit_buffer = rdata.extractLsb' 16 16 := by
  dsimp only [stepMemIfEval]
  rw [hc2, hc3, hc6, hlr1]
  simp [hmst, hins, bv2_eq_10]

/-- Extracted `stepMemIfEval` helper for taken-branch `s1 → M0` (`mDone = 0, laRead = 0`). -/
private theorem stepMemIfEval_taken_s1_m0 (rdata : BitVec 32) (m : PicoMemState)
    (mcV : MemCombOut)
    (hmst : m.mem_state = 1#2) (hmval : m.mem_valid = 1#1)
    (hri : m.mem_do_rinst = 1#1) (hmrd : m.mem_do_rdata = 0#1)
    (hc3 : mcV.mem_xfer = 1#1) (hlr0 : mcV.mem_la_read = 0#1) :
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mcV, next_mem_wordsize := m.mem_wordsize
      , next_mem_do_prefetch := m.mem_do_prefetch, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    m'.mem_do_rinst = 1#1 ∧ m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 := by
  dsimp only [stepMemIfEval]
  rw [hc3, hlr0]
  simp [hmst, hmval, hri, hmrd, bv2_eq_10]

/-- One `memReady = false` wait cycle under `TakenExecInv` (`mem_state = 1, mem_valid = 1,
mem_instr = 1`). -/
private theorem exec_branch_taken_wait_stutter (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    (pc32 w : BitVec 32) (heven0 : pc32.getLsbD 0 = false)
    (htkInv : TakenExecInv core q pc32 w)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1) :
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env false = (q', shared) ∧
      TakenExecInv core q' pc32 w ∧
      q'.core.mem.mem_state = 1#2 ∧ q'.core.mem.mem_valid = 1#1 ∧
      q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_addr_hi = q.core.mem.mem_addr_hi ∧
      q'.core.mem.mem_16bit_buffer = q.core.mem.mem_16bit_buffer ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword ∧
      q'.core.mem.last_mem_valid = 1#1 ∧
      q'.core.mem.mem_la_firstword_reg =
        (if q.core.mem.last_mem_valid != 0#1 then q.core.mem.mem_la_firstword_reg
         else BitVec.ofBool (tgtPc.getLsbD 1 && !(q.core.mem.mem_la_secondword != 0#1))) := by
  rcases htkInv with ⟨hrm, hcs, hls, hlb, hsa, hrd0, hpc, hrout, hall, hisBr, hdt, hnqr, htk1,
    hri, hmrd, hmwr⟩
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q shared env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared env false hcs hrm.2.2.2.2.2.1
    hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', _, hop1', hop2', hrout', _,
    hls', hsa', hlb', hrd', _, hdec', _, hmem'⟩
  let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
  have htgtHi := tgtRaw_extract_hi (pc32 + (picoDecodeAll w).decoded_imm)
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      tgtPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hls, hlb, hrout, htgtHi]; rfl
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 1#1, mem_ready := BitVec.ofBool false
    , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
  have hmc : mc.clear_prefetched_high_word = 1#1 ∧
      mc.mem_la_firstword =
        BitVec.ofBool (tgtPc.getLsbD 1 && !(q.core.mem.mem_la_secondword != 0#1)) ∧
      mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧ mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    dsimp only [mc, memCombEval]; rw [bv32_bit1_extract_br tgtPc]
    simp [hmst, hmval, hri, hmrd, hmwr, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc3, hc4, hc5, hc6⟩
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hlb]; exact hc4
  have hcsEq : q'.core.exec.cpu_state = cpuStateExec := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone', hcs]; rfl
  have hlsEq : q'.core.exec.latched_store = 1#1 := by
    rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hlbEq : q'.core.exec.latched_branch = 1#1 := by
    rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hsaEq : q'.core.exec.latched_stalu = 0#1 := by
    rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
  have hrdEq : q'.core.exec.latched_rd = 0#5 := by
    rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr]; rfl
  have hroutEq : q'.core.exec.reg_out = pc32 + (picoDecodeAll w).decoded_imm := by
    rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc, bv32_even_hi_lo heven0, hall.2.2.2.1]
  have hall' : DecAllAgrees q'.core.dec w := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone']; simp [hri]) (Or.inl hdt)
      hall.toStage2).1
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
    rw [hisBr, htk1]; rfl
  have hisBr' : q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall'.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
  have hnqr' : FetchNoQuantaRd q'.core.dec :=
    ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have htk1' : (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 =
      1#1 := by
    rw [picoAluEval_of_decAll hall', hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata
      , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := q.core.mem.mem_do_prefetch, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hlb]
    change stepMemIfEval _ = stepMemIfEval _
    have hset1 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
        inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ht => by
      dsimp only [fsmExecMemEval]; rw [hb, ht]; rfl
    rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 0#1 from hc4]
    simp [hmrd, hmwr, mc]
  have hmemFields : q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_rdata = 0#1 ∧
      q'.core.mem.mem_do_wdata = 0#1 ∧ q'.core.mem.mem_state = 1#2 ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_addr_hi = q.core.mem.mem_addr_hi ∧
      q'.core.mem.mem_16bit_buffer = q.core.mem.mem_16bit_buffer ∧
      q'.core.mem.mem_la_secondword = q.core.mem.mem_la_secondword ∧
      q'.core.mem.last_mem_valid = 1#1 ∧
      q'.core.mem.mem_la_firstword_reg =
        (if q.core.mem.last_mem_valid != 0#1 then q.core.mem.mem_la_firstword_reg
         else BitVec.ofBool (tgtPc.getLsbD 1 && !(q.core.mem.mem_la_secondword != 0#1))) := by
    rw [hmemEq]
    exact stepMemIfEval_taken_wait tgtPc _ q.core.mem mc hmst hmval hins hc1 hc3 hc5 hc6
  rcases hmemFields with ⟨hri', hrd', hwr', hms', hv', hi', haddr', hbuf', hsec', hlmv', hfw'⟩
  exact ⟨q', hstep,
    ⟨⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩,
      hcsEq, hlsEq, hlbEq, hsaEq, hrdEq, hpc'.trans hpc, hroutEq, hall', hisBr', hdt', hnqr',
      htk1', hri', hrd', hwr'⟩,
    hms', hv', hi', haddr', hbuf', hsec', hlmv', hfw'⟩

/-- Single `memReady = true` step under `TakenExecInv` with `mem_state = 1, mem_valid = 1,
mem_instr = 1`, with explicit `mDone`/`laRead` dispatch. -/
private theorem exec_branch_taken_s1_ready (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    (pc32 w : BitVec 32) (heven0 : pc32.getLsbD 0 = false)
    (htkInv : TakenExecInv core q pc32 w)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1)
    (hnoBoth :
      let mc := memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi := ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32).extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 1#1, mem_ready := 1#1
        , mem_rdata :=
          bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
      mc.mem_done = 1#1 → mc.mem_la_read = 1#1 → False)
    (hnqrOnDone :
      let mc := memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi := ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32).extractLsb' 1 31
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := 1#1, mem_ready := 1#1
        , mem_rdata :=
          bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
      mc.mem_done = 1#1 → NoQuantaRdWord mc.mem_rdata_latched) :
    let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
    let tgtPc := tgtRaw &&& ~~~1#32
    let mc := memCombEval
      { resetn := 1#1, mem := q.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := 1#1, mem_ready := 1#1
      , mem_rdata :=
        bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env true = (q', shared) ∧
      (mc.mem_done = 1#1 →
        RegsAndMulInv q' core ∧ q'.core.exec.cpu_state = cpuStateFetch ∧
        q'.core.exec.latched_store = 1#1 ∧ q'.core.exec.latched_branch = 1#1 ∧
        q'.core.exec.latched_stalu = 0#1 ∧ q'.core.exec.latched_rd = 0#5 ∧
        q'.core.exec.reg_out = tgtRaw ∧ q'.core.mem.mem_state = 0#2 ∧
        q'.core.mem.mem_valid = 0#1 ∧ q'.core.mem.mem_do_rinst = 1#1 ∧
        q'.core.mem.mem_do_prefetch = 0#1 ∧ q'.core.mem.mem_do_rdata = 0#1 ∧
        q'.core.mem.mem_do_wdata = 0#1 ∧ q'.core.mem.mem_la_secondword = 0#1 ∧
        q'.core.mem.last_mem_valid = 0#1 ∧ q'.core.dec.decoder_trigger = 0#1 ∧
        FetchNoQuantaRd q'.core.dec) ∧
      (mc.mem_done = 0#1 → mc.mem_la_read = 1#1 →
        TakenExecInv core q' pc32 w ∧ q'.core.mem.mem_state = 1#2 ∧
        q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
        q'.core.mem.mem_la_secondword = 1#1 ∧
        q'.core.mem.mem_addr_hi = mc.mem_la_addr.extractLsb' 2 30 ∧
        q'.core.mem.mem_16bit_buffer =
          (bioReadWord32 cid shared
            ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 16 16) ∧
      (mc.mem_done = 0#1 → mc.mem_la_read = 0#1 →
        TakenExecInv core q' pc32 w ∧ q'.core.mem.mem_state = 0#2 ∧
        q'.core.mem.mem_valid = 0#1 ∧ q'.core.mem.mem_la_secondword = 0#1 ∧
        q'.core.mem.last_mem_valid = 0#1) := by
  rcases htkInv with ⟨hrm, hcs, hls, hlb, hsa, hrd0, hpc, hrout, hall, hisBr, hdt, hnqr, htk1,
    hri, hmrd, hmwr⟩
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env true (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).2.mem_wstrb != 0#4 && true) =
      false := by dsimp only [picoRv32EvalStep]; simp [hins]
  have hstep : stepPicoCore cid q shared env true =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared env true hcs hrm.2.2.2.2.2.1
    hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', _, hop1', hop2', hrout', _,
    hls', hsa', hlb', hrd', _, hdec', _, hmem'⟩
  let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
  let tgtPc := tgtRaw &&& ~~~1#32
  have htgtHi := tgtRaw_extract_hi tgtRaw
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      tgtPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hls, hlb, hrout, htgtHi]; rfl
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 1#1, mem_ready := 1#1
    , mem_rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
  have hmcBase : mc.clear_prefetched_high_word = 1#1 ∧ mc.mem_la_use_prefetched_high_word = 0#1 ∧
      mc.mem_xfer = 1#1 ∧ mc.mem_la_write = 0#1 := by
    dsimp only [mc, memCombEval]; simp [hmst, hmval, hmwr]
  rcases hmcBase with ⟨hc0, hc2, hc3, hc6⟩
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hrm' : RegsAndMulInv q' core :=
    ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
     by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩
  have hlsEq : q'.core.exec.latched_store = 1#1 := by
    rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hlbEq : q'.core.exec.latched_branch = 1#1 := by
    rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hsaEq : q'.core.exec.latched_stalu = 0#1 := by
    rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
  have hrdEq : q'.core.exec.latched_rd = 0#5 := by
    rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr]; rfl
  have hroutEq : q'.core.exec.reg_out = tgtRaw := by
    rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc, bv32_even_hi_lo heven0, hall.2.2.2.1]
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hrdata : (mkPicoCoreIn cid q shared env true).mem_rdata =
      bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have hset1 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
      inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ht => by
    dsimp only [fsmExecMemEval]; rw [hb, ht]; rfl
  refine ⟨q', hstep, ?_, ?_, ?_⟩
  · intro hmd1
    have hlr0 : mc.mem_la_read = 0#1 := by
      rcases QuartzSimp.bv1_cases mc.mem_la_read with h | h
      · exact h
      · exact absurd h (hnoBoth hmd1)
    have hmcDone' : (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 1#1 := by
      rw [hwb_np, hlb, bv1_ofBool_t, hrdata]; exact hmd1
    have hcsEq : q'.core.exec.cpu_state = cpuStateFetch := by
      rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone']; rfl
    have hnqr' : FetchNoQuantaRd q'.core.dec := by
      have hnw := hnqrOnDone hmd1
      have hs1 : DecStage1Agrees q'.core.dec mc.mem_rdata_latched := by
        dsimp only [q']; rw [hdec', hwb_np, hlb, bv1_ofBool_t, hrdata]
        exact stepDecodeEval_stage1_agrees _ rfl
          (by dsimp only; rw [hri, show (memCombEval _).mem_done = 1#1 from hmd1]; rfl)
      exact dec_raddr_ne_20_of_stage1 hs1 hnw.1 hnw.2
    have hmemEq : q'.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
        , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hlb, bv1_ofBool_t, hrdata]
      change stepMemIfEval _ = stepMemIfEval _
      rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 1#1 from hmd1]; simp [mc]
    have hmF : q'.core.mem.mem_state = 0#2 ∧ q'.core.mem.mem_valid = 0#1 ∧
        q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_prefetch = 0#1 ∧
        q'.core.mem.mem_do_rdata = 0#1 ∧ q'.core.mem.mem_do_wdata = 0#1 ∧
        q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.last_mem_valid = 0#1 := by
      rw [hmemEq]
      exact stepMemIfEval_taken_s1_done _ q.core.mem mc hmst hmval hri hmrd hc3 hlr0
    exact ⟨hrm', hcsEq, hlsEq, hlbEq, hsaEq, hrdEq, hroutEq, hmF.1, hmF.2.1, hmF.2.2.1,
      hmF.2.2.2.1, hmF.2.2.2.2.1, hmF.2.2.2.2.2.1, hmF.2.2.2.2.2.2.1, hmF.2.2.2.2.2.2.2,
      hdt', hnqr'⟩
  · intro hmd0 hlr1
    have hmcDone' : (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
      rw [hwb_np, hlb, bv1_ofBool_t, hrdata]; exact hmd0
    have hcsEq : q'.core.exec.cpu_state = cpuStateExec := by
      rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone', hcs]; rfl
    have hall' : DecAllAgrees q'.core.dec w := by
      dsimp only [q']; rw [hdec']
      exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone']; simp [hri]) (Or.inl hdt)
        hall.toStage2).1
    have hisBr' : q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
      rw [hall'.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
    have hnqr' : FetchNoQuantaRd q'.core.dec :=
      ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
    have htk1' : (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 =
        1#1 := by
      rw [picoAluEval_of_decAll hall', hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
    have hmemEq : q'.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
        , next_mem_do_prefetch := q.core.mem.mem_do_prefetch, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hlb, bv1_ofBool_t, hrdata]
      change stepMemIfEval _ = stepMemIfEval _
      rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 0#1 from hmd0]; simp [hmrd, hmwr, mc]
    have hmF : q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_rdata = 0#1 ∧
        q'.core.mem.mem_do_wdata = 0#1 ∧ q'.core.mem.mem_state = 1#2 ∧
        q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
        q'.core.mem.mem_la_secondword = 1#1 ∧
        q'.core.mem.mem_addr_hi = mc.mem_la_addr.extractLsb' 2 30 ∧
        q'.core.mem.mem_16bit_buffer =
          (bioReadWord32 cid shared
            ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 16 16 := by
      rw [hmemEq]
      exact stepMemIfEval_taken_s1_m2 _ q.core.mem mc hmst hins hc2 hc3 hc6 hlr1
    exact ⟨⟨hrm', hcsEq, hlsEq, hlbEq, hsaEq, hrdEq, hpc'.trans hpc, hroutEq, hall', hisBr',
      hdt', hnqr', htk1', hmF.1, hmF.2.1, hmF.2.2.1⟩,
      hmF.2.2.2.1, hmF.2.2.2.2.1, hmF.2.2.2.2.2.1, hmF.2.2.2.2.2.2.1, hmF.2.2.2.2.2.2.2.1,
      hmF.2.2.2.2.2.2.2.2⟩
  · intro hmd0 hlr0
    have hmcDone' : (memCombEval
        { resetn := 1#1, mem := q.core.mem
        , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
        , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
        , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
        , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
      rw [hwb_np, hlb, bv1_ofBool_t, hrdata]; exact hmd0
    have hcsEq : q'.core.exec.cpu_state = cpuStateExec := by
      rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone', hcs]; rfl
    have hall' : DecAllAgrees q'.core.dec w := by
      dsimp only [q']; rw [hdec']
      exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone']; simp [hri]) (Or.inl hdt)
        hall.toStage2).1
    have hisBr' : q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
      rw [hall'.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
    have hnqr' : FetchNoQuantaRd q'.core.dec :=
      ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
    have htk1' : (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 =
        1#1 := by
      rw [picoAluEval_of_decAll hall', hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
    have hmemEq : q'.core.mem = stepMemIfEval
        { resetn := 1#1, trap := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
        , next_mem_do_prefetch := q.core.mem.mem_do_prefetch, next_mem_do_rinst := 1#1
        , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
      dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hlb, bv1_ofBool_t, hrdata]
      change stepMemIfEval _ = stepMemIfEval _
      rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 0#1 from hmd0]; simp [hmrd, hmwr, mc]
    have hmF : q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_rdata = 0#1 ∧
        q'.core.mem.mem_do_wdata = 0#1 ∧ q'.core.mem.mem_state = 0#2 ∧
        q'.core.mem.mem_valid = 0#1 ∧ q'.core.mem.mem_la_secondword = 0#1 ∧
        q'.core.mem.last_mem_valid = 0#1 := by
      rw [hmemEq]
      exact stepMemIfEval_taken_s1_m0 _ q.core.mem mc hmst hmval hri hmrd hc3 hlr0
    exact ⟨⟨hrm', hcsEq, hlsEq, hlbEq, hsaEq, hrdEq, hpc'.trans hpc, hroutEq, hall', hisBr',
      hdt', hnqr', htk1', hmF.1, hmF.2.1, hmF.2.2.1⟩,
      hmF.2.2.2.1, hmF.2.2.2.2.1, hmF.2.2.2.2.2.1, hmF.2.2.2.2.2.2⟩

/-- Drain taken-branch state `M2` (`mem_la_secondword = 1`) over arbitrary `(envs, readys)`. -/
private theorem exec_branch_taken_m2_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (pc32 w : BitVec 32) (heven0 : pc32.getLsbD 0 = false)
    (htkInv : TakenExecInv core q pc32 w)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1) (hsec : q.core.mem.mem_la_secondword = 1#1)
    (hnqrOnDone : NoQuantaRdWord
      (((bioReadWord32 cid shared
        ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
        q.core.mem.mem_16bit_buffer).cast (by decide))) :
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    ∃ k ≥ 1, ∃ q' : PicoRv32State,
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      CleanBoundary cid q' { core with pc := tgtPc } shared := by
  let P : PicoRv32State → Prop := fun qx =>
    TakenExecInv core qx pc32 w ∧ qx.core.mem.mem_state = 1#2 ∧ qx.core.mem.mem_valid = 1#1 ∧
    qx.core.mem.mem_instr = 1#1 ∧ qx.core.mem.mem_la_secondword = 1#1 ∧
    qx.core.mem.mem_addr_hi = q.core.mem.mem_addr_hi ∧
    qx.core.mem.mem_16bit_buffer = q.core.mem.mem_16bit_buffer
  obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs readys hlive
    P (fun qx tx hPx _ => by
      rcases hPx with ⟨hi, hms, hmv, hmi, hsc, had, hbf⟩
      obtain ⟨qx', hs, hi', hms', hmv', hmi', had', hbf', hsc', _, _⟩ :=
        exec_branch_taken_wait_stutter cid qx core shared (envs tx) pc32 w heven0 hi hms hmv hmi
      exact ⟨qx', hs, hi', hms', hmv', hmi', hsc'.trans hsc, had'.trans had, hbf'.trans hbf⟩)
    q t0 ⟨htkInv, hmst, hmval, hins, hsec, rfl, rfl⟩
  rcases hPR with ⟨hiR, hmsR, hmvR, hmiR, hscR, hadR, hbfR⟩
  have hmcR :
      let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
      let mc := memCombEval
        { resetn := 1#1, mem := qR.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
        , reg_op1 := qR.core.exec.reg_op1, reg_op2 := qR.core.exec.reg_op2
        , latched_branch := 1#1, mem_ready := 1#1
        , mem_rdata :=
          bioReadWord32 cid shared ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
      mc.mem_done = 1#1 ∧ mc.mem_la_read = 0#1 ∧
      mc.mem_rdata_latched =
        (((bioReadWord32 cid shared
          ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
          qR.core.mem.mem_16bit_buffer).cast (by decide)) := by
    dsimp only [memCombEval]
    simp [hmsR, hmvR, hscR, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      bv2_eq_10, bv2_ne_10]
  dsimp only at hmcR
  obtain ⟨q1, hstep1, hdone1, _, _⟩ := exec_branch_taken_s1_ready cid qR core shared
    (envs (t0 + d)) pc32 w heven0 hiR hmsR hmvR hmiR
    (by dsimp only; intro _ h1; rw [hmcR.2.1] at h1; exact absurd h1 (by decide))
    (by dsimp only; intro _; rw [hmcR.2.2, hadR, hbfR]; exact hnqrOnDone)
  obtain ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hms1, hmv1, hri1, hpr1,
      hmrd1, hmwr1, hsc1, hlmv1, hdt1, hnqr1⟩ := hdone1 hmcR.1
  obtain ⟨q2, hstep2, hcb2⟩ := branch_taken_commit_any_mr cid q1 core shared
    (envs (t0 + d + 1)) (readys (t0 + d + 1)) (pc32 + (picoDecodeAll w).decoded_imm)
    hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1 hms1 hmv1 hri1 hpr1 hmrd1 hmwr1 hsc1 hlmv1 hdt1 hnqr1
  refine ⟨d + (1 + 1), by omega, q2, ?_, hcb2⟩
  rw [runPicoCoreStream_add, hrunD]; dsimp only
  rw [runPicoCoreStream_add, runPicoCoreStream_one, hR, hstep1]; dsimp only
  rw [runPicoCoreStream_one]; exact hstep2

/-- Drain taken-branch state `M0` (`mem_state = 0, mem_valid = 0`) over arbitrary `(envs, readys)`
via `M0 → M1_aligned → {branch_taken_commit, M2}`. -/
private theorem exec_branch_taken_m0_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (pc32 w : BitVec 32) (heven0 : pc32.getLsbD 0 = false)
    (htkInv : TakenExecInv core q pc32 w)
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hnqrTgt : NoQuantaRdAt cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32)) :
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    ∃ k ≥ 1, ∃ q' : PicoRv32State,
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      CleanBoundary cid q' { core with pc := tgtPc } shared := by
  let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
  let tgtPc := tgtRaw &&& ~~~1#32
  have hevenTgt : tgtPc.getLsbD 0 = false := bv32_mask_even_lsb0 tgtRaw
  have htgtHi := tgtRaw_extract_hi tgtRaw
  rcases htkInv with ⟨hrm, hcs, hls, hlb, hsa, hrd0, hpc, hrout, hall, hisBr, hdt, hnqr, htk1,
    hri, hmrd, hmwr⟩
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared (envs t0) true (by rw [hcs]; decide) (by rw [hcs]; decide)
      hnqr
  have hnowr :
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).2.mem_wstrb != 0#4 && true) =
      false := by dsimp only [picoRv32EvalStep]; simp [hmval]
  have hstep1 : stepPicoCore cid q shared (envs t0) (readys t0) =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).1, shared) := by
    rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval, stepPicoCore_eq_eval]
    dsimp only; rw [hstF]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared (envs t0) true hcs hrm.2.2.2.2.2.1
    hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', _, hop1', hop2', hrout', _,
    hls', hsa', hlb', hrd', _, hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      tgtPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hls, hlb, hrout, htgtHi]; rfl
  let mc0 := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 1#1, mem_ready := 1#1
    , mem_rdata := (mkPicoCoreIn cid q shared (envs t0) true).mem_rdata }
  have hmc0 : mc0.clear_prefetched_high_word = 1#1 ∧
      mc0.mem_la_firstword = BitVec.ofBool (tgtPc.getLsbD 1) ∧
      mc0.mem_la_use_prefetched_high_word = 0#1 ∧ mc0.mem_xfer = 0#1 ∧ mc0.mem_done = 0#1 ∧
      mc0.mem_la_read = 1#1 ∧ mc0.mem_la_write = 0#1 ∧
      mc0.mem_la_addr = tgtPc &&& ~~~3#32 := by
    dsimp only [mc0, memCombEval]
    simp [hmst, hmval, hri, hmrd, hmwr, hsec, hlmv, bv32_bit1_extract_br,
      bv32_extract_hi30_app_lit_br]
  rcases hmc0 with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).1
  have hmcDone1 : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid q shared (envs t0) true).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hlb, bv1_ofBool_t]; exact c4
  have hcs1 : q1.core.exec.cpu_state = cpuStateExec := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone1, hcs]; rfl
  have hls1 : q1.core.exec.latched_store = 1#1 := by
    rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hlb1 : q1.core.exec.latched_branch = 1#1 := by
    rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hsa1 : q1.core.exec.latched_stalu = 0#1 := by
    rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
  have hrd1 : q1.core.exec.latched_rd = 0#5 := by
    rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr]; rfl
  have hrout1 : q1.core.exec.reg_out = tgtRaw := by
    rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc, bv32_even_hi_lo heven0, hall.2.2.2.1]
  have hall1 : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone1]; simp [hri]) (Or.inl hdt)
      hall.toStage2).1
  have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    ⟨by rw [hall1.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall1.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have htk1_1 : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
      1#1 := by
    rw [picoAluEval_of_decAll hall1, hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
  have hmem1Eq : q1.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q shared (envs t0) true).mem_rdata
      , mem := q.core.mem, mc := mc0, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := q.core.mem.mem_do_prefetch, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q1]; rw [hmem', hrm.2.2.2.2.1, hwb_np, hlb, bv1_ofBool_t]
    change stepMemIfEval _ = stepMemIfEval _
    have hset1 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
        inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ht => by
      dsimp only [fsmExecMemEval]; rw [hb, ht]; rfl
    rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 0#1 from c4]; simp [hmrd, hmwr, mc0]
  have hm1F : q1.core.mem.mem_do_rinst = 1#1 ∧ q1.core.mem.mem_do_rdata = 0#1 ∧
      q1.core.mem.mem_do_wdata = 0#1 ∧ q1.core.mem.mem_state = 1#2 ∧
      q1.core.mem.mem_valid = 1#1 ∧ q1.core.mem.mem_instr = 1#1 ∧
      q1.core.mem.mem_addr_hi = tgtPc.extractLsb' 2 30 ∧
      q1.core.mem.mem_la_secondword = 0#1 ∧
      q1.core.mem.mem_la_firstword_reg = BitVec.ofBool (tgtPc.getLsbD 1) := by
    rw [hmem1Eq]; generalize hmcG : mc0 = mcV at c1 c2 c3 c5 c6 c7 ⊢
    dsimp only [stepMemIfEval]; rw [c1, c2, c3, c5, c6, c7, bv32_extract_align4_hi]
    simp [hmst, hri, hmrd, hmwr, hsec, hlmv]
  have htkInv1 : TakenExecInv core q1 pc32 w :=
    ⟨⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩,
      hcs1, hls1, hlb1, hsa1, hrd1, hpc'.trans hpc, hrout1, hall1, hisBr1, hdt1, hnqr1, htk1_1,
      hm1F.1, hm1F.2.1, hm1F.2.2.1⟩
  let P1 : PicoRv32State → Prop := fun qx =>
    TakenExecInv core qx pc32 w ∧ qx.core.mem.mem_state = 1#2 ∧ qx.core.mem.mem_valid = 1#1 ∧
    qx.core.mem.mem_instr = 1#1 ∧ qx.core.mem.mem_addr_hi = tgtPc.extractLsb' 2 30 ∧
    qx.core.mem.mem_la_secondword = 0#1 ∧
    qx.core.mem.mem_la_firstword_reg = BitVec.ofBool (tgtPc.getLsbD 1)
  obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs readys hlive
    P1 (fun qx tx hPx _ => by
      rcases hPx with ⟨hi, hms, hmv, hmi, had, hsc, hfw⟩
      obtain ⟨qx', hs, hi', hms', hmv', hmi', had', _, hsc', _, hfw'⟩ :=
        exec_branch_taken_wait_stutter cid qx core shared (envs tx) pc32 w heven0 hi hms hmv hmi
      refine ⟨qx', hs, hi', hms', hmv', hmi', had'.trans had, hsc'.trans hsc, ?_⟩
      rw [hfw', hsc, hfw]; cases (qx.core.mem.last_mem_valid != 0#1) <;> simp [tgtPc, tgtRaw])
    q1 (t0 + 1) ⟨htkInv1, hm1F.2.2.2.1, hm1F.2.2.2.2.1, hm1F.2.2.2.2.2.1, hm1F.2.2.2.2.2.2.1,
      hm1F.2.2.2.2.2.2.2.1, hm1F.2.2.2.2.2.2.2.2⟩
  rcases hPR with ⟨hiR, hmsR, hmvR, hmiR, hadR, hscR, hfwR⟩
  have hrdataR : bioReadWord32 cid shared ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) =
      bioReadWord32 cid shared tgtPc := by rw [hadR, bioReadWord32_of_extract]
  let mcR := memCombEval
    { resetn := 1#1, mem := qR.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
    , reg_op1 := qR.core.exec.reg_op1, reg_op2 := qR.core.exec.reg_op2
    , latched_branch := 1#1, mem_ready := 1#1
    , mem_rdata := bioReadWord32 cid shared ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
  have hmcR :
      mcR.mem_rdata_latched =
        (if tgtPc.getLsbD 1 then
          (0#16 ++ (bioReadWord32 cid shared tgtPc).extractLsb' 16 16).cast (by decide)
         else bioReadWord32 cid shared tgtPc) ∧
      (mcR.mem_done = 1#1 → mcR.mem_la_read = 1#1 → False) ∧
      (mcR.mem_done = 0#1 → mcR.mem_la_read = 1#1 ∧ tgtPc.getLsbD 1 = true ∧
        mcR.mem_la_addr = (tgtPc + 2#32) &&& ~~~3#32 ∧
        (bioFetchHalf cid shared tgtPc).extractLsb' 0 2 = 3#2) ∧
      (mcR.mem_done = 1#1 → NoQuantaRdWord mcR.mem_rdata_latched) := by
    have hlo16 : ∀ h1 : tgtPc.getLsbD 1 = true,
        ((0#16 ++ (bioReadWord32 cid shared tgtPc).extractLsb' 16 16) : BitVec 32).extractLsb' 0 2 =
          (bioFetchHalf cid shared tgtPc).extractLsb' 0 2 := by
      intro h1
      have hh := (bioReadHalf_of_unaligned (cid := cid) (shared := shared) h1).symm
      rw [hh]; dsimp only [bioFetchHalf]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
        show i < 16 by omega, decide_true, Bool.true_and, ↓reduceIte]
    cases hp1 : tgtPc.getLsbD 1 with
    | false =>
      have hp1' : tgtPc[1] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact hp1
      have hpl : picoLatchedWord cid shared tgtPc = bioReadWord32 cid shared tgtPc := by
        dsimp only [picoLatchedWord]; rw [hp1]; simp [bioFetchWord32_of_aligned hevenTgt hp1]
      have hvals : mcR.mem_rdata_latched = bioReadWord32 cid shared tgtPc ∧
          mcR.mem_done = 1#1 ∧ mcR.mem_la_read = 0#1 := by
        dsimp only [mcR, memCombEval]
        rw [bv32_bit1_extract_br tgtPc, hrdataR, hmsR, hmvR, hscR, hfwR,
          hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        simp [hp1', bv2_eq_10, bv2_ne_10]
      refine ⟨by simpa [hp1] using hvals.1, fun _ h => absurd (hvals.2.2.symm.trans h) (by decide),
        fun h => absurd (hvals.2.1.symm.trans h) (by decide), fun _ => ?_⟩
      rw [hvals.1]; dsimp only [NoQuantaRdWord]; rw [← hpl]; exact hnqrTgt
    | true =>
      have hinc := bv32_word_inc_eq_add2_align4 hevenTgt hp1
      simp only [BitVec.cast_eq] at hinc
      have hh := (bioReadHalf_of_unaligned (cid := cid) (shared := shared) hp1).symm
      by_cases h32 : (bioFetchHalf cid shared tgtPc).extractLsb' 0 2 = 3#2
      · have hvals : mcR.mem_rdata_latched =
            (0#16 ++ (bioReadWord32 cid shared tgtPc).extractLsb' 16 16).cast (by decide) ∧
            mcR.mem_done = 0#1 ∧ mcR.mem_la_read = 1#1 ∧
            mcR.mem_la_addr = (tgtPc + 2#32) &&& ~~~3#32 := by
          dsimp only [mcR, memCombEval]
          rw [bv32_bit1_extract_br tgtPc, hrdataR, hmsR, hmvR, hscR, hfwR,
            hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          cases hlm : qR.core.mem.last_mem_valid != 0#1 <;> (
            simp only [hp1, BitVec.cast_eq, bv1_ofBool_t, bv1_ofBool_f,
              bv2_eq_10, bv2_eq_13, bv2_ne_10, QuartzSimp.bv1_one_ne_zero,
              QuartzSimp.bv1_zero_ne_zero, Bool.true_and, Bool.and_true, Bool.and_false,
              Bool.or_true, Bool.or_false,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              hlo16 hp1, h32, beq_self_eq_true, true_and]
            exact hinc)
        exact ⟨by simpa [hp1] using hvals.1,
          fun h _ => absurd (hvals.2.1.symm.trans h) (by decide),
          fun _ => ⟨hvals.2.2.1, rfl, hvals.2.2.2, h32⟩,
          fun h => absurd (hvals.2.1.symm.trans h) (by decide)⟩
      · have hbeq : ((bioFetchHalf cid shared tgtPc).extractLsb' 0 2 == 3#2) = false :=
          beq_false_of_ne h32
        have hcomp : ((bioFetchHalf cid shared tgtPc).extractLsb' 0 2 != 3#2) = true := by
          simp [bne, hbeq]
        have hpl : picoLatchedWord cid shared tgtPc =
            (0#16 ++ (bioReadWord32 cid shared tgtPc).extractLsb' 16 16).cast (by decide) := by
          dsimp only [picoLatchedWord]; rw [hp1, hcomp, hh]; rfl
        have hvals : mcR.mem_rdata_latched =
            (0#16 ++ (bioReadWord32 cid shared tgtPc).extractLsb' 16 16).cast (by decide) ∧
            mcR.mem_done = 1#1 ∧ mcR.mem_la_read = 0#1 := by
          dsimp only [mcR, memCombEval]
          rw [bv32_bit1_extract_br tgtPc, hrdataR, hmsR, hmvR, hscR, hfwR,
            hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          cases hlm : qR.core.mem.last_mem_valid != 0#1 <;>
            simp only [hp1, BitVec.cast_eq, bv1_ofBool_t, bv1_ofBool_f,
              bv2_eq_10, bv2_eq_13, bv2_ne_10, QuartzSimp.bv1_one_ne_zero,
              QuartzSimp.bv1_zero_ne_zero, Bool.true_and, Bool.and_true, Bool.and_false,
              Bool.or_true, Bool.or_false,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              hlo16 hp1, hbeq, true_and]
        refine ⟨by simpa [hp1] using hvals.1,
          fun _ h => absurd (hvals.2.2.symm.trans h) (by decide),
          fun h => absurd (hvals.2.1.symm.trans h) (by decide), fun _ => ?_⟩
        rw [hvals.1]; dsimp only [NoQuantaRdWord]; rw [← hpl]; exact hnqrTgt
  obtain ⟨q2, hstep2, hdone2, hm2_2, _⟩ := exec_branch_taken_s1_ready cid qR core shared
    (envs (t0 + 1 + d)) pc32 w heven0 hiR hmsR hmvR hmiR hmcR.2.1 hmcR.2.2.2
  rcases QuartzSimp.bv1_cases mcR.mem_done with hmd0 | hmd1
  · obtain ⟨hlr1, htgt1, hlaAddr, h32Tgt⟩ := hmcR.2.2.1 hmd0
    obtain ⟨hi2, hms2, hmv2, hmi2, hsc2, had2, hbf2⟩ := hm2_2 hmd0 hlr1
    have hlatM2 : NoQuantaRdWord
        (((bioReadWord32 cid shared
          ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
          q2.core.mem.mem_16bit_buffer).cast (by decide)) := by
      have hw32 : (((bioReadWord32 cid shared
          ((q2.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
          q2.core.mem.mem_16bit_buffer).cast (by decide) : BitVec 32) =
          picoLatchedWord cid shared tgtPc := by
        rw [had2, hlaAddr, bv32_extract_align4_hi, hbf2, hrdataR, bioReadWord32_of_extract]
        have hh1 := (bioReadHalf_of_unaligned (cid := cid) (shared := shared) htgt1).symm
        have hh2 := (bioReadHalf_add2_of_unaligned (cid := cid) (shared := shared) hevenTgt
          htgt1).symm
        rw [hh1, hh2]; dsimp only [picoLatchedWord, bioFetchWord32]; simp [h32Tgt]
      dsimp only [NoQuantaRdWord]; rw [hw32]; exact hnqrTgt
    obtain ⟨k3, hk3, q3, hrun3, hcb3⟩ := exec_branch_taken_m2_stream cid q2 core shared envs
      readys (t0 + 1 + d + 1) hlive pc32 w heven0 hi2 hms2 hmv2 hmi2 hsc2 hlatM2
    refine ⟨1 + (d + (1 + k3)), by omega, q3, ?_, hcb3⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; dsimp only
    rw [runPicoCoreStream_add, hrunD]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hR, hstep2]; exact hrun3
  · obtain ⟨hrm2, hcs2, hls2, hlb2, hsa2, hrd2, hrout2, hms2, hmv2, hri2, hpr2,
        hmrd2, hmwr2, hsc2, hlmv2, hdt2, hnqr2⟩ := hdone2 hmd1
    obtain ⟨q3, hstep3, hcb3⟩ := branch_taken_commit_any_mr cid q2 core shared
      (envs (t0 + 1 + d + 1)) (readys (t0 + 1 + d + 1)) tgtRaw
      hrm2 hcs2 hls2 hlb2 hsa2 hrd2 hrout2 hms2 hmv2 hri2 hpr2 hmrd2 hmwr2 hsc2 hlmv2 hdt2 hnqr2
    refine ⟨1 + (d + (1 + 1)), by omega, q3, ?_, hcb3⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1]; dsimp only
    rw [runPicoCoreStream_add, hrunD]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hR, hstep2]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep3

/-- Drain taken-branch state `M1_eff0` (`mem_state = 1, mem_valid = 1, mem_instr = 1,
mem_la_secondword = 0, last_mem_valid = 1, mem_la_firstword_reg = 0`, fetching word at aligned
`nextPc`) over arbitrary `(envs, readys)` to `CleanBoundary.fetchWait` at `tgtPc`. -/
private theorem exec_branch_taken_m1_eff0_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (pc32 nextPc w : BitVec 32)
    (heven0 : pc32.getLsbD 0 = false) (hevenNext : nextPc.getLsbD 0 = false)
    (hnext0 : nextPc.getLsbD 1 = false)
    (htkInv : TakenExecInv core q pc32 w)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1)
    (haddr : q.core.mem.mem_addr_hi = nextPc.extractLsb' 2 30)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 1#1)
    (hfw : q.core.mem.mem_la_firstword_reg = 0#1)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hnqrTgt : NoQuantaRdAt cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32))
    (hnqrHi : ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32).getLsbD 1 = true →
      NoQuantaRdWord (0#16 ++ (bioReadWord32 cid shared nextPc).extractLsb' 16 16)) :
    let tgtPc := (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32
    ∃ k ≥ 1, ∃ q' : PicoRv32State,
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      CleanBoundary cid q' { core with pc := tgtPc } shared := by
  let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
  let tgtPc := tgtRaw &&& ~~~1#32
  let P : PicoRv32State → Prop := fun qx =>
    TakenExecInv core qx pc32 w ∧ qx.core.mem.mem_state = 1#2 ∧ qx.core.mem.mem_valid = 1#1 ∧
    qx.core.mem.mem_instr = 1#1 ∧ qx.core.mem.mem_addr_hi = nextPc.extractLsb' 2 30 ∧
    qx.core.mem.mem_la_secondword = 0#1 ∧ qx.core.mem.last_mem_valid = 1#1 ∧
    qx.core.mem.mem_la_firstword_reg = 0#1
  obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs readys hlive
    P (fun qx tx hPx _ => by
      rcases hPx with ⟨hi, hms, hmv, hmi, had, hsc, hlm, hfw0⟩
      obtain ⟨qx', hs, hi', hms', hmv', hmi', had', _, hsc', hlm', hfw'⟩ :=
        exec_branch_taken_wait_stutter cid qx core shared (envs tx) pc32 w heven0 hi hms hmv hmi
      refine ⟨qx', hs, hi', hms', hmv', hmi', had'.trans had, hsc'.trans hsc, hlm', ?_⟩
      rw [hfw', hlm, hfw0]; rfl)
    q t0 ⟨htkInv, hmst, hmval, hins, haddr, hsec, hlmv, hfw⟩
  rcases hPR with ⟨hiR, hmsR, hmvR, hmiR, hadR, hscR, hlmR, hfwR⟩
  have hrdataR : bioReadWord32 cid shared ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) =
      bioReadWord32 cid shared nextPc := by rw [hadR, bioReadWord32_of_extract]
  let mcR := memCombEval
    { resetn := 1#1, mem := qR.core.mem, next_pc_hi := tgtPc.extractLsb' 1 31
    , reg_op1 := qR.core.exec.reg_op1, reg_op2 := qR.core.exec.reg_op2
    , latched_branch := 1#1, mem_ready := 1#1
    , mem_rdata := bioReadWord32 cid shared ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
  have hlr0 : mcR.mem_la_read = 0#1 := by
    dsimp only [mcR, memCombEval]; simp [hmsR, hlmR, hfwR]
  have hlatNqr : mcR.mem_done = 1#1 → NoQuantaRdWord mcR.mem_rdata_latched := by
    intro _
    dsimp only [mcR, memCombEval]
    rw [bv32_bit1_extract_br tgtPc, hrdataR, hmvR, hscR, hiR.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases hp1 : tgtPc.getLsbD 1 with
    | false =>
      have hpl : picoLatchedWord cid shared nextPc = bioReadWord32 cid shared nextPc := by
        dsimp only [picoLatchedWord]; rw [hnext0]; simp [bioFetchWord32_of_aligned hevenNext hnext0]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      dsimp only [NoQuantaRdWord]; rw [← hpl]; exact hnqrNext
    | true =>
      simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.and_true,
        Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, BitVec.cast_eq]
      exact hnqrHi hp1
  obtain ⟨q1, hstep1, hdone1, _, hm0_1⟩ := exec_branch_taken_s1_ready cid qR core shared
    (envs (t0 + d)) pc32 w heven0 hiR hmsR hmvR hmiR
    (by dsimp only; intro _ h1; dsimp only [mcR] at hlr0; rw [hlr0] at h1
        exact absurd h1 (by decide))
    hlatNqr
  rcases QuartzSimp.bv1_cases mcR.mem_done with hmd0 | hmd1
  · obtain ⟨hi1, hms1, hmv1, hsc1, hlm1⟩ := hm0_1 hmd0 hlr0
    obtain ⟨k2, hk2, q2, hrun2, hcb2⟩ := exec_branch_taken_m0_stream cid q1 core shared envs
      readys (t0 + d + 1) hlive pc32 w heven0 hi1 hms1 hmv1 hsc1 hlm1 hnqrTgt
    refine ⟨d + (1 + k2), by omega, q2, ?_, hcb2⟩
    rw [runPicoCoreStream_add, hrunD]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hR, hstep1]; exact hrun2
  · obtain ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hms1, hmv1, hri1, hpr1,
        hmrd1, hmwr1, hsc1, hlmv1, hdt1, hnqr1⟩ := hdone1 hmd1
    obtain ⟨q2, hstep2, hcb2⟩ := branch_taken_commit_any_mr cid q1 core shared
      (envs (t0 + d + 1)) (readys (t0 + d + 1)) tgtRaw
      hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1 hms1 hmv1 hri1 hpr1 hmrd1 hmwr1 hsc1 hlmv1 hdt1 hnqr1
    refine ⟨d + (1 + 1), by omega, q2, ?_, hcb2⟩
    rw [runPicoCoreStream_add, hrunD]; dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hR, hstep1]; dsimp only
    rw [runPicoCoreStream_one]; exact hstep2

/-- First `memReady = false` cycle for a taken branch starting in `cpuStateExec` with
`latched_branch = 0#1` and aligned `PrefetchActive.fetching1`: enters `TakenExecInv` + `M1_eff0`.
-/
private theorem exec_branch_taken_enter_m1_eff0 (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    (pc32 nextPc w : BitVec 32)
    (heven0 : pc32.getLsbD 0 = false) (hnext0 : nextPc.getLsbD 1 = false)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hpc : q.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hall : DecAllAgrees q.core.dec w)
    (hisBr : q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (htk1 : (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0 = 1#1)
    (hmst : q.core.mem.mem_state = 1#2) (hmval : q.core.mem.mem_valid = 1#1)
    (hins : q.core.mem.mem_instr = 1#1)
    (hpr : q.core.mem.mem_do_prefetch = 1#1) (hri : q.core.mem.mem_do_rinst = 1#1)
    (hrd0 : q.core.mem.mem_do_rdata = 0#1) (hwr0 : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1)
    (hfw : q.core.mem.mem_la_firstword_reg = 0#1)
    (haddr : q.core.mem.mem_addr_hi = nextPc.extractLsb' 2 30)
    (hcl : PhwClean q.core.mem) :
    ∃ q' : PicoRv32State,
      stepPicoCore cid q shared env false = (q', shared) ∧
      TakenExecInv core q' pc32 w ∧
      q'.core.mem.mem_state = 1#2 ∧ q'.core.mem.mem_valid = 1#1 ∧
      q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_addr_hi = nextPc.extractLsb' 2 30 ∧
      q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.last_mem_valid = 1#1 ∧
      q'.core.mem.mem_la_firstword_reg = 0#1 := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q shared env false (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
  have hnowr : ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2.mem_wstrb != 0#4 && false) =
      false := by simp
  have hstep : stepPicoCore cid q shared env false =
      ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ false hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q shared env false hcs hrm.2.2.2.2.2.1
    hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', _, hop1', hop2', hrout', _,
    hls', hsa', hlb', hrd', _, hdec', _, hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := 0#1, mem_ready := BitVec.ofBool false
    , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧ mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    dsimp only [mc, memCombEval]; rw [bv32_bit1_extract_br nextPc, hnext0]
    rcases hcl with hc | hc <;>
      simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec, hfw, bv2_eq_10, bv2_eq_13, bv2_ne_10]
  rcases hmc with ⟨hc0, hc1, hc3, hc4, hc5, hc6⟩
  let q' := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1
  have hmcDone' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata }).mem_done = 0#1 := by
    rw [hwb_np, hbr]; exact hc4
  have hcsEq : q'.core.exec.cpu_state = cpuStateExec := by
    rw [hcs']; dsimp only [fsmExecMemEval]; rw [hisBr, hmcDone', hcs]; rfl
  have hlsEq : q'.core.exec.latched_store = 1#1 := by
    rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hlbEq : q'.core.exec.latched_branch = 1#1 := by
    rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hsaEq : q'.core.exec.latched_stalu = 0#1 := by
    rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
  have hrdEq : q'.core.exec.latched_rd = 0#5 := by
    rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr]; rfl
  have hroutEq : q'.core.exec.reg_out = pc32 + (picoDecodeAll w).decoded_imm := by
    rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc, bv32_even_hi_lo heven0, hall.2.2.2.1]
  have hall' : DecAllAgrees q'.core.dec w := by
    dsimp only [q']; rw [hdec']
    exact (stepDecodeEval_derived_agrees _ w rfl (by rw [hmcDone']; simp [hri]) (Or.inl hdt)
      hall.toStage2).1
  have hdt' : q'.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q']; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]; rw [hisBr, htk1]; rfl
  have hisBr' : q'.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall'.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
  have hnqr' : FetchNoQuantaRd q'.core.dec :=
    ⟨by rw [hall'.2.1, ← hall.2.1]; exact hnqr.1, by rw [hall'.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
  have htk1' : (picoAluEval q'.core.dec q'.core.exec.reg_op1 q'.core.exec.reg_op2).alu_out_0 =
      1#1 := by
    rw [picoAluEval_of_decAll hall', hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
  have hmemEq : q'.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := BitVec.ofBool false
      , mem_rdata := (mkPicoCoreIn cid q shared env false).mem_rdata
      , mem := q.core.mem, mc := mc, next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q']; rw [hmem', hrm.2.2.2.2.1, hwb_np, hbr]
    change stepMemIfEval _ = stepMemIfEval _
    have hset1 : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
        inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ht => by
      dsimp only [fsmExecMemEval]; rw [hb, ht]; rfl
    rw [hset1 _ hisBr htk1, show (memCombEval _).mem_done = 0#1 from hc4]
    simp [hpr, hrd0, hwr0, mc]
  have hmF : q'.core.mem.mem_do_rinst = 1#1 ∧ q'.core.mem.mem_do_rdata = 0#1 ∧
      q'.core.mem.mem_do_wdata = 0#1 ∧ q'.core.mem.mem_state = 1#2 ∧
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.mem.mem_addr_hi = nextPc.extractLsb' 2 30 ∧
      q'.core.mem.mem_la_secondword = 0#1 ∧ q'.core.mem.last_mem_valid = 1#1 ∧
      q'.core.mem.mem_la_firstword_reg = 0#1 := by
    rw [hmemEq]; generalize hmcG : mc = mcV at hc1 hc3 hc5 hc6 ⊢
    dsimp only [stepMemIfEval]; rw [hc1, hc3, hc5, hc6]
    simp [hmst, hmval, hins, hsec, hfw, haddr]
  exact ⟨q', hstep,
    ⟨⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩,
      hcsEq, hlsEq, hlbEq, hsaEq, hrdEq, hpc'.trans hpc, hroutEq, hall', hisBr', hdt', hnqr',
      htk1', hmF.1, hmF.2.1, hmF.2.2.1⟩,
    hmF.2.2.2.1, hmF.2.2.2.2.1, hmF.2.2.2.2.2.1, hmF.2.2.2.2.2.2.1, hmF.2.2.2.2.2.2.2.1,
    hmF.2.2.2.2.2.2.2.2.1, hmF.2.2.2.2.2.2.2.2.2⟩

/-- Stream execution of a conditional branch from `cpuStateExec` under arbitrary `(envs, readys)`
with `BusLive readys`. -/
private theorem exec_branch_to_fetchWait_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys)
    (pc32 nextPc w : BitVec 32)
    (heven0 : pc32.getLsbD 0 = false) (hevenNext : nextPc.getLsbD 0 = false)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateExec)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
    (hpc : q.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hnpc : q.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hall : DecAllAgrees q.core.dec w)
    (hisBr : q.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hpa : PrefetchActive cid shared nextPc q.core.mem)
    (halign : nextPc.getLsbD 1 = true → q.core.mem.mem_valid = 0#1)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hnqrTgt : (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0 = 1#1 →
      NoQuantaRdAt cid shared ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32) ∧
      (((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32).getLsbD 1 = true →
        NoQuantaRdWord (0#16 ++ (bioReadWord32 cid shared nextPc).extractLsb' 16 16))) :
    let alu := picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2
    let finalPc :=
      if alu.alu_out_0 != 0#1 then (pc32 + q.core.dec.decoded_imm) &&& ~~~1#32 else nextPc
    ∃ k ≥ 1, ∃ q' : PicoRv32State,
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
      CleanBoundary cid q' { core with pc := finalPc } shared := by
  have himmW : q.core.dec.decoded_imm = (picoDecodeAll w).decoded_imm := hall.2.2.2.1
  let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
  let tgtPc := tgtRaw &&& ~~~1#32
  cases hpa with
  | fetching2 h1 _ _ hmval _ _ _ _ _ _ _ _ _ =>
    exact absurd (hmval.symm.trans (halign h1)) (by decide)
  | phwPending h1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw hlmv hphw hclr hbuf =>
    have hpa0 : PrefetchActive cid shared nextPc q.core.mem :=
      .phwPending h1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw hlmv hphw hclr hbuf
    have hps := mem_prefetch_step cid shared nextPc q.core.mem q.core.exec.reg_op1
      q.core.exec.reg_op2 q.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa0
    dsimp only at hps
    cases hps with
    | done hmd1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨q1, hstep1, hunt, htak⟩ := exec_branch_done_step_one cid q core shared (envs t0)
        pc32 nextPc w heven0 hevenNext hrm hcs hbr hsa hpc hnpc hall hisBr hnqr hpa0 hnqrNext hmd1
      have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, shared) := by
        rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1
      rcases QuartzSimp.bv1_cases
          (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
          with htk0 | htk1
      · refine ⟨1, by decide, q1, hstep1S, ?_⟩
        simp only [htk0, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        exact hunt htk0
      · obtain ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hms1, hmv1, hri1, hpr1,
            hmrd1, hmwr1, hsc1, hlmv1, hdt1, hnqr1⟩ := htak htk1
        obtain ⟨q2, hstep2, hcb2⟩ := branch_taken_commit_any_mr cid q1 core shared
          (envs (t0 + 1)) (readys (t0 + 1)) tgtRaw
          hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1 hms1 hmv1 hri1 hpr1 hmrd1 hmwr1 hsc1 hlmv1
          hdt1 hnqr1
        refine ⟨2, by decide, q2, ?_, ?_⟩
        · change runPicoCoreStream cid q shared envs readys t0 (1 + 1) = (q2, shared)
          rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hstep2
        · simp only [htk1, QuartzSimp.bv1_one_ne_zero, ↓reduceIte, himmW]; exact hcb2
    | needSecond hmd0 _ hpa2 =>
      -- Cycle 1 (`mem_valid = 0`): `phwPending → fetching2`!
      have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
        nonFetchLdRs1_no_stall cid q shared (envs t0) true (by rw [hcs]; decide)
          (by rw [hcs]; decide) hnqr
      have hnowr :=
        hpa0.no_bus_write (q := q) (inp := mkPicoCoreIn cid q shared (envs t0) true) true
      have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) =
          ((picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).1, shared) := by
        rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval,
          stepPicoCore_eq_eval]
        dsimp only; rw [hstF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero,
          hshWr]
      have hp := picoRv32EvalStep_exec_proj cid q shared (envs t0) true hcs hrm.2.2.2.2.2.1
        hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
      rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', hnpc', hop1', hop2', hrout', _,
        hls', hsa', hlb', hrd', _, hdec', _, hmem'⟩
      have hwb_np :
          (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
          nextPc.extractLsb' 1 31 := by
        dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
      have hrdata : (mkPicoCoreIn cid q shared (envs t0) true).mem_rdata =
          bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
      let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared (envs t0) true)).1
      have hrm1 : RegsAndMulInv q1 core :=
        ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
         by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩
      have hcs1 : q1.core.exec.cpu_state = cpuStateExec := by
        rw [hcs']; dsimp only [fsmExecMemEval]
        rw [hisBr, hwb_np, hbr, bv1_ofBool_t, hrdata, hmd0, hcs]; rfl
      have hsa1 : q1.core.exec.latched_stalu = 0#1 := by
        rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr, hsa]; rfl
      have hall1 : DecAllAgrees q1.core.dec w := by
        dsimp only [q1]; rw [hdec']
        exact (stepDecodeEval_derived_agrees _ w rfl
          (by rw [hwb_np, hbr, bv1_ofBool_t, hrdata, hmd0]; simp [hri]) (Or.inl hdt)
          hall.toStage2).1
      have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
        rw [hall1.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
      have hnqr1 : FetchNoQuantaRd q1.core.dec :=
        ⟨by rw [hall1.2.1, ← hall.2.1]; exact hnqr.1,
         by rw [hall1.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
      have hmem1_pa : PrefetchActive cid shared nextPc q1.core.mem ∧
          q1.core.mem.mem_la_secondword = 1#1 := by
        dsimp only [q1]; rw [hmem', hwb_np, hbr, bv1_ofBool_t, hrdata, hmd0, hrm.2.2.2.2.1]
        simp only [hpr, hri, hrd0, hwr0, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true,
          ↓reduceIte, ite_self]
        exact hpa2 rfl rfl rfl rfl
      rcases QuartzSimp.bv1_cases
          (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
          with htk0 | htk1
      · -- Untaken in `fetching2`: wait until `readys = true`, then `exec_branch_done_step_one`!
        have hlb1 : q1.core.exec.latched_branch = 0#1 := by
          rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk0]; rfl
        have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [hisBr, htk0, hwb_np, hbr, bv1_ofBool_t, hrdata, hmd0]; simp
        have htk0_1 :
            (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
            0#1 := by
          rw [picoAluEval_of_decAll hall1, hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk0
        have hbus1 : q1.core.mem.mem_valid = 1#1 ∧ q1.core.mem.mem_instr = 1#1 := by
          cases hpa1' : hmem1_pa.1 with
          | phwPending _ _ _ _ _ _ _ _ hsc0 _ _ _ _ _ =>
            exact absurd (hsc0.symm.trans hmem1_pa.2) (by decide)
          | fetching1 _ _ _ _ _ _ _ hsc0 _ _ _ _ =>
            exact absurd (hsc0.symm.trans hmem1_pa.2) (by decide)
          | fetching2 _ _ _ hmv hmi _ _ _ _ _ _ _ _ => exact ⟨hmv, hmi⟩
        let Pu : PicoRv32State → Prop := fun qx =>
          RegsAndMulInv qx core ∧ qx.core.exec.cpu_state = cpuStateExec ∧
          qx.core.exec.latched_branch = 0#1 ∧ qx.core.exec.latched_stalu = 0#1 ∧
          qx.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
          qx.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
          DecAllAgrees qx.core.dec w ∧
          qx.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
          qx.core.dec.decoder_trigger = 0#1 ∧ FetchNoQuantaRd qx.core.dec ∧
          (picoAluEval qx.core.dec qx.core.exec.reg_op1 qx.core.exec.reg_op2).alu_out_0 = 0#1 ∧
          PrefetchActive cid shared nextPc qx.core.mem ∧
          qx.core.mem.mem_valid = 1#1 ∧ qx.core.mem.mem_instr = 1#1 ∧
          qx.core.mem.mem_la_secondword = 1#1
        obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs readys
          hlive Pu (fun qx tx hPx _ => by
            rcases hPx with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
            obtain ⟨qx', hs, r1', r2', r3', r4', r5', r6', _, _, r7', r8', r9', r10', r11',
                r12', r13', r14', hsc'⟩ :=
              exec_branch_untaken_wait_stutter cid qx core shared (envs tx) pc32 nextPc w
                r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 ⟨r13, r14⟩
            exact ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13',
              r14', hsc'.trans r15⟩)
          q1 (t0 + 1) ⟨hrm1, hcs1, hlb1, hsa1, hpc'.trans hpc, hnpc'.trans hnpc, hall1, hisBr1,
            hdt1, hnqr1, htk0_1, hmem1_pa.1, hbus1.1, hbus1.2, hmem1_pa.2⟩
        rcases hPR with ⟨r1, r2, r3, r4, r5, r6, r7, r8, _, r10, r11, r12, _, _, r15⟩
        have hmdR : (memCombEval
            { resetn := 1#1, mem := qR.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := qR.core.exec.reg_op1, reg_op2 := qR.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid shared
                ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }).mem_done =
            1#1 := by
          cases r12 with
          | phwPending _ _ _ _ _ _ _ _ hsc0 _ _ _ _ _ =>
            exact absurd (hsc0.symm.trans r15) (by decide)
          | fetching1 _ _ _ _ _ _ _ hsc0 _ _ _ _ =>
            exact absurd (hsc0.symm.trans r15) (by decide)
          | fetching2 _ _ hms hmv _ hpr' hri' hrd' hwr' hsc' _ _ hcl' =>
            dsimp only [memCombEval]
            rcases hcl' with hc | hc <;> simp [hc, hms, hmv, hpr', hri', hrd', hwr', hsc']
        obtain ⟨q2, hstep2, hunt2, _⟩ := exec_branch_done_step_one cid qR core shared
          (envs (t0 + 1 + d)) pc32 nextPc w heven0 hevenNext r1 r2 r3 r4 r5 r6 r7 r8 r10 r12
          hnqrNext hmdR
        refine ⟨1 + (d + 1), by omega, q2, ?_, ?_⟩
        · rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; dsimp only
          rw [runPicoCoreStream_add, hrunD]; dsimp only
          rw [runPicoCoreStream_one, hR]; exact hstep2
        · simp only [htk0, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
          exact hunt2 r11
      · -- Taken in `fetching2`: enters `TakenExecInv` + `M2`!
        have hls1 : q1.core.exec.latched_store = 1#1 := by
          rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
        have hlb1 : q1.core.exec.latched_branch = 1#1 := by
          rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk1]; rfl
        have hrd1 : q1.core.exec.latched_rd = 0#5 := by
          rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr]; rfl
        have hrout1 : q1.core.exec.reg_out = tgtRaw := by
          rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc, bv32_even_hi_lo heven0, himmW]
        have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [hisBr, htk1]; rfl
        have htk1_1 :
            (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
            1#1 := by
          rw [picoAluEval_of_decAll hall1, hop1', hop2', ← picoAluEval_of_decAll hall]; exact htk1
        cases hpa1' : hmem1_pa.1 with
        | phwPending _ _ _ _ _ _ _ _ hsc0 _ _ _ _ _ =>
          exact absurd (hsc0.symm.trans hmem1_pa.2) (by decide)
        | fetching1 _ _ _ _ _ _ _ hsc0 _ _ _ _ =>
          exact absurd (hsc0.symm.trans hmem1_pa.2) (by decide)
        | fetching2 h1f h32f hms1 hmv1 hmi1 _ hri1 hrd1' hwr1' hsc1 had1 hbf1 _ =>
          have htkInv1 : TakenExecInv core q1 pc32 w :=
            ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hpc'.trans hpc, hrout1, hall1, hisBr1, hdt1,
              hnqr1, htk1_1, hri1, hrd1', hwr1'⟩
          have hlatM2 : NoQuantaRdWord
              (((bioReadWord32 cid shared
                ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
                q1.core.mem.mem_16bit_buffer).cast (by decide)) := by
            have hw32 : (((bioReadWord32 cid shared
                ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))).extractLsb' 0 16 ++
                q1.core.mem.mem_16bit_buffer).cast (by decide) : BitVec 32) =
                picoLatchedWord cid shared nextPc := by
              rw [had1, hbf1, bioReadWord32_of_extract]
              have hh2 := (bioReadHalf_add2_of_unaligned (cid := cid) (shared := shared) hevenNext
                h1f).symm
              dsimp only [bioFetchHalf] at h32f
              rw [hh2]; dsimp only [picoLatchedWord, bioFetchWord32, bioFetchHalf]; simp [h32f]
            dsimp only [NoQuantaRdWord]; rw [hw32]; exact hnqrNext
          obtain ⟨k2, hk2, q2, hrun2, hcb2⟩ := exec_branch_taken_m2_stream cid q1 core shared
            envs readys (t0 + 1) hlive pc32 w heven0 htkInv1 hms1 hmv1 hmi1 hsc1 hlatM2
          refine ⟨1 + k2, by omega, q2, ?_, ?_⟩
          · rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hrun2
          · simp only [htk1, QuartzSimp.bv1_one_ne_zero, ↓reduceIte, himmW]; exact hcb2
  | fetching1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw haddr hcl hnophw =>
    have hnext0 : nextPc.getLsbD 1 = false := by
      cases h1 : nextPc.getLsbD 1
      · rfl
      · exact absurd (hmval.symm.trans (halign h1)) (by decide)
    have hpa0 : PrefetchActive cid shared nextPc q.core.mem :=
      .fetching1 hmst hmval hins hpr hri hrd0 hwr0 hsec hfw haddr hcl hnophw
    rcases QuartzSimp.bv1_cases
        (picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2).alu_out_0
        with htk0 | htk1
    · -- Untaken in aligned `fetching1`: wait until `readys = true`, then 1-cycle `.done`!
      let Pu : PicoRv32State → Prop := fun qx =>
        RegsAndMulInv qx core ∧ qx.core.exec.cpu_state = cpuStateExec ∧
        qx.core.exec.latched_branch = 0#1 ∧ qx.core.exec.latched_stalu = 0#1 ∧
        qx.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 ∧
        qx.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 ∧
        DecAllAgrees qx.core.dec w ∧
        qx.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
        qx.core.dec.decoder_trigger = 0#1 ∧ FetchNoQuantaRd qx.core.dec ∧
        (picoAluEval qx.core.dec qx.core.exec.reg_op1 qx.core.exec.reg_op2).alu_out_0 = 0#1 ∧
        PrefetchActive cid shared nextPc qx.core.mem ∧
        qx.core.mem.mem_valid = 1#1 ∧ qx.core.mem.mem_instr = 1#1
      obtain ⟨d, qR, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready cid shared envs readys
        hlive Pu (fun qx tx hPx _ => by
          rcases hPx with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
          obtain ⟨qx', hs, r1', r2', r3', r4', r5', r6', _, _, r7', r8', r9', r10', r11',
              r12', r13', r14', _⟩ :=
            exec_branch_untaken_wait_stutter cid qx core shared (envs tx) pc32 nextPc w
              r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 ⟨r13, r14⟩
          exact ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13',
            r14'⟩)
        q t0 ⟨hrm, hcs, hbr, hsa, hpc, hnpc, hall, hisBr, hdt, hnqr, htk0, hpa0, hmval, hins⟩
      rcases hPR with ⟨r1, r2, r3, r4, r5, r6, r7, r8, _, r10, r11, r12, r13, _⟩
      have hmdR : (memCombEval
          { resetn := 1#1, mem := qR.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := qR.core.exec.reg_op1, reg_op2 := qR.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata :=
            bioReadWord32 cid shared
              ((qR.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }).mem_done =
          1#1 := by
        cases r12 with
        | phwPending _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ => exact absurd (hv0.symm.trans r13) (by decide)
        | fetching2 h1' _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1' (by rw [hnext0]; decide)
        | fetching1 hms hmv _ hpr' hri' hrd' hwr' hsc' _ _ hcl' _ =>
          dsimp only [memCombEval]; rw [bv32_bit1_extract_br nextPc, hnext0]
          rcases hcl' with hc | hc <;> simp [hc, hms, hmv, hpr', hri', hrd', hwr', hsc']
      obtain ⟨q1, hstep1, hunt1, _⟩ := exec_branch_done_step_one cid qR core shared (envs (t0 + d))
        pc32 nextPc w heven0 hevenNext r1 r2 r3 r4 r5 r6 r7 r8 r10 r12 hnqrNext hmdR
      refine ⟨d + 1, by omega, q1, ?_, ?_⟩
      · rw [runPicoCoreStream_add, hrunD]; dsimp only; rw [runPicoCoreStream_one, hR]; exact hstep1
      · simp only [htk0, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        exact hunt1 r11
    · -- Taken in aligned `fetching1`: split `readys t0` (`true` → `.done`, `false` → `M1_eff0`)!
      cases hr : readys t0 with
      | true =>
        have hmd1 : (memCombEval
            { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
            , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
            , latched_branch := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid shared
                ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }).mem_done =
            1#1 := by
          dsimp only [memCombEval]; rw [bv32_bit1_extract_br nextPc, hnext0]
          rcases hcl with hc | hc <;> simp [hc, hmst, hmval, hpr, hri, hrd0, hwr0, hsec]
        obtain ⟨q1, hstep1, _, htak1⟩ := exec_branch_done_step_one cid q core shared (envs t0)
          pc32 nextPc w heven0 hevenNext hrm hcs hbr hsa hpc hnpc hall hisBr hnqr hpa0 hnqrNext hmd1
        obtain ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hms1, hmv1, hri1, hpr1,
            hmrd1, hmwr1, hsc1, hlmv1, hdt1, hnqr1⟩ := htak1 htk1
        obtain ⟨q2, hstep2, hcb2⟩ := branch_taken_commit_any_mr cid q1 core shared
          (envs (t0 + 1)) (readys (t0 + 1)) tgtRaw
          hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1 hms1 hmv1 hri1 hpr1 hmrd1 hmwr1 hsc1 hlmv1
          hdt1 hnqr1
        refine ⟨2, by decide, q2, ?_, ?_⟩
        · change runPicoCoreStream cid q shared envs readys t0 (1 + 1) = (q2, shared)
          rw [runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep1]; exact hstep2
        · simp only [htk1, QuartzSimp.bv1_one_ne_zero, ↓reduceIte, himmW]; exact hcb2
      | false =>
        rw [hnext0] at hfw
        obtain ⟨q1, hstep1, htkInv1, hms1, hmv1, hmi1, had1, hsc1, hlm1, hfw1⟩ :=
          exec_branch_taken_enter_m1_eff0 cid q core shared (envs t0) pc32 nextPc w heven0 hnext0
            hrm hcs hbr hsa hpc hnpc hall hisBr hdt hnqr htk1 hmst hmval hins hpr hri hrd0 hwr0
            hsec hfw haddr hcl
        have ⟨hnt1, hnt2⟩ := hnqrTgt htk1
        obtain ⟨k2, hk2, q2, hrun2, hcb2⟩ := exec_branch_taken_m1_eff0_stream cid q1 core shared
          envs readys (t0 + 1) hlive pc32 nextPc w heven0 hevenNext hnext0 htkInv1 hms1 hmv1 hmi1
          had1 hsc1 hlm1 hfw1 hnqrNext hnt1 hnt2
        refine ⟨1 + k2, by omega, q2, ?_, ?_⟩
        · rw [runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep1]; exact hrun2
        · simp only [htk1, QuartzSimp.bv1_one_ne_zero, ↓reduceIte, himmW]; exact hcb2

/-- **Stream Conditional Branch Refinement (`branch_refines_stepCore_stream`):**
Refines all 6 conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, plus compressed
`C.BEQZ`/`C.BNEZ`) from `CleanBoundary.readyLdRs1` over arbitrary per-cycle `envs` and any
`BusLive` `readys` stream (arbitrary `mem_ready = false` wait states across sequential prefetch
and taken-branch drain). -/
theorem branch_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys) {d : DecodedBioInstr}
    {k : PicoBranchKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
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
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared (envs t0) d = none)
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
    (hst0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hbr1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hfl : PicoBranchFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k)
    (hnqrTgt :
      let pc32 := core.pc &&& ~~~1#32
      let nextPc := pc32 + BitVec.ofNat 32 d.size
      let tgtPc := (pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
      let evalRegs := buildKrakenEvalRegs cid core shared (envs t0) d
      (picoAluEval (picoDecodeAll (picoLatchedWord cid shared pc32))
        (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 = 1#1 →
      NoQuantaRdAt cid shared tgtPc ∧
      (tgtPc.getLsbD 1 = true →
        NoQuantaRdWord (0#16 ++ (bioReadWord32 cid shared nextPc).extractLsb' 16 16))) :
    ∃ (k' tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k' tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let nextPc := pc32 + BitVec.ofNat 32 d.size
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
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
    rw [← hp.2.2.2.2.2.2.1]; dsimp only [picoEffectiveRd]; rw [hbr1]; rfl
  have ⟨q1, hstep1, hrm1, hcs1, hbr1', hsa1', hpc1, hnpc1, _, hop1, hop2, hall1, hdt1, hnqr1,
      hpa1, halign1⟩ :=
    ldRs1_step_to_exec_prefetch cid q core shared env hrm hcs hst hbr hpc hnpc hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb htrap0 hjalr0 hld0 hst0
  have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, sh1) := by
    rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1
  have hmeqSh1 : ∀ a, bioReadWord32 cid sh1 a = bioReadWord32 cid shared a :=
    fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a
  have hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc := by
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem (instrMemEqAt_of_all cid hmeqSh1 nextPc)]; exact hnqrNext
  have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2]; exact hbr1
  have himm1 : q1.core.dec.decoded_imm = (picoDecodeAll w).decoded_imm := hall1.2.2.2.1
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1, hlui0, hr1Eq]; rfl
  have hop2Eq : q1.core.exec.reg_op2 = evalRegs.get rs2 := by
    rw [hop2, hlui0, himm0, hsh0, hr2Eq]; rfl
  have haluEq : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
      (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 := by
    rw [picoAluEval_of_decAll hall1, hop1Eq, hop2Eq]
  have hnqrTgtSh1 :
      (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 = 1#1 →
      NoQuantaRdAt cid sh1 ((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32) ∧
      (((pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32).getLsbD 1 = true →
        NoQuantaRdWord (0#16 ++ (bioReadWord32 cid sh1 nextPc).extractLsb' 16 16)) := by
    intro htk
    rw [haluEq] at htk
    have ⟨h1, h2⟩ := hnqrTgt htk
    rw [himm]
    refine ⟨?_, ?_⟩
    · dsimp only [NoQuantaRdAt] at h1 ⊢
      rw [picoLatchedWord_eq_of_mem (instrMemEqAt_of_all cid hmeqSh1 _)]; exact h1
    · intro hp1; rw [hmeqSh1]; exact h2 hp1
  obtain ⟨k2, hk2, q', hrun2, hcb2⟩ := exec_branch_to_fetchWait_stream cid q1 core sh1 envs readys
    (t0 + 1) hlive pc32 nextPc w heven0 hevenNext hrm1 hcs1 hbr1' (hsa1'.trans hsa) hpc1 hnpc1
    hall1 hisBr1 hdt1 hnqr1 hpa1 halign1 hnqrNextSh1 hnqrTgtSh1
  have hdp : execBioDatapath cid sh1 evalRegs pc32 d =
      some (if (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 !=
        0#1
            then (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32 else nextPc, none, sh1) := by
    dsimp only [execBioDatapath]
    rw [hrdNone, datapath_branch cid sh1 evalRegs pc32 d.size hop himm hfl, hnpcMask]
  have hstepEnv : ({ clkCount := (envs t0).clkCount, quantum := (envs t0).quantum } : BioCoreEnv) =
      env := rfl
  refine ⟨1 + k2, t0, t0, q', ?_⟩
  dsimp only; rw [hstepEnv]
  dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]; dsimp only; rw [hcrb]; dsimp only; rw [hdp, hrdNone]; dsimp only
  refine ⟨streamStepContract_of_ldRs1 htrap hcs (by omega) (Nat.le_refl _) (by omega) trivial
    (by rintro ⟨_, h | h⟩ <;> cases h), ?_, .clean rfl rfl ?_⟩
  · rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hrun2
  · rw [haluEq, himm1] at hcb2
    have hcoreEq : ({ core with pc := if ((picoAluEval (picoDecodeAll w) (evalRegs.get rs1)
          (evalRegs.get rs2)).alu_out_0 != 0#1) = true then
          (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32 else nextPc } : BioCoreState) =
        { pc := if ((picoAluEval (picoDecodeAll w) (evalRegs.get rs1)
            (evalRegs.get rs2)).alu_out_0 != 0#1) = true then
            (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32 else nextPc
        , regs := core.regs, gpioMask := core.gpioMask, eventMask := core.eventMask
        , trapped := false, pendingWb := none } := by
      cases core; simp at htrap hpwb ⊢; exact ⟨htrap, hpwb⟩
    rw [hcoreEq] at hcb2; exact hcb2

/-- Backwards-compatible projection of `branch_refines_stepCore_stream_explicit`. -/
theorem branch_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) {d : DecodedBioInstr}
    {k : PicoBranchKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1)
    (hsa : q.core.exec.latched_stalu = 0#1)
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
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hcrb : checkReadBlock core shared (envs t0) d = none)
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
    (hst0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hbr1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hfl : PicoBranchFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k)
    (hnqrTgt :
      let pc32 := core.pc &&& ~~~1#32
      let nextPc := pc32 + BitVec.ofNat 32 d.size
      let tgtPc := (pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
      let evalRegs := buildKrakenEvalRegs cid core shared (envs t0) d
      (picoAluEval (picoDecodeAll (picoLatchedWord cid shared pc32))
        (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 = 1#1 →
      NoQuantaRdAt cid shared tgtPc ∧
      (tgtPc.getLsbD 1 = true →
        NoQuantaRdWord (0#16 ++ (bioReadWord32 cid shared nextPc).extractLsb' 16 16))) :
    ∃ (k' tRd tWb : Nat) (q' : PicoRv32State),
      k' ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k' ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k' = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k', tRd, tWb, q', hc, hrun, hrel⟩ :=
    branch_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap hpwb hrm
      hcs hst hsa hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec
      href hnqrNext hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr1 hfl
      hnqrTgt
  exact ⟨k', tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
