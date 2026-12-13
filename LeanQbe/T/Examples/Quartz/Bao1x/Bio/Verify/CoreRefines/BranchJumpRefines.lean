/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.AluRefines

/-!
# M3 Shard 2: Jumps & Conditional Branches Refinement (`BranchJumpRefines`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.BranchJumpRefines`)

Proves single-instruction multi-cycle refinement for all control-flow instructions (both 32-bit
RV32I and 16-bit RV32C):
1. `JAL` / `C.JAL` / `C.J` (`jal_refines_stepCore`, from `CleanBoundary.readyJal`, including
   writeback-blocked `rd ∈ x16..x20` freeze).
2. `JALR` / `C.JR` / `C.JALR` (`jalr_refines_stepCore`, from `CleanBoundary.readyLdRs1`,
   including volatile/pure writeback stalls via `FetchWbState.jalr`).
3. `BEQ` / `BNE` / `BLT` / `BGE` / `BLTU` / `BGEU` / `C.BEQZ` / `C.BNEZ`
   (`branch_refines_stepCore`, covering both taken and untaken, and both single-cycle and
   2-cycle unaligned-32-bit sequential prefetch).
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

/-! ## 1. `JAL` / `C.JAL` / `C.J` Refinement (`jal_refines_stepCore`) -/

private theorem bioFifoRdMask_ren_false {d : DecodedBioInstr}
    (h1 : d.ren1 = false) (h2 : d.ren2 = false) :
    bioFifoRdMask d = 0#4 := by
  dsimp only [bioFifoRdMask]
  rw [h1, h2]
  have hm1 : (match d.raddr1 with
      | .x16 => if false = true then 1#4 else 0#4
      | .x17 => if false = true then 2#4 else 0#4
      | .x18 => if false = true then 4#4 else 0#4
      | .x19 => if false = true then 8#4 else 0#4
      | _ => 0#4) = 0#4 := by
    cases d.raddr1 <;> rfl
  cases d.raddr1 <;> cases d.raddr2 <;> decide

private theorem jal_no_read_effects (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) {d : DecodedBioInstr} {w : BitVec 32} {rd : Reg} {imm64 : Int64}
    (hbd : bioDecode (w.extractLsb' 0 16) w = some d)
    (hop : d.instr.op = .JAL rd (.int64 imm64))
    (href : bioRefinableInstr d = true) :
    bioFifoRdMask d = 0#4 ∧
    checkReadBlock core shared env d = none ∧
    hasSideEffectOrVolatileRead d = false ∧
    d.rd = (if rd == .x0 then none else some rd) := by
  have hpx := picoDecode_exact w
  dsimp only [PicoDecodeExact] at hpx
  rw [hbd] at hpx
  rcases hpx with ⟨hports, hspec⟩
  have hjal1 : (picoDecodeAll w).flow.instr_jal = 1#1 := by
    cases hspec with
    | jal _ _ _ _ _ h => exact h
    | lui _ _ h _ _ _ _ _ _ _ _ _ _ | auipc _ _ h _ _ _ _ _ _ _ _ _ _ _
    | jalr _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ | fence _ _ h _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h; cases h
    | branch k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | load k _ _ _ h _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | store k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | aluImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | shiftImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | aluReg k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | mul k _ _ _ h _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
  have hren1 : d.ren1 = false := by
    have h := hports.2.2.2.2.1; rw [hjal1] at h; exact h.symm
  have hren2 : d.ren2 = false := by
    dsimp only [bioDecode] at hbd
    cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
      | none => rw [hd] at hbd; cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd; dsimp only at hop ⊢; rw [hop]; rfl
    · simp only [↓reduceIte] at hbd
      cases hd : decode32 .RV32 w with
      | none => rw [hd] at hbd; cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd; dsimp only at hop ⊢; rw [hop]; rfl
  have hmask : bioFifoRdMask d = 0#4 := bioFifoRdMask_ren_false hren1 hren2
  have hnq : bioQuantaRd d = false := by
    dsimp only [bioRefinableInstr] at href
    revert href; cases bioQuantaRd d <;> simp
  have hev : bioEventRd d = false := by dsimp only [bioEventRd]; rw [hren1, hren2]; rfl
  have hcrb : checkReadBlock core shared env d = none := by
    dsimp only [checkReadBlock, firstEmptyFifo]
    rw [hnq, hmask, hev]; simp
  have hpure : hasSideEffectOrVolatileRead d = false := by
    dsimp only [hasSideEffectOrVolatileRead]
    rw [hop, hmask, hev]; rfl
  have hrdEq : d.rd = (if rd == .x0 then none else some rd) := by
    dsimp only [bioDecode] at hbd
    cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) <;> rw [h32] at hbd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      cases hd : decode16 .RV32 (w.extractLsb' 0 16) with
      | none => rw [hd] at hbd; cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd; dsimp only at hop ⊢; rw [hop]; rfl
    · simp only [↓reduceIte] at hbd
      cases hd : decode32 .RV32 w with
      | none => rw [hd] at hbd; cases hbd
      | some ins =>
        rw [hd] at hbd
        cases hs : isBioSupportedOp ins.op <;> simp [hs] at hbd
        subst hbd; dsimp only at hop ⊢; rw [hop]; rfl
  exact ⟨hmask, hcrb, hpure, hrdEq⟩

/-- Stream single-instruction refinement for `JAL` / `C.JAL` / `C.J` from `CleanBoundary.readyJal`
under arbitrary `(envs, readys)` (`mem_valid = 0#1` on `FetchWbState.jal`). -/
theorem jal_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hbr : q.core.exec.latched_branch = 1#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hop : d.instr.op = .JAL rd (.int64 imm64))
    (hwb : FetchWbState cid shared q rd
      (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32)
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (href : bioRefinableInstr d = true) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let linkPc := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let tgtPc := (pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have ⟨hmask, hcrb, hpure, hrdEq⟩ := jal_no_read_effects core shared env hbd hop href
  have hpx := picoDecode_exact w
  dsimp only [PicoDecodeExact] at hpx
  rw [hbd] at hpx
  rcases hpx with ⟨_, hspec⟩
  have himm : ((picoDecodeAll w).decoded_imm_j_hi ++ 0#1 : BitVec 32) =
      imm64.toBitVec.setWidth 32 := by
    cases hspec with
    | jal rd' imm' hop' _ himm' _ =>
      rw [hop] at hop'; cases hop'; exact himm'
    | lui _ _ h _ _ _ _ _ _ _ _ _ _ | auipc _ _ h _ _ _ _ _ _ _ _ _ _ _
    | jalr _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ | fence _ _ h _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at h; cases h
    | branch k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | load k _ _ _ h _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | store k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | aluImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | shiftImm k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | aluReg k _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
    | mul k _ _ _ h _ _ _ _ _ _ _ _ => rw [hop] at h; cases k <;> cases h
  have hdp : execBioDatapath cid shared (buildKrakenEvalRegs cid core shared env d) pc32 d =
      some (tgtPc, d.rd.map (fun _ => linkPc), shared) := by
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_jal cid shared _ pc32 d.size hop himm, himm]
  have hvac : q.core.exec.latched_branch = 0#1 → NoQuantaRdAt cid shared tgtPc := fun h0 =>
    absurd (hbr.symm.trans h0) (by decide)
  have hstepEnv : ({ clkCount := (envs t0).clkCount, quantum := (envs t0).quantum } : BioCoreEnv) =
      env := rfl
  refine ⟨1, t0, t0, ?_⟩
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have hrdN : d.rd = none := hrdEq
    have ⟨q', hstep, hcb⟩ := fetchWb_commit_any_mr cid q core shared env (readys t0) .x0 linkPc
      tgtPc hrm hcs hnqr hwb hvac rfl
    refine ⟨q', ?_⟩
    dsimp only
    rw [hstepEnv]
    dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]; dsimp only; rw [hcrb]; dsimp only
    rw [hmask, popMaskedFifos_zero, hdp, hrdN]; dsimp only
    refine ⟨streamStepContract_of_one trivial, hstep, .clean rfl rfl ?_⟩
    have hcoreEq : ({ (applyDeviceWrite core shared .x0 linkPc).1 with
          pc := tgtPc, pendingWb := none } : BioCoreState) =
          { pc := tgtPc, regs := core.regs, gpioMask := core.gpioMask,
            eventMask := core.eventMask, trapped := false, pendingWb := none } := by
      cases core; simp [applyDeviceWrite] at htrap hpwb ⊢; exact htrap
    have hcb' : CleanBoundary cid q'
        { (applyDeviceWrite core shared .x0 linkPc).1 with pc := tgtPc, pendingWb := none }
        (applyDeviceWrite core shared .x0 linkPc).2 := hcb
    rw [hcoreEq] at hcb'; exact hcb'
  · have hbeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hrdS : d.rd = some rd := by rw [hrdEq, hbeq]; rfl
    cases hwbBlk : checkWriteBlock shared env rd with
    | none =>
      have ⟨q', hstep, hcb⟩ := fetchWb_commit_any_mr cid q core shared env (readys t0) rd linkPc
        tgtPc hrm hcs hnqr hwb hvac hwbBlk
      have htr1 : (applyDeviceWrite core shared rd linkPc).1.trapped = false := by
        cases rd <;> simpa [applyDeviceWrite] using htrap
      have hpwb1 : (applyDeviceWrite core shared rd linkPc).1.pendingWb = none := by
        cases rd <;> simpa [applyDeviceWrite] using hpwb
      refine ⟨q', ?_⟩
      dsimp only; rw [hstepEnv]
      dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdec]; dsimp only; rw [hcrb]; dsimp only
      rw [hmask, popMaskedFifos_zero, hdp, hrdS]; dsimp only [Option.map]; rw [hwbBlk]; dsimp only
      refine ⟨streamStepContract_of_one trivial, hstep, .clean htr1 hpwb1 ?_⟩
      have hcoreEq : ({ (applyDeviceWrite core shared rd linkPc).1 with
            pc := tgtPc, pendingWb := none } : BioCoreState) =
            { (applyDeviceWrite core shared rd linkPc).1 with pc := tgtPc } := by
        cases h1 : (applyDeviceWrite core shared rd linkPc).1
        rw [h1] at hpwb1; dsimp only at hpwb1; simp [hpwb1]
      have hcb' : CleanBoundary cid q'
          { (applyDeviceWrite core shared rd linkPc).1 with pc := tgtPc, pendingWb := none }
          (applyDeviceWrite core shared rd linkPc).2 := hcb
      rw [hcoreEq] at hcb'; exact hcb'
    | some reason =>
      have hfrz := fetchWb_blocked_freeze cid q shared env (readys t0) rd linkPc tgtPc hcs hnqr
        hwb hwbBlk
      refine ⟨q, ?_⟩
      dsimp only; rw [hstepEnv]
      dsimp only [stepCore]; rw [htrap, hpwb]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdec]; dsimp only; rw [hcrb]; dsimp only
      rw [hmask, popMaskedFifos_zero, hdp, hrdS]; dsimp only [Option.map]; rw [hwbBlk]; dsimp only
      rw [hpure]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨streamStepContract_of_one
        (blockBoundaryPost_of_checkWriteBlock hwbBlk ⟨hcs, Or.inr hbr⟩),
        hfrz, .clean htrap hpwb (.readyJal hrm hcs hbr hnqr hdec hop hwb)⟩

/-- Backwards-compatible projection of `jal_refines_stepCore_stream_explicit`. -/
theorem jal_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hbr : q.core.exec.latched_branch = 1#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hop : d.instr.op = .JAL rd (.int64 imm64))
    (hwb : FetchWbState cid shared q rd
      (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32)
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (href : bioRefinableInstr d = true) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    jal_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs hbr
      hnqr hdec hop hwb href
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Single-instruction refinement for `JAL` / `C.JAL` / `C.J` from `CleanBoundary.readyJal`
(constant-environment, zero-wait-state specialization of `jal_refines_stepCore_stream`). -/
theorem jal_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    {d : DecodedBioInstr} {rd : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hbr : q.core.exec.latched_branch = 1#1)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hop : d.instr.op = .JAL rd (.int64 imm64))
    (hwb : FetchWbState cid shared q rd
      (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32)
      (((core.pc &&& ~~~1#32) + imm64.toBitVec.setWidth 32) &&& ~~~1#32))
    (href : bioRefinableInstr d = true) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    jal_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hbr hnqr hdec hop hwb href
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-! ## 2. `JALR` / `C.JR` / `C.JALR` Refinement (`jalr_refines_stepCore`) -/

private theorem mem_idle_noop (m : PicoMemState) (nextPcHi : BitVec 31) (op1 op2 rdata : BitVec 32)
    (nws : BitVec 2)
    (hst : m.mem_state = 0#2) (hval : m.mem_valid = 0#1)
    (hpr : m.mem_do_prefetch = 0#1) (hri : m.mem_do_rinst = 0#1)
    (hrd : m.mem_do_rdata = 0#1) (hwr : m.mem_do_wdata = 0#1)
    (hsec : m.mem_la_secondword = 0#1) (hlmv : m.last_mem_valid = 0#1)
    (hcl : PhwClean m) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧ mc.mem_xfer = 0#1 ∧
    m'.mem_state = 0#2 ∧ m'.mem_valid = 0#1 ∧
    m'.mem_do_prefetch = 0#1 ∧ m'.mem_do_rinst = 0#1 ∧
    m'.mem_do_rdata = 0#1 ∧ m'.mem_do_wdata = 0#1 ∧
    m'.mem_la_secondword = 0#1 ∧ m'.last_mem_valid = 0#1 ∧
    PhwClean m' := by
  dsimp only
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]; dsimp only [memCombEval]
    rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, hc3, ?_⟩
  dsimp only [stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
    bv1_ofBool_f, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.and_false, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  exact Or.inr rfl

/-- Stream single-instruction refinement for `JALR` / `C.JR` / `C.JALR` from
`CleanBoundary.readyLdRs1` under arbitrary `(envs, readys)` (`mem_valid = 0#1` across all 3
cycles). -/
theorem jalr_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (_hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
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
    (hop : d.instr.op = .JALR rd rs1 (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      1#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himmC : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
        1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  let env := envs t0
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord cid shared pc32
  let sh1 := popMaskedFifos shared (bioFifoRdMask d)
  let evalRegs := buildKrakenEvalRegs cid core shared env d
  have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
    rw [bioDecode_picoLatchedWord]; exact hdec
  have heven0 : pc32.getLsbD 0 = false := bv32_mask_even_lsb0 core.pc
  have hst0 := (picoDecodeAll_stage1_disjoint w).2.1 himmC
  have hrdEq := alu_rd_match hbd hrdDec hbr0 hst0
  have hr1Eq : d.raddr1 = rs1 := by
    have hp := picoDecode_ports_eq w hbd
    rw [← hp.2.2.1, hrs1, reg_ofBitVec5_toBitVec5]
  have ⟨hd_rd, _, _, hd_imm, hd_fl, hd_lui, hd_ld, _, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have htrap0q : instrTrapEval q.core.dec = 0#1 := hd_trap.trans htrap0
  have hjalr1q : q.core.dec.flow.instr_jalr = 1#1 := by rw [hd_fl]; exact hjalr1
  have hlui0q : q.core.dec.cls.is_lui_auipc_jal = 0#1 := hd_lui.trans hlui0
  have hld0q : q.core.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 := hd_ld.trans hld0
  have himmCq : q.core.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 := hd_immC.trans himmC
  have hsh0q : q.core.dec.cls.is_slli_srli_srai = 0#1 := hd_shC.trans hsh0
  have hpr0 : q.core.mem.mem_do_prefetch = 0#1 := by rw [hpr, hjalr1q]; rfl
  -- Cycle 1: `ld_rs1` → `exec` with memory interface completely idle
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked cid q core shared env hrm hcs hmval hs2 hnoj hdec
    href hcrb
  have ⟨_, _, _, _, _, hr1Val, _, _⟩ :=
    ldRs1_regs_and_stall cid q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, hpc1, _, hop1_1, hop2_1,
    _, hlb1, hrd1, hcm1, _, _, _, _, hdec1, _, hmem1⟩
  have hnoop1 := mem_idle_noop q.core.mem
    (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    q.core.exec.reg_op1 q.core.exec.reg_op2 (mkPicoCoreIn cid q shared env true).mem_rdata
    q.core.mem.mem_wordsize hmst hmval hpr0 hri hmrd hmwr hsec hlmv hphw.1.1
  dsimp only at hnoop1
  rcases hnoop1 with ⟨hmc1Done, _, hm1st, hm1val, hm1pr, hm1ri, hm1rd, hm1wr, hm1sec, hm1lmv, hm1cl⟩
  have hmc1Done' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
    rw [hbr, bv1_ofBool_t]; exact hmc1Done
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
  have hrm1 : RegsAndMulInv q1 core := by
    refine ⟨by rw [hregs1]; exact hrm.1, by rw [hregs1]; exact hrm.2.1,
      by rw [hregs1]; exact hrm.2.2.1, hpm1, htr1, ?_, htc1, hto1⟩
    rw [hpv1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q]; exact hrm.2.2.2.2.2.1
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateExec := by
    rw [hcs1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hlui0q, hld0q, himmCq]; rfl
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1_1]; dsimp only [fsmLdRs1Eval]; rw [htrap0q, hlui0q, hr1Val, hr1Eq]; rfl
  have hop2Eq : q1.core.exec.reg_op2 = (picoDecodeAll w).decoded_imm := by
    rw [hop2_1]; dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hld0q, himmCq, hsh0q, hd_imm]; rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]; rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q1]; rw [hdec1]; dsimp only [stepDecodeEval]; simp [hri]
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hmem1Eq : q1.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata
      , mem := q.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }
      , next_mem_wordsize := q.core.mem.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q1]; rw [hmem1, hmc1Done']
    have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 →
        inp.dec.cls.is_lui_auipc_jal = 0#1 → inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
        inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 → inp.mem.mem_do_prefetch = 0#1 →
        (fsmLdRs1Eval inp).do_rinst = 0#1 := fun inp ht hlui hld himm hprI => by
      dsimp only [fsmLdRs1Eval]; rw [ht, hlui, hld, himm, hprI]; rfl
    rw [hdoR _ htrap0q hlui0q hld0q himmCq hpr0, hbr, hrm.2.2.2.2.1, bv1_ofBool_t, hpr0, hmrd, hmwr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  rw [← hmem1Eq] at hm1st hm1val hm1pr hm1ri hm1rd hm1wr hm1sec hm1lmv hm1cl
  -- Cycle 2: `exec` → `fetch` (`FetchWbState.jalr`)
  have ⟨_, _, _, hfrd2, _, _, _, hst2, hregs2, hshWr2⟩ :=
    nonFetchLdRs1_no_stall cid q1 sh1 env true (by rw [hcs1Eq]; decide) (by rw [hcs1Eq]; decide)
      hnqr1
  have hnowr2 : ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).2.mem_wstrb != 0#4 && true) =
      false := by
    dsimp only [picoRv32EvalStep]; simp [hm1val]
  have hstep2 : stepPicoCore cid q1 sh1 env true =
      ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1, sh1) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hst2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid sh1 _ true hnowr2, hfrd2, popMaskedFifos_zero, hshWr2]
  have hp2 := picoRv32EvalStep_exec_proj cid q1 sh1 env true hcs1Eq
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hpc2, _, _, _, _, halu2,
    hls2, hsa2, hlb2, hrd2, hcm2, hdec2, _, hmem2⟩
  have hbr0_1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hdec1All.2.2.2.2.2.2.2.2.2.2]; exact hbr0
  have hjalr1_1 : q1.core.dec.flow.instr_jalr = 1#1 := by
    rw [hdec1All.2.2.2.2.2.2.1]; exact hjalr1
  have hnoop2 := mem_idle_noop q1.core.mem
    (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
    q1.core.exec.reg_op1 q1.core.exec.reg_op2 (mkPicoCoreIn cid q1 sh1 env true).mem_rdata
    q1.core.mem.mem_wordsize hm1st hm1val hm1pr hm1ri hm1rd hm1wr hm1sec hm1lmv hm1cl
  dsimp only at hnoop2
  rcases hnoop2 with ⟨hmc2Done, _, hm2st, hm2val, hm2pr, hm2ri, hm2rd, hm2wr, hm2sec, hm2lmv, _⟩
  have hlb1Eq : q1.core.exec.latched_branch = 0#1 := hlb1.trans hbr
  have hmc2Done' : (memCombEval
      { resetn := 1#1, mem := q1.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
      , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
      , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }).mem_done = 0#1 := by
    rw [hlb1Eq, bv1_ofBool_t]; exact hmc2Done
  let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 sh1 env true)).1
  have hrm2 : RegsAndMulInv q2 core :=
    ⟨by rw [hregs2]; exact hrm1.1, by rw [hregs2]; exact hrm1.2.1,
      by rw [hregs2]; exact hrm1.2.2.1, hpm2, htr2, hpv2, htc2, hto2⟩
  have hcs2Eq : q2.core.exec.cpu_state = cpuStateFetch := by
    rw [hcs2]; dsimp only [fsmExecMemEval]; rw [hbr0_1]; rfl
  have hls2Eq : q2.core.exec.latched_store = 1#1 := by
    rw [hls2]; dsimp only [fsmExecMemEval]; rw [hbr0_1]; rfl
  have hlb2Eq : q2.core.exec.latched_branch = 1#1 := by
    rw [hlb2]; dsimp only [fsmExecMemEval]; rw [hbr0_1, hjalr1_1]; rfl
  have hsa2Eq : q2.core.exec.latched_stalu = 1#1 := by
    rw [hsa2]; dsimp only [fsmExecMemEval]; rw [hbr0_1]; rfl
  have hrd2Eq : q2.core.exec.latched_rd = rd.toBitVec5 := by
    rw [hrd2]; dsimp only [fsmExecMemEval]; rw [hbr0_1, hrd1, hrd, hd_rd, hrdDec]; rfl
  have hmem2Eq : q2.core.mem = stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1
      , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata
      , mem := q1.core.mem
      , mc := memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata := (mkPicoCoreIn cid q1 sh1 env true).mem_rdata }
      , next_mem_wordsize := q1.core.mem.mem_wordsize
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
    dsimp only [q2]; rw [hmem2, hmc2Done']
    have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
        (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]; rw [h]; rfl
    rw [hser _ hbr0_1, hlb1Eq, hrm1.2.2.2.2.1, bv1_ofBool_t, hm1pr, hm1ri, hm1rd, hm1wr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
  rw [← hmem2Eq] at hm2st hm2val hm2pr hm2ri hm2rd hm2wr hm2sec hm2lmv
  have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q2]; rw [hdec2]; dsimp only [stepDecodeEval, fsmExecMemEval]
    simp [hbr0_1, hm1ri]
  have hnqr2 : FetchNoQuantaRd q2.core.dec := by
    dsimp only [q2, FetchNoQuantaRd]; rw [hdec2]; dsimp only [stepDecodeEval]
    simp [hm1ri, hnqr1.1, hnqr1.2]
  let linkPc := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let tgtPc :=
    (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (picoDecodeAll w).decoded_imm).alu_out
    &&& ~~~1#32
  have hlink : (((q2.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
      (if q2.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) = linkPc := by
    rw [hpc2, hpc1, hpc, bv32_even_hi_lo heven0, hcm2, hcm1, hcm, nextPc_of_decStage2 hs2 hdec]
    exact (bv32_even_mask_eq (bv32_add_sz_even heven0 hbd)).symm
  have htgt : q2.core.exec.alu_out_q &&& ~~~1#32 = tgtPc := by
    rw [halu2, picoAluEval_of_decAll hdec1All, hop1Eq, hop2Eq]
  have hwb2 : FetchWbState cid sh1 q2 rd linkPc tgtPc :=
    .jalr hls2Eq hlb2Eq hsa2Eq hrd2Eq hlink htgt hm2st hm2val hm2ri hm2pr hm2rd hm2wr hm2sec hm2lmv
      hdt2
  have hstep1S : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, sh1) := by
    rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1
  have hstep2S : stepPicoCore cid q1 sh1 (envs (t0 + 1)) (readys (t0 + 1)) = (q2, sh1) := by
    rw [stepPicoCore_memReady_irrel cid q1 sh1 (envs (t0 + 1)) (readys (t0 + 1)) hm1val,
      stepPicoCore_env_irrel cid q1 sh1 (envs (t0 + 1)) env true
        (by rw [hcs1Eq]; decide) (Or.inl (by rw [hcs1Eq]; decide)) hnqr1]
    exact hstep2
  have hrun2 : runPicoCoreStream cid q shared envs readys t0 2 = (q2, sh1) := by
    change runPicoCoreStream cid q shared envs readys t0 (1 + 1) = (q2, sh1)
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]; exact hstep2S
  have hdpNow : execBioDatapath cid sh1 evalRegs pc32 d =
      some (tgtPc, d.rd.map (fun _ => linkPc), sh1) := by
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_jalr cid sh1 evalRegs pc32 d.size hop himm hadd hsub]
  have hrdMatch : (d.rd = none ∧ rd = .x0) ∨
      (d.rd = some rd ∧ d.rd.map (fun _ => linkPc) = some linkPc) := by
    cases rd with
    | x0 => exact Or.inl ⟨hrdEq, rfl⟩
    | _ =>
      have hne : d.rd = some _ := hrdEq
      exact Or.inr ⟨hne, by rw [hne]; rfl⟩
  have hnpcGuard : q2.core.exec.latched_branch = 0#1 →
      tgtPc = pc32 + BitVec.ofNat 32 d.size := fun h0 => absurd (hlb2Eq.symm.trans h0) (by decide)
  have hpureDp : d.rd = some rd → hasSideEffectOrVolatileRead d = false →
      ∀ (sh' : BioSharedState) (env' : BioCoreEnv),
        execBioDatapath cid sh' (buildKrakenEvalRegs cid core sh' env' d) pc32 d =
          some (tgtPc, some linkPc, sh') := by
    intro hrdS hpure sh' env'
    have hsrc1 : (opSrcRegs d.instr.op).1 = some rs1 := by rw [hop]; rfl
    have hnv : isVolatileOrSideEffectReg d.raddr1 = false := by
      rw [hr1Eq]; exact (src_nonVolatile_of_pure hpure).1 rs1 hsrc1
    have hget := evalRegs_get_eq_of_nonVolatile_r1 cid core sh' shared env' env hnv
    rw [hr1Eq] at hget
    dsimp only [execBioDatapath]
    rw [hrdEq, datapath_jalr cid sh' _ pc32 d.size hop himm hadd hsub, hget, ← hrdEq, hrdS]
    rfl
  obtain ⟨k, q', hk, _, hmid, hhi, hbp, hrun, hrel⟩ :=
    writeback_dispatch_stream_explicit cid q q2 core shared sh1 envs readys t0 t0 (by decide)
      (Nat.le_refl _) (by omega) htrap hpwb hdec href hcrb rfl hrun2 hrm2 hcs2Eq hnqr2 hwb2
      hdpNow hrdMatch hnpcGuard hnqrNext hpureDp
  exact ⟨k, t0, t0 + 2, q',
    streamStepContract_of_ldRs1 htrap hcs (by omega) hmid hhi hbp (fun _ => by omega), hrun, hrel⟩

/-- Backwards-compatible projection of `jalr_refines_stepCore_stream_explicit`. -/
theorem jalr_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (_hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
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
    (hop : d.instr.op = .JALR rd rs1 (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      1#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himmC : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
        1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel⟩ :=
    jalr_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs _hst
      hbr hpc hrd hcm hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext
      hcrb hop hrdDec hrs1 himm htrap0 hjalr1 hlui0 hld0 himmC hsh0 hbr0 hadd hsub
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel⟩

/-- Single-instruction refinement for `JALR` / `C.JR` / `C.JALR` from `CleanBoundary.readyLdRs1`
(constant-environment, zero-wait-state specialization of `jalr_refines_stepCore_stream`). -/
theorem jalr_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
    {rd rs1 : Reg} {imm64 : Int64}
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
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
    (hop : d.instr.op = .JALR rd rs1 (.int64 imm64))
    (hrdDec : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rd
      = rd.toBitVec5)
    (hrs1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_rs1
      = rs1.toBitVec5)
    (himm : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).decoded_imm
      = imm64.toBitVec.setWidth 32)
    (htrap0 : instrTrapEval (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) =
      0#1)
    (hjalr1 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).flow.instr_jalr =
      1#1)
    (hlui0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal = 0#1)
    (hld0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lb_lh_lw_lbu_lhu = 0#1)
    (himmC : (picoDecodeAll
      (picoLatchedWord cid shared
        (core.pc &&& ~~~1#32))).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
    (hsh0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_slli_srli_srai = 0#1)
    (hbr0 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hadd : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_lui_auipc_jal_jalr_addi_add_sub =
        1#1)
    (hsub : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).aluReg.instr_sub =
      0#1) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, _, _, q', hk, _, _, _, hrun, hrel⟩ :=
    jalr_refines_stepCore_stream cid q core shared (fun _ => env) (fun _ => true) 0
      htrap hpwb hrm hcs hst hbr hpc hrd hcm hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv
      hdt hphw hdec href hnqrNext hcrb hop hrdDec hrs1 himm htrap0 hjalr1 hlui0 hld0 himmC hsh0
      hbr0 hadd hsub
  rw [runPicoCoreStream_const_true] at hrun
  exact ⟨k, hk, q', hrun, hrel⟩

/-! ## 3. Conditional Branch Refinement (`branch_refines_stepCore`) -/

theorem bv32_bit1_extract_br (pc : BitVec 32) :
    ((pc.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc.getLsbD 1 := by
  rw [extract_extract pc (by decide), QuartzSimp.bv1_extract_eq_ofBool,
    QuartzSimp.bv1_ofBool_ne_zero]

theorem bv32_extract_hi30_app_lit_br (pc : BitVec 32) :
    (BitVec.extractLsb' 1 30 (BitVec.extractLsb' 1 31 pc) ++ 0#2) = pc &&& ~~~3#32 := by
  have h := bv32_word_align_hi_eq pc
  have h0 : (0#1 : BitVec 1).setWidth 30 = 0#30 := rfl
  rw [h0, BitVec.add_zero, BitVec.cast_eq] at h
  exact h

/-- Final 1-cycle commit of a taken branch in `cpuStateFetch` (`latched_store = 1`,
`latched_branch = 1`, `latched_stalu = 0`, `latched_rd = 0#5`, `reg_out = tgtRaw`): clears `phw`,
launches `fetching1` at `tgtPc = tgtRaw &&& ~~~1#32`, and lands in `CleanBoundary.fetchWait`. -/
theorem branch_taken_commit (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (tgtRaw : BitVec 32)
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
      stepPicoCore cid q shared env true = (q', shared) ∧
      CleanBoundary cid q' { core with pc := tgtPc } shared := by
  let tgtPc := tgtRaw &&& ~~~1#32
  have heven : tgtPc.getLsbD 0 = false := bv32_mask_even_lsb0 tgtRaw
  have hpcEq : tgtPc &&& ~~~1#32 = tgtPc := bv32_even_mask_eq heven
  have hpcHi : tgtRaw.extractLsb' 1 31 = tgtPc.extractLsb' 1 31 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [tgtPc, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    have hlt : 1 + i < 32 := by omega
    simp [hlt]
  have hbit1 := bv32_bit1_extract_br tgtPc
  let inp := mkPicoCoreIn cid q shared env true
  let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
  have hwen : wb.cpuregs_wen = 0#1 := by dsimp only [wb, wbCombEval]; rw [hrd]; simp
  have hr1 : wb.cpuregs_ren1 = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateFetch, cpuStateLdRs1]
  have hr2 : wb.cpuregs_ren2 = 0#1 := by
    dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateFetch, cpuStateLdRs1]
  let regsIn : PicoRegsBioIn :=
    { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1, ren2 := wb.cpuregs_ren2
    , waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1, raddr2 := wb.cpuregs_raddr2
    , wdata := wb.cpuregs_wdata, regfifo_rdata_0 := inp.regfifo_rdata_0
    , regfifo_rdata_1 := inp.regfifo_rdata_1, regfifo_rdata_2 := inp.regfifo_rdata_2
    , regfifo_rdata_3 := inp.regfifo_rdata_3, gpio_pins := inp.gpio_pins
    , aggregated_events := inp.aggregated_events, core_id := inp.core_id
    , clk_count := inp.clk_count }
  have ⟨hfr, hfw, hqh, hse⟩ := hwCoreStall_wen_zero_ren_zero q.cpuregs regsIn hwen hr1 hr2
    (bv6_ne20_of_bv5_ne20 hnqr.1) (bv6_ne20_of_bv5_ne20 hnqr.2)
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
    dsimp only [picoRv32EvalStep]; simp [hmval]
  have hregs' : (picoRv32EvalStep q inp).1.cpuregs = q.cpuregs :=
    picoRegsBioEvalNext_wen_zero q.cpuregs regsIn rfl hwen
  have hfr' : (picoRv32EvalStep q inp).2.regfifo_rd = 0#4 := hfr
  have hstep : stepPicoCore cid q shared env true = ((picoRv32EvalStep q inp).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfr', popMaskedFifos_zero,
      applyHwWriteOutputsFromCore_eq_regsOut]
    exact congrArg (Prod.mk _) (applyHwWriteOutputs_wen_zero shared q.cpuregs regsIn hwen)
  have hp := picoRv32EvalStep_fetch_proj cid q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hls', hlb', _, hnpc', _, _,
    hpcpi', hdec', hmem'⟩
  have hwb_np : (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
      tgtPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hls, hlb, hrout, hpcHi]; rfl
  let mc := memCombEval
    { resetn := 1#1, mem := q.core.mem
    , next_pc_hi :=
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
    , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
    , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }
  have hmc : mc.clear_prefetched_high_word = 1#1 ∧
      mc.mem_la_firstword = BitVec.ofBool (tgtPc.getLsbD 1) ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 1#1 ∧ mc.mem_la_write = 0#1 ∧
      mc.mem_la_addr = tgtPc &&& ~~~3#32 := by
    dsimp only [mc, memCombEval]
    simp [hwb_np, hlb, hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv, hbit1,
      bv32_extract_hi30_app_lit_br]
  rcases hmc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  dsimp only [mc] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  let q' := (picoRv32EvalStep q inp).1
  refine ⟨q', hstep, .fetchWait ⟨by rw [hregs']; exact hrm.1, by rw [hregs']; exact hrm.2.1,
      by rw [hregs']; exact hrm.2.2.1, hpm', htr', hpv', htc', hto'⟩ ?_ hls' ?_ ?_ ?_ ?_⟩
  · rw [hcs']; dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
  · rw [hlb']; dsimp only [fsmFetchEval]; rw [hdt]; rfl
  · rw [hnpc']; dsimp only [fsmFetchEval]
    have hmask : (0xfffffffe#32 : BitVec 32) = ~~~1#32 := by decide
    simp only [hdt, hls, hlb, hsa, hrout, hmask, QuartzSimp.bv1_one_ne_zero,
      QuartzSimp.bv1_zero_ne_zero, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hpcEq]
  · dsimp only [q', inp]; rw [hmem', hdec', hpcpi', hpcEq]
    dsimp only [fsmFetchEval, stepMemIfEval, stepDecodeEval]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    simp only [hlb, hmst, hmval, hri, hpr, hmrd, hmwr, hsec, hlmv, hdt, hrm.2.2.2.2.1,
      bv1_ofBool_f, bv1_ofBool_t, bv2_eq_00, QuartzSimp.bv1_one_ne_zero,
      QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .fetching1 rfl rfl rfl rfl rfl rfl rfl rfl (bv32_extract_align4_hi tgtPc) rfl
      (Or.inl rfl) (fun _ => rfl)
  · dsimp only [q', inp]; rw [hdec']
    dsimp only [FetchNoQuantaRd, stepDecodeEval]
    simp only [hc4]
    simp only [hri, bv1_ofBool_f, QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact hnqr

/-- Single-cycle `cpuStateExec` step for a conditional branch (`latched_branch = 0#1`) when
`mem_prefetch_step` reaches `mem_done = 1#1` (`memReady = true`): either finishes untaken directly
into `CleanBoundary.fetchWait` at `nextPc`, or transitions taken into `cpuStateFetch` ready for
`branch_taken_commit`. -/
theorem exec_branch_done_step_one (cid : CoreId) (q0 : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 nextPc w : BitVec 32)
    (heven0 : pc32.getLsbD 0 = false) (hevenNext : nextPc.getLsbD 0 = false)
    (hrm0 : RegsAndMulInv q0 core)
    (hcs0 : q0.core.exec.cpu_state = cpuStateExec)
    (hbr0 : q0.core.exec.latched_branch = 0#1)
    (hsa0 : q0.core.exec.latched_stalu = 0#1)
    (hpc0 : q0.core.exec.reg_pc_hi = pc32.extractLsb' 1 31)
    (hnpc0 : q0.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31)
    (hall0 : DecAllAgrees q0.core.dec w)
    (hisBr0 : q0.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hpa0 : PrefetchActive cid shared nextPc q0.core.mem)
    (hnqrNext : NoQuantaRdAt cid shared nextPc)
    (hmd1 : (memCombEval
      { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
      , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
      , latched_branch := 0#1, mem_ready := 1#1
      , mem_rdata := bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
      }).mem_done = 1#1) :
    let alu0 := (picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0
    let tgtRaw := pc32 + (picoDecodeAll w).decoded_imm
    ∃ q1 : PicoRv32State,
      stepPicoCore cid q0 shared env true = (q1, shared) ∧
      (alu0 = 0#1 → CleanBoundary cid q1 { core with pc := nextPc } shared) ∧
      (alu0 = 1#1 →
        RegsAndMulInv q1 core ∧ q1.core.exec.cpu_state = cpuStateFetch ∧
        q1.core.exec.latched_store = 1#1 ∧ q1.core.exec.latched_branch = 1#1 ∧
        q1.core.exec.latched_stalu = 0#1 ∧ q1.core.exec.latched_rd = 0#5 ∧
        q1.core.exec.reg_out = tgtRaw ∧ q1.core.mem.mem_state = 0#2 ∧
        q1.core.mem.mem_valid = 0#1 ∧ q1.core.mem.mem_do_rinst = 1#1 ∧
        q1.core.mem.mem_do_prefetch = 0#1 ∧ q1.core.mem.mem_do_rdata = 0#1 ∧
        q1.core.mem.mem_do_wdata = 0#1 ∧ q1.core.mem.mem_la_secondword = 0#1 ∧
        q1.core.mem.last_mem_valid = 0#1 ∧ q1.core.dec.decoder_trigger = 0#1 ∧
        FetchNoQuantaRd q1.core.dec) := by
  have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
    nonFetchLdRs1_no_stall cid q0 shared env true (by rw [hcs0]; decide) (by rw [hcs0]; decide)
      hnqr0
  have hnowr := hpa0.no_bus_write (q := q0) (inp := mkPicoCoreIn cid q0 shared env true) true
  have hstep1 : stepPicoCore cid q0 shared env true =
      ((picoRv32EvalStep q0 (mkPicoCoreIn cid q0 shared env true)).1, shared) := by
    rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
  have hp := picoRv32EvalStep_exec_proj cid q0 shared env true hcs0
    hrm0.2.2.2.2.2.1 hrm0.2.2.2.2.2.2.1 hrm0.2.2.2.1
  rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', _, hnpc', _, _, hrout', _,
    hls', hsa', hlb', hrd', _, hdec', hpcpi', hmem'⟩
  have hwb_np :
    (wbCombEval { resetn := 1#1, exec := q0.core.exec, dec := q0.core.dec }).next_pc_hi =
      nextPc.extractLsb' 1 31 := by
    dsimp only [wbCombEval]; rw [hbr0, hnpc0]; simp
  have hrdata : (mkPicoCoreIn cid q0 shared env true).mem_rdata =
      bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
  have ⟨_, hri1, _, _⟩ := hpa0.mem_flags
  let q1 := (picoRv32EvalStep q0 (mkPicoCoreIn cid q0 shared env true)).1
  have hrm1 : RegsAndMulInv q1 core :=
    ⟨by rw [hregs']; exact hrm0.1, by rw [hregs']; exact hrm0.2.1,
      by rw [hregs']; exact hrm0.2.2.1, hpm', htr', hpv', htc', hto'⟩
  have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
    rw [hcs']; dsimp only [fsmExecMemEval]
    rw [hisBr0, hwb_np, hbr0, bv1_ofBool_t, hrdata, hmd1]; rfl
  have hps_base := mem_prefetch_step cid shared nextPc q0.core.mem q0.core.exec.reg_op1
    q0.core.exec.reg_op2 q0.core.mem.mem_wordsize 0#1
    (BitVec.ofBool
      ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 != 0#1))
    0#1 0#1 hevenNext hpa0
  dsimp only at hps_base
  cases hps_base with
  | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmd1) (by decide)
  | done hdone _ hrlat hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hmrq hmphw =>
    have hdec1S1 : DecStage1Agrees q1.core.dec (picoLatchedWord cid shared nextPc) := by
      dsimp only [q1]; rw [hdec', hwb_np, hbr0, bv1_ofBool_t, hrdata, ← hrlat]
      exact stepDecodeEval_stage1_agrees _ rfl (by dsimp only; rw [hri1, hdone]; rfl)
    have hnqr1 : FetchNoQuantaRd q1.core.dec :=
      dec_raddr_ne_20_of_stage1 hdec1S1 hnqrNext.1 hnqrNext.2
    refine ⟨q1, hstep1, ?_, ?_⟩
    · intro htk0
      have hls1 : q1.core.exec.latched_store = 0#1 := by
        rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk0]; rfl
      have hlb1 : q1.core.exec.latched_branch = 0#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk0]; rfl
      have hdt1 : q1.core.dec.decoder_trigger = 1#1 := by
        dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
        rw [hisBr0, htk0, hwb_np, hbr0, bv1_ofBool_t, hrdata, hri1, hdone]; rfl
      have hdpt1 : q1.core.dec.decoder_pseudo_trigger = 0#1 := by
        dsimp only [q1]; rw [hdec']; rfl
      have hmem1Eq : q1.core.mem = stepMemIfEval
          { resetn := 1#1, trap := 0#1, mem_ready := 1#1
          , mem_rdata :=
            bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          , mem := q0.core.mem
          , mc := memCombEval
              { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
              , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
              , latched_branch := 0#1, mem_ready := 1#1
              , mem_rdata :=
                bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
          , next_mem_wordsize := q0.core.mem.mem_wordsize
          , next_mem_do_prefetch := 0#1
          , next_mem_do_rinst := BitVec.ofBool
              ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 != 0#1)
          , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
        dsimp only [q1]; rw [hmem', hwb_np, hbr0, bv1_ofBool_t, hrdata, hrm0.2.2.2.2.1]
        have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
            inp.alu_out_0 = 0#1 → (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp hb ha => by
          dsimp only [fsmExecMemEval]; rw [hb, ha]; rfl
        rw [hser _ hisBr0 htk0, hdone, htk0]
        simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true,
          ↓reduceIte, bv1_ofBool_f]
      have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
      refine .fetchWait hrm1 hcs1 hls1 hlb1 (by dsimp only; rw [hpcEq]; exact hnpc'.trans hnpc0)
        ?_ hnqr1
      dsimp only; rw [hpcEq]
      rw [← hmem1Eq] at hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hmrq hmphw
      rw [htk0] at hmri
      exact .prefetchedStage1 hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hdt1 hdpt1
        hmrq hdec1S1 hmphw
    · intro htk1
      have hls1 : q1.core.exec.latched_store = 1#1 := by
        rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk1]; rfl
      have hlb1 : q1.core.exec.latched_branch = 1#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk1]; rfl
      have hsa1 : q1.core.exec.latched_stalu = 0#1 := by
        rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr0, hsa0]; rfl
      have hrd1 : q1.core.exec.latched_rd = 0#5 := by
        rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr0]; rfl
      have hrout1 : q1.core.exec.reg_out = pc32 + (picoDecodeAll w).decoded_imm := by
        rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc0, bv32_even_hi_lo heven0, hall0.2.2.2.1]
      have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
        dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
        rw [hisBr0, htk1]; rfl
      have hmem1Eq : q1.core.mem = stepMemIfEval
          { resetn := 1#1, trap := 0#1, mem_ready := 1#1
          , mem_rdata :=
            bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          , mem := q0.core.mem
          , mc := memCombEval
              { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
              , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
              , latched_branch := 0#1, mem_ready := 1#1
              , mem_rdata :=
                bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
          , next_mem_wordsize := q0.core.mem.mem_wordsize
          , next_mem_do_prefetch := 0#1
          , next_mem_do_rinst := BitVec.ofBool
              ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 != 0#1)
          , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
        dsimp only [q1]; rw [hmem', hwb_np, hbr0, bv1_ofBool_t, hrdata, hrm0.2.2.2.2.1]
        have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
            inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ha => by
          dsimp only [fsmExecMemEval]; rw [hb, ha]; rfl
        rw [hser _ hisBr0 htk1, hdone, htk1]
        simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte, bv1_ofBool_t]
      rw [← hmem1Eq] at hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv
      rw [htk1] at hmri
      exact ⟨hrm1, hcs1, hls1, hlb1, hsa1, hrd1, hrout1, hmst, hmval, hmri, hmpr, hmrd, hmwr,
        hmsec, hmlmv, hdt1, hnqr1⟩

/-- Execute a conditional branch from `cpuStateExec` with `PrefetchActive cid shared nextPc`
(runs 1 cycle if untaken & 1-cycle prefetch, 2 cycles if untaken & unaligned-32-bit prefetch or
taken & 1-cycle prefetch, 3 cycles if taken & unaligned-32-bit prefetch). -/
private theorem exec_branch_to_fetchWait (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (pc32 nextPc w : BitVec 32)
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
    (hnqrNext : NoQuantaRdAt cid shared nextPc) :
    let alu := picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2
    let finalPc :=
      if alu.alu_out_0 != 0#1 then (pc32 + q.core.dec.decoded_imm) &&& ~~~1#32 else nextPc
    ∃ k ≥ 1, ∃ q' : PicoRv32State,
      runPicoCore cid q shared env k = (q', shared) ∧
      CleanBoundary cid q' { core with pc := finalPc } shared := by
  -- Inner 1-cycle step when `mem_prefetch_step` returns `.done`
  have hdoneStep : ∀ (q0 : PicoRv32State),
      RegsAndMulInv q0 core →
      q0.core.exec.cpu_state = cpuStateExec →
      q0.core.exec.latched_branch = 0#1 →
      q0.core.exec.latched_stalu = 0#1 →
      q0.core.exec.reg_pc_hi = pc32.extractLsb' 1 31 →
      q0.core.exec.reg_next_pc_hi = nextPc.extractLsb' 1 31 →
      q0.core.exec.reg_op1 = q.core.exec.reg_op1 →
      q0.core.exec.reg_op2 = q.core.exec.reg_op2 →
      DecAllAgrees q0.core.dec w →
      PrefetchActive cid shared nextPc q0.core.mem →
      (memCombEval
        { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
        , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
        , latched_branch := 0#1, mem_ready := 1#1
        , mem_rdata := bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
        }).mem_done = 1#1 →
      let alu := picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2
      let finalPc :=
        if alu.alu_out_0 != 0#1 then (pc32 + q.core.dec.decoded_imm) &&& ~~~1#32 else nextPc
      ∃ k ≥ 1, ∃ q' : PicoRv32State,
        runPicoCore cid q0 shared env k = (q', shared) ∧
        CleanBoundary cid q' { core with pc := finalPc } shared := by
    intro q0 hrm0 hcs0 hbr0 hsa0 hpc0 hnpc0 hop10 hop20 hall0 hpa0 hmd1
    have hnqr0 : FetchNoQuantaRd q0.core.dec :=
      ⟨by rw [hall0.2.1, ← hall.2.1]; exact hnqr.1,
       by rw [hall0.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
    have hisBr0 : q0.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
      rw [hall0.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
    have himm0 : q0.core.dec.decoded_imm = q.core.dec.decoded_imm := by
      rw [hall0.2.2.2.1, ← hall.2.2.2.1]
    have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
      nonFetchLdRs1_no_stall cid q0 shared env true (by rw [hcs0]; decide) (by rw [hcs0]; decide)
        hnqr0
    have hnowr := hpa0.no_bus_write (q := q0) (inp := mkPicoCoreIn cid q0 shared env true) true
    have hstep1 : stepPicoCore cid q0 shared env true =
        ((picoRv32EvalStep q0 (mkPicoCoreIn cid q0 shared env true)).1, shared) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
    have hp := picoRv32EvalStep_exec_proj cid q0 shared env true hcs0
      hrm0.2.2.2.2.2.1 hrm0.2.2.2.2.2.2.1 hrm0.2.2.2.1
    rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', _, hnpc', _, _, hrout', _,
      hls', hsa', hlb', hrd', _, hdec', hpcpi', hmem'⟩
    have hwb_np :
      (wbCombEval { resetn := 1#1, exec := q0.core.exec, dec := q0.core.dec }).next_pc_hi =
        nextPc.extractLsb' 1 31 := by
      dsimp only [wbCombEval]; rw [hbr0, hnpc0]; simp
    have hrdata : (mkPicoCoreIn cid q0 shared env true).mem_rdata =
        bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
    have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa0.mem_flags
    let q1 := (picoRv32EvalStep q0 (mkPicoCoreIn cid q0 shared env true)).1
    have hrm1 : RegsAndMulInv q1 core :=
      ⟨by rw [hregs']; exact hrm0.1, by rw [hregs']; exact hrm0.2.1,
        by rw [hregs']; exact hrm0.2.2.1, hpm', htr', hpv', htc', hto'⟩
    have hcs1 : q1.core.exec.cpu_state = cpuStateFetch := by
      rw [hcs']; dsimp only [fsmExecMemEval]
      rw [hisBr0, hwb_np, hbr0, bv1_ofBool_t, hrdata, hmd1]; rfl
    have hps_base := mem_prefetch_step cid shared nextPc q0.core.mem q0.core.exec.reg_op1
      q0.core.exec.reg_op2 q0.core.mem.mem_wordsize
      0#1
      (BitVec.ofBool
        ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 != 0#1))
      0#1 0#1 hevenNext hpa0
    dsimp only at hps_base
    cases hps_base with
    | needSecond hmd0 _ _ => exact absurd (hmd0.symm.trans hmd1) (by decide)
    | done hdone _ hrlat hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hmrq hmphw =>
      have hdec1S1 : DecStage1Agrees q1.core.dec (picoLatchedWord cid shared nextPc) := by
        dsimp only [q1]; rw [hdec', hwb_np, hbr0, bv1_ofBool_t, hrdata, ← hrlat]
        exact stepDecodeEval_stage1_agrees _ rfl (by dsimp only; rw [hri1, hdone]; rfl)
      have hnqr1 : FetchNoQuantaRd q1.core.dec :=
        dec_raddr_ne_20_of_stage1 hdec1S1 hnqrNext.1 hnqrNext.2
      have haluEq : picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2 =
          picoAluEval q.core.dec q.core.exec.reg_op1 q.core.exec.reg_op2 := by
        rw [picoAluEval_of_decAll hall0, picoAluEval_of_decAll hall, hop10, hop20]
      rcases QuartzSimp.bv1_cases (picoAluEval q.core.dec q.core.exec.reg_op1
        q.core.exec.reg_op2).alu_out_0
        with htk | htk
      · -- Untaken (`alu_out_0 = 0#1`) → directly `CleanBoundary.fetchWait` at `nextPc`
        have htk0 : (picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 =
            0#1 := by rw [haluEq]; exact htk
        have hls1 : q1.core.exec.latched_store = 0#1 := by
          rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk0]; rfl
        have hlb1 : q1.core.exec.latched_branch = 0#1 := by
          rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk0]; rfl
        have hdt1 : q1.core.dec.decoder_trigger = 1#1 := by
          dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [hisBr0, htk0, hwb_np, hbr0, bv1_ofBool_t, hrdata, hri1, hdone]; rfl
        have hdpt1 : q1.core.dec.decoder_pseudo_trigger = 0#1 := by
          dsimp only [q1]; rw [hdec']; rfl
        have hmem1Eq : q1.core.mem = stepMemIfEval
            { resetn := 1#1, trap := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
            , mem := q0.core.mem
            , mc := memCombEval
                { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                  bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
            , next_mem_wordsize := q0.core.mem.mem_wordsize
            , next_mem_do_prefetch := 0#1
            , next_mem_do_rinst := BitVec.ofBool
                ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 !=
                  0#1)
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q1]; rw [hmem', hwb_np, hbr0, bv1_ofBool_t, hrdata, hrm0.2.2.2.2.1]
          have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
              inp.alu_out_0 = 0#1 → (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp hb ha => by
            dsimp only [fsmExecMemEval]; rw [hb, ha]; rfl
          rw [hser _ hisBr0 htk0, hdone, htk0]
          simp only [QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true,
            ↓reduceIte, bv1_ofBool_f]
        have hpcEq : nextPc &&& ~~~1#32 = nextPc := bv32_even_mask_eq hevenNext
        refine ⟨1, by decide, q1, hstep1, ?_⟩
        simp only [htk, QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
        refine .fetchWait hrm1 hcs1 hls1 hlb1 (by dsimp only; rw [hpcEq]; exact hnpc'.trans hnpc0)
          ?_ hnqr1
        dsimp only; rw [hpcEq]
        rw [← hmem1Eq] at hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hmrq hmphw
        rw [htk0] at hmri
        exact .prefetchedStage1 hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv hdt1 hdpt1
          hmrq hdec1S1 hmphw
      · -- Taken (`alu_out_0 = 1#1`) → 1 cycle `branch_taken_commit` → `CleanBoundary.fetchWait`
        have htk1 : (picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 =
            1#1 := by rw [haluEq]; exact htk
        have hls1 : q1.core.exec.latched_store = 1#1 := by
          rw [hls']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk1]; rfl
        have hlb1 : q1.core.exec.latched_branch = 1#1 := by
          rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr0, htk1]; rfl
        have hsa1 : q1.core.exec.latched_stalu = 0#1 := by
          rw [hsa']; dsimp only [fsmExecMemEval]; rw [hisBr0, hsa0]; rfl
        have hrd1 : q1.core.exec.latched_rd = 0#5 := by
          rw [hrd']; dsimp only [fsmExecMemEval]; rw [hisBr0]; rfl
        have hrout1 : q1.core.exec.reg_out = pc32 + q.core.dec.decoded_imm := by
          rw [hrout']; dsimp only [fsmExecMemEval]; rw [hpc0, bv32_even_hi_lo heven0, himm0]
        have hdt1 : q1.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q1]; rw [hdec']; dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [hisBr0, htk1]; rfl
        have hmem1Eq : q1.core.mem = stepMemIfEval
            { resetn := 1#1, trap := 0#1, mem_ready := 1#1
            , mem_rdata :=
              bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
            , mem := q0.core.mem
            , mc := memCombEval
                { resetn := 1#1, mem := q0.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q0.core.exec.reg_op1, reg_op2 := q0.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                  bioReadWord32 cid shared ((q0.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
            , next_mem_wordsize := q0.core.mem.mem_wordsize
            , next_mem_do_prefetch := 0#1
            , next_mem_do_rinst := BitVec.ofBool
                ((picoAluEval q0.core.dec q0.core.exec.reg_op1 q0.core.exec.reg_op2).alu_out_0 !=
                  0#1)
            , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
          dsimp only [q1]; rw [hmem', hwb_np, hbr0, bv1_ofBool_t, hrdata, hrm0.2.2.2.2.1]
          have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
              inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ha => by
            dsimp only [fsmExecMemEval]; rw [hb, ha]; rfl
          rw [hser _ hisBr0 htk1, hdone, htk1]
          simp only [QuartzSimp.bv1_one_ne_zero, ↓reduceIte, bv1_ofBool_t]
        rw [← hmem1Eq] at hmst hmval hmpr hmri hmrd hmwr hmsec hmlmv
        rw [htk1] at hmri
        have ⟨q2, hstep2, hcb2⟩ := branch_taken_commit cid q1 core shared env
          (pc32 + q.core.dec.decoded_imm) hrm1 hcs1 hls1 hlb1 hsa1 hrd1 hrout1
          hmst hmval hmri hmpr hmrd hmwr hmsec hmlmv hdt1 hnqr1
        refine ⟨2, by decide, q2, ?_, ?_⟩
        · change runPicoCore cid q0 shared env (1 + 1) = (q2, shared)
          rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hstep2
        · simp only [htk, QuartzSimp.bv1_one_ne_zero, ↓reduceIte]; exact hcb2
  -- Dispatch first `exec` cycle: `.done` vs `.needSecond` (which then hits `.done` on cycle 2!)
  have hps0 := mem_prefetch_step cid shared nextPc q.core.mem q.core.exec.reg_op1
    q.core.exec.reg_op2 q.core.mem.mem_wordsize 1#1 1#1 0#1 0#1 hevenNext hpa
  dsimp only at hps0
  cases hps0 with
  | done hmd1 _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact hdoneStep q hrm hcs hbr hsa hpc hnpc rfl rfl hall hpa hmd1
  | needSecond hmd0 _ hpa2 =>
    have ⟨_, _, _, hfrd, _, _, _, hstF, hregs', hshWr⟩ :=
      nonFetchLdRs1_no_stall cid q shared env true (by rw [hcs]; decide) (by rw [hcs]; decide) hnqr
    have hnowr := hpa.no_bus_write (q := q) (inp := mkPicoCoreIn cid q shared env true) true
    have hstep1 : stepPicoCore cid q shared env true =
        ((picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1, shared) := by
      rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr, hfrd, popMaskedFifos_zero, hshWr]
    have hp := picoRv32EvalStep_exec_proj cid q shared env true hcs
      hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
    rcases hp with ⟨hpm', htr', hpv', htc', hto', hcs', hpc', hnpc', hop1', hop2', _, _,
      _, hsa', hlb', _, _, hdec', _, hmem'⟩
    have hwb_np :
      (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi =
        nextPc.extractLsb' 1 31 := by
      dsimp only [wbCombEval]; rw [hbr, hnpc]; simp
    have hrdata : (mkPicoCoreIn cid q shared env true).mem_rdata =
        bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) := rfl
    have ⟨hpr1, hri1, hrd0, hwr0⟩ := hpa.mem_flags
    let q1 := (picoRv32EvalStep q (mkPicoCoreIn cid q shared env true)).1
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
      have hmd0' : (memCombEval
          { resetn := 1#1, mem := q.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
          , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
          , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
          , mem_rdata := (mkPicoCoreIn cid q shared env true).mem_rdata }).mem_done = 0#1 := by
        rw [hwb_np, hbr, bv1_ofBool_t, hrdata]; exact hmd0
      exact (stepDecodeEval_idle_preserves_all rfl rfl rfl
        (by dsimp only; rw [hmd0']; simp) (Or.inl hdt) hall).1
    have hmem1_pa : PrefetchActive cid shared nextPc q1.core.mem ∧
        q1.core.mem.mem_la_secondword = 1#1 := by
      have hpa' := hpa2 rfl rfl rfl rfl
      have hmeq : q1.core.mem = stepMemIfEval
          { resetn := 1#1, trap := 0#1, mem_ready := 1#1
          , mem_rdata := bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          , mem := q.core.mem
          , mc := memCombEval
              { resetn := 1#1, mem := q.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
              , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
              , latched_branch := 0#1, mem_ready := 1#1
              , mem_rdata :=
                bioReadWord32 cid shared ((q.core.mem.mem_addr_hi ++ 0#2).cast (by decide)) }
          , next_mem_wordsize := q.core.mem.mem_wordsize
          , next_mem_do_prefetch := 1#1, next_mem_do_rinst := 1#1
          , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 } := by
        dsimp only [q1]; rw [hmem', hwb_np, hbr, bv1_ofBool_t, hrdata, hrm.2.2.2.2.1, hmd0,
          hpr1, hri1, hrd0, hwr0]
        simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte, ite_self]
      rw [hmeq]; exact hpa'
    rcases QuartzSimp.bv1_cases (picoAluEval q.core.dec q.core.exec.reg_op1
      q.core.exec.reg_op2).alu_out_0
      with htk | htk
    · -- Untaken (`alu_out_0 = 0#1`): `latched_branch` stays `0#1`, cycle 2 hits `hdoneStep`!
      have hlb1 : q1.core.exec.latched_branch = 0#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk]; rfl
      have hmd2 : (memCombEval
          { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := 0#1, mem_ready := 1#1
          , mem_rdata :=
            bioReadWord32 cid shared ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
          }).mem_done = 1#1 := by
        cases hpa1' : hmem1_pa.1 with
        | phwPending _ _ _ _ _ _ _ _ hsec0 _ _ _ _ _ =>
          exact absurd (hsec0.symm.trans hmem1_pa.2) (by decide)
        | fetching1 _ _ _ _ _ _ _ hsec0 _ _ _ _ =>
          exact absurd (hsec0.symm.trans hmem1_pa.2) (by decide)
        | fetching2 h1f h32f hstf hvalf hinsf hprf hrif hrdf hwrf hsecf haddrf hbuff hclf =>
          have hps2 := mem_prefetch_step cid shared nextPc q1.core.mem q1.core.exec.reg_op1
            q1.core.exec.reg_op2 q1.core.mem.mem_wordsize 0#1 0#1 0#1 0#1 hevenNext
            (.fetching2 h1f h32f hstf hvalf hinsf hprf hrif hrdf hwrf hsecf haddrf hbuff hclf)
          dsimp only at hps2
          cases hps2 with
          | done hdone _ _ _ _ _ _ _ _ _ _ _ _ => exact hdone
          | needSecond hmd0' _ _ =>
            exfalso
            have hdone1 : (memCombEval
                { resetn := 1#1, mem := q1.core.mem, next_pc_hi := nextPc.extractLsb' 1 31
                , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
                , latched_branch := 0#1, mem_ready := 1#1
                , mem_rdata :=
                  bioReadWord32 cid shared ((q1.core.mem.mem_addr_hi ++ 0#2).cast (by decide))
                }).mem_done = 1#1 := by
              dsimp only [memCombEval]
              rcases hclf with hc0 | hc0 <;> simp [hc0, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf]
            exact absurd (hmd0'.symm.trans hdone1) (by decide)
      have ⟨k2, hk2, q', hrun2, hcb2⟩ := hdoneStep q1 hrm1 hcs1 hlb1 hsa1 (hpc'.trans hpc)
        (hnpc'.trans hnpc) hop1' hop2' hall1 hmem1_pa.1 hmd2
      refine ⟨1 + k2, by omega, q', ?_, hcb2⟩
      rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun2
    · -- Taken (`alu_out_0 = 1#1`): `latched_branch = 1#1` on cycle 2 (`fetching2`),
      -- then `branch_taken_commit`!
      have hlb1 : q1.core.exec.latched_branch = 1#1 := by
        rw [hlb']; dsimp only [fsmExecMemEval]; rw [hisBr, htk]; rfl
      cases hpa1' : hmem1_pa.1 with
      | phwPending _ _ _ _ _ _ _ _ hsec0 _ _ _ _ _ =>
        exact absurd (hsec0.symm.trans hmem1_pa.2) (by decide)
      | fetching1 _ _ _ _ _ _ _ hsec0 _ _ _ _ =>
        exact absurd (hsec0.symm.trans hmem1_pa.2) (by decide)
      | fetching2 h1f h32f hstf hvalf hinsf hprf hrif hrdf hwrf hsecf haddrf hbuff hclf =>
        have hnqr1 : FetchNoQuantaRd q1.core.dec :=
          ⟨by rw [hall1.2.1, ← hall.2.1]; exact hnqr.1,
           by rw [hall1.2.2.1, ← hall.2.2.1]; exact hnqr.2⟩
        have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
          rw [hall1.2.2.2.2.2.2.2.2.2.2, ← hall.2.2.2.2.2.2.2.2.2.2]; exact hisBr
        have himm1 : q1.core.dec.decoded_imm = q.core.dec.decoded_imm := by
          rw [hall1.2.2.2.1, ← hall.2.2.2.1]
        have htk1 : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
            1#1 := by
          rw [picoAluEval_of_decAll hall1, ← picoAluEval_of_decAll hall, hop1', hop2']; exact htk
        have ⟨_, _, _, hfrd2, _, _, _, hstF2, hregs2, hshWr2⟩ :=
          nonFetchLdRs1_no_stall cid q1 shared env true (by rw [hcs1]; decide)
            (by rw [hcs1]; decide)
            hnqr1
        have hnowr2 :
          ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).2.mem_valid != 0#1 &&
            !(picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).2.mem_instr != 0#1 &&
            (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).2.mem_wstrb != 0#4 &&
              true) =
            false := by dsimp only [picoRv32EvalStep]; simp [hinsf]
        have hstep2 : stepPicoCore cid q1 shared env true =
            ((picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).1, shared) := by
          rw [stepPicoCore_eq_eval]; dsimp only; rw [hstF2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [applyHwOutToShared_no_bus_write cid shared _ true hnowr2, hfrd2, popMaskedFifos_zero,
            hshWr2]
        have hp2 := picoRv32EvalStep_exec_proj cid q1 shared env true hcs1
          hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
        rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, _, _, _, _, hrout2, _,
          hls2, hsa2, hlb2, hrd2, _, hdec2, _, hmem2⟩
        have hrd_eq : (mkPicoCoreIn cid q1 shared env true).mem_rdata =
            bioReadWord32 cid shared (nextPc + 2#32) := by
          dsimp only [mkPicoCoreIn]; rw [haddrf, bioReadWord32_of_extract]
        have hlw : ((bioReadWord32 cid shared (nextPc + 2#32)).extractLsb' 0 16 ++
            bioFetchHalf cid shared nextPc : BitVec 32) = picoLatchedWord cid shared nextPc := by
          dsimp only [picoLatchedWord, bioFetchWord32]
          have hne : ((bioFetchHalf cid shared nextPc).extractLsb' 0 2 != 3#2) = false := by
            simp [h32f]
          simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [bioReadHalf_add2_of_unaligned hevenNext h1f]; rfl
        let mc2 := memCombEval
          { resetn := 1#1, mem := q1.core.mem
          , next_pc_hi :=
            (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
          , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
          , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
          , mem_rdata := (mkPicoCoreIn cid q1 shared env true).mem_rdata }
        have hmc2 : mc2.clear_prefetched_high_word = 1#1 ∧ mc2.mem_la_firstword = 0#1 ∧
            mc2.mem_la_use_prefetched_high_word = 0#1 ∧ mc2.mem_xfer = 1#1 ∧ mc2.mem_done = 1#1 ∧
            mc2.mem_la_read = 0#1 ∧ mc2.mem_la_write = 0#1 ∧
            mc2.mem_rdata_latched = picoLatchedWord cid shared nextPc := by
          dsimp only [mc2, memCombEval]
          simp [hlb1, hstf, hvalf, hprf, hrif, hrdf, hwrf, hsecf, hbuff, hrd_eq, hlw,
            bv2_eq_10, bv2_eq_13, bv2_ne_10]
        rcases hmc2 with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
        dsimp only [mc2] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
        let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn cid q1 shared env true)).1
        have hrm2 : RegsAndMulInv q2 core :=
          ⟨by rw [hregs2]; exact hrm1.1, by rw [hregs2]; exact hrm1.2.1,
            by rw [hregs2]; exact hrm1.2.2.1, hpm2, htr2, hpv2, htc2, hto2⟩
        have hcs2Eq : q2.core.exec.cpu_state = cpuStateFetch := by
          rw [hcs2]; dsimp only [fsmExecMemEval]; rw [hisBr1, hc4]; rfl
        have hls2Eq : q2.core.exec.latched_store = 1#1 := by
          rw [hls2]; dsimp only [fsmExecMemEval]; rw [hisBr1, htk1]; rfl
        have hlb2Eq : q2.core.exec.latched_branch = 1#1 := by
          rw [hlb2]; dsimp only [fsmExecMemEval]; rw [hisBr1, htk1]; rfl
        have hsa2Eq : q2.core.exec.latched_stalu = 0#1 := by
          rw [hsa2]; dsimp only [fsmExecMemEval]; rw [hisBr1, hsa1]; rfl
        have hrd2Eq : q2.core.exec.latched_rd = 0#5 := by
          rw [hrd2]; dsimp only [fsmExecMemEval]; rw [hisBr1]; rfl
        have hrout2Eq : q2.core.exec.reg_out = pc32 + q.core.dec.decoded_imm := by
          rw [hrout2]; dsimp only [fsmExecMemEval]; rw [hpc', hpc, bv32_even_hi_lo heven0, himm1]
        have hdt2Eq : q2.core.dec.decoder_trigger = 0#1 := by
          dsimp only [q2]; rw [hdec2]; dsimp only [stepDecodeEval, fsmExecMemEval]
          rw [hisBr1, htk1]; rfl
        have hnqr2 : FetchNoQuantaRd q2.core.dec := by
          dsimp only [q2]; rw [hdec2]
          apply dec_raddr_ne_20_of_stage1 _ hnqrNext.1 hnqrNext.2
          rw [← hc7]
          exact stepDecodeEval_stage1_agrees _ rfl (by dsimp only; rw [hrif, hc4]; rfl)
        have hm2Fields : q2.core.mem.mem_state = 0#2 ∧ q2.core.mem.mem_valid = 0#1 ∧
            q2.core.mem.mem_do_rinst = 1#1 ∧ q2.core.mem.mem_do_prefetch = 0#1 ∧
            q2.core.mem.mem_do_rdata = 0#1 ∧ q2.core.mem.mem_do_wdata = 0#1 ∧
            q2.core.mem.mem_la_secondword = 0#1 ∧ q2.core.mem.last_mem_valid = 0#1 := by
          dsimp only [q2]; rw [hmem2]
          have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 →
              inp.alu_out_0 = 1#1 → (fsmExecMemEval inp).e_set_rinst = 1#1 := fun inp hb ha => by
            dsimp only [fsmExecMemEval]; rw [hb, ha]; rfl
          rw [hser _ hisBr1 htk1]
          dsimp only [stepMemIfEval]
          simp only [hc2, hc3, hc4, hc5]
          simp only [hrm1.2.2.2.2.1, hstf, hvalf, hrif, hrdf,
            bv1_ofBool_f, bv1_ofBool_t, bv2_eq_10, bv2_eq_11, QuartzSimp.bv1_one_ne_zero,
            QuartzSimp.bv1_zero_ne_zero, Bool.and_false,
            Bool.and_true, Bool.or_false, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, and_self]
        rcases hm2Fields with ⟨hm2st, hm2val, hm2ri, hm2pr, hm2rd, hm2wr, hm2sec, hm2lmv⟩
        have ⟨q3, hstep3, hcb3⟩ := branch_taken_commit cid q2 core shared env
          (pc32 + q.core.dec.decoded_imm) hrm2 hcs2Eq hls2Eq hlb2Eq hsa2Eq hrd2Eq hrout2Eq
          hm2st hm2val hm2ri hm2pr hm2rd hm2wr hm2sec hm2lmv hdt2Eq hnqr2
        refine ⟨3, by decide, q3, ?_, ?_⟩
        · change runPicoCore cid q shared env (1 + (1 + 1)) = (q3, shared)
          rw [runPicoCore_add, runPicoCore_one, hstep1]
          dsimp only
          rw [runPicoCore_add, runPicoCore_one, hstep2]
          exact hstep3
        · simp only [htk, QuartzSimp.bv1_one_ne_zero, ↓reduceIte]; exact hcb3

/-- Single-instruction refinement for all 6 conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`,
`BLTU`, `BGEU`, plus compressed `C.BEQZ`/`C.BNEZ`) from `CleanBoundary.readyLdRs1` (unblocked
read phase). -/
theorem branch_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {d : DecodedBioInstr}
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
    (hst0 : (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_sb_sh_sw =
      0#1)
    (hbr1 : (picoDecodeAll
      (picoLatchedWord cid shared (core.pc &&& ~~~1#32))).cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
    (hfl : PicoBranchFlags (picoDecodeAll (picoLatchedWord cid shared (core.pc &&& ~~~1#32))) k) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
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
      hpa1, _⟩ :=
    ldRs1_step_to_exec_prefetch cid q core shared env hrm hcs hst hbr hpc hnpc hrd hnoj hs2
      hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hcrb htrap0 hjalr0 hld0 hst0
  have hnqrNextSh1 : NoQuantaRdAt cid sh1 nextPc := by
    have hmeq : InstrMemEqAt cid shared sh1 nextPc :=
      instrMemEqAt_of_all cid (fun a => bioReadWord32_popMaskedFifos cid shared (bioFifoRdMask d) a)
        nextPc
    dsimp only [NoQuantaRdAt] at hnqrNext ⊢
    rw [picoLatchedWord_eq_of_mem hmeq]; exact hnqrNext
  have hisBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 := by
    rw [hall1.2.2.2.2.2.2.2.2.2.2]; exact hbr1
  have himm1 : q1.core.dec.decoded_imm = (picoDecodeAll w).decoded_imm := hall1.2.2.2.1
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get rs1 := by
    rw [hop1, hlui0, hr1Eq]; rfl
  have hop2Eq : q1.core.exec.reg_op2 = evalRegs.get rs2 := by
    rw [hop2, hlui0, himm0, hsh0, hr2Eq]; rfl
  have ⟨k2, hk2, q', hrun2, hcb2⟩ := exec_branch_to_fetchWait cid q1 core sh1 env pc32 nextPc w
    heven0 hevenNext hrm1 hcs1 hbr1' (hsa1'.trans hsa) hpc1 hnpc1 hall1 hisBr1 hdt1 hnqr1 hpa1
    hnqrNextSh1
  have haluEq : (picoAluEval q1.core.dec q1.core.exec.reg_op1 q1.core.exec.reg_op2).alu_out_0 =
      (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 := by
    rw [picoAluEval_of_decAll hall1, hop1Eq, hop2Eq]
  have hdp : execBioDatapath cid sh1 evalRegs pc32 d =
      some (if (picoAluEval (picoDecodeAll w) (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 !=
        0#1
            then (pc32 + (picoDecodeAll w).decoded_imm) &&& ~~~1#32 else nextPc, none, sh1) := by
    dsimp only [execBioDatapath]
    rw [hrdNone, datapath_branch cid sh1 evalRegs pc32 d.size hop himm hfl, hnpcMask]
  dsimp only [stepCore]
  rw [htrap, hpwb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hdec]
  dsimp only
  rw [hcrb]
  dsimp only
  rw [hdp, hrdNone]
  dsimp only
  refine ⟨1 + k2, by omega, q', ?_, .clean rfl rfl ?_⟩
  · rw [runPicoCore_add, runPicoCore_one, hstep1]; exact hrun2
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
    rw [hcoreEq] at hcb2
    exact hcb2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
