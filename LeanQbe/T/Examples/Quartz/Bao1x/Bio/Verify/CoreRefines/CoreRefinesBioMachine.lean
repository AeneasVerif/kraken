/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.DeviceTrapRefines

/-!
# M3 Top-Level Core Refinement: `qPicoRv32` (`1,202` FF) ⊑ `BioIsa.Step.stepCore`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine`)

Composes the M1 decode bridge (`PicoDecodeBridge`), M2 datapath bridge (`PicoDatapathBridge`),
and M3 instruction-class shards (`AluRefines`, `BranchJumpRefines`, `BranchStreamRefines`,
`MulRefines`, `MemWaitHelpers`, `MemRefines`, `DeviceTrapRefines`) into end-to-end single-core
refinement theorems for the fabricated 1,202-FF `qPicoRv32` Quartz sequential model:

1. `qPicoRv32_refines_stepCore`, `qPicoRv32_refines_stepCore_stream`, &
   `qPicoRv32_refines_stepCore_stream_explicit`: single-instruction stuttering multi-cycle
   simulation of `BioIsa.Step.stepCore` across all 12 RV32IMC + Zmmul instruction classes,
   BIO device registers (`x16..x31`), read/writeback stalls (`PendingWb` and pure-read stalls),
   traps (`out.trap = 1#1`), and illegal instructions — generalized to arbitrary per-cycle
   varying `envs : Nat → BioCoreEnv` (advancing `clkCount`, 1-cycle `quantum` pulses), arbitrary
   finite `mem_ready = false` bus wait states (`BusLive readys`, dropped when trapped or parked
   at `CoreAtWbCommit`), and exact per-step timing/sampling contracts (`StreamStepContract`).
2. `qPicoRv32_wait_stutter_many` & `qPicoRv32_refines_stepCore_with_waits`: arbitrary `mem_ready =
   0` bus wait-state stuttering on instruction fetches.
3. `qPicoRv32_refines_bioCoreSteps`, `qPicoRv32_refines_bioCoreSteps_constEnv`,
   `qPicoRv32_refines_bioCoreSteps_stream`, & `qPicoRv32_refines_bioCoreSteps_stream_explicit`:
   full multi-step inductive trace refinement over both fixed-`env` lists and silicon-realizable
   per-cycle `(envs, readys)` streams with explicit 1-cycle post-block sampling
   (`StreamSampleAlignedExplicit`, enabling 1-cycle `quantum` pulse liveness proofs).
4. `qPicoRv32_reset_establishes_rel`, `qPicoRv32_reset_establishes_rel_any_mr`,
   `qPicoRv32_reset_and_run_refines`, `qPicoRv32_reset_and_run_stream_refines`,
   `qPicoRv32_reset_and_run_stream_refines_explicit`, & `qPicoRv32_trap_reset_recovery`:
   reset establishment and post-trap recovery directly from fabricated `qPicoRv32.stepFn`
   (`resetn = 0#1`), plus `coreBoundaryRel_frame_imem`.
5. `qPicoRv32_refines_stepCore_nonvacuous` & `qPicoRv32_refines_stream_silicon_nonvacuous`:
   concrete non-vacuity witnesses on fabricated `qPicoRv32`, including alternating `REGISTER_RAM`
   wait states, incrementing `clkCount`, 1-cycle `quantum` pulses (proved to release `ADDI x20`
   and reach `pc = 8#32`, `trapped = true`, `out.trap = 1#1` with sampled `x1`), and post-trap
   reset recovery.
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

/-! ## 1. Disjointness Helpers for ALU-Class `PicoOpSpec` Dispatch (Zero Split Bombs) -/

private theorem notOther_of_lui {op : Operation} {rd : Reg} {imm64 : Int64}
    (h : op = .LUI rd (.int64 imm64)) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' imm64', op ≠ PicoLoadKind.toOp k rd' rs1' imm64') ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' rs2', op ≠ mulKindToOp k rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases he
  · intro _ _ _ he; cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he

private theorem notOther_of_auipc {op : Operation} {rd : Reg} {imm64 : Int64}
    (h : op = .AUIPC rd (.int64 imm64)) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' imm64', op ≠ PicoLoadKind.toOp k rd' rs1' imm64') ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' rs2', op ≠ mulKindToOp k rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases he
  · intro _ _ _ he; cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he

private theorem notOther_of_aluImm {op : Operation} {k : PicoAluImmKind}
    {rd rs1 : Reg} {imm64 : Int64} (h : op = k.toOp rd rs1 imm64) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' imm64', op ≠ PicoLoadKind.toOp k' rd' rs1' imm64') ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' rs2', op ≠ mulKindToOp k' rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases k <;> cases he
  · intro _ _ _ he; cases k <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he

private theorem notOther_of_shiftImm {op : Operation} {k : PicoShiftImmKind}
    {rd rs1 : Reg} {sh : Nat} (h : op = k.toOp rd rs1 sh) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' imm64', op ≠ PicoLoadKind.toOp k' rd' rs1' imm64') ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' rs2', op ≠ mulKindToOp k' rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases k <;> cases he
  · intro _ _ _ he; cases k <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he

private theorem notOther_of_aluReg {op : Operation} {k : PicoAluRegKind}
    {rd rs1 rs2 : Reg} (h : op = k.toOp rd rs1 rs2) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' imm64', op ≠ PicoLoadKind.toOp k' rd' rs1' imm64') ∧
    (∀ k' rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k' rs1' rs2' imm64') ∧
    (∀ k' rd' rs1' rs2', op ≠ mulKindToOp k' rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases k <;> cases he
  · intro _ _ _ he; cases k <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he
  · intro k' _ _ _ he; cases k <;> cases k' <;> cases he

private theorem notOther_of_fence {op : Operation} {p s : BitVec 4} (h : op = .FENCE p s) :
    (∀ rd' imm64', op ≠ .JAL rd' (.int64 imm64')) ∧
    (∀ rd' rs1' imm64', op ≠ .JALR rd' rs1' (.int64 imm64')) ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoBranchKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' imm64', op ≠ PicoLoadKind.toOp k rd' rs1' imm64') ∧
    (∀ k rs1' rs2' imm64', op ≠ PicoStoreKind.toOp k rs1' rs2' imm64') ∧
    (∀ k rd' rs1' rs2', op ≠ mulKindToOp k rd' rs1' rs2') := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ he; cases he
  · intro _ _ _ he; cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he
  · intro k _ _ _ he; cases k <;> cases he

/-! ## 2. Master Single-Instruction Multi-Cycle Refinement (`qPicoRv32_refines_stepCore`) -/

/-- Dispatch a decoded non-`JAL` instruction in `CleanBoundary.readyLdRs1` across illegal,
read-blocked, and all 11 non-`JAL` `PicoOpSpec` instruction classes. -/
private theorem readyLdRs1_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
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
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hpre : StepPrecond cid core shared env) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  dsimp only [StepPrecond] at hpre
  rw [htrap, hpwb] at hpre
  simp only [Bool.false_eq_true, ↓reduceIte] at hpre
  cases hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) with
  | none =>
    rw [hdec] at hpre
    exact illegal_refines_stepCore cid q core shared env htrap hpwb hrm hcs hs2 hpcpi hmst hmval
      hpr hri hmrd hmwr hdt hdec hpre
  | some d =>
    rw [hdec] at hpre
    rcases hpre with ⟨href, hnqrNext, hnosmAll⟩
    cases hcrb : checkReadBlock core shared env d with
    | some reason =>
      exact readBlock_refines_stepCore cid q core shared env htrap hpwb hrm hcs hs2 hnoj
        (.readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri
          hmrd hmwr hsec hlmv hdt hphw)
        hdec href hcrb
    | none =>
      let w := picoLatchedWord cid shared (core.pc &&& ~~~1#32)
      have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
        rw [bioDecode_picoLatchedWord]; exact hdec
      have hex := picoDecode_exact w
      dsimp only [PicoDecodeExact] at hex
      rw [hbd] at hex
      rcases hex with ⟨_, hspec⟩
      cases hspec with
      | jal rd imm64 _ _ _ hjal1 =>
        have ⟨_, _, _, _, hd_fl, _⟩ := decStage2_eq_all_fields hs2
        have hcon : (0#1 : BitVec 1) = 1#1 := by rw [← hnoj, hd_fl, hjal1]
        exact absurd hcon (by decide)
      | jalr rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr1 hlui0 hld0 himmC hsh0 hbr0
          hadd hsub =>
        exact jalr_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hbr hpc hrd hcm
          hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb hop
          hrdDec hrs1 himm htrap0 hjalr1 hlui0 hld0 himmC hsh0 hbr0 hadd hsub
      | branch k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst0
          hbr1 hfl =>
        exact branch_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hsa hbr hpc
          hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext
          hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr1 hfl
      | load k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr0 hlui0 hld1 hfl =>
        exact load_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hsa hbr hnpc hrd
          hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb hop
          hrdDec hrs1 himm htrap0 hjalr0 hlui0 hld1 hfl
      | store k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl =>
        have hnosm := hnosmAll k rs1 rs2 imm64 hop
        cases k with
        | sb =>
          exact store_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hbr hnpc hnoj
            hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb hop hrs1
            hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
        | sh =>
          exact store_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hbr hnpc hnoj
            hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb hop hrs1
            hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
        | sw =>
          exact store_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hbr hnpc hnoj
            hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb hop hrs1
            hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
      | mul k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap1 hecall0 _ hjalr0 hmul =>
        exact mul_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hsa hbr hnpc hrd
          hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          hop hrdDec hrs1 hrs2 htrap1 hecall0 hjalr0 hmul
      | lui rd imm64 hop hrdDec himm htrap0 hlui hjal0 hjalr0 hcls1 hbr0 hadd hsub =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.lui rd imm64 hop hrdDec himm htrap0 hlui hjal0 hjalr0 hcls1 hbr0 hadd hsub)
          (notOther_of_lui hop)
      | auipc rd imm64 hop hrdDec himm htrap0 hlui0 hauipc hjal0 hjalr0 hcls1 hbr0 hadd hsub =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.auipc rd imm64 hop hrdDec himm htrap0 hlui0 hauipc hjal0 hjalr0 hcls1 hbr0 hadd hsub)
          (notOther_of_auipc hop)
      | aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 hjal0 hjalr0 hlui0 hld0 himmC hsh0 hbr0
          hfl =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 hjal0 hjalr0 hlui0 hld0 himmC hsh0
            hbr0 hfl)
          (notOther_of_aluImm hop)
      | shiftImm k rd rs1 sh hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hshC hbr0
          hfl =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.shiftImm k rd rs1 sh hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hshC
            hbr0 hfl)
          (notOther_of_shiftImm hop)
      | aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0
          hbr0 hfl =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hsh0
            hst0 hbr0 hfl)
          (notOther_of_aluReg hop)
      | fence p s hop htrap0 hfence hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 =>
        exact alu_spec_refines cid q core shared env htrap hpwb hrm hcs hst hbr hpc hnpc hrd hnoj
          hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href hnqrNext hcrb
          (.fence p s hop htrap0 hfence hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0)
          (notOther_of_fence hop)

/-- Dispatch any non-`fetchWait` `CleanBoundary` (`readyLdRs1`, `readyJal`, or `stalledPureWb`)
to a single `BioIsa.Step.stepCore` step. -/
private theorem readyClean_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hcb : CleanBoundary cid q core shared)
    (hnotWait : q.core.exec.cpu_state = cpuStateLdRs1 ∨
      (q.core.exec.cpu_state = cpuStateFetch ∧
        (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)))
    (hpre : StepPrecond cid core shared env) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  cases hcb with
  | fetchWait _ hcs hst hbr _ _ _ =>
    exfalso
    rcases hnotWait with h1 | ⟨_, h2 | h2⟩
    · rw [hcs] at h1; exact absurd h1 (by decide)
    · rw [hst] at h2; exact absurd h2 (by decide)
    · rw [hbr] at h2; exact absurd h2 (by decide)
  | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw =>
    exact readyLdRs1_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hsa hbr hpc
      hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hpre
  | readyJal hrm hcs hbr hnqr hdec hop hwb =>
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    simp only [Bool.false_eq_true, ↓reduceIte, hdec] at hpre
    exact jal_refines_stepCore cid q core shared env htrap hpwb hrm hcs hbr hnqr hdec hop hwb
      hpre.1
  | stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb =>
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    simp only [Bool.false_eq_true, ↓reduceIte, hdec] at hpre
    exact stalledPureWb_refines_stepCore cid q core shared env htrap hpwb hrm hcs hnqr hdec href
      hpure hrdEq hdp hnpc hwb hpre.2.1

/-- **Master Single-Instruction Core Refinement Theorem (`qPicoRv32_refines_stepCore`):**
For any fabricated 1,202-FF `qPicoRv32` state `q` related to architectural `(core, shared)` via
`CoreBoundaryRel` and satisfying `StepPrecond`, executing `qPicoRv32` under `stepPicoCore` for
`k ≥ 1` cycles reproduces the exact architectural `BioIsa.Step.stepCore` transition (`core'`,
`shared'`) and re-establishes `CoreBoundaryRel`. -/
theorem qPicoRv32_refines_stepCore (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv)
    (hrel : CoreBoundaryRel cid q core shared)
    (hpre : StepPrecond cid core shared env) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q', runPicoCore cid q shared env k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  cases hrel with
  | trapped htrap hregs hgm hem htrapOut hcs hnqr hmws hri hmdw =>
    exact trapped_refines_stepCore cid q core shared env htrap hregs hgm hem htrapOut hcs hnqr
      hmws hri hmdw
  | pendingWb htrap hpwb hrm hcs hnqr hwb =>
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    exact pendingWb_refines_stepCore cid q core shared env htrap hpwb hrm hcs hnqr hwb hpre
  | clean htrap hpwb hcb =>
    cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      have hnqrPc := noQuantaRdAt_of_stepPrecond cid core shared env htrap hpwb hpre
      obtain ⟨k1, q1, hk1, hrun1, hcb1, hst1⟩ :=
        fetchWait_to_ready cid q core shared env hrm hcs hst hbr hnpc hfmi hnqr hnqrPc
      have hnotW : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q1.core.exec.cpu_state = cpuStateFetch ∧
            (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
        rcases hst1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inr h2⟩
      obtain ⟨k2, hk2, q2, hrun2, hrel2⟩ :=
        readyClean_refines_stepCore cid q1 core shared env htrap hpwb hcb1 hnotW hpre
      refine ⟨k1 + k2, by omega, q2, ?_, hrel2⟩
      rw [runPicoCore_add, hrun1]
      exact hrun2
    | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      exact readyLdRs1_refines_stepCore cid q core shared env htrap hpwb hrm hcs hst hsa hbr hpc
        hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hpre
    | readyJal hrm hcs hbr hnqr hdec hop hwb =>
      exact readyClean_refines_stepCore cid q core shared env htrap hpwb
        (.readyJal hrm hcs hbr hnqr hdec hop hwb) (Or.inr ⟨hcs, Or.inr hbr⟩) hpre
    | stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb =>
      have hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q.core.exec.cpu_state = cpuStateFetch ∧
            (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)) := by
        cases hwb with
        | normal hst _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
        | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inr hbr⟩
        | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
      exact readyClean_refines_stepCore cid q core shared env htrap hpwb
        (.stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb) hnotW hpre

/-! ## 2b. Stream Single-Instruction Core Refinement (`qPicoRv32_refines_stepCore_stream`) -/

/-- Stream step precondition: `StepPrecond` plus the minimal silicon E2 branch-target guard for
taken branches that incur `mem_ready = false` wait states while draining the in-flight sequential
prefetch (when `tgtPc` is decoded during `M0`/`M2`, or when an unaligned `tgtPc[1] = 1` causes
`mem_rdata_latched` to momentarily present `(0#16 ++ nextWord[31:16])`). -/
@[expose] def StepPrecondStream (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) : Prop :=
  StepPrecond cid core shared env ∧
  if core.trapped = true then True
  else match core.pendingWb with
  | some _ => True
  | none =>
    let pc32 := core.pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid shared pc32) (bioFetchWord32 cid shared pc32) with
    | none => True
    | some d =>
      ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
        d.instr.op = k.toOp rs1 rs2 imm64 →
        let nextPc := pc32 + BitVec.ofNat 32 d.size
        let tgtPc := (pc32 + imm64.toBitVec.setWidth 32) &&& ~~~1#32
        let evalRegs := buildKrakenEvalRegs cid core shared env d
        (picoAluEval (picoDecodeAll (picoLatchedWord cid shared pc32))
          (evalRegs.get rs1) (evalRegs.get rs2)).alu_out_0 = 1#1 →
        NoQuantaRdAt cid shared tgtPc ∧
        (tgtPc.getLsbD 1 = true →
          NoQuantaRdWord (0#16 ++ (bioReadWord32 cid shared nextPc).extractLsb' 16 16))

/-- Dispatch a decoded non-`JAL` instruction in `CleanBoundary.readyLdRs1` over arbitrary
`(envs, readys)` with `BusLive readys`, returning full `StreamStepContract`. -/
private theorem readyLdRs1_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys)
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
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hpcpi : q.core.exec.pcpi_insn =
      picoExpandRvc (picoLatchedWord cid shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext cid shared (core.pc &&& ~~~1#32) q.core.mem)
    (hpreS : StepPrecondStream cid core shared (envs t0)) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  rcases hpreS with ⟨hpre, hbrGuard⟩
  dsimp only [StepPrecond] at hpre
  rw [htrap, hpwb] at hpre hbrGuard
  simp only [Bool.false_eq_true, ↓reduceIte] at hpre hbrGuard
  cases hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) with
  | none =>
    rw [hdec] at hpre
    exact illegal_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm
      hcs hs2 hpcpi hmst hmval hpr hri hmrd hmwr hdt hdec hpre
  | some d =>
    rw [hdec] at hpre hbrGuard
    rcases hpre with ⟨href, hnqrNext, hnosmAll⟩
    cases hcrb : checkReadBlock core shared (envs t0) d with
    | some reason =>
      exact readBlock_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb
        hrm hcs hs2 hnoj
        (.readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri
          hmrd hmwr hsec hlmv hdt hphw)
        hdec href hcrb
    | none =>
      let w := picoLatchedWord cid shared (core.pc &&& ~~~1#32)
      have hbd : bioDecode (w.extractLsb' 0 16) w = some d := by
        rw [bioDecode_picoLatchedWord]; exact hdec
      have hex := picoDecode_exact w
      dsimp only [PicoDecodeExact] at hex
      rw [hbd] at hex
      rcases hex with ⟨_, hspec⟩
      cases hspec with
      | jal rd imm64 _ _ _ hjal1 =>
        have ⟨_, _, _, _, hd_fl, _⟩ := decStage2_eq_all_fields hs2
        have hcon : (0#1 : BitVec 1) = 1#1 := by rw [← hnoj, hd_fl, hjal1]
        exact absurd hcon (by decide)
      | jalr rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr1 hlui0 hld0 himmC hsh0 hbr0
          hadd hsub =>
        exact jalr_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm
          hcs hst hbr hpc hrd hcm hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb hop hrdDec hrs1 himm htrap0 hjalr1 hlui0 hld0 himmC hsh0 hbr0 hadd hsub
      | branch k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst0
          hbr1 hfl =>
        exact branch_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap
          hpwb hrm hcs hst hsa hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt
          hphw hdec href hnqrNext hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst0
          hbr1 hfl (hbrGuard k rs1 rs2 imm64 hop)
      | load k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 _ hjalr0 hlui0 hld1 hfl =>
        exact load_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap
          hpwb hrm hcs hst hsa hbr hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw
          hdec href hnqrNext hcrb hop hrdDec hrs1 himm htrap0 hjalr0 hlui0 hld1 hfl
      | store k rs1 rs2 imm64 hop hrs1 hrs2 himm htrap0 _ hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl =>
        have hnosm := hnosmAll k rs1 rs2 imm64 hop
        cases k with
        | sb =>
          exact store_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap
            hpwb hrm hcs hst hbr hnpc hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec
            href hnqrNext hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
        | sh =>
          exact store_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap
            hpwb hrm hcs hst hbr hnpc hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec
            href hnqrNext hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
        | sw =>
          exact store_refines_stepCore_stream_explicit cid q core shared envs readys t0 hlive htrap
            hpwb hrm hcs hst hbr hnpc hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec
            href hnqrNext hcrb hop hrs1 hrs2 himm htrap0 hjalr0 hlui0 hld0 himm0 hsh0 hst1 hfl hnosm
      | mul k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap1 hecall0 _ hjalr0 hmul =>
        exact mul_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm
          hcs hst hsa hbr hnpc hrd hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw
          hdec href hnqrNext hcrb hop hrdDec hrs1 hrs2 htrap1 hecall0 hjalr0 hmul
      | lui rd imm64 hop hrdDec himm htrap0 hlui hjal0 hjalr0 hcls1 hbr0 hadd hsub =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.lui rd imm64 hop hrdDec himm htrap0 hlui hjal0 hjalr0 hcls1 hbr0 hadd
            hsub) (notOther_of_lui hop)
      | auipc rd imm64 hop hrdDec himm htrap0 hlui0 hauipc hjal0 hjalr0 hcls1 hbr0 hadd hsub =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.auipc rd imm64 hop hrdDec himm htrap0 hlui0 hauipc hjal0 hjalr0 hcls1 hbr0
            hadd hsub) (notOther_of_auipc hop)
      | aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 hjal0 hjalr0 hlui0 hld0 himmC hsh0 hbr0
          hfl =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.aluImm k rd rs1 imm64 hop hrdDec hrs1 himm htrap0 hjal0 hjalr0 hlui0 hld0
            himmC hsh0 hbr0 hfl) (notOther_of_aluImm hop)
      | shiftImm k rd rs1 sh hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hshC hbr0
          hfl =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.shiftImm k rd rs1 sh hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0
            himm0 hshC hbr0 hfl) (notOther_of_shiftImm hop)
      | aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0
          hbr0 hfl =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.aluReg k rd rs1 rs2 hop hrdDec hrs1 hrs2 htrap0 hjal0 hjalr0 hlui0 hld0
            himm0 hsh0 hst0 hbr0 hfl) (notOther_of_aluReg hop)
      | fence p s hop htrap0 hfence hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0 =>
        exact alu_spec_refines_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
          hst hbr hpc hnpc hrd hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec href
          hnqrNext hcrb (.fence p s hop htrap0 hfence hjal0 hjalr0 hlui0 hld0 himm0 hsh0 hst0 hbr0)
          (notOther_of_fence hop)

/-- Dispatch any non-`fetchWait` `CleanBoundary` over arbitrary `(envs, readys)` with full
`StreamStepContract` (no `BusLive` needed when `CoreAtWbCommit q`). -/
private theorem readyClean_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : ¬CoreAtWbCommit q → BusLive readys)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hcb : CleanBoundary cid q core shared)
    (hnotWait : q.core.exec.cpu_state = cpuStateLdRs1 ∨
      (q.core.exec.cpu_state = cpuStateFetch ∧
        (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)))
    (hpreS : StepPrecondStream cid core shared (envs t0)) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  cases hcb with
  | fetchWait _ hcs hst hbr _ _ _ =>
    exfalso
    rcases hnotWait with h1 | ⟨_, h2 | h2⟩
    · rw [hcs] at h1; exact absurd h1 (by decide)
    · rw [hst] at h2; exact absurd h2 (by decide)
    · rw [hbr] at h2; exact absurd h2 (by decide)
  | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw =>
    have hnl : ¬CoreAtWbCommit q := fun ⟨hc, _⟩ => by rw [hcs] at hc; exact absurd hc (by decide)
    exact readyLdRs1_refines_stepCore_stream cid q core shared envs readys t0 (hlive hnl) htrap
      hpwb hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr hsec
      hlmv hdt hphw hpreS
  | readyJal hrm hcs hbr hnqr hdec hop hwb =>
    have hpre := hpreS.1
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    simp only [Bool.false_eq_true, ↓reduceIte, hdec] at hpre
    exact jal_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb hrm hcs
      hbr hnqr hdec hop hwb hpre.1
  | stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb =>
    have hpre := hpreS.1
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    simp only [Bool.false_eq_true, ↓reduceIte, hdec] at hpre
    exact stalledPureWb_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap
      hpwb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb hpre.2.1

/-- **Explicit Master Stream Single-Instruction Core Refinement
(`qPicoRv32_refines_stepCore_stream_explicit`, closing R2 M2 & R3 M5):**
Strengthens `qPicoRv32_refines_stepCore_stream` with:
1. Weakened bus liveness: `BusLive readys` is required ONLY when `core.trapped = false ∧
   ¬CoreAtWbCommit q` (trapped cores and writeback-parked cores need ZERO `BusLive` assumption!).
2. Exact sampling & post-block boundary contract (`StreamStepContract`):
   - `core.trapped = true ∨ CoreAtWbCommit q → k = 1 ∧ tRd = t0 ∧ tWb = t0`;
   - `q.core.exec.cpu_state = cpuStateLdRs1 → tRd = t0`;
   - every writeback block lands in `CoreAtWbCommit q'` with `tWb = t0 + k - 1`, so consecutive
     blocked steps sample `(envs t)` on EVERY cycle `t, t+1, ...` (proving 1-cycle `quantum`
     pulse liveness directly from the headline statement!). -/
theorem qPicoRv32_refines_stepCore_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : (core.trapped = false ∧ ¬CoreAtWbCommit q) → BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hpreS : ∀ t, StepPrecondStream cid core shared (envs t)) :
    ∃ k tRd tWb, ∃ q',
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', status) := stepCore cid core shared stepEnv
      StreamStepContract q q' core status t0 k tRd tWb ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  cases hrel with
  | trapped htrap hregs hgm hem htrapOut hcs hnqr hmws hri hmdw =>
    exact trapped_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hregs hgm
      hem htrapOut hcs hnqr hmws hri hmdw
  | pendingWb htrap hpwb hrm hcs hnqr hwb =>
    have hpre := (hpreS t0).1
    dsimp only [StepPrecond] at hpre
    rw [htrap, hpwb] at hpre
    exact pendingWb_refines_stepCore_stream_explicit cid q core shared envs readys t0 htrap hpwb
      hrm hcs hnqr hwb hpre
  | clean htrap hpwb hcb =>
    cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      have hnotWb : ¬CoreAtWbCommit q := fun ⟨_, h⟩ => by
        rcases h with hs | hb
        · rw [hst] at hs; exact absurd hs (by decide)
        · rw [hbr] at hb; exact absurd hb (by decide)
      have hbl : BusLive readys := hlive ⟨htrap, hnotWb⟩
      have hnqrPc := noQuantaRdAt_of_stepPrecond cid core shared (envs t0) htrap hpwb (hpreS t0).1
      obtain ⟨k1, q1, hk1, hrun1, hcb1, hst1⟩ :=
        fetchWait_to_ready_stream cid q core shared envs readys t0 hbl hrm hcs hst hbr hnpc
          hfmi hnqr hnqrPc
      have hnotW : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q1.core.exec.cpu_state = cpuStateFetch ∧
            (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
        rcases hst1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inr h2⟩
      obtain ⟨k2, tRd, tWb, q2, ⟨hk2, hlo2, hmid2, hhi2, _, _, hbp2, hblk2⟩, hrun2, hrel2⟩ :=
        readyClean_refines_stepCore_stream cid q1 core shared envs readys (t0 + k1) (fun _ => hbl)
          htrap hpwb hcb1 hnotW (hpreS (t0 + k1))
      refine ⟨k1 + k2, tRd, tWb, q2, ?_, ?_, hrel2⟩
      · refine ⟨by omega, by omega, hmid2, by omega, ?_, ?_, hbp2, ?_⟩
        · rintro (ht | hwb)
          · rw [htrap] at ht; cases ht
          · exact absurd hwb hnotWb
        · intro hc; rw [hcs] at hc; exact absurd hc (by decide)
        · intro hblk; have h := hblk2 hblk; omega
      · rw [runPicoCoreStream_add, hrun1]; exact hrun2
    | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      have hnotWb : ¬CoreAtWbCommit q := fun ⟨hc, _⟩ => by
        rw [hcs] at hc; exact absurd hc (by decide)
      exact readyLdRs1_refines_stepCore_stream cid q core shared envs readys t0
        (hlive ⟨htrap, hnotWb⟩) htrap hpwb hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi
        hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw (hpreS t0)
    | readyJal hrm hcs hbr hnqr hdec hop hwb =>
      exact readyClean_refines_stepCore_stream cid q core shared envs readys t0
        (fun h => hlive ⟨htrap, h⟩) htrap hpwb (.readyJal hrm hcs hbr hnqr hdec hop hwb)
        (Or.inr ⟨hcs, Or.inr hbr⟩) (hpreS t0)
    | stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb =>
      have hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q.core.exec.cpu_state = cpuStateFetch ∧
            (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)) := by
        cases hwb with
        | normal hst _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
        | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inr hbr⟩
        | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
      exact readyClean_refines_stepCore_stream cid q core shared envs readys t0
        (fun h => hlive ⟨htrap, h⟩) htrap hpwb
        (.stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb) hnotW (hpreS t0)

/-- **Master Stream Single-Instruction Core Refinement (`qPicoRv32_refines_stepCore_stream`):**
Backwards-compatible projection of `qPicoRv32_refines_stepCore_stream_explicit`. -/
theorem qPicoRv32_refines_stepCore_stream (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hpreS : ∀ t, StepPrecondStream cid core shared (envs t)) :
    ∃ k tRd tWb, ∃ q',
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore cid core shared stepEnv
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨k, tRd, tWb, q', hc, hrun, hrel'⟩ :=
    qPicoRv32_refines_stepCore_stream_explicit cid q core shared envs readys t0 (fun _ => hlive)
      hrel hpreS
  exact ⟨k, tRd, tWb, q', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hrun, hrel'⟩

/-! ## 3. Arbitrary Bus Wait-State Stuttering (`mem_ready = false`) -/

theorem runPicoCoreList_append (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (rs1 rs2 : List Bool) :
    runPicoCoreList cid q shared env (rs1 ++ rs2) =
      let (q1, sh1) := runPicoCoreList cid q shared env rs1
      runPicoCoreList cid q1 sh1 env rs2 := by
  induction rs1 generalizing q shared with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, runPicoCoreList]
    exact ih _ _

theorem runPicoCoreList_replicate_true (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (k : Nat) :
    runPicoCoreList cid q shared env (List.replicate k true) = runPicoCore cid q shared env k := by
  induction k generalizing q shared with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, runPicoCoreList, runPicoCore]
    exact ih _ _

/-- A single `mem_ready = false` wait cycle during an active instruction fetch (`fetching1`/
`fetching2`) preserves both `CleanBoundary.fetchWait` and the active bus transaction
`mem_valid = 1#1 ∧ mem_instr = 1#1`. -/
private theorem wait_stutter_step_preserves_bus (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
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
      q'.core.mem.mem_valid = 1#1 ∧ q'.core.mem.mem_instr = 1#1 ∧
      q'.core.exec.cpu_state = cpuStateFetch ∧
      q'.core.exec.latched_store = 0#1 ∧
      q'.core.exec.latched_branch = 0#1 ∧
      CleanBoundary cid q' core shared := by
  obtain ⟨q', hstep, hcb'⟩ :=
    stepPicoCore_wait_stutter cid q core shared env hrm hcs hst hbr hnpc hfmi hnqr hbus
  have hdt_mst : q.core.dec.decoder_trigger = 0#1 ∧ q.core.mem.mem_state = 1#2 ∧
      q.core.mem.mem_do_rinst = 1#1 ∧ q.core.mem.mem_do_rdata = 0#1 ∧
      q.core.mem.mem_do_wdata = 0#1 ∧
      (((core.pc &&& ~~~1#32).getLsbD 1 = true → q.core.mem.prefetched_high_word = 0#1) ∨
       q.core.mem.mem_la_secondword = 1#1) := by
    cases hfmi with
    | idle _ hval _ _ _ _ _ _ => exact absurd (hval.symm.trans hbus.1) (by decide)
    | phwPending _ _ hval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hval.symm.trans hbus.1) (by decide)
    | prefetchedRaw _ _ hval _ _ _ _ _ _ _ _ =>
      exact absurd (hval.symm.trans hbus.1) (by decide)
    | prefetchedStage1 _ hval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hval.symm.trans hbus.1) (by decide)
    | prefetchedStage2 _ hval _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hval.symm.trans hbus.1) (by decide)
    | fetching1 hmst _ _ hri hrd hwr _ _ _ hdt _ hnophw =>
      exact ⟨hdt, hmst, hri, hrd, hwr, Or.inl hnophw⟩
    | fetching2 _ _ hmst _ _ hri hrd hwr hsec _ _ _ hdt =>
      exact ⟨hdt, hmst, hri, hrd, hwr, Or.inr hsec⟩
  rcases hdt_mst with ⟨hdt, hmst, hri, hrd, hwr, hnoUse⟩
  have hstF : hwCoreStall shared env
      (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).2 = false := by
    let inp := mkPicoCoreIn cid q shared env false
    let wb := wbCombEval { resetn := inp.resetn, exec := q.core.exec, dec := q.core.dec }
    have hwen : wb.cpuregs_wen = 0#1 := by
      dsimp only [wb, wbCombEval]; rw [hst, hbr]; simp
    have hr1 : wb.cpuregs_ren1 = 0#1 := by
      dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateFetch, cpuStateLdRs1]
    have hr2 : wb.cpuregs_ren2 = 0#1 := by
      dsimp only [wb, wbCombEval]; rw [hcs]; simp [cpuStateFetch, cpuStateLdRs1]
    let regsIn : PicoRegsBioIn :=
      { reset_n := inp.resetn, wen := wb.cpuregs_wen, ren1 := wb.cpuregs_ren1
      , ren2 := wb.cpuregs_ren2, waddr := wb.cpuregs_waddr, raddr1 := wb.cpuregs_raddr1
      , raddr2 := wb.cpuregs_raddr2, wdata := wb.cpuregs_wdata
      , regfifo_rdata_0 := inp.regfifo_rdata_0, regfifo_rdata_1 := inp.regfifo_rdata_1
      , regfifo_rdata_2 := inp.regfifo_rdata_2, regfifo_rdata_3 := inp.regfifo_rdata_3
      , gpio_pins := inp.gpio_pins, aggregated_events := inp.aggregated_events
      , core_id := inp.core_id, clk_count := inp.clk_count }
    have hregsNo := picoRegsBio_ren_zero_no_read_stall q.cpuregs regsIn hr1 hr2
    have hfw0 : (picoRegsBioEvalOut q.cpuregs regsIn).regfifo_wr = 0#4 := by
      dsimp only [picoRegsBioEvalOut, regsIn]; rw [hwen]; simp
    have hqh0 : (picoRegsBioEvalOut q.cpuregs regsIn).quanta_halt = 0#1 := by
      have ha1 : (regsIn.raddr1 == 20#6) = false := by
        dsimp only [regsIn, wb, wbCombEval]
        apply beq_false_of_ne; intro h; apply hnqr.1
        apply BitVec.eq_of_toNat_eq
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.zero_shiftLeft, Nat.zero_or] at hn
        exact hn
      have ha2 : (regsIn.raddr2 == 20#6) = false := by
        dsimp only [regsIn, wb, wbCombEval]
        apply beq_false_of_ne; intro h; apply hnqr.2
        apply BitVec.eq_of_toNat_eq
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.zero_shiftLeft, Nat.zero_or] at hn
        exact hn
      dsimp only [picoRegsBioEvalOut]; rw [ha1, ha2]; dsimp only [regsIn]; rw [hwen]; simp
    dsimp only [hwCoreStall, picoRv32EvalStep]
    change (((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_rd.getLsbD 0 && _) || _ || _ || _ ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).regfifo_wr.getLsbD 0 && _) || _ || _ || _ ||
      (((picoRegsBioEvalOut q.cpuregs regsIn).quanta_halt != 0#1) && !env.quantum) ||
      ((picoRegsBioEvalOut q.cpuregs regsIn).stalling_for_event != 0#1)) = false
    rw [hregsNo.1, hregsNo.2, hfw0, hqh0]; simp
  have hq'Eq : q' = (picoRv32EvalStep q (mkPicoCoreIn cid q shared env false)).1 := by
    have hs := hstep
    rw [stepPicoCore_eq_eval] at hs
    dsimp only at hs
    rw [hstF] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact (Prod.mk.inj hs).1.symm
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
    intro mr
    dsimp only [memCombEval]; rw [hbr, hwbNp, bv1_ofBool_f]
    rcases hnoUse with hnophw | hsec
    · have hbit1 : (((core.pc &&& ~~~1#32).extractLsb' 1 31).extractLsb' 0 1 != 0#1) =
          (core.pc &&& ~~~1#32).getLsbD 1 := by
        have hb : ((core.pc &&& ~~~1#32).extractLsb' 1 31).extractLsb' 0 1 =
            BitVec.ofBool ((core.pc &&& ~~~1#32).getLsbD 1) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi0 : i = 0 := by omega
          subst hi0; simp
        rw [hb]; cases (core.pc &&& ~~~1#32).getLsbD 1 <;> rfl
      rw [hbit1]
      cases hp1 : (core.pc &&& ~~~1#32).getLsbD 1
      · simp
      · simp [hnophw hp1]
    · simp [hsec]
  refine ⟨q', hstep, ?_, ?_, ?_, ?_, ?_, hcb'⟩
  · rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
    rw [hmcXfer, hrm.2.2.2.2.1, hmst, hbus.1]; simp
  · rw [hq'Eq]; dsimp only [picoRv32EvalStep, stepMemIfEval, mkPicoCoreIn]
    rw [hrm.2.2.2.2.1, hmst, hbus.2]; simp
  · rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
    dsimp only [fsmFetchEval]; rw [hdt, hcs]; rfl
  · rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
  · rw [hq'Eq]; dsimp only [picoRv32EvalStep]
    rw [stepCpuFsmEval_fetch_eq _ rfl hcs hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1]
    dsimp only [fsmFetchEval]; rw [hdt]; rfl

/-- Arbitrary `w` consecutive `mem_ready = false` bus wait cycles during an active instruction
fetch stutter silently, preserving `CoreBoundaryRel` and `shared`. -/
theorem qPicoRv32_wait_stutter_many (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (w : Nat)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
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
      runPicoCoreList cid q shared env (List.replicate w false) = (q', shared) ∧
      CoreBoundaryRel cid q' core shared := by
  induction w generalizing q with
  | zero =>
    exact ⟨q, rfl, .clean htrap hpwb (.fetchWait hrm hcs hst hbr hnpc hfmi hnqr)⟩
  | succ m ih =>
    obtain ⟨q1, hstep1, hv1, hi1, hcs1, hst1, hbr1, hcb1⟩ :=
      wait_stutter_step_preserves_bus cid q core shared env hrm hcs hst hbr hnpc hfmi hnqr hbus
    cases hcb1 with
    | fetchWait hrm1 hcs1' hst1' hbr1' hnpc1 hfmi1 hnqr1 =>
      obtain ⟨q', hrun', hrel'⟩ :=
        ih q1 hrm1 hcs1' hst1' hbr1' hnpc1 hfmi1 hnqr1 ⟨hv1, hi1⟩
      refine ⟨q', ?_, hrel'⟩
      simp only [List.replicate_succ, runPicoCoreList, hstep1]
      exact hrun'
    | readyLdRs1 _ hcs1' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hcs1] at hcs1'; exact absurd hcs1' (by decide)
    | readyJal _ _ hbr1' _ _ _ _ =>
      rw [hbr1] at hbr1'; exact absurd hbr1' (by decide)
    | stalledPureWb _ _ _ _ _ _ _ _ _ hwb1 =>
      cases hwb1 with
      | normal hst1' _ _ _ _ _ _ => rw [hst1] at hst1'; exact absurd hst1' (by decide)
      | jal _ hbr1' _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hbr1] at hbr1'; exact absurd hbr1' (by decide)
      | jalr hst1' _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst1] at hst1'; exact absurd hst1' (by decide)

/-- Composing `w` leading `mem_ready = false` instruction-fetch wait cycles with
`qPicoRv32_refines_stepCore` yields a `List Bool` hardware trace refining `stepCore`. -/
theorem qPicoRv32_refines_stepCore_with_waits (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv) (w : Nat)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateFetch)
    (hst : q.core.exec.latched_store = 0#1)
    (hbr : q.core.exec.latched_branch = 0#1)
    (hnpc : q.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hfmi : FetchMemInv cid shared (core.pc &&& ~~~1#32)
      q.core.mem q.core.dec q.core.exec.pcpi_insn)
    (hnqr : FetchNoQuantaRd q.core.dec)
    (hbus : q.core.mem.mem_valid = 1#1 ∧ q.core.mem.mem_instr = 1#1)
    (hpre : StepPrecond cid core shared env) :
    let (core', shared', _) := stepCore cid core shared env
    ∃ k ≥ 1, ∃ q',
      runPicoCoreList cid q shared env (List.replicate w false ++ List.replicate k true) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨q1, hw, hrel1⟩ :=
    qPicoRv32_wait_stutter_many cid q core shared env w htrap hpwb hrm hcs hst hbr hnpc hfmi
      hnqr hbus
  obtain ⟨k, hk, q2, hrun, hrel2⟩ := qPicoRv32_refines_stepCore cid q1 core shared env hrel1 hpre
  refine ⟨k, hk, q2, ?_, hrel2⟩
  rw [runPicoCoreList_append, hw]
  dsimp only
  rw [runPicoCoreList_replicate_true]
  exact hrun

/-! ## 4. Multi-Step Inductive Trace Refinement (`qPicoRv32_refines_bioCoreSteps`) -/

/-- Execute a finite sequence of single-core `BioIsa.Step.stepCore` steps driven by per-step
external environments `envs`. -/
@[expose] def bioCoreSteps (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) :
    List BioCoreEnv → BioCoreState × BioSharedState
  | [] => (core, shared)
  | env :: rest =>
    let (core', shared', _) := stepCore cid core shared env
    bioCoreSteps cid core' shared' rest

/-- Every step along a `bioCoreSteps` trace satisfies `StepPrecond`. -/
@[expose] def TraceStepPrecond (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) :
    List BioCoreEnv → Prop
  | [] => True
  | env :: rest =>
    StepPrecond cid core shared env ∧
    let (core', shared', _) := stepCore cid core shared env
    TraceStepPrecond cid core' shared' rest

/-- Execute a cycle-by-cycle `stepPicoCore` hardware trace with per-cycle `(env, memReady)`. -/
@[expose] def runPicoCoreTrace (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState) :
    List (BioCoreEnv × Bool) → PicoRv32State × BioSharedState
  | [] => (q, shared)
  | (env, mr) :: rest =>
    let (q1, sh1) := stepPicoCore cid q shared env mr
    runPicoCoreTrace cid q1 sh1 rest

/-- Expand per-step architectural environments `envs` by per-step hardware cycle counts `counts`
(holding each step's `env` constant across its `k ≥ 1` active cycles with `memReady = true`). -/
@[expose] def expandStepEnvs : List BioCoreEnv → List Nat → List (BioCoreEnv × Bool)
  | [], _ => []
  | _, [] => []
  | env :: rest, k :: ks => List.replicate k (env, true) ++ expandStepEnvs rest ks

theorem runPicoCoreTrace_append (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (t1 t2 : List (BioCoreEnv × Bool)) :
    runPicoCoreTrace cid q shared (t1 ++ t2) =
      let (q1, sh1) := runPicoCoreTrace cid q shared t1
      runPicoCoreTrace cid q1 sh1 t2 := by
  induction t1 generalizing q shared with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨env, mr⟩
    simp only [List.cons_append, runPicoCoreTrace]
    exact ih _ _

theorem runPicoCoreTrace_replicate (cid : CoreId) (q : PicoRv32State) (shared : BioSharedState)
    (env : BioCoreEnv) (k : Nat) :
    runPicoCoreTrace cid q shared (List.replicate k (env, true)) =
      runPicoCore cid q shared env k := by
  induction k generalizing q shared with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, runPicoCoreTrace, runPicoCore]
    exact ih _ _

/-- **Full Multi-Instruction Inductive Refinement Theorem (`qPicoRv32_refines_bioCoreSteps`):**
For any sequence of per-step environments `envs` satisfying `TraceStepPrecond`, starting from any
`CoreBoundaryRel`-related `(q, core, shared)`, there exists a matching sequence of positive
per-step cycle counts `counts` (`counts.length = envs.length`, every `c ∈ counts` satisfies
`c ≥ 1`) such that executing fabricated `qPicoRv32` along `expandStepEnvs envs counts` lands in
the exact final `shared'` and re-establishes `CoreBoundaryRel cid q' core' shared'`. -/
theorem qPicoRv32_refines_bioCoreSteps (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : List BioCoreEnv)
    (hrel : CoreBoundaryRel cid q core shared)
    (hpre : TraceStepPrecond cid core shared envs) :
    let (core', shared') := bioCoreSteps cid core shared envs
    ∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = envs.length ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid q shared (expandStepEnvs envs counts) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  induction envs generalizing q core shared with
  | nil =>
    exact ⟨[], q, rfl, (fun _ h => nomatch h), rfl, hrel⟩
  | cons env rest ih =>
    rcases hpre with ⟨hpre1, hpreRest⟩
    obtain ⟨k1, hk1, q1, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore cid q core shared env hrel hpre1
    obtain ⟨ks, q2, hlen, hpos, hrun2, hrel2⟩ :=
      ih q1 (stepCore cid core shared env).1 (stepCore cid core shared env).2.1 hrel1 hpreRest
    refine ⟨k1 :: ks, q2, by simp [hlen], ?_, ?_, hrel2⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hk1
      · exact hpos c hmem
    · dsimp only [expandStepEnvs]
      rw [runPicoCoreTrace_append, runPicoCoreTrace_replicate, hrun1]
      exact hrun2

/-- Constant-environment corollary of `qPicoRv32_refines_bioCoreSteps`: `n` architectural steps
under a fixed `env` are simulated by `K ≥ n` cycles of `runPicoCore`. -/
theorem qPicoRv32_refines_bioCoreSteps_constEnv (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv) (n : Nat)
    (hrel : CoreBoundaryRel cid q core shared)
    (hpre : TraceStepPrecond cid core shared (List.replicate n env)) :
    let (core', shared') := bioCoreSteps cid core shared (List.replicate n env)
    ∃ K ≥ n, ∃ q', runPicoCore cid q shared env K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  induction n generalizing q core shared with
  | zero =>
    exact ⟨0, Nat.le_refl 0, q, rfl, hrel⟩
  | succ m ih =>
    simp only [List.replicate_succ, TraceStepPrecond] at hpre
    rcases hpre with ⟨hpre1, hpreRest⟩
    obtain ⟨k1, hk1, q1, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore cid q core shared env hrel hpre1
    obtain ⟨K2, hK2, q2, hrun2, hrel2⟩ :=
      ih q1 (stepCore cid core shared env).1 (stepCore cid core shared env).2.1 hrel1 hpreRest
    refine ⟨k1 + K2, by omega, q2, ?_, hrel2⟩
    rw [runPicoCore_add, hrun1]
    exact hrun2

/-- Monotone chronological alignment between a list of architectural step environments `stepEnvs`
and a per-cycle hardware stream `envs : Nat → BioCoreEnv` over `[t0, t0 + K)`: step `i` consumes
`k_i ≥ 1` cycles (`∑ k_i = K`), sampling `clkCount` at `tRd_i` and `quantum` at `tWb_i` within its
window `t_i ≤ tRd_i ≤ tWb_i < t_{i+1}`. -/
@[expose] def StreamSampleAligned (envs : Nat → BioCoreEnv) :
    Nat → Nat → List BioCoreEnv → Prop
  | _, K, [] => K = 0
  | t0, K, e :: rest =>
    ∃ k1 tRd tWb,
      k1 ≥ 1 ∧ k1 ≤ K ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k1 ∧
      e = { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } ∧
      StreamSampleAligned envs (t0 + k1) (K - k1) rest

/-- Strengthened chronological alignment preserving per-step writeback-stall liveness (R3 M5):
after any writeback block (`.blocked .quantum`, `.blocked (.fifoFull _)`, `.blockedWriteback _`),
the next architectural step executes in exact `k = 1` cycle with `tRd = tWb = t0`, sampling
`(envs t0).quantum` on EVERY consecutive cycle until a 1-cycle `quantum` pulse arrives. -/
@[expose] def StreamSampleAlignedExplicit (cid : CoreId) (envs : Nat → BioCoreEnv) :
    Bool → BioCoreState → BioSharedState → Nat → Nat → List BioCoreEnv → Prop
  | _, _, _, _, K, [] => K = 0
  | wbReady, core, shared, t0, K, e :: rest =>
    ∃ k1 tRd tWb,
      k1 ≥ 1 ∧ k1 ≤ K ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k1 ∧
      e = { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } ∧
      (wbReady = true → k1 = 1 ∧ tRd = t0 ∧ tWb = t0) ∧
      ∀ c1 sh1 st1, stepCore cid core shared e = (c1, sh1, st1) →
        let wbReady1 : Bool :=
          match st1 with
          | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => true
          | _ => false
        ((∃ r, st1 = .blocked r ∨ st1 = .blockedWriteback r) → tWb = t0 + k1 - 1) ∧
        StreamSampleAlignedExplicit cid envs wbReady1 c1 sh1 (t0 + k1) (K - k1) rest

theorem streamSampleAligned_of_explicit {cid envs wbReady core shared t0 K stepEnvs}
    (h : StreamSampleAlignedExplicit cid envs wbReady core shared t0 K stepEnvs) :
    StreamSampleAligned envs t0 K stepEnvs := by
  induction stepEnvs generalizing wbReady core shared t0 K with
  | nil => exact h
  | cons e rest ih =>
    rcases h with ⟨k1, tRd, tWb, hk1, hle, h1, h2, h3, he, _, hrest⟩
    rcases hst : stepCore cid core shared e with ⟨c1, sh1, st1⟩
    exact ⟨k1, tRd, tWb, hk1, hle, h1, h2, h3, he, ih (hrest c1 sh1 st1 hst).2⟩

/-- **Explicit Multi-Instruction Stream Refinement
(`qPicoRv32_refines_bioCoreSteps_stream_explicit`, closing R3 M5):**
Strengthens `qPicoRv32_refines_bioCoreSteps_stream` with `StreamSampleAlignedExplicit`, exposing
exact 1-cycle post-writeback-block sampling so clients can prove liveness under 1-cycle `quantum`
pulses directly from the headline theorem. -/
theorem qPicoRv32_refines_bioCoreSteps_stream_explicit (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat) (wbReady : Bool)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hwbR : wbReady = true → CoreAtWbCommit q)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAlignedExplicit cid envs wbReady core shared t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  induction n generalizing q core shared t0 wbReady with
  | zero =>
    exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, rfl, hrel⟩
  | succ m ih =>
    obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo1, hmid1, hhi1, h1c1, _, hbp1, hblk1⟩, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore_stream_explicit cid q core shared envs readys t0 (fun _ => hlive)
        hrel (fun t => hInvPre core shared t hInv0)
    let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let core1 := (stepCore cid core shared e1).1
    let sh1 := (stepCore cid core shared e1).2.1
    let st1 := (stepCore cid core shared e1).2.2
    let wbReady1 : Bool :=
      match st1 with
      | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => true
      | _ => false
    have hwbR1 : wbReady1 = true → CoreAtWbCommit q1 := by
      have hbp : BlockBoundaryPost (stepCore cid core shared e1).2.2 q1 := hbp1
      dsimp only [wbReady1, st1]
      cases hst : (stepCore cid core shared e1).2.2 with
      | blocked r =>
        cases r with
        | quantum => intro _; rw [hst] at hbp; exact hbp
        | fifoFull _ => intro _; rw [hst] at hbp; exact hbp
        | fifoEmpty _ | event | disabled | trapped => intro h; cases h
      | blockedWriteback _ => intro _; rw [hst] at hbp; exact hbp
      | stepped | trapped => intro h; cases h
    have hInv1 : Inv core1 sh1 := hInvNext core shared tRd tWb hInv0
    obtain ⟨K2, restEnvs, q2, hK2, hlen2, halign2, hrun2, hrel2⟩ :=
      ih q1 core1 sh1 (t0 + k1) wbReady1 hrel1 hwbR1 hInv1
    refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2], ?_, ?_, hrel2⟩
    · refine ⟨k1, tRd, tWb, hk1, by omega, hlo1, hmid1, hhi1, rfl,
        fun h => h1c1 (Or.inr (hwbR h)), fun c1' sh1' st1' hst => ?_⟩
      have hblk1' : (∃ r, st1 = .blocked r ∨ st1 = .blockedWriteback r) → tWb = t0 + k1 - 1 :=
        hblk1
      have hEq : core1 = c1' ∧ sh1 = sh1' ∧ st1 = st1' := by
        dsimp only [core1, sh1, st1]; rw [hst]; exact ⟨rfl, rfl, rfl⟩
      rcases hEq with ⟨rfl, rfl, rfl⟩
      refine ⟨hblk1', ?_⟩
      rw [Nat.add_sub_cancel_left]; exact halign2
    · dsimp only [bioCoreSteps]
      rw [runPicoCoreStream_add, hrun1]
      exact hrun2

/-- **Full Multi-Instruction Stream Refinement Theorem (`qPicoRv32_refines_bioCoreSteps_stream`):**
Backwards-compatible projection of `qPicoRv32_refines_bioCoreSteps_stream_explicit`. -/
theorem qPicoRv32_refines_bioCoreSteps_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream_explicit cid q core shared envs readys t0 n false hlive
      hrel (fun h => nomatch h) Inv hInv0 hInvPre hInvNext
  exact ⟨K, stepEnvs, q', hK, hlen, streamSampleAligned_of_explicit halign, hrun, hrel'⟩

/-! ## 5. Hardware Reset Establishment & End-to-End From-Reset Theorem -/

/-- **Reset Establishment for Arbitrary `memReady` (`qPicoRv32_reset_establishes_rel_any_mr`):**
Asserting active-low reset (`rstInp.resetn = 0#1`) for one cycle of fabricated `qPicoRv32.stepFn`
followed by one startup cycle under ANY `(env, mr)` establishes `CoreBoundaryRel` for
`BioCoreState.reset core0` with `shared` untouched. -/
theorem qPicoRv32_reset_establishes_rel_any_mr (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool)
    (rstInp : PicoRv32In)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ qPost : PicoRv32State,
      stepPicoCore cid qRst shared env mr = (qPost, shared) ∧
      CoreBoundaryRel cid qPost (BioCoreState.reset core0) shared := by
  let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
  have hqRstEq : qRst = (picoRv32EvalStep q0 rstInp).1 := qPicoRv32_stepFn_next q0 rstInp
  let corePre : BioCoreState :=
    { pc := 0#32, regs := core0.regs, gpioMask := bioGpioMaskReset, eventMask := 0#32
    , trapped := false, pendingWb := none }
  have hrmRst : RegsAndMulInv qRst corePre := by
    rw [hqRstEq]
    dsimp only [RegsAndMulInv, picoRv32EvalStep, wbCombEval, picoRegsBioEvalNext,
      picoFastMulEvalNext, stepCpuFsmEval, corePre, bioGpioMaskReset]
    rw [hrst]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_and, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, bv1_ofBool_f, hregs0, true_and]
    decide
  have hcsRst : qRst.core.exec.cpu_state = cpuStateFetch := by
    rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]; simp
  have hnqrRst : FetchNoQuantaRd qRst.core.dec := by
    rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepDecodeEval, memCombEval, FetchNoQuantaRd]
    rw [hrst]; simp [hnqr0Dec.1, hnqr0Dec.2]
  have hfmiRst : FetchMemInv cid shared 0#32 qRst.core.mem qRst.core.dec
      qRst.core.exec.pcpi_insn := by
    have hdt0 : qRst.core.dec.decoder_trigger = 0#1 := by
      rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepDecodeEval, stepCpuFsmEval, memCombEval]
      rw [hrst]; simp
    have hphw0 : qRst.core.mem.prefetched_high_word = 0#1 := by
      rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval, memCombEval]
      rw [hrst]; simp
    apply FetchMemInv.idle _ _ _ _ _ _ hdt0 (phwInv_of_zero cid shared 0#32 _ hphw0)
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval, stepCpuFsmEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval, stepCpuFsmEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepMemIfEval]; rw [hrst]; simp
  have hwbRst : FetchWbState cid shared qRst .x2 bioStackAddr 0#32 := by
    have hstalu0 : qRst.core.exec.latched_stalu = 0#1 := by
      rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]; simp
    have hrout : qRst.core.exec.reg_out = bioStackAddr := by
      rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]
      simp [bioStackAddr]
    apply FetchWbState.normal _ _ _ _ _ (by decide) hfmiRst
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]; simp
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.not_false, ↓reduceIte]; rfl
    · rw [hstalu0, hrout]; rfl
    · rw [hqRstEq]; dsimp only [picoRv32EvalStep, stepCpuFsmEval]; rw [hrst]
      simp only [QuartzSimp.bv1_zero_ne_zero, Bool.not_false, ↓reduceIte]; rfl
  obtain ⟨qPost, hstepPost, hcbPost⟩ := fetchWb_commit_any_mr cid qRst corePre shared env mr .x2
    bioStackAddr 0#32 hrmRst hcsRst hnqrRst hwbRst (fun _ => hnqrPc0) rfl
  exact ⟨qPost, hstepPost, .clean rfl rfl hcbPost⟩

/-- **Reset Establishment Theorem (`qPicoRv32_reset_establishes_rel`):**
Starting from ANY pre-reset `q0 : PicoRv32State` whose unreset GPR bank abstracts to `core0.regs`
(`absBioRegs q0.cpuregs.regs = core0.regs`) and whose unreset decode read addresses avoid `x20`
(`FetchNoQuantaRd q0.core.dec`, silicon E2), asserting active-low reset (`rstInp.resetn = 0#1`)
for one cycle of fabricated `qPicoRv32.stepFn` (`1,202` FF) followed by one active startup cycle
(`stepPicoCore` committing `x2 := bioStackAddr = 0x0000_0FFF#32`) establishes
`CoreBoundaryRel cid qPost (BioCoreState.reset core0) shared` with `shared` untouched. -/
theorem qPicoRv32_reset_establishes_rel (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rstInp : PicoRv32In)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ qPost : PicoRv32State,
      stepPicoCore cid qRst shared env true = (qPost, shared) ∧
      CoreBoundaryRel cid qPost (BioCoreState.reset core0) shared :=
  qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared env true rstInp hregs0 hnqr0Dec hrst
    hnqrPc0

/-- **End-to-End From-Reset Refinement (`qPicoRv32_reset_and_run_refines`):**
Composes `qPicoRv32_reset_establishes_rel` and `qPicoRv32_refines_bioCoreSteps`: after one
`resetn = 0#1` cycle on fabricated `qPicoRv32.stepFn` and one active startup cycle committing
`x2 := bioStackAddr`, executing any `TraceStepPrecond`-valid sequence `envs` matches
`bioCoreSteps cid (BioCoreState.reset core0) shared envs`. -/
theorem qPicoRv32_reset_and_run_refines (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared : BioSharedState) (startupEnv : BioCoreEnv) (rstInp : PicoRv32In)
    (envs : List BioCoreEnv)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hpre : TraceStepPrecond cid (BioCoreState.reset core0) shared envs) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared envs
    ∃ (counts : List Nat) (q' : PicoRv32State),
      counts.length = envs.length ∧
      (∀ c ∈ counts, c ≥ 1) ∧
      runPicoCoreTrace cid qRst shared ((startupEnv, true) :: expandStepEnvs envs counts) =
        (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨qPost, hstepPost, hrelPost⟩ :=
    qPicoRv32_reset_establishes_rel cid q0 core0 shared startupEnv rstInp hregs0 hnqr0Dec hrst
      hnqrPc0
  obtain ⟨counts, q', hlen, hpos, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps cid qPost (BioCoreState.reset core0) shared envs hrelPost hpre
  refine ⟨counts, q', hlen, hpos, ?_, hrel'⟩
  dsimp only [runPicoCoreTrace]
  rw [hstepPost]
  exact hrun

/-- **Explicit End-to-End From-Reset Stream Refinement
(`qPicoRv32_reset_and_run_stream_refines_explicit`, closing R3 M5):**
Composes `qPicoRv32_reset_establishes_rel_any_mr` with
`qPicoRv32_refines_bioCoreSteps_stream_explicit`, exporting `StreamSampleAlignedExplicit`. -/
theorem qPicoRv32_reset_and_run_stream_refines_explicit (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAlignedExplicit cid envs false (BioCoreState.reset core0) shared (t0 + 1) K
        stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨qPost, hstepPost, hrelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared (envs t0) (readys t0) rstInp
      hregs0 hnqr0Dec hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream_explicit cid qPost (BioCoreState.reset core0) shared envs
      readys (t0 + 1) n false hlive hrelPost (fun h => nomatch h) Inv hInv0 hInvPre hInvNext
  refine ⟨K, stepEnvs, q', hK, hlen, halign, ?_, hrel'⟩
  rw [runPicoCoreStream_add, runPicoCoreStream_one, hstepPost]
  exact hrun

/-- **End-to-End From-Reset Stream Refinement (`qPicoRv32_reset_and_run_stream_refines`):**
Backwards-compatible projection of `qPicoRv32_reset_and_run_stream_refines_explicit`. -/
theorem qPicoRv32_reset_and_run_stream_refines (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_reset_and_run_stream_refines_explicit cid q0 core0 shared rstInp envs readys t0 n
      hlive hregs0 hnqr0Dec hrst hnqrPc0 Inv hInv0 hInvPre hInvNext
  exact ⟨K, stepEnvs, q', hK, hlen, streamSampleAligned_of_explicit halign, hrun, hrel'⟩

/-- **Post-Trap Host Reset Recovery Theorem (`qPicoRv32_trap_reset_recovery`):**
Any trapped `CoreBoundaryRel` state guarantees `q.core.exec.trap = 1#1` (host-observable on
`SFR_DBG0..3[16]`) and directly satisfies the preconditions of
`qPicoRv32_reset_establishes_rel_any_mr`, proving clean host reset recovery preserving unreset
GPRs `x1, x3..x15` and re-initializing `x2 := bioStackAddr`. -/
theorem qPicoRv32_trap_reset_recovery (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (mr : Bool) (rstInp : PicoRv32In)
    (hrel : CoreBoundaryRel cid q core shared)
    (htrap : core.trapped = true)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q.toQ rstInp.toQ).1
    q.core.exec.trap = 1#1 ∧
    ∃ qPost : PicoRv32State,
      stepPicoCore cid qRst shared env mr = (qPost, shared) ∧
      CoreBoundaryRel cid qPost (BioCoreState.reset core) shared := by
  cases hrel with
  | trapped _ hregs _ _ htrapOut _ hnqr _ _ _ =>
    exact ⟨htrapOut,
      qPicoRv32_reset_establishes_rel_any_mr cid q core shared env mr rstInp hregs hnqr hrst
        hnqrPc0⟩
  | pendingWb htr _ _ _ _ _ => rw [htrap] at htr; cases htr
  | clean htr _ _ => rw [htrap] at htr; cases htr

/-- **IMEM Frame Theorem (`coreBoundaryRel_frame_imem`):**
`CoreBoundaryRel` is invariant under any external mutation `sh1 → sh2` (from peer cores, host FIFO/
GPIO/event writes, or DMA into other regions) that preserves `bioReadWord32 cid` on core `cid`'s
instruction memory. -/
theorem coreBoundaryRel_frame_imem (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
    (sh1 sh2 : BioSharedState)
    (himem : ∀ a, bioReadWord32 cid sh2 a = bioReadWord32 cid sh1 a)
    (hrel : CoreBoundaryRel cid q core sh1) :
    CoreBoundaryRel cid q core sh2 := by
  have hmeq : ∀ pc, InstrMemEqAt cid sh1 sh2 pc := fun pc => instrMemEqAt_of_all cid himem pc
  have hfh : ∀ pc, bioFetchHalf cid sh2 pc = bioFetchHalf cid sh1 pc := fun pc => by
    dsimp only [bioFetchHalf, bioReadHalf]; rw [himem pc]
  have hfw : ∀ pc, bioFetchWord32 cid sh2 pc = bioFetchWord32 cid sh1 pc := fun pc => by
    dsimp only [bioFetchWord32, bioReadHalf]; rw [himem pc, himem (pc + 2#32)]
  cases hrel with
  | trapped htr hregs hgm hem htrOut hcs hnqr hmws hri hmdw =>
    exact .trapped htr hregs hgm hem htrOut hcs hnqr hmws hri hmdw
  | pendingWb htr hpwb hrm hcs hnqr hwb =>
    exact .pendingWb htr hpwb hrm hcs hnqr (fetchWbState_of_mem (hmeq _) hwb)
  | clean htr hpwb hcb =>
    refine .clean htr hpwb ?_
    cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      exact .fetchWait hrm hcs hst hbr hnpc (fetchMemInv_of_mem (hmeq _) hfmi) hnqr
    | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      have hpl := picoLatchedWord_eq_of_mem (hmeq (core.pc &&& ~~~1#32))
      exact .readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj (by rw [hpl]; exact hs2)
        (by rw [hpl]; exact hpcpi) hmst hmval hpr hri hmrd hmwr hsec hlmv hdt
        (phwInvNext_of_mem (hmeq _) hphw)
    | readyJal hrm hcs hbr hnqr hdec hop hwb =>
      exact .readyJal hrm hcs hbr hnqr (by rw [hfh, hfw]; exact hdec) hop
        (fetchWbState_of_mem (hmeq _) hwb)
    | stalledPureWb hrm hcs hnqr hdec href hpure hrdEq hdp hnpc hwb =>
      exact .stalledPureWb hrm hcs hnqr (by rw [hfh, hfw]; exact hdec) href hpure hrdEq hdp hnpc
        (fetchWbState_of_mem (hmeq _) hwb)

/-! ## 6. Concrete Non-Vacuity Witness (Reset + `ADDI x1, x0, 42` on Fabricated `qPicoRv32`) -/

/-- Zero-initialized `QVec (BitVec 32) n` helper for concrete witnesses. -/
@[expose] def zeroQVec32 : (n : Nat) → QVec (BitVec 32) n
  | 0 => .nil
  | n + 1 => .cons 0#32 (zeroQVec32 n)

private theorem zeroQVec32_getD (n i : Nat) : (zeroQVec32 n).getD 0#32 i = 0#32 := by
  induction n generalizing i with
  | zero => rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

/-- Core 0 identifier (`Fin 4`). -/
@[expose] def witnessCore0 : CoreId := ⟨0, by decide⟩

/-- Concrete BIO shared state with `ADDI x1, x0, 42` (`0x02a0_0093`) at `pc = 0` and
`NOP` (`0x0000_0013`) at `pc = 4` in core 0's instruction memory. -/
@[expose] def witnessShared : BioSharedState :=
  let im0 : WordMem 10 :=
    (({} : WordMem 10).writeWord 0#10 0x02a0_0093#32).writeWord 1#10 0x0000_0013#32
  { ({} : BioSharedState) with imems := ({} : BioSharedState).imems.set witnessCore0 im0 }

/-- Concrete pre-reset `PicoRv32State` (`1,202` FF) with zeroed `x1..x15` and `rs1 = rs2 = 0`. -/
@[expose] def witnessQ0 : PicoRv32State :=
  let base := PicoRv32State.ofQ (QType.default PicoRv32State.qtype)
  { base with
    core := { base.core with
      dec := { base.core.dec with decoded_rs1 := 0#5, decoded_rs2 := 0#5 } }
    cpuregs := { base.cpuregs with regs := zeroQVec32 15 } }

/-- Active-low reset input (`resetn = 0#1`) for fabricated `qPicoRv32`. -/
@[expose] def witnessRstInp : PicoRv32In :=
  { resetn := 0#1, mem_ready := 0#1, mem_rdata := 0#32
  , regfifo_rdata_0 := 0#32, regfifo_rdata_1 := 0#32
  , regfifo_rdata_2 := 0#32, regfifo_rdata_3 := 0#32
  , gpio_pins := 0#32, aggregated_events := 0#32, core_id := 0#2, clk_count := 0#30 }

/-- **Non-Vacuity Witness (`qPicoRv32_refines_stepCore_nonvacuous`):**
Demonstrates constructively that the hypotheses of `qPicoRv32_reset_establishes_rel` and
`qPicoRv32_refines_stepCore` are satisfiable on fabricated `qPicoRv32` (`1,202` FF): resetting
`witnessQ0`, running one startup cycle, and stepping `ADDI x1, x0, 42` produces `x1 = 42#32`,
`x2 = 0x0000_0FFF#32`, and `pc = 4#32` in both `BioIsa.Step.stepCore` and `qPicoRv32`. -/
theorem qPicoRv32_refines_stepCore_nonvacuous :
    let coreRst := BioCoreState.reset ({} : BioCoreState)
    let env0 : BioCoreEnv := {}
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
    let (core1, shared1, _) := stepCore witnessCore0 coreRst witnessShared env0
    core1.regs.X1 = 42#32 ∧
    core1.regs.X2 = bioStackAddr ∧
    core1.pc = 4#32 ∧
    shared1 = witnessShared ∧
    ∃ (qPost q1 : PicoRv32State) (k : Nat),
      k ≥ 1 ∧
      stepPicoCore witnessCore0 qRst witnessShared env0 true = (qPost, witnessShared) ∧
      CoreBoundaryRel witnessCore0 qPost coreRst witnessShared ∧
      StepPrecond witnessCore0 coreRst witnessShared env0 ∧
      runPicoCore witnessCore0 qPost witnessShared env0 k = (q1, shared1) ∧
      CoreBoundaryRel witnessCore0 q1 core1 shared1 := by
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hregs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    dsimp only [witnessQ0, preCore, absBioRegs, readReg]
    simp only [zeroQVec32_getD]
  have hnqr0Dec : FetchNoQuantaRd witnessQ0.core.dec := ⟨by decide, by decide⟩
  have hrst : witnessRstInp.resetn = 0#1 := rfl
  have hnqrPc0 : NoQuantaRdAt witnessCore0 witnessShared 0#32 := ⟨by decide, by decide⟩
  have hfh : bioFetchHalf witnessCore0 witnessShared 0#32 = 0x0093#16 := by decide
  have hfw : bioFetchWord32 witnessCore0 witnessShared 0#32 = 0x02a0_0093#32 := by decide
  have hdec0 : bioDecode 0x0093#16 0x02a0_0093#32 =
      some { instr := { op := .ADDI .x1 .x0 (.int64 (Int64.ofInt 42)) }
           , size := 4, raddr1 := .x0, raddr2 := .x10, ren1 := true, ren2 := false
           , rd := some .x1 } := rfl
  have hdec : bioDecode (bioFetchHalf witnessCore0 witnessShared (0#32 &&& ~~~1#32))
      (bioFetchWord32 witnessCore0 witnessShared (0#32 &&& ~~~1#32)) =
      some { instr := { op := .ADDI .x1 .x0 (.int64 (Int64.ofInt 42)) }
           , size := 4, raddr1 := .x0, raddr2 := .x10, ren1 := true, ren2 := false
           , rd := some .x1 } := by
    rw [show (0#32 &&& ~~~1#32 : BitVec 32) = 0#32 from rfl, hfh, hfw]; exact hdec0
  have hpre :
    StepPrecond witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessShared {} := by
    dsimp only [StepPrecond, BioCoreState.reset]
    simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    refine ⟨by decide, ⟨by decide, by decide⟩, ?_⟩
    intro k _ _ _ hop
    cases k <;> cases hop
  have hstepEq : stepCore witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessShared {} =
      ({ (BioCoreState.reset ({} : BioCoreState)) with
           regs := { (BioCoreState.reset ({} : BioCoreState)).regs with X1 := 42#32 }
           pc := 4#32 }, witnessShared, .stepped) := by
    dsimp only [stepCore, BioCoreState.reset]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec]
    rfl
  obtain ⟨qPost, hpost, hrelPost⟩ :=
    qPicoRv32_reset_establishes_rel witnessCore0 witnessQ0 preCore witnessShared {} witnessRstInp
      hregs0 hnqr0Dec hrst hnqrPc0
  obtain ⟨k, hk, q1, hrun1, hrel1⟩ :=
    qPicoRv32_refines_stepCore witnessCore0 qPost (BioCoreState.reset {}) witnessShared {}
      hrelPost hpre
  dsimp only
  exact ⟨by rw [hstepEq], by rw [hstepEq]; rfl, by rw [hstepEq], by rw [hstepEq],
    qPost, q1, k, hk, hpost, hrelPost, hpre, hrun1, hrel1⟩

/-- Concrete BIO shared state exercising silicon-realizable stream features in core 0 IMEM:
- `pc = 0`: `ADDI x1, x31, 0` (`0x000F_8093`, reads advancing `clk_count`!)
- `pc = 4`: `ADDI x20, x1, 0` (`0x0000_8A13`, writes `x20`, stalls until 1-cycle `quantum` pulse!)
- `pc = 8`: `EBREAK` (`0x0010_0073`, traps with host-visible `out.trap = 1#1`!)
- `pc = 12`: `NOP` (`0x0000_0013`) -/
@[expose] def witnessSiliconShared : BioSharedState :=
  let im0 : WordMem 10 :=
    ((((({} : WordMem 10).writeWord 0#10 0x000f_8093#32).writeWord 1#10 0x0000_8a13#32).writeWord
      2#10 0x0010_0073#32).writeWord 3#10 0x0000_0013#32)
  { ({} : BioSharedState) with imems := ({} : BioSharedState).imems.set witnessCore0 im0 }

/-- Silicon-realizable per-cycle environment stream: `clkCount` increments every `aclk` cycle and
`quantum` is a 1-cycle pulse every 4 cycles. -/
@[expose] def witnessSiliconEnvs (t : Nat) : BioCoreEnv :=
  { clkCount := BitVec.ofNat 30 (100 + t), quantum := (t % 4 == 3) }

/-- Silicon-realizable `REGISTER_RAM` bus-ready stream: alternates `false, true, false, true, ...`
(1-cycle wait state on every bus transaction). -/
@[expose] def witnessSiliconReadys (t : Nat) : Bool := (t % 2 == 1)

/-- Concrete BIO shared state with `EBREAK` (`0x0010_0073`) at `pc = 0` for trap recovery. -/
@[expose] def witnessTrapShared : BioSharedState :=
  let im0 : WordMem 10 := (({} : WordMem 10).writeWord 0#10 0x0010_0073#32)
  { ({} : BioSharedState) with imems := ({} : BioSharedState).imems.set witnessCore0 im0 }

/-- **Silicon Stream & Trap-Recovery Non-Vacuity Witness
(`qPicoRv32_refines_stream_silicon_nonvacuous`, closing R1 m5 & R3 M5):**
Constructively witnesses on fabricated `qPicoRv32` (`1,202` FF) under alternating `REGISTER_RAM`
wait states (`witnessSiliconReadys`), incrementing `clkCount`, and 1-cycle `quantum` pulses
(`witnessSiliconEnvs`):
1. `qPicoRv32_reset_and_run_stream_refines_explicit` executes `n = 6` chronologically aligned
   architectural steps on `witnessSiliconShared` (`ADDI x1, x31, 0; ADDI x20, x1, 0; EBREAK`),
   **constructively proving** that:
   - `ADDI x1, x31, 0` samples a live `clkCount` (`∃ tRd0 ≥ 1, core'.regs.X1 = 0#2 ++ BitVec.ofNat
     30 (100 + tRd0)`),
   - the 1-cycle `quantum` pulse releases `ADDI x20, x1, 0` within at most 3 blocked cycles, and
   - `EBREAK` reaches `core'.pc = 8#32`, `core'.trapped = true`, and host-visible
     `q'.core.exec.trap = 1#1`!
2. Executing `EBREAK` from reset on `witnessTrapShared` under the same silicon stream reaches a
   trapped state with `qTrap.core.exec.trap = 1#1` and recovers cleanly via
   `qPicoRv32_trap_reset_recovery`. -/
theorem qPicoRv32_refines_stream_silicon_nonvacuous :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
    let coreRst := BioCoreState.reset ({} : BioCoreState)
    (∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 6 ∧ stepEnvs.length = 6 ∧
      StreamSampleAligned witnessSiliconEnvs 1 K stepEnvs ∧
      let (core', shared') := bioCoreSteps witnessCore0 coreRst witnessSiliconShared stepEnvs
      (∃ tRd0 ≥ 1, core'.regs.X1 = 0#2 ++ BitVec.ofNat 30 (100 + tRd0)) ∧
      core'.pc = 8#32 ∧ core'.trapped = true ∧ q'.core.exec.trap = 1#1 ∧
      runPicoCoreStream witnessCore0 qRst witnessSiliconShared witnessSiliconEnvs
        witnessSiliconReadys 0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel witnessCore0 q' core' shared') ∧
    (∃ (K : Nat) (stepEnvs : List BioCoreEnv) (qTrap qRec : PicoRv32State),
      K ≥ 1 ∧ stepEnvs.length = 1 ∧
      StreamSampleAligned witnessSiliconEnvs 1 K stepEnvs ∧
      let (coreT, sharedT) := bioCoreSteps witnessCore0 coreRst witnessTrapShared stepEnvs
      coreT.trapped = true ∧
      qTrap.core.exec.trap = 1#1 ∧
      runPicoCoreStream witnessCore0 qRst witnessTrapShared witnessSiliconEnvs
        witnessSiliconReadys 0 (1 + K) = (qTrap, sharedT) ∧
      stepPicoCore witnessCore0
        (PicoRv32State.ofQ (qPicoRv32.stepFn qTrap.toQ witnessRstInp.toQ).1)
        sharedT (witnessSiliconEnvs (1 + K)) (witnessSiliconReadys (1 + K)) = (qRec, sharedT) ∧
      CoreBoundaryRel witnessCore0 qRec (BioCoreState.reset coreT) sharedT) := by
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hregs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    dsimp only [witnessQ0, preCore, absBioRegs, readReg]; simp only [zeroQVec32_getD]
  have hnqr0Dec : FetchNoQuantaRd witnessQ0.core.dec := ⟨by decide, by decide⟩
  have hrst : witnessRstInp.resetn = 0#1 := rfl
  have hlive : BusLive witnessSiliconReadys := by
    intro t
    by_cases h : t % 2 = 1
    · exact ⟨0, by dsimp only [witnessSiliconReadys]; simp [h]⟩
    · exact ⟨1, by dsimp only [witnessSiliconReadys]; simp; omega⟩
  -- Part 1: 6-step silicon stream run (`ADDI x1, x31, 0; ADDI x20, x1, 0; EBREAK`)
  have hfh0 : bioFetchHalf witnessCore0 witnessSiliconShared 0#32 = 0x8093#16 := by decide
  have hfw0 : bioFetchWord32 witnessCore0 witnessSiliconShared 0#32 = 0x000f_8093#32 := by decide
  have hdec0 : bioDecode (bioFetchHalf witnessCore0 witnessSiliconShared (0#32 &&& ~~~1#32))
      (bioFetchWord32 witnessCore0 witnessSiliconShared (0#32 &&& ~~~1#32)) =
      some { instr := { op := .ADDI .x1 .x31 (.int64 (Int64.ofInt 0)) }
           , size := 4, raddr1 := .x31, raddr2 := .x0, ren1 := true, ren2 := false
           , rd := some .x1 } := by
    rw [show (0#32 &&& ~~~1#32 : BitVec 32) = 0#32 from rfl, hfh0, hfw0]; rfl
  have hfh4 : bioFetchHalf witnessCore0 witnessSiliconShared 4#32 = 0x8a13#16 := by decide
  have hfw4 : bioFetchWord32 witnessCore0 witnessSiliconShared 4#32 = 0x0000_8a13#32 := by decide
  have hdec4 : bioDecode (bioFetchHalf witnessCore0 witnessSiliconShared (4#32 &&& ~~~1#32))
      (bioFetchWord32 witnessCore0 witnessSiliconShared (4#32 &&& ~~~1#32)) =
      some { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
           , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
           , rd := some .x20 } := by
    rw [show (4#32 &&& ~~~1#32 : BitVec 32) = 4#32 from rfl, hfh4, hfw4]; rfl
  have hfh8 : bioFetchHalf witnessCore0 witnessSiliconShared 8#32 = 0x0073#16 := by decide
  have hfw8 : bioFetchWord32 witnessCore0 witnessSiliconShared 8#32 = 0x0010_0073#32 := by decide
  have hdec8 : bioDecode (bioFetchHalf witnessCore0 witnessSiliconShared (8#32 &&& ~~~1#32))
      (bioFetchWord32 witnessCore0 witnessSiliconShared (8#32 &&& ~~~1#32)) = none := by
    rw [show (8#32 &&& ~~~1#32 : BitVec 32) = 8#32 from rfl, hfh8, hfw8]; rfl
  let Inv1 : BioCoreState → BioSharedState → Prop := fun c sh =>
    sh = witnessSiliconShared ∧
    (c.trapped = true ∨ (c.trapped = false ∧ c.pendingWb = none ∧
      (c.pc = 0#32 ∨ c.pc = 4#32 ∨ c.pc = 8#32)))
  have hInv1Pre : ∀ c sh t, Inv1 c sh → StepPrecondStream witnessCore0 c sh
      (witnessSiliconEnvs t) := by
    intro c sh t ⟨hsh, hst⟩; subst hsh
    rcases hst with htr | ⟨htr, hpwb, hpc | hpc | hpc⟩
    · simp [StepPrecondStream, StepPrecond, htr]
    · dsimp only [StepPrecondStream, StepPrecond]; rw [htr, hpwb, hpc]
      simp only [Bool.false_eq_true, ↓reduceIte, hdec0]
      refine ⟨⟨by decide, ⟨by decide, by decide⟩, fun k _ _ _ h => by cases k <;> cases h⟩,
        fun k _ _ _ h => by cases k <;> cases h⟩
    · dsimp only [StepPrecondStream, StepPrecond]; rw [htr, hpwb, hpc]
      simp only [Bool.false_eq_true, ↓reduceIte, hdec4]
      refine ⟨⟨by decide, ⟨by decide, by decide⟩, fun k _ _ _ h => by cases k <;> cases h⟩,
        fun k _ _ _ h => by cases k <;> cases h⟩
    · dsimp only [StepPrecondStream, StepPrecond]; rw [htr, hpwb, hpc]
      simp only [Bool.false_eq_true, ↓reduceIte, hdec8]
      exact ⟨by decide, trivial⟩
  have hInv1Next : ∀ c sh tRd tWb, Inv1 c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (witnessSiliconEnvs tRd).clkCount
        , quantum := (witnessSiliconEnvs tWb).quantum }
      let (c', sh', _) := stepCore witnessCore0 c sh stepEnv
      Inv1 c' sh' := by
    intro c sh tRd tWb ⟨hsh, hst⟩; subst hsh
    dsimp only
    rcases hst with htr | ⟨htr, hpwb, hpc | hpc | hpc⟩
    · dsimp only [stepCore]; rw [htr]; simp [Inv1, htr]
    · dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdec0]; dsimp only
      have hcrb : checkReadBlock c witnessSiliconShared
          { clkCount := (witnessSiliconEnvs tRd).clkCount
          , quantum := (witnessSiliconEnvs tWb).quantum }
          { instr := { op := .ADDI .x1 .x31 (.int64 (Int64.ofInt 0)) }
          , size := 4, raddr1 := .x31, raddr2 := .x0, ren1 := true, ren2 := false
          , rd := some .x1 } = none := rfl
      rw [hcrb]; dsimp only
      have hdp := datapath_aluImm witnessCore0 witnessSiliconShared
        (buildKrakenEvalRegs witnessCore0 c witnessSiliconShared
          { clkCount := (witnessSiliconEnvs tRd).clkCount
          , quantum := (witnessSiliconEnvs tWb).quantum }
          { instr := { op := .ADDI .x1 .x31 (.int64 (Int64.ofInt 0)) }
          , size := 4, raddr1 := .x31, raddr2 := .x0, ren1 := true, ren2 := false
          , rd := some .x1 })
        (0#32 &&& ~~~1#32) 4 (dec := picoDecodeAll 0x000f_8093#32) (k := .addi) (rd := .x1)
        (rs1 := .x31) (imm64 := Int64.ofInt 0) rfl (by decide)
        (by dsimp only [PicoAluImmFlags]; decide)
      simp only [PicoAluImmKind.toOp, show (Reg.x1 == Reg.x0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Option.map_some] at hdp
      dsimp only [execBioDatapath, bioFifoRdMask]; rw [popMaskedFifos_zero, hdp]
      dsimp only [checkWriteBlock, applyDeviceWrite]
      exact ⟨rfl, Or.inr ⟨htr, hpwb, Or.inr (Or.inl rfl)⟩⟩
    · dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdec4]; dsimp only
      have hcrb : checkReadBlock c witnessSiliconShared
          { clkCount := (witnessSiliconEnvs tRd).clkCount
          , quantum := (witnessSiliconEnvs tWb).quantum }
          { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
          , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
          , rd := some .x20 } = none := rfl
      rw [hcrb]; dsimp only
      have hdp := datapath_aluImm witnessCore0 witnessSiliconShared
        (buildKrakenEvalRegs witnessCore0 c witnessSiliconShared
          { clkCount := (witnessSiliconEnvs tRd).clkCount
          , quantum := (witnessSiliconEnvs tWb).quantum }
          { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
          , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
          , rd := some .x20 })
        (4#32 &&& ~~~1#32) 4 (dec := picoDecodeAll 0x0000_8a13#32) (k := .addi) (rd := .x20)
        (rs1 := .x1) (imm64 := Int64.ofInt 0) rfl (by decide)
        (by dsimp only [PicoAluImmFlags]; decide)
      simp only [PicoAluImmKind.toOp, show (Reg.x20 == Reg.x0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Option.map_some] at hdp
      dsimp only [execBioDatapath, bioFifoRdMask]; rw [popMaskedFifos_zero, hdp]
      dsimp only [checkWriteBlock]
      cases (witnessSiliconEnvs tWb).quantum
      · have hpure4 : hasSideEffectOrVolatileRead
            { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
            , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
            , rd := some .x20 } = false := rfl
        rw [hpure4]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, Or.inr ⟨htr, hpwb, Or.inr (Or.inl hpc)⟩⟩
      · dsimp only [applyDeviceWrite]
        exact ⟨rfl, Or.inr ⟨htr, hpwb, Or.inr (Or.inr rfl)⟩⟩
    · dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdec8]; exact ⟨rfl, Or.inl rfl⟩
  obtain ⟨K1, stepEnvs1, q1', hK1, hlen1, halign1, hrun1, hrel1⟩ :=
    qPicoRv32_reset_and_run_stream_refines_explicit witnessCore0 witnessQ0 preCore
      witnessSiliconShared witnessRstInp witnessSiliconEnvs witnessSiliconReadys 0 6 hlive hregs0
      hnqr0Dec hrst ⟨by decide, by decide⟩ Inv1 ⟨rfl, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
      hInv1Pre hInv1Next
  -- Constructively evaluate all 6 steps using `StreamSampleAlignedExplicit` (1-cycle quantum pulse)
  have hstep0_eval : ∀ (e : BioCoreEnv),
      stepCore witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared e =
        ({ BioCoreState.reset ({} : BioCoreState) with
            regs := { (BioCoreState.reset ({} : BioCoreState)).regs with X1 := 0#2 ++ e.clkCount },
            pc := 4#32 }, witnessSiliconShared, .stepped) := fun e => by
    let d0 : DecodedBioInstr :=
      { instr := { op := .ADDI .x1 .x31 (.int64 (Int64.ofInt 0)) }
      , size := 4, raddr1 := .x31, raddr2 := .x0, ren1 := true, ren2 := false
      , rd := some .x1 }
    have hcrb :
        checkReadBlock (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared e d0 = none :=
      by dsimp only [d0]; rfl
    dsimp only [stepCore]; simp only [BioCoreState.reset, Bool.false_eq_true, ↓reduceIte]
    rw [hdec0]; dsimp only
    dsimp only [BioCoreState.reset, d0] at hcrb
    rw [hcrb]
    dsimp only
    have hdp := datapath_aluImm witnessCore0 witnessSiliconShared
      (buildKrakenEvalRegs witnessCore0 (BioCoreState.reset ({} : BioCoreState))
        witnessSiliconShared e d0)
      (0#32 &&& ~~~1#32) 4 (dec := picoDecodeAll 0x000f_8093#32) (k := .addi) (rd := .x1)
      (rs1 := .x31) (imm64 := Int64.ofInt 0) rfl (by decide)
      (by dsimp only [PicoAluImmFlags]; decide)
    simp only [PicoAluImmKind.toOp, show (Reg.x1 == Reg.x0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.map_some] at hdp
    dsimp only [execBioDatapath, bioFifoRdMask]; rw [popMaskedFifos_zero]
    dsimp only [BioCoreState.reset, d0] at hdp
    rw [hdp]
    have hget31 :
        (buildKrakenEvalRegs witnessCore0 (BioCoreState.reset ({} : BioCoreState))
          witnessSiliconShared e d0).get .x31 = 0#2 ++ e.clkCount := by
      dsimp only [buildKrakenEvalRegs, readBioReg, d0]
      simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x31.toNat ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; rfl
    dsimp only [BioCoreState.reset, d0] at hget31
    rw [hget31]; dsimp only [checkWriteBlock, applyDeviceWrite, BioRegs.set]
    rw [show (picoDecodeAll 0x000f_8093#32).decoded_imm = 0#32 from rfl]
    have halu0 : ∀ v : BitVec 32,
        (picoAluEval (picoDecodeAll 0x000f_8093#32) v 0#32).alu_out = v := fun v => by
      dsimp only [picoAluEval]
      rw [show (picoDecodeAll 0x000f_8093#32).cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1 from rfl,
          show (picoDecodeAll 0x000f_8093#32).aluReg.instr_sub = 0#1 from rfl]
      simp [BitVec.add_zero]
    rw [halu0]; rfl
  have hstep4_eval : ∀ (c : BioCoreState) (e : BioCoreEnv),
      c.trapped = false → c.pendingWb = none → c.pc = 4#32 →
      stepCore witnessCore0 c witnessSiliconShared e =
        if e.quantum then ({ c with pc := 8#32 }, witnessSiliconShared, .stepped)
        else (c, witnessSiliconShared, .blocked .quantum) := fun c e htr hpwb hpc => by
    dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec4]; dsimp only
    have hcrb : checkReadBlock c witnessSiliconShared e
        { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
        , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
        , rd := some .x20 } = none := rfl
    rw [hcrb]; dsimp only
    have hdp := datapath_aluImm witnessCore0 witnessSiliconShared
      (buildKrakenEvalRegs witnessCore0 c witnessSiliconShared e
        { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
        , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
        , rd := some .x20 })
      (4#32 &&& ~~~1#32) 4 (dec := picoDecodeAll 0x0000_8a13#32) (k := .addi) (rd := .x20)
      (rs1 := .x1) (imm64 := Int64.ofInt 0) rfl (by decide)
      (by dsimp only [PicoAluImmFlags]; decide)
    simp only [PicoAluImmKind.toOp, show (Reg.x20 == Reg.x0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.map_some] at hdp
    dsimp only [execBioDatapath, bioFifoRdMask]; rw [popMaskedFifos_zero, hdp]
    dsimp only [checkWriteBlock]
    cases e.quantum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpure4 : hasSideEffectOrVolatileRead
          { instr := { op := .ADDI .x20 .x1 (.int64 (Int64.ofInt 0)) }
          , size := 4, raddr1 := .x1, raddr2 := .x0, ren1 := true, ren2 := false
          , rd := some .x20 } = false := rfl
      rw [hpure4]; rfl
    · simp only [↓reduceIte, applyDeviceWrite]
      cases c; simp only at htr hpwb; simp [htr, hpwb]
  have hstep8_eval : ∀ (c : BioCoreState) (e : BioCoreEnv),
      c.trapped = false → c.pendingWb = none → c.pc = 8#32 →
      stepCore witnessCore0 c witnessSiliconShared e =
        ({ c with trapped := true }, witnessSiliconShared, .trapped) := fun c e htr hpwb hpc => by
    dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdec8]
  have htrapped_stays : ∀ (c : BioCoreState) (es : List BioCoreEnv),
      c.trapped = true →
      bioCoreSteps witnessCore0 c witnessSiliconShared es = (c, witnessSiliconShared) := by
    intro c es htr
    induction es with
    | nil => rfl
    | cons e rest ih =>
      dsimp only [bioCoreSteps, stepCore]; rw [htr]; simp only [↓reduceIte]; exact ih
  have hpc8_traps : ∀ (c : BioCoreState) (e : BioCoreEnv) (es : List BioCoreEnv),
      c.trapped = false → c.pendingWb = none → c.pc = 8#32 →
      bioCoreSteps witnessCore0 c witnessSiliconShared (e :: es) =
        ({ c with trapped := true }, witnessSiliconShared) := fun c e es htr hpwb hpc => by
    dsimp only [bioCoreSteps]; rw [hstep8_eval c e htr hpwb hpc]; exact htrapped_stays _ es rfl
  have hpart1_props :
      let (core', _) :=
        bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared
          stepEnvs1
      (∃ tRd0 ≥ 1, core'.regs.X1 = 0#2 ++ BitVec.ofNat 30 (100 + tRd0)) ∧
      core'.pc = 8#32 ∧ core'.trapped = true ∧ q1'.core.exec.trap = 1#1 := by
    have hresetEq : BioCoreState.reset preCore = BioCoreState.reset ({} : BioCoreState) := rfl
    rw [hresetEq] at halign1 hrel1
    rcases stepEnvs1 with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      first | (simp at hlen1) | skip
    rcases halign1 with ⟨k0, tRd0, tWb0, hk0, _, ht0Lo, _, _, he0, _, hstep0⟩
    have hal1 := (hstep0 _ _ _ (hstep0_eval e0)).2
    rw [he0] at hal1; dsimp only at hal1
    let c1 : BioCoreState :=
      { BioCoreState.reset ({} : BioCoreState) with
          regs := { (BioCoreState.reset ({} : BioCoreState)).regs with
                    X1 := 0#2 ++ (witnessSiliconEnvs tRd0).clkCount }, pc := 4#32 }
    have hfinal :
        (bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared
          [e0, e1, e2, e3, e4, e5]).1 = { c1 with pc := 8#32, trapped := true } := by
      dsimp only [bioCoreSteps]; rw [hstep0_eval e0, he0]; dsimp only
      change (bioCoreSteps witnessCore0 c1 witnessSiliconShared [e1, e2, e3, e4, e5]).1 = _
      have hs1 := hstep4_eval c1 e1 rfl rfl rfl
      cases hq1' : e1.quantum
      · rw [hq1'] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        rcases hal1 with ⟨k1, tRd1, tWb1, hk1, _, _, _, ht1Hi, he1, _, hstep1⟩
        obtain ⟨hblk1, hal2⟩ := hstep1 _ _ _ hs1
        have hq1 : (witnessSiliconEnvs tWb1).quantum = false := by rw [he1] at hq1'; exact hq1'
        have htWb1Eq : tWb1 = (1 + k0) + k1 - 1 := hblk1 ⟨.quantum, Or.inl rfl⟩
        unfold bioCoreSteps; rw [hs1]; dsimp only
        have hs2 := hstep4_eval c1 e2 rfl rfl rfl
        cases hq2' : e2.quantum
        · rw [hq2'] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          rcases hal2 with ⟨k2, tRd2, tWb2, _, _, _, _, _, he2, h1_2, hstep2⟩
          obtain ⟨rfl, rfl, rfl⟩ := h1_2 rfl
          have hal3 := (hstep2 _ _ _ hs2).2
          have hq2 : (witnessSiliconEnvs (1 + k0 + k1)).quantum = false := by
            rw [he2] at hq2'; exact hq2'
          unfold bioCoreSteps; rw [hs2]; dsimp only
          have hs3 := hstep4_eval c1 e3 rfl rfl rfl
          cases hq3' : e3.quantum
          · rw [hq3'] at hs3; simp only [Bool.false_eq_true, ↓reduceIte] at hs3
            rcases hal3 with ⟨k3, tRd3, tWb3, _, _, _, _, _, he3, h1_3, hstep3⟩
            obtain ⟨rfl, rfl, rfl⟩ := h1_3 rfl
            have hal4 := (hstep3 _ _ _ hs3).2
            have hq3 : (witnessSiliconEnvs (1 + k0 + k1 + 1)).quantum = false := by
              rw [he3] at hq3'; exact hq3'
            unfold bioCoreSteps; rw [hs3]; dsimp only
            have hs4 := hstep4_eval c1 e4 rfl rfl rfl
            rcases hal4 with ⟨k4, tRd4, tWb4, _, _, _, _, _, he4, h1_4, _⟩
            obtain ⟨rfl, rfl, rfl⟩ := h1_4 rfl
            have hq4 : e4.quantum = true := by
              rw [he4]; dsimp only [witnessSiliconEnvs] at hq1 hq2 hq3 ⊢
              simp only [beq_eq_false_iff_ne, ne_eq] at hq1 hq2 hq3
              simp only [beq_iff_eq]; omega
            rw [hq4] at hs4; simp only [↓reduceIte] at hs4
            unfold bioCoreSteps; rw [hs4]; dsimp only
            exact congrArg Prod.fst (hpc8_traps _ e5 [] rfl rfl rfl)
          · rw [hq3'] at hs3; simp only [↓reduceIte] at hs3
            unfold bioCoreSteps; rw [hs3]; dsimp only
            exact congrArg Prod.fst (hpc8_traps _ e4 [e5] rfl rfl rfl)
        · rw [hq2'] at hs2; simp only [↓reduceIte] at hs2
          unfold bioCoreSteps; rw [hs2]; dsimp only
          exact congrArg Prod.fst (hpc8_traps _ e3 [e4, e5] rfl rfl rfl)
      · rw [hq1'] at hs1; simp only [↓reduceIte] at hs1
        unfold bioCoreSteps; rw [hs1]; dsimp only
        exact congrArg Prod.fst (hpc8_traps _ e2 [e3, e4, e5] rfl rfl rfl)
    have htr1 : (bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState))
        witnessSiliconShared [e0, e1, e2, e3, e4, e5]).1.trapped = true := by
      rw [hfinal]
    have htrapOut1 : q1'.core.exec.trap = 1#1 := by
      cases hrel1 with
      | trapped _ _ _ _ hto _ _ _ _ _ => exact hto
      | pendingWb htr _ _ _ _ _ => rw [htr1] at htr; cases htr
      | clean htr _ _ => rw [htr1] at htr; cases htr
    change (∃ tRd0 ≥ 1,
        (bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared
          [e0, e1, e2, e3, e4, e5]).1.regs.X1 = 0#2 ++ BitVec.ofNat 30 (100 + tRd0)) ∧
      (bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared
        [e0, e1, e2, e3, e4, e5]).1.pc = 8#32 ∧
      (bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState)) witnessSiliconShared
        [e0, e1, e2, e3, e4, e5]).1.trapped = true ∧ q1'.core.exec.trap = 1#1
    rw [hfinal]
    exact ⟨⟨tRd0, ht0Lo, rfl⟩, rfl, rfl, htrapOut1⟩
  have hpart1 :
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 6 ∧ stepEnvs.length = 6 ∧
        StreamSampleAligned witnessSiliconEnvs 1 K stepEnvs ∧
        let (core', shared') :=
          bioCoreSteps witnessCore0 (BioCoreState.reset ({} : BioCoreState))
            witnessSiliconShared stepEnvs
        (∃ tRd0 ≥ 1, core'.regs.X1 = 0#2 ++ BitVec.ofNat 30 (100 + tRd0)) ∧
        core'.pc = 8#32 ∧ core'.trapped = true ∧ q'.core.exec.trap = 1#1 ∧
        runPicoCoreStream witnessCore0
          (PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1)
          witnessSiliconShared witnessSiliconEnvs witnessSiliconReadys 0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel witnessCore0 q' core' shared' :=
    ⟨K1, stepEnvs1, q1', hK1, hlen1, streamSampleAligned_of_explicit halign1,
      hpart1_props.1, hpart1_props.2.1, hpart1_props.2.2.1, hpart1_props.2.2.2, hrun1, hrel1⟩
  -- Part 2: `EBREAK` trapping (`trap = 1#1`) + `qPicoRv32_trap_reset_recovery`
  have hdecT0 : bioDecode (bioFetchHalf witnessCore0 witnessTrapShared (0#32 &&& ~~~1#32))
      (bioFetchWord32 witnessCore0 witnessTrapShared (0#32 &&& ~~~1#32)) = none := by decide
  let Inv2 : BioCoreState → BioSharedState → Prop := fun c sh =>
    sh = witnessTrapShared ∧ (c.trapped = true ∨ (c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = 0#32))
  have hInv2Pre : ∀ c sh t, Inv2 c sh → StepPrecondStream witnessCore0 c sh
      (witnessSiliconEnvs t) := by
    intro c sh t ⟨hsh, hst⟩; subst hsh
    rcases hst with htr | ⟨htr, hpwb, hpc⟩
    · simp [StepPrecondStream, StepPrecond, htr]
    · dsimp only [StepPrecondStream, StepPrecond]; rw [htr, hpwb, hpc]
      simp only [Bool.false_eq_true, ↓reduceIte, hdecT0]
      exact ⟨by decide, trivial⟩
  have hInv2Next : ∀ c sh tRd tWb, Inv2 c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (witnessSiliconEnvs tRd).clkCount
        , quantum := (witnessSiliconEnvs tWb).quantum }
      let (c', sh', _) := stepCore witnessCore0 c sh stepEnv
      Inv2 c' sh' := by
    intro c sh _ _ ⟨hsh, hst⟩; subst hsh
    rcases hst with htr | ⟨htr, hpwb, hpc⟩
    · dsimp only [stepCore]; rw [htr]; simp [Inv2, htr]
    · dsimp only [stepCore]; rw [htr, hpwb, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdecT0]; exact ⟨rfl, Or.inl rfl⟩
  obtain ⟨KT, stepEnvsT, qTrap, hKT, hlenT, halignT, hrunT, hrelT⟩ :=
    qPicoRv32_reset_and_run_stream_refines witnessCore0 witnessQ0 preCore witnessTrapShared
      witnessRstInp witnessSiliconEnvs witnessSiliconReadys 0 1 hlive hregs0 hnqr0Dec hrst
      ⟨by decide, by decide⟩ Inv2 ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩ hInv2Pre hInv2Next
  have htrT : (bioCoreSteps witnessCore0 (BioCoreState.reset preCore) witnessTrapShared
      stepEnvsT).1.trapped = true ∧
      (bioCoreSteps witnessCore0 (BioCoreState.reset preCore) witnessTrapShared
      stepEnvsT).2 = witnessTrapShared := by
    cases stepEnvsT with
    | nil => cases hlenT
    | cons e rest =>
      cases rest with
      | cons _ _ => cases hlenT
      | nil =>
        dsimp only [bioCoreSteps, stepCore, BioCoreState.reset]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdecT0]; exact ⟨rfl, rfl⟩
  obtain ⟨htrapOut, qRec, hrecStep, hrecRel⟩ :=
    qPicoRv32_trap_reset_recovery witnessCore0 qTrap _ _ (witnessSiliconEnvs (1 + KT))
      (witnessSiliconReadys (1 + KT)) witnessRstInp hrelT htrT.1 hrst
      (by rw [htrT.2]; exact ⟨by decide, by decide⟩)
  exact ⟨hpart1, KT, stepEnvsT, qTrap, qRec, hKT, hlenT, halignT, htrT.1, htrapOut, hrunT,
    hrecStep, hrecRel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
