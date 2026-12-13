/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.GpioPulseProg
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Top-Level Bridge: Streaming `qPicoRv32` Execution of `GpioPulseProg`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge`)

Composes Layer L3 streaming core refinement (`qPicoRv32_refines_stepCore_stream`,
`qPicoRv32_refines_bioCoreSteps_stream`, `qPicoRv32_reset_establishes_rel_any_mr`) with Layer L5
`GpioPulseProg` inside the standalone `CoreRefinesRel.stepPicoCore` harness under arbitrary
`BusLive readys` wait-state streams (including silicon `REGISTER_RAM` 1-cycle wait states
`t % 2 == 1`) and per-cycle varying `envs : Nat → BioCoreEnv` (advancing `clkCount` and 1-cycle
`quantum` pulses satisfying `QuantumLive envs`):

- `noQuantaRdAt_of_local_word`, `stepPrecond_of_nonStore_local_word`,
  `stepPrecondStream_of_nonStoreNonBranch_local_word`: shared local-IMEM `StepPrecondStream`
  helpers for all Layer L5 firmware → `qPicoRv32` bridges.
- `QuantumLive`, `witnessSiliconReadys_busLive`, `witnessSiliconEnvs_quantumLive`, and
  `fetchWait_to_ready_stream_traj`: shared streaming liveness and trajectory helpers.
- `qPicoRv32_exec_gpioPulseProg`: from-reset (`resetn = 0#1`) streaming `runPicoCoreStream`
  execution across arbitrary `n` quanta under any `BusLive readys` and `QuantumLive envs`,
  reaching `gpioPulseExpectedOut` at strictly ordered prefix checkpoints of one hardware trace.
- `qPicoRv32_gpioPulse_blocks_without_quantum`: `x20` quantum-barrier blocking on
  `runPicoCoreStream` for arbitrary `BusLive readys` and advancing `clkCount` while
  `quantum = false`.

*Scope boundary:* Execution is over `qPicoRv32` inside `CoreRefinesRel.stepPicoCore` with
existential instruction-retirement cycle counts `∃ K` (no upper bound); coupling `stepPicoCore`
to the four cores embedded in `11,849`-FF `qBioBdma` (L3 ↔ L1) is outside this module.
Re-exported by `TopCoreProgramBridge` and `TopSummary`. Strictly Tier-0 (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

public section

/-! ## 1. Shared Local-IMEM `StepPrecondStream`, `QuantumLive`, & Stream Trajectory Helpers -/

private theorem bv32_mul4_even (idx : Nat) :
    (BitVec.ofNat 32 (4 * idx)).getLsbD 0 = false ∧
    (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
  constructor
  · simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    have hm : (4 * idx % 2 ^ 32) % 2 = 0 := by omega
    simp [hm]
  · simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two]
    have hm : (4 * idx % 2 ^ 32 / 2) % 2 = 0 := by omega
    simp [hm]

theorem picoLatchedWord_of_local_word (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w) :
    picoLatchedWord cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
  have ⟨h0, h1⟩ := bv32_mul4_even idx
  have hmask : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) :=
    bv32_even_mask_eq h0
  have hfw := (fetch_local_word cid sh idx w hlt hw).2
  rw [hmask] at hfw
  dsimp only [picoLatchedWord]
  rw [h1, Bool.false_and]
  exact hfw

theorem noQuantaRdAt_of_local_word (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (h1 : (picoDecodeAll w).decoded_rs1 ≠ 20#5)
    (h2 : (picoDecodeAll w).decoded_rs2 ≠ 20#5) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 (4 * idx)) := by
  unfold NoQuantaRdAt
  rw [picoLatchedWord_of_local_word cid sh idx w hlt hw]
  exact ⟨h1, h2⟩

theorem stepPrecond_of_nonStore_local_word (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (href : bioRefinableInstr d = true)
    (hnqr : NoQuantaRdAt cid sh (BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 d.size))
    (hnotSt : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    StepPrecond cid c sh env := by
  have ⟨hfh, hfw⟩ := fetch_local_word cid sh idx w hlt hw
  have hmask : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) :=
    bv32_even_mask_eq (bv32_mul4_even idx).1
  dsimp only [StepPrecond]
  rw [hnt, hnp, hpc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hfh, hfw, hdec, hmask]
  exact ⟨href, hnqr, fun k rs1 rs2 imm64 hop => absurd hop (hnotSt k rs1 rs2 imm64)⟩

/-- Discharge `StepPrecondStream` for any local-IMEM non-branch instruction once `StepPrecond`
holds (since the stream E2 branch-target guard is vacuous for non-branches). -/
theorem stepPrecondStream_of_nonBranch_local_word (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (hpre : StepPrecond cid c sh env)
    (hnotBr : ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    StepPrecondStream cid c sh env := by
  have ⟨hfh, hfw⟩ := fetch_local_word cid sh idx w hlt hw
  refine ⟨hpre, ?_⟩
  rw [hnt, hnp, hpc]
  simp only [Bool.false_eq_true, ↓reduceIte, hfh, hfw, hdec]
  intro k rs1 rs2 imm64 hop
  exact absurd hop (hnotBr k rs1 rs2 imm64)

/-- Combined helper discharging `StepPrecondStream` for any local-IMEM non-store, non-branch
instruction. -/
theorem stepPrecondStream_of_nonStoreNonBranch_local_word (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d)
    (href : bioRefinableInstr d = true)
    (hnqr : NoQuantaRdAt cid sh (BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 d.size))
    (hnotSt : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64)
    (hnotBr : ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    StepPrecondStream cid c sh env :=
  stepPrecondStream_of_nonBranch_local_word cid c sh env idx w d hlt hnt hnp hpc hw hdec
    (stepPrecond_of_nonStore_local_word cid c sh env idx w d hlt hnt hnp hpc hw hdec href hnqr
      hnotSt)
    hnotBr

/-- Liveness predicate for a per-cycle `BioCoreEnv` stream: from any cycle `t`, a `quantum = true`
pulse (which may be a single-cycle pulse) arrives within finitely many cycles. -/
@[expose] def QuantumLive (envs : Nat → BioCoreEnv) : Prop :=
  ∀ t : Nat, ∃ d : Nat, (envs (t + d)).quantum = true

/-- `witnessSiliconReadys` (`t % 2 == 1`, modeling `REGISTER_RAM` 1-cycle wait states) satisfies
`BusLive`. -/
theorem witnessSiliconReadys_busLive : BusLive witnessSiliconReadys := by
  intro t
  by_cases h : t % 2 = 1
  · exact ⟨0, by dsimp only [witnessSiliconReadys]; simp [h]⟩
  · exact ⟨1, by dsimp only [witnessSiliconReadys]; simp; omega⟩

/-- `witnessSiliconEnvs` (advancing `clkCount = 100 + t`, 1-cycle `quantum` pulse every 4 cycles)
satisfies `QuantumLive`. -/
theorem witnessSiliconEnvs_quantumLive : QuantumLive witnessSiliconEnvs := by
  intro t
  refine ⟨(3 - t % 4) % 4, ?_⟩
  dsimp only [witnessSiliconEnvs]
  have hm : (t + (3 - t % 4) % 4) % 4 = 3 := by omega
  simp [hm]

theorem runPicoCoreStream_freeze (cid : CoreId) (q : PicoRv32State) (sh : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hfrz : ∀ s, stepPicoCore cid q sh (envs (t0 + s)) (readys (t0 + s)) = (q, sh)) :
    ∀ t : Nat, runPicoCoreStream cid q sh envs readys t0 t = (q, sh) := by
  intro t
  induction t generalizing t0 with
  | zero => rfl
  | succ m ih =>
    have h0 : stepPicoCore cid q sh (envs t0) (readys t0) = (q, sh) := by
      simpa [Nat.add_zero] using hfrz 0
    simp only [runPicoCoreStream, h0]
    exact ih (t0 + 1) (fun s => by
      have hEq : t0 + 1 + s = t0 + (s + 1) := by omega
      rw [hEq]; exact hfrz (s + 1))

theorem runPicoCoreStream_shared_traj_add (cid : CoreId) (q q1 : PicoRv32State)
    (sh : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 k1 : Nat)
    (hpre : ∀ t ≤ k1, (runPicoCoreStream cid q sh envs readys t0 t).2 = sh)
    (hat : runPicoCoreStream cid q sh envs readys t0 k1 = (q1, sh))
    (hpost : ∀ t : Nat, (runPicoCoreStream cid q1 sh envs readys (t0 + k1) t).2 = sh) :
    ∀ t : Nat, (runPicoCoreStream cid q sh envs readys t0 t).2 = sh := by
  intro t
  by_cases hle : t ≤ k1
  · exact hpre t hle
  · have hEq : t = k1 + (t - k1) := by omega
    rw [hEq, runPicoCoreStream_add, hat]
    exact hpost (t - k1)

private theorem runPicoCoreStream_wait_until_ready_traj (cid : CoreId) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (hlive : BusLive readys)
    (P : PicoRv32State → Prop)
    (hstut : ∀ (q : PicoRv32State) (t : Nat), P q → readys t = false →
      ∃ q', stepPicoCore cid q shared (envs t) false = (q', shared) ∧ P q')
    (q0 : PicoRv32State) (t0 : Nat) (hP0 : P q0) :
    ∃ (d : Nat) (qR : PicoRv32State),
      (∀ s ≤ d, (runPicoCoreStream cid q0 shared envs readys t0 s).2 = shared) ∧
      runPicoCoreStream cid q0 shared envs readys t0 d = (qR, shared) ∧
      P qR ∧ readys (t0 + d) = true := by
  obtain ⟨n, hn⟩ := hlive t0
  induction n generalizing q0 t0 with
  | zero =>
    exact ⟨0, q0, fun s hs => by cases Nat.le_zero.mp hs; rfl, rfl, hP0, hn⟩
  | succ m ih =>
    cases hr : readys t0 with
    | true =>
      exact ⟨0, q0, fun s hs => by cases Nat.le_zero.mp hs; rfl, rfl, hP0, hr⟩
    | false =>
      obtain ⟨q1, hstep, hP1⟩ := hstut q0 t0 hP0 hr
      have hn' : readys ((t0 + 1) + m) = true := by
        have : (t0 + 1) + m = t0 + (m + 1) := by omega
        rw [this]; exact hn
      obtain ⟨d, qR, htraj, hrun, hPR, hR⟩ := ih q1 (t0 + 1) hP1 hn'
      refine ⟨1 + d, qR, fun s hs => ?_, ?_, hPR, ?_⟩
      · cases s with
        | zero => rfl
        | succ u =>
          simp only [runPicoCoreStream, hr, hstep]
          exact htraj u (by omega)
      · rw [runPicoCoreStream_add, runPicoCoreStream_one, hr, hstep]; exact hrun
      · have : t0 + (1 + d) = t0 + 1 + d := by omega
        rw [this]; exact hR

/-- Streaming `fetchWait_to_ready_stream` enriched with all-cycle `shared` invariance along the
prefix `s ≤ k` (reused by both `GpioPulseProg` `x20` and `EventSyncProg` `x30` blocking proofs). -/
theorem fetchWait_to_ready_stream_traj (cid : CoreId) (q : PicoRv32State) (core : BioCoreState)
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
      (∀ s ≤ k, (runPicoCoreStream cid q shared envs readys t0 s).2 = shared) ∧
      runPicoCoreStream cid q shared envs readys t0 k = (q', shared) ∧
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
        0 < k ∧
        (∀ s ≤ k, (runPicoCoreStream cid q shared envs readys t s).2 = shared) ∧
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
        dsimp only [fetchRank] at hle; rw [hdt, hmst, hsec] at hle; simp at hle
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
    rcases hpost with ⟨hlt, _, _⟩ | ⟨_, hcb, hst'⟩
    · omega
    · refine ⟨1, _, by decide, fun s hs => ?_, hstep1.1, hcb, hst'⟩
      match s, hs with
      | 0, _ => rfl
      | 1, _ => simp only [runPicoCoreStream, hstep1.1]
  | succ m ih =>
    intro q t hle hrm hcs hst hbr hnpc hfmi hnqr
    have hready : ∃ (d : Nat) (qR : PicoRv32State),
        (∀ s ≤ d, (runPicoCoreStream cid q shared envs readys t s).2 = shared) ∧
        runPicoCoreStream cid q shared envs readys t d = (qR, shared) ∧
        RegsAndMulInv qR core ∧ qR.core.exec.cpu_state = cpuStateFetch ∧
        qR.core.exec.latched_store = 0#1 ∧ qR.core.exec.latched_branch = 0#1 ∧
        qR.core.exec.reg_next_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31 ∧
        FetchMemInv cid shared (core.pc &&& ~~~1#32)
          qR.core.mem qR.core.dec qR.core.exec.pcpi_insn ∧
        FetchNoQuantaRd qR.core.dec ∧
        fetchRank qR.core.mem qR.core.dec ≤ m + 1 ∧
        (qR.core.mem.mem_valid = 0#1 ∨ readys (t + d) = true) := by
      by_cases hv0 : q.core.mem.mem_valid = 0#1
      · exact ⟨0, q, fun s hs => by cases Nat.le_zero.mp hs; rfl, rfl,
          hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hle, Or.inl hv0⟩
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
        obtain ⟨d, qR, htrajD, hrunD, hPR, hR⟩ := runPicoCoreStream_wait_until_ready_traj cid
          shared envs readys hlive P
          (fun qx tx hPx _ => by
            rcases hPx with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
            obtain ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', hrk⟩ :=
              fetchWait_wait_stutter_stream cid qx core shared (envs tx) r1 r2 r3 r4 r5 r6 r7
                ⟨r8, r9⟩
            exact ⟨qx', hs, r1', r2', r3', r4', r5', r6', r7', r8', r9', by rw [hrk]; exact r10⟩)
          q t ⟨hrm, hcs, hst, hbr, hnpc, hfmi, hnqr, hbus.1, hbus.2, hle⟩
        rcases hPR with ⟨r1, r2, r3, r4, r5, r6, r7, _, _, r10⟩
        exact ⟨d, qR, htrajD, hrunD, r1, r2, r3, r4, r5, r6, r7, r10, Or.inr hR⟩
    rcases hready with ⟨d, qR, htrajD, hrunD, hrmR, hcsR, hstR, hbrR, hnpcR, hfmiR, hnqrR, hleR,
      hvr⟩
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
    have hadv := fetchMem_advance_one cid qR shared (envs (t + d)) (core.pc &&& ~~~1#32)
      (bv32_mask_even_lsb0 core.pc) hcsR hbrR hrmR.2.2.2.2.1 hnpcR hrmR.2.2.2.1 hrmR.2.2.2.2.2.1
      hrmR.2.2.2.2.2.2.1 hfmiR
    have hpost := fetchAdvancePost_to_cleanBoundary cid qR
      (picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1 core shared
      (by rw [hstep1.2]; exact hrmR.1) (by rw [hstep1.2]; exact hrmR.2.1)
      (by rw [hstep1.2]; exact hrmR.2.2.1) hnqrR hnqrPc hfmiR hadv
    rcases hpost with ⟨_, _, hlt, hcs', hls', hlb', hnpc', hfmi', hnqr', hrm'⟩ | ⟨_, hcb, hst'⟩
    · obtain ⟨k, q'', hk, htrajK, hrunK, hcb'', hst''⟩ :=
        ih _ (t + (d + 1)) (by omega) hrm' hcs' hls' hlb' hnpc' hfmi' hnqr'
      have hrunD1 : runPicoCoreStream cid q shared envs readys t (d + 1) =
          ((picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1, shared) := by
        rw [runPicoCoreStream_add, hrunD]; dsimp only
        rw [runPicoCoreStream_one, hstep1.1]
      refine ⟨d + 1 + k, q'', by omega, fun s hs => ?_, ?_, hcb'', hst''⟩
      · by_cases hsd : s ≤ d
        · exact htrajD s hsd
        · by_cases hsd1 : s = d + 1
          · rw [hsd1, hrunD1]
          · have hEq : s = (d + 1) + (s - (d + 1)) := by omega
            rw [hEq, runPicoCoreStream_add, hrunD1]
            exact htrajK (s - (d + 1)) (by omega)
      · rw [runPicoCoreStream_add, hrunD1]; exact hrunK
    · have hrunD1 : runPicoCoreStream cid q shared envs readys t (d + 1) =
          ((picoRv32EvalStep qR (mkPicoCoreIn cid qR shared (envs (t + d)) true)).1, shared) := by
        rw [runPicoCoreStream_add, hrunD]; dsimp only
        rw [runPicoCoreStream_one, hstep1.1]
      refine ⟨d + 1, _, by omega, fun s hs => ?_, hrunD1, hcb, hst'⟩
      by_cases hsd : s ≤ d
      · exact htrajD s hsd
      · have hsd1 : s = d + 1 := by omega
        rw [hsd1, hrunD1]

private theorem bioCoreSteps_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.cons_append, bioCoreSteps]
    exact ih _ _

private theorem bv32_or_and_not_top (a m : BitVec 32) : (a ||| m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_or_top (a m : BitVec 32) : (a &&& ~~~m) ||| m = a ||| m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_and_not_top (a m : BitVec 32) :
    (a &&& ~~~m) &&& ~~~m = a &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_or_and_self_top (a m : BitVec 32) : (a ||| m) &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_not_and_self_top (a m : BitVec 32) : (a &&& ~~~m) &&& m = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem bv32_and_self_top (m : BitVec 32) : m &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and]; cases m.getLsbD i <;> rfl

private theorem bv32_and_not_zero_top (m : BitVec 32) : m &&& ~~~0#32 = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.not_false, Bool.and_true]

/-! ## 2. Streaming `qPicoRv32` Execution of `GpioPulseProg` (`<= std3`) -/

/-- Single-core `BioCoreEnv` schedule for the `q`-th quantum half-period of `gpioPulseProg`:
- Even `q`: `mv x22, a0` (`quantum = false`) then `mv x20, zero` release (`quantum = true`).
- Odd `q`: `mv x23, zero` (`quantum = false`), `mv x20, zero` release (`quantum = true`), then
  `j loop` (`quantum = false`). -/
@[expose] def gpioPulseQuantumEnvs (q : Nat) : List BioCoreEnv :=
  if q % 2 == 0 then
    [{ quantum := false }, { quantum := true }]
  else
    [{ quantum := false }, { quantum := true }, { quantum := false }]

/-- Full single-core `BioCoreEnv` schedule for `gpioPulseProg`: 2 setup instructions (`mv x26, a0`,
`mv x24, a0`) followed by `n` quantum half-periods (`q = 0, ..., n - 1`). -/
@[expose] def gpioPulseCoreEnvs (n : Nat) : List BioCoreEnv :=
  [{ quantum := false }, { quantum := false }] ++ (List.range n).flatMap gpioPulseQuantumEnvs

private theorem gpioPulseCoreEnvs_succ (n : Nat) :
    gpioPulseCoreEnvs (n + 1) = gpioPulseCoreEnvs n ++ gpioPulseQuantumEnvs n := by
  unfold gpioPulseCoreEnvs
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

private theorem gpioPulse_step_core_pc0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    stepCore cid c sh env = ({ c with pc := 4#32, gpioMask := c.regs.X10 }, sh, .stepped) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[0]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[0]'(by decide)) =
      some ⟨⟨.ADDI .x26 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x26⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 0 _ _ (by omega) hnt hnp hpc (him 0 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x26 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 0 _ _ (by omega) hnt hnp
      hpc (him 0 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 1 _ (by omega) (him 1 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 4#32) :
    stepCore cid c sh env =
      ({ c with pc := 8#32 },
       { sh with gpio := sh.gpio.withDir (sh.gpio.dir ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[1]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[1]'(by decide)) =
      some ⟨⟨.ADDI .x24 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x24⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 1 _ _ (by omega) hnt hnp hpc (him 1 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x24 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 1 _ _ (by omega) hnt hnp
      hpc (him 1 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 2 _ (by omega) (him 2 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc8 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 8#32) :
    stepCore cid c sh env =
      ({ c with pc := 12#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out ||| (c.gpioMask &&& c.regs.X10)) },
       .stepped) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[2]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[2]'(by decide)) =
      some ⟨⟨.ADDI .x22 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x22⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 2 _ _ (by omega) hnt hnp hpc (him 2 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x22 .a0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 2 _ _ (by omega) hnt hnp
      hpc (him 2 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 3 _ (by omega) (him 3 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc12 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32) :
    (env.quantum = false → stepCore cid c sh env = (c, sh, .blocked .quantum)) ∧
    (env.quantum = true → stepCore cid c sh env = ({ c with pc := 16#32 }, sh, .stepped)) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[3]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[3]'(by decide)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := rfl
  have hclean := stepCore_eq_clean_of_word cid c sh env 3 _ _ (by omega) hnt hnp hpc
    (him 3 (by decide)) hdec rfl
  refine ⟨fun hq => by rw [hclean]; exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq,
    fun hq => by
      rw [hclean, stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]; simp only [hpc]; rfl,
    stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 3 _ _ (by omega) hnt hnp hpc
      (him 3 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 4 _ (by omega) (him 4 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩

private theorem gpioPulse_step_core_pc16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 16#32) :
    stepCore cid c sh env =
      ({ c with pc := 20#32 },
       { sh with gpio := sh.gpio.withOut (sh.gpio.out &&& ~~~(c.gpioMask &&& ~~~0#32)) },
       .stepped) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[4]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[4]'(by decide)) =
      some ⟨⟨.ADDI .x23 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x23⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 4 _ _ (by omega) hnt hnp hpc (him 4 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite cid c sh env .x23 .x0 4 (by decide) rfl (by decide)]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 4 _ _ (by omega) hnt hnp
      hpc (him 4 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 5 _ (by omega) (him 5 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpioPulse_step_core_pc20 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 20#32) :
    (env.quantum = false → stepCore cid c sh env = (c, sh, .blocked .quantum)) ∧
    (env.quantum = true → stepCore cid c sh env = ({ c with pc := 24#32 }, sh, .stepped)) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[5]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[5]'(by decide)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ := rfl
  have hclean := stepCore_eq_clean_of_word cid c sh env 5 _ _ (by omega) hnt hnp hpc
    (him 5 (by decide)) hdec rfl
  refine ⟨fun hq => by rw [hclean]; exact stepCoreCleanOp_waitQuantum_block cid c sh env 4 hq,
    fun hq => by
      rw [hclean, stepCoreCleanOp_waitQuantum_release cid c sh env 4 hq]; simp only [hpc]; rfl,
    stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 5 _ _ (by omega) hnt hnp hpc
      (him 5 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word cid sh 6 _ (by omega) (him 6 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩

private theorem gpioPulse_step_core_pc24 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (him : gpioPulseImemLoaded (sh.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid sh 28#32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 24#32) :
    stepCore cid c sh env = ({ c with pc := 8#32 }, sh, .stepped) ∧
    StepPrecondStream cid c sh env := by
  have hdec : bioDecode ((gpioPulseWords[6]'(by decide)).extractLsb' 0 16)
      (gpioPulseWords[6]'(by decide)) =
      some ⟨⟨.JAL .x0 (.int64 (-16))⟩, 4, .x31, .x17, false, false, none⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_word cid c sh env 6 _ _ (by omega) hnt hnp hpc (him 6 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_jal_x0 cid c sh env (-16) 4]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word cid c sh env 6 _ _ (by omega) hnt hnp
      hpc (him 6 (by decide)) hdec rfl hnqr28
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

private theorem gpio_withOut_withOut (g : GpioState) (a b : BitVec 32) :
    (g.withOut a).withOut b = g.withOut b := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withDir_out (g : GpioState) (d : BitVec 32) :
    (g.withDir d).out = g.out := by
  unfold GpioState.withDir; cases g.snapOut <;> rfl

private theorem gpio_withOut_out (g : GpioState) (v : BitVec 32) :
    (g.withOut v).out = v := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withOut_dir (g : GpioState) (v : BitVec 32) :
    (g.withOut v).dir = g.dir := by
  unfold GpioState.withOut; cases g.snapOut <;> rfl

private theorem gpio_withDir_dir (g : GpioState) (d : BitVec 32) :
    (g.withDir d).dir = d := by
  unfold GpioState.withDir; cases g.snapOut <;> rfl

private theorem gpioPulse_core_loop_inv (cid : CoreId) (c0 : BioCoreState) (sh0 : BioSharedState)
    (mask : BitVec 32) (n : Nat)
    (him : gpioPulseImemLoaded (sh0.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid sh0 28#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (ha0 : c0.regs.X10 = mask) :
    let (cN, shN) := bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs n)
    cN = { c0 with pc := if n % 2 == 0 then 8#32 else 16#32, gpioMask := mask } ∧
    shN = { sh0 with
      gpio :=
        let gDir := sh0.gpio.withDir (sh0.gpio.dir ||| mask)
        if n = 0 then gDir
        else gDir.withOut (gpioPulseExpectedOut sh0.gpio.out mask (n - 1)) } := by
  induction n with
  | zero =>
    have h0 := gpioPulse_step_core_pc0 cid c0 sh0 { quantum := false } him hnt hnp hpc
    let c1 : BioCoreState := { c0 with pc := 4#32, gpioMask := mask }
    have h0' : stepCore cid c0 sh0 { quantum := false } = (c1, sh0, .stepped) := by
      rw [h0.1, ha0]
    have h1 := gpioPulse_step_core_pc4 cid c1 sh0 { quantum := false } him hnt hnp rfl
    have h1' : stepCore cid c1 sh0 { quantum := false } =
        ({ c0 with pc := 8#32, gpioMask := mask },
         { sh0 with gpio := sh0.gpio.withDir (sh0.gpio.dir ||| mask) }, .stepped) := by
      rw [h1.1]; dsimp only [c1]; rw [ha0, bv32_and_self_top]
    rw [show gpioPulseCoreEnvs 0 = [{ quantum := false }, { quantum := false }] from rfl]
    have hBio0 : bioCoreSteps cid c0 sh0 [{ quantum := false }, { quantum := false }] =
        ({ c0 with pc := 8#32, gpioMask := mask },
         { sh0 with gpio := sh0.gpio.withDir (sh0.gpio.dir ||| mask) }) := by
      dsimp only [bioCoreSteps]; rw [h0']; dsimp only; rw [h1']
    rw [hBio0]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases hStepK : bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs k) with ⟨cK, shK⟩
    rw [hStepK] at ih
    dsimp only at ih
    rcases ih with ⟨hCK, hShK⟩
    have himK : gpioPulseImemLoaded (shK.imems.get cid) := by rw [hShK]; exact him
    have hntK : cK.trapped = false := by rw [hCK]; exact hnt
    have hnpK : cK.pendingWb = none := by rw [hCK]; exact hnp
    have ha0K : cK.regs.X10 = mask := by rw [hCK]; exact ha0
    have hgmK : cK.gpioMask = mask := by rw [hCK]
    rw [gpioPulseCoreEnvs_succ, bioCoreSteps_append, hStepK]
    dsimp only
    by_cases hev : k % 2 = 0
    · have hbev : (k % 2 == 0) = true := beq_iff_eq.mpr hev
      have hbodd : ((k + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hpcK : cK.pc = 8#32 := by rw [hCK, hbev]; rfl
      have h8 := gpioPulse_step_core_pc8 cid cK shK { quantum := false } himK hntK hnpK hpcK
      let g1 := (sh0.gpio.withDir (sh0.gpio.dir ||| mask)).withOut (sh0.gpio.out ||| mask)
      let sh1 : BioSharedState := { sh0 with gpio := g1 }
      have hSh1Eq :
          { shK with gpio := shK.gpio.withOut (shK.gpio.out ||| (cK.gpioMask &&& cK.regs.X10)) } =
            sh1 := by
        rw [hShK, hgmK, ha0K, bv32_and_self_top]
        cases k with
        | zero => simp only [↓reduceIte, gpio_withDir_out, g1, sh1]
        | succ m =>
          have hmOdd : (m % 2 == 0) = false := beq_false_of_ne (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
            gpio_withOut_withOut, gpioPulseExpectedOut, hmOdd, Bool.false_eq_true,
            bv32_and_not_or_top, g1, sh1]
      have h8' : stepCore cid cK shK { quantum := false } =
          ({ cK with pc := 12#32 }, sh1, .stepped) := by rw [h8.1, hSh1Eq]
      have h12 := gpioPulse_step_core_pc12 cid { cK with pc := 12#32 } sh1 { quantum := true }
        him hntK hnpK rfl
      have h12' := h12.2.1 rfl
      have hStepsQ : bioCoreSteps cid cK shK (gpioPulseQuantumEnvs k) =
          ({ c0 with pc := 16#32, gpioMask := mask }, sh1) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [↓reduceIte, bioCoreSteps, h8', h12']
        rw [hCK]
      rw [hStepsQ]
      refine ⟨by simp [hbodd], ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev,
        g1, sh1]
    · have hbev : (k % 2 == 0) = false := beq_false_of_ne hev
      have hbevn : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have hpcK : cK.pc = 16#32 := by rw [hCK, hbev]; rfl
      have h16 := gpioPulse_step_core_pc16 cid cK shK { quantum := false } himK hntK hnpK hpcK
      let g1 := (sh0.gpio.withDir (sh0.gpio.dir ||| mask)).withOut (sh0.gpio.out &&& ~~~mask)
      let sh1 : BioSharedState := { sh0 with gpio := g1 }
      have hSh1Eq :
          { shK with gpio := shK.gpio.withOut (shK.gpio.out &&& ~~~(cK.gpioMask &&& ~~~0#32)) } =
            sh1 := by
        rw [hShK, hgmK, bv32_and_not_zero_top]
        cases k with
        | zero => exact absurd rfl hev
        | succ m =>
          have hmEv : (m % 2 == 0) = true := beq_iff_eq.mpr (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
            gpio_withOut_withOut, gpioPulseExpectedOut, hmEv, bv32_or_and_not_top, g1, sh1]
      have h16' : stepCore cid cK shK { quantum := false } =
          ({ cK with pc := 20#32 }, sh1, .stepped) := by rw [h16.1, hSh1Eq]
      have h20 := gpioPulse_step_core_pc20 cid { cK with pc := 20#32 } sh1 { quantum := true }
        him hntK hnpK rfl
      have h20' := h20.2.1 rfl
      have h24 := gpioPulse_step_core_pc24 cid { cK with pc := 24#32 } sh1 { quantum := false }
        him (by
          unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
            at hnqr28 ⊢
          exact hnqr28)
        hntK hnpK rfl
      have hStepsQ : bioCoreSteps cid cK shK (gpioPulseQuantumEnvs k) =
          ({ c0 with pc := 8#32, gpioMask := mask }, sh1) := by
        dsimp only [gpioPulseQuantumEnvs]
        rw [hbev]; simp only [Bool.false_eq_true, ↓reduceIte, bioCoreSteps, h16', h20', h24.1]
        rw [hCK]
      rw [hStepsQ]
      refine ⟨by simp [hbevn], ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev,
        Bool.false_eq_true, g1, sh1]

/-! ## 3. Streaming Quantum-Barrier Reach/Release & All-Cycle Blocking (`<= std3`) -/

private theorem readyClean_waitQuantum_to_fetchWb_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hcb : CleanBoundary cid q core shared)
    (hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
      (q.core.exec.cpu_state = cpuStateFetch ∧
        (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)))
    (hw : picoLatchedWord cid shared (core.pc &&& ~~~1#32) = 0x0000_0A13#32)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩)
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + 4#32)) :
    ∃ (k : Nat) (qW : PicoRv32State) (wdata : BitVec 32),
      (∀ s ≤ k, (runPicoCoreStream cid q shared envs readys t0 s).2 = shared) ∧
      runPicoCoreStream cid q shared envs readys t0 k = (qW, shared) ∧
      RegsAndMulInv qW core ∧
      qW.core.exec.cpu_state = cpuStateFetch ∧
      FetchNoQuantaRd qW.core.dec ∧
      FetchWbState cid shared qW .x20 wdata ((core.pc &&& ~~~1#32) + 4#32) := by
  cases hcb with
  | fetchWait _ hcs hst hbr _ _ _ =>
    rcases hnotW with h1 | ⟨_, h1 | h1⟩
    · rw [hcs] at h1; exact absurd h1 (by decide)
    · rw [hst] at h1; exact absurd h1 (by decide)
    · rw [hbr] at h1; exact absurd h1 (by decide)
  | readyJal _ _ _ _ hdec' hop _ =>
    rw [hdec] at hdec'; cases hdec'; cases hop
  | stalledPureWb hrm hcs hnqr hdec' _ _ hrdEq hdp _ hwb =>
    rw [hdec] at hdec'; cases hdec'; cases hrdEq
    have hdp0 := hdp shared {}
    have hdpCalc := datapath_aluImm cid shared
      (buildKrakenEvalRegs cid core shared {}
        ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩)
      (core.pc &&& ~~~1#32) 4 (dec := picoDecodeAll 0x0000_0A13#32) (k := .addi) (rd := .x20)
      (rs1 := .x0) (imm64 := 0) rfl (by decide) (by dsimp only [PicoAluImmFlags]; decide)
    simp only [PicoAluImmKind.toOp, show (Reg.x20 == Reg.x0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.map_some] at hdpCalc
    dsimp only [execBioDatapath] at hdp0
    rw [hdpCalc] at hdp0
    injection hdp0 with hp; injection hp with hnextEq _
    have hevenN : ((core.pc &&& ~~~1#32) + 4#32).getLsbD 0 = false := by
      have h0 := bv32_mask_even_lsb0 core.pc
      have h4 : (4#32 : BitVec 32).toNat = 4 := rfl
      simp only [BitVec.getLsbD, BitVec.toNat_add, h4, Nat.testBit_zero,
        decide_eq_false_iff_not] at h0 ⊢
      omega
    rw [bv32_even_mask_eq hevenN] at hnextEq
    rw [← hnextEq] at hwb
    exact ⟨0, q, _, fun s hs => by cases Nat.le_zero.mp hs; rfl, rfl, hrm, hcs, hnqr, hwb⟩
  | readyLdRs1 hrm hcs hst _ hbr hpc hnpc hrd _ hnoj hs2 _ hmst hmval hpr hri hmrd hmwr
      hsec hlmv hdt hphw =>
    let d0 : DecodedBioInstr :=
      ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩
    have hcrb : checkReadBlock core shared (envs t0) d0 = none := by
      simp [d0, checkReadBlock, firstEmptyFifo, bioQuantaRd, bioFifoRdMask, bioEventRd,
        show (Reg.x0 == Reg.x20) = false from rfl, show (Reg.x0 == Reg.x30) = false from rfl]
    have ⟨q1, hstep1T, hrm1, hcs1, hbr1, _, _, hnpc1, hrd1, _, _, hall1, hdt1, hnqr1, hpa1, _⟩ :=
      ldRs1_step_to_exec_prefetch cid q core shared (envs t0) hrm hcs hst hbr hpc hnpc hrd hnoj hs2
        hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw hdec (by decide) hcrb
        (by rw [hw]; decide) (by rw [hw]; decide) (by rw [hw]; decide) (by rw [hw]; decide)
    have hsh1 : popMaskedFifos shared (bioFifoRdMask d0) = shared := by
      simp [d0, bioFifoRdMask, popMaskedFifos_zero]
    rw [hsh1] at hstep1T hpa1
    have hstep1 : stepPicoCore cid q shared (envs t0) (readys t0) = (q1, shared) := by
      rw [stepPicoCore_memReady_irrel cid q shared (envs t0) (readys t0) hmval]; exact hstep1T
    have hnotBr1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
      rw [hall1.2.2.2.2.2.2.2.2.2.2, hw]; decide
    have hnotJalr1 : q1.core.dec.flow.instr_jalr = 0#1 := by
      rw [hall1.2.2.2.2.2.2.1, hw]; decide
    have hrd20 : q1.core.exec.latched_rd = Reg.x20.toBitVec5 := by
      rw [hrd1, hw]; decide
    have hevenNext : ((core.pc &&& ~~~1#32) + 4#32).getLsbD 0 = false := by
      have h0 : ((core.pc &&& ~~~1#32) : BitVec 32).getLsbD 0 = false :=
        bv32_mask_even_lsb0 core.pc
      have hlsb : ∀ a b : BitVec 32, a.getLsbD 0 = false → b.getLsbD 0 = false →
          (a + b).getLsbD 0 = false := by
        intro a b ha hb
        simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero, decide_eq_false_iff_not]
          at ha hb ⊢
        omega
      exact hlsb _ _ h0 rfl
    have ⟨q2, hstep2, hrm2, hcs2, _, hnqr2, hwb2⟩ :=
      exec_alu_step_to_fetchWb_any_mr cid q1 core shared (envs (t0 + 1)) (readys (t0 + 1))
        ((core.pc &&& ~~~1#32) + 4#32) .x20 hevenNext hrm1 hcs1 hbr1 hnpc1 hrd20 hnotBr1 hnotJalr1
        hdt1 hnqr1 hpa1 hnqrNext
    refine ⟨2, q2, _, fun s hs => ?_, ?_, hrm2, hcs2, hnqr2, hwb2⟩
    · match s, hs with
      | 0, _ => rfl
      | 1, _ => simp only [runPicoCoreStream, hstep1]
      | 2, _ => simp only [runPicoCoreStream, hstep1, hstep2]
    · simp only [runPicoCoreStream, hstep1, hstep2]

private theorem waitQuantum_reach_fetchWb_stream (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hw : picoLatchedWord cid shared (core.pc &&& ~~~1#32) = 0x0000_0A13#32)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩)
    (hnqrPc : NoQuantaRdAt cid shared (core.pc &&& ~~~1#32))
    (hnqrNext : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + 4#32)) :
    ∃ (k : Nat) (qW : PicoRv32State) (wdata : BitVec 32),
      (∀ s ≤ k, (runPicoCoreStream cid q shared envs readys t0 s).2 = shared) ∧
      runPicoCoreStream cid q shared envs readys t0 k = (qW, shared) ∧
      RegsAndMulInv qW core ∧
      qW.core.exec.cpu_state = cpuStateFetch ∧
      FetchNoQuantaRd qW.core.dec ∧
      FetchWbState cid shared qW .x20 wdata ((core.pc &&& ~~~1#32) + 4#32) := by
  cases hrel with
  | trapped htr => rw [hnt] at htr; cases htr
  | pendingWb _ hpw => rw [hnp] at hpw; cases hpw
  | clean _ _ hcb =>
    cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      obtain ⟨k1, q1, _, htraj1, hrun1, hcb1, hst1⟩ :=
        fetchWait_to_ready_stream_traj cid q core shared envs readys t0 hlive hrm hcs hst hbr hnpc
          hfmi hnqr hnqrPc
      have hnotW : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q1.core.exec.cpu_state = cpuStateFetch ∧
            (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
        rcases hst1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inr h2⟩
      obtain ⟨k2, qW, wd, htraj2, hrun2, hrmW, hcsW, hnqrW, hwbW⟩ :=
        readyClean_waitQuantum_to_fetchWb_stream cid q1 core shared envs readys (t0 + k1) hcb1
          hnotW hw hdec hnqrNext
      refine ⟨k1 + k2, qW, wd, fun s hs => ?_, ?_, hrmW, hcsW, hnqrW, hwbW⟩
      · by_cases hle : s ≤ k1
        · exact htraj1 s hle
        · have hEq : s = k1 + (s - k1) := by omega
          rw [hEq, runPicoCoreStream_add, hrun1]
          exact htraj2 (s - k1) (by omega)
      · rw [runPicoCoreStream_add, hrun1]; exact hrun2
    | readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      exact readyClean_waitQuantum_to_fetchWb_stream cid q core shared envs readys t0
        (.readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
          hmwr hsec hlmv hdt hphw)
        (Or.inl hcs) hw hdec hnqrNext
    | readyJal hrm hcs hbr hnqr hdec' hop hwb =>
      exact readyClean_waitQuantum_to_fetchWb_stream cid q core shared envs readys t0
        (.readyJal hrm hcs hbr hnqr hdec' hop hwb) (Or.inr ⟨hcs, Or.inr hbr⟩) hw hdec hnqrNext
    | stalledPureWb hrm hcs hnqr hdec' href hpure hrdEq hdp hnpc hwb =>
      have hnotW : q.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q.core.exec.cpu_state = cpuStateFetch ∧
            (q.core.exec.latched_store = 1#1 ∨ q.core.exec.latched_branch = 1#1)) := by
        cases hwb with
        | normal hst _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
        | jal _ hbr _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inr hbr⟩
        | jalr hst _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr ⟨hcs, Or.inl hst⟩
      exact readyClean_waitQuantum_to_fetchWb_stream cid q core shared envs readys t0
        (.stalledPureWb hrm hcs hnqr hdec' href hpure hrdEq hdp hnpc hwb) hnotW hw hdec hnqrNext

private theorem fetchWb_waitQuantum_release_stream (cid : CoreId) (qW : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState) (wdata nextPc : BitVec 32)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (tW : Nat)
    (hqLive : QuantumLive envs)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hrmW : RegsAndMulInv qW core) (hcsW : qW.core.exec.cpu_state = cpuStateFetch)
    (hnqrW : FetchNoQuantaRd qW.core.dec)
    (hwbW : FetchWbState cid shared qW .x20 wdata nextPc)
    (hnqrNext : NoQuantaRdAt cid shared nextPc) :
    ∃ (k : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧
      runPicoCoreStream cid qW shared envs readys tW k = (q', shared) ∧
      CoreBoundaryRel cid q' { core with pc := nextPc } shared := by
  obtain ⟨d, hd⟩ := hqLive tW
  induction d generalizing tW with
  | zero =>
    have hq1 : (envs tW).quantum = true := by simpa [Nat.add_zero] using hd
    have hnoBlk : checkWriteBlock shared (envs tW) .x20 = none := by
      simp [checkWriteBlock, hq1]
    obtain ⟨q', hstep, hcb'⟩ := fetchWb_commit_any_mr cid qW core shared (envs tW) (readys tW)
      .x20 wdata nextPc hrmW hcsW hnqrW hwbW (fun _ => hnqrNext) hnoBlk
    have hcoreEq : ({ core with pc := nextPc, pendingWb := none } : BioCoreState) =
        { core with pc := nextPc } := by
      cases core; simp only [BioCoreState.mk.injEq, true_and]; exact hnp.symm
    rw [hcoreEq] at hcb'
    exact ⟨1, q', by decide, hstep, .clean hnt hnp hcb'⟩
  | succ m ih =>
    cases hq : (envs tW).quantum with
    | true =>
      have hnoBlk : checkWriteBlock shared (envs tW) .x20 = none := by
        simp [checkWriteBlock, hq]
      obtain ⟨q', hstep, hcb'⟩ := fetchWb_commit_any_mr cid qW core shared (envs tW) (readys tW)
        .x20 wdata nextPc hrmW hcsW hnqrW hwbW (fun _ => hnqrNext) hnoBlk
      have hcoreEq : ({ core with pc := nextPc, pendingWb := none } : BioCoreState) =
          { core with pc := nextPc } := by
        cases core; simp only [BioCoreState.mk.injEq, true_and]; exact hnp.symm
      rw [hcoreEq] at hcb'
      exact ⟨1, q', by decide, hstep, .clean hnt hnp hcb'⟩
    | false =>
      have hblk : checkWriteBlock shared (envs tW) .x20 = some .quantum := by
        simp [checkWriteBlock, hq]
      have hfrz := fetchWb_blocked_freeze cid qW shared (envs tW) (readys tW) .x20 wdata nextPc
        hcsW hnqrW hwbW hblk
      have hd' : (envs ((tW + 1) + m)).quantum = true := by
        have : (tW + 1) + m = tW + (m + 1) := by omega
        rw [this]; exact hd
      obtain ⟨k, q', hk, hrun, hrel⟩ := ih (tW + 1) hd'
      refine ⟨1 + k, q', by omega, ?_, hrel⟩
      rw [runPicoCoreStream_add, runPicoCoreStream_one, hfrz]
      exact hrun

private theorem gpioPulse_word_dec (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (him : gpioPulseImemLoaded (shared.imems.get cid))
    (hpc : core.pc = 12#32 ∨ core.pc = 20#32) :
    picoLatchedWord cid shared (core.pc &&& ~~~1#32) = 0x0000_0A13#32 ∧
    bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) =
      some ⟨⟨.ADDI .x20 .x0 (.int64 0)⟩, 4, .x0, .x0, true, false, some .x20⟩ ∧
    NoQuantaRdAt cid shared (core.pc &&& ~~~1#32) ∧
    NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + 4#32) := by
  rcases hpc with h12 | h20
  · rw [h12]
    have hmask : (12#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 3) := by decide
    have hnext : BitVec.ofNat 32 (4 * 3) + 4#32 = BitVec.ofNat 32 (4 * 4) := by decide
    rw [hmask, hnext]
    have hw3 := picoLatchedWord_of_local_word cid shared 3 _ (by omega) (him 3 (by decide))
    have hw3' : picoLatchedWord cid shared (BitVec.ofNat 32 (4 * 3)) = 0x0000_0A13#32 := hw3
    refine ⟨hw3', ?_,
      noQuantaRdAt_of_local_word cid shared 3 _ (by omega) (him 3 (by decide)) (by decide)
        (by decide),
      noQuantaRdAt_of_local_word cid shared 4 _ (by omega) (him 4 (by decide)) (by decide)
        (by decide)⟩
    rw [← bioDecode_picoLatchedWord, hw3']; rfl
  · rw [h20]
    have hmask : (20#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 5) := by decide
    have hnext : BitVec.ofNat 32 (4 * 5) + 4#32 = BitVec.ofNat 32 (4 * 6) := by decide
    rw [hmask, hnext]
    have hw5 := picoLatchedWord_of_local_word cid shared 5 _ (by omega) (him 5 (by decide))
    have hw5' : picoLatchedWord cid shared (BitVec.ofNat 32 (4 * 5)) = 0x0000_0A13#32 := hw5
    refine ⟨hw5', ?_,
      noQuantaRdAt_of_local_word cid shared 5 _ (by omega) (him 5 (by decide)) (by decide)
        (by decide),
      noQuantaRdAt_of_local_word cid shared 6 _ (by omega) (him 6 (by decide)) (by decide)
        (by decide)⟩
    rw [← bioDecode_picoLatchedWord, hw5']; rfl

private theorem gpioPulse_stream_ind (cid : CoreId) (qPost : PicoRv32State) (c0 : BioCoreState)
    (sh0 : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (tStart : Nat)
    (mask : BitVec 32) (n : Nat)
    (hlive : BusLive readys) (hqLive : QuantumLive envs)
    (hrel0 : CoreBoundaryRel cid qPost c0 sh0)
    (him : gpioPulseImemLoaded (sh0.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid sh0 28#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0#32)
    (ha0 : c0.regs.X10 = mask) :
    let (core', shared') := bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs n)
    ∃ (K : Nat) (q' : PicoRv32State),
      K ≥ (gpioPulseCoreEnvs n).length ∧
      runPicoCoreStream cid qPost sh0 envs readys tStart K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      (∀ q : Nat, q < n →
        let (coreQ, sharedQ) := bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs (q + 1))
        ∃ (Kq : Nat) (qQ : PicoRv32State),
          Kq ≤ K ∧
          Kq ≥ (gpioPulseCoreEnvs (q + 1)).length ∧
          runPicoCoreStream cid qPost sh0 envs readys tStart Kq = (qQ, sharedQ) ∧
          CoreBoundaryRel cid qQ coreQ sharedQ ∧
          sharedQ.gpio.out = gpioPulseExpectedOut sh0.gpio.out mask q ∧
          (sharedQ.gpio.out &&& mask = if q % 2 == 0 then mask else 0#32) ∧
          (sharedQ.gpio.out &&& ~~~mask = sh0.gpio.out &&& ~~~mask)) := by
  induction n with
  | zero =>
    have h0 := fun t => gpioPulse_step_core_pc0 cid c0 sh0 (envs t) him hnt hnp hpc
    obtain ⟨k0, tRd0, tWb0, q1, hk0, _, _, _, hpair0⟩ :=
      qPicoRv32_refines_stepCore_stream cid qPost c0 sh0 envs readys tStart hlive hrel0
        (fun t => (h0 t).2)
    let c1 : BioCoreState := { c0 with pc := 4#32, gpioMask := mask }
    have hst0 : stepCore cid c0 sh0
        { clkCount := (envs tRd0).clkCount, quantum := (envs tWb0).quantum } =
        (c1, sh0, .stepped) := by
      rw [(gpioPulse_step_core_pc0 cid c0 sh0 _ him hnt hnp hpc).1, ha0]
    dsimp only at hpair0; rw [hst0] at hpair0; rcases hpair0 with ⟨hrun0, hrel1⟩
    have h1 := fun t => gpioPulse_step_core_pc4 cid c1 sh0 (envs t) him hnt hnp rfl
    obtain ⟨k1, tRd1, tWb1, q2, hk1, _, _, _, hpair1⟩ :=
      qPicoRv32_refines_stepCore_stream cid q1 c1 sh0 envs readys (tStart + k0) hlive hrel1
        (fun t => (h1 t).2)
    let c2 : BioCoreState := { c0 with pc := 8#32, gpioMask := mask }
    let sh2 : BioSharedState := { sh0 with gpio := sh0.gpio.withDir (sh0.gpio.dir ||| mask) }
    have hst1 : stepCore cid c1 sh0
        { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum } =
        (c2, sh2, .stepped) := by
      rw [(gpioPulse_step_core_pc4 cid c1 sh0 _ him hnt hnp rfl).1]
      dsimp only [c1, c2, sh2]; rw [ha0, bv32_and_self_top]
    dsimp only at hpair1; rw [hst1] at hpair1; rcases hpair1 with ⟨hrun1, hrel2⟩
    have hInv0 := gpioPulse_core_loop_inv cid c0 sh0 mask 0 him hnqr28 hnt hnp hpc ha0
    dsimp only at hInv0 ⊢
    rw [hInv0.1, hInv0.2]
    refine ⟨k0 + k1, q2, by simp [gpioPulseCoreEnvs]; omega, ?_, hrel2, fun q hq => by omega⟩
    rw [runPicoCoreStream_add, hrun0]; exact hrun1
  | succ k ih =>
    rcases hStepK : bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs k) with ⟨cK, shK⟩
    rw [hStepK] at ih
    dsimp only at ih
    obtain ⟨Kk, qK, hKkLen, hRunK, hRelK, hPrevQ⟩ := ih
    have hInvK := gpioPulse_core_loop_inv cid c0 sh0 mask k him hnqr28 hnt hnp hpc ha0
    rw [hStepK] at hInvK; dsimp only at hInvK
    rcases hInvK with ⟨hCK, hShK⟩
    have hInvS := gpioPulse_core_loop_inv cid c0 sh0 mask (k + 1) him hnqr28 hnt hnp hpc ha0
    rcases hStepS : bioCoreSteps cid c0 sh0 (gpioPulseCoreEnvs (k + 1)) with ⟨cS, shS⟩
    rw [hStepS] at hInvS; dsimp only at hInvS
    have himK : gpioPulseImemLoaded (shK.imems.get cid) := by rw [hShK]; exact him
    have hntK : cK.trapped = false := by rw [hCK]; exact hnt
    have hnpK : cK.pendingWb = none := by rw [hCK]; exact hnp
    have ha0K : cK.regs.X10 = mask := by rw [hCK]; exact ha0
    have hgmK : cK.gpioMask = mask := by rw [hCK]
    have hStepFin : ∃ (kDelta : Nat) (qS : PicoRv32State),
        kDelta ≥ (gpioPulseQuantumEnvs k).length ∧
        runPicoCoreStream cid qK shK envs readys (tStart + Kk) kDelta = (qS, shS) ∧
        CoreBoundaryRel cid qS cS shS := by
      by_cases hev : k % 2 = 0
      · have hbev : (k % 2 == 0) = true := beq_iff_eq.mpr hev
        have hbodd : ((k + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
        have hpcK : cK.pc = 8#32 := by rw [hCK, hbev]; rfl
        obtain ⟨kA, tRdA, tWbA, qA, hkA, _, _, _, hpairA⟩ :=
          qPicoRv32_refines_stepCore_stream cid qK cK shK envs readys (tStart + Kk) hlive hRelK
            (fun t => (gpioPulse_step_core_pc8 cid cK shK (envs t) himK hntK hnpK hpcK).2)
        have hShSEq :
            { shK with gpio := shK.gpio.withOut (shK.gpio.out ||| (cK.gpioMask &&& cK.regs.X10)) }
              = shS := by
          rw [hInvS.2, hShK, hgmK, ha0K, bv32_and_self_top]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev]
          cases k with
          | zero => simp only [↓reduceIte, gpio_withDir_out]
          | succ m =>
            have hmOdd : (m % 2 == 0) = false := beq_false_of_ne (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
              gpio_withOut_withOut, hmOdd, Bool.false_eq_true, bv32_and_not_or_top]
        have hstA : stepCore cid cK shK
            { clkCount := (envs tRdA).clkCount, quantum := (envs tWbA).quantum } =
            ({ cK with pc := 12#32 }, shS, .stepped) := by
          rw [(gpioPulse_step_core_pc8 cid cK shK _ himK hntK hnpK hpcK).1, hShSEq]
        dsimp only at hpairA; rw [hstA] at hpairA; rcases hpairA with ⟨hrunA, hrelA⟩
        have himS : gpioPulseImemLoaded (shS.imems.get cid) := by rw [hInvS.2]; exact him
        have hwd := gpioPulse_word_dec cid { cK with pc := 12#32 } shS himS (Or.inl rfl)
        obtain ⟨kW, qW, wd, _, hrunW, hrmW, hcsW, hnqrW, hwbW⟩ :=
          waitQuantum_reach_fetchWb_stream cid qA { cK with pc := 12#32 } shS envs readys
            (tStart + Kk + kA) hlive hrelA hntK hnpK hwd.1 hwd.2.1 hwd.2.2.1 hwd.2.2.2
        obtain ⟨kB, qB, hkB, hrunB, hrelB⟩ :=
          fetchWb_waitQuantum_release_stream cid qW { cK with pc := 12#32 } shS wd
            ((12#32 &&& ~~~1#32) + 4#32) envs readys (tStart + Kk + kA + kW) hqLive hntK hnpK
            hrmW hcsW hnqrW hwbW hwd.2.2.2
        have hCS : ({ { cK with pc := 12#32 } with pc := (12#32 &&& ~~~1#32) + 4#32 } :
            BioCoreState) = cS := by
          rw [hInvS.1, hCK]; simp [hbodd]
        rw [hCS] at hrelB
        refine ⟨kA + (kW + kB), qB, by simp [gpioPulseQuantumEnvs, hbev]; omega, ?_, hrelB⟩
        rw [runPicoCoreStream_add, hrunA]; dsimp only
        rw [runPicoCoreStream_add, hrunW]; dsimp only
        exact hrunB
      · have hbev : (k % 2 == 0) = false := beq_false_of_ne hev
        have hbevn : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        have hpcK : cK.pc = 16#32 := by rw [hCK, hbev]; rfl
        obtain ⟨kA, tRdA, tWbA, qA, hkA, _, _, _, hpairA⟩ :=
          qPicoRv32_refines_stepCore_stream cid qK cK shK envs readys (tStart + Kk) hlive hRelK
            (fun t => (gpioPulse_step_core_pc16 cid cK shK (envs t) himK hntK hnpK hpcK).2)
        have hShSEq :
            { shK with gpio := shK.gpio.withOut (shK.gpio.out &&& ~~~(cK.gpioMask &&& ~~~0#32)) }
              = shS := by
          rw [hInvS.2, hShK, hgmK, bv32_and_not_zero_top]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpioPulseExpectedOut, hbev,
            Bool.false_eq_true]
          cases k with
          | zero => exact absurd rfl hev
          | succ m =>
            have hmEv : (m % 2 == 0) = true := beq_iff_eq.mpr (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out,
              gpio_withOut_withOut, hmEv, bv32_or_and_not_top]
        have hstA : stepCore cid cK shK
            { clkCount := (envs tRdA).clkCount, quantum := (envs tWbA).quantum } =
            ({ cK with pc := 20#32 }, shS, .stepped) := by
          rw [(gpioPulse_step_core_pc16 cid cK shK _ himK hntK hnpK hpcK).1, hShSEq]
        dsimp only at hpairA; rw [hstA] at hpairA; rcases hpairA with ⟨hrunA, hrelA⟩
        have himS : gpioPulseImemLoaded (shS.imems.get cid) := by rw [hInvS.2]; exact him
        have hwd := gpioPulse_word_dec cid { cK with pc := 20#32 } shS himS (Or.inr rfl)
        obtain ⟨kW, qW, wd, _, hrunW, hrmW, hcsW, hnqrW, hwbW⟩ :=
          waitQuantum_reach_fetchWb_stream cid qA { cK with pc := 20#32 } shS envs readys
            (tStart + Kk + kA) hlive hrelA hntK hnpK hwd.1 hwd.2.1 hwd.2.2.1 hwd.2.2.2
        obtain ⟨kB, qB, hkB, hrunB, hrelB⟩ :=
          fetchWb_waitQuantum_release_stream cid qW { cK with pc := 20#32 } shS wd
            ((20#32 &&& ~~~1#32) + 4#32) envs readys (tStart + Kk + kA + kW) hqLive hntK hnpK
            hrmW hcsW hnqrW hwbW hwd.2.2.2
        have hpc24 : ({ { cK with pc := 20#32 } with pc := (20#32 &&& ~~~1#32) + 4#32 } :
            BioCoreState) = { cK with pc := 24#32 } := by rfl
        rw [hpc24] at hrelB
        have hnqr28S : NoQuantaRdAt cid shS 28#32 := by
          have hi : shS.imems = sh0.imems := by rw [hInvS.2]
          have hf : shS.filter = sh0.filter := by rw [hInvS.2]
          have he : shS.extMem = sh0.extMem := by rw [hInvS.2]
          unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
            at hnqr28 ⊢
          rw [hi, hf, he]; exact hnqr28
        obtain ⟨kC, tRdC, tWbC, qC, hkC, _, _, _, hpairC⟩ :=
          qPicoRv32_refines_stepCore_stream cid qB { cK with pc := 24#32 } shS envs readys
            (tStart + Kk + kA + kW + kB) hlive hrelB
            (fun t => (gpioPulse_step_core_pc24 cid { cK with pc := 24#32 } shS (envs t) himS
              hnqr28S hntK hnpK rfl).2)
        have hstC : stepCore cid { cK with pc := 24#32 } shS
            { clkCount := (envs tRdC).clkCount, quantum := (envs tWbC).quantum } =
            (cS, shS, .stepped) := by
          rw [(gpioPulse_step_core_pc24 cid { cK with pc := 24#32 } shS _ himS hnqr28S hntK hnpK
            rfl).1, hInvS.1, hCK]; simp [hbevn]
        dsimp only at hpairC; rw [hstC] at hpairC; rcases hpairC with ⟨hrunC, hrelC⟩
        refine ⟨kA + (kW + (kB + kC)), qC, by simp [gpioPulseQuantumEnvs, hbev]; omega, ?_, hrelC⟩
        rw [runPicoCoreStream_add, hrunA]; dsimp only
        rw [runPicoCoreStream_add, hrunW]; dsimp only
        rw [runPicoCoreStream_add, hrunB]; dsimp only
        exact hrunC
    obtain ⟨kDelta, qS, hkDelta, hrunDelta, hrelS⟩ := hStepFin
    have hLenS : (gpioPulseCoreEnvs (k + 1)).length =
        (gpioPulseCoreEnvs k).length + (gpioPulseQuantumEnvs k).length := by
      rw [gpioPulseCoreEnvs_succ, List.length_append]
    have hRunFull : runPicoCoreStream cid qPost sh0 envs readys tStart (Kk + kDelta) = (qS, shS) :=
      by rw [runPicoCoreStream_add, hRunK]; exact hrunDelta
    refine ⟨Kk + kDelta, qS, by omega, hRunFull, hrelS, fun q hq => ?_⟩
    by_cases hlt : q < k
    · obtain ⟨Kq, qQ, hleK, hgeL, hrunQ, hrelQ, houtQ, hmaskQ, hkeepQ⟩ := hPrevQ q hlt
      exact ⟨Kq, qQ, by omega, hgeL, hrunQ, hrelQ, houtQ, hmaskQ, hkeepQ⟩
    · have hqk : q = k := by omega
      subst hqk
      dsimp only; rw [hStepS]
      have houtS : shS.gpio.out = gpioPulseExpectedOut sh0.gpio.out mask q := by
        rw [hInvS.2]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gpio_withOut_out]
      refine ⟨Kk + kDelta, qS, Nat.le_refl _, by omega, hRunFull, hrelS, houtS, ?_, ?_⟩
      · rw [houtS]; unfold gpioPulseExpectedOut
        cases (q % 2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv32_and_not_and_self_top _ _
        · simp only [↓reduceIte]; exact bv32_or_and_self_top _ _
      · rw [houtS]; unfold gpioPulseExpectedOut
        cases (q % 2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact bv32_and_not_and_not_top _ _
        · simp only [↓reduceIte]; exact bv32_or_and_not_top _ _

/-- **End-to-End Streaming `qPicoRv32` Execution of `GpioPulseProg`
(`qPicoRv32_exec_gpioPulseProg`, `<= std3`):**
Composes `qPicoRv32_reset_establishes_rel_any_mr` and `qPicoRv32_refines_stepCore_stream` on
`1,202`-FF `qPicoRv32` (inside `CoreRefinesRel.stepPicoCore`) with `GpioPulseProg` under ANY
`BusLive readys` wait-state stream (including `REGISTER_RAM` 1-cycle waits `t % 2 == 1`) and ANY
per-cycle `envs : Nat → BioCoreEnv` satisfying `QuantumLive envs` (including advancing `clkCount`
and 1-cycle `quantum` pulses):
1. A single streaming run `runPicoCoreStream cid qRst shared0 envs readys t0 (1 + K)` from
   hardware reset (`resetn = 0#1`) reaches `CoreBoundaryRel`-related `(q', core', shared')`.
2. Every quantum `q < n` occurs at a prefix `1 + Kq ≤ 1 + K` of that same hardware trace with
   `sharedQ.gpio.out = gpioPulseExpectedOut shared0.gpio.out mask q`, masked pins alternating
   HIGH/LOW, and unmasked pins `~mask` preserved.
3. Final `shared'.gpio.dir = shared0.gpio.dir ||| mask`, `core'.gpioMask = mask`, zero trap, and
   all other BIO shared state is framed. -/
theorem qPicoRv32_exec_gpioPulseProg (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (mask : BitVec 32) (n : Nat)
    (hlive : BusLive readys) (hqLive : QuantumLive envs)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (ha0 : core0.regs.X10 = mask)
    (him : gpioPulseImemLoaded (shared0.imems.get cid))
    (hnqr28 : NoQuantaRdAt cid shared0 28#32) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let coreRst := BioCoreState.reset core0
    let (core', shared') := bioCoreSteps cid coreRst shared0 (gpioPulseCoreEnvs n)
    (∃ (K : Nat) (q' : PicoRv32State),
      K ≥ (gpioPulseCoreEnvs n).length ∧
      runPicoCoreStream cid qRst shared0 envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      (∀ q : Nat, q < n →
        let (coreQ, sharedQ) := bioCoreSteps cid coreRst shared0 (gpioPulseCoreEnvs (q + 1))
        ∃ (Kq : Nat) (qQ : PicoRv32State),
          Kq ≤ K ∧
          Kq ≥ (gpioPulseCoreEnvs (q + 1)).length ∧
          runPicoCoreStream cid qRst shared0 envs readys t0 (1 + Kq) = (qQ, sharedQ) ∧
          CoreBoundaryRel cid qQ coreQ sharedQ ∧
          sharedQ.gpio.out = gpioPulseExpectedOut shared0.gpio.out mask q ∧
          (sharedQ.gpio.out &&& mask = if q % 2 == 0 then mask else 0#32) ∧
          (sharedQ.gpio.out &&& ~~~mask = shared0.gpio.out &&& ~~~mask))) ∧
    core'.gpioMask = mask ∧
    core'.trapped = false ∧
    shared'.gpio.dir = shared0.gpio.dir ||| mask ∧
    shared'.imems = shared0.imems ∧
    shared'.fifos = shared0.fifos ∧
    shared'.extMem = shared0.extMem ∧
    shared'.filter = shared0.filter ∧
    shared'.eventBits = shared0.eventBits ∧
    shared'.fifoEvents = shared0.fifoEvents ∧
    shared'.irqCfg = shared0.irqCfg := by
  have hnqrPc0 : NoQuantaRdAt cid shared0 0#32 :=
    noQuantaRdAt_of_local_word cid shared0 0 _ (by omega) (him 0 (by decide))
      (by decide) (by decide)
  obtain ⟨qPost, hPost, hRelPost⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared0 (envs t0) (readys t0) rstInp
      hregs0 hnqr0Dec hrst hnqrPc0
  have ha0Rst : (BioCoreState.reset core0).regs.X10 = mask := ha0
  have hInvN := gpioPulse_core_loop_inv cid (BioCoreState.reset core0) shared0 mask n him hnqr28
    rfl rfl rfl ha0Rst
  obtain ⟨K, q', hKLen, hRunK, hRelK, hQs⟩ :=
    gpioPulse_stream_ind cid qPost (BioCoreState.reset core0) shared0 envs readys (t0 + 1) mask n
      hlive hqLive hRelPost him hnqr28 rfl rfl rfl ha0Rst
  dsimp only at hInvN hRunK hRelK hQs ⊢
  obtain ⟨hCN, hShN⟩ := hInvN
  have hdirN : (bioCoreSteps cid (BioCoreState.reset core0) shared0
      (gpioPulseCoreEnvs n)).2.gpio.dir = shared0.gpio.dir ||| mask := by
    rw [hShN]
    cases n with
    | zero => exact gpio_withDir_dir _ _
    | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte, gpio_withOut_dir, gpio_withDir_dir]
  refine ⟨⟨K, q', hKLen, ?_, hRelK, fun q hq => ?_⟩,
    by rw [hCN], by rw [hCN]; rfl, hdirN, by rw [hShN], by rw [hShN], by rw [hShN],
    by rw [hShN], by rw [hShN], by rw [hShN], by rw [hShN]⟩
  · rw [runPicoCoreStream_add, runPicoCoreStream_one, hPost]; exact hRunK
  · obtain ⟨Kq, qQ, hle, hge, hrunQ, hrelQ, houtQ, hmaskQ, hkeepQ⟩ := hQs q hq
    refine ⟨Kq, qQ, hle, hge, ?_, hrelQ, houtQ, hmaskQ, hkeepQ⟩
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hPost]; exact hrunQ

/-- **Streaming Quantum-Barrier Blocking on `qPicoRv32` with All-Cycle Trajectory Exclusion
(`qPicoRv32_gpioPulse_blocks_without_quantum`, `<= std3`):**
At either `mv x20, zero` barrier (`pc = 12#32` or `pc = 20#32`), for ANY `BusLive readys` wait-state
stream and ANY per-cycle `envs` (e.g. advancing `clkCount`) with `(envs (t0 + s)).quantum = false`
for all `s`:
1. Every architectural prefix `stepEnvs` whose steps have `quantum = false` leaves `(core, shared)`
   unchanged.
2. Every hardware cycle `t : Nat` of `runPicoCoreStream cid q shared envs readys t0 t` leaves
   `shared` untouched.
3. For any `m : Nat`, `∃ K ≥ m` with `StreamSampleAligned envs t0 K stepEnvs` reaching a
   `CoreBoundaryRel`-related `q'` at `(core, shared)`. -/
theorem qPicoRv32_gpioPulse_blocks_without_quantum (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 m : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (him : gpioPulseImemLoaded (shared.imems.get cid))
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = 12#32 ∨ core.pc = 20#32)
    (hq : ∀ t : Nat, (envs (t0 + t)).quantum = false) :
    (∀ stepEnvs : List BioCoreEnv, (∀ e ∈ stepEnvs, e.quantum = false) →
      bioCoreSteps cid core shared stepEnvs = (core, shared)) ∧
    (∀ t : Nat, (runPicoCoreStream cid q shared envs readys t0 t).2 = shared) ∧
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ m ∧
      stepEnvs.length = m ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid core shared stepEnvs = (core, shared) ∧
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared) ∧
      CoreBoundaryRel cid q' core shared := by
  have hStepBlk : ∀ env : BioCoreEnv, env.quantum = false →
      stepCore cid core shared env = (core, shared, .blocked .quantum) := by
    intro env hqe
    rcases hpc with h12 | h20
    · exact (gpioPulse_step_core_pc12 cid core shared env him hnt hnp h12).1 hqe
    · exact (gpioPulse_step_core_pc20 cid core shared env him hnt hnp h20).1 hqe
  have hPreAll : ∀ env : BioCoreEnv, StepPrecondStream cid core shared env := by
    intro env
    rcases hpc with h12 | h20
    · exact (gpioPulse_step_core_pc12 cid core shared env him hnt hnp h12).2.2
    · exact (gpioPulse_step_core_pc20 cid core shared env him hnt hnp h20).2.2
  have hBioConst : ∀ stepEnvs : List BioCoreEnv, (∀ e ∈ stepEnvs, e.quantum = false) →
      bioCoreSteps cid core shared stepEnvs = (core, shared) := by
    intro stepEnvs
    induction stepEnvs with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hall
      simp only [bioCoreSteps, hStepBlk e (hall e List.mem_cons_self)]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem e hx))
  have hwd := gpioPulse_word_dec cid core shared him hpc
  obtain ⟨kW, qW, wd, htrajW, hrunW, _, hcsW, hnqrW, hwbW⟩ :=
    waitQuantum_reach_fetchWb_stream cid q core shared envs readys t0 hlive hrel hnt hnp
      hwd.1 hwd.2.1 hwd.2.2.1 hwd.2.2.2
  have hFrzW : ∀ t : Nat, (runPicoCoreStream cid qW shared envs readys (t0 + kW) t).2 = shared := by
    intro t
    have hfrz := runPicoCoreStream_freeze cid qW shared envs readys (t0 + kW) (fun s => by
      have hqs : (envs (t0 + kW + s)).quantum = false := by
        have hEq : t0 + kW + s = t0 + (kW + s) := by omega
        rw [hEq]; exact hq (kW + s)
      exact fetchWb_blocked_freeze (reason := .quantum) cid qW shared (envs (t0 + kW + s))
        (readys (t0 + kW + s)) .x20 wd ((core.pc &&& ~~~1#32) + 4#32) hcsW hnqrW hwbW
        (by simp [checkWriteBlock, hqs])) t
    rw [hfrz]
  have hTraj : ∀ t : Nat, (runPicoCoreStream cid q shared envs readys t0 t).2 = shared :=
    runPicoCoreStream_shared_traj_add cid q qW shared envs readys t0 kW htrajW hrunW hFrzW
  have hInvRun : ∀ (n : Nat) (tS : Nat) (qS : PicoRv32State), t0 ≤ tS →
      CoreBoundaryRel cid qS core shared →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs tS K stepEnvs ∧
        bioCoreSteps cid core shared stepEnvs = (core, shared) ∧
        runPicoCoreStream cid qS shared envs readys tS K = (q', shared) ∧
        CoreBoundaryRel cid q' core shared := by
    intro n
    induction n with
    | zero =>
      intro tS qS _ hrelS
      exact ⟨0, [], qS, Nat.le_refl 0, rfl, rfl, rfl, rfl, hrelS⟩
    | succ r ih =>
      intro tS qS hge hrelS
      obtain ⟨k1, tRd, tWb, q1, hk1, htLo, htMid, htHi, hpair1⟩ :=
        qPicoRv32_refines_stepCore_stream cid qS core shared envs readys tS hlive hrelS
          (fun t => hPreAll (envs t))
      have hqWb : (envs tWb).quantum = false := by
        have hEq : tWb = t0 + (tWb - t0) := by omega
        rw [hEq]; exact hq (tWb - t0)
      let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      have hst1 : stepCore cid core shared e1 = (core, shared, .blocked .quantum) :=
        hStepBlk e1 hqWb
      dsimp only at hpair1; rw [hst1] at hpair1; rcases hpair1 with ⟨hrun1, hrel1⟩
      obtain ⟨K2, restEnvs, q2, hK2, hlen2, halign2, hbio2, hrun2, hrel2⟩ :=
        ih (tS + k1) q1 (by omega) hrel1
      refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2], ?_, ?_, ?_, hrel2⟩
      · refine ⟨k1, tRd, tWb, hk1, by omega, htLo, htMid, htHi, rfl, ?_⟩
        simpa [Nat.add_sub_cancel_left] using halign2
      · simp only [bioCoreSteps, hst1]; exact hbio2
      · rw [runPicoCoreStream_add, hrun1]; exact hrun2
  exact ⟨hBioConst, hTraj, hInvRun m t0 q (Nat.le_refl t0) hrel⟩

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_gpioPulseProg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_gpioPulseProg

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_gpioPulse_blocks_without_quantum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_gpioPulse_blocks_without_quantum

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
