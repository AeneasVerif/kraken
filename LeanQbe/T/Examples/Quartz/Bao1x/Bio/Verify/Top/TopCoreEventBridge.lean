/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.EventSyncProg
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Top-Level Bridge: Streaming `qPicoRv32` Execution of `EventSyncProg`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreEventBridge`)

Composes Layer L3 streaming core refinement (`qPicoRv32_refines_stepCore_stream`,
`qPicoRv32_reset_establishes_rel_any_mr`, and `coreBoundaryRel_frame_imem`) directly with Layer L5
`EventSyncProg` inside the standalone `CoreRefinesRel.stepPicoCore` harness under arbitrary
`BusLive readys` wait-state streams (including silicon `REGISTER_RAM` 1-cycle wait states
`t % 2 == 1`) and arbitrary per-cycle `envs : Nat → BioCoreEnv`:

- `qPicoRv32_eventSync_blocks_before_signal`: at Core 1 `pc = 12#32` (`mv a2, x30`) with
  `eventMask = 1 <<< e` and event bit `e` clear, proves all-cycle `shared` invariance on
  `runPicoCoreStream` for arbitrary `BusLive readys` and `envs`, plus `StreamSampleAligned`
  stuttering across any `m` architectural polls.
- `qPicoRv32_exec_eventSyncProg_handshake`: lifts the full 6-phase Core 0 ↔ Core 1 event barrier
  handshake (`eventSyncProg_handshake_spec`) from hardware reset onto two `1,202`-FF `qPicoRv32`
  instances connected through `coreBoundaryRel_frame_imem` across shared FIFO 0 and event-bit
  mutations.

*Scope boundary:* Execution is over `qPicoRv32` inside `CoreRefinesRel.stepPicoCore` with
existential retirement cycle counts `∃ K` (no upper bound); coupling `stepPicoCore` to the four
cores embedded inside `11,849`-FF `qBioBdma` (L3 ↔ L1) is outside this module.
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

/-! ## 1. BitVec Event Helpers & Per-Instruction `StepPrecondStream` Lemmas -/

private theorem ev_one_shiftLeft_getLsbD (e : Fin 24) (i : Nat) (hi : i < 32) :
    (1#32 <<< e.val).getLsbD i = decide (i = e.val) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hge : e.val ≤ i
  · by_cases heq : i = e.val
    · subst heq
      simp only [hi, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
        Nat.sub_self]
      rfl
    · have hpos : 0 < i - e.val := by omega
      have hpow : 2 ≤ 2 ^ (i - e.val) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i - e.val); omega
      have hdiv : 1 / 2 ^ (i - e.val) = 0 := Nat.div_eq_of_lt (by omega)
      have h1 : (1#32).getLsbD (i - e.val) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 1 % 2 ^ 32 = 1 from rfl, hdiv]; rfl
      simp only [hi, decide_true, Bool.true_and, h1, Bool.and_false, heq, decide_false]
  · have hne : i ≠ e.val := by omega
    simp only [hi, decide_true, Bool.true_and, hne, decide_false,
      show i < e.val by omega, Bool.not_true, Bool.false_and]

private theorem ev_mask_ne_zero (e : Fin 24) : (1#32 <<< e.val) ≠ 0#32 := by
  intro h
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD e.val) h
  rw [ev_one_shiftLeft_getLsbD e e.val (by omega), decide_eq_true rfl, BitVec.getLsbD_zero] at hb
  cases hb

private theorem ev_mask_and_agg_zero (sh : BioSharedState) (e : Fin 24)
    (hclr : sh.eventBits.getLsbD e.val = false) :
    (1#32 <<< e.val) &&& sh.aggregatedEvents = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, ev_one_shiftLeft_getLsbD e i hi, BitVec.getLsbD_zero]
  by_cases heq : i = e.val
  · subst heq
    simp only [decide_true, Bool.true_and]
    unfold BioSharedState.aggregatedEvents
    rw [BitVec.getLsbD_append]
    simp only [e.isLt, ↓reduceIte, hclr]
  · simp only [heq, decide_false, Bool.false_and]

private theorem ev_mask_and_agg_ne_zero (sh : BioSharedState) (e : Fin 24) :
    let ev' := sh.eventBits ||| (1#32 <<< e.val).extractLsb' 0 24
    let sh' := { sh with eventBits := ev' }
    (1#32 <<< e.val) &&& sh'.aggregatedEvents ≠ 0#32 ∧
    sh'.aggregatedEvents.getLsbD e.val = true := by
  dsimp only
  have hbit :
      ({ sh with eventBits :=
          sh.eventBits ||| (1#32 <<< e.val).extractLsb' 0 24 }).aggregatedEvents.getLsbD e.val =
      true := by
    unfold BioSharedState.aggregatedEvents
    rw [BitVec.getLsbD_append]
    simp only [e.isLt, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', Nat.zero_add,
      ev_one_shiftLeft_getLsbD e e.val (by omega), decide_true, Bool.true_and, Bool.or_true]
  refine ⟨?_, hbit⟩
  intro h
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD e.val) h
  rw [BitVec.getLsbD_and, ev_one_shiftLeft_getLsbD e e.val (by omega), decide_eq_true rfl,
      hbit, BitVec.getLsbD_zero] at hb
  cases hb

private theorem ev_bits_set_clear_restore (eb : BitVec 24) (e : Fin 24)
    (hclr : eb.getLsbD e.val = false) :
    (eb ||| (1#32 <<< e.val).extractLsb' 0 24) &&& ~~~((1#32 <<< e.val).extractLsb' 0 24) = eb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    ev_one_shiftLeft_getLsbD e i (by omega)]
  by_cases heq : i = e.val
  · subst heq
    simp only [decide_true, Bool.or_true, Bool.not_true, Bool.and_false]
    exact hclr.symm
  · simp [heq]

private theorem ev_readWord32_eq_of_mem_eq (cid : CoreId) (sh1 sh2 : BioSharedState)
    (him : sh2.imems = sh1.imems) (hfl : sh2.filter = sh1.filter) (hex : sh2.extMem = sh1.extMem) :
    ∀ a, bioReadWord32 cid sh2 a = bioReadWord32 cid sh1 a := by
  intro a; unfold bioReadWord32; rw [him, hfl, hex]

private theorem ev_noQuantaRdAt_of_mem_eq (cid : CoreId) (sh1 sh2 : BioSharedState) (a : BitVec 32)
    (him : sh2.imems = sh1.imems) (hfl : sh2.filter = sh1.filter) (hex : sh2.extMem = sh1.extMem)
    (hnqr : NoQuantaRdAt cid sh1 a) : NoQuantaRdAt cid sh2 a := by
  unfold NoQuantaRdAt picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf bioReadWord32
    at hnqr ⊢
  rw [him, hfl, hex]; exact hnqr

private theorem ev_stepClean_addi_x0 (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI rd .x0 (.int64 imm)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (imm.toBitVec.setWidth 32) },
       shared, .stepped) := by
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl]
  have hev : archEvalRegs cid core shared env (.ADDI rd .x0 (.int64 imm)) = core.regs.toRegFile :=
    rfl
  rw [hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!,
    opArchRd, bioDestReg]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.ADDI rd .x0 (.int64 imm)) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ (by decide : (Reg.x0).toNat < 16), BioRegs.get_x0,
    BitVec.zero_add, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem ev_stepClean_sll_lt16 (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let sh := (core.regs.get rs2).toNat % 32
    stepCoreCleanOp cid core shared env (.SLL rd rs1 rs2) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd (core.regs.get rs1 <<< sh) },
       shared, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false := by
    cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hrdne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hdw : ∀ w, applyDeviceWrite core shared rd w =
      ({ core with regs := core.regs.set rd w }, shared) := fun w => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.SLL rd rs1 rs2) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]; simp only [hm1, hm2, he1, he2]; rfl
  have ham : archFifoRdMask (.SLL rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm1, hm2]; rfl
  have hev : archEvalRegs cid core shared env (.SLL rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos shared 0#4 = shared from rfl, hev]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    Config.bits, Xlen.bits]
  simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    show isFenceOp (.SLL rd rs1 rs2) = false from rfl, RegFile.get_set_same _ hrd0 _,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hdw]
  have hpc :
      (Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

private theorem evSyncC1_step_pc12 (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (e : Fin 24) (him1 : eventSyncCore1ImemLoaded (sh.imems.get 1))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 12#32)
    (hmask : c.eventMask = 1#32 <<< e.val) :
    (sh.eventBits.getLsbD e.val = false → stepCore 1 c sh env = (c, sh, .blocked .event)) ∧
    ((1#32 <<< e.val) &&& sh.aggregatedEvents ≠ 0#32 →
      stepCore 1 c sh env =
        ({ c with pc := 16#32, regs := c.regs.set .a2 sh.aggregatedEvents }, sh, .stepped)) ∧
    StepPrecondStream 1 c sh env := by
  have hdec : bioDecode ((eventSyncCore1Words[3]'(by decide)).extractLsb' 0 16)
      (eventSyncCore1Words[3]'(by decide)) =
      some ⟨⟨.ADDI .a2 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .a2⟩ := rfl
  have hclean := stepCore_eq_clean_of_word 1 c sh env 3 _ _ (by omega) hnt hnp hpc
    (him1 3 (by decide)) hdec rfl
  refine ⟨fun hclr => ?_, fun hnz => ?_, ?_⟩
  · rw [hclean]
    exact stepCoreCleanOp_eventWait_block 1 c sh env .a2 4
      (by rw [hmask]; exact ev_mask_ne_zero e) (by rw [hmask]; exact ev_mask_and_agg_zero sh e hclr)
  · rw [hclean, stepCoreCleanOp_eventWait_ok 1 c sh env .a2 4 (by decide) (by decide)
      (Or.inr (by rw [hmask]; exact hnz))]
    simp only [hpc]; rfl
  · exact stepPrecondStream_of_nonStoreNonBranch_local_word 1 c sh env 3 _ _ (by omega) hnt hnp
      hpc (him1 3 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 1 sh 4 _ (by omega) (him1 4 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)

/-! ## 2. Streaming Pre-Signal `x30` Barrier Blocking on `qPicoRv32` (`<= std3`) -/

/-- **Streaming Event-Barrier Blocking on `qPicoRv32` with All-Cycle Trajectory Exclusion
(`qPicoRv32_eventSync_blocks_before_signal`, `<= std3`):**
When Core 1 is at `pc = 12#32` (`mv a2, x30`) with `eventMask = 1#32 <<< e.val` (`e : Fin 24`)
and event bit `e` is clear (`shared.eventBits.getLsbD e.val = false`), under ANY `BusLive readys`
wait-state stream and ANY per-cycle `envs : Nat → BioCoreEnv`:
1. Every architectural `stepEnvs` list leaves `(core, shared)` strictly unchanged.
2. Every hardware cycle `t : Nat` forever of `runPicoCoreStream 1 q shared envs readys t0 t`
   leaves `shared` completely untouched.
3. For any `m : Nat`, `∃ K ≥ m` with `StreamSampleAligned envs t0 K stepEnvs` reaching a
   `CoreBoundaryRel`-related `q'` at `(core, shared)`. -/
theorem qPicoRv32_eventSync_blocks_before_signal (q : PicoRv32State) (core : BioCoreState)
    (shared : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 m : Nat)
    (e : Fin 24)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel 1 q core shared)
    (him1 : eventSyncCore1ImemLoaded (shared.imems.get 1))
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 12#32)
    (hmask : core.eventMask = 1#32 <<< e.val)
    (hclr : shared.eventBits.getLsbD e.val = false) :
    (∀ stepEnvs : List BioCoreEnv, bioCoreSteps 1 core shared stepEnvs = (core, shared)) ∧
    (∀ t : Nat, (runPicoCoreStream 1 q shared envs readys t0 t).2 = shared) ∧
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ m ∧
      stepEnvs.length = m ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps 1 core shared stepEnvs = (core, shared) ∧
      runPicoCoreStream 1 q shared envs readys t0 K = (q', shared) ∧
      CoreBoundaryRel 1 q' core shared := by
  have hStepAll : ∀ env : BioCoreEnv,
      stepCore 1 core shared env = (core, shared, .blocked .event) ∧
      StepPrecondStream 1 core shared env := fun env =>
    let h := evSyncC1_step_pc12 core shared env e him1 hnt hnp hpc hmask
    ⟨h.1 hclr, h.2.2⟩
  have hBioConst : ∀ stepEnvs : List BioCoreEnv,
      bioCoreSteps 1 core shared stepEnvs = (core, shared) := by
    intro stepEnvs
    induction stepEnvs with
    | nil => rfl
    | cons env rest ih => simp only [bioCoreSteps, (hStepAll env).1]; exact ih
  let d12 : DecodedBioInstr :=
    ⟨⟨.ADDI .a2 .x30 (.int64 0)⟩, 4, .x30, .x0, true, false, some .a2⟩
  have hmask12 : (12#32 &&& ~~~1#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) := by decide
  have hw12 : picoLatchedWord 1 shared (core.pc &&& ~~~1#32) =
      eventSyncCore1Words[3]'(by decide) := by
    rw [hpc, hmask12]
    exact picoLatchedWord_of_local_word 1 shared 3 _ (by omega) (him1 3 (by decide))
  have hdec12 : bioDecode (bioFetchHalf 1 shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 1 shared (core.pc &&& ~~~1#32)) = some d12 := by
    rw [← bioDecode_picoLatchedWord, hw12]; rfl
  have hnqr12 : NoQuantaRdAt 1 shared (core.pc &&& ~~~1#32) := by
    rw [hpc, hmask12]
    exact noQuantaRdAt_of_local_word 1 shared 3 _ (by omega) (him1 3 (by decide))
      (by decide) (by decide)
  have hcrb : ∀ env : BioCoreEnv, checkReadBlock core shared env d12 = some .event := fun env => by
    have hnz := ev_mask_ne_zero e
    have hz := ev_mask_and_agg_zero shared e hclr
    simp [checkReadBlock, firstEmptyFifo, d12, bioQuantaRd, bioFifoRdMask, bioEventRd,
      hmask, hnz, hz, show (Reg.x30 == Reg.x20) = false from rfl,
      show (Reg.x0 == Reg.x20) = false from rfl, show (Reg.x30 == Reg.x30) = true from rfl]
  have hReadyFreeze : ∀ (qR : PicoRv32State) (tR : Nat), CleanBoundary 1 qR core shared →
      (qR.core.exec.cpu_state = cpuStateLdRs1 ∨
        (qR.core.exec.cpu_state = cpuStateFetch ∧
          (qR.core.exec.latched_store = 1#1 ∨ qR.core.exec.latched_branch = 1#1))) →
      ∀ t : Nat, (runPicoCoreStream 1 qR shared envs readys tR t).2 = shared := by
    intro qR tR hcb hnotW t
    cases hcb with
    | fetchWait _ hcs hst hbr _ _ _ =>
      rcases hnotW with h1 | ⟨_, h1 | h1⟩
      · rw [hcs] at h1; exact absurd h1 (by decide)
      · rw [hst] at h1; exact absurd h1 (by decide)
      · rw [hbr] at h1; exact absurd h1 (by decide)
    | readyJal _ _ _ _ hdec' hop _ => rw [hdec12] at hdec'; cases hdec'; cases hop
    | stalledPureWb _ _ _ hdec' _ hpure _ _ _ _ =>
      rw [hdec12] at hdec'; cases hdec'; exact absurd hpure (by decide)
    | readyLdRs1 hrm hcs _ _ _ _ _ _ _ hnoj hs2 _ _ _ _ _ _ _ _ _ _ _ =>
      have hfrz := runPicoCoreStream_freeze 1 qR shared envs readys tR (fun s =>
        ldRs1_blocked_freeze 1 qR core shared (envs (tR + s)) (readys (tR + s))
          hrm hcs hs2 hnoj hdec12 (by decide) (hcrb (envs (tR + s)))) t
      rw [hfrz]
  have hTraj : ∀ t : Nat, (runPicoCoreStream 1 q shared envs readys t0 t).2 = shared := by
    cases hrel with
    | trapped htr => rw [hnt] at htr; cases htr
    | pendingWb _ hpw => rw [hnp] at hpw; cases hpw
    | clean _ _ hcb =>
      cases hcb with
      | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
        obtain ⟨k1, q1, _, htraj1, hrun1, hcb1, hst1⟩ :=
          fetchWait_to_ready_stream_traj 1 q core shared envs readys t0 hlive hrm hcs hst hbr hnpc
            hfmi hnqr hnqr12
        have hnotW : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
            (q1.core.exec.cpu_state = cpuStateFetch ∧
              (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
          rcases hst1 with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, Or.inr h2⟩
        exact runPicoCoreStream_shared_traj_add 1 q q1 shared envs readys t0 k1 htraj1 hrun1
          (hReadyFreeze q1 (t0 + k1) hcb1 hnotW)
      | readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
          hmwr hsec hlmv hdt hphw =>
        exact hReadyFreeze q t0
          (.readyLdRs1 hrm hcs hst hsa hbr hpc' hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd
            hmwr hsec hlmv hdt hphw) (Or.inl hcs)
      | readyJal hrm hcs hbr hnqr hdec' hop hwb =>
        exact hReadyFreeze q t0 (.readyJal hrm hcs hbr hnqr hdec' hop hwb)
          (Or.inr ⟨hcs, Or.inr hbr⟩)
      | stalledPureWb hrm hcs hnqr hdec' href hpure hrdEq hdp hnpc hwb =>
        rw [hdec12] at hdec'; cases hdec'; exact absurd hpure (by decide)
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream 1 q core shared envs readys t0 m hlive hrel
      (fun c sh => c = core ∧ sh = shared) ⟨rfl, rfl⟩
      (fun c sh t ⟨hc, hsh⟩ => by rw [hc, hsh]; exact (hStepAll (envs t)).2)
      (fun c sh tRd tWb ⟨hc, hsh⟩ => by
        dsimp only; rw [hc, hsh, (hStepAll _).1]; exact ⟨rfl, rfl⟩)
  rw [hBioConst stepEnvs] at hrun hrel'
  exact ⟨hBioConst, hTraj, K, stepEnvs, q', hK, hlen, halign, hBioConst stepEnvs, hrun, hrel'⟩

/-! ## 3. Full 6-Phase Two-Core Streaming `EventSyncProg` Handshake on `qPicoRv32` (`<= std3`) -/

/-- **Two-Core Streaming `EventSyncProg` Handshake on `qPicoRv32`
(`qPicoRv32_exec_eventSyncProg_handshake`, `<= std3`):**
Composes `qPicoRv32_reset_establishes_rel_any_mr`, `qPicoRv32_refines_stepCore_stream`,
`qPicoRv32_eventSync_blocks_before_signal`, and `coreBoundaryRel_frame_imem` across TWO `1,202`-FF
`qPicoRv32` instances (`Core 0` producer and `Core 1` consumer inside `CoreRefinesRel.stepPicoCore`)
under arbitrary `BusLive readys0`, `BusLive readys1` wait-state streams and arbitrary per-cycle
`envs0`, `envs1`:
- Phase 1 (Core 1 setup, `K1a ≥ 3`): computes `1 <<< e` and programs `x27 := 1 <<< e`.
- Phase 2 (Core 1 pre-signal barrier, `K1b ≥ k₁` + all-cycle `shared` invariance): blocks on `x30`.
- Phase 3 (Core 0 push + mask, `K0a ≥ 3`): pushes `v` to FIFO 0, computes `1 <<< e`, and
  `coreBoundaryRel_frame_imem` carries Core 1's `CoreBoundaryRel` across the FIFO 0 mutation.
- Phase 4 (Core 1 post-push / pre-signal barrier, `K1c ≥ k₂` + all-cycle `shared` invariance):
  still blocks on `x30` even after FIFO 0 holds `v`.
- Phase 5 (Core 0 signal, `K0b ≥ 1`): writes `x28 := 1 <<< e` and `coreBoundaryRel_frame_imem`
  carries Core 1's `CoreBoundaryRel` across the `eventBits` update.
- Phase 6 (Core 1 wake/clear/pop, `K1d ≥ 3`): wakes on `x30` observing bit `e` in `a2`, clears
  bit `e` (`x29`, restoring `eventBits`), pops `v` into `a0`, empties FIFO 0 (`lastRead = v`),
  frames all other BIO shared state, and `coreBoundaryRel_frame_imem` preserves Core 0's
  `CoreBoundaryRel` against the final `shared` state. -/
theorem qPicoRv32_exec_eventSyncProg_handshake
    (q0_init q1_init : PicoRv32State) (core0_init core1_init : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs0 envs1 : Nat → BioCoreEnv) (readys0 readys1 : Nat → Bool) (t0 t1 : Nat)
    (v : BitVec 32) (e : Fin 24) (k₁ k₂ : Nat)
    (hlive0 : BusLive readys0) (hlive1 : BusLive readys1)
    (hregs0 : absBioRegs q0_init.cpuregs.regs = core0_init.regs)
    (hregs1 : absBioRegs q1_init.cpuregs.regs = core1_init.regs)
    (hnqr0Dec : FetchNoQuantaRd q0_init.core.dec)
    (hnqr1Dec : FetchNoQuantaRd q1_init.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hv : core0_init.regs.X10 = v)
    (he0 : core0_init.regs.X11 = BitVec.ofNat 32 e.val)
    (he1 : core1_init.regs.X11 = BitVec.ofNat 32 e.val)
    (him0 : eventSyncCore0ImemLoaded (sh0.imems.get 0))
    (him1 : eventSyncCore1ImemLoaded (sh0.imems.get 1))
    (hnqr0_16 : NoQuantaRdAt 0 sh0 16#32)
    (hnqr1_24 : NoQuantaRdAt 1 sh0 24#32)
    (hclr : sh0.eventBits.getLsbD e.val = false)
    (hf0 : (sh0.fifos.get 0).entries = []) :
    let q0Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q0_init.toQ rstInp.toQ).1
    let q1Rst := PicoRv32State.ofQ (qPicoRv32.stepFn q1_init.toQ rstInp.toQ).1
    ∃ (K1a K1b K0a K1c K0b K1d : Nat)
      (q0_1 q0_2 q1_1 q1_2 q1_3 q1_4 : PicoRv32State)
      (c0_final c1_final : BioCoreState)
      (sh2 sh3 sh5 : BioSharedState),
      K1a ≥ 3 ∧ K1b ≥ k₁ ∧ K0a ≥ 3 ∧ K1c ≥ k₂ ∧ K0b ≥ 1 ∧ K1d ≥ 3 ∧
      -- Phase 1 & 2: Core 1 setup from reset + pre-signal blocking (all-cycle `shared` unchanged)
      runPicoCoreStream 1 q1Rst sh0 envs1 readys1 t1 (1 + K1a) = (q1_1, sh0) ∧
      (∀ t : Nat, (runPicoCoreStream 1 q1_1 sh0 envs1 readys1 (t1 + 1 + K1a) t).2 = sh0) ∧
      runPicoCoreStream 1 q1_1 sh0 envs1 readys1 (t1 + 1 + K1a) K1b = (q1_2, sh0) ∧
      -- Phase 3: Core 0 from reset pushes `v` to FIFO 0 & computes `1 <<< e`
      runPicoCoreStream 0 q0Rst sh0 envs0 readys0 t0 (1 + K0a) = (q0_1, sh2) ∧
      -- Phase 4: Core 1 STILL blocks on `x30` after FIFO 0 holds `v`
      (∀ t : Nat,
        (runPicoCoreStream 1 q1_2 sh2 envs1 readys1 (t1 + 1 + K1a + K1b) t).2 = sh2) ∧
      runPicoCoreStream 1 q1_2 sh2 envs1 readys1 (t1 + 1 + K1a + K1b) K1c = (q1_3, sh2) ∧
      -- Phase 5: Core 0 signals event bit `e` via `x28`
      runPicoCoreStream 0 q0_1 sh2 envs0 readys0 (t0 + 1 + K0a) K0b = (q0_2, sh3) ∧
      -- Phase 6: Core 1 wakes (`x30`), clears bit `e` (`x29`), pops `v` (`x16`)
      runPicoCoreStream 1 q1_3 sh3 envs1 readys1 (t1 + 1 + K1a + K1b + K1c) K1d = (q1_4, sh5) ∧
      -- Final boundary relations for BOTH cores against final `sh5`
      CoreBoundaryRel 0 q0_2 c0_final sh5 ∧
      CoreBoundaryRel 1 q1_4 c1_final sh5 ∧
      -- Architectural postconditions matching `EventSyncProg.eventSyncProg_handshake_spec`
      c0_final.pc = 16#32 ∧ c0_final.trapped = false ∧
      c1_final.pc = 24#32 ∧ c1_final.trapped = false ∧
      (c1_final.regs.get .a2).getLsbD e.val = true ∧
      c1_final.regs.get .a0 = v ∧
      sh5.eventBits = sh0.eventBits ∧
      (sh5.fifos.get 0).entries = [] ∧
      (sh5.fifos.get 0).lastRead = v ∧
      sh5.fifos.get 1 = sh0.fifos.get 1 ∧
      sh5.fifos.get 2 = sh0.fifos.get 2 ∧
      sh5.fifos.get 3 = sh0.fifos.get 3 ∧
      sh5.gpio = sh0.gpio ∧
      sh5.fifoEvents = sh0.fifoEvents ∧
      sh5.imems = sh0.imems ∧
      sh5.extMem = sh0.extMem ∧
      sh5.filter = sh0.filter ∧
      sh5.irqCfg = sh0.irqCfg := by
  have heMod : (BitVec.ofNat 32 e.val).toNat % 32 = e.val := by
    simp only [BitVec.toNat_ofNat]; have := e.isLt; omega
  let m : BitVec 32 := 1#32 <<< e.val
  have hnqr0_0 : NoQuantaRdAt 0 sh0 0#32 :=
    noQuantaRdAt_of_local_word 0 sh0 0 _ (by omega) (him0 0 (by decide)) (by decide) (by decide)
  have hnqr1_0 : NoQuantaRdAt 1 sh0 0#32 :=
    noQuantaRdAt_of_local_word 1 sh0 0 _ (by omega) (him1 0 (by decide)) (by decide) (by decide)
  -- Hardware reset establishment for both cores
  obtain ⟨q0Post, hPost0, hRel0Post⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 0 q0_init core0_init sh0 (envs0 t0) (readys0 t0) rstInp
      hregs0 hnqr0Dec hrst hnqr0_0
  obtain ⟨q1Post, hPost1, hRel1Post⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr 1 q1_init core1_init sh0 (envs1 t1) (readys1 t1) rstInp
      hregs1 hnqr1Dec hrst hnqr1_0
  let c0Rst := BioCoreState.reset core0_init
  let c1Rst := BioCoreState.reset core1_init
  -- Phase 1: Core 1 setup (`addi t0, zero, 1; sll t0, t0, a1; mv x27, t0`)
  let c1_1 : BioCoreState := { c1Rst with pc := 4#32, regs := c1Rst.regs.set .t0 1#32 }
  let c1_2 : BioCoreState := { c1_1 with pc := 8#32, regs := c1_1.regs.set .t0 m }
  let c1_3 : BioCoreState := { c1_2 with pc := 12#32, eventMask := m }
  have h1s0 : ∀ env, stepCore 1 c1Rst sh0 env = (c1_1, sh0, .stepped) ∧
      StepPrecondStream 1 c1Rst sh0 env := fun env => by
    have hdec : bioDecode ((eventSyncCore1Words[0]'(by decide)).extractLsb' 0 16)
        (eventSyncCore1Words[0]'(by decide)) =
        some ⟨⟨.ADDI .t0 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .t0⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c1Rst sh0 env 0 _ _ (by omega)
      rfl rfl rfl (him1 0 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 1 sh0 1 _ (by omega) (him1 1 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 1 c1Rst sh0 env 0 _ _ (by omega) rfl rfl rfl (him1 0 (by decide))
      hdec rfl]
    rw [ev_stepClean_addi_x0 1 c1Rst sh0 env .t0 1 4 (by decide) (by decide)]
    dsimp only [c1Rst, BioCoreState.reset, c1_1]; rfl
  obtain ⟨k1a0, _, _, q1_a0, hk1a0, _, _, _, hpair1a0⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1Post c1Rst sh0 envs1 readys1 (t1 + 1) hlive1 hRel1Post
      (fun t => (h1s0 (envs1 t)).2)
  dsimp only at hpair1a0; rw [(h1s0 _).1] at hpair1a0; rcases hpair1a0 with ⟨hrun1a0, hrel1a0⟩
  have h1s1 : ∀ env, stepCore 1 c1_1 sh0 env = (c1_2, sh0, .stepped) ∧
      StepPrecondStream 1 c1_1 sh0 env := fun env => by
    have hdec : bioDecode ((eventSyncCore1Words[1]'(by decide)).extractLsb' 0 16)
        (eventSyncCore1Words[1]'(by decide)) =
        some ⟨⟨.SLL .t0 .t0 .a1⟩, 4, .t0, .a1, true, true, some .t0⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c1_1 sh0 env 1 _ _ (by omega)
      rfl rfl rfl (him1 1 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 1 sh0 2 _ (by omega) (him1 2 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 1 c1_1 sh0 env 1 _ _ (by omega) rfl rfl rfl (him1 1 (by decide))
      hdec rfl]
    rw [ev_stepClean_sll_lt16 1 c1_1 sh0 env .t0 .t0 .a1 4
      (by decide) (by decide) (by decide) (by decide)]
    dsimp only [c1_1, c1_2, c1Rst, m, BioCoreState.reset, BioRegs.get, BioRegs.set]
    rw [he1, heMod]; rfl
  obtain ⟨k1a1, _, _, q1_a1, hk1a1, _, _, _, hpair1a1⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1_a0 c1_1 sh0 envs1 readys1 (t1 + 1 + k1a0) hlive1 hrel1a0
      (fun t => (h1s1 (envs1 t)).2)
  dsimp only at hpair1a1; rw [(h1s1 _).1] at hpair1a1; rcases hpair1a1 with ⟨hrun1a1, hrel1a1⟩
  have h1s2 : ∀ env, stepCore 1 c1_2 sh0 env = (c1_3, sh0, .stepped) ∧
      StepPrecondStream 1 c1_2 sh0 env := fun env => by
    have hdec : bioDecode ((eventSyncCore1Words[2]'(by decide)).extractLsb' 0 16)
        (eventSyncCore1Words[2]'(by decide)) =
        some ⟨⟨.ADDI .x27 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x27⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c1_2 sh0 env 2 _ _ (by omega)
      rfl rfl rfl (him1 2 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 1 sh0 3 _ (by omega) (him1 3 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 1 c1_2 sh0 env 2 _ _ (by omega) rfl rfl rfl (him1 2 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite 1 c1_2 sh0 env .x27 .t0 4 (by decide) rfl (by decide)]
    dsimp only [applyDeviceWrite, c1_2, c1_3, BioRegs.get, BioRegs.set]; rfl
  obtain ⟨k1a2, _, _, q1_1, hk1a2, _, _, _, hpair1a2⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1_a1 c1_2 sh0 envs1 readys1 (t1 + 1 + k1a0 + k1a1) hlive1
      hrel1a1 (fun t => (h1s2 (envs1 t)).2)
  dsimp only at hpair1a2; rw [(h1s2 _).1] at hpair1a2; rcases hpair1a2 with ⟨hrun1a2, hrel1_1⟩
  let K1a := k1a0 + k1a1 + k1a2
  have hRun1a : runPicoCoreStream 1
      (PicoRv32State.ofQ (qPicoRv32.stepFn q1_init.toQ rstInp.toQ).1) sh0 envs1 readys1 t1
      (1 + K1a) = (q1_1, sh0) := by
    have hK : 1 + K1a = 1 + (k1a0 + (k1a1 + k1a2)) := by omega
    rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost1]; dsimp only
    rw [runPicoCoreStream_add, hrun1a0]; dsimp only
    rw [runPicoCoreStream_add, hrun1a1]; dsimp only
    exact hrun1a2
  -- Phase 2: Core 1 blocks on `x30` before Core 0 runs
  have hBlk1 := qPicoRv32_eventSync_blocks_before_signal q1_1 c1_3 sh0 envs1 readys1
    (t1 + 1 + K1a) k₁ e hlive1 hrel1_1 him1 rfl rfl rfl rfl hclr
  obtain ⟨K1b, _, q1_2, hK1b, _, _, _, hRun1b, hrel1_2⟩ := hBlk1.2.2
  -- Phase 3: Core 0 pushes `v` to FIFO 0 and computes `1 <<< e`
  have hf0w : (sh0.fifos.get 0).writable = true := by unfold BioFifo.writable; rw [hf0]; decide
  let sh2 : BioSharedState :=
    { sh0 with fifos := sh0.fifos.set 0 { entries := [v], lastRead := (sh0.fifos.get 0).lastRead } }
  let c0_1 : BioCoreState := { c0Rst with pc := 4#32 }
  let c0_2 : BioCoreState := { c0_1 with pc := 8#32, regs := c0_1.regs.set .t0 1#32 }
  let c0_3 : BioCoreState := { c0_2 with pc := 12#32, regs := c0_2.regs.set .t0 m }
  have h0s0 : ∀ env, stepCore 0 c0Rst sh0 env = (c0_1, sh2, .stepped) ∧
      StepPrecondStream 0 c0Rst sh0 env := fun env => by
    have hdec : bioDecode ((eventSyncCore0Words[0]'(by decide)).extractLsb' 0 16)
        (eventSyncCore0Words[0]'(by decide)) =
        some ⟨⟨.ADDI .x16 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x16⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c0Rst sh0 env 0 _ _ (by omega)
      rfl rfl rfl (him0 0 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh0 1 _ (by omega) (him0 1 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 0 c0Rst sh0 env 0 _ _ (by omega) rfl rfl rfl (him0 0 (by decide))
      hdec rfl]
    have hcl : stepCoreCleanOp 0 c0Rst sh0 env (.ADDI .x16 .a0 (.int64 0)) 4 = _ :=
      stepCoreCleanOp_mv_pushFifo_ok 0 c0Rst sh0 env 0 .a0 4 (by decide) hf0w
    rw [hcl]
    dsimp only [c0Rst, c0_1, sh2, BioCoreState.reset, BioRegs.get, BioFifo.push]
    rw [hv, hf0w]; simp only [↓reduceIte, hf0]; rfl
  obtain ⟨k0a0, _, _, q0_a0, hk0a0, _, _, _, hpair0a0⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0Post c0Rst sh0 envs0 readys0 (t0 + 1) hlive0 hRel0Post
      (fun t => (h0s0 (envs0 t)).2)
  dsimp only at hpair0a0; rw [(h0s0 _).1] at hpair0a0; rcases hpair0a0 with ⟨hrun0a0, hrel0a0⟩
  have him0_2 : eventSyncCore0ImemLoaded (sh2.imems.get 0) := him0
  have h0s1 : ∀ env, stepCore 0 c0_1 sh2 env = (c0_2, sh2, .stepped) ∧
      StepPrecondStream 0 c0_1 sh2 env := fun env => by
    have hdec : bioDecode ((eventSyncCore0Words[1]'(by decide)).extractLsb' 0 16)
        (eventSyncCore0Words[1]'(by decide)) =
        some ⟨⟨.ADDI .t0 .x0 (.int64 1)⟩, 4, .x0, .x1, true, false, some .t0⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c0_1 sh2 env 1 _ _ (by omega)
      rfl rfl rfl (him0_2 1 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh2 2 _ (by omega) (him0_2 2 (by decide))
        (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 0 c0_1 sh2 env 1 _ _ (by omega) rfl rfl rfl
      (him0_2 1 (by decide)) hdec rfl]
    rw [ev_stepClean_addi_x0 0 c0_1 sh2 env .t0 1 4 (by decide) (by decide)]
    dsimp only [c0_1, c0_2]; rfl
  obtain ⟨k0a1, _, _, q0_a1, hk0a1, _, _, _, hpair0a1⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_a0 c0_1 sh2 envs0 readys0 (t0 + 1 + k0a0) hlive0 hrel0a0
      (fun t => (h0s1 (envs0 t)).2)
  dsimp only at hpair0a1; rw [(h0s1 _).1] at hpair0a1; rcases hpair0a1 with ⟨hrun0a1, hrel0a1⟩
  have h0s2 : ∀ env, stepCore 0 c0_2 sh2 env = (c0_3, sh2, .stepped) ∧
      StepPrecondStream 0 c0_2 sh2 env := fun env => by
    have hdec : bioDecode ((eventSyncCore0Words[2]'(by decide)).extractLsb' 0 16)
        (eventSyncCore0Words[2]'(by decide)) =
        some ⟨⟨.SLL .t0 .t0 .a1⟩, 4, .t0, .a1, true, true, some .t0⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c0_2 sh2 env 2 _ _ (by omega)
      rfl rfl rfl (him0_2 2 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 0 sh2 3 _ (by omega) (him0_2 3 (by decide))
        (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 0 c0_2 sh2 env 2 _ _ (by omega) rfl rfl rfl
      (him0_2 2 (by decide)) hdec rfl]
    rw [ev_stepClean_sll_lt16 0 c0_2 sh2 env .t0 .t0 .a1 4
      (by decide) (by decide) (by decide) (by decide)]
    dsimp only [c0_2, c0_1, c0_3, c0Rst, m, BioCoreState.reset, BioRegs.get, BioRegs.set]
    rw [he0, heMod]; rfl
  obtain ⟨k0a2, _, _, q0_1, hk0a2, _, _, _, hpair0a2⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_a1 c0_2 sh2 envs0 readys0 (t0 + 1 + k0a0 + k0a1) hlive0
      hrel0a1 (fun t => (h0s2 (envs0 t)).2)
  dsimp only at hpair0a2; rw [(h0s2 _).1] at hpair0a2; rcases hpair0a2 with ⟨hrun0a2, hrel0_1⟩
  let K0a := k0a0 + k0a1 + k0a2
  have hRun0a : runPicoCoreStream 0
      (PicoRv32State.ofQ (qPicoRv32.stepFn q0_init.toQ rstInp.toQ).1) sh0 envs0 readys0 t0
      (1 + K0a) = (q0_1, sh2) := by
    have hK : 1 + K0a = 1 + (k0a0 + (k0a1 + k0a2)) := by omega
    rw [hK, runPicoCoreStream_add, runPicoCoreStream_one, hPost0]; dsimp only
    rw [runPicoCoreStream_add, hrun0a0]; dsimp only
    rw [runPicoCoreStream_add, hrun0a1]; dsimp only
    exact hrun0a2
  -- Frame Core 1's `CoreBoundaryRel` across Core 0's FIFO 0 push via `coreBoundaryRel_frame_imem`
  have hrel1_2_sh2 : CoreBoundaryRel 1 q1_2 c1_3 sh2 :=
    coreBoundaryRel_frame_imem 1 q1_2 c1_3 sh0 sh2
      (ev_readWord32_eq_of_mem_eq 1 sh0 sh2 rfl rfl rfl) hrel1_2
  -- Phase 4: Core 1 STILL blocks on `x30` even after FIFO 0 holds `v`
  have hBlk2 := qPicoRv32_eventSync_blocks_before_signal q1_2 c1_3 sh2 envs1 readys1
    (t1 + 1 + K1a + K1b) k₂ e hlive1 hrel1_2_sh2 him1 rfl rfl rfl rfl hclr
  obtain ⟨K1c, _, q1_3, hK1c, _, _, _, hRun1c, hrel1_3⟩ := hBlk2.2.2
  -- Phase 5: Core 0 signals event bit `e` via `x28`
  let evSet : BitVec 24 := sh0.eventBits ||| m.extractLsb' 0 24
  let sh3 : BioSharedState := { sh2 with eventBits := evSet }
  let c0_4 : BioCoreState := { c0_3 with pc := 16#32 }
  have hnqr0_16_sh2 : NoQuantaRdAt 0 sh2 16#32 :=
    ev_noQuantaRdAt_of_mem_eq 0 sh0 sh2 16#32 rfl rfl rfl hnqr0_16
  have h0s3 : ∀ env, stepCore 0 c0_3 sh2 env = (c0_4, sh3, .stepped) ∧
      StepPrecondStream 0 c0_3 sh2 env := fun env => by
    have hdec : bioDecode ((eventSyncCore0Words[3]'(by decide)).extractLsb' 0 16)
        (eventSyncCore0Words[3]'(by decide)) =
        some ⟨⟨.ADDI .x28 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x28⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 0 c0_3 sh2 env 3 _ _ (by omega)
      rfl rfl rfl (him0_2 3 (by decide)) hdec rfl hnqr0_16_sh2
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 0 c0_3 sh2 env 3 _ _ (by omega) rfl rfl rfl
      (him0_2 3 (by decide)) hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite 0 c0_3 sh2 env .x28 .t0 4 (by decide) rfl (by decide)]
    dsimp only [applyDeviceWrite, c0_3, c0_4, sh2, sh3, evSet, BioRegs.get, BioRegs.set]; rfl
  obtain ⟨K0b, _, _, q0_2, hK0b, _, _, _, hpair0b⟩ :=
    qPicoRv32_refines_stepCore_stream 0 q0_1 c0_3 sh2 envs0 readys0 (t0 + 1 + K0a) hlive0 hrel0_1
      (fun t => (h0s3 (envs0 t)).2)
  dsimp only at hpair0b; rw [(h0s3 _).1] at hpair0b; rcases hpair0b with ⟨hRun0b, hrel0_2⟩
  -- Frame Core 1's `CoreBoundaryRel` across Core 0's `eventBits` signal
  have hrel1_3_sh3 : CoreBoundaryRel 1 q1_3 c1_3 sh3 :=
    coreBoundaryRel_frame_imem 1 q1_3 c1_3 sh2 sh3
      (ev_readWord32_eq_of_mem_eq 1 sh2 sh3 rfl rfl rfl) hrel1_3
  -- Phase 6: Core 1 wakes (`x30`), clears bit `e` (`x29`), pops `v` (`x16`)
  have ⟨haggNz, haggBit⟩ := ev_mask_and_agg_ne_zero sh2 e
  let c1_4 : BioCoreState :=
    { c1_3 with pc := 16#32, regs := c1_3.regs.set .a2 sh3.aggregatedEvents }
  let c1_5 : BioCoreState := { c1_4 with pc := 20#32 }
  let sh4 : BioSharedState := { sh2 with eventBits := sh0.eventBits }
  let c1_6 : BioCoreState := { c1_5 with pc := 24#32, regs := c1_5.regs.set .a0 v }
  let sh5 : BioSharedState :=
    { sh4 with fifos := sh4.fifos.set 0 { entries := [], lastRead := v } }
  have h1s3 : ∀ env, stepCore 1 c1_3 sh3 env = (c1_4, sh3, .stepped) ∧
      StepPrecondStream 1 c1_3 sh3 env := fun env =>
    let h := evSyncC1_step_pc12 c1_3 sh3 env e him1 rfl rfl rfl rfl
    ⟨h.2.1 haggNz, h.2.2⟩
  obtain ⟨k1d0, _, _, q1_d0, hk1d0, _, _, _, hpair1d0⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1_3 c1_3 sh3 envs1 readys1 (t1 + 1 + K1a + K1b + K1c)
      hlive1 hrel1_3_sh3 (fun t => (h1s3 (envs1 t)).2)
  dsimp only at hpair1d0; rw [(h1s3 _).1] at hpair1d0; rcases hpair1d0 with ⟨hrun1d0, hrel1d0⟩
  have h1s4 : ∀ env, stepCore 1 c1_4 sh3 env = (c1_5, sh4, .stepped) ∧
      StepPrecondStream 1 c1_4 sh3 env := fun env => by
    have hdec : bioDecode ((eventSyncCore1Words[4]'(by decide)).extractLsb' 0 16)
        (eventSyncCore1Words[4]'(by decide)) =
        some ⟨⟨.ADDI .x29 .t0 (.int64 0)⟩, 4, .t0, .x0, true, false, some .x29⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c1_4 sh3 env 4 _ _ (by omega)
      rfl rfl rfl (him1 4 (by decide)) hdec rfl
      (noQuantaRdAt_of_local_word 1 sh3 5 _ (by omega) (him1 5 (by decide)) (by decide) (by decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 1 c1_4 sh3 env 4 _ _ (by omega) rfl rfl rfl (him1 4 (by decide))
      hdec rfl]
    rw [stepCoreCleanOp_mv_deviceWrite 1 c1_4 sh3 env .x29 .t0 4 (by decide) rfl (by decide)]
    dsimp only [applyDeviceWrite, sh3, sh4, sh2, c1_4, c1_5, c1_3, c1_2, BioRegs.get, BioRegs.set,
      evSet]
    rw [ev_bits_set_clear_restore sh0.eventBits e hclr]; rfl
  obtain ⟨k1d1, _, _, q1_d1, hk1d1, _, _, _, hpair1d1⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1_d0 c1_4 sh3 envs1 readys1
      (t1 + 1 + K1a + K1b + K1c + k1d0) hlive1 hrel1d0 (fun t => (h1s4 (envs1 t)).2)
  dsimp only at hpair1d1; rw [(h1s4 _).1] at hpair1d1; rcases hpair1d1 with ⟨hrun1d1, hrel1d1⟩
  have hf0r : (sh4.fifos.get 0).readable = true := by
    unfold BioFifo.readable; simp only [sh4, sh2, Vec4.get_set_same]; rfl
  have hnqr1_24_sh4 : NoQuantaRdAt 1 sh4 24#32 :=
    ev_noQuantaRdAt_of_mem_eq 1 sh0 sh4 24#32 rfl rfl rfl hnqr1_24
  have h1s5 : ∀ env, stepCore 1 c1_5 sh4 env = (c1_6, sh5, .stepped) ∧
      StepPrecondStream 1 c1_5 sh4 env := fun env => by
    have hdec : bioDecode ((eventSyncCore1Words[5]'(by decide)).extractLsb' 0 16)
        (eventSyncCore1Words[5]'(by decide)) =
        some ⟨⟨.ADDI .a0 .x16 (.int64 0)⟩, 4, .x16, .x0, true, false, some .a0⟩ := rfl
    refine ⟨?_, stepPrecondStream_of_nonStoreNonBranch_local_word 1 c1_5 sh4 env 5 _ _ (by omega)
      rfl rfl rfl (him1 5 (by decide)) hdec rfl hnqr1_24_sh4
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)⟩
    rw [stepCore_eq_clean_of_word 1 c1_5 sh4 env 5 _ _ (by omega) rfl rfl rfl (him1 5 (by decide))
      hdec rfl]
    have hcl : stepCoreCleanOp 1 c1_5 sh4 env (.ADDI .a0 .x16 (.int64 0)) 4 = _ :=
      stepCoreCleanOp_mv_popFifo_ok 1 c1_5 sh4 env 0 .a0 4 (by decide) (by decide) hf0r
    rw [hcl]
    dsimp only [sh4, sh2, sh5, BioFifo.pop, c1_5, c1_6]
    rw [Vec4.get_set_same]; rfl
  obtain ⟨k1d2, _, _, q1_4, hk1d2, _, _, _, hpair1d2⟩ :=
    qPicoRv32_refines_stepCore_stream 1 q1_d1 c1_5 sh4 envs1 readys1
      (t1 + 1 + K1a + K1b + K1c + k1d0 + k1d1) hlive1 hrel1d1 (fun t => (h1s5 (envs1 t)).2)
  dsimp only at hpair1d2; rw [(h1s5 _).1] at hpair1d2; rcases hpair1d2 with ⟨hrun1d2, hrel1_4⟩
  let K1d := k1d0 + k1d1 + k1d2
  have hRun1d : runPicoCoreStream 1 q1_3 sh3 envs1 readys1 (t1 + 1 + K1a + K1b + K1c) K1d =
      (q1_4, sh5) := by
    have hK : K1d = k1d0 + (k1d1 + k1d2) := by omega
    rw [hK, runPicoCoreStream_add, hrun1d0]; dsimp only
    rw [runPicoCoreStream_add, hrun1d1]; dsimp only
    exact hrun1d2
  -- Frame Core 0's final `CoreBoundaryRel` against final `sh5`
  have hrel0_final : CoreBoundaryRel 0 q0_2 c0_4 sh5 :=
    coreBoundaryRel_frame_imem 0 q0_2 c0_4 sh3 sh5
      (ev_readWord32_eq_of_mem_eq 0 sh3 sh5 rfl rfl rfl) hrel0_2
  refine ⟨K1a, K1b, K0a, K1c, K0b, K1d, q0_1, q0_2, q1_1, q1_2, q1_3, q1_4, c0_4, c1_6, sh2, sh3,
    sh5, by omega, hK1b, by omega, hK1c, hK0b, by omega,
    hRun1a, hBlk1.2.1, hRun1b, hRun0a, hBlk2.2.1, hRun1c, hRun0b, hRun1d,
    hrel0_final, hrel1_4, rfl, rfl, rfl, rfl, haggBit, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change ((sh4.fifos.set 0 { entries := [], lastRead := v }).get 0).entries = []
    rw [Vec4.get_set_same]
  · change ((sh4.fifos.set 0 { entries := [], lastRead := v }).get 0).lastRead = v
    rw [Vec4.get_set_same]
  · change (sh4.fifos.set 0 _).get 1 = _
    rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]
    exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1) _
  · change (sh4.fifos.set 0 _).get 2 = _
    rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2)]
    exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2) _
  · change (sh4.fifos.set 0 _).get 3 = _
    rw [Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3)]
    exact Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3) _

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_eventSync_blocks_before_signal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_eventSync_blocks_before_signal

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qPicoRv32_exec_eventSyncProg_handshake'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPicoRv32_exec_eventSyncProg_handshake

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
