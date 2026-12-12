/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopBdmaProj
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiLeaf
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.StepProofs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Leaf Lemmas for Clocked From-Reset Silicon IRQ Trace (`TopIrqTraceLeaf`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopIrqTraceLeaf`)

Leaf O(N) transition lemmas supporting `TopIrqTrace.qBioBdma_irq_bug_from_reset` (Audit R108 P1):
1. `CoreNoEventWr` and `stepCoresAndGlue4Fn_disabled_quiet`: disabled / post-reset cores preserve
   `CoreNoEventWr` and never emit `event_set_valid` or `event_clr_valid`.
2. `CdcBankFlush`, `qCdcL2pBank_flush_succ`, `qCdcL2pBank_out_of_flush2`, and
   `qCdcL2pBank_default_keep`: 3-cycle zero-input flush of all 28 `cdc_level_to_pulse` channels.
3. `sharedAclkGlue_zero_map_step` and `sharedAclkGlue_dmareq_event_step`: exact clocked
   `DmaReqEventGlue → EventGlue` event-aggregator pipeline transitions.

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.StepProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

/-! ## 1. Core Event-Write Quietness Predicate & `CoresAndGlue4` Quiet Step -/

/-- State of core `j : Fin 4` inside `BioBdmaState`. -/
@[expose] def bioStateCore (st : BioBdmaState.qtype.interp) (j : Fin 4) :
    PicoRv32State.qtype.interp :=
  qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val

/-- Predicate: a `PicoRv32State` cannot assert `event_set_valid` (`x28`) or `event_clr_valid`
(`x29`) on the current cycle (either no writeback is latched, or `latched_rd ∉ {28, 29}`).
Satisfied by `QType.default PicoRv32State.qtype` and by every post-reset `qPicoRv32` state. -/
@[expose] def CoreNoEventWr (c : PicoRv32State.qtype.interp) : Prop :=
  (qget(c.core.exec.latched_store) = 0#1 ∧ qget(c.core.exec.latched_branch) = 0#1) ∨
  (qget(c.core.exec.latched_rd) ≠ 28#5 ∧ qget(c.core.exec.latched_rd) ≠ 29#5)

/-- `QType.default PicoRv32State.qtype` satisfies `CoreNoEventWr`. -/
theorem default_coreNoEventWr : CoreNoEventWr (QType.default PicoRv32State.qtype) :=
  Or.inl ⟨rfl, rfl⟩

/-- `QType.default BioBdmaState.qtype` has all four cores satisfying `CoreNoEventWr`. -/
theorem default_bioBdma_coreNoEventWr (j : Fin 4) :
    CoreNoEventWr (bioStateCore (QType.default BioBdmaState.qtype) j) := by
  rcases j with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact default_coreNoEventWr

private theorem qPicoRv32_noEventWr_out (c : PicoRv32State.qtype.interp)
    (inp : PicoRv32In.qtype.interp) (hQ : CoreNoEventWr c) :
    let res := qPicoRv32.stepFn c inp
    qget(res.2 .event_set_valid) = 0#1 ∧ qget(res.2 .event_clr_valid) = 0#1 ∧
    (qget(inp.resetn) = 0#1 → CoreNoEventWr res.1) := by
  have hStep := picoRv32Step_eq (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)
  have hRaw : qPicoRv32.stepFn c inp =
      (PicoRv32State.toQ (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).1,
       PicoRv32Out.toQ (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).2) := by
    have h1 : (PicoRv32State.ofQ c).toQ = c := PicoRv32State.toQ_ofQ c
    have h2 : (PicoRv32In.ofQ inp).toQ = inp := PicoRv32In.toQ_ofQ inp
    rw [← h1, ← h2]
    have hp := congrArg (fun p => (PicoRv32State.toQ p.1, PicoRv32Out.toQ p.2)) hStep
    dsimp only [picoRv32Step] at hp
    rw [PicoRv32State.toQ_ofQ, PicoRv32Out.toQ_ofQ] at hp
    exact hp
  dsimp only
  rw [hRaw]
  have hNoWr :
      (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).2.event_set_valid = 0#1 ∧
      (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).2.event_clr_valid = 0#1 := by
    dsimp only [picoRv32StepEval, picoRegsBioEvalStep, picoRegsBioEvalOut, wbCombEval]
    rcases hQ with ⟨hSt, hBr⟩ | ⟨h28, h29⟩
    · have hSt' : (PicoRv32State.ofQ c).core.exec.latched_store = 0#1 := hSt
      have hBr' : (PicoRv32State.ofQ c).core.exec.latched_branch = 0#1 := hBr
      rw [hSt', hBr']
      simp only [bv1_zero_ne_zero, Bool.false_or, Bool.and_false, BitVec.ofBool_false,
        Bool.false_and, show ((0 : BitVec 1) != 0#1) = false from rfl, and_self]; rfl
    · have hEx5 : ∀ y : BitVec 5, (0#1 ++ y : BitVec 6).extractLsb' 0 5 = y := by decide
      have hRd28 : (0#1 ++ (PicoRv32State.ofQ c).core.exec.latched_rd : BitVec 6) ≠ 28#6 := by
        intro heq; apply h28
        have h := congrArg (fun x : BitVec 6 => x.extractLsb' 0 5) heq
        rw [hEx5] at h; exact h
      have hRd29 : (0#1 ++ (PicoRv32State.ofQ c).core.exec.latched_rd : BitVec 6) ≠ 29#6 := by
        intro heq; apply h29
        have h := congrArg (fun x : BitVec 6 => x.extractLsb' 0 5) heq
        rw [hEx5] at h; exact h
      have hb28 : ((0#1 ++ (PicoRv32State.ofQ c).core.exec.latched_rd : BitVec 6) == 28#6) =
          false := beq_false_of_ne hRd28
      have hb29 : ((0#1 ++ (PicoRv32State.ofQ c).core.exec.latched_rd : BitVec 6) == 29#6) =
          false := beq_false_of_ne hRd29
      simp only [hb28, hb29, Bool.and_false, BitVec.ofBool_false, and_self]; rfl
  refine ⟨hNoWr.1, hNoWr.2, fun hRst0 => ?_⟩
  right
  have hRst' : (PicoRv32In.ofQ inp).resetn = 0#1 := hRst0
  have hRd2 : (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).1.core.exec.latched_rd =
      2#5 := by
    dsimp only [picoRv32StepEval, stepCpuFsmEval]
    rw [hRst']
    simp only [bv1_zero_ne_zero, Bool.not_false, ↓reduceIte]
  let nxtQ := PicoRv32State.toQ
    (picoRv32StepEval (PicoRv32State.ofQ c) (PicoRv32In.ofQ inp)).1
  have hRdQ : qget(nxtQ.core.exec.latched_rd) = 2#5 := hRd2
  change qget(nxtQ.core.exec.latched_rd) ≠ 28#5 ∧ qget(nxtQ.core.exec.latched_rd) ≠ 29#5
  rw [hRdQ]
  exact ⟨by decide, by decide⟩

private theorem coreAsyncRstFn_preserves_noEventWr (c : PicoRv32State.qtype.interp)
    (hQ : CoreNoEventWr c) : CoreNoEventWr (evalQFns coreAsyncRstFn c) := by
  let r := evalQFns coreAsyncRstFn c
  have h1 : qget(r.core.exec.latched_store) = qget(c.core.exec.latched_store) ∧
      qget(r.core.exec.latched_branch) = qget(c.core.exec.latched_branch) ∧
      qget(r.core.exec.latched_rd) = qget(c.core.exec.latched_rd) := by
    dsimp only [r]; rcases c with ⟨⟨_, _, _, ⟨⟩⟩, _, _, ⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩
  dsimp only [CoreNoEventWr] at hQ ⊢
  change (qget(r.core.exec.latched_store) = 0#1 ∧ qget(r.core.exec.latched_branch) = 0#1) ∨
    (qget(r.core.exec.latched_rd) ≠ 28#5 ∧ qget(r.core.exec.latched_rd) ≠ 29#5)
  rw [h1.1, h1.2.1, h1.2.2]; exact hQ

private theorem perCoreGlue_disabled_clk_en_zero (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp) (hE : pcEnSync st = 0#1) (hCm : qget(inp.cmatpg) = 0#1) :
    qget((qPerCoreGlue.stepFn st inp).2 .core_clk_en) = 0#1 := by
  have h := (perCoreGlue_disabled_host_access_and_core_halted
    (PerCoreGlueState.ofQ st) (PerCoreGlueIn.ofQ inp) hE).2.1 hCm
  rw [PerCoreGlueState.toQ_ofQ, PerCoreGlueIn.toQ_ofQ] at h
  exact h

private theorem perCoreGlue_disabled_en_zero (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp)
    (hMode : qget(inp.reset_n) = 0#1 ∨
      (pcEnSync st = 0#1 ∧ (qget(inp.ctl_action_sync) = 0#1 ∨ qget(inp.en) = 0#1))) :
    pcEnSync (qPerCoreGlue.stepFn st inp).1 = 0#1 := by
  have hOut : ∀ (s : PerCoreGlueState) (i : PerCoreGlueIn),
      pcEnSync (qPerCoreGlue.stepFn s.toQ i.toQ).1 =
        (if BitVec.ofBool (i.reset_n == 0#1) != 0#1 then 0#1
         else if i.ctl_action_sync != 0#1 then i.en else s.en_sync) := fun _ _ => rfl
  have h1 := hOut (PerCoreGlueState.ofQ st) (PerCoreGlueIn.ofQ inp)
  rw [PerCoreGlueState.toQ_ofQ, PerCoreGlueIn.toQ_ofQ] at h1
  rw [h1]
  rcases hMode with hRst0 | ⟨hE, hCtl | hEn0⟩
  · have hr : (PerCoreGlueIn.ofQ inp).reset_n = 0#1 := hRst0; rw [hr]; rfl
  · have he : (PerCoreGlueState.ofQ st).en_sync = 0#1 := hE
    have hc : (PerCoreGlueIn.ofQ inp).ctl_action_sync = 0#1 := hCtl
    rw [he, hc]; cases (PerCoreGlueIn.ofQ inp).reset_n == 0#1 <;> simp
  · have he : (PerCoreGlueState.ofQ st).en_sync = 0#1 := hE
    have hn : (PerCoreGlueIn.ofQ inp).en = 0#1 := hEn0
    rw [he, hn]
    cases (PerCoreGlueIn.ofQ inp).reset_n == 0#1 <;>
      cases ((PerCoreGlueIn.ofQ inp).ctl_action_sync != 0#1) <;> simp

private theorem coreSliceOfSteps_disabled_quiet (tkA tkAN ar rn cm : BitVec 1)
    (trm : BitVec 16) (rbq : BitVec 32)
    (cSt : PicoRv32State.qtype.interp) (pcSt : PerCoreGlueState.qtype.interp)
    (imSt : ImemRam.ImemRamState.qtype.interp)
    (cTup : (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (pcTup : (QType.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype).interp)
    (hQ : CoreNoEventWr cSt) (hCm : cm = 0#1)
    (hCOut : qget(cTup.2 .event_set_valid) = 0#1 ∧ qget(cTup.2 .event_clr_valid) = 0#1)
    (hCRst : ((BitVec.ofBool (ar == 0#1) &&& rn) ||| cm) = 0#1 → CoreNoEventWr cTup.1)
    (hMode : (rn = 0#1 ∧ tkA = 1#1 ∧ pcEnSync pcTup.1 = 0#1) ∨
      (pcEnSync pcSt = 0#1 ∧ qget(pcTup.2 .core_clk_en) = 0#1 ∧
       (tkA = 0#1 ∨ pcEnSync pcTup.1 = 0#1))) :
    let out := coreSliceOfSteps tkA tkAN ar rn cm trm rbq cSt pcSt imSt cTup pcTup
    CoreNoEventWr out.1 ∧ pcEnSync out.2.1 = 0#1 ∧
    qget(out.coreOut.event_set_valid) = 0#1 ∧ qget(out.coreOut.event_clr_valid) = 0#1 := by
  dsimp only [coreSliceOfSteps]
  refine ⟨?_, ?_, hCOut.1, hCOut.2⟩
  · rcases hMode with ⟨hR0, _, _⟩ | ⟨_, hClk0, _⟩
    · have hCRst0 : ((BitVec.ofBool (ar == 0#1) &&& rn) ||| cm) = 0#1 := by rw [hR0, hCm]; simp
      cases ((tkA &&& qget(pcTup.2 .core_clk_en)) != 0#1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hCRst0, beq_self_eq_true, BitVec.ofBool_true]
        exact coreAsyncRstFn_preserves_noEventWr _ hQ
      · simp only [↓reduceIte]; exact hCRst hCRst0
    · rw [hClk0, BitVec.and_zero]
      simp only [bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
      cases (BitVec.ofBool (((BitVec.ofBool (ar == 0#1) &&& rn) ||| cm) == 0#1) != 0#1)
      · exact hQ
      · exact coreAsyncRstFn_preserves_noEventWr _ hQ
  · rcases hMode with ⟨_, hTk1, hPc0⟩ | ⟨hEn0, _, hTk0 | hPc0⟩
    · rw [hTk1]; exact hPc0
    · rw [hTk0]; exact hEn0
    · cases (tkA != 0#1)
      · exact hEn0
      · exact hPc0

private theorem stepCoreSliceFn_disabled_quiet (sIn : CoreSliceIn.qtype.interp)
    (hQ : CoreNoEventWr qget(sIn.coreSt)) (hCm : qget(sIn.cmatpg) = 0#1)
    (hMode : (qget(sIn.reset_n) = 0#1 ∧ qget(sIn.tick_aclk) = 1#1) ∨
      (pcEnSync qget(sIn.pcGlueSt) = 0#1 ∧
       (qget(sIn.tick_aclk) = 0#1 ∨ qget(sIn.ctl_action_sync) = 0#1 ∨ qget(sIn.en) = 0#1))) :
    let out := evalQFns stepCoreSliceFn sIn
    CoreNoEventWr out.1 ∧ pcEnSync out.2.1 = 0#1 ∧
    qget(out.coreOut.event_set_valid) = 0#1 ∧ qget(out.coreOut.event_clr_valid) = 0#1 := by
  dsimp only
  rw [stepCoreSliceFn_eq_spec]
  dsimp only [coreSliceSpec, coreSliceSpecOf]
  have hCore := qPicoRv32_noEventWr_out qget(sIn.coreSt)
    ((BitVec.ofBool (qget(sIn.a_restart) == 0#1) &&& qget(sIn.reset_n)) ||| qget(sIn.cmatpg),
     (if qget(sIn.pcGlueSt.ext_addr) != 0#1 then
        qget(sIn.dma_ready) &&& BitVec.ofBool (qget(sIn.dma_owner) == qget(sIn.core_id))
      else qget(sIn.pcGlueSt.mem_valid_d) &&&
        (BitVec.ofBool (qget(sIn.pcGlueSt.dead_cycle) == 0#1) &&&
          qget(sIn.coreSt.core.mem.mem_valid))),
     (if qget(sIn.pcGlueSt.ext_addr) != 0#1 then qget(sIn.dma_rdata)
      else if qget(sIn.cmatpg) != 0#1 then qget(sIn.imemSt.undft_q) else qget(sIn.imem_rb_q)),
     qget(sIn.regfifo_rdata_0), qget(sIn.regfifo_rdata_1),
     qget(sIn.regfifo_rdata_2), qget(sIn.regfifo_rdata_3),
     qget(sIn.gpio_in_maybe_snapped), qget(sIn.aggregated_events),
     qget(sIn.core_id), qget(sIn.pcGlueSt.core_clk_count), ()) hQ
  dsimp only at hCore
  apply coreSliceOfSteps_disabled_quiet _ _ _ _ _ _ _ _ _ _ _ _ hQ hCm ⟨hCore.1, hCore.2.1⟩
    hCore.2.2
  rcases hMode with ⟨hR0, hT1⟩ | ⟨hEn0, hRest⟩
  · exact Or.inl ⟨hR0, hT1, perCoreGlue_disabled_en_zero _ _ (Or.inl hR0)⟩
  · refine Or.inr ⟨hEn0, perCoreGlue_disabled_clk_en_zero _ _ hEn0 hCm, ?_⟩
    rcases hRest with hT0 | hC0 | hE0
    · exact Or.inl hT0
    · exact Or.inr (perCoreGlue_disabled_en_zero _ _ (Or.inr ⟨hEn0, Or.inl hC0⟩))
    · exact Or.inr (perCoreGlue_disabled_en_zero _ _ (Or.inr ⟨hEn0, Or.inr hE0⟩))

/-- All 4 cores stay event-write-quiet and disabled across a reset or disabled cycle. -/
theorem stepCoresAndGlue4Fn_disabled_quiet (inp : CoresAndGlue4In.qtype.interp)
    (hQ : ∀ j : Fin 4,
      CoreNoEventWr (qget(inp.cores).getD (QType.default PicoRv32State.qtype) j.val))
    (hCm : qget(inp.cmatpg) = 0#1)
    (hMode : (qget(inp.reset_n) = 0#1 ∧ qget(inp.tick_aclk) = 1#1) ∨
      ((∀ j : Fin 4,
          pcEnSync (qget(inp.perCoreGlue).getD
            (QType.default PerCoreGlueState.qtype) j.val) = 0#1) ∧
       (qget(inp.tick_aclk) = 0#1 ∨ qget(inp.ctl_action_sync) = 0#1 ∨ qget(inp.en) = 0#4))) :
    let _out := evalQFns stepCoresAndGlue4Fn inp
    (∀ j : Fin 4,
      CoreNoEventWr (qget(_out.cores).getD (QType.default PicoRv32State.qtype) j.val)) ∧
    (∀ j : Fin 4,
      pcEnSync (qget(_out.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1) ∧
    qget(_out.event_set_valid) = 0#4 ∧ qget(_out.event_clr_valid) = 0#4 := by
  dsimp only
  rw [stepCoresAndGlue4Fn_eq_slices]
  have hEx0 : ∀ k : Fin 4, (0#4 : BitVec 4).extractLsb' k.val 1 = 0#1 := by decide
  have hS : ∀ k : Fin 4,
      let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn k.val (.var inp)).interp
      CoreNoEventWr sl.1 ∧ pcEnSync sl.2.1 = 0#1 ∧
      qget(sl.coreOut.event_set_valid) = 0#1 ∧ qget(sl.coreOut.event_clr_valid) = 0#1 := by
    intro k
    have hMod : (BitVec.ofNat 2 k.val).toNat = k.val := by simp
    let si := (mkCoreSliceIn k.val (.var inp)).interp
    have hK : qget(si.coreSt) =
        qget(inp.cores).getD (QType.default PicoRv32State.qtype) k.val := by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]
      change qget(inp.cores).getD _ (BitVec.ofNat 2 k.val).toNat = _; rw [hMod]
    have hP : pcEnSync qget(si.pcGlueSt) =
        pcEnSync (qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val) := by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]
      change pcEnSync (qget(inp.perCoreGlue).getD _ (BitVec.ofNat 2 k.val).toNat) = _; rw [hMod]
    have hCm' : qget(si.cmatpg) = 0#1 := by dsimp only [si]; rw [mkCoreSliceIn_eq_ni]; exact hCm
    have hRn' : qget(si.reset_n) = qget(inp.reset_n) := by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]; rfl
    have hTk' : qget(si.tick_aclk) = qget(inp.tick_aclk) := by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]; rfl
    have hCtl' : qget(si.ctl_action_sync) = qget(inp.ctl_action_sync) := by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]; rfl
    have hEnBit : qget(inp.en) = 0#4 → qget(si.en) = 0#1 := fun h0 => by
      dsimp only [si]; rw [mkCoreSliceIn_eq_ni]; change qget(inp.en).extractLsb' k.val 1 = 0#1
      rw [h0]; exact hEx0 k
    apply stepCoreSliceFn_disabled_quiet si (by rw [hK]; exact hQ k) hCm'
    rcases hMode with ⟨hR0, hT1⟩ | ⟨hEnAll, hRest⟩
    · exact Or.inl ⟨hRn'.trans hR0, hTk'.trans hT1⟩
    · refine Or.inr ⟨by rw [hP]; exact hEnAll k, ?_⟩
      rcases hRest with hT0 | hC0 | hE0
      · exact Or.inl (hTk'.trans hT0)
      · exact Or.inr (Or.inl (hCtl'.trans hC0))
      · exact Or.inr (Or.inr (hEnBit hE0))
  have s0 : let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var inp)).interp
      CoreNoEventWr sl.1 ∧ pcEnSync sl.2.1 = 0#1 ∧
      qget(sl.coreOut.event_set_valid) = 0#1 ∧ qget(sl.coreOut.event_clr_valid) = 0#1 := hS 0
  have s1 : let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var inp)).interp
      CoreNoEventWr sl.1 ∧ pcEnSync sl.2.1 = 0#1 ∧
      qget(sl.coreOut.event_set_valid) = 0#1 ∧ qget(sl.coreOut.event_clr_valid) = 0#1 := hS 1
  have s2 : let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var inp)).interp
      CoreNoEventWr sl.1 ∧ pcEnSync sl.2.1 = 0#1 ∧
      qget(sl.coreOut.event_set_valid) = 0#1 ∧ qget(sl.coreOut.event_clr_valid) = 0#1 := hS 2
  have s3 : let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var inp)).interp
      CoreNoEventWr sl.1 ∧ pcEnSync sl.2.1 = 0#1 ∧
      qget(sl.coreOut.event_set_valid) = 0#1 ∧ qget(sl.coreOut.event_clr_valid) = 0#1 := hS 3
  clear hS hQ hCm hMode hEx0
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var inp)).interp = sl0 at s0 ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var inp)).interp = sl1 at s1 ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var inp)).interp = sl2 at s2 ⊢
  generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var inp)).interp = sl3 at s3 ⊢
  dsimp only [cores4OfSlices]
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rcases j with ⟨n, hn⟩; match n, hn with
    | 0, _ => exact s0.1 | 1, _ => exact s1.1 | 2, _ => exact s2.1 | 3, _ => exact s3.1
  · rcases j with ⟨n, hn⟩; match n, hn with
    | 0, _ => exact s0.2.1 | 1, _ => exact s1.2.1 | 2, _ => exact s2.2.1 | 3, _ => exact s3.2.1
  · change qCat qget(sl3.coreOut.event_set_valid) (qCat qget(sl2.coreOut.event_set_valid)
      (qCat qget(sl1.coreOut.event_set_valid) qget(sl0.coreOut.event_set_valid))) = 0#4
    rw [s0.2.2.1, s1.2.2.1, s2.2.2.1, s3.2.2.1]; rfl
  · change qCat qget(sl3.coreOut.event_clr_valid) (qCat qget(sl2.coreOut.event_clr_valid)
      (qCat qget(sl1.coreOut.event_clr_valid) qget(sl0.coreOut.event_clr_valid))) = 0#4
    rw [s0.2.2.2, s1.2.2.2, s2.2.2.2, s3.2.2.2]; rfl

/-! ## 2. `cdc_level_to_pulse` Zero-Input Flush & Preservation -/

private theorem stepCdcL2p_zero_in (st : CdcL2pState.qtype.interp)
    (rst tkP tkA : BitVec 1) :
    let res := (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var st) (.var (rst, tkP, tkA, 0#1, ()))).interp
    res.1 =
      (if tkP != 0#1 then (0#1, ()) else st.1,
       if tkA != 0#1 then
         (qCat 0#1 (qCat (st.2.1.1.extractLsb' 2 1) (st.2.1.1.extractLsb' 1 1)), ())
       else st.2.1, ()) ∧
    (st = QType.default CdcL2pState.qtype →
      res.1 = QType.default CdcL2pState.qtype ∧ res.2 = (0#1, ())) := by
  have hEval : (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var st) (.var (rst, tkP, tkA, 0#1, ()))).interp =
      ((if tkP != 0#1 then (0#1, ()) else st.1,
        if tkA != 0#1 then
          (qCat (BitVec.ofBool (st.1.1 == 0#1) &&& 0#1)
            (qCat (st.2.1.1.extractLsb' 2 1) (st.2.1.1.extractLsb' 1 1)), ())
        else st.2.1, ()),
       (BitVec.ofBool (st.2.1.1.extractLsb' 0 1 == 0#1) &&& st.2.1.1.extractLsb' 1 1, ())) := by
    rcases st with ⟨⟨s0, ⟨⟩⟩, ⟨p0, ⟨⟩⟩, ⟨⟩⟩; rfl
  dsimp only
  rw [hEval, BitVec.and_zero]
  refine ⟨rfl, fun hDef => ?_⟩
  rw [hDef]
  refine ⟨?_, rfl⟩
  cases (tkP != 0#1) <;> cases (tkA != 0#1) <;> rfl

/-- Flush-stage predicate on one `cdc_level_to_pulse` instance. -/
@[expose] def CdcFlushStage (d : Nat) (st : CdcL2pState.qtype.interp) : Prop :=
  match d with
  | 0 => True
  | 1 => st.1 = (0#1, ()) ∧ st.2.1.1.extractLsb' 2 1 = 0#1
  | 2 => st.1 = (0#1, ()) ∧ st.2.1.1.extractLsb' 2 1 = 0#1 ∧ st.2.1.1.extractLsb' 1 1 = 0#1
  | _ + 3 => st = QType.default CdcL2pState.qtype

private theorem stepCdcL2p_flush_succ (d : Nat) (st : CdcL2pState.qtype.interp) (rst : BitVec 1)
    (hD : CdcFlushStage d st) :
    CdcFlushStage (d + 1)
      (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
        (.var st) (.var (rst, 1#1, 1#1, 0#1, ()))).interp.1 := by
  have h1 := (stepCdcL2p_zero_in st rst 1#1 1#1).1
  rw [h1]
  simp only [bv1_one_ne_zero, ↓reduceIte]
  match d with
  | 0 => exact ⟨rfl, by generalize st.2.1.1 = p; revert p; decide⟩
  | 1 =>
    rcases hD with ⟨_, h2⟩
    refine ⟨rfl, by generalize st.2.1.1 = p; revert p; decide, ?_⟩
    have hE : ∀ p : BitVec 3, p.extractLsb' 2 1 = 0#1 →
        (qCat 0#1 (qCat (p.extractLsb' 2 1) (p.extractLsb' 1 1))).extractLsb' 1 1 = 0#1 := by
      decide
    exact hE _ h2
  | 2 =>
    rcases hD with ⟨_, h2, h1b⟩
    have hE : ∀ p : BitVec 3, p.extractLsb' 2 1 = 0#1 → p.extractLsb' 1 1 = 0#1 →
        qCat 0#1 (qCat (p.extractLsb' 2 1) (p.extractLsb' 1 1)) = 0#3 := by decide
    change ((0#1, ()), (qCat 0#1 (qCat (st.2.1.1.extractLsb' 2 1) (st.2.1.1.extractLsb' 1 1)), ()),
      ()) = ((0#1, ()), (0#3, ()), ())
    rw [hE _ h2 h1b]
  | k + 3 =>
    have hDef : st = QType.default CdcL2pState.qtype := hD; rw [hDef]; rfl

/-- Flush-stage predicate on a 4-lane vector of `cdc_level_to_pulse` instances. -/
@[expose] def CdcVec4FlushStage (d : Nat) (v : (QType.array CdcL2pState.qtype 4).interp) : Prop :=
  ∀ k : Fin 4, CdcFlushStage d (v.getD (QType.default CdcL2pState.qtype) k.val)

private theorem stepCdcL2pVec4_flush_succ (d : Nat) (v : (QType.array CdcL2pState.qtype 4).interp)
    (rst : BitVec 1) (hD : CdcVec4FlushStage d v) :
    CdcVec4FlushStage (d + 1)
      (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
        (.var rst) (.var 1#1) (.var 1#1) (.var v) (.var 0#4)).interp.1 := by
  cases v with
  | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
    | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
      intro k
      have h0 := stepCdcL2p_flush_succ d a0 rst (hD 0)
      have h1 := stepCdcL2p_flush_succ d a1 rst (hD 1)
      have h2 := stepCdcL2p_flush_succ d a2 rst (hD 2)
      have h3 := stepCdcL2p_flush_succ d a3 rst (hD 3)
      rcases k with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3

private theorem stepCdcL2pVec4_default_keep (rst tkP tkA : BitVec 1) :
    let res := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tkP) (.var tkA)
      (.var (QType.default (.array CdcL2pState.qtype 4))) (.var 0#4)).interp
    res.1 = QType.default (.array CdcL2pState.qtype 4) ∧ res.2 = 0#4 := by
  have h1 := (stepCdcL2p_zero_in (QType.default CdcL2pState.qtype) rst tkP tkA).2 rfl
  dsimp only at h1 ⊢
  change (QVec.cons (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.1
          (QVec.cons (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.1
          (QVec.cons (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.1
          (QVec.cons (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.1
            .nil)))) = _ ∧
    qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.2.1
      (qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.2.1
        (qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.2.1
          (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var (QType.default CdcL2pState.qtype)) (.var (rst, tkP, tkA, 0#1, ()))).interp.2.1))
      = 0#4
  rw [h1.1, h1.2]; exact ⟨rfl, rfl⟩

/-- Flush-stage predicate across all 28 `cdc_level_to_pulse` channels in `CdcL2pBankState`. -/
@[expose] def CdcBankFlush (d : Nat) (st : CdcL2pBankState.qtype.interp) : Prop :=
  CdcFlushStage d qget(st.ctl_action_cdc) ∧ CdcVec4FlushStage d qget(st.push_cdc) ∧
  CdcVec4FlushStage d qget(st.pull_cdc) ∧ CdcFlushStage d qget(st.event_set_cdc) ∧
  CdcFlushStage d qget(st.event_clr_cdc) ∧ CdcFlushStage d qget(st.fifo_clr_cdc) ∧
  CdcVec4FlushStage d qget(st.event_set_alias_cdc) ∧
  CdcVec4FlushStage d qget(st.event_clr_alias_cdc) ∧
  CdcVec4FlushStage d qget(st.push_alias_cdc) ∧ CdcVec4FlushStage d qget(st.pull_alias_cdc)

theorem cdcBankFlush_zero (st : CdcL2pBankState.qtype.interp) : CdcBankFlush 0 st :=
  ⟨trivial, fun _ => trivial, fun _ => trivial, trivial, trivial, trivial,
   fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

theorem cdcBankFlush_three_eq_default (st : CdcL2pBankState.qtype.interp)
    (h : CdcBankFlush 3 st) : st = QType.default CdcL2pBankState.qtype := by
  have hV4 : ∀ v : (QType.array CdcL2pState.qtype 4).interp,
      CdcVec4FlushStage 3 v → v = QType.default (.array CdcL2pState.qtype 4) := by
    intro v hv
    cases v with
    | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
        have e0 : a0 = _ := hv 0; have e1 : a1 = _ := hv 1
        have e2 : a2 = _ := hv 2; have e3 : a3 = _ := hv 3
        rw [e0, e1, e2, e3]; rfl
  rcases st with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨⟩⟩
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have e0 : c0 = _ := h0; have e3 : c3 = _ := h3; have e4 : c4 = _ := h4; have e5 : c5 = _ := h5
  rw [e0, hV4 c1 h1, hV4 c2 h2, e3, e4, e5, hV4 c6 h6, hV4 c7 h7, hV4 c8 h8, hV4 c9 h9]; rfl

/-- Exact tuple decomposition of `qCdcL2pBank.stepFn` without unfolding individual channels. -/
private theorem qCdcL2pBank_stepFn_decomp (st : CdcL2pBankState.qtype.interp)
    (inp : CdcL2pBankIn.qtype.interp) :
    let rst := qget(inp.reset); let tp := qget(inp.tick_pclk); let ta := qget(inp.tick_aclk)
    let rCtl := (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.ctl_action_cdc)) (.var (rst, tp, ta, qget(inp.ctl_action), ()))).interp
    let rPsh := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.push_cdc)) (.var qget(inp.push))).interp
    let rPul := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.pull_cdc)) (.var qget(inp.pull))).interp
    let rEvS := (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.event_set_cdc))
      (.var (rst, tp, ta, qget(inp.pclk_event_set_valid), ()))).interp
    let rEvC := (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.event_clr_cdc))
      (.var (rst, tp, ta, qget(inp.pclk_event_clr_valid), ()))).interp
    let rFcl := (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.fifo_clr_cdc)) (.var (rst, tp, ta, qget(inp.do_fifo_clr), ()))).interp
    let rESA := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.event_set_alias_cdc))
      (.var qget(inp.pclk_event_set_valid_alias))).interp
    let rECA := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.event_clr_alias_cdc))
      (.var qget(inp.pclk_event_clr_valid_alias))).interp
    let rPsA := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.push_alias_cdc))
      (.var qget(inp.push_alias))).interp
    let rPlA := (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var tp) (.var ta) (.var qget(st.pull_alias_cdc))
      (.var qget(inp.pull_alias))).interp
    qCdcL2pBank.stepFn st inp =
      ((rCtl.1, rPsh.1, rPul.1, rEvS.1, rEvC.1, rFcl.1, rESA.1, rECA.1, rPsA.1, rPlA.1, ()),
       (rCtl.2.1, rPsh.2, rPul.2, rEvS.2.1, rEvC.2.1, rFcl.2.1,
        rESA.2, rECA.2, rPsA.2, rPlA.2, ())) := by
  dsimp only [QSeqModule.stepFn, qCdcL2pBank, mkSeq, cdcL2pBankStepFn, QFns.interp,
    stepCdcL2pBank, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt]
  rfl

/-- All 28 `cdc_level_to_pulse` channels emit zero event strobes once at flush stage 2. -/
theorem qCdcL2pBank_out_of_flush2 (stC : CdcL2pBankState.qtype.interp)
    (iC : CdcL2pBankIn.qtype.interp) (hF : CdcBankFlush 2 stC) :
    let _o := (qCdcL2pBank.stepFn stC iC).2
    qget(_o.host_event_set_valid) = 0#1 ∧ qget(_o.host_event_set_valid_alias) = 0#4 ∧
    qget(_o.host_event_clr_valid) = 0#1 ∧ qget(_o.host_event_clr_valid_alias) = 0#4 := by
  have hOne : ∀ (c : CdcL2pState.qtype.interp) (ic : CdcL2pIn.qtype.interp),
      CdcFlushStage 2 c →
      (stepCdcL2p (var := QType.interp) (fn := QType.interpFn) (.var c) (.var ic)).interp.2 =
        (0#1, ()) := by
    intro c ic ⟨_, _, h1b⟩
    rcases c with ⟨⟨_, ⟨⟩⟩, ⟨p, ⟨⟩⟩, ⟨⟩⟩; rcases ic with ⟨_, _, _, _, ⟨⟩⟩
    change (BitVec.ofBool (p.extractLsb' 0 1 == 0#1) &&& p.extractLsb' 1 1, ()) = (0#1, ())
    have hp : p.extractLsb' 1 1 = 0#1 := h1b; rw [hp, BitVec.and_zero]
  have hV4 : ∀ (v : (QType.array CdcL2pState.qtype 4).interp) (r tp ta : BitVec 1) (x : BitVec 4),
      CdcVec4FlushStage 2 v →
      (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
        (.var r) (.var tp) (.var ta) (.var v) (.var x)).interp.2 = 0#4 := by
    intro v r tp ta x hv
    cases v with
    | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
        have e0 := hOne a0 (r, tp, ta, x.extractLsb' 0 1, ()) (hv 0)
        have e1 := hOne a1 (r, tp, ta, x.extractLsb' 1 1, ()) (hv 1)
        have e2 := hOne a2 (r, tp, ta, x.extractLsb' 2 1, ()) (hv 2)
        have e3 := hOne a3 (r, tp, ta, x.extractLsb' 3 1, ()) (hv 3)
        dsimp only [stepCdcL2pVec4, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
          QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QVec.getD]
        change qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
            (.var a3) (.var (r, tp, ta, x.extractLsb' 3 1, ()))).interp.2.1
          (qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
              (.var a2) (.var (r, tp, ta, x.extractLsb' 2 1, ()))).interp.2.1
            (qCat (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
                (.var a1) (.var (r, tp, ta, x.extractLsb' 1 1, ()))).interp.2.1
              (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
                (.var a0) (.var (r, tp, ta, x.extractLsb' 0 1, ()))).interp.2.1)) = 0#4
        rw [congrArg Prod.fst e0, congrArg Prod.fst e1,
            congrArg Prod.fst e2, congrArg Prod.fst e3]; rfl
  dsimp only
  rw [qCdcL2pBank_stepFn_decomp]
  rcases hF with ⟨_, _, _, f3, f4, _, f6, f7, _, _⟩
  exact ⟨congrArg Prod.fst (hOne _ _ f3), hV4 _ _ _ _ _ f6,
    congrArg Prod.fst (hOne _ _ f4), hV4 _ _ _ _ _ f7⟩

/-- All 10 input strobe groups to `qCdcL2pBank` are zero. -/
@[expose] def CdcZeroInputs (inp : CdcL2pBankIn.qtype.interp) : Prop :=
  qget(inp.ctl_action) = 0#1 ∧ qget(inp.push) = 0#4 ∧ qget(inp.pull) = 0#4 ∧
  qget(inp.pclk_event_set_valid) = 0#1 ∧ qget(inp.pclk_event_clr_valid) = 0#1 ∧
  qget(inp.do_fifo_clr) = 0#1 ∧ qget(inp.pclk_event_set_valid_alias) = 0#4 ∧
  qget(inp.pclk_event_clr_valid_alias) = 0#4 ∧ qget(inp.push_alias) = 0#4 ∧
  qget(inp.pull_alias) = 0#4

theorem qCdcL2pBank_flush_succ (d : Nat) (st : CdcL2pBankState.qtype.interp)
    (inp : CdcL2pBankIn.qtype.interp) (hD : CdcBankFlush d st)
    (hTkP : qget(inp.tick_pclk) = 1#1) (hTkA : qget(inp.tick_aclk) = 1#1)
    (hZero : CdcZeroInputs inp) :
    CdcBankFlush (d + 1) (qCdcL2pBank.stepFn st inp).1 := by
  rw [qCdcL2pBank_stepFn_decomp]
  rcases hZero with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  rcases hD with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  rw [hTkP, hTkA, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  exact ⟨stepCdcL2p_flush_succ d _ _ f0, stepCdcL2pVec4_flush_succ d _ _ f1,
    stepCdcL2pVec4_flush_succ d _ _ f2, stepCdcL2p_flush_succ d _ _ f3,
    stepCdcL2p_flush_succ d _ _ f4, stepCdcL2p_flush_succ d _ _ f5,
    stepCdcL2pVec4_flush_succ d _ _ f6, stepCdcL2pVec4_flush_succ d _ _ f7,
    stepCdcL2pVec4_flush_succ d _ _ f8, stepCdcL2pVec4_flush_succ d _ _ f9⟩

theorem qCdcL2pBank_default_keep (inp : CdcL2pBankIn.qtype.interp)
    (hZero : CdcZeroInputs inp) :
    let res := qCdcL2pBank.stepFn (QType.default CdcL2pBankState.qtype) inp
    res.1 = QType.default CdcL2pBankState.qtype ∧ res.2 = QType.default CdcL2pBankOut.qtype := by
  let st0 := QType.default CdcL2pBankState.qtype
  have hF0 : qget(st0.ctl_action_cdc) = QType.default CdcL2pState.qtype := rfl
  have hF1 : qget(st0.push_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  have hF2 : qget(st0.pull_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  have hF3 : qget(st0.event_set_cdc) = QType.default CdcL2pState.qtype := rfl
  have hF4 : qget(st0.event_clr_cdc) = QType.default CdcL2pState.qtype := rfl
  have hF5 : qget(st0.fifo_clr_cdc) = QType.default CdcL2pState.qtype := rfl
  have hF6 : qget(st0.event_set_alias_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  have hF7 : qget(st0.event_clr_alias_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  have hF8 : qget(st0.push_alias_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  have hF9 : qget(st0.pull_alias_cdc) = QType.default (.array CdcL2pState.qtype 4) := rfl
  change let res := qCdcL2pBank.stepFn st0 inp
    res.1 = QType.default CdcL2pBankState.qtype ∧ res.2 = QType.default CdcL2pBankOut.qtype
  dsimp only
  rw [qCdcL2pBank_stepFn_decomp]
  rcases hZero with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9]
  have hS := (stepCdcL2p_zero_in (QType.default CdcL2pState.qtype)
    qget(inp.reset) qget(inp.tick_pclk) qget(inp.tick_aclk)).2 rfl
  have hV := stepCdcL2pVec4_default_keep qget(inp.reset) qget(inp.tick_pclk) qget(inp.tick_aclk)
  dsimp only at hS hV
  have hS1 : (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var (QType.default CdcL2pState.qtype))
      (.var (qget(inp.reset), qget(inp.tick_pclk), qget(inp.tick_aclk), 0#1, ()))).interp.1 =
      QType.default CdcL2pState.qtype := hS.1
  have hS2 : (stepCdcL2p (var := QType.interp) (fn := QType.interpFn)
      (.var (QType.default CdcL2pState.qtype))
      (.var (qget(inp.reset), qget(inp.tick_pclk), qget(inp.tick_aclk), 0#1, ()))).interp.2 =
      (0#1, ()) := hS.2
  have hV1 : (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var qget(inp.reset)) (.var qget(inp.tick_pclk)) (.var qget(inp.tick_aclk))
      (.var (QType.default (.array CdcL2pState.qtype 4))) (.var 0#4)).interp.1 =
      QType.default (.array CdcL2pState.qtype 4) := hV.1
  have hV2 : (stepCdcL2pVec4 (var := QType.interp) (fn := QType.interpFn)
      (.var qget(inp.reset)) (.var qget(inp.tick_pclk)) (.var qget(inp.tick_aclk))
      (.var (QType.default (.array CdcL2pState.qtype 4))) (.var 0#4)).interp.2 = 0#4 := hV.2
  rw [hS1, hS2, hV1, hV2]
  exact ⟨rfl, rfl⟩

/-! ## 3. `SharedAclkGlue` Event-Pipeline Step Lemmas (`DmaReqEventGlue → EventGlue`) -/

/-- Lower-word (`dmareq[31:0] &&& map5`) byte-OR reduction output of `DmaReqEventGlue`. -/
@[expose] def dmaReqM2Lo (dmareq : BitVec 192) (map5 : BitVec 32) : BitVec 24 :=
  let g0 := dmareq.extractLsb' 0 32 &&& map5
  (BitVec.ofBool (g0.extractLsb' 24 8 != 0#8) ++
   BitVec.ofBool (g0.extractLsb' 16 8 != 0#8) ++
   BitVec.ofBool (g0.extractLsb' 8 8 != 0#8) ++
   BitVec.ofBool (g0.extractLsb' 0 8 != 0#8)).zeroExtend 24

private theorem dmaReqEventGlue_step_lo_map (drSt : DmaReqEventState.qtype.interp)
    (d : BitVec 192) (vm : (QType.array (.bits 32) 6).interp)
    (e0 : vm.getD 0#32 0 = 0#32) (e1 : vm.getD 0#32 1 = 0#32)
    (e2 : vm.getD 0#32 2 = 0#32) (e3 : vm.getD 0#32 3 = 0#32)
    (e4 : vm.getD 0#32 4 = 0#32) :
    let r := qDmaReqEventGlue.stepFn drSt (d, vm, ())
    qget(r.1 .muxed_events_1) = dmaReqM2Lo d (vm.getD 0#32 5) ∧
    qget(r.1 .muxed_events_0) = qget(drSt.muxed_events_1) ∧
    qget(r.2 .dma_event_set) = qget(drSt.muxed_events_0) ∧
    qget(r.2 .dma_event_set_valid) = BitVec.ofBool (qget(drSt.muxed_events_0) != 0#24) := by
  dsimp only [QSeqModule.stepFn, qDmaReqEventGlue, mkSeq, dmaReqEventStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun r : (QType.pair DmaReqEventState.qtype DmaReqEventOut.qtype).interp =>
    qget(r.1 .muxed_events_1) = dmaReqM2Lo d (vm.getD 0#32 5) ∧
    qget(r.1 .muxed_events_0) = qget(drSt.muxed_events_1) ∧
    qget(r.2 .dma_event_set) = qget(drSt.muxed_events_0) ∧
    qget(r.2 .dma_event_set_valid) = BitVec.ofBool (qget(drSt.muxed_events_0) != 0#24))
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun g0 hG0 => qLet fun g1 hG1 => qLet fun g2 hG2 =>
    qLet fun g3 hG3 => qLet fun g4 hG4 => qLet fun g5 hG5 =>
    qSB fun _ => qLet fun m2 hM2 => qBind fun stN hStN => qBind fun outN hOutN => ?_
  apply hQ
  have eSt : st_ = drSt := hSt; clear hSt; subst st_
  have eInp : inp_ = (d, vm, ()) := hInp; clear hInp; subst inp_
  have hg1 : g1 = 0#32 := by
    rw [hG1]; change d.extractLsb' 32 32 &&& vm.getD 0#32 4 = 0#32; rw [e4]; exact BitVec.and_zero
  have hg2 : g2 = 0#32 := by
    rw [hG2]; change d.extractLsb' 64 32 &&& vm.getD 0#32 3 = 0#32; rw [e3]; exact BitVec.and_zero
  have hg3 : g3 = 0#32 := by
    rw [hG3]; change d.extractLsb' 96 32 &&& vm.getD 0#32 2 = 0#32; rw [e2]; exact BitVec.and_zero
  have hg4 : g4 = 0#32 := by
    rw [hG4]; change d.extractLsb' 128 32 &&& vm.getD 0#32 1 = 0#32
    rw [e1]; exact BitVec.and_zero
  have hg5 : g5 = 0#32 := by
    rw [hG5]; change d.extractLsb' 160 32 &&& vm.getD 0#32 0 = 0#32
    rw [e0]; exact BitVec.and_zero
  have hg0 : g0 = d.extractLsb' 0 32 &&& vm.getD 0#32 5 := hG0
  have hM2Eq : m2 = dmaReqM2Lo d (vm.getD 0#32 5) := by
    rw [hM2, hg5, hg4, hg3, hg2, hg1, hg0]
    dsimp only [QExpr.interp, QBinop.interp, QUnop.interp, dmaReqM2Lo]
    let b8 (x : BitVec 8) : BitVec 1 := BitVec.ofBool (BitVec.ofBool (x == 0#8) == 0#1)
    let r4 (w : BitVec 32) : BitVec 4 :=
      qCat (b8 (w.extractLsb' 24 8))
        (qCat (b8 (w.extractLsb' 16 8))
          (qCat (b8 (w.extractLsb' 8 8)) (b8 (w.extractLsb' 0 8))))
    have hR0 : r4 0#32 = 0#4 := by decide
    have hB8 : ∀ x : BitVec 8, b8 x = BitVec.ofBool (x != 0#8) := by
      intro x; dsimp only [b8]; simp only [bne]; cases (x == 0#8) <;> rfl
    have hCatZ : ∀ a b c d : BitVec 1,
        qCat (0#4 : BitVec 4) (qCat (0#4 : BitVec 4) (qCat (0#4 : BitVec 4)
          (qCat (0#4 : BitVec 4) (qCat (0#4 : BitVec 4) (qCat a (qCat b (qCat c d))))))) =
        (a ++ b ++ c ++ d).zeroExtend 24 := by decide
    generalize (d.extractLsb' 0 32 &&& vm.getD 0#32 5) = g
    change qCat (r4 0#32) (qCat (r4 0#32) (qCat (r4 0#32)
      (qCat (r4 0#32) (qCat (r4 0#32) (r4 g))))) = _
    rw [hR0]; dsimp only [r4]; rw [hB8, hB8, hB8, hB8]
    exact hCatZ _ _ _ _
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStN, hOutN]
  generalize DmaReqEventState.qtype.default = dS; rcases dS with ⟨_, _, ⟨⟩⟩
  generalize DmaReqEventOut.qtype.default = dO; rcases dO with ⟨_, _, _, ⟨⟩⟩
  refine ⟨hM2Eq, rfl, rfl, ?_⟩
  change BitVec.ofBool (BitVec.ofBool (qget(drSt.muxed_events_0) == 0#24) == 0#1) =
    BitVec.ofBool (qget(drSt.muxed_events_0) != 0#24)
  simp only [bne]; cases (qget(drSt.muxed_events_0) == 0#24) <;> rfl

/-- Single-cycle `SharedAclkGlue` event-pipeline transition relation. -/
@[expose] def SharedEvStepRel (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp)
    (res : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp) : Prop :=
  qget(res.1 .hostSync.host_fifo_event_eq_mask) = qget(inp.hostSyncIn.fifo_event_eq_mask) ∧
  qget(res.1 .hostSync.host_fifo_event_lt_mask) = qget(inp.hostSyncIn.fifo_event_lt_mask) ∧
  qget(res.1 .hostSync.host_fifo_event_gt_mask) = qget(inp.hostSyncIn.fifo_event_gt_mask) ∧
  qget(res.1 .dmaReq.muxed_events_1) =
    dmaReqM2Lo qget(inp.dmareq) (qget(inp.cr_evmap).getD 0#32 5) ∧
  qget(res.1 .dmaReq.muxed_events_0) = qget(st.dmaReq.muxed_events_1) ∧
  qget(res.1 .event.aggregated_events_hi) = 0#8 ∧
  qget(res.1 .event.host_event_set_valid_p) =
    BitVec.ofBool (qget(st.dmaReq.muxed_events_0) != 0#24) ∧
  qget(res.1 .event.host_event_set_p) =
    (if qget(st.dmaReq.muxed_events_0) != 0#24 then qget(st.dmaReq.muxed_events_0) else 0#24) ∧
  qget(res.1 .event.host_event_clr_valid_p) = 0#1 ∧
  qget(res.1 .event.event_aggregator.q) =
    (if qget(inp.reset_n) == 0#1 then 0#24
     else
       let setV := if qget(st.event.host_event_set_valid_p) != 0#1 then
           qget(st.event.host_event_set_p) else 0#24
       let clrV := if qget(st.event.host_event_clr_valid_p) != 0#1 then
           qget(st.event.host_event_clr_p) else 0#24
       (qget(st.event.event_aggregator.q) &&& ~~~(clrV &&& ~~~setV)) ||| (setV &&& ~~~clrV))

theorem sharedAclkGlue_zero_map_step (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp)
    (hV : qget(inp.cr_evmap) = QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32
      (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))))))
    (hD : qget(inp.dmareq) = 0#192) :
    let _n := (qSharedAclkGlue.stepFn st inp).1
    qget(_n.hostSync.host_fifo_event_eq_mask) = qget(inp.hostSyncIn.fifo_event_eq_mask) ∧
    qget(_n.hostSync.host_fifo_event_lt_mask) = qget(inp.hostSyncIn.fifo_event_lt_mask) ∧
    qget(_n.hostSync.host_fifo_event_gt_mask) = qget(inp.hostSyncIn.fifo_event_gt_mask) ∧
    qget(_n.dmaReq.muxed_events_1) = 0#24 ∧
    qget(_n.dmaReq.muxed_events_0) = qget(st.dmaReq.muxed_events_1) := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun r : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp =>
    qget(r.1 .hostSync.host_fifo_event_eq_mask) = qget(inp.hostSyncIn.fifo_event_eq_mask) ∧
    qget(r.1 .hostSync.host_fifo_event_lt_mask) = qget(inp.hostSyncIn.fifo_event_lt_mask) ∧
    qget(r.1 .hostSync.host_fifo_event_gt_mask) = qget(inp.hostSyncIn.fifo_event_gt_mask) ∧
    qget(r.1 .dmaReq.muxed_events_1) = 0#24 ∧
    qget(r.1 .dmaReq.muxed_events_0) = qget(st.dmaReq.muxed_events_1))
  intro Q hQ
  refine qFst fun st' h1 => qSnd fun i' h2 =>
    qLet fun hT h3 => qFst fun hN h4 => qSL fun _ =>
    qBind fun dI h5 => qLet fun dT h6 => qFst fun dN h7 => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qBind fun sN h8 => qSB fun _ => ?_
  apply hQ
  have e1 : st' = st := h1; clear h1; subst st'
  have e2 : i' = inp := h2; clear h2; subst i'
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [h8]
  generalize SharedAclkGlueState.qtype.default = d0
  rcases d0 with ⟨_, _, _, _, _, _, ⟨⟩⟩
  have hDR : qget(dN.muxed_events_1) = 0#24 ∧
      qget(dN.muxed_events_0) = qget(st.dmaReq.muxed_events_1) := by
    have hDi : dI = (qget(inp.dmareq), qget(inp.cr_evmap), ()) := by
      rw [h5]; dsimp only [QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt]; rfl
    have hLo := dmaReqEventGlue_step_lo_map qget(st.dmaReq) qget(inp.dmareq) qget(inp.cr_evmap)
      (by rw [hV]; rfl) (by rw [hV]; rfl) (by rw [hV]; rfl) (by rw [hV]; rfl) (by rw [hV]; rfl)
    have hD0 : dmaReqM2Lo qget(inp.dmareq) (qget(inp.cr_evmap).getD 0#32 5) = 0#24 := by
      rw [hD, hV]; decide
    have hEq : dN = (qDmaReqEventGlue.stepFn qget(st.dmaReq)
        (qget(inp.dmareq), qget(inp.cr_evmap), ())).1 := by
      rw [h7, h6, hDi]; rfl
    rw [hEq, hLo.1, hLo.2.1, hD0]; exact ⟨rfl, rfl⟩
  exact ⟨by rw [h4, h3]; rfl, by rw [h4, h3]; rfl, by rw [h4, h3]; rfl, hDR.1, hDR.2⟩

theorem sharedAclkGlue_dmareq_event_step (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp)
    (hMapHi : qget(inp.cr_evmap).getD 0#32 0 = 0#32 ∧ qget(inp.cr_evmap).getD 0#32 1 = 0#32 ∧
      qget(inp.cr_evmap).getD 0#32 2 = 0#32 ∧ qget(inp.cr_evmap).getD 0#32 3 = 0#32 ∧
      qget(inp.cr_evmap).getD 0#32 4 = 0#32)
    (hHostEv0 : qget(inp.host_event_set_valid) = 0#1 ∧ qget(inp.host_event_set_valid_alias) = 0#4 ∧
      qget(inp.host_event_clr_valid) = 0#1 ∧ qget(inp.host_event_clr_valid_alias) = 0#4)
    (hCoreEv0 : qget(inp.event_set_valid) = 0#4 ∧ qget(inp.event_clr_valid) = 0#4)
    (hFifoMask0 : qget(st.hostSync.host_fifo_event_eq_mask) = 0#8 ∧
      qget(st.hostSync.host_fifo_event_lt_mask) = 0#8 ∧
      qget(st.hostSync.host_fifo_event_gt_mask) = 0#8) :
    SharedEvStepRel st inp (qSharedAclkGlue.stepFn st inp) := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (SharedEvStepRel st inp)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun hsTup hHsTup => qFst fun hostN hHostN => qSnd fun hs hHs =>
    qBind fun drIn hDrIn => qLet fun drTup hDrTup =>
    qFst fun drN hDrN => qSnd fun drO hDrO =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSL fun _ =>
    qBind fun evIn hEvIn => qLet fun evTup hEvTup => qFst fun evN hEvN => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qBind fun stN hStN => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  dsimp only [SharedEvStepRel, QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hStN]
  generalize SharedAclkGlueState.qtype.default = dSh
  rcases dSh with ⟨_, _, _, _, _, _, ⟨⟩⟩
  have hDrCalc :
      qget(drN.muxed_events_1) = dmaReqM2Lo qget(inp.dmareq) (qget(inp.cr_evmap).getD 0#32 5) ∧
      qget(drN.muxed_events_0) = qget(st.dmaReq.muxed_events_1) ∧
      qget(drO.dma_event_set) = qget(st.dmaReq.muxed_events_0) ∧
      qget(drO.dma_event_set_valid) = BitVec.ofBool (qget(st.dmaReq.muxed_events_0) != 0#24) := by
    have hDi : drIn = (qget(inp.dmareq), qget(inp.cr_evmap), ()) := by
      rw [hDrIn]; dsimp only [QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt]; rfl
    have hDN : drN = (qDmaReqEventGlue.stepFn qget(st.dmaReq)
        (qget(inp.dmareq), qget(inp.cr_evmap), ())).1 := by rw [hDrN, hDrTup, hDi]; rfl
    have hDO : drO = (qDmaReqEventGlue.stepFn qget(st.dmaReq)
        (qget(inp.dmareq), qget(inp.cr_evmap), ())).2 := by rw [hDrO, hDrTup, hDi]; rfl
    rw [hDN, hDO]
    rcases hMapHi with ⟨m0, m1, m2, m3, m4⟩
    exact dmaReqEventGlue_step_lo_map qget(st.dmaReq) qget(inp.dmareq) qget(inp.cr_evmap)
      m0 m1 m2 m3 m4
  have hEvCalc :
      qget(evN.aggregated_events_hi) = 0#8 ∧
      qget(evN.host_event_set_valid_p) = BitVec.ofBool (qget(st.dmaReq.muxed_events_0) != 0#24) ∧
      qget(evN.host_event_set_p) =
        (if qget(st.dmaReq.muxed_events_0) != 0#24 then qget(st.dmaReq.muxed_events_0) else 0#24) ∧
      qget(evN.host_event_clr_valid_p) = 0#1 ∧
      qget(evN.event_aggregator.q) =
        (if qget(inp.reset_n) == 0#1 then 0#24
         else
           let setV := if qget(st.event.host_event_set_valid_p) != 0#1 then
               qget(st.event.host_event_set_p) else 0#24
           let clrV := if qget(st.event.host_event_clr_valid_p) != 0#1 then
               qget(st.event.host_event_clr_p) else 0#24
           (qget(st.event.event_aggregator.q) &&& ~~~(clrV &&& ~~~setV)) |||
             (setV &&& ~~~clrV)) := by
    have hHsM : qget(hs.host_fifo_event_eq_mask) = 0#8 ∧
        qget(hs.host_fifo_event_lt_mask) = 0#8 ∧ qget(hs.host_fifo_event_gt_mask) = 0#8 := by
      rw [hHs, hHsTup]; exact hFifoMask0
    have hEvGen : ∀ (evSt : EventGlueState) (ei : EventGlueIn),
        ei.host_fifo_event_eq_mask = 0#8 → ei.host_fifo_event_lt_mask = 0#8 →
        ei.host_fifo_event_gt_mask = 0#8 →
        ei.host_event_set_valid = 0#1 → ei.host_event_set_valid_alias = 0#4 →
        ei.host_event_clr_valid = 0#1 → ei.host_event_clr_valid_alias = 0#4 →
        ei.event_set_valid = 0#4 → ei.event_clr_valid = 0#4 →
        let n := EventGlueState.ofQ (qEventGlue.stepFn evSt.toQ ei.toQ).1
        n.aggregated_events_hi = 0#8 ∧
        n.host_event_set_valid_p = ei.dma_event_set_valid ∧
        n.host_event_set_p =
          (if ei.dma_event_set_valid != 0#1 then ei.dma_event_set else 0#24) ∧
        n.host_event_clr_valid_p = 0#1 ∧
        n.event_aggregator.q =
          (if ei.reset_n == 0#1 then 0#24
           else
             let setV := if evSt.host_event_set_valid_p != 0#1 then
                 evSt.host_event_set_p else 0#24
             let clrV := if evSt.host_event_clr_valid_p != 0#1 then
                 evSt.host_event_clr_p else 0#24
             (evSt.event_aggregator.q &&& ~~~(clrV &&& ~~~setV)) |||
               (setV &&& ~~~clrV)) := by
      intro evSt ei feq flt fgt hsv hsva hcv hcva csv ccv
      match hRL : ei.regfifo_level, hFL : ei.host_fifo_event_level,
            hSA : ei.host_event_set_alias, hCA : ei.host_event_clr_alias,
            hES : ei.event_set, hEC : ei.event_clr with
      | .cons l0 (.cons l1 (.cons l2 (.cons l3 .nil))),
        .cons f0 (.cons f1 (.cons f2 (.cons f3 (.cons f4 (.cons f5 (.cons f6 (.cons f7 .nil))))))),
        .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))),
        .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil))),
        .cons es0 (.cons es1 (.cons es2 (.cons es3 .nil))),
        .cons ec0 (.cons ec1 (.cons ec2 (.cons ec3 .nil))) =>
      have hHi := eventGlue_fifo_level_bits evSt ei l0 l1 l2 l3 f0 f1 f2 f3 f4 f5 f6 f7 hRL hFL
      have hRet := eventGlue_host_retime evSt ei sa0 sa1 sa2 sa3 ca0 ca1 ca2 ca3 hSA hCA
      dsimp only at hHi hRet ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
        rw [feq, flt, fgt] at hHi
        match idx, hidx with
        | 0, _ => exact hHi.1
        | 1, _ => exact hHi.2.1
        | 2, _ => exact hHi.2.2.1
        | 3, _ => exact hHi.2.2.2.1
        | 4, _ => exact hHi.2.2.2.2.1
        | 5, _ => exact hHi.2.2.2.2.2.1
        | 6, _ => exact hHi.2.2.2.2.2.2.1
        | 7, _ => exact hHi.2.2.2.2.2.2.2
      · rw [hRet.1, hsv, hsva]
        generalize ei.dma_event_set_valid = b; revert b; decide
      · rw [hRet.2.1, hsv, hsva]
        simp only [BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
        have hB : ei.dma_event_set_valid.getLsbD 0 = (ei.dma_event_set_valid != 0#1) := by
          generalize ei.dma_event_set_valid = b; revert b; decide
        rw [hB]
      · rw [hRet.2.2.1, hcv, hcva]; rfl
      · rcases bv1_cases ei.reset_n with hr0 | hr1
        · rw [hr0]; exact eventGlue_reset_lo evSt ei hr0
        · have hScc := eventGlue_priority_and_scc_step evSt ei hr1 es0 es1 es2 es3
            ec0 ec1 ec2 ec3 hES hEC
          dsimp only [eventDemux5Spec] at hScc
          rw [hr1, hScc, csv, ccv]
          simp only [show (1#1 == 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            BitVec.getLsbD_zero]
          have hB1 : ∀ b : BitVec 1, b.getLsbD 0 = (b != 0#1) := by decide
          rw [hB1 evSt.host_event_set_valid_p, hB1 evSt.host_event_clr_valid_p]
          generalize (if evSt.host_event_set_valid_p != 0#1 then
            evSt.host_event_set_p else 0#24) = sv
          generalize (if evSt.host_event_clr_valid_p != 0#1 then
            evSt.host_event_clr_p else 0#24) = cv
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
            BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
          cases evSt.event_aggregator.q.getLsbD i <;> cases sv.getLsbD i <;>
            cases cv.getLsbD i <;> rfl
    have hE := hEvGen (EventGlueState.ofQ qget(st.event)) (EventGlueIn.ofQ evIn)
      (by change qget(evIn.host_fifo_event_eq_mask) = 0#8; rw [hEvIn]; exact hHsM.1)
      (by change qget(evIn.host_fifo_event_lt_mask) = 0#8; rw [hEvIn]; exact hHsM.2.1)
      (by change qget(evIn.host_fifo_event_gt_mask) = 0#8; rw [hEvIn]; exact hHsM.2.2)
      (by change qget(evIn.host_event_set_valid) = 0#1; rw [hEvIn]; exact hHostEv0.1)
      (by change qget(evIn.host_event_set_valid_alias) = 0#4; rw [hEvIn]; exact hHostEv0.2.1)
      (by change qget(evIn.host_event_clr_valid) = 0#1; rw [hEvIn]; exact hHostEv0.2.2.1)
      (by change qget(evIn.host_event_clr_valid_alias) = 0#4; rw [hEvIn]; exact hHostEv0.2.2.2)
      (by change qget(evIn.event_set_valid) = 0#4; rw [hEvIn]; exact hCoreEv0.1)
      (by change qget(evIn.event_clr_valid) = 0#4; rw [hEvIn]; exact hCoreEv0.2)
    rw [EventGlueState.toQ_ofQ, EventGlueIn.toQ_ofQ] at hE
    rw [hEvN, hEvTup]
    have hd1 : (EventGlueIn.ofQ evIn).dma_event_set = qget(st.dmaReq.muxed_events_0) := by
      change qget(evIn.dma_event_set) = _; rw [hEvIn]; exact hDrCalc.2.2.1
    have hd2 : (EventGlueIn.ofQ evIn).dma_event_set_valid =
        BitVec.ofBool (qget(st.dmaReq.muxed_events_0) != 0#24) := by
      change qget(evIn.dma_event_set_valid) = _; rw [hEvIn]; exact hDrCalc.2.2.2
    have hrn : (EventGlueIn.ofQ evIn).reset_n = qget(inp.reset_n) := by
      change qget(evIn.reset_n) = _; rw [hEvIn]; rfl
    rw [hd1, hd2, hrn] at hE
    have hBne : (BitVec.ofBool (qget(st.dmaReq.muxed_events_0) != 0#24) != 0#1) =
        (qget(st.dmaReq.muxed_events_0) != 0#24) := by
      cases (qget(st.dmaReq.muxed_events_0) != 0#24) <;> rfl
    rw [hBne] at hE; exact hE
  refine ⟨by rw [hHostN, hHsTup]; rfl, by rw [hHostN, hHsTup]; rfl,
    by rw [hHostN, hHsTup]; rfl, hDrCalc.1, hDrCalc.2.1, hEvCalc.1, hEvCalc.2.1,
    hEvCalc.2.2.1, hEvCalc.2.2.2.1, hEvCalc.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
