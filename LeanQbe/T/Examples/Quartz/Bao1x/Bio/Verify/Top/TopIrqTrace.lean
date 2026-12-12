/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopIrqTraceLeaf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Genuine Clocked From-Reset Silicon IRQ Bug Trace on `11,849`-FF `qBioBdma`
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopIrqTrace`)

Closes Audit R108 **P1** by proving the silicon `bio_bdma.sv:1067` `irq_agg_q[0]` edge-suppression
bug witness through **purely clocked `qBioBdma.stateAt` / `qBioBdma.outAt` transitions from
hardware reset (`reset_n = 0#1`)**, with **zero state splicing (`qupd`)** of `event_aggregator` or
any other internal flip-flop:

- **Cycles `0..3` (`reset_n = 0#1, tick_aclk = 1#1, tick_pclk = 1#1`):** active-low hardware reset
  flushing `sfrBank`, all 28 `cdc_level_to_pulse` channels, `perCoreGlue[0..3].en_sync`,
  `hostSync` FIFO event masks, `dmaReq` pipeline, and `event_aggregator`.
- **Cycles `4..7` (`tick_pclk = 1#1, tick_aclk = 0#1`):** 4 host APB writes configuring
  `irqmask0 = 0x1`, `irqmask1 = 0x2`, `irq_edge = 0b0010`, and `dmareq_map[5] = 0x0000_0101`.
- **Cycles `8..11` (`aclk`) + `12` (`pclk`):**
  - `irqBugTraceA` asserts external pin `dmareq = 0x1#192` → clocked `event_aggregator` reaches
    `0x1#24` (`aggEvents = 0x1#32`) and cycle `12` latches `irq_agg_q = 1#1`.
  - `irqBugTraceB` holds `dmareq = 0x0#192` → `aggEvents = 0x0#32`, `irq_agg_q = 0#1`.
- **Cycles `13..16` (`aclk`) + `17` (`pclk`):** BOTH traces assert external pin `dmareq = 0x101#192`
  → clocked `event_aggregator` reaches `0x3#24` (`aggEvents = 0x3#32`, ch1 rising `0 → 1`), and
  cycle `17` computes `irq[1] = false` (Trace A, suppressed by `~irq_agg_q[0]`) vs `irq[1] = true`
  (Trace B), observed on top-level `bioOutIrq (qBioBdma.outAt s0 _ 18)`.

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

/-! ## 1. Clean `SharedAclkGlue` Field Projections & Top-Level `qBioBdma` Step Projection -/

private abbrev bioSfr (st : BioBdmaState.qtype.interp) : BioSfrBankState.qtype.interp :=
  qget(st.sfrBank)

private abbrev bioSh (st : BioBdmaState.qtype.interp) : SharedAclkGlueState.qtype.interp :=
  qget(st.sharedAclkGlue)

private abbrev bioPclk (st : BioBdmaState.qtype.interp) : PclkGlueState.qtype.interp :=
  qget(st.pclkGlue)

private abbrev bioCdc (st : BioBdmaState.qtype.interp) : CdcL2pBankState.qtype.interp :=
  qget(st.cdcL2pBank)

private abbrev shEqMask (sh : SharedAclkGlueState.qtype.interp) : BitVec 8 :=
  qget(sh.hostSync.host_fifo_event_eq_mask)
private abbrev shLtMask (sh : SharedAclkGlueState.qtype.interp) : BitVec 8 :=
  qget(sh.hostSync.host_fifo_event_lt_mask)
private abbrev shGtMask (sh : SharedAclkGlueState.qtype.interp) : BitVec 8 :=
  qget(sh.hostSync.host_fifo_event_gt_mask)
private abbrev shMx1 (sh : SharedAclkGlueState.qtype.interp) : BitVec 24 :=
  qget(sh.dmaReq.muxed_events_1)
private abbrev shMx0 (sh : SharedAclkGlueState.qtype.interp) : BitVec 24 :=
  qget(sh.dmaReq.muxed_events_0)
private abbrev shEvHi (sh : SharedAclkGlueState.qtype.interp) : BitVec 8 :=
  qget(sh.event.aggregated_events_hi)
private abbrev shSetV (sh : SharedAclkGlueState.qtype.interp) : BitVec 1 :=
  qget(sh.event.host_event_set_valid_p)
private abbrev shSetP (sh : SharedAclkGlueState.qtype.interp) : BitVec 24 :=
  qget(sh.event.host_event_set_p)
private abbrev shClrV (sh : SharedAclkGlueState.qtype.interp) : BitVec 1 :=
  qget(sh.event.host_event_clr_valid_p)
private abbrev shAgg (sh : SharedAclkGlueState.qtype.interp) : BitVec 24 :=
  qget(sh.event.event_aggregator.q)

private def aliasBit4 (v : (QType.array AliasSfrOut.qtype 4).interp)
    (f : AliasSfrOut → BitVec 1) : BitVec 4 :=
  qCat (f (AliasSfrOut.ofQ (v.getD (QType.default AliasSfrOut.qtype) 3)))
    (qCat (f (AliasSfrOut.ofQ (v.getD (QType.default AliasSfrOut.qtype) 2)))
      (qCat (f (AliasSfrOut.ofQ (v.getD (QType.default AliasSfrOut.qtype) 1)))
        (f (AliasSfrOut.ofQ (v.getD (QType.default AliasSfrOut.qtype) 0)))))

private def IrqEventStepRel (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp)
    (res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp) : Prop :=
  let tkA := qget(inp.ticks.tick_aclk)
  let tkP := qget(inp.ticks.tick_pclk)
  let rstN := qget(inp.func.reset_n)
  ∃ (sfrIn : BioSfrBankIn.qtype.interp) (cdcIn : CdcL2pBankIn.qtype.interp)
    (coresIn : CoresAndGlue4In.qtype.interp) (shIn : SharedAclkGlueIn.qtype.interp),
    let sfrTup := qBioSfrBank.stepFn (bioSfr st) sfrIn
    let sm := MainSfrOut.ofQ sfrTup.2.1
    let sp := sfrTup.2.2.1
    let cdcTup := qCdcL2pBank.stepFn (bioCdc st) cdcIn
    let _coresOut := evalQFns stepCoresAndGlue4Fn coresIn
    let shTup := qSharedAclkGlue.stepFn (bioSh st) shIn
    qget(sfrIn.resetn) = rstN ∧
    ApbSlaveIn.ofQ qget(sfrIn.apbs) = ApbSlaveIn.ofQ qget(inp.func.apbs) ∧
    (∀ k : Fin 4, (BioSfrBankIn.ofQ sfrIn).apbsFifo.getD apbIdleRec k.val = apbIdleRec) ∧
    bioSfr res.1 =
      (if rstN == 0#1 then QType.default BioSfrBankState.qtype
       else if tkP != 0#1 then sfrTup.1 else bioSfr st) ∧
    qget(cdcIn.tick_pclk) = tkP ∧ qget(cdcIn.tick_aclk) = tkA ∧
    qget(cdcIn.ctl_action) = sm.ctlAction ∧ qget(cdcIn.push) = sm.push ∧
    qget(cdcIn.pull) = sm.pull ∧ qget(cdcIn.pclk_event_set_valid) = sm.pclkEventSetValid ∧
    qget(cdcIn.pclk_event_clr_valid) = sm.pclkEventClrValid ∧
    qget(cdcIn.do_fifo_clr) = sm.doFifoClr ∧
    qget(cdcIn.pclk_event_set_valid_alias) = aliasBit4 sp AliasSfrOut.pclkEventSetValidAlias ∧
    qget(cdcIn.pclk_event_clr_valid_alias) = aliasBit4 sp AliasSfrOut.pclkEventClrValidAlias ∧
    qget(cdcIn.push_alias) = aliasBit4 sp AliasSfrOut.pushAlias ∧
    qget(cdcIn.pull_alias) = aliasBit4 sp AliasSfrOut.pullAlias ∧
    bioCdc res.1 = cdcTup.1 ∧
    qget(coresIn.tick_aclk) = tkA ∧ qget(coresIn.reset_n) = rstN ∧
    qget(coresIn.cmatpg) = 0#1 ∧ qget(coresIn.ctl_action_sync) = qget(cdcTup.2 .ctl_action_sync) ∧
    qget(coresIn.en) = sm.en ∧ qget(coresIn.cores) = qget(st.cores) ∧
    qget(coresIn.perCoreGlue) = qget(st.perCoreGlue) ∧
    qget(res.1 .cores) = qget(_coresOut.cores) ∧
    qget(res.1 .perCoreGlue) = qget(_coresOut.perCoreGlue) ∧
    qget(shIn.reset_n) = rstN ∧ qget(shIn.dmareq) = qget(inp.func.dmareq) ∧
    qget(shIn.cr_evmap) = sm.crEvmap ∧
    qget(shIn.hostSyncIn.fifo_event_eq_mask) = sm.fifoEventEqMask ∧
    qget(shIn.hostSyncIn.fifo_event_lt_mask) = sm.fifoEventLtMask ∧
    qget(shIn.hostSyncIn.fifo_event_gt_mask) = sm.fifoEventGtMask ∧
    qget(shIn.host_event_set_valid) = qget(cdcTup.2 .host_event_set_valid) ∧
    qget(shIn.host_event_set_valid_alias) = qget(cdcTup.2 .host_event_set_valid_alias) ∧
    qget(shIn.host_event_clr_valid) = qget(cdcTup.2 .host_event_clr_valid) ∧
    qget(shIn.host_event_clr_valid_alias) = qget(cdcTup.2 .host_event_clr_valid_alias) ∧
    qget(shIn.event_set_valid) = qget(_coresOut.event_set_valid) ∧
    qget(shIn.event_clr_valid) = qget(_coresOut.event_clr_valid) ∧
    bioSh res.1 =
      (if tkA != 0#1 then shTup.1
       else if rstN == 0#1 then evalQFns sharedAclkAsyncRstFn (bioSh st)
       else bioSh st) ∧
    (tkP = 0#1 → rstN = 1#1 → bioPclk res.1 = bioPclk st)

private theorem qBioBdma_irq_event_step_proj (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp) (hCm : qget(inp.func.cmatpg) = 0#1)
    (hAliasIdle : ∀ k : Fin 4,
      ApbSlaveIn.ofQ (qget(inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) k.val) =
        apbIdleRec) :
    IrqEventStepRel st inp (qBioBdma.stepFn st inp) := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (IrqEventStepRel st inp)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA => qLet fun tkP hTkP => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN => qLet fun rst hRst =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qFst fun sfrRun hSfrRun => qSnd fun sfrOut hSfrOut => qLet fun sfrN hSfrN =>
    qLet fun sm hSm => qLet fun sp hSp =>
    qBind fun cdcIn hCdcIn => qLet fun cdcTup hCdcTup =>
    qFst fun cdcN hCdcN => qSnd fun cdcOut hCdcOut =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun pclkN hPclkN =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qBind fun hsIn hHsIn => qBind fun shIn hShIn => qLet fun shTup hShTup =>
    qFst fun shRun hShRun => qSL fun _ => qLet fun shN hShN =>
    qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ =>
    qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkA : tkA = qget(inp.ticks.tick_aclk) := hTkA; clear hTkA; subst tkA
  have eTkP : tkP = qget(inp.ticks.tick_pclk) := hTkP; clear hTkP; subst tkP
  have eRstN : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  have eRst : rst = BitVec.ofBool (qget(inp.func.reset_n) == 0#1) := hRst; clear hRst; subst rst
  -- Extract `coresIn` from the inner `qBind` of `hCoresOut`
  have hCoresDecomp : ∃ coresIn : CoresAndGlue4In.qtype.interp,
      coresOut = evalQFns stepCoresAndGlue4Fn coresIn ∧
      qget(coresIn.tick_aclk) = qget(inp.ticks.tick_aclk) ∧
      qget(coresIn.reset_n) = qget(inp.func.reset_n) ∧
      qget(coresIn.cmatpg) = 0#1 ∧
      qget(coresIn.ctl_action_sync) = qget(cdcOut.ctl_action_sync) ∧
      qget(coresIn.en) = qget(sm.en) ∧
      qget(coresIn.cores) = qget(st.cores) ∧
      qget(coresIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCoresOut]
    apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
      ∃ coresIn : CoresAndGlue4In.qtype.interp,
        r = evalQFns stepCoresAndGlue4Fn coresIn ∧
        qget(coresIn.tick_aclk) = qget(inp.ticks.tick_aclk) ∧
        qget(coresIn.reset_n) = qget(inp.func.reset_n) ∧
        qget(coresIn.cmatpg) = 0#1 ∧
        qget(coresIn.ctl_action_sync) = qget(cdcOut.ctl_action_sync) ∧
        qget(coresIn.en) = qget(sm.en) ∧
        qget(coresIn.cores) = qget(st.cores) ∧
        qget(coresIn.perCoreGlue) = qget(st.perCoreGlue))
    intro Q' hQ'
    refine qBind fun cIn hCIn => ?_
    apply hQ'
    refine ⟨cIn, rfl, ?_⟩
    rw [hCIn]
    dsimp only [QEExpr.interp, QExpr.interp]
    generalize CoresAndGlue4In.qtype.default = dC
    rcases dC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, hCm, rfl, rfl, rfl, rfl⟩
  obtain ⟨coresIn, hCoresEq, hCr0, hCr1, hCr2, hCr3, hCr4, hCr5, hCr6⟩ := hCoresDecomp
  have hStF : bioSfr stNext = sfrN ∧ bioCdc stNext = cdcN ∧
      qget(stNext.cores) = qget(coresOut.cores) ∧
      qget(stNext.perCoreGlue) = qget(coresOut.perCoreGlue) ∧
      bioSh stNext = shN ∧ bioPclk stNext = pclkN := by
    rw [hStNext]
    dsimp only [QEExpr.interp, QExpr.interp, bioSfr, bioCdc, bioSh, bioPclk]
    generalize BioBdmaState.qtype.default = dSt
    rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sfrIn, cdcIn, coresIn, shIn, ?_⟩
  have hSfrT : sfrTup = qBioSfrBank.stepFn (bioSfr st) sfrIn := hSfrTup
  have hSmEq : sm = sfrTup.2.1 := by rw [hSm, hSfrOut]; rfl
  have hSpEq : sp = sfrTup.2.2.1 := by rw [hSp, hSfrOut]; rfl
  have hCdcT : cdcTup = qCdcL2pBank.stepFn (bioCdc st) cdcIn := hCdcTup
  have hShT : shTup = qSharedAclkGlue.stepFn (bioSh st) shIn := hShTup
  have hFifoA : ∀ k : Fin 4,
      (BioSfrBankIn.ofQ sfrIn).apbsFifo.getD apbIdleRec k.val = apbIdleRec := by
    have hEq : sfrIn.2.2.1 = qget(inp.func.apbs_fifo) := by rw [hSfrIn]; rfl
    intro k
    have hV : ∀ v : (QType.array ApbSlaveIn.qtype 4).interp,
        (QVec.qvecMap ApbSlaveIn.ofQ v).getD apbIdleRec k.val =
          ApbSlaveIn.ofQ (v.getD (QType.default ApbSlaveIn.qtype) k.val) := by
      intro v; cases v with
      | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
        | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
          rcases k with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    change (QVec.qvecMap ApbSlaveIn.ofQ sfrIn.2.2.1).getD apbIdleRec k.val = apbIdleRec
    rw [hEq, hV]; exact hAliasIdle k
  have hSfrN' : sfrN =
      (if qget(inp.func.reset_n) == 0#1 then QType.default BioSfrBankState.qtype
       else if qget(inp.ticks.tick_pclk) != 0#1 then sfrTup.1 else bioSfr st) := by
    rw [hSfrN, hSfrRun]
    rcases bv1_cases qget(inp.func.reset_n) with hr0 | hr1
    · rw [hr0]; rfl
    · rw [hr1]
      rcases bv1_cases qget(inp.ticks.tick_pclk) with hp0 | hp1
      · rw [hp0]; rfl
      · rw [hp1]; rfl
  have hShN' : shN =
      (if qget(inp.ticks.tick_aclk) != 0#1 then shTup.1
       else if qget(inp.func.reset_n) == 0#1 then evalQFns sharedAclkAsyncRstFn (bioSh st)
       else bioSh st) := by
    rw [hShN, hShRun]
    rcases bv1_cases qget(inp.ticks.tick_aclk) with ha0 | ha1
    · rw [ha0]
      rcases bv1_cases qget(inp.func.reset_n) with hr0 | hr1
      · rw [hr0]; rfl
      · rw [hr1]; rfl
    · rw [ha1]; rfl
  have hPkN' : qget(inp.ticks.tick_pclk) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      pclkN = bioPclk st := fun hp hr => by rw [hPclkN, hp, hr]; rfl
  have hCdcF :
      qget(cdcIn.tick_pclk) = qget(inp.ticks.tick_pclk) ∧
      qget(cdcIn.tick_aclk) = qget(inp.ticks.tick_aclk) ∧
      qget(cdcIn.ctl_action) = (MainSfrOut.ofQ sfrTup.2.1).ctlAction ∧
      qget(cdcIn.push) = (MainSfrOut.ofQ sfrTup.2.1).push ∧
      qget(cdcIn.pull) = (MainSfrOut.ofQ sfrTup.2.1).pull ∧
      qget(cdcIn.pclk_event_set_valid) = (MainSfrOut.ofQ sfrTup.2.1).pclkEventSetValid ∧
      qget(cdcIn.pclk_event_clr_valid) = (MainSfrOut.ofQ sfrTup.2.1).pclkEventClrValid ∧
      qget(cdcIn.do_fifo_clr) = (MainSfrOut.ofQ sfrTup.2.1).doFifoClr ∧
      qget(cdcIn.pclk_event_set_valid_alias) =
        aliasBit4 sfrTup.2.2.1 AliasSfrOut.pclkEventSetValidAlias ∧
      qget(cdcIn.pclk_event_clr_valid_alias) =
        aliasBit4 sfrTup.2.2.1 AliasSfrOut.pclkEventClrValidAlias ∧
      qget(cdcIn.push_alias) = aliasBit4 sfrTup.2.2.1 AliasSfrOut.pushAlias ∧
      qget(cdcIn.pull_alias) = aliasBit4 sfrTup.2.2.1 AliasSfrOut.pullAlias := by
    rw [hCdcIn, hSmEq, hSpEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hHsF :
      qget(hsIn.fifo_event_eq_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventEqMask ∧
      qget(hsIn.fifo_event_lt_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventLtMask ∧
      qget(hsIn.fifo_event_gt_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventGtMask := by
    rw [hHsIn, hSmEq]
    dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize HostAclkSyncIn.qtype.default = dH
    rcases dH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, rfl⟩
  have hShF :
      qget(shIn.reset_n) = qget(inp.func.reset_n) ∧ qget(shIn.dmareq) = qget(inp.func.dmareq) ∧
      qget(shIn.cr_evmap) = (MainSfrOut.ofQ sfrTup.2.1).crEvmap ∧
      qget(shIn.hostSyncIn.fifo_event_eq_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventEqMask ∧
      qget(shIn.hostSyncIn.fifo_event_lt_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventLtMask ∧
      qget(shIn.hostSyncIn.fifo_event_gt_mask) = (MainSfrOut.ofQ sfrTup.2.1).fifoEventGtMask ∧
      qget(shIn.host_event_set_valid) = qget(cdcTup.2 .host_event_set_valid) ∧
      qget(shIn.host_event_set_valid_alias) = qget(cdcTup.2 .host_event_set_valid_alias) ∧
      qget(shIn.host_event_clr_valid) = qget(cdcTup.2 .host_event_clr_valid) ∧
      qget(shIn.host_event_clr_valid_alias) = qget(cdcTup.2 .host_event_clr_valid_alias) ∧
      qget(shIn.event_set_valid) = qget(coresOut.event_set_valid) ∧
      qget(shIn.event_clr_valid) = qget(coresOut.event_clr_valid) := by
    rw [hShIn, hCdcOut, hSmEq]
    dsimp only [QEExpr.interp, QExpr.tt, QExpr.interp]
    generalize SharedAclkGlueIn.qtype.default = dSh
    rcases dSh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟩⟩
    exact ⟨rfl, rfl, rfl, hHsF.1, hHsF.2.1, hHsF.2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSfrIn1 : qget(sfrIn.resetn) = qget(inp.func.reset_n) := by rw [hSfrIn]; rfl
  have hSfrIn2 : ApbSlaveIn.ofQ qget(sfrIn.apbs) = ApbSlaveIn.ofQ qget(inp.func.apbs) := by
    rw [hSfrIn]; rfl
  have hCdcNEq : cdcN = cdcTup.1 := hCdcN
  have hCr3' : qget(coresIn.ctl_action_sync) = qget(cdcTup.2 .ctl_action_sync) := by
    rw [hCr3, hCdcOut]
  have hCr4' : qget(coresIn.en) = (MainSfrOut.ofQ sfrTup.2.1).en := by rw [hCr4, hSmEq]; rfl
  dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]
  rw [hStF.1, hStF.2.1, hStF.2.2.1, hStF.2.2.2.1, hStF.2.2.2.2.1, hStF.2.2.2.2.2]
  rw [← hSfrT, ← hCdcT, ← hCoresEq, ← hShT]
  exact ⟨hSfrIn1, hSfrIn2, hFifoA, hSfrN',
    hCdcF.1, hCdcF.2.1, hCdcF.2.2.1, hCdcF.2.2.2.1, hCdcF.2.2.2.2.1, hCdcF.2.2.2.2.2.1,
    hCdcF.2.2.2.2.2.2.1, hCdcF.2.2.2.2.2.2.2.1, hCdcF.2.2.2.2.2.2.2.2.1,
    hCdcF.2.2.2.2.2.2.2.2.2.1, hCdcF.2.2.2.2.2.2.2.2.2.2.1, hCdcF.2.2.2.2.2.2.2.2.2.2.2,
    hCdcNEq, hCr0, hCr1, hCr2, hCr3', hCr4', hCr5, hCr6, rfl, rfl,
    hShF.1, hShF.2.1, hShF.2.2.1, hShF.2.2.2.1, hShF.2.2.2.2.1, hShF.2.2.2.2.2.1,
    hShF.2.2.2.2.2.2.1, hShF.2.2.2.2.2.2.2.1, hShF.2.2.2.2.2.2.2.2.1,
    hShF.2.2.2.2.2.2.2.2.2.1, hShF.2.2.2.2.2.2.2.2.2.2.1, hShF.2.2.2.2.2.2.2.2.2.2.2,
    hShN', hPkN'⟩

/-! ## 2. SFR Bank & Clocked Input Schedules -/

/-- Build a clean functional `BioBdmaIn` with chosen `(tkA, tkP, reset_n, apbMain, dmareq)`. -/
@[expose] def mkIrqTraceIn (tkA tkP rstN : BitVec 1) (apbMain : ApbSlaveIn)
    (dmareq : BitVec 192) : BioBdmaIn.qtype.interp :=
  let idle4 : (QType.array ApbSlaveIn.qtype 4).interp :=
    QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ
      (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  ((tkA, tkP, 0#1, 0#1, ()),
   (rstN, 0#1, 0#1, 0#3,
    QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 .nil))),
    0#32, dmareq, apbMain.toQ, idle4, idle4,
    QType.default AxilRsp.qtype, QType.default AhbmSlaveIn.qtype,
    QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))),
    QType.default BridgeCutIn.qtype, ()), ())

/-- Shared prefix (cycles `0..7`: hardware reset + 4 host APB config writes) for the clocked
silicon IRQ bug witness traces. -/
@[expose] def irqBugTracePrefix : Nat → BioBdmaIn.qtype.interp
  | 0 | 1 | 2 | 3 => mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192
  | 4 => mkIrqTraceIn 0#1 1#1 1#1 (apbWriteAccessRec (BitVec.ofNat 12 addrIrqmask0) 0x1#32) 0#192
  | 5 => mkIrqTraceIn 0#1 1#1 1#1 (apbWriteAccessRec (BitVec.ofNat 12 addrIrqmask1) 0x2#32) 0#192
  | 6 => mkIrqTraceIn 0#1 1#1 1#1 (apbWriteAccessRec (BitVec.ofNat 12 addrIrqEdge) 0x2#32) 0#192
  | _ => mkIrqTraceIn 0#1 1#1 1#1
           (apbWriteAccessRec (BitVec.ofNat 12 (addrDmareqMap + 20)) 0x0000_0101#32) 0#192

/-- Parameterized 18-cycle clocked schedule from hardware reset (`reset_n = 0`), differing only in
the `dmareq` pin value `dm8` during cycles `8..12`. -/
@[expose] def irqBugTraceOf (dm8 : BitVec 192) (t : Nat) : BioBdmaIn.qtype.interp :=
  if t < 8 then irqBugTracePrefix t
  else match t with
  | 8 | 9 | 10 | 11 => mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec dm8
  | 12 => mkIrqTraceIn 0#1 1#1 1#1 apbIdleRec dm8
  | 13 | 14 | 15 | 16 => mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec 0x101#192
  | 17 => mkIrqTraceIn 0#1 1#1 1#1 apbIdleRec 0x101#192
  | _ => mkIrqTraceIn 0#1 0#1 1#1 apbIdleRec 0x101#192

/-- Genuine clocked input schedule **Trace A** (buggy suppression) from hardware reset
(`reset_n = 0`):
- Cycles `0..3`: active-low reset (`reset_n = 0`, `tkA = tkP = 1`, `dmareq = 0`).
- Cycles `4..7`: 4 host APB writes (`irqmask0 := 0x1`, `irqmask1 := 0x2`, `irq_edge := 0b0010`,
  `dmareq_map[5] := 0x0000_0101`).
- Cycles `8..11`: 4 `aclk` cycles asserting `dmareq = 0x1#192` → `event_aggregator = 0x1#24`.
- Cycle `12`: 1 `pclk` cycle latching `irq_agg_q = 1#1` (channel 0 active).
- Cycles `13..16`: 4 `aclk` cycles asserting `dmareq = 0x101#192` → `event_aggregator = 0x3#24`.
- Cycle `17`: 1 `pclk` cycle computing suppressed `irq[1] = false` (`bio_bdma.sv:1067`).
- Cycle `18+`: idle observation (`bioOutIrq`). -/
@[expose] def irqBugTraceA : Nat → BioBdmaIn.qtype.interp := irqBugTraceOf 0x1#192

/-- Genuine clocked input schedule **Trace B** (contrast): identical to `irqBugTraceA` except
`dmareq = 0x0#192` during cycles `8..12` (keeping channel 0 inactive, `irq_agg_q = 0#1`), so
channel 1's rising edge at cycle `17` fires `irq[1] = true` on top-level `bioOutIrq`. -/
@[expose] def irqBugTraceB : Nat → BioBdmaIn.qtype.interp := irqBugTraceOf 0x0#192

private theorem mkIrqTraceIn_alias_idle (tkA tkP rstN : BitVec 1) (aM : ApbSlaveIn)
    (d : BitVec 192) (k : Fin 4) :
    let _inp := mkIrqTraceIn tkA tkP rstN aM d
    ApbSlaveIn.ofQ (qget(_inp.func.apbs_fifo).getD (QType.default ApbSlaveIn.qtype) k.val) =
      apbIdleRec := by
  rcases k with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ApbSlaveIn.ofQ_toQ _

private abbrev acr32Def : ApbAcrState 32 := { sfrdatarr := 0#32, ar := 0#1 }
private abbrev asr32Def : ApbAsrState 32 := { sfrdatarr := 0#32, ar := 0#1 }

private def SfrIrqCfgRaw (stSfr : BioSfrBankState.qtype.interp)
    (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32) : Prop :=
  let ms := MainSfrState.ofQ stSfr.1
  ms.coreFifo.ctrl.regularBits = 0#12 ∧ ms.coreFifo.ctrl.selfClearBits = 0#8 ∧
  ms.coreFifo.ctrl.ar = 0#1 ∧
  (ms.coreFifo.txf.getD acr32Def 0).ar = 0#1 ∧ (ms.coreFifo.txf.getD acr32Def 1).ar = 0#1 ∧
  (ms.coreFifo.txf.getD acr32Def 2).ar = 0#1 ∧ (ms.coreFifo.txf.getD acr32Def 3).ar = 0#1 ∧
  (ms.coreFifo.rxf.getD asr32Def 0).ar = 0#1 ∧ (ms.coreFifo.rxf.getD asr32Def 1).ar = 0#1 ∧
  (ms.coreFifo.rxf.getD asr32Def 2).ar = 0#1 ∧ (ms.coreFifo.rxf.getD asr32Def 3).ar = 0#1 ∧
  ms.coreFifo.eventSet.ar = 0#1 ∧ ms.coreFifo.eventClr.ar = 0#1 ∧
  ms.coreFifo.fifoClr.ar = 0#1 ∧ ms.coreFifo.etype = 0#24 ∧
  ms.qdivIoIrq.irqmask.getD 0#32 0 = m0 ∧ ms.qdivIoIrq.irqmask.getD 0#32 1 = m1 ∧
  ms.qdivIoIrq.irqEdge = ed ∧
  ms.dmaFilter.dmareqMap.getD 0#32 0 = 0#32 ∧ ms.dmaFilter.dmareqMap.getD 0#32 1 = 0#32 ∧
  ms.dmaFilter.dmareqMap.getD 0#32 2 = 0#32 ∧ ms.dmaFilter.dmareqMap.getD 0#32 3 = 0#32 ∧
  ms.dmaFilter.dmareqMap.getD 0#32 4 = 0#32 ∧ ms.dmaFilter.dmareqMap.getD 0#32 5 = dm5 ∧
  (∀ k : Fin 4,
    let p := AliasSfrState.ofQ (stSfr.2.1.getD (QType.default AliasSfrState.qtype) k.val)
    p.txfAlias.ar = 0#1 ∧ p.rxfAlias.ar = 0#1 ∧
    p.eventSetAlias.ar = 0#1 ∧ p.eventClrAlias.ar = 0#1)

private theorem default_sfrIrqCfgRaw :
    SfrIrqCfgRaw (QType.default BioSfrBankState.qtype) 0#32 0#32 0#4 0#32 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k => ?_⟩
  rcases k with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sfrBank_default_zero_out (sfrIn : BioSfrBankIn.qtype.interp) :
    let res := qBioSfrBank.stepFn (QType.default BioSfrBankState.qtype) sfrIn
    let sm := MainSfrOut.ofQ res.2.1
    sm.ctlAction = 0#1 ∧ sm.push = 0#4 ∧ sm.pull = 0#4 ∧
    sm.pclkEventSetValid = 0#1 ∧ sm.pclkEventClrValid = 0#1 ∧ sm.doFifoClr = 0#1 ∧
    sm.fifoEventEqMask = 0#8 ∧ sm.fifoEventLtMask = 0#8 ∧ sm.fifoEventGtMask = 0#8 ∧
    sm.crEvmap = QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32
      (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))))) ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pclkEventSetValidAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pclkEventClrValidAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pushAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pullAlias = 0#4 := by
  rw [bioSfrBank_stepFn_raw]
  have hO : MainSfrOut.ofQ (BioSfrBankOut.toQ _).1 =
      (pureBioSfrBankStep (BioSfrBankState.ofQ (QType.default BioSfrBankState.qtype))
        (BioSfrBankIn.ofQ sfrIn)).2.main := MainSfrOut.ofQ_toQ _
  have hPOut : ∀ k : Nat, k < 4 →
      AliasSfrOut.ofQ ((BioSfrBankOut.toQ
        (pureBioSfrBankStep (BioSfrBankState.ofQ (QType.default BioSfrBankState.qtype))
          (BioSfrBankIn.ofQ sfrIn)).2).2.1.getD (QType.default AliasSfrOut.qtype) k) =
      (pureBioSfrBankStep (BioSfrBankState.ofQ (QType.default BioSfrBankState.qtype))
        (BioSfrBankIn.ofQ sfrIn)).2.pages.getD
        (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) k := by
    intro k hk
    have hMap : ∀ v : QVec AliasSfrOut 4,
        AliasSfrOut.ofQ ((QVec.qvecMap AliasSfrOut.toQ v).getD
          (QType.default AliasSfrOut.qtype) k) =
        v.getD (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) k := by
      intro v; cases v with
      | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
        | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
          match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => exact AliasSfrOut.ofQ_toQ _
    exact hMap _
  dsimp only [aliasBit4]
  rw [hO, hPOut 0 (by decide), hPOut 1 (by decide), hPOut 2 (by decide), hPOut 3 (by decide)]
  have hA : ∀ k : Nat, k < 4 →
      let po := (pureBioSfrBankStep (BioSfrBankState.ofQ (QType.default BioSfrBankState.qtype))
        (BioSfrBankIn.ofQ sfrIn)).2.pages.getD (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) k
      po.pclkEventSetValidAlias = 0#1 ∧ po.pclkEventClrValidAlias = 0#1 ∧
      po.pushAlias = 0#1 ∧ po.pullAlias = 0#1 := fun k hk => by
    match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  have a0 := hA 0 (by decide); have a1 := hA 1 (by decide)
  have a2 := hA 2 (by decide); have a3 := hA 3 (by decide)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [a3.1, a2.1, a1.1, a0.1]; rfl
  · rw [a3.2.1, a2.2.1, a1.2.1, a0.2.1]; rfl
  · rw [a3.2.2.1, a2.2.2.1, a1.2.2.1, a0.2.2.1]; rfl
  · rw [a3.2.2.2, a2.2.2.2, a1.2.2.2, a0.2.2.2]; rfl

private inductive IrqApbCmd where
  | idle | wrM0 | wrM1 | wrEd | wrDm5

private def IrqApbCmd.toApb : IrqApbCmd → ApbSlaveIn
  | .idle  => apbIdleRec
  | .wrM0  => apbWriteAccessRec (BitVec.ofNat 12 addrIrqmask0) 0x1#32
  | .wrM1  => apbWriteAccessRec (BitVec.ofNat 12 addrIrqmask1) 0x2#32
  | .wrEd  => apbWriteAccessRec (BitVec.ofNat 12 addrIrqEdge) 0x2#32
  | .wrDm5 => apbWriteAccessRec (BitVec.ofNat 12 (addrDmareqMap + 20)) 0x0000_0101#32

private def IrqApbCmd.nextM0 (c : IrqApbCmd) (m0 : BitVec 32) : BitVec 32 :=
  match c with | .wrM0 => 0x1#32 | _ => m0
private def IrqApbCmd.nextM1 (c : IrqApbCmd) (m1 : BitVec 32) : BitVec 32 :=
  match c with | .wrM1 => 0x2#32 | _ => m1
private def IrqApbCmd.nextEd (c : IrqApbCmd) (ed : BitVec 4) : BitVec 4 :=
  match c with | .wrEd => 0b0010#4 | _ => ed
private def IrqApbCmd.nextDm5 (c : IrqApbCmd) (dm5 : BitVec 32) : BitVec 32 :=
  match c with | .wrDm5 => 0x0000_0101#32 | _ => dm5

private theorem sfrBank_irq_apb_step (stSfr : BioSfrBankState.qtype.interp)
    (sfrIn : BioSfrBankIn.qtype.interp) (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32)
    (cmd : IrqApbCmd) (hRn : qget(sfrIn.resetn) = 1#1)
    (hAli : ∀ k : Fin 4, (BioSfrBankIn.ofQ sfrIn).apbsFifo.getD apbIdleRec k.val = apbIdleRec)
    (hCfg : SfrIrqCfgRaw stSfr m0 m1 ed dm5)
    (hApb : ApbSlaveIn.ofQ qget(sfrIn.apbs) = cmd.toApb) :
    let res := qBioSfrBank.stepFn stSfr sfrIn
    let sm := MainSfrOut.ofQ res.2.1
    sm.ctlAction = 0#1 ∧ sm.push = 0#4 ∧ sm.pull = 0#4 ∧
    sm.pclkEventSetValid = 0#1 ∧ sm.pclkEventClrValid = 0#1 ∧ sm.doFifoClr = 0#1 ∧
    sm.en = 0#4 ∧ sm.fifoEventEqMask = 0#8 ∧ sm.fifoEventLtMask = 0#8 ∧ sm.fifoEventGtMask = 0#8 ∧
    sm.crEvmap.getD 0#32 0 = 0#32 ∧ sm.crEvmap.getD 0#32 1 = 0#32 ∧
    sm.crEvmap.getD 0#32 2 = 0#32 ∧ sm.crEvmap.getD 0#32 3 = 0#32 ∧
    sm.crEvmap.getD 0#32 4 = 0#32 ∧ sm.crEvmap.getD 0#32 5 = dm5 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pclkEventSetValidAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pclkEventClrValidAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pushAlias = 0#4 ∧
    aliasBit4 res.2.2.1 AliasSfrOut.pullAlias = 0#4 ∧
    SfrIrqCfgRaw res.1 (cmd.nextM0 m0) (cmd.nextM1 m1) (cmd.nextEd ed) (cmd.nextDm5 dm5) := by
  rw [bioSfrBank_stepFn_raw]
  have hM : MainSfrState.ofQ (BioSfrBankState.toQ _).1 =
      (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).1.main :=
    MainSfrState.ofQ_toQ _
  have hO : MainSfrOut.ofQ (BioSfrBankOut.toQ _).1 =
      (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).2.main :=
    MainSfrOut.ofQ_toQ _
  have hPSt : ∀ k : Fin 4,
      AliasSfrState.ofQ ((BioSfrBankState.toQ
        (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).1).2.1.getD
        (QType.default AliasSfrState.qtype) k.val) =
      (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).1.pages.getD
        (AliasSfrState.ofQ (QType.default AliasSfrState.qtype)) k.val := by
    intro k
    have hMap : ∀ v : QVec AliasSfrState 4,
        AliasSfrState.ofQ ((QVec.qvecMap AliasSfrState.toQ v).getD
          (QType.default AliasSfrState.qtype) k.val) =
        v.getD (AliasSfrState.ofQ (QType.default AliasSfrState.qtype)) k.val := by
      intro v; cases v with
      | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
        | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
          rcases k with ⟨n, hn⟩; match n, hn with
          | 0, _ | 1, _ | 2, _ | 3, _ => exact AliasSfrState.ofQ_toQ _
    exact hMap _
  have hPOut : ∀ k : Nat, k < 4 →
      AliasSfrOut.ofQ ((BioSfrBankOut.toQ
        (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).2).2.1.getD
        (QType.default AliasSfrOut.qtype) k) =
      (pureBioSfrBankStep (BioSfrBankState.ofQ stSfr) (BioSfrBankIn.ofQ sfrIn)).2.pages.getD
        (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) k := by
    intro k hk
    have hMap : ∀ v : QVec AliasSfrOut 4,
        AliasSfrOut.ofQ ((QVec.qvecMap AliasSfrOut.toQ v).getD
          (QType.default AliasSfrOut.qtype) k) =
        v.getD (AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)) k := by
      intro v; cases v with
      | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
        | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
          match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => exact AliasSfrOut.ofQ_toQ _
    exact hMap _
  dsimp only [SfrIrqCfgRaw, aliasBit4]
  simp only [hM, hO, hPSt]
  rw [hPOut 0 (by decide), hPOut 1 (by decide), hPOut 2 (by decide), hPOut 3 (by decide)]
  dsimp only [pureBioSfrBankStep, pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep,
    pureMainDmaFilterStep, BioSfrBankState.ofQ]
  rcases hCfg with ⟨hReg, hSc, hAr, ht0, ht1, ht2, ht3, hr0, hr1, hr2, hr3, hEs, hEc, hFc, hEt,
    hm0, hm1, hed, hd0, hd1, hd2, hd3, hd4, hd5, hPages⟩
  have hRn' : (BioSfrBankIn.ofQ sfrIn).resetn = 1#1 := hRn
  have hApb' : (BioSfrBankIn.ofQ sfrIn).apbs = cmd.toApb := hApb
  let aliSt (p : Nat) : AliasSfrState :=
    (QVec.qvecMap AliasSfrState.ofQ stSfr.2.1).getD
      (AliasSfrState.ofQ (QType.default AliasSfrState.qtype)) p
  let aliIn (p : Nat) : AliasSfrIn :=
    { resetn := (BioSfrBankIn.ofQ sfrIn).resetn
    , apbsFifo := (BioSfrBankIn.ofQ sfrIn).apbsFifo.getD apbIdleRec p
    , pclkRegfifoLevel := (BioSfrBankIn.ofQ sfrIn).pclkRegfifoLevel
    , fdout := (BioSfrBankIn.ofQ sfrIn).fdout.getD 0#32 p
    , pclkEventStatus := (BioSfrBankIn.ofQ sfrIn).pclkEventStatus }
  have hAliStep : ∀ (p : Nat) (hp : p < 4),
      let r := pureAliasSfrStep (BitVec.ofNat 2 p) (aliSt p) (aliIn p)
      r.2.pclkEventSetValidAlias = 0#1 ∧ r.2.pclkEventClrValidAlias = 0#1 ∧
      r.2.pushAlias = 0#1 ∧ r.2.pullAlias = 0#1 ∧
      r.1.txfAlias.ar = 0#1 ∧ r.1.rxfAlias.ar = 0#1 ∧
      r.1.eventSetAlias.ar = 0#1 ∧ r.1.eventClrAlias.ar = 0#1 := by
    intro p hp
    have hP0 : aliSt p =
        AliasSfrState.ofQ (stSfr.2.1.getD (QType.default AliasSfrState.qtype) p) := by
      dsimp only [aliSt]
      generalize stSfr.2.1 = v
      cases v with
      | cons a0 t1 => cases t1 with | cons a1 t2 => cases t2 with
        | cons a2 t3 => cases t3 with | cons a3 t4 => cases t4 with | nil =>
          match p, hp with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hPk := hPages ⟨p, hp⟩
    dsimp only [aliIn] at hPk ⊢
    rw [hP0, hRn', hAli ⟨p, hp⟩]
    dsimp only [pureAliasSfrStep]
    rw [hPk.1, hPk.2.1, hPk.2.2.1, hPk.2.2.2]
    match p, hp with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a0 := hAliStep 0 (by decide); have a1 := hAliStep 1 (by decide)
  have a2 := hAliStep 2 (by decide); have a3 := hAliStep 3 (by decide)
  have hPStAll : ∀ k : Fin 4,
      let p := (QVec.cons (pureAliasSfrStep 0#2 (aliSt 0) (aliIn 0)).1
        (QVec.cons (pureAliasSfrStep 1#2 (aliSt 1) (aliIn 1)).1
          (QVec.cons (pureAliasSfrStep 2#2 (aliSt 2) (aliIn 2)).1
            (QVec.cons (pureAliasSfrStep 3#2 (aliSt 3) (aliIn 3)).1 .nil)))).getD
        (AliasSfrState.ofQ (QType.default AliasSfrState.qtype)) k.val
      p.txfAlias.ar = 0#1 ∧ p.rxfAlias.ar = 0#1 ∧
      p.eventSetAlias.ar = 0#1 ∧ p.eventClrAlias.ar = 0#1 := fun k => by
    rcases k with ⟨n, hn⟩; match n, hn with
    | 0, _ => exact ⟨a0.2.2.2.2.1, a0.2.2.2.2.2.1, a0.2.2.2.2.2.2.1, a0.2.2.2.2.2.2.2⟩
    | 1, _ => exact ⟨a1.2.2.2.2.1, a1.2.2.2.2.2.1, a1.2.2.2.2.2.2.1, a1.2.2.2.2.2.2.2⟩
    | 2, _ => exact ⟨a2.2.2.2.2.1, a2.2.2.2.2.2.1, a2.2.2.2.2.2.2.1, a2.2.2.2.2.2.2.2⟩
    | 3, _ => exact ⟨a3.2.2.2.2.1, a3.2.2.2.2.2.1, a3.2.2.2.2.2.2.1, a3.2.2.2.2.2.2.2⟩
  have hAli4 :
      qCat (pureAliasSfrStep 3#2 (aliSt 3) (aliIn 3)).2.pclkEventSetValidAlias
        (qCat (pureAliasSfrStep 2#2 (aliSt 2) (aliIn 2)).2.pclkEventSetValidAlias
          (qCat (pureAliasSfrStep 1#2 (aliSt 1) (aliIn 1)).2.pclkEventSetValidAlias
            (pureAliasSfrStep 0#2 (aliSt 0) (aliIn 0)).2.pclkEventSetValidAlias)) = 0#4 ∧
      qCat (pureAliasSfrStep 3#2 (aliSt 3) (aliIn 3)).2.pclkEventClrValidAlias
        (qCat (pureAliasSfrStep 2#2 (aliSt 2) (aliIn 2)).2.pclkEventClrValidAlias
          (qCat (pureAliasSfrStep 1#2 (aliSt 1) (aliIn 1)).2.pclkEventClrValidAlias
            (pureAliasSfrStep 0#2 (aliSt 0) (aliIn 0)).2.pclkEventClrValidAlias)) = 0#4 ∧
      qCat (pureAliasSfrStep 3#2 (aliSt 3) (aliIn 3)).2.pushAlias
        (qCat (pureAliasSfrStep 2#2 (aliSt 2) (aliIn 2)).2.pushAlias
          (qCat (pureAliasSfrStep 1#2 (aliSt 1) (aliIn 1)).2.pushAlias
            (pureAliasSfrStep 0#2 (aliSt 0) (aliIn 0)).2.pushAlias)) = 0#4 ∧
      qCat (pureAliasSfrStep 3#2 (aliSt 3) (aliIn 3)).2.pullAlias
        (qCat (pureAliasSfrStep 2#2 (aliSt 2) (aliIn 2)).2.pullAlias
          (qCat (pureAliasSfrStep 1#2 (aliSt 1) (aliIn 1)).2.pullAlias
            (pureAliasSfrStep 0#2 (aliSt 0) (aliIn 0)).2.pullAlias)) = 0#4 :=
    ⟨by rw [a3.1, a2.1, a1.1, a0.1]; rfl, by rw [a3.2.1, a2.2.1, a1.2.1, a0.2.1]; rfl,
     by rw [a3.2.2.1, a2.2.2.1, a1.2.2.1, a0.2.2.1]; rfl,
     by rw [a3.2.2.2.1, a2.2.2.2.1, a1.2.2.2.1, a0.2.2.2.1]; rfl⟩
  suffices hMain :
      let m := pureMainSfrStep (MainSfrState.ofQ stSfr.1)
        { resetn := (BioSfrBankIn.ofQ sfrIn).resetn, apbs := (BioSfrBankIn.ofQ sfrIn).apbs,
          ctlActionSyncAck := (BioSfrBankIn.ofQ sfrIn).ctlActionSyncAck,
          pclkRegfifoLevel := (BioSfrBankIn.ofQ sfrIn).pclkRegfifoLevel,
          fdout := (BioSfrBankIn.ofQ sfrIn).fdout,
          pclkEventStatus := (BioSfrBankIn.ofQ sfrIn).pclkEventStatus,
          gpioOut := (BioSfrBankIn.ofQ sfrIn).gpioOut, gpioDir := (BioSfrBankIn.ofQ sfrIn).gpioDir,
          trap := (BioSfrBankIn.ofQ sfrIn).trap, dbgPc := (BioSfrBankIn.ofQ sfrIn).dbgPc,
          srEvstat := (BioSfrBankIn.ofQ sfrIn).srEvstat }
      let ms' := m.1; let sm := m.2
      sm.ctlAction = 0#1 ∧ sm.push = 0#4 ∧ sm.pull = 0#4 ∧
      sm.pclkEventSetValid = 0#1 ∧ sm.pclkEventClrValid = 0#1 ∧ sm.doFifoClr = 0#1 ∧
      sm.en = 0#4 ∧ sm.fifoEventEqMask = 0#8 ∧ sm.fifoEventLtMask = 0#8 ∧
      sm.fifoEventGtMask = 0#8 ∧
      sm.crEvmap.getD 0#32 0 = 0#32 ∧ sm.crEvmap.getD 0#32 1 = 0#32 ∧
      sm.crEvmap.getD 0#32 2 = 0#32 ∧ sm.crEvmap.getD 0#32 3 = 0#32 ∧
      sm.crEvmap.getD 0#32 4 = 0#32 ∧ sm.crEvmap.getD 0#32 5 = dm5 ∧
      ms'.coreFifo.ctrl.regularBits = 0#12 ∧ ms'.coreFifo.ctrl.selfClearBits = 0#8 ∧
      ms'.coreFifo.ctrl.ar = 0#1 ∧
      (ms'.coreFifo.txf.getD acr32Def 0).ar = 0#1 ∧ (ms'.coreFifo.txf.getD acr32Def 1).ar = 0#1 ∧
      (ms'.coreFifo.txf.getD acr32Def 2).ar = 0#1 ∧ (ms'.coreFifo.txf.getD acr32Def 3).ar = 0#1 ∧
      (ms'.coreFifo.rxf.getD asr32Def 0).ar = 0#1 ∧ (ms'.coreFifo.rxf.getD asr32Def 1).ar = 0#1 ∧
      (ms'.coreFifo.rxf.getD asr32Def 2).ar = 0#1 ∧ (ms'.coreFifo.rxf.getD asr32Def 3).ar = 0#1 ∧
      ms'.coreFifo.eventSet.ar = 0#1 ∧ ms'.coreFifo.eventClr.ar = 0#1 ∧
      ms'.coreFifo.fifoClr.ar = 0#1 ∧ ms'.coreFifo.etype = 0#24 ∧
      ms'.qdivIoIrq.irqmask.getD 0#32 0 = cmd.nextM0 m0 ∧
      ms'.qdivIoIrq.irqmask.getD 0#32 1 = cmd.nextM1 m1 ∧
      ms'.qdivIoIrq.irqEdge = cmd.nextEd ed ∧
      ms'.dmaFilter.dmareqMap.getD 0#32 0 = 0#32 ∧ ms'.dmaFilter.dmareqMap.getD 0#32 1 = 0#32 ∧
      ms'.dmaFilter.dmareqMap.getD 0#32 2 = 0#32 ∧ ms'.dmaFilter.dmareqMap.getD 0#32 3 = 0#32 ∧
      ms'.dmaFilter.dmareqMap.getD 0#32 4 = 0#32 ∧
      ms'.dmaFilter.dmareqMap.getD 0#32 5 = cmd.nextDm5 dm5 by
    rcases hMain with ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
      s19, s20, s21, s22, s23, s24⟩
    exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16,
      hAli4.1, hAli4.2.1, hAli4.2.2.1, hAli4.2.2.2,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
      s19, s20, s21, s22, s23, s24, hPStAll⟩
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  rw [hRn', hApb']
  cases cmd <;>
    (dsimp only [IrqApbCmd.toApb, IrqApbCmd.nextM0, IrqApbCmd.nextM1, IrqApbCmd.nextEd,
       IrqApbCmd.nextDm5]
     simp only [hReg, hSc, hAr, ht0, ht1, ht2, ht3, hr0, hr1, hr2, hr3, hEs, hEc, hFc, hEt,
       hm0, hm1, hed, hd0, hd1, hd2, hd3, hd4, hd5, updReg, updAcr, updAsr, updAc2r,
       isApbWr, isApbRd, apbIdleRec, apbWriteAccessRec, apbAccessRec, addrCtrl, addrEtype,
       addrEventSet, addrEventClr, addrFifoClr, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
       addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrIrqmask0, addrIrqmask1, addrIrqEdge,
       addrDmareqMap, QVec.getD, show (1#1 == 0#1) = false from rfl,
       show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte, ite_self]
     repeat (first | exact True.intro | exact rfl | decide | constructor))

/-! ## 3. Single-Cycle Reset, `pclk`, and `aclk` Transition Lemmas -/

private def IrqAclkInv (st : BioBdmaState.qtype.interp)
    (mx1 mx0 : BitVec 24) (hsv : BitVec 1) (hsp agg : BitVec 24) : Prop :=
  (∀ j : Fin 4, CoreNoEventWr (bioStateCore st j)) ∧
  (∀ j : Fin 4, (bioStatePerCoreGlue st j).en_sync = 0#1) ∧
  bioCdc st = QType.default CdcL2pBankState.qtype ∧
  shEqMask (bioSh st) = 0#8 ∧ shLtMask (bioSh st) = 0#8 ∧ shGtMask (bioSh st) = 0#8 ∧
  shMx1 (bioSh st) = mx1 ∧ shMx0 (bioSh st) = mx0 ∧
  shEvHi (bioSh st) = 0#8 ∧ shSetV (bioSh st) = hsv ∧ shSetP (bioSh st) = hsp ∧
  shClrV (bioSh st) = 0#1 ∧ shAgg (bioSh st) = agg

private theorem bioStateAggEvents_of_irqAclkInv {st : BioBdmaState.qtype.interp}
    {mx1 mx0 : BitVec 24} {hsv : BitVec 1} {hsp agg : BitVec 24}
    (h : IrqAclkInv st mx1 mx0 hsv hsp agg) :
    bioStateAggEvents st = qCat (0#8 : BitVec 8) agg := by
  have hHi : qget(st.sharedAclkGlue.event.aggregated_events_hi) = 0#8 := h.2.2.2.2.2.2.2.2.1
  have hLo : qget(st.sharedAclkGlue.event.event_aggregator.q) = agg := h.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [bioStateAggEvents]; rw [hHi, hLo]

private theorem ofQ_enSync_eq_pcEnSync (p : PerCoreGlueState.qtype.interp) :
    (PerCoreGlueState.ofQ p).en_sync = pcEnSync p := rfl

private theorem qBioBdma_irq_reset_step_0 (s : BioBdmaState.qtype.interp)
    (hC : ∀ j : Fin 4, CoreNoEventWr (bioStateCore s j)) :
    let s' := (qBioBdma.stepFn s (mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)).1
    bioSfr s' = QType.default BioSfrBankState.qtype ∧
    (∀ j : Fin 4, CoreNoEventWr (bioStateCore s' j)) := by
  obtain ⟨_, _, coresIn, _, _, _, _, hSN, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCrTk, hCrRn, hCrCm, _, _, hCrSt, _, hCrN, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    qBioBdma_irq_event_step_proj s (mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192) rfl
      (mkIrqTraceIn_alias_idle 1#1 1#1 0#1 apbIdleRec 0#192)
  have hCq := stepCoresAndGlue4Fn_disabled_quiet coresIn (by rw [hCrSt]; exact hC) hCrCm
    (Or.inl ⟨hCrRn, hCrTk⟩)
  exact ⟨by rw [hSN]; rfl, fun j => by dsimp only [bioStateCore]; rw [hCrN]; exact hCq.1 j⟩

private theorem qBioBdma_irq_reset_step_post (s : BioBdmaState.qtype.interp) (d : Nat)
    (hDef : bioSfr s = QType.default BioSfrBankState.qtype)
    (hC : ∀ j : Fin 4, CoreNoEventWr (bioStateCore s j))
    (hFl : CdcBankFlush d (bioCdc s)) :
    let s' := (qBioBdma.stepFn s (mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)).1
    bioSfr s' = QType.default BioSfrBankState.qtype ∧
    (∀ j : Fin 4, CoreNoEventWr (bioStateCore s' j)) ∧
    (∀ j : Fin 4, (bioStatePerCoreGlue s' j).en_sync = 0#1) ∧
    CdcBankFlush (d + 1) (bioCdc s') ∧
    shEqMask (bioSh s') = 0#8 ∧ shLtMask (bioSh s') = 0#8 ∧ shGtMask (bioSh s') = 0#8 ∧
    shMx1 (bioSh s') = 0#24 ∧ shMx0 (bioSh s') = shMx1 (bioSh s) ∧
    (d = 2 →
      shEqMask (bioSh s) = 0#8 → shLtMask (bioSh s) = 0#8 → shGtMask (bioSh s) = 0#8 →
      shMx0 (bioSh s) = 0#24 →
      shEvHi (bioSh s') = 0#8 ∧ shSetV (bioSh s') = 0#1 ∧ shSetP (bioSh s') = 0#24 ∧
      shClrV (bioSh s') = 0#1 ∧ shAgg (bioSh s') = 0#24) := by
  let inp := mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192
  obtain ⟨sfrIn, cdcIn, coresIn, shIn, _, _, _, hSN, hCTp, hCTa, hCCa, hCPs, hCPl,
    hCEs, hCEc, hCFc, hCEsa, hCEca, hCPsa, hCPla, hCN, hCrTk, hCrRn, hCrCm, _, _, hCrSt,
    _, hCrN, hPcN, hShRn, hShDm, hShEv, hShEq, hShLt, hShGt, hShEsv, hShEsva, hShEcv, hShEcva,
    hShCsv, hShCcv, hShN, _⟩ :=
    qBioBdma_irq_event_step_proj s inp rfl (mkIrqTraceIn_alias_idle 1#1 1#1 0#1 apbIdleRec 0#192)
  have hCq := stepCoresAndGlue4Fn_disabled_quiet coresIn (by rw [hCrSt]; exact hC) hCrCm
    (Or.inl ⟨hCrRn, hCrTk⟩)
  have hSZ := sfrBank_default_zero_out sfrIn
  dsimp only at hCq hSZ ⊢
  rw [← hDef] at hSZ
  have hCdcZ : CdcZeroInputs cdcIn :=
    ⟨hCCa.trans hSZ.1, hCPs.trans hSZ.2.1, hCPl.trans hSZ.2.2.1, hCEs.trans hSZ.2.2.2.1,
     hCEc.trans hSZ.2.2.2.2.1, hCFc.trans hSZ.2.2.2.2.2.1,
     hCEsa.trans hSZ.2.2.2.2.2.2.2.2.2.2.1, hCEca.trans hSZ.2.2.2.2.2.2.2.2.2.2.2.1,
     hCPsa.trans hSZ.2.2.2.2.2.2.2.2.2.2.2.2.1, hCPla.trans hSZ.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hDM : qget(shIn.cr_evmap) = QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32
      (QVec.cons 0#32 (QVec.cons 0#32 (QVec.cons 0#32 .nil))))) :=
    hShEv.trans hSZ.2.2.2.2.2.2.2.2.2.1
  have hShB := sharedAclkGlue_zero_map_step (bioSh s) shIn hDM hShDm
  have hShEq' : bioSh (qBioBdma.stepFn s inp).1 = (qSharedAclkGlue.stepFn (bioSh s) shIn).1 := by
    rw [hShN]; rfl
  refine ⟨by rw [hSN]; rfl,
    fun j => by dsimp only [bioStateCore]; rw [hCrN]; exact hCq.1 j,
    fun j => by
      dsimp only [bioStatePerCoreGlue]; rw [hPcN, ofQ_enSync_eq_pcEnSync]; exact hCq.2.1 j,
    by rw [hCN]; exact qCdcL2pBank_flush_succ d _ cdcIn hFl hCTp hCTa hCdcZ,
    by rw [hShEq']; exact hShB.1.trans (hShEq.trans hSZ.2.2.2.2.2.2.1),
    by rw [hShEq']; exact hShB.2.1.trans (hShLt.trans hSZ.2.2.2.2.2.2.2.1),
    by rw [hShEq']; exact hShB.2.2.1.trans (hShGt.trans hSZ.2.2.2.2.2.2.2.2.1),
    by rw [hShEq']; exact hShB.2.2.2.1,
    by rw [hShEq']; exact hShB.2.2.2.2,
    fun hd hM1 hM2 hM3 hMx0 => ?_⟩
  subst hd
  have hCdcO := qCdcL2pBank_out_of_flush2 (bioCdc s) cdcIn hFl
  have hSh := sharedAclkGlue_dmareq_event_step (bioSh s) shIn
    (by rw [hDM]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    ⟨hShEsv.trans hCdcO.1, hShEsva.trans hCdcO.2.1,
     hShEcv.trans hCdcO.2.2.1, hShEcva.trans hCdcO.2.2.2⟩
    ⟨hShCsv.trans hCq.2.2.1, hShCcv.trans hCq.2.2.2⟩
    ⟨hM1, hM2, hM3⟩
  dsimp only [SharedEvStepRel] at hSh
  dsimp only [shMx0] at hMx0
  rw [hShRn, hMx0] at hSh
  rw [hShEq']
  exact ⟨hSh.2.2.2.2.2.1, hSh.2.2.2.2.2.2.1, hSh.2.2.2.2.2.2.2.1,
    hSh.2.2.2.2.2.2.2.2.1, hSh.2.2.2.2.2.2.2.2.2⟩

private theorem qBioBdma_irq_pclk_step (s : BioBdmaState.qtype.interp)
    (cmd : IrqApbCmd) (dm : BitVec 192)
    (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32)
    (mx1 mx0 : BitVec 24) (hsv : BitVec 1) (hsp agg : BitVec 24)
    (hSfr : SfrIrqCfgRaw (bioSfr s) m0 m1 ed dm5)
    (hAclk : IrqAclkInv s mx1 mx0 hsv hsp agg) :
    let s' := (qBioBdma.stepFn s (mkIrqTraceIn 0#1 1#1 1#1 cmd.toApb dm)).1
    let ev := qCat (0#8 : BitVec 8) agg
    let a0 := (m0 &&& ev) != 0#32
    let a1 := (m1 &&& ev) != 0#32
    let prev0 := (bioStateIrqGlue s).irq_agg_q.getLsbD 0
    SfrIrqCfgRaw (bioSfr s')
      (cmd.nextM0 m0) (cmd.nextM1 m1) (cmd.nextEd ed) (cmd.nextDm5 dm5) ∧
    IrqAclkInv s' mx1 mx0 hsv hsp agg ∧
    (bioStateIrqGlue s').irq_agg_q = BitVec.ofBool a0 ∧
    (bioStateIrqGlue s').irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) := by
  let inp := mkIrqTraceIn 0#1 1#1 1#1 cmd.toApb dm
  obtain ⟨sfrIn, cdcIn, coresIn, _, hSRn, hSApb, hSAli, hSN, _, _, hCCa, hCPs, hCPl,
    hCEs, hCEc, hCFc, hCEsa, hCEca, hCPsa, hCPla, hCN, hCrTk, _, hCrCm, _, _, hCrSt, hPcSt,
    hCrN, hPcN, _, _, _, _, _, _, _, _, _, _, _, _, hShN, _⟩ :=
    qBioBdma_irq_event_step_proj s inp rfl (mkIrqTraceIn_alias_idle 0#1 1#1 1#1 cmd.toApb dm)
  have hSfrStep := sfrBank_irq_apb_step (bioSfr s) sfrIn m0 m1 ed dm5 cmd hSRn hSAli hSfr
    (hSApb.trans (ApbSlaveIn.ofQ_toQ _))
  dsimp only at hSfrStep
  have hCdcZ : CdcZeroInputs cdcIn :=
    ⟨hCCa.trans hSfrStep.1, hCPs.trans hSfrStep.2.1, hCPl.trans hSfrStep.2.2.1,
     hCEs.trans hSfrStep.2.2.2.1, hCEc.trans hSfrStep.2.2.2.2.1, hCFc.trans hSfrStep.2.2.2.2.2.1,
     hCEsa.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCEca.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCPsa.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCPla.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hCdcK := qCdcL2pBank_default_keep cdcIn hCdcZ
  have hCq := stepCoresAndGlue4Fn_disabled_quiet coresIn (by rw [hCrSt]; exact hAclk.1) hCrCm
    (Or.inr ⟨by rw [hPcSt]; exact hAclk.2.1, Or.inl hCrTk⟩)
  have hShKeep : bioSh (qBioBdma.stepFn s inp).1 = bioSh s := by rw [hShN]; rfl
  have hIrqP := stepBioBdmaOf_irq_proj Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar s inp
  let irqIn : IrqGlueIn :=
    { reset_n           := 1#1
    , aggregated_events := bioStateAggEvents s
    , irqmask0          := (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 0
    , irqmask1          := (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 1
    , irqmask2          := (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 2
    , irqmask3          := (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 3
    , irq_edge          := (bioStateMainSfr s).qdivIoIrq.irqEdge }
  have hIrqEq : bioStateIrqGlue (qBioBdma.stepFn s inp).1 =
      IrqGlueState.ofQ (qIrqGlue.stepFn (IrqGlueState.toQ (bioStateIrqGlue s))
        (IrqGlueIn.toQ irqIn)).1 := hIrqP.2.1 rfl
  have hIrqS := qIrqGlue_step_spec (bioStateIrqGlue s) irqIn rfl
  have hEvEq := bioStateAggEvents_of_irqAclkInv hAclk
  have hm0 : (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 0 = m0 :=
    hSfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm1 : (bioStateMainSfr s).qdivIoIrq.irqmask.getD 0#32 1 = m1 :=
    hSfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hed : (bioStateMainSfr s).qdivIoIrq.irqEdge = ed :=
    hSfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨by rw [hSN]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨fun j => by dsimp only [bioStateCore]; rw [hCrN]; exact hCq.1 j,
     fun j => by
      dsimp only [bioStatePerCoreGlue]; rw [hPcN, ofQ_enSync_eq_pcEnSync]; exact hCq.2.1 j,
     by rw [hCN, hAclk.2.2.1]; exact hCdcK.1,
     by rw [hShKeep]; exact hAclk.2.2.2.1, by rw [hShKeep]; exact hAclk.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.1, by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.1, by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShKeep]; exact hAclk.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ?_, ?_⟩
  · rw [hIrqEq, hIrqS.1]; dsimp only [irqIn]; rw [hm0, hEvEq]
  · rw [hIrqEq, hIrqS.2.2.1]; dsimp only [irqIn]; simp only [hm1, hed, hEvEq]

private theorem qBioBdma_irq_aclk_step (s : BioBdmaState.qtype.interp) (dm : BitVec 192)
    (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32)
    (mx1 mx0 : BitVec 24) (hsv : BitVec 1) (hsp agg : BitVec 24)
    (hSfr : SfrIrqCfgRaw (bioSfr s) m0 m1 ed dm5)
    (hAclk : IrqAclkInv s mx1 mx0 hsv hsp agg) :
    let s' := (qBioBdma.stepFn s (mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec dm)).1
    bioSfr s' = bioSfr s ∧
    bioPclk s' = bioPclk s ∧
    IrqAclkInv s' (dmaReqM2Lo dm dm5) mx1 (BitVec.ofBool (mx0 != 0#24))
      (if mx0 != 0#24 then mx0 else 0#24) (agg ||| (if hsv != 0#1 then hsp else 0#24)) := by
  let inp := mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec dm
  obtain ⟨sfrIn, cdcIn, coresIn, shIn, hSRn, hSApb, hSAli, hSN, _, _, hCCa, hCPs, hCPl,
    hCEs, hCEc, hCFc, hCEsa, hCEca, hCPsa, hCPla, hCN, _, _, hCrCm, _, hCrEn, hCrSt, hPcSt,
    hCrN, hPcN, hShRn, hShDm, hShEv, hShEq, hShLt, hShGt, hShEsv, hShEsva, hShEcv, hShEcva,
    hShCsv, hShCcv, hShN, hPkN⟩ :=
    qBioBdma_irq_event_step_proj s inp rfl (mkIrqTraceIn_alias_idle 1#1 0#1 1#1 apbIdleRec dm)
  have hSfrStep := sfrBank_irq_apb_step (bioSfr s) sfrIn m0 m1 ed dm5 .idle hSRn hSAli
    hSfr (hSApb.trans (ApbSlaveIn.ofQ_toQ _))
  dsimp only at hSfrStep
  have hCdcZ : CdcZeroInputs cdcIn :=
    ⟨hCCa.trans hSfrStep.1, hCPs.trans hSfrStep.2.1, hCPl.trans hSfrStep.2.2.1,
     hCEs.trans hSfrStep.2.2.2.1, hCEc.trans hSfrStep.2.2.2.2.1, hCFc.trans hSfrStep.2.2.2.2.2.1,
     hCEsa.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCEca.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCPsa.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hCPla.trans hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hCdcK := qCdcL2pBank_default_keep cdcIn hCdcZ
  have hCdcOutDef : (qCdcL2pBank.stepFn (bioCdc s) cdcIn).2 =
      QType.default CdcL2pBankOut.qtype := by rw [hAclk.2.2.1]; exact hCdcK.2
  have hCq := stepCoresAndGlue4Fn_disabled_quiet coresIn (by rw [hCrSt]; exact hAclk.1) hCrCm
    (Or.inr ⟨by rw [hPcSt]; exact hAclk.2.1,
      Or.inr (Or.inr (hCrEn.trans hSfrStep.2.2.2.2.2.2.1))⟩)
  have hSh := sharedAclkGlue_dmareq_event_step (bioSh s) shIn
    ⟨by rw [hShEv]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShEv]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShEv]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShEv]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hShEv]; exact hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨by rw [hShEsv, hCdcOutDef]; rfl, by rw [hShEsva, hCdcOutDef]; rfl,
     by rw [hShEcv, hCdcOutDef]; rfl, by rw [hShEcva, hCdcOutDef]; rfl⟩
    ⟨hShCsv.trans hCq.2.2.1, hShCcv.trans hCq.2.2.2⟩
    ⟨hAclk.2.2.2.1, hAclk.2.2.2.2.1, hAclk.2.2.2.2.2.1⟩
  dsimp only [SharedEvStepRel] at hSh
  have hShEq' : bioSh (qBioBdma.stepFn s inp).1 = (qSharedAclkGlue.stepFn (bioSh s) shIn).1 := by
    rw [hShN]; rfl
  have hAggEq : shAgg (qSharedAclkGlue.stepFn (bioSh s) shIn).1 =
      agg ||| (if hsv != 0#1 then hsp else 0#24) := by
    let sh0 := bioSh s
    have h1 := hSh.2.2.2.2.2.2.2.2.2
    have e1 : qget(sh0.event.host_event_set_valid_p) = hsv := hAclk.2.2.2.2.2.2.2.2.2.1
    have e2 : qget(sh0.event.host_event_set_p) = hsp := hAclk.2.2.2.2.2.2.2.2.2.2.1
    have e3 : qget(sh0.event.host_event_clr_valid_p) = 0#1 := hAclk.2.2.2.2.2.2.2.2.2.2.2.1
    have e4 : qget(sh0.event.event_aggregator.q) = agg := hAclk.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [shAgg]
    rw [h1, hShRn]
    change (if 1#1 == 0#1 then 0#24 else
      let setV := if qget(sh0.event.host_event_set_valid_p) != 0#1 then
        qget(sh0.event.host_event_set_p) else 0#24
      let clrV := if qget(sh0.event.host_event_clr_valid_p) != 0#1 then
        qget(sh0.event.host_event_clr_p) else 0#24
      (qget(sh0.event.event_aggregator.q) &&& ~~~(clrV &&& ~~~setV)) ||| (setV &&& ~~~clrV)) = _
    rw [e1, e2, e3, e4]
    simp only [show (1#1 == 0#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      bv1_zero_ne_zero, BitVec.zero_and, show (~~~(0#24 : BitVec 24)) = BitVec.allOnes 24 from rfl,
      BitVec.and_allOnes]
  refine ⟨by rw [hSN]; rfl, hPkN rfl rfl,
    ⟨fun j => by dsimp only [bioStateCore]; rw [hCrN]; exact hCq.1 j,
     fun j => by
      dsimp only [bioStatePerCoreGlue]; rw [hPcN, ofQ_enSync_eq_pcEnSync]; exact hCq.2.1 j,
     by rw [hCN, hAclk.2.2.1]; exact hCdcK.1,
     by rw [hShEq']; exact hSh.1.trans (hShEq.trans hSfrStep.2.2.2.2.2.2.2.1),
     by rw [hShEq']; exact hSh.2.1.trans (hShLt.trans hSfrStep.2.2.2.2.2.2.2.2.1),
     by rw [hShEq']; exact hSh.2.2.1.trans (hShGt.trans hSfrStep.2.2.2.2.2.2.2.2.2.1),
     by rw [hShEq']; dsimp only [shMx1]
        rw [hSh.2.2.2.1, hShDm, hShEv, hSfrStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl,
     by rw [hShEq']; dsimp only [shMx0]; rw [hSh.2.2.2.2.1]; exact hAclk.2.2.2.2.2.2.1,
     by rw [hShEq']; exact hSh.2.2.2.2.2.1,
     by rw [hShEq']; dsimp only [shSetV]
        let sh0 := bioSh s
        have hM0 : qget(sh0.dmaReq.muxed_events_0) = mx0 := hAclk.2.2.2.2.2.2.2.1
        rw [hSh.2.2.2.2.2.2.1, hM0],
     by rw [hShEq']; dsimp only [shSetP]
        let sh0 := bioSh s
        have hM0 : qget(sh0.dmaReq.muxed_events_0) = mx0 := hAclk.2.2.2.2.2.2.2.1
        rw [hSh.2.2.2.2.2.2.2.1, hM0],
     by rw [hShEq']; exact hSh.2.2.2.2.2.2.2.2.1,
     by rw [hShEq']; exact hAggEq⟩⟩

private theorem bioBdma_stateAt_congr (s0 : BioBdmaState.qtype.interp)
    (tr1 tr2 : Nat → BioBdmaIn.qtype.interp) :
    ∀ n, (∀ t < n, tr1 t = tr2 t) → qBioBdma.stateAt s0 tr1 n = qBioBdma.stateAt s0 tr2 n
  | 0, _ => rfl
  | n + 1, h => by
    change (qBioBdma.stepFn (qBioBdma.stateAt s0 tr1 n) (tr1 n)).1 =
      (qBioBdma.stepFn (qBioBdma.stateAt s0 tr2 n) (tr2 n)).1
    rw [bioBdma_stateAt_congr s0 tr1 tr2 n (fun t ht => h t (by omega)), h n (by omega)]

private theorem bioStateIrqGlue_eq_of_bioPclk {s1 s2 : BioBdmaState.qtype.interp}
    (h : bioPclk s1 = bioPclk s2) : bioStateIrqGlue s1 = bioStateIrqGlue s2 := by
  dsimp only [bioStateIrqGlue]
  change IrqGlueState.ofQ (bioPclk s1).2.1 = IrqGlueState.ofQ (bioPclk s2).2.1
  rw [h]

private theorem outAt_irq_eq (s0 : BioBdmaState.qtype.interp)
    (tr : Nat → BioBdmaIn.qtype.interp) (n : Nat) :
    bioOutIrq (qBioBdma.outAt s0 tr n) = (bioStateIrqGlue (qBioBdma.stateAt s0 tr n)).irq :=
  (stepBioBdmaOf_irq_proj Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    (qBioBdma.stateAt s0 tr n) (tr n)).1

/-- Trace-indexed wrapper around `qBioBdma_irq_aclk_step` evaluating directly on `stateAt`. -/
private theorem qBioBdma_irq_aclk_at (s0 : BioBdmaState.qtype.interp)
    (tr : Nat → BioBdmaIn.qtype.interp) (n : Nat) (dm : BitVec 192)
    (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32)
    (mx1 mx0 : BitVec 24) (hsv : BitVec 1) (hsp agg : BitVec 24)
    (mx1' : BitVec 24) (hsv' : BitVec 1) (hsp' agg' : BitVec 24)
    (hTr : tr n = mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec dm)
    (hSfr : SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 tr n)) m0 m1 ed dm5)
    (hAclk : IrqAclkInv (qBioBdma.stateAt s0 tr n) mx1 mx0 hsv hsp agg)
    (hMx : dmaReqM2Lo dm dm5 = mx1')
    (hHv : BitVec.ofBool (mx0 != 0#24) = hsv')
    (hHp : (if mx0 != 0#24 then mx0 else 0#24) = hsp')
    (hAg : (agg ||| (if hsv != 0#1 then hsp else 0#24)) = agg') :
    SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 tr (n + 1))) m0 m1 ed dm5 ∧
    bioStateIrqGlue (qBioBdma.stateAt s0 tr (n + 1)) =
      bioStateIrqGlue (qBioBdma.stateAt s0 tr n) ∧
    IrqAclkInv (qBioBdma.stateAt s0 tr (n + 1)) mx1' mx1 hsv' hsp' agg' := by
  have hStep := qBioBdma_irq_aclk_step (qBioBdma.stateAt s0 tr n) dm m0 m1 ed dm5
    mx1 mx0 hsv hsp agg hSfr hAclk
  have hEq : qBioBdma.stateAt s0 tr (n + 1) =
      (qBioBdma.stepFn (qBioBdma.stateAt s0 tr n) (mkIrqTraceIn 1#1 0#1 1#1 apbIdleRec dm)).1 := by
    rw [← hTr]; rfl
  rw [hEq]
  refine ⟨by rw [hStep.1]; exact hSfr, bioStateIrqGlue_eq_of_bioPclk hStep.2.1, ?_⟩
  rw [← hMx, ← hHv, ← hHp, ← hAg]
  exact hStep.2.2

/-- Trace-indexed wrapper around `qBioBdma_irq_pclk_step` evaluating directly on `stateAt`. -/
private theorem qBioBdma_irq_pclk_at (s0 : BioBdmaState.qtype.interp)
    (tr : Nat → BioBdmaIn.qtype.interp) (n : Nat) (cmd : IrqApbCmd) (dm : BitVec 192)
    (m0 m1 : BitVec 32) (ed : BitVec 4) (dm5 : BitVec 32)
    (mx1 mx0 : BitVec 24) (hsv : BitVec 1) (hsp agg : BitVec 24)
    (hTr : tr n = mkIrqTraceIn 0#1 1#1 1#1 cmd.toApb dm)
    (hSfr : SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 tr n)) m0 m1 ed dm5)
    (hAclk : IrqAclkInv (qBioBdma.stateAt s0 tr n) mx1 mx0 hsv hsp agg) :
    let s' := qBioBdma.stateAt s0 tr (n + 1)
    let ev := qCat (0#8 : BitVec 8) agg
    let a0 := (m0 &&& ev) != 0#32
    let a1 := (m1 &&& ev) != 0#32
    let prev0 := (bioStateIrqGlue (qBioBdma.stateAt s0 tr n)).irq_agg_q.getLsbD 0
    SfrIrqCfgRaw (bioSfr s')
      (cmd.nextM0 m0) (cmd.nextM1 m1) (cmd.nextEd ed) (cmd.nextDm5 dm5) ∧
    IrqAclkInv s' mx1 mx0 hsv hsp agg ∧
    (bioStateIrqGlue s').irq_agg_q = BitVec.ofBool a0 ∧
    (bioStateIrqGlue s').irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) := by
  have hStep := qBioBdma_irq_pclk_step (qBioBdma.stateAt s0 tr n) cmd dm m0 m1 ed dm5
    mx1 mx0 hsv hsp agg hSfr hAclk
  have hEq : qBioBdma.stateAt s0 tr (n + 1) =
      (qBioBdma.stepFn (qBioBdma.stateAt s0 tr n) (mkIrqTraceIn 0#1 1#1 1#1 cmd.toApb dm)).1 := by
    rw [← hTr]; rfl
  dsimp only
  rw [hEq]
  exact hStep

/-- Trace-indexed wrapper around `qBioBdma_irq_reset_step_0` on `stateAt`. -/
private theorem qBioBdma_irq_reset_0_at (s0 : BioBdmaState.qtype.interp)
    (tr : Nat → BioBdmaIn.qtype.interp)
    (hTr : tr 0 = mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)
    (hC : ∀ j : Fin 4, CoreNoEventWr (bioStateCore s0 j)) :
    bioSfr (qBioBdma.stateAt s0 tr 1) = QType.default BioSfrBankState.qtype ∧
    (∀ j : Fin 4, CoreNoEventWr (bioStateCore (qBioBdma.stateAt s0 tr 1) j)) := by
  have hEq : qBioBdma.stateAt s0 tr 1 =
      (qBioBdma.stepFn s0 (mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)).1 := by
    rw [← hTr]; rfl
  rw [hEq]
  exact qBioBdma_irq_reset_step_0 s0 hC

/-- Trace-indexed wrapper around `qBioBdma_irq_reset_step_post` on `stateAt`. -/
private theorem qBioBdma_irq_reset_post_at (s0 : BioBdmaState.qtype.interp)
    (tr : Nat → BioBdmaIn.qtype.interp) (n d : Nat)
    (hTr : tr n = mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)
    (hDef : bioSfr (qBioBdma.stateAt s0 tr n) = QType.default BioSfrBankState.qtype)
    (hC : ∀ j : Fin 4, CoreNoEventWr (bioStateCore (qBioBdma.stateAt s0 tr n) j))
    (hFl : CdcBankFlush d (bioCdc (qBioBdma.stateAt s0 tr n))) :
    let s' := qBioBdma.stateAt s0 tr (n + 1)
    bioSfr s' = QType.default BioSfrBankState.qtype ∧
    (∀ j : Fin 4, CoreNoEventWr (bioStateCore s' j)) ∧
    (∀ j : Fin 4, (bioStatePerCoreGlue s' j).en_sync = 0#1) ∧
    CdcBankFlush (d + 1) (bioCdc s') ∧
    shEqMask (bioSh s') = 0#8 ∧ shLtMask (bioSh s') = 0#8 ∧ shGtMask (bioSh s') = 0#8 ∧
    shMx1 (bioSh s') = 0#24 ∧ shMx0 (bioSh s') = shMx1 (bioSh (qBioBdma.stateAt s0 tr n)) ∧
    (d = 2 →
      shEqMask (bioSh (qBioBdma.stateAt s0 tr n)) = 0#8 →
      shLtMask (bioSh (qBioBdma.stateAt s0 tr n)) = 0#8 →
      shGtMask (bioSh (qBioBdma.stateAt s0 tr n)) = 0#8 →
      shMx0 (bioSh (qBioBdma.stateAt s0 tr n)) = 0#24 →
      shEvHi (bioSh s') = 0#8 ∧ shSetV (bioSh s') = 0#1 ∧ shSetP (bioSh s') = 0#24 ∧
      shClrV (bioSh s') = 0#1 ∧ shAgg (bioSh s') = 0#24) := by
  have hEq : qBioBdma.stateAt s0 tr (n + 1) =
      (qBioBdma.stepFn (qBioBdma.stateAt s0 tr n)
        (mkIrqTraceIn 1#1 1#1 0#1 apbIdleRec 0#192)).1 := by
    rw [← hTr]; rfl
  dsimp only
  rw [hEq]
  exact qBioBdma_irq_reset_step_post (qBioBdma.stateAt s0 tr n) d hDef hC hFl

private theorem dmaReqM2Lo_1 : dmaReqM2Lo 0x1#192 0x0000_0101#32 = 0x1#24 := by decide
private theorem dmaReqM2Lo_0 : dmaReqM2Lo 0x0#192 0x0000_0101#32 = 0x0#24 := by decide
private theorem dmaReqM2Lo_101 : dmaReqM2Lo 0x101#192 0x0000_0101#32 = 0x3#24 := by decide

private theorem qCat_ev0 : qCat (0#8 : BitVec 8) 0x0#24 = 0x0#32 := by decide
private theorem qCat_ev1 : qCat (0#8 : BitVec 8) 0x1#24 = 0x1#32 := by decide
private theorem qCat_ev3 : qCat (0#8 : BitVec 8) 0x3#24 = 0x3#32 := by decide

private theorem qBioBdma_irq_reset_0_to_4 (s0 : BioBdmaState.qtype.interp)
    (hCores0 : ∀ j : Fin 4, CoreNoEventWr (bioStateCore s0 j)) :
    SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 irqBugTraceA 4)) 0#32 0#32 0#4 0#32 ∧
    IrqAclkInv (qBioBdma.stateAt s0 irqBugTraceA 4) 0#24 0#24 0#1 0#24 0#24 := by
  have h1 := qBioBdma_irq_reset_0_at s0 irqBugTraceA rfl hCores0
  have h2 := qBioBdma_irq_reset_post_at s0 irqBugTraceA 1 0 rfl h1.1 h1.2 (cdcBankFlush_zero _)
  have h3 := qBioBdma_irq_reset_post_at s0 irqBugTraceA 2 1 rfl h2.1 h2.2.1 h2.2.2.2.1
  have h4 := qBioBdma_irq_reset_post_at s0 irqBugTraceA 3 2 rfl h3.1 h3.2.1 h3.2.2.2.1
  have h4ev := h4.2.2.2.2.2.2.2.2.2 rfl h3.2.2.2.2.1 h3.2.2.2.2.2.1 h3.2.2.2.2.2.2.1
    (h3.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1)
  exact ⟨by rw [h4.1]; exact default_sfrIrqCfgRaw,
    ⟨h4.2.1, h4.2.2.1, cdcBankFlush_three_eq_default _ h4.2.2.2.1,
     h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1,
     h4.2.2.2.2.2.2.2.2.1.trans h3.2.2.2.2.2.2.2.1,
     h4ev.1, h4ev.2.1, h4ev.2.2.1, h4ev.2.2.2.1, h4ev.2.2.2.2⟩⟩

private theorem qBioBdma_irq_cfg_4_to_8 (s0 : BioBdmaState.qtype.interp)
    (hSfr4 : SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 irqBugTraceA 4)) 0#32 0#32 0#4 0#32)
    (hAclk4 : IrqAclkInv (qBioBdma.stateAt s0 irqBugTraceA 4) 0#24 0#24 0#1 0#24 0#24) :
    SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 irqBugTraceA 8))
      0x1#32 0x2#32 0b0010#4 0x0000_0101#32 ∧
    IrqAclkInv (qBioBdma.stateAt s0 irqBugTraceA 8) 0#24 0#24 0#1 0#24 0#24 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 8)).irq_agg_q = 0#1 := by
  have h5 := qBioBdma_irq_pclk_at s0 irqBugTraceA 4 .wrM0 0#192
    0#32 0#32 0#4 0#32 0#24 0#24 0#1 0#24 0#24 rfl hSfr4 hAclk4
  have h6 := qBioBdma_irq_pclk_at s0 irqBugTraceA 5 .wrM1 0#192
    0x1#32 0#32 0#4 0#32 0#24 0#24 0#1 0#24 0#24 rfl h5.1 h5.2.1
  have h7 := qBioBdma_irq_pclk_at s0 irqBugTraceA 6 .wrEd 0#192
    0x1#32 0x2#32 0#4 0#32 0#24 0#24 0#1 0#24 0#24 rfl h6.1 h6.2.1
  have h8 := qBioBdma_irq_pclk_at s0 irqBugTraceA 7 .wrDm5 0#192
    0x1#32 0x2#32 0b0010#4 0#32 0#24 0#24 0#1 0#24 0#24 rfl h7.1 h7.2.1
  exact ⟨h8.1, h8.2.1, h8.2.2.1.trans (by rw [qCat_ev0]; rfl)⟩

private theorem qBioBdma_irq_traceA_8_to_18 (s0 : BioBdmaState.qtype.interp)
    (hSfr8 : SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 irqBugTraceA 8))
      0x1#32 0x2#32 0b0010#4 0x0000_0101#32)
    (hAclk8 : IrqAclkInv (qBioBdma.stateAt s0 irqBugTraceA 8) 0#24 0#24 0#1 0#24 0#24)
    (hIrq8 : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 8)).irq_agg_q = 0#1) :
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 12) = 0x1#32 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq_agg_q = 1#1 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq.getLsbD 1 = false ∧
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 17) = 0x3#32 ∧
    (bioOutIrq (qBioBdma.outAt s0 irqBugTraceA 18)).getLsbD 1 = false := by
  have h9A := qBioBdma_irq_aclk_at s0 irqBugTraceA 8 0x1#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0x1#24 0#1 0#24 0#24 rfl hSfr8 hAclk8 dmaReqM2Lo_1 rfl rfl (by decide)
  have h10A := qBioBdma_irq_aclk_at s0 irqBugTraceA 9 0x1#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x1#24 0#24 0#1 0#24 0#24
    0x1#24 0#1 0#24 0#24 rfl h9A.1 h9A.2.2 dmaReqM2Lo_1 rfl rfl (by decide)
  have h11A := qBioBdma_irq_aclk_at s0 irqBugTraceA 10 0x1#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x1#24 0x1#24 0#1 0#24 0#24
    0x1#24 1#1 0x1#24 0#24 rfl h10A.1 h10A.2.2 dmaReqM2Lo_1 rfl rfl (by decide)
  have h12A := qBioBdma_irq_aclk_at s0 irqBugTraceA 11 0x1#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x1#24 0x1#24 1#1 0x1#24 0#24
    0x1#24 1#1 0x1#24 0x1#24 rfl h11A.1 h11A.2.2 dmaReqM2Lo_1 rfl rfl (by decide)
  have hIrq12A : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 12)).irq_agg_q = 0#1 := by
    rw [h12A.2.1, h11A.2.1, h10A.2.1, h9A.2.1]; exact hIrq8
  have hEv12A : bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 12) = 0x1#32 :=
    (bioStateAggEvents_of_irqAclkInv h12A.2.2).trans qCat_ev1
  have h13A := qBioBdma_irq_pclk_at s0 irqBugTraceA 12 .idle 0x1#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x1#24 0x1#24 1#1 0x1#24 0x1#24 rfl h12A.1 h12A.2.2
  have hIrqQ13A : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq_agg_q = 1#1 :=
    h13A.2.2.1.trans (by rw [qCat_ev1]; decide)
  have hIrq1_13A : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq.getLsbD 1 = false :=
    h13A.2.2.2.trans (by rw [qCat_ev1, hIrq12A]; decide)
  have h14A := qBioBdma_irq_aclk_at s0 irqBugTraceA 13 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x1#24 0x1#24 1#1 0x1#24 0x1#24
    0x3#24 1#1 0x1#24 0x1#24 rfl h13A.1 h13A.2.1 dmaReqM2Lo_101 rfl rfl (by decide)
  have h15A := qBioBdma_irq_aclk_at s0 irqBugTraceA 14 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x1#24 1#1 0x1#24 0x1#24
    0x3#24 1#1 0x1#24 0x1#24 rfl h14A.1 h14A.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have h16A := qBioBdma_irq_aclk_at s0 irqBugTraceA 15 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 1#1 0x1#24 0x1#24
    0x3#24 1#1 0x3#24 0x1#24 rfl h15A.1 h15A.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have h17A := qBioBdma_irq_aclk_at s0 irqBugTraceA 16 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 1#1 0x3#24 0x1#24
    0x3#24 1#1 0x3#24 0x3#24 rfl h16A.1 h16A.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have hIrq17A : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 17)).irq_agg_q = 1#1 := by
    rw [h17A.2.1, h16A.2.1, h15A.2.1, h14A.2.1]; exact hIrqQ13A
  have hEv17A : bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 17) = 0x3#32 :=
    (bioStateAggEvents_of_irqAclkInv h17A.2.2).trans qCat_ev3
  have h18A := qBioBdma_irq_pclk_at s0 irqBugTraceA 17 .idle 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 1#1 0x3#24 0x3#24 rfl h17A.1 h17A.2.2
  have hOut18A : (bioOutIrq (qBioBdma.outAt s0 irqBugTraceA 18)).getLsbD 1 = false := by
    rw [outAt_irq_eq, h18A.2.2.2, qCat_ev3, hIrq17A]; decide
  exact ⟨hEv12A, hIrqQ13A, hIrq1_13A, hEv17A, hOut18A⟩

private theorem qBioBdma_irq_traceB_8_to_18 (s0 : BioBdmaState.qtype.interp)
    (hSfr8B : SfrIrqCfgRaw (bioSfr (qBioBdma.stateAt s0 irqBugTraceB 8))
      0x1#32 0x2#32 0b0010#4 0x0000_0101#32)
    (hAclk8B : IrqAclkInv (qBioBdma.stateAt s0 irqBugTraceB 8) 0#24 0#24 0#1 0#24 0#24) :
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 12) = 0x0#32 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceB 13)).irq_agg_q = 0#1 ∧
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 17) = 0x3#32 ∧
    (bioOutIrq (qBioBdma.outAt s0 irqBugTraceB 18)).getLsbD 1 = true := by
  have h9B := qBioBdma_irq_aclk_at s0 irqBugTraceB 8 0x0#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0#24 0#1 0#24 0#24 rfl hSfr8B hAclk8B dmaReqM2Lo_0 rfl rfl (by decide)
  have h10B := qBioBdma_irq_aclk_at s0 irqBugTraceB 9 0x0#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0#24 0#1 0#24 0#24 rfl h9B.1 h9B.2.2 dmaReqM2Lo_0 rfl rfl (by decide)
  have h11B := qBioBdma_irq_aclk_at s0 irqBugTraceB 10 0x0#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0#24 0#1 0#24 0#24 rfl h10B.1 h10B.2.2 dmaReqM2Lo_0 rfl rfl (by decide)
  have h12B := qBioBdma_irq_aclk_at s0 irqBugTraceB 11 0x0#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0#24 0#1 0#24 0#24 rfl h11B.1 h11B.2.2 dmaReqM2Lo_0 rfl rfl (by decide)
  have hEv12B : bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 12) = 0x0#32 :=
    (bioStateAggEvents_of_irqAclkInv h12B.2.2).trans qCat_ev0
  have h13B := qBioBdma_irq_pclk_at s0 irqBugTraceB 12 .idle 0x0#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24 rfl h12B.1 h12B.2.2
  have hIrqQ13B : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceB 13)).irq_agg_q = 0#1 :=
    h13B.2.2.1.trans (by rw [qCat_ev0]; decide)
  have h14B := qBioBdma_irq_aclk_at s0 irqBugTraceB 13 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0#24 0#24 0#1 0#24 0#24
    0x3#24 0#1 0#24 0#24 rfl h13B.1 h13B.2.1 dmaReqM2Lo_101 rfl rfl (by decide)
  have h15B := qBioBdma_irq_aclk_at s0 irqBugTraceB 14 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0#24 0#1 0#24 0#24
    0x3#24 0#1 0#24 0#24 rfl h14B.1 h14B.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have h16B := qBioBdma_irq_aclk_at s0 irqBugTraceB 15 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 0#1 0#24 0#24
    0x3#24 1#1 0x3#24 0#24 rfl h15B.1 h15B.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have h17B := qBioBdma_irq_aclk_at s0 irqBugTraceB 16 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 1#1 0x3#24 0#24
    0x3#24 1#1 0x3#24 0x3#24 rfl h16B.1 h16B.2.2 dmaReqM2Lo_101 rfl rfl (by decide)
  have hIrq17B : (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceB 17)).irq_agg_q = 0#1 := by
    rw [h17B.2.1, h16B.2.1, h15B.2.1, h14B.2.1]; exact hIrqQ13B
  have hEv17B : bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 17) = 0x3#32 :=
    (bioStateAggEvents_of_irqAclkInv h17B.2.2).trans qCat_ev3
  have h18B := qBioBdma_irq_pclk_at s0 irqBugTraceB 17 .idle 0x101#192
    0x1#32 0x2#32 0b0010#4 0x0000_0101#32 0x3#24 0x3#24 1#1 0x3#24 0x3#24 rfl h17B.1 h17B.2.2
  have hOut18B : (bioOutIrq (qBioBdma.outAt s0 irqBugTraceB 18)).getLsbD 1 = true := by
    rw [outAt_irq_eq, h18B.2.2.2, qCat_ev3, hIrq17B]; decide
  exact ⟨hEv12B, hIrqQ13B, hEv17B, hOut18B⟩

private theorem irqBugTrace_agree_lt_8 (t : Nat) (ht : t < 8) :
    irqBugTraceB t = irqBugTraceA t := by
  simp only [irqBugTraceA, irqBugTraceB, irqBugTraceOf, ht, ↓reduceIte]

private theorem irq_state_cast {P : BioBdmaState.qtype.interp → Prop}
    {s1 s2 : BioBdmaState.qtype.interp} (h : s1 = s2) (hp : P s2) : P s1 :=
  h ▸ hp

/-! ## 4. Main Theorem: Genuine Clocked From-Reset Silicon IRQ Bug Witness (`<= std3`) -/

/-- **Genuine Clocked From-Reset Silicon IRQ Bug Witness (`qBioBdma_irq_bug_from_reset`,
`<= std3`):** Starting from ANY `11,849`-FF `qBioBdma` state `s0` with non-event-writing cores
(`∀ j, CoreNoEventWr (bioStateCore s0 j)`, e.g. `QType.default BioBdmaState.qtype`), executing
18 genuine clocked `qBioBdma.stepFn` cycles along `irqBugTraceA` vs `irqBugTraceB` from hardware
reset (`reset_n = 0#1`) with **zero state splicing (`qupd`)** proves:
- **Trace A (buggy suppression):** `aggEvents` reaches `0x1#32` at cycle `12`, latches
  `irq_agg_q = 1#1` (`irq[1] = false`) at cycle `13`, reaches `aggEvents = 0x3#32` at cycle `17`,
  and drives top-level **`(bioOutIrq (qBioBdma.outAt s0 irqBugTraceA 18)).getLsbD 1 = false`**!
- **Trace B (contrast):** `aggEvents = 0x0#32` at cycle `12`, keeps `irq_agg_q = 0#1` at cycle `13`,
  reaches `aggEvents = 0x3#32` at cycle `17`, and drives top-level
  **`(bioOutIrq (qBioBdma.outAt s0 irqBugTraceB 18)).getLsbD 1 = true`**! -/
theorem qBioBdma_irq_bug_from_reset (s0 : BioBdmaState.qtype.interp)
    (hCores0 : ∀ j : Fin 4, CoreNoEventWr (bioStateCore s0 j)) :
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 12) = 0x1#32 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq_agg_q = 1#1 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceA 13)).irq.getLsbD 1 = false ∧
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceA 17) = 0x3#32 ∧
    (bioOutIrq (qBioBdma.outAt s0 irqBugTraceA 18)).getLsbD 1 = false ∧
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 12) = 0x0#32 ∧
    (bioStateIrqGlue (qBioBdma.stateAt s0 irqBugTraceB 13)).irq_agg_q = 0#1 ∧
    bioStateAggEvents (qBioBdma.stateAt s0 irqBugTraceB 17) = 0x3#32 ∧
    (bioOutIrq (qBioBdma.outAt s0 irqBugTraceB 18)).getLsbD 1 = true := by
  have h4 := qBioBdma_irq_reset_0_to_4 s0 hCores0
  have h8 := qBioBdma_irq_cfg_4_to_8 s0 h4.1 h4.2
  have hA := qBioBdma_irq_traceA_8_to_18 s0 h8.1 h8.2.1 h8.2.2
  have hAB8 : qBioBdma.stateAt s0 irqBugTraceB 8 = qBioBdma.stateAt s0 irqBugTraceA 8 :=
    bioBdma_stateAt_congr s0 irqBugTraceB irqBugTraceA 8 irqBugTrace_agree_lt_8
  have hB := qBioBdma_irq_traceB_8_to_18 s0
    (irq_state_cast (P := fun st => SfrIrqCfgRaw (bioSfr st) 0x1#32 0x2#32 0b0010#4 0x0000_0101#32)
      hAB8 h8.1)
    (irq_state_cast (P := fun st => IrqAclkInv st 0#24 0#24 0#1 0#24 0#24) hAB8 h8.2.1)
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.qBioBdma_irq_bug_from_reset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBioBdma_irq_bug_from_reset

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
