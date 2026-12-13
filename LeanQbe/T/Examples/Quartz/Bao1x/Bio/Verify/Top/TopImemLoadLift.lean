/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopBdmaProj
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiLeaf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopIrqTraceLeaf
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Top-Level Closed-Loop Disabled-Core IMEM Program Load, Readback & SFR `CTRL` Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemLoadLift`)

Lifts `ImemSecurity.imem_disabled_core_program_load_and_readback` directly onto the real
`11,849`-FF closed-loop `stepBioBdmaClosedLoop` (`qBioBdma ⊗ BioRams4`), together with an
input-driven `sfr_ctrl.regularBits` preservation lemma used by active-clock closed-loop proofs:

1. `stepBioBdmaClosedLoop_sfrCtrl_preserved`: when `reset_n = 1#1` and either `tick_pclk = 0#1`
   or `apbs.psel = 0#1`, `sfrBank.main.coreFifo.ctrl.regularBits` is preserved across active-clock
   `stepBioBdmaClosedLoop` cycles.
2. `stepBioBdmaClosedLoop_imem_disabled_load_readback`: over 9 active-`aclk` cycles of
   `runBioBdmaClosedLoop` (`cmatpg = 0#1, cmbist = 0#1, reset_n = 1#1, apbs.psel = 0#1`) with core
   `j : Fin 4` disabled (`en_sync[j] = 0#1`, `sfr_ctrl.en[j] = 0#1`) and quiescent host IMEM APB
   synchronizers:
   - Core `j` remains disabled across all 9 cycles (`core_clk_count = 0#30`, `cores[j]` frozen when
     `a_restart[j] = 0#1`).
   - Holding a host APB write `(paddr, w)` on `apbs_imem[j]` across cycles `0, 1` followed by idle
     cycles `2, 3` commits exact word `w` into `(rams j).mem (paddr[11:2])` at cycle `4`, preserves
     all other `1,023` words of `rams j`, and deasserts `host_mem_wr_stb`.
   - Holding a subsequent host APB read at `paddr` across cycles `4, 5, 6` (with higher-priority
     ports `k < j` idle at cycle `6`) returns `w` on `(rams j).q` at cycle `7`,
     `host_mem_rdata_capture` at cycle `8`, and top-level `apbx_imem[j]` (`prdata = w`,
     `pready = 1#1`, `pslverr = 0#1`) at cycle `9`.
3. `stepBioBdmaClosedLoop_imem_disabled_load_witness`: concrete active-clock (`allActive`) witness
   loading and reading back `0xDEADBEEF#32` at word `42#10` (`paddr = 0x0a8#12`) on core `0`.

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity

public section

/-! ## 1. Typed Projections & `sfr_ctrl.regularBits` Idle Preservation (`<= std3`) -/

/-- Decoded `host_mem_rdata` register inside `BioBdmaState.sharedAclkGlue.hostRdata`. -/
@[expose] def bioStateHostMemRdata (st : BioBdmaState.qtype.interp) : BitVec 32 :=
  qget(st.sharedAclkGlue.hostRdata.host_mem_rdata)

/-- Decoded `ApbSlaveOut` on host IMEM port `k : Fin 4` (`apbx_imem[k]`). -/
@[expose] def bioOutApbxImem (o : BioBdmaOut.qtype.interp) (k : Fin 4) : ApbSlaveOut :=
  ApbSlaveOut.ofQ (qget(o.apbx_imem).getD (QType.default ApbSlaveOut.qtype) k.val)

/-- Decoded `ApbSlaveIn` on closed-loop host IMEM port `k : Fin 4` (`apbs_imem[k]`). -/
@[expose] def bioClosedInApbImem (inp : BioBdmaClosedLoopIn) (k : Fin 4) : ApbSlaveIn :=
  ApbSlaveIn.ofQ (inp.apbs_imem.getD (QType.default ApbSlaveIn.qtype) k.val)

private theorem bioSfrBank_ctrl_preserved_of_apb_idle
    (st : BioSfrBankState.qtype.interp) (inp : BioSfrBankIn.qtype.interp)
    (hRstN : qget(inp.resetn) = 1#1) (hPsel : qget(inp.apbs.psel) = 0#1) :
    (MainSfrState.ofQ (qBioSfrBank.stepFn st inp).1.1).coreFifo.ctrl.regularBits =
      (MainSfrState.ofQ st.1).coreFifo.ctrl.regularBits := by
  rw [bioSfrBank_stepFn_raw]
  have hMainEq :
      MainSfrState.ofQ
        (BioSfrBankState.toQ
          (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).1).1 =
        (pureBioSfrBankStep (BioSfrBankState.ofQ st) (BioSfrBankIn.ofQ inp)).1.main :=
    MainSfrState.ofQ_toQ _
  rw [hMainEq]
  dsimp only [pureBioSfrBankStep, pureMainSfrStep, pureMainCoreFifoStep, updAc2r, updReg, isApbWr]
  have hr : (BioSfrBankIn.ofQ inp).resetn = 1#1 := hRstN
  have hp : (BioSfrBankIn.ofQ inp).apbs.psel = 0#1 := hPsel
  rw [hr, hp]
  simp only [BitVec.reduceBEq, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  rfl

/-- **Top-Level `sfr_ctrl.regularBits` Preservation on Idle Main APB (`<= std3`):**
Whenever `reset_n = 1#1` and either `tick_pclk = 0#1` or `apbs.psel = 0#1`,
`sfrBank.main.coreFifo.ctrl.regularBits` is preserved across `qBioBdma.stepFn`. -/
theorem stepBioBdma_sfrCtrl_preserved
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp)
    (hRstN : qget(inp.func.reset_n) = 1#1)
    (hKeep : qget(inp.ticks.tick_pclk) = 0#1 ∨ qget(inp.func.apbs.psel) = 0#1) :
    (bioStateMainSfr (qBioBdma.stepFn st inp).1).coreFifo.ctrl.regularBits =
      (bioStateMainSfr st).coreFifo.ctrl.regularBits := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    (bioStateMainSfr res.1).coreFifo.ctrl.regularBits =
      (bioStateMainSfr st).coreFifo.ctrl.regularBits)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qSL fun _ => qLet fun tkP hTkP => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN' => qLet fun rst hRst =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qFst fun sfrRun hSfrRun => qSL fun _ => qLet fun sfrN hSfrN => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkP : tkP = qget(inp.ticks.tick_pclk) := hTkP; clear hTkP; subst tkP
  have eRstN : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  have eRst : rst = 0#1 := hRst; clear hRst; subst rst
  have hSfrInF : qget(sfrIn.resetn) = 1#1 ∧ qget(sfrIn.apbs.psel) = qget(inp.func.apbs.psel) := by
    rw [hSfrIn]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize BioSfrBankIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp, bioStateMainSfr]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change (MainSfrState.ofQ sfrN.1).coreFifo.ctrl.regularBits =
    (MainSfrState.ofQ qget(st.sfrBank).1).coreFifo.ctrl.regularBits
  have eSfrN : sfrN = (if qget(inp.ticks.tick_pclk) != 0#1 then sfrRun else qget(st.sfrBank)) := by
    rw [hSfrN]; rfl
  rw [eSfrN]
  rcases hKeep with hTk0 | hPs0
  · rw [hTk0]; rfl
  · cases (qget(inp.ticks.tick_pclk) != 0#1)
    · rfl
    · simp only [↓reduceIte]
      rw [hSfrRun, hSfrTup]
      exact bioSfrBank_ctrl_preserved_of_apb_idle qget(st.sfrBank) sfrIn hSfrInF.1
        (hSfrInF.2.trans hPs0)

/-- Closed-loop `sfr_ctrl.regularBits` preservation on `stepBioBdmaClosedLoop` (`<= std3`). -/
theorem stepBioBdmaClosedLoop_sfrCtrl_preserved
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn)
    (hRstN : inp.reset_n = 1#1)
    (hKeep : qget(inp.ticks.tick_pclk) = 0#1 ∨ qget(inp.apbs.psel) = 0#1) :
    (bioStateMainSfr (stepBioBdmaClosedLoop st inp).1.chip).coreFifo.ctrl.regularBits =
      (bioStateMainSfr st.chip).coreFifo.ctrl.regularBits :=
  stepBioBdma_sfrCtrl_preserved st.chip (feedBioRams4 st.rams inp) hRstN hKeep

/-! ## 2. Leaf O(N) Projections for `PerCoreGlue`, `HostMemRdataMux`, & `PclkGlue` -/

private def pcHostRdBit (p : PerCoreGlueState) : BitVec 1 :=
  p.psel_sync1 &&& (BitVec.ofBool (p.pwrite_sync1 == 0#1) &&& p.penable_sync1)

private structure PcSyncStep (pc pc' : PerCoreGlueState) (apb : ApbSlaveIn)
    (rbq : BitVec 32) (rstN ctrlBit : BitVec 1) : Prop where
  ps0   : pc'.psel_sync0 = apb.psel
  ps1   : pc'.psel_sync1 = pc.psel_sync0
  pw0   : pc'.pwrite_sync0 = apb.pwrite
  pw1   : pc'.pwrite_sync1 = pc.pwrite_sync0
  pe0   : pc'.penable_sync0 = apb.penable
  pe1   : pc'.penable_sync1 = pc.penable_sync0
  wd0   : pc'.host_mem_wdata_sync0 = apb.pwdata
  wd1   : pc'.host_mem_wdata_sync1 = pc.host_mem_wdata_sync0
  ad0   : pc'.host_mem_addr_sync0 = apb.paddr.extractLsb' 2 10
  ad1   : pc'.host_mem_addr_sync1 = pc.host_mem_addr_sync0
  hwr   : pc'.host_mem_wr = (pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1))
  stb   : pc'.host_mem_wr_stb =
          ((pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1)) &&&
            BitVec.ofBool (pc.host_mem_wr == 0#1))
  wdat  : pc'.host_mem_wdata =
          (if ((pc.psel_sync1 &&& (pc.pwrite_sync1 &&& pc.penable_sync1)) &&&
                BitVec.ofBool (pc.host_mem_wr == 0#1)) != 0#1
           then pc.host_mem_wdata_sync1 else pc.host_mem_wdata)
  cap   : pc'.host_mem_rdata_capture = rbq
  enDis : pc.en_sync = 0#1 → (rstN = 0#1 ∨ ctrlBit = 0#1) → pc'.en_sync = 0#1
  clk0  : pc.en_sync = 0#1 → pc'.core_clk_count = 0#30

private theorem perCoreGlue_hostRd_out (p : PerCoreGlueState) (i : PerCoreGlueIn) :
    let _o := (qPerCoreGlue.stepFn p.toQ i.toQ).2
    qget(_o.host_mem_rd) = pcHostRdBit p ∧
    qget(_o.host_mem_rdata_capture) = p.host_mem_rdata_capture :=
  ⟨rfl, rfl⟩

private theorem perCoreGlue_sync_step_fields (p : PerCoreGlueState) (i : PerCoreGlueIn) :
    let p' := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn p.toQ i.toQ).1
    PcSyncStep p p'
      { psel := i.apbs_imem_psel, paddr := i.apbs_imem_paddr, penable := i.apbs_imem_penable,
        pwrite := i.apbs_imem_pwrite, pwdata := i.apbs_imem_pwdata }
      i.ram_rd_data i.reset_n i.en := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro hDis hMode
    change (if BitVec.ofBool (i.reset_n == 0#1) != 0#1 then 0#1
      else if i.ctl_action_sync != 0#1 then i.en else p.en_sync) = 0#1
    rcases hMode with hR0 | hE0
    · rw [hR0]; rfl
    · rw [hE0, hDis]
      cases (BitVec.ofBool (i.reset_n == 0#1) != 0#1) <;>
        cases (i.ctl_action_sync != 0#1) <;> rfl
  · intro h0
    change (if BitVec.ofBool (p.en_sync == 0#1) != 0#1 then 0#30 else p.core_clk_count + 1#30) =
      0#30
    rw [h0]; rfl

private theorem pclkGlue_apbx_imem_out (st : PclkGlueState.qtype.interp)
    (inp : PclkGlueIn.qtype.interp) :
    let _o := (qPclkGlue.stepFn st inp).2
    qget(_o.apbx_imem_prdata) = qget(inp.host_mem_rdata) ∧
    qget(_o.apbx_imem_pready) = 0xf#4 ∧
    qget(_o.apbx_imem_pslverr) = 0x0#4 := by
  rcases st with ⟨⟨_, _, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨rfl, rfl, rfl⟩

private theorem sharedAclkGlue_hostRdata_next (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp) :
    qget((qSharedAclkGlue.stepFn st inp).1 .hostRdata) =
      (qHostMemRdataMux.stepFn qget(st.hostRdata)
        (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ())).1 := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp =>
    qget(res.1 .hostRdata) =
      (qHostMemRdataMux.stepFn qget(st.hostRdata)
        (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ())).1)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun rdI hRdI => qLet fun rdT hRdT => qFst fun rdN hRdN => qSL fun _ =>
    qSB fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qBind fun stN hStN => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eRdI : rdI = (qget(inp.host_mem_rd), qget(inp.host_mem_rdata_capture), ()) := by
    rw [hRdI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize HostMemRdataIn.qtype.default = d; rcases d with ⟨_, _, ⟨⟩⟩; rfl
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStN]
  generalize SharedAclkGlueState.qtype.default = dS; rcases dS with ⟨_, _, _, _, _, _, ⟨⟩⟩
  change rdN = _
  rw [hRdN, hRdT, eRdI]; rfl

private theorem hostMemRdataMux_select (st : HostMemRdataState.qtype.interp)
    (rd : BitVec 4) (c0 c1 c2 c3 : BitVec 32) :
    let nxt := (qHostMemRdataMux.stepFn st
      (rd, QVec.cons c0 (QVec.cons c1 (QVec.cons c2 (QVec.cons c3 .nil))), ())).1
    nxt.1 =
      if rd.extractLsb' 0 1 != 0#1 then c0
      else if rd.extractLsb' 1 1 != 0#1 then c1
      else if rd.extractLsb' 2 1 != 0#1 then c2
      else if rd.extractLsb' 3 1 != 0#1 then c3
      else st.1 := by
  rcases st with ⟨cur, ⟨⟩⟩
  rfl

/-! ## 3. Top-Level `qBioBdma` & `stepBioBdmaClosedLoop` Single-Step IMEM Load Projections -/

private theorem coreSliceSpecOf_imemLoad_slice
    (fCore : PicoRv32State.qtype.interp → PicoRv32In.qtype.interp →
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1) :
    let res := coreSliceSpecOf fCore sIn
    let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
    let pc' := PerCoreGlueState.ofQ res.2.1
    let apb := ApbSlaveIn.ofQ qget(sIn.apbs_imem)
    PcSyncStep pc pc' apb qget(sIn.imem_rb_q) qget(sIn.reset_n) qget(sIn.en) ∧
    qget(res.pcGlueOut.host_mem_rd) = pcHostRdBit pc ∧
    qget(res.pcGlueOut.host_mem_rdata_capture) = pc.host_mem_rdata_capture := by
  dsimp only [coreSliceSpecOf, coreSliceOfSteps]
  rw [hTkA, hCm]
  simp only [bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte]
  let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
  let cOut : PicoRv32Out.qtype.interp :=
    (fCore qget(sIn.coreSt)
      ((BitVec.ofBool (qget(sIn.a_restart) == 0#1) &&& qget(sIn.reset_n)) ||| 0#1,
       if qget(sIn.pcGlueSt.ext_addr) != 0#1 then
         qget(sIn.dma_ready) &&& BitVec.ofBool (qget(sIn.dma_owner) == qget(sIn.core_id))
       else qget(sIn.pcGlueSt.mem_valid_d) &&&
         (BitVec.ofBool (qget(sIn.pcGlueSt.dead_cycle) == 0#1) &&&
           qget(sIn.coreSt.core.mem.mem_valid)),
       if qget(sIn.pcGlueSt.ext_addr) != 0#1 then qget(sIn.dma_rdata) else qget(sIn.imem_rb_q),
       qget(sIn.regfifo_rdata_0), qget(sIn.regfifo_rdata_1),
       qget(sIn.regfifo_rdata_2), qget(sIn.regfifo_rdata_3),
       qget(sIn.gpio_in_maybe_snapped), qget(sIn.aggregated_events),
       qget(sIn.core_id), qget(sIn.pcGlueSt.core_clk_count), ())).2
  let pcInRaw : PerCoreGlueIn.qtype.interp :=
    (qget(sIn.core_id), qget(sIn.reset_n), 0#1, qget(sIn.ctl_action_sync),
     qget(sIn.en), qget(sIn.clkdiv_restart), qget(sIn.a_restart), qget(sIn.use_extclk_aclk),
     qget(sIn.extclk_gpio_aclk), qget(sIn.gpio_in_sync1), qget(sIn.penable),
     qget(cOut.quanta_halt), qget(cOut.regfifo_rd), qget(cOut.regfifo_wr),
     qget(sIn.regfifo_readable), qget(sIn.regfifo_writable), qget(cOut.stalling_for_event),
     qget(sIn.apbs_imem.psel), qget(sIn.apbs_imem.pwrite), qget(sIn.apbs_imem.penable),
     qget(sIn.apbs_imem.paddr), qget(sIn.apbs_imem.pwdata),
     qget(cOut.mem_valid), qget(cOut.mem_addr), qget(cOut.mem_wdata), qget(cOut.mem_wstrb),
     qget(cOut.mem_la_addr), qget(sIn.imem_rb_q),
     qget(sIn.dma_ready), qget(sIn.dma_owner), qget(sIn.dma_rdata), ())
  have hS := perCoreGlue_sync_step_fields pc (PerCoreGlueIn.ofQ pcInRaw)
  have hO := perCoreGlue_hostRd_out pc (PerCoreGlueIn.ofQ pcInRaw)
  rw [PerCoreGlueState.toQ_ofQ, PerCoreGlueIn.toQ_ofQ] at hS hO
  exact ⟨hS, hO.1, hO.2⟩

private theorem stepCoreSliceFn_imemLoad_slice (sIn : CoreSliceIn.qtype.interp)
    (hTkA : qget(sIn.tick_aclk) = 1#1) (hCm : qget(sIn.cmatpg) = 0#1) :
    let res := evalQFns stepCoreSliceFn sIn
    let pc := PerCoreGlueState.ofQ qget(sIn.pcGlueSt)
    let pc' := PerCoreGlueState.ofQ res.2.1
    let apb := ApbSlaveIn.ofQ qget(sIn.apbs_imem)
    PcSyncStep pc pc' apb qget(sIn.imem_rb_q) qget(sIn.reset_n) qget(sIn.en) ∧
    qget(res.pcGlueOut.host_mem_rd) = pcHostRdBit pc ∧
    qget(res.pcGlueOut.host_mem_rdata_capture) = pc.host_mem_rdata_capture := by
  dsimp only
  rw [stepCoreSliceFn_eq_spec]
  exact coreSliceSpecOf_imemLoad_slice qPicoRv32.stepFn sIn hTkA hCm

/-- Single-step top-level projection of `qBioBdma` onto `apbx_imem[k]` (`<= std3`):
for every state `st`, input `inp`, and port `k : Fin 4`, `apbx_imem[k]` returns the Moore
register `hostRdata.host_mem_rdata` with `pready = 1#1` and `pslverr = 0#1`. -/
theorem stepBioBdma_apbx_imem_out
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) (k : Fin 4) :
    bioOutApbxImem (qBioBdma.stepFn st inp).2 k =
      { prdata := bioStateHostMemRdata st, pready := 1#1, pslverr := 0#1 } := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    bioOutApbxImem res.2 k =
      { prdata := bioStateHostMemRdata st, pready := 1#1, pslverr := 0#1 })
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun _ _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pkIn hPkIn => qLet fun pkTup hPkTup =>
    qSL fun _ => qSnd fun pkOut hPkOut => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qBind fun apbxImem hApbxImem => qBind fun out hOut => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have hPkRdata : qget(pkIn.host_mem_rdata) = bioStateHostMemRdata st := by
    rw [hPkIn]; dsimp only [QEExpr.interp, QExpr.interp, bioStateHostMemRdata]
    generalize PclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have hPkO : pkOut = (qPclkGlue.stepFn qget(st.pclkGlue) pkIn).2 := by rw [hPkOut, hPkTup]; rfl
  have hOutP := pclkGlue_apbx_imem_out qget(st.pclkGlue) pkIn
  have hPd : qget(pkOut.apbx_imem_prdata) = bioStateHostMemRdata st := by
    rw [hPkO]; exact hOutP.1.trans hPkRdata
  have hPr : qget(pkOut.apbx_imem_pready) = 0xf#4 := by rw [hPkO]; exact hOutP.2.1
  have hPs : qget(pkOut.apbx_imem_pslverr) = 0x0#4 := by rw [hPkO]; exact hOutP.2.2
  dsimp only [QEExpr.interp, QExpr.interp, bioOutApbxImem]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change ApbSlaveOut.ofQ (apbxImem.getD (QType.default ApbSlaveOut.qtype) k.val) = _
  rw [hApbxImem]
  dsimp only [QEExpr.interp, QExpr.interp]
  rcases k with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    change ({ prdata := qget(pkOut.apbx_imem_prdata),
              pready := qget(pkOut.apbx_imem_pready).extractLsb' _ 1,
              pslverr := qget(pkOut.apbx_imem_pslverr).extractLsb' _ 1 } : ApbSlaveOut) = _
    rw [hPd, hPr, hPs]; rfl

private theorem pcSyncStep_fin4 (P : Fin 4 → PerCoreGlueState.qtype.interp → Prop)
    (p0 p1 p2 p3 : PerCoreGlueState.qtype.interp)
    (h0 : P 0 p0) (h1 : P 1 p1) (h2 : P 2 p2) (h3 : P 3 p3) (j : Fin 4) :
    P j ((QVec.cons p0 (QVec.cons p1 (QVec.cons p2 (QVec.cons p3 .nil)))).getD
      (QType.default PerCoreGlueState.qtype) j.val) := by
  rcases j with ⟨nj, hnj⟩
  match nj, hnj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem qBioBdma_imemLoad_step_proj
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1) (hCm : qget(inp.func.cmatpg) = 0#1) :
    let st' := (qBioBdma.stepFn st inp).1
    (∀ j : Fin 4,
      PcSyncStep (bioStatePerCoreGlue st j) (bioStatePerCoreGlue st' j)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) j.val))
        (qget(inp.func.imem_rb_q).getD 0#32 j.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    bioStateHostMemRdata st' =
      (if pcHostRdBit (bioStatePerCoreGlue st 0) != 0#1 then
         (bioStatePerCoreGlue st 0).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 1) != 0#1 then
         (bioStatePerCoreGlue st 1).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 2) != 0#1 then
         (bioStatePerCoreGlue st 2).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 3) != 0#1 then
         (bioStatePerCoreGlue st 3).host_mem_rdata_capture
       else bioStateHostMemRdata st) := by
  dsimp only [QSeqModule.stepFn, qBioBdma, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let st' := res.1
    (∀ j : Fin 4,
      PcSyncStep (bioStatePerCoreGlue st j) (bioStatePerCoreGlue st' j)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) j.val))
        (qget(inp.func.imem_rb_q).getD 0#32 j.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    bioStateHostMemRdata st' =
      (if pcHostRdBit (bioStatePerCoreGlue st 0) != 0#1 then
         (bioStatePerCoreGlue st 0).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 1) != 0#1 then
         (bioStatePerCoreGlue st 1).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 2) != 0#1 then
         (bioStatePerCoreGlue st 2).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st 3) != 0#1 then
         (bioStatePerCoreGlue st 3).host_mem_rdata_capture
       else bioStateHostMemRdata st))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA' => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun rstN hRstN => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qBind fun shIn hShIn => qLet fun shTup hShTup =>
    qFst fun shRun hShRun => qSL fun _ => qLet fun shN hShN => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eTks : tks = qget(inp.ticks) := hTks; clear hTks; subst tks
  have eF : f = qget(inp.func) := hF; clear hF; subst f
  have eTkA : tkA = 1#1 := hTkA'.trans hTkA; clear hTkA'; subst tkA
  have eRstN : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  have hSmEn : qget(sm.en) = (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' 0 4 := by
    have hM := (bioSfrBank_moore_fields qget(st.sfrBank) sfrIn).2.2.2.2.2.2.2
    have hEq : MainSfrOut.ofQ sm = MainSfrOut.ofQ (qBioSfrBank.stepFn qget(st.sfrBank) sfrIn).2.1 :=
      by rw [hSm, hSfrOut, hSfrTup]; rfl
    have h1 : qget(sm.en) = (MainSfrOut.ofQ sm).en := rfl
    rw [h1, hEq]; exact hM
  have hShN : shN = shRun := by rw [hShN]; rfl
  have hShInRd : qget(shIn.host_mem_rd) = qget(coresOut.host_mem_rd) ∧
      qget(shIn.host_mem_rdata_capture) = qget(coresOut.host_mem_rdata_capture) := by
    rw [hShIn]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize SharedAclkGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟩⟩
    exact ⟨rfl, rfl⟩
  have hCoresDecomp : ∃ cIn : CoresAndGlue4In.qtype.interp,
      coresOut = evalQFns stepCoresAndGlue4Fn cIn ∧
      qget(cIn.tick_aclk) = 1#1 ∧ qget(cIn.reset_n) = qget(inp.func.reset_n) ∧
      qget(cIn.cmatpg) = 0#1 ∧ qget(cIn.en) = qget(sm.en) ∧
      qget(cIn.apbs_imem) = qget(inp.func.apbs_imem) ∧
      qget(cIn.imem_rb_q) = qget(inp.func.imem_rb_q) ∧
      qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCoresOut]
    apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
      ∃ cIn : CoresAndGlue4In.qtype.interp,
        r = evalQFns stepCoresAndGlue4Fn cIn ∧
        qget(cIn.tick_aclk) = 1#1 ∧ qget(cIn.reset_n) = qget(inp.func.reset_n) ∧
        qget(cIn.cmatpg) = 0#1 ∧ qget(cIn.en) = qget(sm.en) ∧
        qget(cIn.apbs_imem) = qget(inp.func.apbs_imem) ∧
        qget(cIn.imem_rb_q) = qget(inp.func.imem_rb_q) ∧
        qget(cIn.perCoreGlue) = qget(st.perCoreGlue))
    intro Q' hQ'
    refine qBind fun cIn hCIn => ?_
    apply hQ'
    refine ⟨cIn, rfl, ?_⟩
    rw [hCIn]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize CoresAndGlue4In.qtype.default = dC
    rcases dC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, hCm, rfl, rfl, rfl, rfl⟩
  obtain ⟨cIn, hCoEq, hcTkA, hcRst, hcCm, hcEn, hcApb, hcRbq, hcPc⟩ := hCoresDecomp
  have hEx1 : ∀ (x : BitVec 12) (k : Fin 4),
      (x.extractLsb' 0 4).extractLsb' k.val 1 = x.extractLsb' k.val 1 := by
    intro x k; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [k.isLt]
  have hSliceProp : ∀ k : Fin 4,
      let sl := evalQFns stepCoreSliceFn (mkCoreSliceIn k.val (.var cIn)).interp
      PcSyncStep (bioStatePerCoreGlue st k) (PerCoreGlueState.ofQ sl.2.1)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val))
        (qget(inp.func.imem_rb_q).getD 0#32 k.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1) ∧
      qget(sl.pcGlueOut.host_mem_rd) = pcHostRdBit (bioStatePerCoreGlue st k) ∧
      qget(sl.pcGlueOut.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st k).host_mem_rdata_capture := by
    intro k
    have hMod : (BitVec.ofNat 2 k.val).toNat = k.val := by simp
    have hInEq := mkCoreSliceIn_eq_ni k.val cIn
    let slIn : CoreSliceIn.qtype.interp := (mkCoreSliceIn k.val (.var cIn)).interp
    have hRes := stepCoreSliceFn_imemLoad_slice slIn
      (by dsimp only [slIn]; rw [hInEq]; exact hcTkA)
      (by dsimp only [slIn]; rw [hInEq]; exact hcCm)
    dsimp only at hRes ⊢
    have hPcEq : PerCoreGlueState.ofQ qget(slIn.pcGlueSt) = bioStatePerCoreGlue st k := by
      dsimp only [slIn]; rw [hInEq]; dsimp only [bioStatePerCoreGlue]
      change PerCoreGlueState.ofQ (qget(cIn.perCoreGlue).getD (QType.default PerCoreGlueState.qtype)
        (BitVec.ofNat 2 k.val).toNat) = _
      rw [hMod, hcPc]
    have hApbEq : ApbSlaveIn.ofQ qget(slIn.apbs_imem) =
        ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val) := by
      dsimp only [slIn]; rw [hInEq]
      change ApbSlaveIn.ofQ (qget(cIn.apbs_imem).getD (QType.default ApbSlaveIn.qtype)
        (BitVec.ofNat 2 k.val).toNat) = _
      rw [hMod, hcApb]
    have hRbqEq : qget(slIn.imem_rb_q) = qget(inp.func.imem_rb_q).getD 0#32 k.val := by
      dsimp only [slIn]; rw [hInEq]
      change qget(cIn.imem_rb_q).getD 0#32 (BitVec.ofNat 2 k.val).toNat = _
      rw [hMod, hcRbq]
    have hRstEq : qget(slIn.reset_n) = qget(inp.func.reset_n) := by
      dsimp only [slIn]; rw [hInEq]; exact hcRst
    have hEnEq : qget(slIn.en) =
        (bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1 := by
      dsimp only [slIn]; rw [hInEq]
      change qget(cIn.en).extractLsb' k.val 1 = _
      rw [hcEn, hSmEn, hEx1]
    rw [hPcEq, hApbEq, hRbqEq, hRstEq, hEnEq] at hRes
    exact hRes
  have hS0 := hSliceProp 0; have hS1 := hSliceProp 1
  have hS2 := hSliceProp 2; have hS3 := hSliceProp 3
  have hCoSlices : coresOut = cores4OfSlices
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp) := by
    rw [hCoEq, stepCoresAndGlue4Fn_eq_slices]
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  refine ⟨?_, ?_⟩
  · intro j
    change PcSyncStep (bioStatePerCoreGlue st j)
      (PerCoreGlueState.ofQ
        (qget(coresOut.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)) _ _ _ _
    rw [hCoSlices]
    clear hCoEq hCoSlices hCoresOut hShN hShRun hShTup hShIn hShInRd hStNext hSfrTup hSfrOut hSm
      hSmEn hcTkA hcRst hcCm hcEn hcApb hcRbq hcPc hSliceProp
    have hF0 := hS0.1; have hF1 := hS1.1; have hF2 := hS2.1; have hF3 := hS3.1
    clear hS0 hS1 hS2 hS3
    have hV0 : (0 : Fin 4).val = 0 := rfl
    have hV1 : (1 : Fin 4).val = 1 := rfl
    have hV2 : (2 : Fin 4).val = 2 := rfl
    have hV3 : (3 : Fin 4).val = 3 := rfl
    rw [hV0] at hF0; rw [hV1] at hF1; rw [hV2] at hF2; rw [hV3] at hF3
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp = sl0 at hF0 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp = sl1 at hF1 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp = sl2 at hF2 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp = sl3 at hF3 ⊢
    rcases sl0 with ⟨_, p0, _⟩; rcases sl1 with ⟨_, p1, _⟩
    rcases sl2 with ⟨_, p2, _⟩; rcases sl3 with ⟨_, p3, _⟩
    dsimp only [cores4OfSlices, QPath.get, QType.structGetAt]
    exact pcSyncStep_fin4
      (fun k pk => PcSyncStep (bioStatePerCoreGlue st k) (PerCoreGlueState.ofQ pk)
        (ApbSlaveIn.ofQ (qget(inp.func.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val))
        (qget(inp.func.imem_rb_q).getD 0#32 k.val)
        qget(inp.func.reset_n)
        ((bioStateMainSfr st).coreFifo.ctrl.regularBits.extractLsb' k.val 1))
      p0 p1 p2 p3 hF0 hF1 hF2 hF3 j
  · change qget(shN.hostRdata.host_mem_rdata) = _
    have hShRd : qget(shN.hostRdata) =
        (qHostMemRdataMux.stepFn qget(st.sharedAclkGlue.hostRdata)
          (qget(coresOut.host_mem_rd), qget(coresOut.host_mem_rdata_capture), ())).1 := by
      rw [hShN, hShRun, hShTup]
      have h := sharedAclkGlue_hostRdata_next qget(st.sharedAclkGlue) shIn
      rw [hShInRd.1, hShInRd.2] at h
      exact h
    change (qget(shN.hostRdata)).1 = _
    rw [hShRd, hCoSlices]
    clear hCoEq hCoSlices hCoresOut hShN hShRun hShTup hShIn hShInRd hStNext hSfrTup hSfrOut hSm
      hSmEn hcTkA hcRst hcCm hcEn hcApb hcRbq hcPc hSliceProp hShRd
    have hRd0 := hS0.2.1; have hCap0 := hS0.2.2
    have hRd1 := hS1.2.1; have hCap1 := hS1.2.2
    have hRd2 := hS2.2.1; have hCap2 := hS2.2.2
    have hRd3 := hS3.2.1; have hCap3 := hS3.2.2
    clear hS0 hS1 hS2 hS3
    have hV0 : (0 : Fin 4).val = 0 := rfl
    have hV1 : (1 : Fin 4).val = 1 := rfl
    have hV2 : (2 : Fin 4).val = 2 := rfl
    have hV3 : (3 : Fin 4).val = 3 := rfl
    rw [hV0] at hRd0 hCap0; rw [hV1] at hRd1 hCap1; rw [hV2] at hRd2 hCap2; rw [hV3] at hRd3 hCap3
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var cIn)).interp = sl0 at hRd0 hCap0 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var cIn)).interp = sl1 at hRd1 hCap1 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var cIn)).interp = sl2 at hRd2 hCap2 ⊢
    generalize evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var cIn)).interp = sl3 at hRd3 hCap3 ⊢
    rcases sl0 with ⟨_, _, _, _, p0o, _, _, ⟨⟩⟩
    rcases sl1 with ⟨_, _, _, _, p1o, _, _, ⟨⟩⟩
    rcases sl2 with ⟨_, _, _, _, p2o, _, _, ⟨⟩⟩
    rcases sl3 with ⟨_, _, _, _, p3o, _, _, ⟨⟩⟩
    have eRd0 : qget(p0o.host_mem_rd) = pcHostRdBit (bioStatePerCoreGlue st 0) := hRd0
    have eRd1 : qget(p1o.host_mem_rd) = pcHostRdBit (bioStatePerCoreGlue st 1) := hRd1
    have eRd2 : qget(p2o.host_mem_rd) = pcHostRdBit (bioStatePerCoreGlue st 2) := hRd2
    have eRd3 : qget(p3o.host_mem_rd) = pcHostRdBit (bioStatePerCoreGlue st 3) := hRd3
    have eCap0 : qget(p0o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 0).host_mem_rdata_capture := hCap0
    have eCap1 : qget(p1o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 1).host_mem_rdata_capture := hCap1
    have eCap2 : qget(p2o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 2).host_mem_rdata_capture := hCap2
    have eCap3 : qget(p3o.host_mem_rdata_capture) =
        (bioStatePerCoreGlue st 3).host_mem_rdata_capture := hCap3
    change (qHostMemRdataMux.stepFn qget(st.sharedAclkGlue.hostRdata)
      (qCat qget(p3o.host_mem_rd)
        (qCat qget(p2o.host_mem_rd)
          (qCat qget(p1o.host_mem_rd) qget(p0o.host_mem_rd))),
       QVec.cons qget(p0o.host_mem_rdata_capture)
        (QVec.cons qget(p1o.host_mem_rdata_capture)
          (QVec.cons qget(p2o.host_mem_rdata_capture)
            (QVec.cons qget(p3o.host_mem_rdata_capture) .nil))), ())).1.1 = _
    have hSel := hostMemRdataMux_select qget(st.sharedAclkGlue.hostRdata)
      (qCat qget(p3o.host_mem_rd)
        (qCat qget(p2o.host_mem_rd)
          (qCat qget(p1o.host_mem_rd) qget(p0o.host_mem_rd))))
      qget(p0o.host_mem_rdata_capture) qget(p1o.host_mem_rdata_capture)
      qget(p2o.host_mem_rdata_capture) qget(p3o.host_mem_rdata_capture)
    dsimp only at hSel
    rw [hSel, eRd0, eRd1, eRd2, eRd3, eCap0, eCap1, eCap2, eCap3]
    have hCatEx : ∀ (b3 b2 b1 b0 : BitVec 1),
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 0 1 = b0 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 1 1 = b1 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 2 1 = b2 ∧
        (qCat b3 (qCat b2 (qCat b1 b0))).extractLsb' 3 1 = b3 := by decide
    have ⟨e0, e1, e2, e3⟩ := hCatEx (pcHostRdBit (bioStatePerCoreGlue st 3))
      (pcHostRdBit (bioStatePerCoreGlue st 2)) (pcHostRdBit (bioStatePerCoreGlue st 1))
      (pcHostRdBit (bioStatePerCoreGlue st 0))
    rw [e0, e1, e2, e3]; rfl

private theorem feedBioRams4_imem_rb_q (rams : BioRams4) (inp : BioBdmaClosedLoopIn) (j : Fin 4) :
    let _f := feedBioRams4 rams inp
    qget(_f.func.imem_rb_q).getD 0#32 j.val = (rams j).q := by
  rcases j with ⟨nj, hnj⟩; match nj, hnj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem closedLoop_imemLoad_step_proj
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1) (hCm : inp.cmatpg = 0#1) :
    let st' := (stepBioBdmaClosedLoop st inp).1
    (∀ j : Fin 4,
      PcSyncStep (bioStatePerCoreGlue st.chip j) (bioStatePerCoreGlue st'.chip j)
        (bioClosedInApbImem inp j) (st.rams j).q inp.reset_n
        ((bioStateMainSfr st.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1)) ∧
    bioStateHostMemRdata st'.chip =
      (if pcHostRdBit (bioStatePerCoreGlue st.chip 0) != 0#1 then
         (bioStatePerCoreGlue st.chip 0).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st.chip 1) != 0#1 then
         (bioStatePerCoreGlue st.chip 1).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st.chip 2) != 0#1 then
         (bioStatePerCoreGlue st.chip 2).host_mem_rdata_capture
       else if pcHostRdBit (bioStatePerCoreGlue st.chip 3) != 0#1 then
         (bioStatePerCoreGlue st.chip 3).host_mem_rdata_capture
       else bioStateHostMemRdata st.chip) := by
  have h := qBioBdma_imemLoad_step_proj st.chip (feedBioRams4 st.rams inp) hTkA hCm
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf]
  refine ⟨fun j => ?_, h.2⟩
  have hj := h.1 j
  rw [feedBioRams4_imem_rb_q] at hj
  exact hj

private theorem bioram1kx32Step_of_disabled_cmd (ram : Bioram1kx32State)
    (cmdQ : Bioram1kx32Cmd.qtype.interp) (addr : BitVec 10) (wdata : BitVec 32)
    (wrStb psel mv : BitVec 1)
    (hA : cmdA cmdQ = addr) (hD : cmdD cmdQ = wdata)
    (hGwen : cmdGwen cmdQ = ~~~wrStb) (hWen : cmdWen cmdQ = 0x00000000#32)
    (hCen : cmdCen cmdQ = ~~~(mv ||| psel)) :
    let ram' := (bioram1kx32Step ram (bioramCmdFromInterp cmdQ)).1
    (wrStb = 0#1 → ram'.mem = ram.mem) ∧
    (psel = 1#1 → wrStb = 0#1 → ram'.q = ram.mem addr) ∧
    (psel = 1#1 → wrStb = 1#1 →
      ram'.mem addr = wdata ∧ (∀ a', a' ≠ addr → ram'.mem a' = ram.mem a')) := by
  rcases cmdQ with ⟨cen, gwen, wen, a, d, ⟨⟩⟩
  have h1 : a = addr := hA; have h2 : d = wdata := hD
  have h3 : gwen = ~~~wrStb := hGwen; have h4 : wen = 0x00000000#32 := hWen
  have h5 : cen = ~~~(mv ||| psel) := hCen
  subst h1 h2 h3 h4 h5
  have hOr1 : ∀ x : BitVec 1, ~~~(x ||| 1#1) = 0#1 := by decide
  dsimp only [bioram1kx32Step, bioramCmdFromInterp]
  refine ⟨fun hStb0 => ?_, fun hPs1 _ => ?_, fun hPs1 hStb1 => ?_⟩
  · subst hStb0
    by_cases hc : ~~~(mv ||| psel) = 0#1
    · simp only [hc, show ~~~(0#1 : BitVec 1) = 1#1 from rfl, BitVec.reduceEq, ↓reduceIte]
      funext idx; split
      · rw [BitVec.and_zero, BitVec.zero_or,
          show ~~~(0#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
      · rfl
    · simp only [hc, ↓reduceIte]
  · subst hPs1; rw [hOr1 mv]; simp only [↓reduceIte]
  · subst hPs1 hStb1; rw [hOr1 mv]
    have hNot0 : ~~~(0x00000000#32 : BitVec 32) = BitVec.allOnes 32 := rfl
    have hNotF : ~~~(BitVec.allOnes 32) = 0#32 := rfl
    simp only [show ~~~(1#1 : BitVec 1) = 0#1 from rfl, ↓reduceIte, hNot0, hNotF,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, true_and]
    intro a' hne; simp only [hne, ↓reduceIte]

private theorem closedLoop_disabled_ram_step
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) (j : Fin 4)
    (hTkA : qget(inp.ticks.tick_aclk) = 1#1) (hCm : inp.cmatpg = 0#1) (hCb : inp.cmbist = 0#1)
    (hEn : (bioStatePerCoreGlue st.chip j).en_sync = 0#1) :
    let pc := bioStatePerCoreGlue st.chip j
    let ram' := (stepBioBdmaClosedLoop st inp).1.rams j
    (pc.host_mem_wr_stb = 0#1 → ram'.mem = (st.rams j).mem) ∧
    (pc.psel_sync1 = 1#1 → pc.host_mem_wr_stb = 0#1 →
      ram'.q = (st.rams j).mem pc.host_mem_addr_sync1) ∧
    (pc.psel_sync1 = 1#1 → pc.host_mem_wr_stb = 1#1 →
      ram'.mem pc.host_mem_addr_sync1 = pc.host_mem_wdata ∧
      (∀ a', a' ≠ pc.host_mem_addr_sync1 → ram'.mem a' = (st.rams j).mem a')) := by
  have hEnRaw :
      pcEnSync (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) =
        0#1 := hEn
  have hHost := stepBioBdma_host_imem_access st.chip (feedBioRams4 st.rams inp) j hEnRaw
  rcases hHost with ⟨hA, hD, hGwen, hWen, hCen, _⟩
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf, stepBioRams4]
  simp only [hTkA, hCm, hCb, and_self, ↓reduceIte]
  exact bioram1kx32Step_of_disabled_cmd (st.rams j) _ _ _ _ _ _ hA hD hGwen hWen hCen

private theorem closedLoop_disabled_core_frozen
    (st : BioBdmaFullState) (inp : BioBdmaClosedLoopIn) (j : Fin 4)
    (hCm : inp.cmatpg = 0#1) (hRstN : inp.reset_n = 1#1)
    (hEn : (bioStatePerCoreGlue st.chip j).en_sync = 0#1)
    (hARst : qget(st.chip.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1) :
    bioStateCore (stepBioBdmaClosedLoop st inp).1.chip j = bioStateCore st.chip j := by
  have hEnRaw :
      pcEnSync (qget(st.chip.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) =
        0#1 := hEn
  exact (stepBioBdma_host_imem_access st.chip (feedBioRams4 st.rams inp) j hEnRaw).2.2.2.2.2
    hCm hRstN hARst

/-! ## 4. Full 9-Cycle Disabled-Core Load & Readback on `stepBioBdmaClosedLoop` (`<= std3`) -/

private theorem runClosedLoop_eq_step {n m : Nat} (h : m = n + 1)
    (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn) :
    runBioBdmaClosedLoop f0 tr m =
      (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr n) (tr n)).1 := by
  subst h; rfl

private theorem closedLoop_phaseA_write
    (j : Fin 4) (f0 f1 f2 f3 f4 : BioBdmaFullState)
    (i0 i1 i2 i3 : BioBdmaClosedLoopIn) (paddr : BitVec 12) (w : BitVec 32)
    (hf1 : f1 = (stepBioBdmaClosedLoop f0 i0).1)
    (hf2 : f2 = (stepBioBdmaClosedLoop f1 i1).1)
    (hf3 : f3 = (stepBioBdmaClosedLoop f2 i2).1)
    (hf4 : f4 = (stepBioBdmaClosedLoop f3 i3).1)
    (hDis0 : (bioStatePerCoreGlue f0.chip j).en_sync = 0#1)
    (hCtrl0 : (bioStateMainSfr f0.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1)
    (hQui0 : HostImemApbQuiescent (bioStatePerCoreGlue f0.chip j))
    (hF0 : qget(i0.ticks.tick_aclk) = 1#1 ∧ i0.cmatpg = 0#1 ∧ i0.cmbist = 0#1 ∧
           i0.reset_n = 1#1 ∧ qget(i0.apbs.psel) = 0#1)
    (hF1 : qget(i1.ticks.tick_aclk) = 1#1 ∧ i1.cmatpg = 0#1 ∧ i1.cmbist = 0#1 ∧
           i1.reset_n = 1#1 ∧ qget(i1.apbs.psel) = 0#1)
    (hF2 : qget(i2.ticks.tick_aclk) = 1#1 ∧ i2.cmatpg = 0#1 ∧ i2.cmbist = 0#1 ∧
           i2.reset_n = 1#1 ∧ qget(i2.apbs.psel) = 0#1)
    (hF3 : qget(i3.ticks.tick_aclk) = 1#1 ∧ i3.cmatpg = 0#1 ∧ i3.cmbist = 0#1 ∧
           i3.reset_n = 1#1 ∧ qget(i3.apbs.psel) = 0#1)
    (hWr0 : bioClosedInApbImem i0 j = apbWriteAccessRec paddr w)
    (hWr1 : bioClosedInApbImem i1 j = apbWriteAccessRec paddr w)
    (hIdl2 : (bioClosedInApbImem i2 j).psel = 0#1)
    (hIdl3 : (bioClosedInApbImem i3 j).psel = 0#1) :
    let a : BitVec 10 := paddr.extractLsb' 2 10
    (bioStatePerCoreGlue f4.chip j).en_sync = 0#1 ∧
    (bioStateMainSfr f4.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 ∧
    (bioStatePerCoreGlue f4.chip j).psel_sync0 = 0#1 ∧
    (bioStatePerCoreGlue f4.chip j).psel_sync1 = 0#1 ∧
    (bioStatePerCoreGlue f4.chip j).host_mem_wr_stb = 0#1 ∧
    (f4.rams j).mem a = w ∧
    (∀ a', a' ≠ a → (f4.rams j).mem a' = (f0.rams j).mem a') := by
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have p0 := (closedLoop_imemLoad_step_proj f0 i0 hF0.1 hF0.2.1).1 j
  have r0 := closedLoop_disabled_ram_step f0 i0 j hF0.1 hF0.2.1 hF0.2.2.1 hDis0
  have c0 := stepBioBdmaClosedLoop_sfrCtrl_preserved f0 i0 hF0.2.2.2.1 (Or.inr hF0.2.2.2.2)
  have hd1 : (bioStatePerCoreGlue f1.chip j).en_sync = 0#1 := by
    rw [hf1]; exact p0.enDis hDis0 (Or.inr hCtrl0)
  have hc1 : (bioStateMainSfr f1.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf1, c0]; exact hCtrl0
  have hf1_ps0 : (bioStatePerCoreGlue f1.chip j).psel_sync0 = 1#1 := by
    rw [hf1]; exact p0.ps0.trans (congrArg ApbSlaveIn.psel hWr0)
  have hf1_ps1 : (bioStatePerCoreGlue f1.chip j).psel_sync1 = 0#1 := by
    rw [hf1]; exact p0.ps1.trans hQui0.1
  have hf1_pw0 : (bioStatePerCoreGlue f1.chip j).pwrite_sync0 = 1#1 := by
    rw [hf1]; exact p0.pw0.trans (congrArg ApbSlaveIn.pwrite hWr0)
  have hf1_pe0 : (bioStatePerCoreGlue f1.chip j).penable_sync0 = 1#1 := by
    rw [hf1]; exact p0.pe0.trans (congrArg ApbSlaveIn.penable hWr0)
  have hf1_wd0 : (bioStatePerCoreGlue f1.chip j).host_mem_wdata_sync0 = w := by
    rw [hf1]; exact p0.wd0.trans (congrArg ApbSlaveIn.pwdata hWr0)
  have hf1_stb : (bioStatePerCoreGlue f1.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf1, p0.stb, hQui0.2.1]; simp
  have hm1 : (f1.rams j).mem = (f0.rams j).mem := by rw [hf1]; exact r0.1 hQui0.2.2.2
  have p1 := (closedLoop_imemLoad_step_proj f1 i1 hF1.1 hF1.2.1).1 j
  have r1 := closedLoop_disabled_ram_step f1 i1 j hF1.1 hF1.2.1 hF1.2.2.1 hd1
  have c1 := stepBioBdmaClosedLoop_sfrCtrl_preserved f1 i1 hF1.2.2.2.1 (Or.inr hF1.2.2.2.2)
  have hd2 : (bioStatePerCoreGlue f2.chip j).en_sync = 0#1 := by
    rw [hf2]; exact p1.enDis hd1 (Or.inr hc1)
  have hc2 : (bioStateMainSfr f2.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf2, c1]; exact hc1
  have hf2_ps0 : (bioStatePerCoreGlue f2.chip j).psel_sync0 = 1#1 := by
    rw [hf2]; exact p1.ps0.trans (congrArg ApbSlaveIn.psel hWr1)
  have hf2_ps1 : (bioStatePerCoreGlue f2.chip j).psel_sync1 = 1#1 := by
    rw [hf2]; exact p1.ps1.trans hf1_ps0
  have hf2_pw1 : (bioStatePerCoreGlue f2.chip j).pwrite_sync1 = 1#1 := by
    rw [hf2]; exact p1.pw1.trans hf1_pw0
  have hf2_pe1 : (bioStatePerCoreGlue f2.chip j).penable_sync1 = 1#1 := by
    rw [hf2]; exact p1.pe1.trans hf1_pe0
  have hf2_ad0 : (bioStatePerCoreGlue f2.chip j).host_mem_addr_sync0 = a := by
    rw [hf2]; exact p1.ad0.trans
      (congrArg (fun x : ApbSlaveIn => x.paddr.extractLsb' 2 10) hWr1)
  have hf2_wd1 : (bioStatePerCoreGlue f2.chip j).host_mem_wdata_sync1 = w := by
    rw [hf2]; exact p1.wd1.trans hf1_wd0
  have hf2_hwr : (bioStatePerCoreGlue f2.chip j).host_mem_wr = 0#1 := by
    rw [hf2, p1.hwr, hf1_ps1]; simp
  have hf2_stb : (bioStatePerCoreGlue f2.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf2, p1.stb, hf1_ps1]; simp
  have hm2 : (f2.rams j).mem = (f0.rams j).mem := by
    rw [hf2]; exact (r1.1 hf1_stb).trans hm1
  have p2 := (closedLoop_imemLoad_step_proj f2 i2 hF2.1 hF2.2.1).1 j
  have r2 := closedLoop_disabled_ram_step f2 i2 j hF2.1 hF2.2.1 hF2.2.2.1 hd2
  have c2 := stepBioBdmaClosedLoop_sfrCtrl_preserved f2 i2 hF2.2.2.2.1 (Or.inr hF2.2.2.2.2)
  have hd3 : (bioStatePerCoreGlue f3.chip j).en_sync = 0#1 := by
    rw [hf3]; exact p2.enDis hd2 (Or.inr hc2)
  have hc3 : (bioStateMainSfr f3.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf3, c2]; exact hc2
  have hf3_ps0 : (bioStatePerCoreGlue f3.chip j).psel_sync0 = 0#1 := by
    rw [hf3]; exact p2.ps0.trans hIdl2
  have hf3_ps1 : (bioStatePerCoreGlue f3.chip j).psel_sync1 = 1#1 := by
    rw [hf3]; exact p2.ps1.trans hf2_ps0
  have hf3_ad1 : (bioStatePerCoreGlue f3.chip j).host_mem_addr_sync1 = a := by
    rw [hf3]; exact p2.ad1.trans hf2_ad0
  have hf3_hwr : (bioStatePerCoreGlue f3.chip j).host_mem_wr = 1#1 := by
    rw [hf3, p2.hwr, hf2_ps1, hf2_pw1, hf2_pe1]; decide
  have hf3_stb : (bioStatePerCoreGlue f3.chip j).host_mem_wr_stb = 1#1 := by
    rw [hf3, p2.stb, hf2_ps1, hf2_pw1, hf2_pe1, hf2_hwr]; decide
  have hf3_wdat : (bioStatePerCoreGlue f3.chip j).host_mem_wdata = w := by
    rw [hf3, p2.wdat, hf2_ps1, hf2_pw1, hf2_pe1, hf2_hwr, hf2_wd1]; simp
  have hm3 : (f3.rams j).mem = (f0.rams j).mem := by
    rw [hf3]; exact (r2.1 hf2_stb).trans hm2
  have p3 := (closedLoop_imemLoad_step_proj f3 i3 hF3.1 hF3.2.1).1 j
  have r3 := closedLoop_disabled_ram_step f3 i3 j hF3.1 hF3.2.1 hF3.2.2.1 hd3
  have c3 := stepBioBdmaClosedLoop_sfrCtrl_preserved f3 i3 hF3.2.2.2.1 (Or.inr hF3.2.2.2.2)
  have hd4 : (bioStatePerCoreGlue f4.chip j).en_sync = 0#1 := by
    rw [hf4]; exact p3.enDis hd3 (Or.inr hc3)
  have hc4 : (bioStateMainSfr f4.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf4, c3]; exact hc3
  have hf4_ps0 : (bioStatePerCoreGlue f4.chip j).psel_sync0 = 0#1 := by
    rw [hf4]; exact p3.ps0.trans hIdl3
  have hf4_ps1 : (bioStatePerCoreGlue f4.chip j).psel_sync1 = 0#1 := by
    rw [hf4]; exact p3.ps1.trans hf3_ps0
  have hf4_stb : (bioStatePerCoreGlue f4.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf4, p3.stb, hf3_hwr]; simp
  have hCommit := r3.2.2 hf3_ps1 hf3_stb
  rw [hf3_ad1, hf3_wdat, hm3] at hCommit
  rw [← hf4] at hCommit
  exact ⟨hd4, hc4, hf4_ps0, hf4_ps1, hf4_stb, hCommit.1, hCommit.2⟩

private theorem hostRdata_select_j (j : Fin 4)
    (r : Fin 4 → BitVec 1) (c : Fin 4 → BitVec 32) (d w : BitVec 32)
    (hHi : ∀ k : Fin 4, k.val < j.val → r k = 0#1)
    (hSelf : r j = 1#1) (hCap : c j = w) :
    (if r 0 != 0#1 then c 0
     else if r 1 != 0#1 then c 1
     else if r 2 != 0#1 then c 2
     else if r 3 != 0#1 then c 3
     else d) = w := by
  rcases j with ⟨nj, hnj⟩
  match nj, hnj with
  | 0, _ =>
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h0] at hSelf hCap; rw [hSelf, hCap]; rfl
  | 1, _ =>
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    rw [h1] at hSelf hCap; rw [hi0, hSelf, hCap]; rfl
  | 2, _ =>
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    have hi1 : r 1 = 0#1 := hHi 1 (by omega)
    rw [h2] at hSelf hCap; rw [hi0, hi1, hSelf, hCap]; rfl
  | 3, _ =>
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    have hi0 : r 0 = 0#1 := hHi 0 (by omega)
    have hi1 : r 1 = 0#1 := hHi 1 (by omega)
    have hi2 : r 2 = 0#1 := hHi 2 (by omega)
    rw [h3] at hSelf hCap; rw [hi0, hi1, hi2, hSelf, hCap]; rfl

private theorem closedLoop_phaseB_read
    (j : Fin 4) (f4 f5 f6 f7 f8 f9 : BioBdmaFullState)
    (i4 i5 i6 i7 i8 i9 : BioBdmaClosedLoopIn) (paddr : BitVec 12) (w : BitVec 32)
    (hf5 : f5 = (stepBioBdmaClosedLoop f4 i4).1)
    (hf6 : f6 = (stepBioBdmaClosedLoop f5 i5).1)
    (hf7 : f7 = (stepBioBdmaClosedLoop f6 i6).1)
    (hf8 : f8 = (stepBioBdmaClosedLoop f7 i7).1)
    (hf9 : f9 = (stepBioBdmaClosedLoop f8 i8).1)
    (hDis4 : (bioStatePerCoreGlue f4.chip j).en_sync = 0#1)
    (hCtrl4 : (bioStateMainSfr f4.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1)
    (hPs0 : (bioStatePerCoreGlue f4.chip j).psel_sync0 = 0#1)
    (hPs1 : (bioStatePerCoreGlue f4.chip j).psel_sync1 = 0#1)
    (hStb4 : (bioStatePerCoreGlue f4.chip j).host_mem_wr_stb = 0#1)
    (hMemW : (f4.rams j).mem (paddr.extractLsb' 2 10) = w)
    (hF4 : qget(i4.ticks.tick_aclk) = 1#1 ∧ i4.cmatpg = 0#1 ∧ i4.cmbist = 0#1 ∧
           i4.reset_n = 1#1 ∧ qget(i4.apbs.psel) = 0#1)
    (hF5 : qget(i5.ticks.tick_aclk) = 1#1 ∧ i5.cmatpg = 0#1 ∧ i5.cmbist = 0#1 ∧
           i5.reset_n = 1#1 ∧ qget(i5.apbs.psel) = 0#1)
    (hF6 : qget(i6.ticks.tick_aclk) = 1#1 ∧ i6.cmatpg = 0#1 ∧ i6.cmbist = 0#1 ∧
           i6.reset_n = 1#1 ∧ qget(i6.apbs.psel) = 0#1)
    (hF7 : qget(i7.ticks.tick_aclk) = 1#1 ∧ i7.cmatpg = 0#1 ∧ i7.cmbist = 0#1 ∧
           i7.reset_n = 1#1 ∧ qget(i7.apbs.psel) = 0#1)
    (hF8 : qget(i8.ticks.tick_aclk) = 1#1 ∧ i8.cmatpg = 0#1 ∧ i8.cmbist = 0#1 ∧
           i8.reset_n = 1#1 ∧ qget(i8.apbs.psel) = 0#1)
    (hRd4 : bioClosedInApbImem i4 j = apbReadAccessRec paddr)
    (hRd5 : bioClosedInApbImem i5 j = apbReadAccessRec paddr)
    (hRd6 : bioClosedInApbImem i6 j = apbReadAccessRec paddr)
    (hNoHiRd : ∀ k : Fin 4, k.val < j.val → (bioClosedInApbImem i6 k).psel = 0#1) :
    (f7.rams j).q = w ∧
    (bioStatePerCoreGlue f8.chip j).host_mem_rdata_capture = w ∧
    bioOutApbxImem (stepBioBdmaClosedLoop f9 i9).2 j =
      { prdata := w, pready := 1#1, pslverr := 0#1 } := by
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have p4 := (closedLoop_imemLoad_step_proj f4 i4 hF4.1 hF4.2.1).1 j
  have r4 := closedLoop_disabled_ram_step f4 i4 j hF4.1 hF4.2.1 hF4.2.2.1 hDis4
  have c4 := stepBioBdmaClosedLoop_sfrCtrl_preserved f4 i4 hF4.2.2.2.1 (Or.inr hF4.2.2.2.2)
  have hd5 : (bioStatePerCoreGlue f5.chip j).en_sync = 0#1 := by
    rw [hf5]; exact p4.enDis hDis4 (Or.inr hCtrl4)
  have hc5 : (bioStateMainSfr f5.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf5, c4]; exact hCtrl4
  have hf5_ps0 : (bioStatePerCoreGlue f5.chip j).psel_sync0 = 1#1 := by
    rw [hf5]; exact p4.ps0.trans (congrArg ApbSlaveIn.psel hRd4)
  have hf5_ps1 : (bioStatePerCoreGlue f5.chip j).psel_sync1 = 0#1 := by
    rw [hf5]; exact p4.ps1.trans hPs0
  have hf5_pw0 : (bioStatePerCoreGlue f5.chip j).pwrite_sync0 = 0#1 := by
    rw [hf5]; exact p4.pw0.trans (congrArg ApbSlaveIn.pwrite hRd4)
  have hf5_pe0 : (bioStatePerCoreGlue f5.chip j).penable_sync0 = 1#1 := by
    rw [hf5]; exact p4.pe0.trans (congrArg ApbSlaveIn.penable hRd4)
  have hf5_ad0 : (bioStatePerCoreGlue f5.chip j).host_mem_addr_sync0 = a := by
    rw [hf5]; exact p4.ad0.trans
      (congrArg (fun x : ApbSlaveIn => x.paddr.extractLsb' 2 10) hRd4)
  have hf5_stb : (bioStatePerCoreGlue f5.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf5, p4.stb, hPs1]; simp
  have hm5 : (f5.rams j).mem = (f4.rams j).mem := by rw [hf5]; exact r4.1 hStb4
  have p5 := (closedLoop_imemLoad_step_proj f5 i5 hF5.1 hF5.2.1).1 j
  have r5 := closedLoop_disabled_ram_step f5 i5 j hF5.1 hF5.2.1 hF5.2.2.1 hd5
  have c5 := stepBioBdmaClosedLoop_sfrCtrl_preserved f5 i5 hF5.2.2.2.1 (Or.inr hF5.2.2.2.2)
  have hd6 : (bioStatePerCoreGlue f6.chip j).en_sync = 0#1 := by
    rw [hf6]; exact p5.enDis hd5 (Or.inr hc5)
  have hc6 : (bioStateMainSfr f6.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1 := by
    rw [hf6, c5]; exact hc5
  have hf6_ps0 : (bioStatePerCoreGlue f6.chip j).psel_sync0 = 1#1 := by
    rw [hf6]; exact p5.ps0.trans (congrArg ApbSlaveIn.psel hRd5)
  have hf6_ps1 : (bioStatePerCoreGlue f6.chip j).psel_sync1 = 1#1 := by
    rw [hf6]; exact p5.ps1.trans hf5_ps0
  have hf6_pw0 : (bioStatePerCoreGlue f6.chip j).pwrite_sync0 = 0#1 := by
    rw [hf6]; exact p5.pw0.trans (congrArg ApbSlaveIn.pwrite hRd5)
  have hf6_pw1 : (bioStatePerCoreGlue f6.chip j).pwrite_sync1 = 0#1 := by
    rw [hf6]; exact p5.pw1.trans hf5_pw0
  have hf6_pe0 : (bioStatePerCoreGlue f6.chip j).penable_sync0 = 1#1 := by
    rw [hf6]; exact p5.pe0.trans (congrArg ApbSlaveIn.penable hRd5)
  have hf6_pe1 : (bioStatePerCoreGlue f6.chip j).penable_sync1 = 1#1 := by
    rw [hf6]; exact p5.pe1.trans hf5_pe0
  have hf6_ad1 : (bioStatePerCoreGlue f6.chip j).host_mem_addr_sync1 = a := by
    rw [hf6]; exact p5.ad1.trans hf5_ad0
  have hf6_stb : (bioStatePerCoreGlue f6.chip j).host_mem_wr_stb = 0#1 := by
    rw [hf6, p5.stb, hf5_ps1]; simp
  have hm6 : (f6.rams j).mem = (f4.rams j).mem := by
    rw [hf6]; exact (r5.1 hf5_stb).trans hm5
  have p6All := (closedLoop_imemLoad_step_proj f6 i6 hF6.1 hF6.2.1).1
  have p6 := p6All j
  have r6 := closedLoop_disabled_ram_step f6 i6 j hF6.1 hF6.2.1 hF6.2.2.1 hd6
  have hf7_ps0 : (bioStatePerCoreGlue f7.chip j).psel_sync0 = 1#1 := by
    rw [hf7]; exact p6.ps0.trans (congrArg ApbSlaveIn.psel hRd6)
  have hf7_pw0 : (bioStatePerCoreGlue f7.chip j).pwrite_sync0 = 0#1 := by
    rw [hf7]; exact p6.pw0.trans (congrArg ApbSlaveIn.pwrite hRd6)
  have hf7_pe0 : (bioStatePerCoreGlue f7.chip j).penable_sync0 = 1#1 := by
    rw [hf7]; exact p6.pe0.trans (congrArg ApbSlaveIn.penable hRd6)
  have hq7 : (f7.rams j).q = w := by
    rw [hf7]
    have hq := r6.2.1 hf6_ps1 hf6_stb
    rw [hf6_ad1, hm6, hMemW] at hq
    exact hq
  have hHiPs0_7 : ∀ k : Fin 4, k.val < j.val →
      (bioStatePerCoreGlue f7.chip k).psel_sync0 = 0#1 := fun k hk => by
    rw [hf7]; exact (p6All k).ps0.trans (hNoHiRd k hk)
  have p7All := (closedLoop_imemLoad_step_proj f7 i7 hF7.1 hF7.2.1).1
  have p7 := p7All j
  have hf8_ps1 : (bioStatePerCoreGlue f8.chip j).psel_sync1 = 1#1 := by
    rw [hf8]; exact p7.ps1.trans hf7_ps0
  have hf8_pw1 : (bioStatePerCoreGlue f8.chip j).pwrite_sync1 = 0#1 := by
    rw [hf8]; exact p7.pw1.trans hf7_pw0
  have hf8_pe1 : (bioStatePerCoreGlue f8.chip j).penable_sync1 = 1#1 := by
    rw [hf8]; exact p7.pe1.trans hf7_pe0
  have hCap8 : (bioStatePerCoreGlue f8.chip j).host_mem_rdata_capture = w := by
    rw [hf8]; exact p7.cap.trans hq7
  have hHiRd8 : ∀ k : Fin 4, k.val < j.val →
      pcHostRdBit (bioStatePerCoreGlue f8.chip k) = 0#1 := fun k hk => by
    have hps1 : (bioStatePerCoreGlue f8.chip k).psel_sync1 = 0#1 := by
      rw [hf8]; exact (p7All k).ps1.trans (hHiPs0_7 k hk)
    dsimp only [pcHostRdBit]; rw [hps1]; simp
  have hSelfRd8 : pcHostRdBit (bioStatePerCoreGlue f8.chip j) = 1#1 := by
    dsimp only [pcHostRdBit]; rw [hf8_ps1, hf8_pw1, hf8_pe1]; decide
  have hMux8 := (closedLoop_imemLoad_step_proj f8 i8 hF8.1 hF8.2.1).2
  have hRdata9 : bioStateHostMemRdata f9.chip = w := by
    rw [hf9, hMux8]
    exact hostRdata_select_j j (fun k => pcHostRdBit (bioStatePerCoreGlue f8.chip k))
      (fun k => (bioStatePerCoreGlue f8.chip k).host_mem_rdata_capture)
      (bioStateHostMemRdata f8.chip) w hHiRd8 hSelfRd8 hCap8
  refine ⟨hq7, hCap8, ?_⟩
  have hOut9 := stepBioBdma_apbx_imem_out f9.chip (feedBioRams4 f9.rams i9) j
  dsimp only [qBioBdma] at hOut9
  dsimp only [stepBioBdmaClosedLoop, stepBioBdmaClosedLoopOf]
  rw [hOut9, hRdata9]

/-- Decoded `a_restart` 4-bit vector inside `BioBdmaState`. -/
@[expose] def bioStateHostARestart (st : BioBdmaState.qtype.interp) : BitVec 4 :=
  qget(st.sharedAclkGlue.hostSync.a_restart)

/-- Projection of `ticks.tick_aclk` from `BioBdmaClosedLoopIn`. -/
@[expose] def bioClosedInTickAclk (inp : BioBdmaClosedLoopIn) : BitVec 1 :=
  qget(inp.ticks.tick_aclk)

/-- Projection of `apbs.psel` from `BioBdmaClosedLoopIn`. -/
@[expose] def bioClosedInApbsPsel (inp : BioBdmaClosedLoopIn) : BitVec 1 :=
  qget(inp.apbs.psel)

/-- **Top-Level Closed-Loop Disabled-Core IMEM Program Load & Readback
(`stepBioBdmaClosedLoop_imem_disabled_program_load_and_readback`, `<= std3`):**
Lifts `ImemSecurity.imem_disabled_core_program_load_and_readback` directly onto the real
`11,849`-FF closed-loop `stepBioBdmaClosedLoop` (`qBioBdma ⊗ BioRams4`):
starting from any state `f0` with core `j` disabled (`en_sync[j] = 0#1`, `sfr_ctrl.en[j] = 0#1`)
and quiescent host IMEM synchronizers, over 9 functional active-`aclk` cycles (`cmatpg = 0#1`,
`cmbist = 0#1`, `reset_n = 1#1`, idle main APB `apbs.psel = 0#1`, arbitrary `tick_pclk`/`tick_hclk`/
`tick_aclk_neg`):
1. Core `j` remains disabled across all 9 cycles, resets `core_clk_count` to `0#30`, and keeps its
   `1,202`-FF core state frozen on every cycle with `a_restart[j] = 0#1`.
2. Holding host APB write `(paddr, w)` on `apbs_imem[j]` across cycles `0, 1` followed by idle
   cycles `2, 3` commits exact word `w` into `(rams j).mem (paddr[11:2])` at cycle `4`, preserves
   all other `1,023` words of `rams j`, and deasserts `host_mem_wr_stb`.
3. Holding host APB read at `paddr` across cycles `4, 5, 6` (with higher-priority ports `k < j`
   idle at cycle `6`) returns `w` on `(rams j).q` at cycle `7`, `host_mem_rdata_capture` at cycle
   `8`, and top-level `apbx_imem[j]` (`prdata = w`, `pready = 1#1`, `pslverr = 0#1`) at cycle `9`.
-/
theorem stepBioBdmaClosedLoop_imem_disabled_load_readback
    (j : Fin 4) (f0 : BioBdmaFullState) (tr : Nat → BioBdmaClosedLoopIn)
    (paddr : BitVec 12) (w : BitVec 32)
    (hDis0 : (bioStatePerCoreGlue f0.chip j).en_sync = 0#1)
    (hCtrl0 : (bioStateMainSfr f0.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1)
    (hQui0 : HostImemApbQuiescent (bioStatePerCoreGlue f0.chip j))
    (hFunc : ∀ t < 9,
      bioClosedInTickAclk (tr t) = 1#1 ∧ (tr t).cmatpg = 0#1 ∧ (tr t).cmbist = 0#1 ∧
      (tr t).reset_n = 1#1 ∧ bioClosedInApbsPsel (tr t) = 0#1)
    (hWr0 : bioClosedInApbImem (tr 0) j = apbWriteAccessRec paddr w)
    (hWr1 : bioClosedInApbImem (tr 1) j = apbWriteAccessRec paddr w)
    (hIdl2 : (bioClosedInApbImem (tr 2) j).psel = 0#1)
    (hIdl3 : (bioClosedInApbImem (tr 3) j).psel = 0#1)
    (hRd4 : bioClosedInApbImem (tr 4) j = apbReadAccessRec paddr)
    (hRd5 : bioClosedInApbImem (tr 5) j = apbReadAccessRec paddr)
    (hRd6 : bioClosedInApbImem (tr 6) j = apbReadAccessRec paddr)
    (hNoHiRd : ∀ k : Fin 4, k.val < j.val → (bioClosedInApbImem (tr 6) k).psel = 0#1) :
    (∀ t ≤ 9, (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 tr t).chip j).en_sync = 0#1) ∧
    (∀ t < 9,
      (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 tr (t + 1)).chip j).core_clk_count = 0#30 ∧
      ((bioStateHostARestart (runBioBdmaClosedLoop f0 tr t).chip).extractLsb' j.val 1 = 0#1 →
        bioStateCore (runBioBdmaClosedLoop f0 tr (t + 1)).chip j =
          bioStateCore (runBioBdmaClosedLoop f0 tr t).chip j)) ∧
    ((runBioBdmaClosedLoop f0 tr 4).rams j).mem (paddr.extractLsb' 2 10) = w ∧
    (∀ a', a' ≠ paddr.extractLsb' 2 10 →
      ((runBioBdmaClosedLoop f0 tr 4).rams j).mem a' = (f0.rams j).mem a') ∧
    (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 tr 4).chip j).host_mem_wr_stb = 0#1 ∧
    ((runBioBdmaClosedLoop f0 tr 7).rams j).q = w ∧
    (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 tr 8).chip j).host_mem_rdata_capture = w ∧
    bioOutApbxImem (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr 9) (tr 9)).2 j =
      { prdata := w, pready := 1#1, pslverr := 0#1 } := by
  have hDisInv : ∀ t ≤ 9,
      (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 tr t).chip j).en_sync = 0#1 ∧
      (bioStateMainSfr (runBioBdmaClosedLoop f0 tr t).chip).coreFifo.ctrl.regularBits.extractLsb'
        j.val 1 = 0#1 := by
    intro t ht
    induction t with
    | zero => exact ⟨hDis0, hCtrl0⟩
    | succ m ih =>
      have hm : m < 9 := by omega
      have ⟨hDm, hCm⟩ := ih (by omega)
      have hFm := hFunc m hm
      have hp := (closedLoop_imemLoad_step_proj (runBioBdmaClosedLoop f0 tr m) (tr m)
        hFm.1 hFm.2.1).1 j
      have hCtrl := stepBioBdmaClosedLoop_sfrCtrl_preserved (runBioBdmaClosedLoop f0 tr m) (tr m)
        hFm.2.2.2.1 (Or.inr hFm.2.2.2.2)
      refine ⟨hp.enDis hDm (Or.inr hCm), ?_⟩
      change (bioStateMainSfr (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 tr m)
        (tr m)).1.chip).coreFifo.ctrl.regularBits.extractLsb' j.val 1 = 0#1
      rw [hCtrl]; exact hCm
  have hA := closedLoop_phaseA_write j
    f0 (runBioBdmaClosedLoop f0 tr 1) (runBioBdmaClosedLoop f0 tr 2)
    (runBioBdmaClosedLoop f0 tr 3) (runBioBdmaClosedLoop f0 tr 4)
    (tr 0) (tr 1) (tr 2) (tr 3) paddr w
    (runClosedLoop_eq_step (n := 0) (m := 1) rfl f0 tr)
    (runClosedLoop_eq_step (n := 1) (m := 2) rfl f0 tr)
    (runClosedLoop_eq_step (n := 2) (m := 3) rfl f0 tr)
    (runClosedLoop_eq_step (n := 3) (m := 4) rfl f0 tr)
    hDis0 hCtrl0 hQui0
    (hFunc 0 (by decide)) (hFunc 1 (by decide)) (hFunc 2 (by decide)) (hFunc 3 (by decide))
    hWr0 hWr1 hIdl2 hIdl3
  have hB := closedLoop_phaseB_read j
    (runBioBdmaClosedLoop f0 tr 4) (runBioBdmaClosedLoop f0 tr 5)
    (runBioBdmaClosedLoop f0 tr 6) (runBioBdmaClosedLoop f0 tr 7)
    (runBioBdmaClosedLoop f0 tr 8) (runBioBdmaClosedLoop f0 tr 9)
    (tr 4) (tr 5) (tr 6) (tr 7) (tr 8) (tr 9) paddr w
    (runClosedLoop_eq_step (n := 4) (m := 5) rfl f0 tr)
    (runClosedLoop_eq_step (n := 5) (m := 6) rfl f0 tr)
    (runClosedLoop_eq_step (n := 6) (m := 7) rfl f0 tr)
    (runClosedLoop_eq_step (n := 7) (m := 8) rfl f0 tr)
    (runClosedLoop_eq_step (n := 8) (m := 9) rfl f0 tr)
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1
    (hFunc 4 (by decide)) (hFunc 5 (by decide)) (hFunc 6 (by decide))
    (hFunc 7 (by decide)) (hFunc 8 (by decide))
    hRd4 hRd5 hRd6 hNoHiRd
  refine ⟨fun t ht => (hDisInv t ht).1, fun t ht => ?_,
    hA.2.2.2.2.2.1, hA.2.2.2.2.2.2, hA.2.2.2.2.1, hB.1, hB.2.1, hB.2.2⟩
  have hFt := hFunc t ht
  have hDt := (hDisInv t (by omega)).1
  have hp := (closedLoop_imemLoad_step_proj (runBioBdmaClosedLoop f0 tr t) (tr t)
    hFt.1 hFt.2.1).1 j
  exact ⟨hp.clk0 hDt, fun hAR =>
    closedLoop_disabled_core_frozen (runBioBdmaClosedLoop f0 tr t) (tr t) j
      hFt.2.1 hFt.2.2.2.1 hDt hAR⟩

/-! ## 5. Concrete Active-Clock Non-Vacuity Witness (`<= std3`) -/

/-- Closed-loop input helper driving `BioClockTicks.allActive` (`tick_aclk = tick_pclk = tick_hclk =
tick_aclk_neg = 1#1`) with functional pins (`cmatpg = cmbist = 0#1, reset_n = 1#1`) and host APB
access on `apbs_imem[0]`. -/
@[expose] def mkImemLoadWitnessIn (apbImem0 : ApbSlaveIn) : BioBdmaClosedLoopIn where
  ticks       := BioClockTicks.allActive
  reset_n     := 1#1
  cmatpg      := 0#1
  cmbist      := 0#1
  sramtrm     := 0#3
  rbif_ramtrm := QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 (QVec.cons 0#16 .nil)))
  bio_gpio_pi := 0#32
  dmareq      := 0#192
  apbs        := apbIdleRec.toQ
  apbs_imem   := QVec.cons apbImem0.toQ (QVec.cons apbIdleRec.toQ
    (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  apbs_fifo   := QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ
    (QVec.cons apbIdleRec.toQ (QVec.cons apbIdleRec.toQ .nil)))
  axim_rsp    := QType.default AxilRsp.qtype
  ahbm        := QType.default AhbmSlaveIn.qtype
  bridge_cut  := QType.default BridgeCutIn.qtype

/-- Concrete 9-cycle active-clock host APB program-load & readback trace on core `0`:
writes `0xDEADBEEF#32` to `paddr = 0x0a8#12` (word `42#10`), then reads it back. -/
@[expose] def imemLoadWitnessTr : Nat → BioBdmaClosedLoopIn
  | 0 | 1 => mkImemLoadWitnessIn (apbWriteAccessRec 0x0a8#12 0xDEADBEEF#32)
  | 2 | 3 => mkImemLoadWitnessIn apbIdleRec
  | 4 | 5 | 6 => mkImemLoadWitnessIn (apbReadAccessRec 0x0a8#12)
  | _ => mkImemLoadWitnessIn apbIdleRec

private theorem default_bioBdma_imemLoad_init :
    let s := QType.default BioBdmaState.qtype
    (bioStatePerCoreGlue s 0).en_sync = 0#1 ∧
    (bioStateMainSfr s).coreFifo.ctrl.regularBits.extractLsb' 0 1 = 0#1 ∧
    HostImemApbQuiescent (bioStatePerCoreGlue s 0) := by
  have hPc0 : bioStatePerCoreGlue (QType.default BioBdmaState.qtype) 0 =
      PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) := rfl
  have hMs : bioStateMainSfr (QType.default BioBdmaState.qtype) =
      MainSfrState.ofQ (QType.default MainSfrState.qtype) := rfl
  dsimp only
  rw [hPc0, hMs]
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Concrete Active-Clock Non-Vacuity Witness for Disabled-Core IMEM Program Load & Readback
(`stepBioBdmaClosedLoop_imem_disabled_load_witness`, `<= std3`):**
On `11,849`-FF `qBioBdma` closed-loop with `BioRams4` initialized to `0x11223344#32` and all 4
clocks active (`BioClockTicks.allActive`), loading `0xDEADBEEF#32` into disabled core `0`'s IMEM
at word `42#10` (`paddr = 0x0a8#12`) commits `0xDEADBEEF#32`, preserves word `41#10`, keeps
`core_clk_count = 0#30`, and reads `0xDEADBEEF#32` back on top-level `apbx_imem[0]` at cycle `9`
(contrasting with enabled-core host-APB integrity where the same active-clock write has zero
effect on `rams`). -/
theorem stepBioBdmaClosedLoop_imem_disabled_load_witness :
    let f0 : BioBdmaFullState :=
      { chip := QType.default BioBdmaState.qtype
      , rams := fun _ => { mem := fun _ => 0x11223344#32, q := 0#32 } }
    (bioStatePerCoreGlue (runBioBdmaClosedLoop f0 imemLoadWitnessTr 4).chip 0).core_clk_count =
      0#30 ∧
    ((runBioBdmaClosedLoop f0 imemLoadWitnessTr 4).rams 0).mem 42#10 = 0xDEADBEEF#32 ∧
    ((runBioBdmaClosedLoop f0 imemLoadWitnessTr 4).rams 0).mem 41#10 = 0x11223344#32 ∧
    ((runBioBdmaClosedLoop f0 imemLoadWitnessTr 7).rams 0).q = 0xDEADBEEF#32 ∧
    (bioStatePerCoreGlue
      (runBioBdmaClosedLoop f0 imemLoadWitnessTr 8).chip 0).host_mem_rdata_capture =
      0xDEADBEEF#32 ∧
    bioOutApbxImem
      (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 imemLoadWitnessTr 9)
        (imemLoadWitnessTr 9)).2 0 =
      { prdata := 0xDEADBEEF#32, pready := 1#1, pslverr := 0#1 } := by
  intro f0
  have hFunc : ∀ t < 9,
      bioClosedInTickAclk (imemLoadWitnessTr t) = 1#1 ∧
      (imemLoadWitnessTr t).cmatpg = 0#1 ∧
      (imemLoadWitnessTr t).cmbist = 0#1 ∧
      (imemLoadWitnessTr t).reset_n = 1#1 ∧
      bioClosedInApbsPsel (imemLoadWitnessTr t) = 0#1 := by
    intro t ht
    match t, ht with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hInit := default_bioBdma_imemLoad_init
  have hIdlPsel : (bioClosedInApbImem (mkImemLoadWitnessIn apbIdleRec) 0).psel = 0#1 :=
    congrArg ApbSlaveIn.psel (ApbSlaveIn.ofQ_toQ apbIdleRec)
  have hLoad := stepBioBdmaClosedLoop_imem_disabled_load_readback 0 f0
    imemLoadWitnessTr 0x0a8#12 0xDEADBEEF#32
    hInit.1 hInit.2.1 hInit.2.2 hFunc
    (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _) hIdlPsel hIdlPsel
    (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _) (ApbSlaveIn.ofQ_toQ _)
    (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  have hAddr : (0x0a8#12 : BitVec 12).extractLsb' 2 10 = 42#10 := by decide
  rw [hAddr] at hLoad
  exact ⟨(hLoad.2.1 3 (by decide)).1, hLoad.2.2.1, hLoad.2.2.2.1 41#10 (by decide),
    hLoad.2.2.2.2.2.1, hLoad.2.2.2.2.2.2.1, hLoad.2.2.2.2.2.2.2⟩

/-! ## 6. Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepBioBdmaClosedLoop_sfrCtrl_preserved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBioBdmaClosedLoop_sfrCtrl_preserved

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepBioBdmaClosedLoop_imem_disabled_load_readback'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBioBdmaClosedLoop_imem_disabled_load_readback

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepBioBdmaClosedLoop_imem_disabled_load_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBioBdmaClosedLoop_imem_disabled_load_witness

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
