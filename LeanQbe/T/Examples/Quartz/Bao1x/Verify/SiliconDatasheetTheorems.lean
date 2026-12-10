/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocUnitsSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Turnkey Silicon-Level Hardware, Datasheet & 2-Trace Security Corollaries
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems`)

Zero AIG / CEC / SAT / ARiSCA / QBE / solver imports (`<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings). Instantiates `Baochip1xSiliconCorrectness.transfer_hyperproperty`
and `multiClockChip18Equiv` directly over ANY `(siliconStep, rmap, invBit)` certified by
`Baochip1xSiliconCorrectness` (such as `LiveWholeChip.Live.baochip1x_silicon_verified`), proving
turnkey **2-trace security noninterference** and **1-trace SoC datasheet & fabric invariants**
directly over physical `(siliconStep ⊗ ChipRams18)` silicon runs across all `11,548` flip-flops,
all `5` clock domains, all `18` behavioral SRAMs, and all `2,319` connected primary outputs:

### Part 1 — 2-Trace Silicon Security Noninterference & Isolation
1. `silicon_two_trace_atpg_noninterference`: ANY two multi-clock `18`-SRAM silicon runs agreeing on
   all `10,300` functional flops (differing arbitrarily across all `1,248` `aclk↓` ATPG wrapper
   flops!) produce bit-identical `2,319`-bit connected primary outputs, preserve `FuncFlopsEq`, and
   accept identical `18`-SRAM runs.
2. `silicon_two_trace_coreuser_hamming_separation`: `I = Bool` 2-trace `transfer_hyperproperty`
   instantiation proving that whenever two silicon runs drive distinct `2`-bit `CoreUser` IDs
   (`u₁ ≠ u₂`), their physical `8`-bit `coreuserVex` output pins have Hamming distance `≥ 2`.
3. `silicon_coreuser_sticky_lock_on_silicon`: sticky `fdreCosim` lock freezes the entire `8`-entry
   `CoreUser` ASID→user CAM + `enable1` + `invertPriv1` across all non-reset silicon cycles and
   drives the physical `8`-bit `coreuserVex` pin from `CoreUser`’s codeword-valid pipe register.
4. `silicon_jtag_debug_idle_isolation`: multi-cycle `DebugAclkIdle` noninterference across all `k`
   cycles of a multi-clock `(siliconStep ⊗ ChipRams18)` silicon run.

### Part 2 — 1-Trace Silicon SoC Datasheet & Fabric Invariants (`I = Unit`)
5. `silicon_axi_adapters_invariants`: multi-cycle preservation of `AdapterRdMRreadyInv ∧
   AdapterWrStateIsArch` on BOTH `adapter0` (M0 → `p_axi_*`) and `adapter1` (M1 → `CsrSubsys`).
6. `silicon_csr_bridge_hwInv_and_aw_ar_mutex`: multi-cycle preservation of `CsrBridgeHwInv` plus
   per-cycle AW/AR mutual exclusion & `OKAY` (`0#2`) response guarantee on silicon.
7. `silicon_mailbox_fifo_abort_invariants_and_no_rdw`: multi-cycle preservation of all `4` Mailbox
   invariants (`txFifo`/`rxFifo` `SyncFifoHwInv` + `mailbox`/`mbClient` `AbortFsmHwInv`), plus
   unconditional **Zero-RDW** (`wr_addr ≠ rd_addr` whenever `wr_en = 1#1 ∧ rd_en = 1#1`) directly
   on the physical `1024×32` cut Mailbox SRAM commands projected from the `2,319`-bit output!
8. `silicon_ticktimer_lockout_and_alarm_spec`: per-cycle lockout alarm suppression & exact
   unlocked `ticktimerIrq` condition on silicon.
9. `silicon_idleSleep_sleepReq_and_timeout_inv`: exact physical `sleepReq` pin specification
   extracted from the `2,319`-bit silicon output + multi-cycle `activeTimeout ≤ 64` preservation.
10. `silicon_cramsocTimer_and_d11ctime_spec`: exact `aclk↑` `cramsocTimer` countdown/reload/
    snapshot and `aon↑` `d11cTime` countdown/reload/heartbeat toggle directly on silicon runs.
11. `silicon_irqArray_w1c_and_irq_spec`: per-bank W1C pending-clear, trigger-sampling, and
    `eventMgrIrqOut` specification across all `20` `irqarray0..19` banks on silicon.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

/-! ## 0. Physical Output Pin Accessors & Single-Step Subsystem Extractors (`<= std3`) -/

/-- Unpack the `11,548`-FF silicon flop vector back to structured `Baochip1xState.interp` via
`bij` and `invBit`. -/
abbrev unpackSiliconState
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (bij : BijectiveRMap Baochip1xState.size rmap) (invBit : Fin Baochip1xState.size → Bool)
    (a : BitVec Baochip1xState.size) : Baochip1xState.interp :=
  Baochip1xState.unpack (unapplyRMap bij invBit a)

/-- Extract the physical `8`-bit `coreuserVex` pin directly from a `2,319`-bit silicon output. -/
def siliconOutCoreuserVex (out2319 : BitVec 2319) : BitVec 8 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.coreuserVex)

/-- Extract the physical `1`-bit `sleepReq` pin directly from a `2,319`-bit silicon output. -/
def siliconOutSleepReq (out2319 : BitVec 2319) : BitVec 1 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.sleepReq)

theorem siliconOutCoreuserVex_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutCoreuserVex (projSiliconOut out) = qget(out.coreuserVex) := by
  unfold siliconOutCoreuserVex projSiliconOut
  rw [QType.unpack_pack]
  rfl

theorem siliconOutSleepReq_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutSleepReq (projSiliconOut out) = qget(out.sleepReq) := by
  unfold siliconOutSleepReq projSiliconOut
  rw [QType.unpack_pack]
  rfl

/-- Named sub-state projections from whole-chip `Baochip1xState.interp`. -/
abbrev socOf (q : Baochip1xState.interp) : CramAxiSocState.interp := q.2.2.1
abbrev adapter0Of (q : Baochip1xState.interp) : AxiAxilAdapterState.qtype.interp :=
  (socOf q).2.1
abbrev adapter1Of (q : Baochip1xState.interp) : AxiAxilAdapterState.qtype.interp :=
  (socOf q).2.2.1
abbrev fdreOf (q : Baochip1xState.interp) : FdreState.qtype.interp :=
  (socOf q).2.2.2.1
abbrev csrOf (q : Baochip1xState.interp) : CsrSubsysState.interp :=
  (socOf q).2.2.2.2.2.2.1
abbrev csrBridgeOf (q : Baochip1xState.interp) : CsrBridgeState :=
  CsrBridgeState.ofQ (csrOf q).1
abbrev irqBanksOf (q : Baochip1xState.interp) : QVec IrqBankState.interp 20 :=
  (csrOf q).2.1
abbrev mailboxOf (q : Baochip1xState.interp) : MailboxSubsysState.interp :=
  (csrOf q).2.2.1
abbrev txFifoOf (q : Baochip1xState.interp) : SyncFifoState :=
  SyncFifoState.ofQ (mailboxOf q).1.2.2.1
abbrev rxFifoOf (q : Baochip1xState.interp) : SyncFifoState :=
  SyncFifoState.ofQ (mailboxOf q).1.2.2.2.1
abbrev mbAbortFsmOf (q : Baochip1xState.interp) : AbortFsmState :=
  AbortFsmState.ofQ (mailboxOf q).1.1.2.2.1
abbrev mcAbortFsmOf (q : Baochip1xState.interp) : AbortFsmState :=
  AbortFsmState.ofQ (mailboxOf q).2.1.1.2.2.1
abbrev ticktimerOf (q : Baochip1xState.interp) : TicktimerSusresState.interp :=
  (csrOf q).2.2.2.1
abbrev cramsocTimerOf (q : Baochip1xState.interp) : CramsocTimerState :=
  CramsocTimerState.ofQ (csrOf q).2.2.2.2.1
abbrev d11cTimeOf (q : Baochip1xState.interp) : D11cTimeState :=
  D11cTimeState.ofQ (csrOf q).2.2.2.2.2.1
abbrev coreUserOf (q : Baochip1xState.interp) : CoreUserState :=
  CoreUserState.ofQ (csrOf q).2.2.2.2.2.2.1
abbrev idleSleepOf (q : Baochip1xState.interp) : IdleSleepState :=
  IdleSleepState.ofQ (csrOf q).2.2.2.2.2.2.2.1

/-- Valid `8`-bit `CoreUser` redundant codeword set (`encodeCoreUser` image, pairwise Hamming
distance `≥ 2`, exact distance `4`). -/
def CoreUserCodeword (code : BitVec 8) : Prop :=
  ∃ u : BitVec 2, code = (encodeCoreUser (var := QType.interp) (fn := QType.interpFn)
    (.const u)).interp

/-- Combined `4`-unit Mailbox hardware invariant (`txFifo`, `rxFifo`, `mailbox` AbortFSM,
`mbClient` AbortFSM). -/
def MailboxAllHwInv (q : Baochip1xState.interp) : Prop :=
  SyncFifoHwInv (txFifoOf q) ∧
  SyncFifoHwInv (rxFifoOf q) ∧
  AbortFsmHwInv (mbAbortFsmOf q) ∧
  AbortFsmHwInv (mcAbortFsmOf q)

/-- Combined AXI4→AXI4-Lite adapter invariant on BOTH `adapter0` and `adapter1`. -/
def BothAdaptersHwInv (q : Baochip1xState.interp) : Prop :=
  AdapterRdMRreadyInv (adapter0Of q).1 ∧
  AdapterWrStateIsArch (adapter0Of q).2.1 ∧
  AdapterRdMRreadyInv (adapter1Of q).1 ∧
  AdapterWrStateIsArch (adapter1Of q).2.1

/-- Generic `I = Unit` inductive state-invariant lifter via
`Baochip1xSiliconCorrectness.transfer_hyperproperty`: any state invariant `Inv` preserved by
`qBaochip1xSiliconWrap.stepFn` under `SiliconFunctionalPins` is automatically preserved across
every cycle `t ≤ k` of any `(siliconStep ⊗ ChipRams18)` silicon run! -/
theorem transfer_state_inv_silicon
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (Inv : Baochip1xState.interp → Prop)
    (hStep : ∀ (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      SiliconFunctionalPins wInp → Inv q →
      Inv (qBaochip1xSiliconWrap.stepFn q wInp).1)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    Inv (unpackSiliconState bij invBit a0) →
    ∀ t ≤ k, Inv (unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)) := by
  have hTr := Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Unit) (k := k)
    (P := fun steps finals =>
      (if hk : 0 < k then Inv (steps () ⟨0, hk⟩).1 else Inv (finals ()).1) →
      (∀ t : Fin k, Inv (steps () t).1) ∧ Inv (finals ()).1)
    (fun q0 inP ramP hPinsP _ hInit => by
      have hQ0 : Inv (q0 ()) := by
        by_cases hk : 0 < k
        · simpa [hk, QSeqModule.stateAt] using hInit
        · have hk0 : k = 0 := by omega
          subst hk0; simpa [QSeqModule.stateAt] using hInit
      have hAll : ∀ t ≤ k, Inv
          (qBaochip1xSiliconWrap.stateAt (q0 ())
            (fun j => feedChipRams18 (ramP () j) (inP () j)) t) := by
        intro t
        induction t with
        | zero => intro _; exact hQ0
        | succ n ih =>
          intro hle
          exact hStep _ _ ((siliconFunctionalPins_feedChipRams18 _ _).mpr
            (hPinsP () n (by omega))) (ih (by omega))
      exact ⟨fun t => hAll t.val (Nat.le_of_lt t.isLt), hAll k (Nat.le_refl k)⟩)
    (fun _ => a0) (fun _ => inputs) (fun _ => ramTrace)
    (fun _ t ht => hPins t ht) (fun _ => hRun)
  dsimp only
  intro hInit t hle
  have hInit' :
      let eff := fun j => feedChipRams18 (ramTrace j) (inputs j)
      let bij := Classical.choice hCert.bijection.2.2
      if hk : 0 < k then
        Inv (unpackSiliconState bij invBit (siliconStateAt siliconStep a0 eff 0))
      else
        Inv (unpackSiliconState bij invBit (siliconStateAt siliconStep a0 eff k)) := by
    by_cases hk : 0 < k
    · simpa [hk, siliconStateAt] using hInit
    · have hk0 : k = 0 := by omega
      subst hk0; simpa [siliconStateAt] using hInit
  have ⟨hSteps, hFin⟩ := hTr hInit'
  by_cases hlt : t < k
  · exact hSteps ⟨t, hlt⟩
  · have heq : t = k := by omega
    subst heq; exact hFin

set_option maxRecDepth 200000 in
/-- Single-step whole-chip SoC & VexCore projection: when `testSe = 0#1` and `cmAtpg = 0#1`,
`qBaochip1xSiliconWrap.stepFn` steps `vexCore` identically to `qVexRiscvCore.stepFn` on
`vexInOfBaochip1x`, steps `soc` identically to `qCramAxiSoc.stepFn` on `socInOfBaochip1x`, and
forwards `socOut`'s `coreuserVex`, `sleepReq`, and `mboxRam{0,1}` directly onto `Baochip1xOut`. -/
theorem qBaochip1xSiliconWrap_step_soc
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hSe : qget(wInp.testSe) = 0#1)
    (hAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1) :
    let r := qBaochip1xSiliconWrap.stepFn q wInp
    let sIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
    let socRes := qCramAxiSoc.stepFn (socOf q) sIn
    let vexRes := Core.qVexRiscvCore.stepFn q.1 (vexInOfBaochip1x q wInp)
    let rOut := r.2
    let sOut := socRes.2
    r.1.1 = vexRes.1 ∧
    socOf r.1 = socRes.1 ∧
    qget(rOut.coreuserVex) = qget(sOut.coreuserVex) ∧
    qget(rOut.sleepReq) = qget(sOut.sleepReq) ∧
    baochip1xOutMboxRam0 rOut = socOutMboxRam0 sOut ∧
    baochip1xOutMboxRam1 rOut = socOutMboxRam1 sOut := by
  rcases wInp with ⟨tks, testSe, func, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hSe
  subst hSe
  dsimp only [socOf]
  rw [qBaochip1xSiliconWrap_stepFn_of_testSe0]
  rcases q with ⟨vexSt, sramSt, socSt, ⟨⟩⟩
  rcases func with ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
    m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset,
    ⟨aclk, sramTrm, cBist, cAtpg, icBR, icTR, dcTR, dcDR, icBQ, icTQ, dcTQ, dcDQ, ⟨⟩⟩,
    mExt, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hAtpg
  subst hAtpg
  match icBQ, icTQ, dcTQ, dcDQ with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))),
    .cons t0 (.cons t1 (.cons t2 (.cons t3 .nil))),
    .cons g0 (.cons g1 (.cons g2 (.cons g3 .nil))),
    .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))) =>
  dsimp only [baochip1xCoreStepFn]
  erw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
       FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QSeqModule.stepFn, vexInOfBaochip1x, socInOfBaochip1x,
    baochip1xOutMboxRam0, baochip1xOutMboxRam1, socOutMboxRam0, socOutMboxRam1, combEval]
  generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
  generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
  generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
  generalize (qStepVexCacheSrams.body QType.interp QType.interpFn).interp = fSram
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    mkSocInFromMoore, mkVexInFromSocOut, QVec.getD, QVec.replicate, QVec.modify]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step whole-chip `qCramAxiSoc` decomposition exposing the exact sub-steps of
`adapter0`, `adapter1`, `fdreCosim`, and `csrSubsys` (plus `coreuserVex` and `sleepReq` outputs)
without unfolding any child bodies. -/
theorem qCramAxiSoc_step_decompose
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    let res := qCramAxiSoc.stepFn st inp
    let rst := qget(inp.rst)
    let tkPos := qget(inp.ticks.tickAclkPos)
    let tkAon := qget(inp.ticks.tickAonPos)
    ∃ (ad0In ad1In : AxiAxilAdapterIn.qtype.interp) (csrIn : CsrSubsysIn.qtype.interp),
      qget(ad0In.rst) = rst ∧
      qget(ad1In.rst) = rst ∧
      qget(csrIn.rst) = rst ∧
      qget(csrIn.ticks.tickAclk) = tkPos ∧
      qget(csrIn.ticks.tickAon) = tkAon ∧
      qget(csrIn.coreUserSide.protect) = st.2.2.2.1.1 ∧
      qget(csrIn.irqBanks) = qget(inp.irqBanks) ∧
      qget(csrIn.idleMon.wfiActive) = qget(inp.idleExt.wfiActive) ∧
      let csrRes := qCsrSubsys.stepFn st.2.2.2.2.2.2.1 csrIn
      let _csrOut := csrRes.2
      let _resOut := res.2
      res.1.2.1 =
        (if rst != 0#1 then AxiAxilAdapterState.qtype.default
         else if tkPos != 0#1 then (qAxiAxilAdapter.stepFn st.2.1 ad0In).1
         else st.2.1) ∧
      res.1.2.2.1 =
        (if rst != 0#1 then AxiAxilAdapterState.qtype.default
         else if tkPos != 0#1 then (qAxiAxilAdapter.stepFn st.2.2.1 ad1In).1
         else st.2.2.1) ∧
      res.1.2.2.2.1 =
        (if rst != 0#1 then (0#1, ())
         else if tkPos != 0#1 then
           (qFdreCosim.stepFn st.2.2.2.1 (rst, qget(_csrOut.coreuserProtectCe), 1#1, ())).1
         else st.2.2.2.1) ∧
      res.1.2.2.2.2.2.2.1 = csrRes.1 ∧
      qget(_resOut.coreuserVex) = qget(_csrOut.coreuserVex) ∧
      qget(_resOut.sleepReq) = qget(_csrOut.sleepReq) := by
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
  generalize (qCrossbarAsyncRst.body QType.interp QType.interpFn).interp = cbAsyncFn
  generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
  generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
  generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = brFn
  generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step `qCsrSubsys` projection onto `CsrBridge` (`aclk↑` clock-gated). -/
theorem qCsrSubsys_step_bridge
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    let res := qCsrSubsys.stepFn st inp
    let tkAclk := qget(inp.ticks.tickAclk)
    let rst    := qget(inp.rst)
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (rst, st.1, qget(inp.csrBus), csrDatR, ())
      res.1.1 = (if tkAclk != 0#1 then qget(_brOut.next) else st.1) := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨datR, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step `qCsrSubsys` projection onto `MailboxSubsys` (`aclk↑` clock-gated). -/
theorem qCsrSubsys_step_mailbox
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    let res := qCsrSubsys.stepFn st inp
    let tkAclk := qget(inp.ticks.tickAclk)
    let rst    := qget(inp.rst)
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (rst, st.1, qget(inp.csrBus), csrDatR, ())
      let mboxRes := (mailboxSubsysFn QType.interp QType.interpFn).interp
        (st.2.2.1, (rst, qget(_brOut.txn), qget(inp.mboxSide), ()))
      res.1.2.2.1 = (if tkAclk != 0#1 then mboxRes.1 else st.2.2.1) := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨datR, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step `qCsrSubsys` projection onto `CoreUser` next-state & `coreuserVex` output. -/
theorem qCsrSubsys_step_coreUser
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    let res := qCsrSubsys.stepFn st inp
    let _resOut := res.2
    let tkAclk := qget(inp.ticks.tickAclk)
    let rst    := qget(inp.rst)
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (rst, st.1, qget(inp.csrBus), csrDatR, ())
      let cuRes := qCoreUser.stepFn st.2.2.2.2.2.2.1
        (rst, qget(_brOut.txn), qget(inp.coreUserSide), ())
      let _cuOut := cuRes.2
      res.1.2.2.2.2.2.2.1 = (if tkAclk != 0#1 then cuRes.1 else st.2.2.2.2.2.2.1) ∧
      qget(_resOut.coreuserVex) = qget(_cuOut.coreuserVex) := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨datR, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step `qCsrSubsys` projection onto `IdleSleep` next-state & `sleepReq` output. -/
theorem qCsrSubsys_step_idleSleep
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    let res := qCsrSubsys.stepFn st inp
    let _resOut := res.2
    let tkAclk := qget(inp.ticks.tickAclk)
    let tkAon  := qget(inp.ticks.tickAon)
    let rst    := qget(inp.rst)
    ∃ (irq30 : BitVec 1) (extIrq23_0 : BitVec 24),
      let _im := qget(inp.idleMon)
      let idleIn : IdleSleepIn.qtype.interp :=
        (rst, tkAclk, tkAon, qget(_im.wfiActive), irq30, extIrq23_0,
         qget(_im.ibusR), qget(_im.dbusR), qget(_im.dbusW), qget(_im.pbusR), qget(_im.pbusW), ())
      let idleRes := qIdleSleep.stepFn st.2.2.2.2.2.2.2.1 idleIn
      res.1.2.2.2.2.2.2.2.1 = idleRes.1 ∧
      qget(_resOut.sleepReq) = idleRes.2 := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨_, _, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- Single-step `qCsrSubsys` projection onto `CramsocTimer` (`aclk↑`) & `D11cTime` (`aon↑`). -/
theorem qCsrSubsys_step_timers
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    let res := qCsrSubsys.stepFn st inp
    let tkAclk := qget(inp.ticks.tickAclk)
    let tkAon  := qget(inp.ticks.tickAon)
    let rst    := qget(inp.rst)
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (rst, st.1, qget(inp.csrBus), csrDatR, ())
      let txn := qget(_brOut.txn)
      let timerRes := qCramsocTimer.stepFn st.2.2.2.2.1 (rst, txn, ())
      let d11Res := qD11cTime.stepFn st.2.2.2.2.2.1 (rst, tkAclk, tkAon, txn, ())
      res.1.2.2.2.2.1 = (if tkAclk != 0#1 then timerRes.1 else st.2.2.2.2.1) ∧
      res.1.2.2.2.2.2.1 = d11Res.1 := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨datR, rfl, rfl⟩

/-! ## 0b. Peripheral Step Helper Lemmas (`<= std3`) -/

private theorem encodeCoreUser_ite_codeword (u : BitVec 2) :
    CoreUserCodeword
      (if (BitVec.ofBool (u == 0#2) != 0#1) = true then 0x18#8
       else if (BitVec.ofBool (u == 1#2) != 0#1) = true then 0x24#8
       else if (BitVec.ofBool (u == 2#2) != 0#1) = true then 0x42#8
       else 0x81#8) := by
  rcases bv2_cases u with rfl | rfl | rfl | rfl
  · exact ⟨0#2, rfl⟩
  · exact ⟨1#2, rfl⟩
  · exact ⟨2#2, rfl⟩
  · exact ⟨3#2, rfl⟩

private theorem qCoreUser_step_out_and_codeword
    (st : CoreUserState.qtype.interp) (inp : CoreUserIn.qtype.interp) :
    let res := qCoreUser.stepFn st inp
    let _resOut := res.2
    qget(_resOut.coreuserVex) = (CoreUserState.ofQ st).pipe.coreuserVex ∧
    ((CoreUserState.ofQ res.1).pipe.coreuserVex = 0#8 ∨
      CoreUserCodeword (CoreUserState.ofQ res.1).pipe.coreuserVex) := by
  rcases st with ⟨csr, ⟨lut, users, fb, ⟨⟩⟩, ⟨en1, inv1, cv, vm, crd, mrd, ⟨⟩⟩, rb, ⟨⟩⟩
  rcases inp with ⟨rst, txn, ⟨prot, asid, priv, defU, defMm, ⟨⟩⟩, ⟨⟩⟩
  refine ⟨rfl, ?_⟩
  rcases bv1_cases rst with rfl | rfl
  · right
    dsimp only [QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, CoreUserState.ofQ,
      CoreUserPipeState.ofQ]
    generalize QType.default CoreUserState.qtype = defCu
    rcases defCu with ⟨_, _, _, _, ⟨⟩⟩
    generalize QType.default CoreUserPipeState.qtype = defPipe
    rcases defPipe with ⟨_, _, _, _, _, _, ⟨⟩⟩
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact encodeCoreUser_ite_codeword _
  · left; rfl

private theorem qFdreCosim_sticky_one (rst ce : BitVec 1) (hRst : rst = 0#1) :
    (qFdreCosim.stepFn (1#1, ()) (rst, ce, 1#1, ())).1 = (1#1, ()) := by
  subst hRst
  dsimp only [QSeqModule.stepFn, qFdreCosim, mkSeq,
    QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  rcases bv1_cases ce with rfl | rfl <;> rfl

private theorem mailboxSubsysFn_preserves_hwInv
    (st : MailboxSubsysState.interp) (inp : MailboxStepIn.qtype.interp)
    (hTx : SyncFifoHwInv (SyncFifoState.ofQ st.1.2.2.1))
    (hRx : SyncFifoHwInv (SyncFifoState.ofQ st.1.2.2.2.1))
    (hMb : AbortFsmHwInv (AbortFsmState.ofQ st.1.1.2.2.1))
    (hMc : AbortFsmHwInv (AbortFsmState.ofQ st.2.1.1.2.2.1)) :
    let st' := ((mailboxSubsysFn QType.interp QType.interpFn).interp (st, inp)).1
    SyncFifoHwInv (SyncFifoState.ofQ st'.1.2.2.1) ∧
    SyncFifoHwInv (SyncFifoState.ofQ st'.1.2.2.2.1) ∧
    AbortFsmHwInv (AbortFsmState.ofQ st'.1.1.2.2.1) ∧
    AbortFsmHwInv (AbortFsmState.ofQ st'.2.1.1.2.2.1) := by
  let abortFn : AbortFsmStepIn.qtype.interp → AbortFsmStepOut.qtype.interp := fun arg =>
    (stepAbortFsmCore (.var arg.1) (.var arg.2.1) (.var arg.2.2.1) (.var arg.2.2.2.1)).interp
  let fifoFn : SyncFifoStepIn.qtype.interp → SyncFifoStepOut.qtype.interp := fun arg =>
    (stepSyncFifoCore (.var arg.1) (.var arg.2.1) (.var arg.2.2.1) (.var arg.2.2.2.1)).interp
  have hStepGen : ∀ (aF : AbortFsmStepIn.qtype.interp → AbortFsmStepOut.qtype.interp)
      (fF : SyncFifoStepIn.qtype.interp → SyncFifoStepOut.qtype.interp),
      ∃ (rst mAb mRAb cAb cRAb fRst txWe txRe rxWe rxRe : BitVec 1),
        let st' := (stepMailboxSubsysBody aF fF (.var inp.1) (.var st) (.var inp.2.1)
          (.var inp.2.2.1)).interp.1
        st'.1.2.2.1 = (fF (fRst, txWe, txRe, st.1.2.2.1, ())).1 ∧
        st'.1.2.2.2.1 = (fF (fRst, rxWe, rxRe, st.1.2.2.2.1, ())).1 ∧
        st'.1.1.2.2.1 = (aF (rst, mAb, mRAb, st.1.1.2.2.1, ())).1 ∧
        st'.2.1.1.2.2.1 = (aF (rst, cAb, cRAb, st.2.1.1.2.2.1, ())).1 := by
    intro aF fF
    dsimp only [stepMailboxSubsysBody, stepMboxEndpoint,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  have hUnf : ((mailboxSubsysFn QType.interp QType.interpFn).interp (st, inp)).1 =
      (stepMailboxSubsysBody abortFn fifoFn (.var inp.1) (.var st) (.var inp.2.1)
        (.var inp.2.2.1)).interp.1 := rfl
  obtain ⟨rst, mAb, mRAb, cAb, cRAb, fRst, txWe, txRe, rxWe, rxRe,
    heTx, heRx, heMb, heMc⟩ := hStepGen abortFn fifoFn
  have hTxRt : SyncFifoState.toQ (SyncFifoState.ofQ st.1.2.2.1) = st.1.2.2.1 :=
    SyncFifoState.toQ_ofQ _
  have hRxRt : SyncFifoState.toQ (SyncFifoState.ofQ st.1.2.2.2.1) = st.1.2.2.2.1 :=
    SyncFifoState.toQ_ofQ _
  have hMbRt : AbortFsmState.toQ (AbortFsmState.ofQ st.1.1.2.2.1) = st.1.1.2.2.1 :=
    AbortFsmState.toQ_ofQ _
  have hMcRt : AbortFsmState.toQ (AbortFsmState.ofQ st.2.1.1.2.2.1) = st.2.1.1.2.2.1 :=
    AbortFsmState.toQ_ofQ _
  have hPresTx := (syncFifo_hwInv_preserved fRst txWe txRe (SyncFifoState.ofQ st.1.2.2.1) hTx).1
  have hPresRx := (syncFifo_hwInv_preserved fRst rxWe rxRe (SyncFifoState.ofQ st.1.2.2.2.1) hRx).1
  have hPresMb := abortFsm_hwInv_preserved rst mAb mRAb (AbortFsmState.ofQ st.1.1.2.2.1) hMb
  have hPresMc := abortFsm_hwInv_preserved rst cAb cRAb (AbortFsmState.ofQ st.2.1.1.2.2.1) hMc
  dsimp only [SyncFifoStepOut.ofQ, AbortFsmStepOut.ofQ] at hPresTx hPresRx hPresMb hPresMc
  rw [hTxRt] at hPresTx; rw [hRxRt] at hPresRx
  rw [hMbRt] at hPresMb; rw [hMcRt] at hPresMc
  dsimp only
  rw [hUnf, heTx, heRx, heMb, heMc]
  exact ⟨hPresTx, hPresRx, hPresMb, hPresMc⟩

private theorem mboxInternalCmds_no_rdw
    (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp)
    (hTx : SyncFifoHwInv (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.txFifo)))
    (hRx : SyncFifoHwInv (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.rxFifo))) :
    let txCmd := mboxInternalCmds socSt socIn ⟨0, by decide⟩
    let rxCmd := mboxInternalCmds socSt socIn ⟨1, by decide⟩
    (ramWrEn (ramCmdWr txCmd) = 1#1 → ramRdEn (ramCmdRd txCmd) = 1#1 →
      ramWrAddr (ramCmdWr txCmd) ≠ ramRdAddr (ramCmdRd txCmd)) ∧
    (ramWrEn (ramCmdWr rxCmd) = 1#1 → ramRdEn (ramCmdRd rxCmd) = 1#1 →
      ramWrAddr (ramCmdWr rxCmd) ≠ ramRdAddr (ramCmdRd rxCmd)) := by
  have hAnd1 : ∀ a b : BitVec 1, (a &&& b) = 1#1 → a = 1#1 ∧ b = 1#1 := by
    intro a b h
    rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> simp_all
  have hNeOfBne : ∀ (x y : BitVec 11), BitVec.ofBool (x != y) = 1#1 → x ≠ y := by
    intro x y h hEq
    subst hEq; simp at h
  have hFifoNe : ∀ (f : SyncFifoState), SyncFifoHwInv f →
      f.level ≠ 0#11 → f.level ≠ 1024#11 → f.produce ≠ f.consume := by
    intro f ⟨hLe, hMod⟩ h0 hF
    exact (syncFifo_no_rdw 0#1 0#1 0#1 f hMod hLe h0 hF).1
  dsimp only [mboxInternalCmds, mboxInternalCmdsFrom, ramWrEn, ramRdEn, ramWrAddr, ramRdAddr,
    ramCmdWr, ramCmdRd]
  constructor
  · intro hWr hRd
    have hWr1 := (hAnd1 _ _ hWr).1
    have hTxW := (hAnd1 _ _ hWr1).2
    have hTxNeF : (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.txFifo)).level ≠
        1024#11 := hNeOfBne _ _ hTxW
    have hTxNe0 : (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.txFifo)).level ≠
        0#11 := hNeOfBne _ _ (hAnd1 _ _ hRd).1
    exact hFifoNe _ hTx hTxNe0 hTxNeF
  · intro hWr hRd
    have hRxW := (hAnd1 _ _ (hAnd1 _ _ hWr).1).1
    have hRxNeF : (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.rxFifo)).level ≠
        1024#11 := hNeOfBne _ _ hRxW
    have hRxNe0 : (SyncFifoState.ofQ qget(socSt.csrSubsys.mailbox.mailbox.rxFifo)).level ≠
        0#11 := hNeOfBne _ _ (hAnd1 _ _ hRd).1
    exact hFifoNe _ hRx hRxNe0 hRxNeF

private theorem idleSleep_timeout_le64_step
    (st : IdleSleepState) (inp : IdleSleepIn)
    (hLe : st.timeout.activeTimeout.toNat ≤ 64) :
    let st' := IdleSleepState.ofQ
      (qIdleSleep.stepFn (IdleSleepState.toQ st) (IdleSleepIn.toQ inp)).1
    st'.timeout.activeTimeout.toNat ≤ 64 := by
  rcases bv1_cases inp.rst with hRst | hRst
  · rcases bv1_cases inp.tickAclk with hTk | hTk
    · rcases st with ⟨⟨cnt, ibA, dbRA, dbWA, pbRA, pbWA⟩, noIrq⟩
      rcases inp with ⟨rst, tkAclk, tkAon, wfi, irq30, irq23, ibR, dbR, dbW, pbR, pbW⟩
      dsimp only at hRst hTk hLe
      subst hRst; subst hTk
      dsimp only [QSeqModule.stepFn, qIdleSleep, mkSeq, stepIdleSleep,
        stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch, nextNoIrqPending,
        IdleSleepIn.toQ, IdleSleepState.toQ, IdleSleepState.ofQ,
        ActiveTimeoutState.toQ, ActiveTimeoutState.ofQ,
        IdleSleepIn.qtype, IdleSleepState.qtype, ActiveTimeoutState.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      simpa using hLe
    · exact (idleSleep_timeout_spec st inp hRst hTk).2.2.2 hLe
  · rcases st with ⟨⟨cnt, ibA, dbRA, dbWA, pbRA, pbWA⟩, noIrq⟩
    rcases inp with ⟨rst, tkAclk, tkAon, wfi, irq30, irq23, ibR, dbR, dbW, pbR, pbW⟩
    dsimp only at hRst hLe
    subst hRst
    rcases bv1_cases tkAclk with rfl | rfl
    · dsimp only [QSeqModule.stepFn, qIdleSleep, mkSeq, stepIdleSleep,
        stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch, nextNoIrqPending,
        IdleSleepIn.toQ, IdleSleepState.toQ, IdleSleepState.ofQ,
        ActiveTimeoutState.toQ, ActiveTimeoutState.ofQ,
        IdleSleepIn.qtype, IdleSleepState.qtype, ActiveTimeoutState.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      simpa using hLe
    · dsimp only [QSeqModule.stepFn, qIdleSleep, mkSeq, stepIdleSleep,
        stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch, nextNoIrqPending,
        IdleSleepIn.toQ, IdleSleepState.toQ, IdleSleepState.ofQ,
        ActiveTimeoutState.toQ, ActiveTimeoutState.ofQ,
        IdleSleepIn.qtype, IdleSleepState.qtype, ActiveTimeoutState.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
      decide

/-! ## Part 1 — 2-Trace Silicon Security Noninterference & Isolation (`<= std3`) -/

/-- **Theorem 1 (`silicon_two_trace_atpg_noninterference`):**
2-trace ATPG security noninterference directly over `(siliconStep ⊗ ChipRams18)`:
For ANY two `k`-cycle runs starting from arbitrary power-on flop vectors `a0₁, a0₂ : BitVec 11548`
whose unpacked `10,300`-FF functional states agree (`FuncFlopsEq` — differing arbitrarily across
all `1,248` `aclk↓` ATPG wrapper flops!), driven by identical functional inputs
(`SiliconFunctionalPins`) and `18`-SRAM trajectory `ramTrace`:
1. `SiliconWithRams18Run siliconStep a0₁ inputs ramTrace k` implies
   `SiliconWithRams18Run siliconStep a0₂ inputs ramTrace k`,
2. ALL `2,319` connected primary outputs are bit-for-bit identical at every cycle `t < k`, and
3. ALL `10,300` functional flip-flops remain bit-for-bit identical at every cycle `t ≤ k`! -/
theorem silicon_two_trace_atpg_noninterference
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun₁ : SiliconWithRams18Run siliconStep a0₁ inputs ramTrace k)
    (hInitFunc :
      let bij := Classical.choice hCert.bijection.2.2
      FuncFlopsEq (unpackSiliconState bij invBit a0₁) (unpackSiliconState bij invBit a0₂)) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    SiliconWithRams18Run siliconStep a0₂ inputs ramTrace k ∧
    (∀ t < k,
      siliconOutAt siliconStep a0₁ effIn t = siliconOutAt siliconStep a0₂ effIn t) ∧
    (∀ t ≤ k,
      FuncFlopsEq
        (unpackSiliconState bij invBit (siliconStateAt siliconStep a0₁ effIn t))
        (unpackSiliconState bij invBit (siliconStateAt siliconStep a0₂ effIn t))) := by
  classical
  dsimp only
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
  obtain ⟨q0₁, hRel₁, hEq₁⟩ := hCert.multiClockChip18Equiv a0₁ (ramTrace 0)
  obtain ⟨q0₂, hRel₂, hEq₂⟩ := hCert.multiClockChip18Equiv a0₂ (ramTrace 0)
  have hQInitFunc : FuncFlopsEq q0₁ q0₂ := by
    have hu₁ := unpack_unapplyRMap_of_statesRelated bij invBit hRel₁
    have hu₂ := unpack_unapplyRMap_of_statesRelated bij invBit hRel₂
    rw [← hu₁, ← hu₂]
    exact hInitFunc
  have hQSt : ∀ t ≤ k,
      FuncFlopsEq
        (qBaochip1xSiliconWrap.stateAt q0₁ effIn t)
        (qBaochip1xSiliconWrap.stateAt q0₂ effIn t) := by
    intro t
    induction t with
    | zero => intro _; exact hQInitFunc
    | succ n ih =>
      intro hle
      have hlt : n < k := by omega
      have hPn : SiliconFunctionalPins (effIn n) :=
        (siliconFunctionalPins_feedChipRams18 (ramTrace n) (inputs n)).mpr (hPins n hlt)
      exact (qBaochip1xSiliconWrap_atpg_obs_irrelevant _ _ (effIn n) hPn (ih (by omega))).2
  have hQOut : ∀ t < k,
      qBaochip1xSiliconWrap.outAt q0₁ effIn t = qBaochip1xSiliconWrap.outAt q0₂ effIn t := by
    intro t hlt
    have hPt : SiliconFunctionalPins (effIn t) :=
      (siliconFunctionalPins_feedChipRams18 (ramTrace t) (inputs t)).mpr (hPins t hlt)
    exact (qBaochip1xSiliconWrap_atpg_obs_irrelevant _ _ (effIn t) hPt
      (hQSt t (Nat.le_of_lt hlt))).1
  obtain ⟨hIff₁, hSt₁, hOut₁⟩ := hEq₁ inputs ramTrace k rfl hPins
  obtain ⟨hIff₂, hSt₂, hOut₂⟩ := hEq₂ inputs ramTrace k rfl hPins
  have hQRun₁ : QuartzWithRams18Run q0₁ inputs ramTrace k := hIff₁.mp hRun₁
  have hQRun₂ : QuartzWithRams18Run q0₂ inputs ramTrace k := by
    intro t ht
    have h1 := hQRun₁ t ht
    rwa [hQOut t ht] at h1
  refine ⟨hIff₂.mpr hQRun₂, fun t ht => ?_, fun t hle => ?_⟩
  · rw [← hOut₁ t ht, ← hOut₂ t ht, hQOut t ht]
  · have hu₁ := unpack_unapplyRMap_of_statesRelated bij invBit (hSt₁ t hle)
    have hu₂ := unpack_unapplyRMap_of_statesRelated bij invBit (hSt₂ t hle)
    dsimp only [unpackSiliconState]
    rw [hu₁, hu₂]
    exact hQSt t hle

/-- **Theorem 2 (`silicon_two_trace_coreuser_hamming_separation`):**
Direct `I = Bool` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`:
For ANY two independent `k`-cycle `(siliconStep ⊗ ChipRams18)` silicon runs `i ∈ Bool`, at every
cycle `t < k`, if the two runs carry distinct valid `2`-bit `CoreUser` IDs (`u₁ ≠ u₂`) in their
registered `CoreUser` pipe stages, then the physical `8`-bit `coreuserVex` pins projected from
their `2,319`-bit silicon outputs have Hamming distance `≥ 2` (`popcount8 (c₁ ^^^ c₂) ≥ 2`)! -/
theorem silicon_two_trace_coreuser_hamming_separation
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (k : Nat) (a0 : Bool → BitVec Baochip1xState.size)
    (inputs : Bool → Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Bool → Nat → ChipRams18)
    (hPins : ∀ i t, t < k → SiliconFunctionalPins (inputs i t))
    (hRuns : ∀ i, SiliconWithRams18Run siliconStep (a0 i) (inputs i) (ramTrace i) k) :
    let bij := Classical.choice hCert.bijection.2.2
    ∀ t : Fin k,
      let eff := fun i j => feedChipRams18 (ramTrace i j) (inputs i j)
      let st0 := unpackSiliconState bij invBit
        (siliconStateAt siliconStep (a0 false) (eff false) t.val)
      let st1 := unpackSiliconState bij invBit
        (siliconStateAt siliconStep (a0 true) (eff true) t.val)
      let o0 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0 false) (eff false) t.val)
      let o1 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0 true) (eff true) t.val)
      o0 = (coreUserOf st0).pipe.coreuserVex ∧
      o1 = (coreUserOf st1).pipe.coreuserVex ∧
      (∀ u0 u1 : BitVec 2, u0 ≠ u1 →
        (coreUserOf st0).pipe.coreuserVex =
          (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u0)).interp →
        (coreUserOf st1).pipe.coreuserVex =
          (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u1)).interp →
        popcount8 (o0 ^^^ o1) ≥ 2) := by
  exact Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Bool) (k := k)
    (P := fun steps _ =>
      ∀ t : Fin k,
        let st0 := (steps false t).1
        let st1 := (steps true t).1
        let o0 := siliconOutCoreuserVex (steps false t).2.2
        let o1 := siliconOutCoreuserVex (steps true t).2.2
        o0 = (coreUserOf st0).pipe.coreuserVex ∧
        o1 = (coreUserOf st1).pipe.coreuserVex ∧
        (∀ u0 u1 : BitVec 2, u0 ≠ u1 →
          (coreUserOf st0).pipe.coreuserVex =
            (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u0)).interp →
          (coreUserOf st1).pipe.coreuserVex =
            (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u1)).interp →
          popcount8 (o0 ^^^ o1) ≥ 2))
    (fun q0 inP ramP hPinsP _ t => by
      have hPinEq : ∀ i : Bool,
          let eff := fun j => feedChipRams18 (ramP i j) (inP i j)
          siliconOutCoreuserVex
            (projSiliconOut (qBaochip1xSiliconWrap.outAt (q0 i) eff t.val)) =
          (coreUserOf (qBaochip1xSiliconWrap.stateAt (q0 i) eff t.val)).pipe.coreuserVex := by
        intro i
        dsimp only [QSeqModule.outAt]
        rw [siliconOutCoreuserVex_projSiliconOut]
        let curQ := qBaochip1xSiliconWrap.stateAt (q0 i)
          (fun j => feedChipRams18 (ramP i j) (inP i j)) t.val
        let curIn := feedChipRams18 (ramP i t.val) (inP i t.val)
        have hPn := (siliconFunctionalPins_feedChipRams18 (ramP i t.val) (inP i t.val)).mpr
          (hPinsP i t.val t.isLt)
        have hSoc := qBaochip1xSiliconWrap_step_soc curQ curIn hPn.1 hPn.2.2.2.2.1
        obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, _, hCv, _⟩ :=
          qCramAxiSoc_step_decompose (socOf curQ)
            (socInOfBaochip1x curQ qget(curIn.ticks) qget(curIn.func))
        obtain ⟨csrDatR, _, hCuOut⟩ :=
          qCsrSubsys_step_coreUser (csrOf curQ) csrIn
        let brO := (csrBridgeFn QType.interp QType.interpFn).interp
          (qget(csrIn.rst), (csrOf curQ).1, qget(csrIn.csrBus), csrDatR, ())
        have hCu := qCoreUser_step_out_and_codeword (csrOf curQ).2.2.2.2.2.2.1
          (qget(csrIn.rst), qget(brO.txn), qget(csrIn.coreUserSide), ())
        rw [hSoc.2.2.1, hCv, hCuOut, hCu.1]
      have h0 := hPinEq false
      have h1 := hPinEq true
      refine ⟨h0, h1, fun u0 u1 hne he0 he1 => ?_⟩
      rw [h0, h1, he0, he1]
      exact coreUser_encode_hamming_ge_2 u0 u1 hne)
    a0 inputs ramTrace hPins hRuns

/-- **Theorem 3 (`silicon_coreuser_sticky_lock_on_silicon`):**
Directly on any `k`-cycle `(siliconStep ⊗ ChipRams18)` silicon run with `rst = 0#1` across all
`k` cycles:
1. **Sticky lock (`fdreCosim`):** once `fdreCosim.q = 1#1` at cycle `0`, `fdreCosim.q = 1#1` holds
   at EVERY cycle `t ≤ k` across arbitrary `5`-clock ticks!
2. **CAM & Control Shadow Freeze:** the entire `8`-entry `CoreUser` ASID→user CAM (`lut`, `users`,
   `fallbackUser`), `enable1`, and `invertPriv1` remain **100% frozen** across all `t ≤ k`
   regardless of any CSR writes or CPU execution!
3. **Codeword Validity:** on every cycle `t < k`, the physical `8`-bit `coreuserVex` silicon pin
   equals `pipe.coreuserVex`, and every post-cycle `pipe.coreuserVex` is either `0#8`, a valid
   Hamming-distance-`≥ 2` `CoreUserCodeword`, or held unchanged on `aclkPos = 0#1`! -/
theorem silicon_coreuser_sticky_lock_on_silicon
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hNoRst : ∀ t < k, (inputs t).2.2.1.1 = 0#1)
    (hLocked0 :
      let bij := Classical.choice hCert.bijection.2.2
      (fdreOf (unpackSiliconState bij invBit a0)).1 = 1#1) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    (∀ t ≤ k,
      (fdreOf (stAt t)).1 = 1#1 ∧
      (coreUserOf (stAt t)).cam = (coreUserOf (stAt 0)).cam ∧
      (coreUserOf (stAt t)).pipe.enable1 = (coreUserOf (stAt 0)).pipe.enable1 ∧
      (coreUserOf (stAt t)).pipe.invertPriv1 = (coreUserOf (stAt 0)).pipe.invertPriv1) ∧
    (∀ t < k,
      siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn t) =
        (coreUserOf (stAt t)).pipe.coreuserVex ∧
      ((coreUserOf (stAt (t + 1))).pipe.coreuserVex = 0#8 ∨
        CoreUserCodeword (coreUserOf (stAt (t + 1))).pipe.coreuserVex ∨
        (coreUserOf (stAt (t + 1))).pipe.coreuserVex =
          (coreUserOf (stAt t)).pipe.coreuserVex)) := by
  classical
  dsimp only
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  obtain ⟨_, hStRel, hOutEq⟩ := hEq inputs ramTrace k rfl hPins
  have hQ0Eq : unpackSiliconState bij invBit a0 = q0 :=
    unpack_unapplyRMap_of_statesRelated bij invBit hRel0
  have hLockQ0 : (fdreOf q0).1 = 1#1 := by rw [← hQ0Eq]; exact hLocked0
  have hInd : ∀ t ≤ k,
      let qt := qBaochip1xSiliconWrap.stateAt q0 effIn t
      (fdreOf qt).1 = 1#1 ∧
      (coreUserOf qt).cam = (coreUserOf q0).cam ∧
      (coreUserOf qt).pipe.enable1 = (coreUserOf q0).pipe.enable1 ∧
      (coreUserOf qt).pipe.invertPriv1 = (coreUserOf q0).pipe.invertPriv1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hLockQ0, rfl, rfl, rfl⟩
    | succ n ih =>
      intro hle
      have hlt : n < k := by omega
      obtain ⟨hLn, hCam, hEn, hInv⟩ := ih (by omega)
      let curIn := effIn n
      have hPn := (siliconFunctionalPins_feedChipRams18 (ramTrace n) (inputs n)).mpr (hPins n hlt)
      have hRst : qget(curIn.func.rst) = 0#1 := hNoRst n hlt
      have hSoc := qBaochip1xSiliconWrap_step_soc (qBaochip1xSiliconWrap.stateAt q0 effIn n)
        curIn hPn.1 hPn.2.2.2.2.1
      let sIn := socInOfBaochip1x (qBaochip1xSiliconWrap.stateAt q0 effIn n)
        qget(curIn.ticks) qget(curIn.func)
      obtain ⟨_, _, csrIn, _, _, hCsrRst, _, _, hCsrProt, _, _,
        _, _, hFd', hCsr', _, _⟩ :=
        qCramAxiSoc_step_decompose (socOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)) sIn
      have hSocInRst : qget(sIn.rst) = 0#1 := hRst
      obtain ⟨csrDatR, hCu', _⟩ :=
        qCsrSubsys_step_coreUser (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)) csrIn
      have hFdEq : fdreOf (qBaochip1xSiliconWrap.stateAt q0 effIn (n + 1)) = (1#1, ()) := by
        dsimp only [QSeqModule.stateAt, fdreOf]
        rw [hSoc.2.1, hFd', hSocInRst]
        simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have hFdCur : (socOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)).2.2.2.1 = (1#1, ()) := by
          rcases h : (socOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)).2.2.2.1 with ⟨fq, ⟨⟩⟩
          dsimp only [fdreOf] at hLn
          rw [h] at hLn
          change fq = 1#1 at hLn
          subst hLn; rfl
        rw [hFdCur]
        by_cases hTk : (qget(sIn.ticks.tickAclkPos) != 0#1) = true
        · simp only [hTk, ↓reduceIte]
          exact qFdreCosim_sticky_one 0#1 _ rfl
        · simp only [hTk]; rfl
      have hCuStep :
          let cu' := coreUserOf (qBaochip1xSiliconWrap.stateAt q0 effIn (n + 1))
          let cu := coreUserOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)
          cu'.cam = cu.cam ∧ cu'.pipe.enable1 = cu.pipe.enable1 ∧
          cu'.pipe.invertPriv1 = cu.pipe.invertPriv1 := by
        dsimp only [QSeqModule.stateAt, coreUserOf, csrOf]
        rw [hSoc.2.1, hCsr', hCu']
        split
        · have hRst0 : qget(csrIn.rst) = 0#1 := hCsrRst.trans hSocInRst
          have hProt1 : (CoreUserSideIn.ofQ qget(csrIn.coreUserSide)).protect = 1#1 :=
            hCsrProt.trans hLn
          have hCuRt : (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)).2.2.2.2.2.2.1 =
              CoreUserState.toQ (coreUserOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)) :=
            (CoreUserState.toQ_ofQ _).symm
          let brO := (csrBridgeFn QType.interp QType.interpFn).interp
            (qget(csrIn.rst), (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn n)).1,
             qget(csrIn.csrBus), csrDatR, ())
          have hInEq : (qget(csrIn.rst), qget(brO.txn), qget(csrIn.coreUserSide), ()) =
            CoreUserIn.toQ { rst := 0#1, txn := CsrTxn.ofQ qget(brO.txn),
                             side := CoreUserSideIn.ofQ qget(csrIn.coreUserSide) } := by
            rw [hRst0]
            dsimp only [CoreUserIn.toQ]
            rw [CsrTxn.toQ_ofQ, CoreUserSideIn.toQ_ofQ]
          have hFrz := coreUser_protect_freezes_cam
            (coreUserOf (qBaochip1xSiliconWrap.stateAt q0 effIn n))
            (CsrTxn.ofQ qget(brO.txn)) (CoreUserSideIn.ofQ qget(csrIn.coreUserSide)) hProt1
          rw [← hCuRt, ← hInEq] at hFrz
          exact hFrz
        · exact ⟨rfl, rfl, rfl⟩
      refine ⟨by rw [hFdEq], hCuStep.1.trans hCam, hCuStep.2.1.trans hEn,
        hCuStep.2.2.trans hInv⟩
  refine ⟨fun t hle => ?_, fun t hlt => ?_⟩
  · have hUnp := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel t hle)
    have hUnp0 := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel 0 (Nat.zero_le k))
    dsimp only [unpackSiliconState]
    rw [hUnp, hUnp0]
    exact hInd t hle
  · have hUnp := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel t (Nat.le_of_lt hlt))
    have hUnp1 := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel (t + 1) (by omega))
    dsimp only [unpackSiliconState]
    rw [← hOutEq t hlt, hUnp, hUnp1, siliconOutCoreuserVex_projSiliconOut]
    let curQ := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let curIn := effIn t
    have hPn := (siliconFunctionalPins_feedChipRams18 (ramTrace t) (inputs t)).mpr (hPins t hlt)
    have hSoc := qBaochip1xSiliconWrap_step_soc curQ curIn hPn.1 hPn.2.2.2.2.1
    obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, hCsr', hCv, _⟩ :=
      qCramAxiSoc_step_decompose (socOf curQ)
        (socInOfBaochip1x curQ qget(curIn.ticks) qget(curIn.func))
    obtain ⟨csrDatR, hCu', hCuOut⟩ :=
      qCsrSubsys_step_coreUser (csrOf curQ) csrIn
    let brO := (csrBridgeFn QType.interp QType.interpFn).interp
      (qget(csrIn.rst), (csrOf curQ).1, qget(csrIn.csrBus), csrDatR, ())
    have hCu := qCoreUser_step_out_and_codeword (csrOf curQ).2.2.2.2.2.2.1
      (qget(csrIn.rst), qget(brO.txn), qget(csrIn.coreUserSide), ())
    refine ⟨by dsimp only [QSeqModule.outAt]; rw [hSoc.2.2.1, hCv, hCuOut, hCu.1], ?_⟩
    dsimp only [QSeqModule.stateAt, coreUserOf, csrOf]
    rw [hSoc.2.1, hCsr', hCu']
    split
    · rcases hCu.2 with h0 | hCw
      · exact Or.inl h0
      · exact Or.inr (Or.inl hCw)
    · exact Or.inr (Or.inr rfl)

/-- **Theorem 4 (`silicon_jtag_debug_idle_isolation`):**
Multi-cycle `412`-FF JTAG/Debug decoupling directly on `(siliconStep ⊗ ChipRams18)`:
Starting with `DebugAclkIdle`, whenever on every cycle `t < k` with `aclkPos = 1#1` the JTAG CDC
toggle is quiescent and CPU emits no EBREAK, `DebugAclkIdle` is preserved at EVERY cycle `t ≤ k`
on the unpacked silicon state (across both `aclkPos = 1#1` and `aclkPos = 0#1` cycles)! -/
theorem silicon_jtag_debug_idle_isolation
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hIdle0 :
      let bij := Classical.choice hCert.bijection.2.2
      DebugAclkIdle (unpackSiliconState bij invBit a0).1.2.1)
    (hQuiescent :
      let bij := Classical.choice hCert.bijection.2.2
      let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
      ∀ t < k,
        let qt := unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
        (inputs t).1.1 = 1#1 →
        qt.1.2.2.1.2.1.1 = qt.1.2.1.2.2.1.1.1 ∧
        (let vexIn := vexInOfBaochip1x qt (effIn t)
         let dbgMoore := combEval Arch.VexRiscv.Debug.debugAclkMooreOut qt.1.2.1
         let (_t, rst, _dr, rv, irq, _jg, ib, db, sr, ()) := vexIn
         (combEval stepCpuAclk
           (qt.1.1, (rst, rv, irq, ib, db, sr, dbgMoore, qt.1.2.2.2.1.1, ()))).2.2.1.2.1.1 =
             0#1)) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    ∀ t ≤ k,
      DebugAclkIdle
        (unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)).1.2.1 := by
  classical
  dsimp only
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  obtain ⟨_, hStRel, _⟩ := hEq inputs ramTrace k rfl hPins
  intro t
  induction t with
  | zero => intro _; exact hIdle0
  | succ n ih =>
    intro hle
    have hlt : n < k := by omega
    have hIdleN := ih (by omega)
    have hRelN := hStRel n (by omega)
    have hRelN1 := hStRel (n + 1) hle
    have hUnpN : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn n) =
        qBaochip1xSiliconWrap.stateAt q0 effIn n :=
      unpack_unapplyRMap_of_statesRelated bij invBit hRelN
    have hUnpN1 : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn (n + 1)) =
        qBaochip1xSiliconWrap.stateAt q0 effIn (n + 1) :=
      unpack_unapplyRMap_of_statesRelated bij invBit hRelN1
    dsimp only [unpackSiliconState] at hIdleN hUnpN hUnpN1 ⊢
    rw [hUnpN] at hIdleN
    rw [hUnpN1]
    rcases bv1_cases (inputs n).1.1 with hTk0 | hTk1
    · let curIn := effIn n
      have hPn := (siliconFunctionalPins_feedChipRams18 (ramTrace n) (inputs n)).mpr (hPins n hlt)
      have hSoc := qBaochip1xSiliconWrap_step_soc
        (qBaochip1xSiliconWrap.stateAt q0 effIn n) curIn hPn.1 hPn.2.2.2.2.1
      have hQ := Core.qVexRiscvCore_aclk_quiescent
        (qBaochip1xSiliconWrap.stateAt q0 effIn n).1
        (vexInOfBaochip1x (qBaochip1xSiliconWrap.stateAt q0 effIn n) curIn) hTk0
      change DebugAclkIdle (qBaochip1xSiliconWrap.stepFn
        (qBaochip1xSiliconWrap.stateAt q0 effIn n) curIn).1.1.2.1
      rw [hSoc.1, hQ.2]
      exact hIdleN
    · have hPn : SiliconFunctionalPins (effIn n) :=
        (siliconFunctionalPins_feedChipRams18 _ _).mpr (hPins n hlt)
      have ⟨hFcc, hNoEb⟩ := hQuiescent n hlt hTk1
      dsimp only [unpackSiliconState] at hFcc hNoEb
      rw [hUnpN] at hFcc hNoEb
      obtain ⟨q', hRel', hIdle'⟩ := hCert.debugDecoupling412
        (qBaochip1xSiliconWrap.stateAt q0 effIn n)
        (siliconStateAt siliconStep a0 effIn n)
        (effIn n) hPn hRelN hTk1 hIdleN hFcc hNoEb
      have hEqQ : q' = qBaochip1xSiliconWrap.stateAt q0 effIn (n + 1) := by
        have h1 := unpack_unapplyRMap_of_statesRelated bij invBit hRel'
        have h2 := unpack_unapplyRMap_of_statesRelated bij invBit hRelN1
        exact h1.symm.trans h2
      rwa [← hEqQ]

/-! ## Part 2 — 1-Trace Silicon SoC Datasheet & Fabric Invariants (`I = Unit`) -/

/-- **Theorem 5 (`silicon_axi_adapters_invariants`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring `AxiFabricSpecs.{adapter_rd_mRready_inv_preserved, adapter_wr_state_isArch}` onto
BOTH `adapter0` (M0 → `p_axi_*`) and `adapter1` (M1 → `CsrSubsys`) across every cycle of ANY
`k`-cycle multi-clock `(siliconStep ⊗ ChipRams18)` silicon run! -/
theorem silicon_axi_adapters_invariants
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    BothAdaptersHwInv (stAt 0) →
    ∀ t ≤ k, BothAdaptersHwInv (stAt t) := by
  refine transfer_state_inv_silicon hCert BothAdaptersHwInv ?_ a0 inputs ramTrace k hPins hRun
  intro q wInp hP ⟨h0R, h0W, h1R, h1W⟩
  have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
  obtain ⟨ad0In, ad1In, _, _, _, _, _, _, _, _, _, hAd0', hAd1', _, _, _, _⟩ :=
    qCramAxiSoc_step_decompose (socOf q) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
  have hDefRd : AdapterRdMRreadyInv AxiAxilAdapterState.qtype.default.1 := by
    intro h; change 0#1 = 1#1 at h; exact absurd h (by decide)
  have hDefWr : AdapterWrStateIsArch AxiAxilAdapterState.qtype.default.2.1 := trivial
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [adapter0Of]; rw [hSoc.2.1, hAd0']
    split
    · exact hDefRd
    · split
      · exact adapter_rd_mRready_inv_preserved _ ad0In h0R
      · exact h0R
  · dsimp only [adapter0Of]; rw [hSoc.2.1, hAd0']
    split
    · exact hDefWr
    · split
      · exact adapter_wr_state_isArch _ ad0In h0W
      · exact h0W
  · dsimp only [adapter1Of]; rw [hSoc.2.1, hAd1']
    split
    · exact hDefRd
    · split
      · exact adapter_rd_mRready_inv_preserved _ ad1In h1R
      · exact h1R
  · dsimp only [adapter1Of]; rw [hSoc.2.1, hAd1']
    split
    · exact hDefWr
    · split
      · exact adapter_wr_state_isArch _ ad1In h1W
      · exact h1W

/-- **Theorem 6 (`silicon_csr_bridge_hwInv_and_aw_ar_mutex`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring `SocLiveDatasheetSpecs.{csrBridge_hwInv_preserved, csrBridge_aw_ar_mutex}` onto
`(siliconStep ⊗ ChipRams18)`:
1. `CsrBridgeHwInv` is inductively preserved across ALL `k` cycles and arbitrary 5-clock ticks, and
2. On every cycle `t < k`, the internal AXI4-Lite→CSR bridge satisfies `¬(awReady ∧ arReady)` and
   always returns `OKAY` (`bResp = 0#2 ∧ rResp = 0#2`)! -/
theorem silicon_csr_bridge_hwInv_and_aw_ar_mutex
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    (CsrBridgeHwInv (csrBridgeOf (stAt 0)) → ∀ t ≤ k, CsrBridgeHwInv (csrBridgeOf (stAt t))) ∧
    (∀ t < k, ∀ (rst : BitVec 1) (bus : CsrBusCore) (datR : BitVec 32),
      let out := CsrBridgeStepOut.ofQ ((csrBridgeFn QType.interp QType.interpFn).interp
        (CsrBridgeStepIn.toQ { rst := rst, st := csrBridgeOf (stAt t), bus := bus, datR := datR }))
      ¬(out.rsp.awReady = 1#1 ∧ out.rsp.arReady = 1#1) ∧
      out.rsp.bResp = 0#2 ∧ out.rsp.rResp = 0#2) := by
  refine ⟨?_, fun _ _ rst bus datR => csrBridge_aw_ar_mutex rst _ bus datR⟩
  refine transfer_state_inv_silicon hCert (fun q => CsrBridgeHwInv (csrBridgeOf q)) ?_
    a0 inputs ramTrace k hPins hRun
  intro q wInp hP hInv
  have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
  obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, hCsr', _, _⟩ :=
    qCramAxiSoc_step_decompose (socOf q) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
  obtain ⟨csrDatR, hBr'⟩ :=
    qCsrSubsys_step_bridge (csrOf q) csrIn
  dsimp only [csrBridgeOf, csrOf]
  rw [hSoc.2.1, hCsr', hBr']
  split
  · have hBrRt : (csrOf q).1 = CsrBridgeState.toQ (csrBridgeOf q) :=
      (CsrBridgeState.toQ_ofQ _).symm
    have hInEq : (qget(csrIn.rst), (csrOf q).1, qget(csrIn.csrBus), csrDatR, ()) =
        CsrBridgeStepIn.toQ { rst := qget(csrIn.rst), st := csrBridgeOf q,
                              bus := CsrBusCore.ofQ qget(csrIn.csrBus), datR := csrDatR } := by
      rw [hBrRt]
      dsimp only [CsrBridgeStepIn.toQ]
      rw [CsrBusCore.toQ_ofQ]
    have hPres := csrBridge_hwInv_preserved qget(csrIn.rst) (csrBridgeOf q)
      (CsrBusCore.ofQ qget(csrIn.csrBus)) csrDatR hInv
    dsimp only [CsrBridgeStepOut.ofQ] at hPres
    rwa [← hInEq] at hPres
  · exact hInv

/-- **Theorem 7 (`silicon_mailbox_fifo_abort_invariants_and_no_rdw`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring ALL `4` Mailbox invariants (`txFifo`/`rxFifo` `SyncFifoHwInv` + `mailbox`/`mbClient`
`AbortFsmHwInv`) AND **unconditional physical SRAM Zero-RDW** onto `(siliconStep ⊗ ChipRams18)`:
1. Starting with `MailboxAllHwInv`, all `4` invariants hold at EVERY cycle `t ≤ k` across
   arbitrary `5`-clock ticks, AND
2. On every cycle `t < k`, BOTH cut `1024×32` Mailbox SRAM commands (`mbox 0` = TX, `mbox 1` = RX)
   projected directly from the `2,319`-bit silicon output satisfy `wr_en = 1#1 → rd_en = 1#1 →
   wr_addr ≠ rd_addr` (zero simultaneous read/write hazard on silicon SRAM macros)! -/
theorem silicon_mailbox_fifo_abort_invariants_and_no_rdw
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    MailboxAllHwInv (stAt 0) →
    (∀ t ≤ k, MailboxAllHwInv (stAt t)) ∧
    (∀ t < k, ∀ c : Fin 2,
      let cmd := (projChipRams18Cmds (siliconOutAt siliconStep a0 effIn t)).mbox c
      ramWrEn (ramCmdWr cmd) = 1#1 → ramRdEn (ramCmdRd cmd) = 1#1 →
      ramWrAddr (ramCmdWr cmd) ≠ ramRdAddr (ramCmdRd cmd)) := by
  have hStepInv : ∀ (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      SiliconFunctionalPins wInp → MailboxAllHwInv q →
      MailboxAllHwInv (qBaochip1xSiliconWrap.stepFn q wInp).1 := by
    intro q wInp hP ⟨hTx, hRx, hMb, hMc⟩
    have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
    obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, hCsr', _, _⟩ :=
      qCramAxiSoc_step_decompose (socOf q) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
    obtain ⟨_, hMb'⟩ :=
      qCsrSubsys_step_mailbox (csrOf q) csrIn
    dsimp only [MailboxAllHwInv, txFifoOf, rxFifoOf, mbAbortFsmOf, mcAbortFsmOf, mailboxOf, csrOf]
    rw [hSoc.2.1, hCsr', hMb']
    split
    · exact mailboxSubsysFn_preserves_hwInv _ _ hTx hRx hMb hMc
    · exact ⟨hTx, hRx, hMb, hMc⟩
  have hCmdNoRdw : ∀ (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      SiliconFunctionalPins wInp → MailboxAllHwInv q →
      ∀ c : Fin 2,
        let cmd :=
          (projChipRams18Cmds (projSiliconOut (qBaochip1xSiliconWrap.stepFn q wInp).2)).mbox c
        ramWrEn (ramCmdWr cmd) = 1#1 → ramRdEn (ramCmdRd cmd) = 1#1 →
        ramWrAddr (ramCmdWr cmd) ≠ ramRdAddr (ramCmdRd cmd) := by
    intro q wInp hP ⟨hTx, hRx, _, _⟩ c
    rw [projChipRams18Cmd_of_projSiliconOut]
    have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
    let sIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
    have hMbBist : qget(sIn.mboxSram.cmBist) = 0#1 := hP.2.2.2.2.2.1
    have hMbAtpg : qget(sIn.mboxSram.cmAtpg) = 0#1 := hP.2.2.2.2.2.2.1
    have hTrans := qCramAxiSoc_projMboxCmds_transparent (socOf q) sIn hMbBist hMbAtpg
    have hNoRdw := mboxInternalCmds_no_rdw (socOf q) sIn hTx hRx
    dsimp only [projChipRams18Cmd]
    rw [hSoc.2.2.2.2.1, hSoc.2.2.2.2.2, hTrans.1]
    rcases c with ⟨ci, hci⟩
    match ci, hci with
    | 0, _ => exact hNoRdw.1
    | 1, _ => exact hNoRdw.2
  have hTr := Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Unit) (k := k)
    (P := fun steps _ =>
      ∀ (t : Fin k) (c : Fin 2),
        MailboxAllHwInv (steps () t).1 →
        let cmd := (projChipRams18Cmds (steps () t).2.2).mbox c
        ramWrEn (ramCmdWr cmd) = 1#1 → ramRdEn (ramCmdRd cmd) = 1#1 →
        ramWrAddr (ramCmdWr cmd) ≠ ramRdAddr (ramCmdRd cmd))
    (fun q0 inP ramP hPinsP _ t c hInvT =>
      hCmdNoRdw _ _ ((siliconFunctionalPins_feedChipRams18 _ _).mpr (hPinsP () t.val t.isLt))
        hInvT c)
    (fun _ => a0) (fun _ => inputs) (fun _ => ramTrace)
    (fun _ t ht => hPins t ht) (fun _ => hRun)
  dsimp only
  intro hInit
  have hInvAll :=
    transfer_state_inv_silicon hCert MailboxAllHwInv hStepInv a0 inputs ramTrace k hPins hRun hInit
  exact ⟨hInvAll, fun t hlt c => hTr ⟨t, hlt⟩ c (hInvAll t (Nat.le_of_lt hlt))⟩

/-- **Theorem 8 (`silicon_ticktimer_lockout_and_alarm_spec`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring `SocLiveDatasheetSpecs.{ticktimer_lockout_suppresses_alarm, ticktimer_alarm_iff}`
directly onto every cycle of a `(siliconStep ⊗ ChipRams18)` silicon run! -/
theorem silicon_ticktimer_lockout_and_alarm_spec
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    ∀ t < k, ∀ inp : TicktimerSusresStepIn,
      let tt := ticktimerOf (stAt t)
      let out := TicktimerSusresOut.ofQ
        ((ticktimerSusresStepFn QType.interp QType.interpFn).interp
          (tt, TicktimerSusresStepIn.toQ inp)).2
      (tt.2.1.2.1.2.2.2.1 = 1#1 → out.ticktimerIrq = 0#1) ∧
      (tt.2.1.2.1.2.2.2.1 = 0#1 →
        (out.ticktimerIrq = 1#1 ↔
          tt.1.2.1.2.2.2.1 = 1#1 ∧ tt.1.2.1.2.1 ≤ tt.2.1.2.2.1.2.2.2.2.2.2.1.1)) := by
  have hTr := Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Unit) (k := k)
    (P := fun steps _ =>
      ∀ (t : Fin k) (inp : TicktimerSusresStepIn),
        let tt := ticktimerOf (steps () t).1
        let out := TicktimerSusresOut.ofQ
          ((ticktimerSusresStepFn QType.interp QType.interpFn).interp
            (tt, TicktimerSusresStepIn.toQ inp)).2
        (tt.2.1.2.1.2.2.2.1 = 1#1 → out.ticktimerIrq = 0#1) ∧
        (tt.2.1.2.1.2.2.2.1 = 0#1 →
          (out.ticktimerIrq = 1#1 ↔
            tt.1.2.1.2.2.2.1 = 1#1 ∧ tt.1.2.1.2.1 ≤ tt.2.1.2.2.1.2.2.2.2.2.2.1.1)))
    (fun _ _ _ _ _ t inp =>
      ⟨fun hL => (ticktimer_lockout_suppresses_alarm _ inp hL).2,
       fun hU => ticktimer_alarm_iff _ inp hU⟩)
    (fun _ => a0) (fun _ => inputs) (fun _ => ramTrace)
    (fun _ t ht => hPins t ht) (fun _ => hRun)
  dsimp only
  intro t hlt inp
  exact hTr ⟨t, hlt⟩ inp

/-- **Theorem 9 (`silicon_idleSleep_sleepReq_and_timeout_inv`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring `SocLiveDatasheetSpecs.{idleSleep_sleepReady_iff, idleSleep_timeout_spec}` onto
`(siliconStep ⊗ ChipRams18)`:
1. `activeTimeout.toNat ≤ 64` is inductively preserved across ALL `k` cycles and arbitrary `5`-clock
   ticks on silicon, AND
2. Whenever the physical `sleepReq` pin extracted from the `2,319`-bit silicon output is `1#1` at
   cycle `t < k`, `noIrqPending = 1#1` and `activeTimeout = 0#7` hold on the unpacked silicon state!
-/
theorem silicon_idleSleep_sleepReq_and_timeout_inv
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    ((idleSleepOf (stAt 0)).timeout.activeTimeout.toNat ≤ 64 →
      ∀ t ≤ k, (idleSleepOf (stAt t)).timeout.activeTimeout.toNat ≤ 64) ∧
    (∀ t < k,
      siliconOutSleepReq (siliconOutAt siliconStep a0 effIn t) = 1#1 →
      (idleSleepOf (stAt t)).noIrqPending = 1#1 ∧
      (idleSleepOf (stAt t)).timeout.activeTimeout = 0#7) := by
  have hStepInv : ∀ (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      SiliconFunctionalPins wInp →
      (idleSleepOf q).timeout.activeTimeout.toNat ≤ 64 →
      (idleSleepOf (qBaochip1xSiliconWrap.stepFn q wInp).1).timeout.activeTimeout.toNat ≤ 64 := by
    intro q wInp hP hLe
    have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
    obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, hCsr', _, _⟩ :=
      qCramAxiSoc_step_decompose (socOf q) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
    obtain ⟨irq30, extIrq23_0, hIdle', _⟩ :=
      qCsrSubsys_step_idleSleep (csrOf q) csrIn
    dsimp only [idleSleepOf, csrOf]
    rw [hSoc.2.1, hCsr', hIdle']
    let im := qget(csrIn.idleMon)
    let idleIn : IdleSleepIn.qtype.interp :=
      (qget(csrIn.rst), qget(csrIn.ticks.tickAclk), qget(csrIn.ticks.tickAon),
       qget(im.wfiActive), irq30, extIrq23_0,
       qget(im.ibusR), qget(im.dbusR), qget(im.dbusW), qget(im.pbusR), qget(im.pbusW), ())
    have hStep := idleSleep_timeout_le64_step (idleSleepOf q) (IdleSleepIn.ofQ idleIn) hLe
    rw [IdleSleepState.toQ_ofQ, IdleSleepIn.toQ_ofQ] at hStep
    exact hStep
  have hSleepPin : ∀ (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp),
      SiliconFunctionalPins wInp →
      siliconOutSleepReq (projSiliconOut (qBaochip1xSiliconWrap.stepFn q wInp).2) = 1#1 →
      (idleSleepOf q).noIrqPending = 1#1 ∧ (idleSleepOf q).timeout.activeTimeout = 0#7 := by
    intro q wInp hP hReq
    rw [siliconOutSleepReq_projSiliconOut] at hReq
    have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hP.1 hP.2.2.2.2.1
    obtain ⟨_, _, csrIn, _, _, _, _, _, _, _, _, _, _, _, _, _, hSlp⟩ :=
      qCramAxiSoc_step_decompose (socOf q) (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
    obtain ⟨irq30, extIrq23_0, _, hCsrSlp⟩ :=
      qCsrSubsys_step_idleSleep (csrOf q) csrIn
    rw [hSoc.2.2.2.1, hSlp, hCsrSlp] at hReq
    let im := qget(csrIn.idleMon)
    let idleIn : IdleSleepIn.qtype.interp :=
      (qget(csrIn.rst), qget(csrIn.ticks.tickAclk), qget(csrIn.ticks.tickAon),
       qget(im.wfiActive), irq30, extIrq23_0,
       qget(im.ibusR), qget(im.dbusR), qget(im.dbusW), qget(im.pbusR), qget(im.pbusW), ())
    have hIff := (idleSleep_sleepReady_iff (idleSleepOf q) (IdleSleepIn.ofQ idleIn)).mp (by
      rw [IdleSleepState.toQ_ofQ, IdleSleepIn.toQ_ofQ]; exact hReq)
    exact ⟨hIff.2.1, hIff.2.2.2⟩
  have hPinTr := Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Unit) (k := k)
    (P := fun steps _ =>
      ∀ t : Fin k,
        siliconOutSleepReq (steps () t).2.2 = 1#1 →
        (idleSleepOf (steps () t).1).noIrqPending = 1#1 ∧
        (idleSleepOf (steps () t).1).timeout.activeTimeout = 0#7)
    (fun q0 inP ramP hPinsP _ t hReq =>
      hSleepPin _ _ ((siliconFunctionalPins_feedChipRams18 _ _).mpr (hPinsP () t.val t.isLt)) hReq)
    (fun _ => a0) (fun _ => inputs) (fun _ => ramTrace)
    (fun _ t ht => hPins t ht) (fun _ => hRun)
  dsimp only
  refine ⟨?_, fun t hlt hReq => hPinTr ⟨t, hlt⟩ hReq⟩
  exact transfer_state_inv_silicon hCert
    (fun q => (idleSleepOf q).timeout.activeTimeout.toNat ≤ 64)
    hStepInv a0 inputs ramTrace k hPins hRun

/-- **Theorem 10 (`silicon_cramsocTimer_and_d11ctime_spec`):**
Directly on any `k`-cycle `(siliconStep ⊗ ChipRams18)` silicon run, for every non-reset cycle
`t < k`:
1. When `aclkPos = 1#1`: `cramsocTimer` obeys exact countdown (`value ≠ 0 → value' = value - 1`),
   reload (`value = 0 → value' = reload`), disable-hold (`en = 0 → value' = load`), and snapshot
   (`updateValueRe = 1 → valueStatus' = value`), AND
2. When `aonPos = 1#1`: `d11cTime` obeys exact always-on countdown (`counter ≠ 0 → counter' =
   counter - 1 ∧ heartbeat' = heartbeat`) and reload + heartbeat toggle (`counter = 0 →
   counter' = control ∧ heartbeat' = ~~~heartbeat`)! -/
theorem silicon_cramsocTimer_and_d11ctime_spec
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (t : Nat) (hlt : t < k)
    (hNoRst : (inputs t).2.2.1.1 = 0#1) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let st := unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    let st' := unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn (t + 1))
    ((inputs t).1.1 = 1#1 →
      let tm := cramsocTimerOf st
      let tm' := cramsocTimerOf st'
      (tm.csr.en = 1#1 → tm.core.value ≠ 0#32 →
        tm'.core.value = tm.core.value - 1#32 ∧ tm'.core.zeroTriggerD = 0#1) ∧
      (tm.csr.en = 1#1 → tm.core.value = 0#32 →
        tm'.core.value = tm.csr.reload ∧ tm'.core.zeroTriggerD = 1#1 ∧
        (tm.core.zeroTriggerD = 0#1 → tm'.core.zeroPending = 1#1)) ∧
      (tm.csr.en = 0#1 → tm'.core.value = tm.csr.load) ∧
      (tm.csr.updateValueRe = 1#1 → tm'.core.valueStatus = tm.core.value)) ∧
    ((inputs t).1.2.1 = 1#1 →
      let d := d11cTimeOf st
      let d' := d11cTimeOf st'
      (d.aon.counter ≠ 0#32 →
        d'.aon.counter = d.aon.counter - 1#32 ∧ d'.aon.heartbeat = d.aon.heartbeat) ∧
      (d.aon.counter = 0#32 →
        d'.aon.counter = d.csr.control ∧ d'.aon.heartbeat = ~~~d.aon.heartbeat)) := by
  classical
  dsimp only
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
  obtain ⟨q0, _, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  obtain ⟨_, hStRel, _⟩ := hEq inputs ramTrace k rfl hPins
  have hUnp := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel t (Nat.le_of_lt hlt))
  have hUnp1 := unpack_unapplyRMap_of_statesRelated bij invBit (hStRel (t + 1) (by omega))
  dsimp only [unpackSiliconState]
  rw [hUnp, hUnp1]
  let curIn := effIn t
  have hPn := (siliconFunctionalPins_feedChipRams18 (ramTrace t) (inputs t)).mpr (hPins t hlt)
  have hSoc := qBaochip1xSiliconWrap_step_soc (qBaochip1xSiliconWrap.stateAt q0 effIn t)
    curIn hPn.1 hPn.2.2.2.2.1
  let sIn := socInOfBaochip1x (qBaochip1xSiliconWrap.stateAt q0 effIn t)
    qget(curIn.ticks) qget(curIn.func)
  obtain ⟨_, _, csrIn, _, _, hCsrRst, hCsrAclk, hCsrAon, _, _, _, _, _, _, hCsr', _, _⟩ :=
    qCramAxiSoc_step_decompose (socOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) sIn
  obtain ⟨csrDatR, hTm', hD11'⟩ :=
    qCsrSubsys_step_timers (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) csrIn
  have hRst0 : qget(csrIn.rst) = 0#1 := hCsrRst.trans hNoRst
  let brO := (csrBridgeFn QType.interp QType.interpFn).interp
    (qget(csrIn.rst), (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)).1,
     qget(csrIn.csrBus), csrDatR, ())
  constructor
  · intro hAclk1
    have hTk1 : qget(csrIn.ticks.tickAclk) = 1#1 := hCsrAclk.trans hAclk1
    dsimp only [QSeqModule.stateAt, cramsocTimerOf, csrOf]
    rw [hSoc.2.1, hCsr', hTm', hTk1]
    simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
    have hTmRt : (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)).2.2.2.2.1 =
        CramsocTimerState.toQ (cramsocTimerOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) :=
      (CramsocTimerState.toQ_ofQ _).symm
    have hInEq : (qget(csrIn.rst), qget(brO.txn), ()) =
        CramsocTimerIn.toQ { rst := 0#1, txn := CsrTxn.ofQ qget(brO.txn) } := by
      rw [hRst0]; dsimp only [CramsocTimerIn.toQ]; rw [CsrTxn.toQ_ofQ]
    have hCd := cramsocTimer_countdown_reload_spec
      (cramsocTimerOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) (CsrTxn.ofQ qget(brO.txn))
    have hSn := cramsocTimer_update_snapshot_spec
      (cramsocTimerOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) (CsrTxn.ofQ qget(brO.txn))
    rw [← hTmRt, ← hInEq] at hCd hSn
    exact ⟨hCd.1, hCd.2.1, hCd.2.2, hSn.2.1⟩
  · intro hAon1
    have hTkAon1 : qget(csrIn.ticks.tickAon) = 1#1 := hCsrAon.trans hAon1
    dsimp only [QSeqModule.stateAt, d11cTimeOf, csrOf]
    rw [hSoc.2.1, hCsr', hD11']
    have hDRt : (csrOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)).2.2.2.2.2.1 =
        D11cTimeState.toQ (d11cTimeOf (qBaochip1xSiliconWrap.stateAt q0 effIn t)) :=
      (D11cTimeState.toQ_ofQ _).symm
    have hInEq : (qget(csrIn.rst), qget(csrIn.ticks.tickAclk), qget(csrIn.ticks.tickAon),
        qget(brO.txn), ()) =
        D11cTimeIn.toQ { rst := 0#1, tickAclk := qget(csrIn.ticks.tickAclk),
                         tickAon := 1#1, txn := CsrTxn.ofQ qget(brO.txn) } := by
      rw [hRst0, hTkAon1]; dsimp only [D11cTimeIn.toQ]; rw [CsrTxn.toQ_ofQ]
    have hSpec := d11ctime_countdown_reload_heartbeat_spec
      (d11cTimeOf (qBaochip1xSiliconWrap.stateAt q0 effIn t))
      qget(csrIn.ticks.tickAclk) (CsrTxn.ofQ qget(brO.txn))
    rw [← hDRt, ← hInEq] at hSpec
    exact ⟨hSpec.1, hSpec.2.1⟩

/-- **Theorem 11 (`silicon_irqArray_w1c_and_irq_spec`):**
Direct `I = Unit` instantiation of `Baochip1xSiliconCorrectness.transfer_hyperproperty`
transferring `SocLiveDatasheetSpecs.{eventMgr_irqOut_iff, eventMgr_w1c_clear_spec}` across all
`20` `irqarray0..19` banks on `(siliconStep ⊗ ChipRams18)`:
At every cycle `t < k` and every bank `b < 20`:
1. `eventMgrIrqOut` fires iff `(aon.pending &&& csr.enable) ≠ 0#16`, AND
2. On any non-reset AON update of bank `b` with `zeroMask` and `rawIrqs`, `triggerD'` captures
   `rawIrqs &&& ~~~zeroMask` and `pending'` obeys exact bitwise W1C clear
   `(hwSet ||| softSet) ||| (aon.pending &&& ~~~clrMask)`! -/
theorem silicon_irqArray_w1c_and_irq_spec
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    ∀ t < k, ∀ b : Fin 20,
      let bank := QVec.getD IrqBankState.default (irqBanksOf (stAt t)) b.val
      let csr := bank.1.1
      let aon := bank.2.1
      ((eventMgrIrqOut (var := QType.interp) (fn := QType.interpFn)
          (.const csr) (.const aon)).interp = 1#1 ↔ (aon.1 &&& csr.2.2.2.2.1) ≠ 0#16) ∧
      (∀ (zeroMask rawIrqs : BitVec 16),
        let aon' := (stepEventMgrAon (w := 16) (.const 0#1) (.const zeroMask)
          (.const csr) (.const aon) (.const rawIrqs)).interp
        let effIrqs := rawIrqs &&& ~~~zeroMask
        let softSet := if csr.1.2.1 != 0#1 then csr.1.1 else 0#16
        let clrMask := if csr.2.2.2.1.2.1 != 0#1 then csr.2.2.2.1.1 else 0#16
        let rise := (csr.2.2.1 &&& effIrqs) &&& ~~~aon.2.1
        let fall := (~~~csr.2.2.1 &&& ~~~effIrqs) &&& aon.2.1
        let hwSet := (csr.2.1 &&& (rise ||| fall)) ||| (~~~csr.2.1 &&& effIrqs)
        aon'.2.1 = effIrqs ∧
        aon'.1 = (hwSet ||| softSet) ||| (aon.1 &&& ~~~clrMask) ∧
        (hwSet = 0#16 → softSet = 0#16 → aon'.1 = aon.1 &&& ~~~clrMask)) := by
  have hTr := Baochip1xSiliconCorrectness.transfer_hyperproperty hCert (I := Unit) (k := k)
    (P := fun steps _ =>
      ∀ (t : Fin k) (b : Fin 20),
        let bank := QVec.getD IrqBankState.default (irqBanksOf (steps () t).1) b.val
        let csr := bank.1.1
        let aon := bank.2.1
        ((eventMgrIrqOut (var := QType.interp) (fn := QType.interpFn)
            (.const csr) (.const aon)).interp = 1#1 ↔ (aon.1 &&& csr.2.2.2.2.1) ≠ 0#16) ∧
        (∀ (zeroMask rawIrqs : BitVec 16),
          let aon' := (stepEventMgrAon (w := 16) (.const 0#1) (.const zeroMask)
            (.const csr) (.const aon) (.const rawIrqs)).interp
          let effIrqs := rawIrqs &&& ~~~zeroMask
          let softSet := if csr.1.2.1 != 0#1 then csr.1.1 else 0#16
          let clrMask := if csr.2.2.2.1.2.1 != 0#1 then csr.2.2.2.1.1 else 0#16
          let rise := (csr.2.2.1 &&& effIrqs) &&& ~~~aon.2.1
          let fall := (~~~csr.2.2.1 &&& ~~~effIrqs) &&& aon.2.1
          let hwSet := (csr.2.1 &&& (rise ||| fall)) ||| (~~~csr.2.1 &&& effIrqs)
          aon'.2.1 = effIrqs ∧
          aon'.1 = (hwSet ||| softSet) ||| (aon.1 &&& ~~~clrMask) ∧
          (hwSet = 0#16 → softSet = 0#16 → aon'.1 = aon.1 &&& ~~~clrMask)))
    (fun _ _ _ _ _ t b =>
      ⟨eventMgr_irqOut_iff 16 _ _,
       fun zm raw => eventMgr_w1c_clear_spec 16 zm _ _ raw⟩)
    (fun _ => a0) (fun _ => inputs) (fun _ => ramTrace)
    (fun _ t ht => hPins t ht) (fun _ => hRun)
  dsimp only
  intro t hlt b
  exact hTr ⟨t, hlt⟩ b

/-! ## Axiom Hygiene
All `11` top-level silicon theorems (plus `transfer_state_inv_silicon`) are registered in
`scripts/headlines.d/bao1x.txt` and kernel-audited via `audit_axioms` (`0` unsafe, strictly
`<= std3`: `[propext, Classical.choice, Quot.sound]`). -/

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems

end
