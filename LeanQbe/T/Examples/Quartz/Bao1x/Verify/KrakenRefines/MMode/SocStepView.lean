/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Boot0QuartzInit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.MmioFabricBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0SiliconBridge
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Shared Single-Peel `qCramAxiSoc` View & `Boot0` ↔ `MMode` Early-Init Alignment
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.SocStepView`)
Strictly `<= std3`, `0` `sorry`/`native_decide`/`bv_decide`/`maxRecDepth`/`maxHeartbeats`/warnings:
1. **Single-Peel `SocStepView` (`qCramAxiSoc_step_view`):** O(N) DAG-preserving peel of
   `qCramAxiSoc.stepFn` (`5,803` FF) exposing `(crossbar, adapter0, adapter1, csrBridge, fdreCosim,
   mboxSram0, mboxSram1, csrSubsys, pAxiReq, coreuserVex, vexReset, externalResetVector, cpuIrq,
   dbus*, m2*)` with exact `MmioFabricBridge` wiring.
2. **Unified `Boot0SiliconBridge` ↔ `Boot0QuartzInit` `p_axi_*` Pin Equivalence:** `rfl` equality
   of all 5 `SiliconOut` extractors + certified-silicon `↔` for `pAxi{Write,Read}HandshakeAt`.
3. **Exact `Boot0Header`/`Boot0Specs` ↔ `Boot0QuartzInit` Alignment &
   `extHwInitOnPins_of_earlyInitComplete`:** 14 M0/M1 bases, 4 constants, M0 write lists, `428`-word
   `boot0SceramWord`, `MmioFabricBridge` M0 round-trip lifting (with `ExtPeriphsDrained`
   `bValid = 0#1 ∧ rValid = 0#1`), and `ExtHwInitOnPins` + `ExtSocPeriphsInitialized`.
4. **Zero-Hypothesis Non-Vacuity Witness (`socStepView_nonvacuous`, `<= std3`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode

open Kraken.RISCV LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

/-! ## 0. Private Linear `QEExpr.bind`, `QVec`, & `BitVec` Helpers -/
private theorem qeexpr_bind_elim {α β : QType} {name : String} {P : β.interp → Prop}
    (e : QEExpr QType.interp QType.interpFn α)
    (f : α.interp → QEExpr QType.interp QType.interpFn β)
    (h : ∀ v : α.interp, v = e.interp → P (f v).interp) :
    P (QEExpr.bind name e f).interp := h e.interp rfl
private theorem qvec3_getD_eq {α : Type} (d : α) (v : QVec α 3) :
    v.getD d (0#2).toNat = qvec3Get v ⟨0, by decide⟩ ∧
    v.getD d (1#2).toNat = qvec3Get v ⟨1, by decide⟩ ∧
    v.getD d (2#2).toNat = qvec3Get v ⟨2, by decide⟩ := by
  match v with | .cons _ (.cons _ (.cons _ .nil)) => exact ⟨rfl, rfl, rfl⟩
private theorem bv_extRstVec_cast (t : BitVec 8) :
    BitVec.cast (Nat.add_comm 10 (14 + 8))
      (0x180#10 ++ BitVec.cast (Nat.add_comm 8 14) (t ++ 0#14)) = 0x180#10 ++ (t ++ 0#14) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
private theorem bv_cpuIrq_cast (i30 : BitVec 1) (i24 : BitVec 24) :
    BitVec.cast (Nat.add_comm 1 ((24 + 6) + 1)) (0#1 ++ BitVec.cast (Nat.add_comm 1 (24 + 6))
      (i30 ++ BitVec.cast (Nat.add_comm 6 24) (0#6 ++ i24))) = 0#1 ++ (i30 ++ (0#6 ++ i24)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
local macro "dsimp_qpath" : tactic =>
  `(tactic| dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt])

/-! ## 1. Single-Peel `SocStepView` for `qCramAxiSoc` (Zero `maxRecDepth`) -/
public section
@[expose] def socCsrBusIn (ad1 : AxiAxilAdapterState.qtype.interp) : CsrBusCore.qtype.interp :=
  (qget(ad1.wr.mAw.valid), qget(ad1.wr.mW.valid), qget(ad1.wr.mBready), qget(ad1.rd.mAr.valid),
   qget(ad1.rd.mRready), qget(ad1.wr.mAw.addr).extractLsb' 2 30,
   qget(ad1.rd.mAr.addr).extractLsb' 2 30, qget(ad1.wr.mW.strb), qget(ad1.wr.mW.data), ())
@[expose] def socCrossbarIn
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) : CrossbarIn.qtype.interp :=
  (qget(inp.rst), qget(inp.dbusAw), qget(inp.dbusW), qget(inp.dbusBready), qget(inp.dbusAr),
   qget(inp.dbusRready),
   (qv3 (adWrToCb qget(st.adapter0.wr)) (adWrToCb qget(st.adapter1.wr)) qget(inp.m2WrIn), ()),
   (qv3 (adRdToCb qget(st.adapter0.rd)) (adRdToCb qget(st.adapter1.rd)) qget(inp.m2RdIn), ()), ())
@[expose] def socAdapter0In
    (inp : CramAxiSocIn.interp) (cbOut : CrossbarOut.qtype.interp) :
    AxiAxilAdapterIn.qtype.interp :=
  (qget(inp.rst), cbAddrToAd (qvec3Get qget(cbOut.mAw.ports) ⟨0, by decide⟩),
   cbWToAd (qvec3Get qget(cbOut.mWb.w) ⟨0, by decide⟩),
   qvec3Get qget(cbOut.mWb.bready) ⟨0, by decide⟩,
   cbAddrToAd (qvec3Get qget(cbOut.mAr.ports) ⟨0, by decide⟩),
   qvec3Get qget(cbOut.mRready) ⟨0, by decide⟩, qget(inp.pAxiRsp.awready),
   qget(inp.pAxiRsp.wready), qget(inp.pAxiRsp.b), qget(inp.pAxiRsp.arready),
   qget(inp.pAxiRsp.r), ())
@[expose] def socAdapter1In
    (inp : CramAxiSocIn.interp) (cbOut : CrossbarOut.qtype.interp)
    (csrOut : CsrSubsysOut.qtype.interp) : AxiAxilAdapterIn.qtype.interp :=
  (qget(inp.rst), cbAddrToAd (qvec3Get qget(cbOut.mAw.ports) ⟨1, by decide⟩),
   cbWToAd (qvec3Get qget(cbOut.mWb.w) ⟨1, by decide⟩),
   qvec3Get qget(cbOut.mWb.bready) ⟨1, by decide⟩,
   cbAddrToAd (qvec3Get qget(cbOut.mAr.ports) ⟨1, by decide⟩),
   qvec3Get qget(cbOut.mRready) ⟨1, by decide⟩, qget(csrOut.csrRsp.awReady),
   qget(csrOut.csrRsp.wReady), (qget(csrOut.csrRsp.bResp), qget(csrOut.csrRsp.bValid), ()),
   qget(csrOut.csrRsp.arReady),
   (qget(csrOut.csrRsp.rData), qget(csrOut.csrRsp.rResp), qget(csrOut.csrRsp.rValid), ()), ())
/-- `CsrSubsysIn` wiring predicate for `SocStepViewAt`. -/
@[expose] def SocCsrInMatch (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (csrBusIn : CsrBusCore.qtype.interp) (csrIn : CsrSubsysIn.qtype.interp) : Prop :=
  qget(csrIn.ticks) = (qget(inp.ticks.tickAclkPos), qget(inp.ticks.tickAonPos), ()) ∧
  qget(csrIn.rst) = qget(inp.rst) ∧ qget(csrIn.csrBus) = csrBusIn ∧
  qget(csrIn.irqBanks) = qget(inp.irqBanks) ∧
  qget(csrIn.coreUserSide) = (qget(st.fdreCosim.q), qget(inp.coreUserExt.satpAsid),
    qget(inp.coreUserExt.privilege), qget(inp.coreUserExt.defaultUser),
    qget(inp.coreUserExt.defaultMm), ()) ∧
  qget(csrIn.trimmingReset) = qget(inp.trimmingReset) ∧
  qget(csrIn.debugResetOut) = qget(inp.debugResetOut) ∧
  qget(csrIn.idleMon.wfiActive) = qget(inp.idleExt.wfiActive)

/-- 3-domain clock-gated & async-reset next-state predicate for `SocStepViewAt`. -/
@[expose] def SocNextStateMatch (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (cbRun : CrossbarState.qtype.interp) (ad0Run ad1Run : AxiAxilAdapterState.qtype.interp)
    (fdRun : FdreState.qtype.interp) (ram0Nxt ram1Nxt : (RamObsState geom1024x32.dataW).interp)
    (csrNxt : CsrSubsysState.interp) (st' : CramAxiSocState.interp) : Prop :=
  qget(st'.crossbar) = (if qget(inp.ticks.tickAclkPos) != 0#1 then cbRun
    else if qget(inp.rst) != 0#1 then
      (crossbarAsyncRstFn QType.interp QType.interpFn).interp qget(st.crossbar)
    else qget(st.crossbar)) ∧
  qget(st'.adapter0) = (if qget(inp.rst) != 0#1 then AxiAxilAdapterState.qtype.default
    else if qget(inp.ticks.tickAclkPos) != 0#1 then ad0Run else qget(st.adapter0)) ∧
  qget(st'.adapter1) = (if qget(inp.rst) != 0#1 then AxiAxilAdapterState.qtype.default
    else if qget(inp.ticks.tickAclkPos) != 0#1 then ad1Run else qget(st.adapter1)) ∧
  qget(st'.fdreCosim) = (if qget(inp.rst) != 0#1 then (0#1, ())
    else if qget(inp.ticks.tickAclkPos) != 0#1 then fdRun else qget(st.fdreCosim)) ∧
  qget(st'.mboxSram0) =
    (if qget(inp.ticks.tickAclkNeg) != 0#1 then ram0Nxt else qget(st.mboxSram0)) ∧
  qget(st'.mboxSram1) =
    (if qget(inp.ticks.tickAclkNeg) != 0#1 then ram1Nxt else qget(st.mboxSram1)) ∧
  qget(st'.csrSubsys) = csrNxt

/-- M0 `pAxiReq` 5-channel Moore output predicate for `SocStepViewAt`. -/
@[expose] def SocPAxiReqMatch (st : CramAxiSocState.interp) (out : CramAxiSocOut.interp) : Prop :=
  qget(out.pAxiReq.aw) = qget(st.adapter0.wr.mAw) ∧
  qget(out.pAxiReq.w) = qget(st.adapter0.wr.mW) ∧
  qget(out.pAxiReq.bready) = qget(st.adapter0.wr.mBready) ∧
  qget(out.pAxiReq.ar) = qget(st.adapter0.rd.mAr) ∧
  qget(out.pAxiReq.rready) = qget(st.adapter0.rd.mRready)

/-- `CoreUser`, reset, IRQ, DBus, M2, and Mailbox output predicates for `SocStepViewAt`. -/
@[expose] def SocCoreUserMatch (csrOut : CsrSubsysOut.qtype.interp)
    (out : CramAxiSocOut.interp) : Prop :=
  qget(out.coreuserVex) = qget(csrOut.coreuserVex) ∧ qget(out.vexMm) = qget(csrOut.vexMm) ∧
  qget(out.sleepReq) = qget(csrOut.sleepReq) ∧ qget(out.vexReset) = qget(csrOut.vexReset)

@[expose] def SocResetIrqMatch (inp : CramAxiSocIn.interp) (csrOut : CsrSubsysOut.qtype.interp)
    (out : CramAxiSocOut.interp) : Prop :=
  qget(out.externalResetVector) = 0x180#10 ++ (qget(inp.trimmingReset) ++ 0#14) ∧
  qget(out.cpuIrq) = 0#1 ++ (qget(csrOut.extIrq30) ++ (0#6 ++ qget(csrOut.extIrq23_0)))

@[expose] def SocBusMboxOutMatch (cbOut : CrossbarOut.qtype.interp)
    (ram0Out ram1Out : (RamOut geom1024x32).interp) (out : CramAxiSocOut.interp) : Prop :=
  qget(out.dbusAwready) = qget(cbOut.sAwready) ∧ qget(out.dbusWready) = qget(cbOut.sWready) ∧
  qget(out.dbusB) = qget(cbOut.sB) ∧ qget(out.dbusArready) = qget(cbOut.sArready) ∧
  qget(out.dbusR) = qget(cbOut.sR) ∧
  qget(out.m2Aw) = qvec3Get qget(cbOut.mAw.ports) ⟨2, by decide⟩ ∧
  qget(out.m2W) = qvec3Get qget(cbOut.mWb.w) ⟨2, by decide⟩ ∧
  qget(out.m2Bready) = qvec3Get qget(cbOut.mWb.bready) ⟨2, by decide⟩ ∧
  qget(out.m2Ar) = qvec3Get qget(cbOut.mAr.ports) ⟨2, by decide⟩ ∧
  qget(out.m2Rready) = qvec3Get qget(cbOut.mRready) ⟨2, by decide⟩ ∧
  qget(out.mboxRam0) = ram0Out ∧ qget(out.mboxRam1) = ram1Out

/-- Closed-loop sub-module step equations for `SocStepViewAt`. -/
@[expose] def SocSubStepsMatch (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (cbIn : CrossbarIn.qtype.interp) (cbRun : CrossbarState.qtype.interp)
    (cbOut : CrossbarOut.qtype.interp) (csrBusIn : CsrBusCore.qtype.interp)
    (brPre : CsrBridgeStepOut.qtype.interp) (ram0In ram1In : (RamIn geom1024x32).interp)
    (ram0Nxt ram1Nxt : (RamObsState geom1024x32.dataW).interp)
    (ram0Out ram1Out : (RamOut geom1024x32).interp) (csrIn : CsrSubsysIn.qtype.interp)
    (csrNxt : CsrSubsysState.interp) (csrOut : CsrSubsysOut.qtype.interp)
    (ad0In ad1In : AxiAxilAdapterIn.qtype.interp)
    (ad0Run ad1Run : AxiAxilAdapterState.qtype.interp) (fdRun : FdreState.qtype.interp) : Prop :=
  (cbIn = socCrossbarIn st inp ∧ qAxiCrossbar.stepFn qget(st.crossbar) cbIn = (cbRun, cbOut)) ∧
  (csrBusIn = socCsrBusIn qget(st.adapter1) ∧
    brPre = (csrBridgeFn QType.interp QType.interpFn).interp
      (qget(inp.rst), qget(st.csrSubsys.bridge), csrBusIn, 0#32, ())) ∧
  (qRam1024x32Unmasked.stepFn qget(st.mboxSram0) ram0In = (ram0Nxt, ram0Out) ∧
    qRam1024x32Unmasked.stepFn qget(st.mboxSram1) ram1In = (ram1Nxt, ram1Out)) ∧
  SocCsrInMatch st inp csrBusIn csrIn ∧
  qCsrSubsys.stepFn qget(st.csrSubsys) csrIn = (csrNxt, csrOut) ∧
  (ad0In = socAdapter0In inp cbOut ∧ (qAxiAxilAdapter.stepFn qget(st.adapter0) ad0In).1 = ad0Run) ∧
  (ad1In = socAdapter1In inp cbOut csrOut ∧
    (qAxiAxilAdapter.stepFn qget(st.adapter1) ad1In).1 = ad1Run) ∧
  (qFdreCosim.stepFn qget(st.fdreCosim)
    (qget(inp.rst), qget(csrOut.coreuserProtectCe), 1#1, ())).1 = fdRun

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Canonical single-peel O(N) view of one step of `qCramAxiSoc` (`5,803` FF), exposing every
subsystem transition and primary output (`pAxiReq`, `coreuserVex`, `dbus*`, `m2*`, reset/IRQ). -/
structure SocStepViewAt (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (st' : CramAxiSocState.interp) (out : CramAxiSocOut.interp) where
  cbIn : CrossbarIn.qtype.interp
  cbRun : CrossbarState.qtype.interp
  cbOut : CrossbarOut.qtype.interp
  csrBusIn : CsrBusCore.qtype.interp
  brPre : CsrBridgeStepOut.qtype.interp
  ram0In : (RamIn geom1024x32).interp
  ram0Nxt : (RamObsState geom1024x32.dataW).interp
  ram0Out : (RamOut geom1024x32).interp
  ram1In : (RamIn geom1024x32).interp
  ram1Nxt : (RamObsState geom1024x32.dataW).interp
  ram1Out : (RamOut geom1024x32).interp
  csrIn : CsrSubsysIn.qtype.interp
  csrNxt : CsrSubsysState.interp
  csrOut : CsrSubsysOut.qtype.interp
  ad0In : AxiAxilAdapterIn.qtype.interp
  ad0Run : AxiAxilAdapterState.qtype.interp
  ad1In : AxiAxilAdapterIn.qtype.interp
  ad1Run : AxiAxilAdapterState.qtype.interp
  fdRun : FdreState.qtype.interp
  hSubSteps : SocSubStepsMatch st inp cbIn cbRun cbOut csrBusIn brPre ram0In ram1In ram0Nxt ram1Nxt
    ram0Out ram1Out csrIn csrNxt csrOut ad0In ad1In ad0Run ad1Run fdRun
  hNextState : SocNextStateMatch st inp cbRun ad0Run ad1Run fdRun ram0Nxt ram1Nxt csrNxt st'
  hPAxiReq : SocPAxiReqMatch st out
  hCoreUser : SocCoreUserMatch csrOut out
  hResetIrq : SocResetIrqMatch inp csrOut out
  hBusMboxOut : SocBusMboxOutMatch cbOut ram0Out ram1Out out
abbrev SocStepView (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) : Type :=
  SocStepViewAt st inp (qCramAxiSoc.stepFn st inp).1 (qCramAxiSoc.stepFn st inp).2
end
private theorem adapterCombOut_eq
    (ad : QExpr QType.interp QType.interpFn AxiAxilAdapterState.qtype) :
    (adapterCombOut (var := QType.interp) (fn := QType.interpFn) ad).interp =
      let _v := ad.interp
      (qget(_v.wr.sOut), qget(_v.rd.sArready), qget(_v.rd.sR), qget(_v.wr.mAw), qget(_v.wr.mW),
       qget(_v.wr.mBready), qget(_v.rd.mAr), qget(_v.rd.mRready), ()) := by
  dsimp only [adapterCombOut]; generalize AxiAxilAdapterOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath
private theorem addrToAdapter_eq (c : QExpr QType.interp QType.interpFn AxiAddrChan.qtype) :
    (addrToAdapter (var := QType.interp) (fn := QType.interpFn) c).interp =
      cbAddrToAd c.interp := by
  dsimp only [addrToAdapter, cbAddrToAd]; generalize AxiAdapterAddrChan.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath
private theorem wToAdapter_eq (c : QExpr QType.interp QType.interpFn AxiWChan.qtype) :
    (wToAdapter (var := QType.interp) (fn := QType.interpFn) c).interp = cbWToAd c.interp := by
  dsimp only [wToAdapter, cbWToAd]; generalize AxiAdapterWChan.qtype.default = d
  rcases d with ⟨_, _, _, _, ⟨⟩⟩; dsimp_qpath
/-- Single-peel `qCramAxiSoc` theorem (`qCramAxiSoc_step_view`, `<= std3`, zero `maxRecDepth`). -/
public theorem qCramAxiSoc_step_view
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) : Nonempty (SocStepView st inp) := by
  change Nonempty (SocStepViewAt st inp (qCramAxiSoc.stepFn st inp).1 (qCramAxiSoc.stepFn st inp).2)
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]; dsimp only [QFns.interp]
  generalize hCbFn : (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
  generalize hCbAs : (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
  generalize hAdFn : (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
  generalize hFdFn : (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
  generalize hRmFn : (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
  generalize hBrFn : (csrBridgeFn QType.interp QType.interpFn).interp = brFn
  generalize hCsFn : (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
  let P : (CramAxiSocState.interp × CramAxiSocOut.interp) → Prop :=
    fun r => Nonempty (SocStepViewAt st inp r.1 r.2)
  change P _
  apply qeexpr_bind_elim; intro ad0Out hAd0Out; apply qeexpr_bind_elim; intro ad1Out hAd1Out
  apply qeexpr_bind_elim; intro m0Wr hM0Wr; apply qeexpr_bind_elim; intro m1Wr hM1Wr
  apply qeexpr_bind_elim; intro m0Rd hM0Rd; apply qeexpr_bind_elim; intro m1Rd hM1Rd
  apply qeexpr_bind_elim; intro mWrArr hMWrArr; apply qeexpr_bind_elim; intro mRdArr hMRdArr
  apply qeexpr_bind_elim; intro cbIn hCbIn; apply qeexpr_bind_elim; intro csrBusIn hCsrBusIn
  apply qeexpr_bind_elim; intro brPre hBrPre; apply qeexpr_bind_elim; intro _ _
  apply qeexpr_bind_elim; intro _ _; apply qeexpr_bind_elim; intro ram0In _
  apply qeexpr_bind_elim; intro ram1In _; apply qeexpr_bind_elim; intro mboxSideIn _
  apply qeexpr_bind_elim; intro cuSideIn hCuSideIn; apply qeexpr_bind_elim; intro idleMonIn hIdleIn
  apply qeexpr_bind_elim; intro csrIn hCsrIn; apply qeexpr_bind_elim; intro ad0SAw hAd0SAw
  apply qeexpr_bind_elim; intro ad0SW hAd0SW; apply qeexpr_bind_elim; intro ad0SAr hAd0SAr
  apply qeexpr_bind_elim; intro ad0In hAd0In; apply qeexpr_bind_elim; intro ad1SAw hAd1SAw
  apply qeexpr_bind_elim; intro ad1SW hAd1SW; apply qeexpr_bind_elim; intro ad1SAr hAd1SAr
  apply qeexpr_bind_elim; intro ad1In hAd1In; apply qeexpr_bind_elim; intro fdRes hFdRes
  apply qeexpr_bind_elim; intro fdNxt hFdNxt; apply qeexpr_bind_elim; intro st' hSt'
  apply qeexpr_bind_elim; intro pAxiReq hPAxiReq; apply qeexpr_bind_elim; intro out hOut
  change Nonempty (SocStepViewAt st inp st' out)
  have hAd0OutEq : ad0Out = (qget(st.adapter0.wr.sOut), qget(st.adapter0.rd.sArready),
      qget(st.adapter0.rd.sR), qget(st.adapter0.wr.mAw), qget(st.adapter0.wr.mW),
      qget(st.adapter0.wr.mBready), qget(st.adapter0.rd.mAr), qget(st.adapter0.rd.mRready), ()) :=
    hAd0Out.trans (adapterCombOut_eq _)
  have hAd1OutEq : ad1Out = (qget(st.adapter1.wr.sOut), qget(st.adapter1.rd.sArready),
      qget(st.adapter1.rd.sR), qget(st.adapter1.wr.mAw), qget(st.adapter1.wr.mW),
      qget(st.adapter1.wr.mBready), qget(st.adapter1.rd.mAr), qget(st.adapter1.rd.mRready), ()) :=
    hAd1Out.trans (adapterCombOut_eq _)
  have hCbInEq : cbIn = socCrossbarIn st inp := by
    have h0 : m0Wr = adWrToCb qget(st.adapter0.wr) := by
      rw [hM0Wr, hAd0OutEq]; generalize AxiMasterWrIn.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
    have h1 : m1Wr = adWrToCb qget(st.adapter1.wr) := by
      rw [hM1Wr, hAd1OutEq]; generalize AxiMasterWrIn.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
    have h2 : m0Rd = adRdToCb qget(st.adapter0.rd) := by
      rw [hM0Rd, hAd0OutEq]; generalize AxiMasterRdIn.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
    have h3 : m1Rd = adRdToCb qget(st.adapter1.rd) := by
      rw [hM1Rd, hAd1OutEq]; generalize AxiMasterRdIn.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
    rw [hCbIn, hMWrArr, hMRdArr, h0, h1, h2, h3]
    generalize CrossbarIn.qtype.default = d; rcases d with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
    generalize AxiMasterWrInArray3.qtype.default = dW; rcases dW with ⟨⟨_, _, _, _⟩, ⟨⟩⟩
    generalize AxiMasterRdInArray3.qtype.default = dR; rcases dR with ⟨⟨_, _, _, _⟩, ⟨⟩⟩
    dsimp_qpath; rfl
  have hCsrBusEq : csrBusIn = socCsrBusIn qget(st.adapter1) := by
    rw [hCsrBusIn, hAd1OutEq]; generalize CsrBusCore.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
  have hBrPreEq : brPre = brFn (qget(inp.rst), qget(st.csrSubsys.bridge), csrBusIn, 0#32, ()) := by
    rw [hBrPre]; generalize CsrBridgeStepIn.qtype.default = d; rcases d with ⟨_, _, _, _, ⟨⟩⟩
    dsimp_qpath
  have hCuSideEq : cuSideIn = (qget(st.fdreCosim.q), qget(inp.coreUserExt.satpAsid),
      qget(inp.coreUserExt.privilege), qget(inp.coreUserExt.defaultUser),
      qget(inp.coreUserExt.defaultMm), ()) := by
    rw [hCuSideIn]; generalize CoreUserSideIn.qtype.default = d; rcases d with ⟨_, _, _, _, _, ⟨⟩⟩
    dsimp_qpath
  have hIdleWfi : qget(idleMonIn.wfiActive) = qget(inp.idleExt.wfiActive) := by
    rw [hIdleIn]; generalize CsrIdleMonIn.qtype.default = d; rcases d with ⟨_, _, _, _, _, _, ⟨⟩⟩
    dsimp_qpath
  have hCsrInEq : csrIn = ((qget(inp.ticks.tickAclkPos), qget(inp.ticks.tickAonPos), ()),
      qget(inp.rst), csrBusIn, qget(inp.irqBanks), mboxSideIn, cuSideIn, qget(inp.trimmingReset),
      qget(inp.debugResetOut), idleMonIn, ()) := by
    rw [hCsrIn]; generalize CsrSubsysIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
    generalize CsrSubsysTicks.qtype.default = dt; rcases dt with ⟨_, _, ⟨⟩⟩; dsimp_qpath; rfl
  let cbPair := cbFn (qget(st.crossbar), cbIn); let csrPair := csrFn (qget(st.csrSubsys), csrIn)
  let ram0Pair := ramFn (qget(st.mboxSram0), ram0In)
  let ram1Pair := ramFn (qget(st.mboxSram1), ram1In)
  have hAd0InEq : ad0In = socAdapter0In inp cbPair.2 := by
    have hA : ad0SAw = cbAddrToAd (qvec3Get qget(cbPair.2 .mAw.ports) ⟨0, by decide⟩) := by
      rw [hAd0SAw, addrToAdapter_eq]; dsimp_qpath; exact congrArg cbAddrToAd (qvec3_getD_eq _ _).1
    have hW : ad0SW = cbWToAd (qvec3Get qget(cbPair.2 .mWb.w) ⟨0, by decide⟩) := by
      rw [hAd0SW, wToAdapter_eq]; dsimp_qpath; exact congrArg cbWToAd (qvec3_getD_eq _ _).1
    have hR : ad0SAr = cbAddrToAd (qvec3Get qget(cbPair.2 .mAr.ports) ⟨0, by decide⟩) := by
      rw [hAd0SAr, addrToAdapter_eq]; dsimp_qpath; exact congrArg cbAddrToAd (qvec3_getD_eq _ _).1
    rw [hAd0In, hA, hW, hR]; generalize AxiAxilAdapterIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath
    rw [(qvec3_getD_eq _ _).1, (qvec3_getD_eq _ _).1]; rfl
  have hAd1InEq : ad1In = socAdapter1In inp cbPair.2 csrPair.2 := by
    have hA : ad1SAw = cbAddrToAd (qvec3Get qget(cbPair.2 .mAw.ports) ⟨1, by decide⟩) := by
      rw [hAd1SAw, addrToAdapter_eq]; dsimp_qpath; exact congrArg cbAddrToAd (qvec3_getD_eq _ _).2.1
    have hW : ad1SW = cbWToAd (qvec3Get qget(cbPair.2 .mWb.w) ⟨1, by decide⟩) := by
      rw [hAd1SW, wToAdapter_eq]; dsimp_qpath; exact congrArg cbWToAd (qvec3_getD_eq _ _).2.1
    have hR : ad1SAr = cbAddrToAd (qvec3Get qget(cbPair.2 .mAr.ports) ⟨1, by decide⟩) := by
      rw [hAd1SAr, addrToAdapter_eq]; dsimp_qpath; exact congrArg cbAddrToAd (qvec3_getD_eq _ _).2.1
    rw [hAd1In, hA, hW, hR]; generalize AxiAxilAdapterIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    generalize AxiLiteB.qtype.default = db; rcases db with ⟨_, _, ⟨⟩⟩
    generalize AxiLiteR.qtype.default = dr; rcases dr with ⟨_, _, _, ⟨⟩⟩; dsimp_qpath
    rw [(qvec3_getD_eq _ _).2.1, (qvec3_getD_eq _ _).2.1]; rfl
  have hFdResEq : fdRes = fdFn (qget(st.fdreCosim),
      (qget(inp.rst), qget(csrPair.2 .coreuserProtectCe), 1#1, ())) := by
    rw [hFdRes]; generalize FdreIn.qtype.default = d; rcases d with ⟨_, _, _, ⟨⟩⟩; dsimp_qpath; rfl
  have hFdNxtEq : fdNxt = (if qget(inp.rst) != 0#1 then (0#1, ())
      else if qget(inp.ticks.tickAclkPos) != 0#1 then fdRes.1 else qget(st.fdreCosim)) := by
    rw [hFdNxt]; generalize FdreState.qtype.default = d; rcases d with ⟨_, ⟨⟩⟩; dsimp_qpath; rfl
  have hSt'Eq : st' =
      ((if qget(inp.ticks.tickAclkPos) != 0#1 then cbPair.1
        else if qget(inp.rst) != 0#1 then cbAsyncFn qget(st.crossbar) else qget(st.crossbar)),
       (if qget(inp.rst) != 0#1 then AxiAxilAdapterState.qtype.default
        else if qget(inp.ticks.tickAclkPos) != 0#1 then (adFn (qget(st.adapter0), ad0In)).1
        else qget(st.adapter0)),
       (if qget(inp.rst) != 0#1 then AxiAxilAdapterState.qtype.default
        else if qget(inp.ticks.tickAclkPos) != 0#1 then (adFn (qget(st.adapter1), ad1In)).1
        else qget(st.adapter1)), fdNxt,
       (if qget(inp.ticks.tickAclkNeg) != 0#1 then ram0Pair.1 else qget(st.mboxSram0)),
       (if qget(inp.ticks.tickAclkNeg) != 0#1 then ram1Pair.1 else qget(st.mboxSram1)),
       csrPair.1, ()) := by
    rw [hSt']; generalize CramAxiSocStateRec.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩; dsimp_qpath; rfl
  have hPAxiEq : pAxiReq = (qget(st.adapter0.wr.mAw), qget(st.adapter0.wr.mW),
      qget(st.adapter0.wr.mBready), qget(st.adapter0.rd.mAr), qget(st.adapter0.rd.mRready),
      ()) := by
    rw [hPAxiReq, hAd0OutEq]; generalize CramAxiSoc.AxiLiteReq.qtype.default = d
    rcases d with ⟨_, _, _, _, _, ⟨⟩⟩; dsimp_qpath
  have hOutEq : out = (qget(cbPair.2 .sAwready), qget(cbPair.2 .sWready), qget(cbPair.2 .sB),
      qget(cbPair.2 .sArready), qget(cbPair.2 .sR), pAxiReq,
      qvec3Get qget(cbPair.2 .mAw.ports) ⟨2, by decide⟩,
      qvec3Get qget(cbPair.2 .mWb.w) ⟨2, by decide⟩,
      qvec3Get qget(cbPair.2 .mWb.bready) ⟨2, by decide⟩,
      qvec3Get qget(cbPair.2 .mAr.ports) ⟨2, by decide⟩,
      qvec3Get qget(cbPair.2 .mRready) ⟨2, by decide⟩,
      0#1 ++ (qget(csrPair.2 .extIrq30) ++ (0#6 ++ qget(csrPair.2 .extIrq23_0))),
      qget(csrPair.2 .vexReset), BitVec.ofBool (qget(inp.jtagTrstN) == 0#1),
      0x180#10 ++ (qget(inp.trimmingReset) ++ 0#14),
      qget(csrPair.2 .coreuserVex), qget(csrPair.2 .vexMm), qget(csrPair.2 .sleepReq),
      qget(csrPair.2 .mboxWReady), qget(csrPair.2 .mboxRValid), qget(csrPair.2 .mboxRDone),
      qget(csrPair.2 .mboxRAbort), qget(ram0Pair.2 .rdData), ram0Pair.2, ram1Pair.2, ()) := by
    rw [hOut]; generalize CramAxiSocOutRec.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
    dsimp_qpath
    rw [(qvec3_getD_eq _ _).2.2, (qvec3_getD_eq _ _).2.2, (qvec3_getD_eq _ _).2.2,
        (qvec3_getD_eq _ _).2.2, (qvec3_getD_eq _ _).2.2, bv_extRstVec_cast, bv_cpuIrq_cast]; rfl
  refine ⟨{
    cbIn := cbIn, cbRun := cbPair.1, cbOut := cbPair.2, csrBusIn := csrBusIn, brPre := brPre
    ram0In := ram0In, ram0Nxt := ram0Pair.1, ram0Out := ram0Pair.2, ram1In := ram1In
    ram1Nxt := ram1Pair.1, ram1Out := ram1Pair.2, csrIn := csrIn, csrNxt := csrPair.1
    csrOut := csrPair.2, ad0In := ad0In, ad0Run := (adFn (qget(st.adapter0), ad0In)).1
    ad1In := ad1In, ad1Run := (adFn (qget(st.adapter1), ad1In)).1, fdRun := fdRes.1
    hSubSteps := ⟨⟨hCbInEq, by rw [QSeqModule.stepFn, hCbFn]⟩,
      ⟨hCsrBusEq, by rw [← hBrFn] at hBrPreEq; exact hBrPreEq⟩,
      ⟨by rw [QSeqModule.stepFn, hRmFn], by rw [QSeqModule.stepFn, hRmFn]⟩,
      by rw [hCsrInEq, hCuSideEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hIdleWfi⟩,
      by rw [QSeqModule.stepFn, hCsFn],
      ⟨hAd0InEq, by rw [QSeqModule.stepFn, hAdFn]⟩,
      ⟨hAd1InEq, by rw [QSeqModule.stepFn, hAdFn]⟩,
      by dsimp only [QSeqModule.stepFn]; rw [hFdFn, hFdResEq]⟩
    hNextState := by rw [hSt'Eq, hFdNxtEq, ← hCbAs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hPAxiReq := by rw [hOutEq, hPAxiEq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    hCoreUser := by rw [hOutEq]; exact ⟨rfl, rfl, rfl, rfl⟩
    hResetIrq := by rw [hOutEq]; exact ⟨rfl, rfl⟩
    hBusMboxOut := by rw [hOutEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩ }⟩
private theorem qCramAxiSoc_step_pAxiReq (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    let _out := (qCramAxiSoc.stepFn st inp).2
    qget(_out.pAxiReq.aw) = qget(st.adapter0.wr.mAw) ∧
    qget(_out.pAxiReq.w) = qget(st.adapter0.wr.mW) ∧
    qget(_out.pAxiReq.bready) = qget(st.adapter0.wr.mBready) ∧
    qget(_out.pAxiReq.ar) = qget(st.adapter0.rd.mAr) ∧
    qget(_out.pAxiReq.rready) = qget(st.adapter0.rd.mRready) :=
  let ⟨v⟩ := qCramAxiSoc_step_view st inp; v.hPAxiReq
private theorem qCramAxiSoc_step_reset_vector (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) (hTrim : qget(inp.trimmingReset) = 0#8) :
    qget((qCramAxiSoc.stepFn st inp).2 .externalResetVector) = BOOT0_RESET_PC := by
  obtain ⟨v⟩ := qCramAxiSoc_step_view st inp; rw [v.hResetIrq.1, hTrim]; decide
private theorem qCramAxiSoc_step_aclk_active (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) (hRst : qget(inp.rst) = 0#1)
    (hTk : qget(inp.ticks.tickAclkPos) = 1#1) :
    ∃ v : SocStepView st inp, let res := qCramAxiSoc.stepFn st inp
      qget(res.1 .crossbar) = v.cbRun ∧ qget(res.1 .adapter0) = v.ad0Run ∧
      qget(res.1 .adapter1) = v.ad1Run ∧ qget(res.1 .fdreCosim) = v.fdRun ∧
      qget(res.1 .csrSubsys) = v.csrNxt ∧
      qget(res.2 .coreuserVex) = qget(v.csrOut.coreuserVex) := by
  obtain ⟨v⟩ := qCramAxiSoc_step_view st inp
  have h1 : (1#1 != 0#1) = true := by decide
  have h0 : (0#1 != 0#1) = false := by decide
  refine ⟨v, by rw [v.hNextState.1, hTk, h1]; rfl,
    by rw [v.hNextState.2.1, hRst, hTk, h0, h1]; rfl,
    by rw [v.hNextState.2.2.1, hRst, hTk, h0, h1]; rfl,
    by rw [v.hNextState.2.2.2.1, hRst, hTk, h0, h1]; rfl,
    v.hNextState.2.2.2.2.2.2, v.hCoreUser.1⟩

/-! ## 2. Unified `Boot0SiliconBridge` ↔ `Boot0QuartzInit` `p_axi_*` Pin Equivalence -/
private theorem boot0_siliconOutPAxiAw_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiAw o = siliconOutPAxiAw o := rfl
private theorem boot0_siliconOutPAxiW_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiW o = siliconOutPAxiW o := rfl
private theorem boot0_siliconOutPAxiBready_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiBready o = siliconOutPAxiBready o := rfl
private theorem boot0_siliconOutPAxiAr_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiAr o = siliconOutPAxiAr o := rfl
private theorem boot0_siliconOutPAxiRready_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiRready o = siliconOutPAxiRready o := rfl
private theorem boot0_siliconOutPAxi_all_eq (o : BitVec 2319) :
    Boot0.siliconOutPAxiAw o = siliconOutPAxiAw o ∧ Boot0.siliconOutPAxiW o = siliconOutPAxiW o ∧
    Boot0.siliconOutPAxiBready o = siliconOutPAxiBready o ∧
    Boot0.siliconOutPAxiAr o = siliconOutPAxiAr o ∧
    Boot0.siliconOutPAxiRready o = siliconOutPAxiRready o := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Certified-silicon equivalence between `Boot0SiliconBridge.pAxi{Write,Read}HandshakeAt` and
`Boot0QuartzInit.pAxi{Write,Read}HandshakeAt` at every cycle `< k` (`<= std3`). -/
public theorem boot0_silicon_pAxi_handshakes_iff {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat) (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let outs := fun t => siliconOutAt siliconStep a0 effIn t
    (∀ tAw tW tB, tAw < k → tW < k → tB < k →
      ∀ (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2),
        Boot0.pAxiWriteHandshakeAt inputs outs tAw tW tB addr data strb resp ↔
        pAxiWriteHandshakeAt inputs outs tAw tW tB addr data strb resp) ∧
    (∀ tAr tR, tAr < k → tR < k → ∀ (addr data : BitVec 32) (resp : BitVec 2),
        Boot0.pAxiReadHandshakeAt inputs outs tAr tR addr data resp ↔
        pAxiReadHandshakeAt inputs outs tAr tR addr data resp) := by
  have hBoot0 := Boot0.baochip1xSilicon_pAxi_handshakes_adapter0
    hCert a0 inputs ramTrace k hPins hRun
  have hM0 := (Boot0.baochip1xSilicon_boot0_inNetlist_and_m0_pins
    hCert a0 inputs ramTrace k hPins hRun).2.2.2.2.2.2
  dsimp only at hBoot0 hM0 ⊢
  refine ⟨fun tAw tW tB hAwLt hWLt hBLt addr data strb resp => ?_,
          fun tAr tR hArLt hRLt addr data resp => ?_⟩
  · rw [hBoot0.1 tAw tW tB hAwLt hWLt hBLt addr data strb resp]
    have hAw := (boot0_siliconOutPAxiAw_eq _).symm.trans (hM0 tAw hAwLt).1
    have hW := (boot0_siliconOutPAxiW_eq _).symm.trans (hM0 tW hWLt).2.1
    have hBr := (boot0_siliconOutPAxiBready_eq _).symm.trans (hM0 tB hBLt).2.2.1
    unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
    rw [hAw, hW, hBr]; dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨fun ⟨h1, h2, a1, a2, a3, w1, w2, w3, w4, b1, b2, b3⟩ =>
             ⟨h1, h2, ⟨a1, a2, a3⟩, ⟨w1, w2, w3, w4⟩, ⟨b1, b2, b3⟩⟩,
           fun ⟨h1, h2, ⟨a1, a2, a3⟩, ⟨w1, w2, w3, w4⟩, ⟨b1, b2, b3⟩⟩ =>
             ⟨h1, h2, a1, a2, a3, w1, w2, w3, w4, b1, b2, b3⟩⟩
  · rw [hBoot0.2 tAr tR hArLt hRLt addr data resp]
    have hAr := (boot0_siliconOutPAxiAr_eq _).symm.trans (hM0 tAr hArLt).2.2.2.1
    have hRr := (boot0_siliconOutPAxiRready_eq _).symm.trans (hM0 tR hRLt).2.2.2.2
    unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt
    rw [hAr, hRr]; dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨fun ⟨h1, a1, a2, a3, r1, r2, r3, r4⟩ => ⟨h1, ⟨a1, a2, a3⟩, ⟨r1, r2, r3, r4⟩⟩,
           fun ⟨h1, ⟨a1, a2, a3⟩, ⟨r1, r2, r3, r4⟩⟩ => ⟨h1, a1, a2, a3, r1, r2, r3, r4⟩⟩
/-- Specialization of `boot0_silicon_pAxi_handshakes_iff` to `SiliconBoot0ClosedRun`. -/
private theorem boot0_siliconBoot0ClosedRun_pAxi_handshakes_iff {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k) :
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    let outs := fun t => siliconOutAt siliconStep a0 effIn t
    (∀ tAw tW tB, tAw < k → tW < k → tB < k →
      ∀ (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2),
        Boot0.pAxiWriteHandshakeAt effIn outs tAw tW tB addr data strb resp ↔
        pAxiWriteHandshakeAt effIn outs tAw tW tB addr data strb resp) ∧
    (∀ tAr tR, tAr < k → tR < k → ∀ (addr data : BitVec 32) (resp : BitVec 2),
        Boot0.pAxiReadHandshakeAt effIn outs tAr tR addr data resp ↔
        pAxiReadHandshakeAt effIn outs tAr tR addr data resp) := by
  let baseIn := fun j => feedChipBusEnv (envTrace j) (feedChipExtPeriphs (extTrace j) (inputs j))
  have hBasePins : ∀ t < k, SiliconFunctionalPins (baseIn t) := fun t ht =>
    siliconFunctionalPins_feedChipBusEnv (envTrace t) _
      ((siliconFunctionalPins_feedChipExtPeriphs (extTrace t) (inputs t)).mpr (hPins t ht))
  have hEq := boot0_silicon_pAxi_handshakes_iff hCert a0 baseIn ramTrace k hBasePins
    (fun t ht => (hRun t ht).1)
  have hRsp : ∀ j,
      let lhs := feedChipRams18 (ramTrace j) (baseIn j); let rhs := baseIn j
      qget(lhs.func.pAxiRsp.awready) = qget(rhs.func.pAxiRsp.awready) ∧
      qget(lhs.func.pAxiRsp.wready) = qget(rhs.func.pAxiRsp.wready) ∧
      qget(lhs.func.pAxiRsp.b.valid) = qget(rhs.func.pAxiRsp.b.valid) ∧
      qget(lhs.func.pAxiRsp.b.resp) = qget(rhs.func.pAxiRsp.b.resp) ∧
      qget(lhs.func.pAxiRsp.arready) = qget(rhs.func.pAxiRsp.arready) ∧
      qget(lhs.func.pAxiRsp.r.valid) = qget(rhs.func.pAxiRsp.r.valid) ∧
      qget(lhs.func.pAxiRsp.r.data) = qget(rhs.func.pAxiRsp.r.data) ∧
      qget(lhs.func.pAxiRsp.r.resp) = qget(rhs.func.pAxiRsp.r.resp) := fun j => by
    generalize baseIn j = b
    rcases b with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [feedChipRams18, feedChipRams18In, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hEq hRsp ⊢
  refine ⟨fun tAw tW tB hAw hW hB a d s r =>
    (Boot0.pAxiWriteHandshakeAt_feedChipRams18 baseIn ramTrace _ tAw tW tB a d s r).trans
      ((hEq.1 tAw tW tB hAw hW hB a d s r).trans ?_),
    fun tAr tR hAr hR a d r =>
    (Boot0.pAxiReadHandshakeAt_feedChipRams18 baseIn ramTrace _ tAr tR a d r).trans
      ((hEq.2 tAr tR hAr hR a d r).trans ?_)⟩
  · unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt boot0EffIn
    rw [(hRsp tAw).1, (hRsp tW).2.1, (hRsp tB).2.2.1, (hRsp tB).2.2.2.1]
  · unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt boot0EffIn
    rw [(hRsp tAr).2.2.2.2.1, (hRsp tR).2.2.2.2.2.1, (hRsp tR).2.2.2.2.2.2.1,
        (hRsp tR).2.2.2.2.2.2.2]

/-! ## 3. Exact `Boot0Header` / `Boot0Specs` ↔ `MMode.Boot0QuartzInit` Alignment -/
private theorem boot0_hwConstants_eq :
    M0_RRC_BASE = Boot0.HW_RRC_BASE ∧ M0_CORESUB_SRAMTRM_BASE = Boot0.HW_CORESUB_SRAMTRM_BASE ∧
    M0_SEG_LKEY_MEM = Boot0.HW_SEG_LKEY_MEM ∧ M0_COMBOHASH_BASE = Boot0.HW_COMBOHASH_BASE ∧
    M0_SYSCTRL_BASE = Boot0.HW_SYSCTRL_BASE ∧ M0_DUART_BASE = Boot0.HW_DUART_BASE ∧
    M0_MESH_BASE = Boot0.HW_MESH_BASE ∧ M0_SENSORC_BASE = Boot0.HW_SENSORC_BASE ∧
    M0_GLUECHAIN_BASE = Boot0.HW_GLUECHAIN_BASE ∧ M0_AO_SYSCTRL_BASE = Boot0.HW_AO_SYSCTRL_BASE ∧
    M0_UDMA_CTRL_BASE = Boot0.HW_UDMA_CTRL_BASE ∧ M1_COREUSER_BASE = Boot0.HW_COREUSER_BASE ∧
    M1_IRQARRAY13_BASE = Boot0.HW_IRQARRAY13_BASE ∧ M1_TIMER0_BASE = Boot0.HW_TIMER0_BASE ∧
    BOOT0_RESET_PC = Boot0.BOOT0_START ∧ BOOT0_RRC_SECURITY_MODE = Boot0.RRC_SECURITY_MODE ∧
    BOOT0_TIMER0_RELOAD = Boot0.TIMER0_RELOAD_1MS ∧
    BOOT0_IRQARRAY13_BIT = Boot0.IRQARRAY13_IRQ_BIT :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem inM0Addr_iff_boot0Aperture (pa : BitVec 32) :
    InM0Addr pa ↔ Boot0.boot0Aperture pa = .m0 := by
  have hTop : (pa.extractLsb' 28 4).toNat = pa.toNat / 2 ^ 28 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := pa.isLt; exact Nat.mod_eq_of_lt (by omega)
  unfold InM0Addr Boot0.boot0Aperture; constructor
  · intro ⟨hLo, hHi⟩
    rcases (by omega : pa.toNat / 2 ^ 28 = 4 ∨ pa.toNat / 2 ^ 28 = 5) with h4 | h5
    · simp [show pa.extractLsb' 28 4 = 4#4 from BitVec.eq_of_toNat_eq (by rw [hTop, h4]; rfl)]
    · simp [show pa.extractLsb' 28 4 = 5#4 from BitVec.eq_of_toNat_eq (by rw [hTop, h5]; rfl)]
  · intro hAp
    by_cases h45 : (pa.extractLsb' 28 4 == 4#4 || pa.extractLsb' 28 4 == 5#4) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h45
      rcases h45 with h4 | h5
      · have := congrArg BitVec.toNat h4; rw [hTop] at this; change pa.toNat / 2 ^ 28 = 4 at this
        omega
      · have := congrArg BitVec.toNat h5; rw [hTop] at this; change pa.toNat / 2 ^ 28 = 5 at this
        omega
    · simp only [h45, Bool.false_eq_true, ↓reduceIte] at hAp
      split at hAp
      · cases hAp
      · split at hAp <;> cases hAp
private theorem boot0Aperture_of_inM1CsrAddr (pa : BitVec 32) (h : InM1CsrAddr pa) :
    Boot0.boot0Aperture pa = .m1 := by
  have hTop := (m1CsrAperture_extract pa h).1; unfold Boot0.boot0Aperture; rw [hTop]; decide
public section
@[expose] def boot0SceramList : List (BitVec 32 × BitVec 32) :=
  Boot0.combohashConstTables.flatMap fun t => (List.range t.wordCount).map fun i =>
    (Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * i),
     Boot0.boot0U32At (t.rodataOff + 4 * i))
@[expose] def writesToMmioEvents (ws : List (BitVec 32 × BitVec 32)) : List (MmioEvent 32) :=
  ws.map fun p => MmioEvent.write p.1 p.2 32
@[expose] def inM0AddrBool (pa : BitVec 32) : Bool :=
  let hi4 := pa.extractLsb' 28 4; hi4 == 4#4 || hi4 == 5#4
end
public theorem inM0AddrBool_eq_true_iff (pa : BitVec 32) :
    inM0AddrBool pa = true ↔ InM0Addr pa := by
  rw [inM0Addr_iff_boot0Aperture]; unfold inM0AddrBool Boot0.boot0Aperture; constructor
  · intro h; simp [h]
  · intro h
    by_cases hc : (pa.extractLsb' 28 4 == 4#4 || pa.extractLsb' 28 4 == 5#4) = true
    · exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; split at h
      · cases h
      · split at h <;> cases h
public theorem boot0SceramList_length : boot0SceramList.length = 428 := by
  unfold boot0SceramList; simp only [List.length_flatMap, List.length_map, List.length_range]
  decide
@[expose] public def boot0SceramWord (i : Fin 428) : BitVec 32 × BitVec 32 :=
  boot0SceramList[i.val]'(by rw [boot0SceramList_length]; exact i.isLt)
private theorem boot0SceramWord_spec (i : Fin 428) :
    ∃ t ∈ Boot0.combohashConstTables, ∃ j < t.wordCount,
      boot0SceramWord i = (Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * j),
        Boot0.boot0U32At (t.rodataOff + 4 * j)) := by
  have hMem : boot0SceramWord i ∈ boot0SceramList := List.getElem_mem _
  unfold boot0SceramList at hMem; rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨t, ht, hj⟩; rw [List.mem_map] at hj
  rcases hj with ⟨j, hjR, hEq⟩; rw [List.mem_range] at hjR; exact ⟨t, ht, j, hjR, hEq.symm⟩
private theorem boot0SceramWord_of_hashEngineInit {log : List (MmioEvent 32)}
    (hHash : Boot0.HashEngineInit log) (i : Fin 428) :
    Boot0.HasMmioEvent log (.write (boot0SceramWord i).1 (boot0SceramWord i).2 32) := by
  obtain ⟨t, ht, j, hj, hEq⟩ := boot0SceramWord_spec i; rw [hEq]; exact hHash.1 t ht j hj
private def tablesContig (off : Nat) : List Boot0.HashConstTableDesc → Bool
  | [] => true
  | t :: ts => (t.dstOff == off) && tablesContig (off + 4 * t.wordCount) ts
private def tablesWords : List Boot0.HashConstTableDesc → Nat
  | [] => 0
  | t :: ts => t.wordCount + tablesWords ts
private theorem tablesContig_addrs (ts : List Boot0.HashConstTableDesc) (off : Nat)
    (h : tablesContig off ts = true) :
    (ts.flatMap fun t => (List.range t.wordCount).map fun i =>
      Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * i)) =
    (List.range (tablesWords ts)).map fun j =>
      Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (off + 4 * j) := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih =>
    dsimp only [tablesContig] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hOff, hRest⟩
    dsimp only [tablesWords]
    simp only [List.flatMap_cons, List.range_add, List.map_append, List.map_map,
      Function.comp_def, hOff]
    rw [ih (off + 4 * t.wordCount) hRest]; congr 1
    apply List.map_congr_left; intro j _; congr 1; congr 1; omega
private theorem boot0SceramWord_addr_eq (i : Fin 428) :
    (boot0SceramWord i).1 = M0_SEG_LKEY_MEM + BitVec.ofNat 32 (4 * i.val) := by
  have hAddrs : boot0SceramList.map Prod.fst =
      (List.range 428).map fun j => M0_SEG_LKEY_MEM + BitVec.ofNat 32 (4 * j) := by
    unfold boot0SceramList; simp only [List.map_flatMap, List.map_map, Function.comp_def]
    have hT := tablesContig_addrs Boot0.combohashConstTables 0 (by decide)
    rw [(by decide : tablesWords Boot0.combohashConstTables = 428)] at hT
    simpa [M0_SEG_LKEY_MEM, Boot0.HW_SEG_LKEY_MEM] using hT
  have hIdx := congrArg (fun l => l[i.val]?) hAddrs
  have hi1 : i.val < (boot0SceramList.map Prod.fst).length := by
    rw [List.length_map, boot0SceramList_length]; exact i.isLt
  have hi2 : i.val < ((List.range 428).map (fun j =>
      M0_SEG_LKEY_MEM + BitVec.ofNat 32 (4 * j))).length := by simp [i.isLt]
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hIdx
  simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hIdx; exact hIdx
private theorem boot0SceramWord_inM0 (i : Fin 428) : InM0Addr (boot0SceramWord i).1 := by
  rw [boot0SceramWord_addr_eq i]; unfold InM0Addr M0_SEG_LKEY_MEM
  have := i.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
private theorem boot0SceramWord_wordAlign (i : Fin 428) :
    wordAlign32 (boot0SceramWord i).1 = (boot0SceramWord i).1 := by
  rw [boot0SceramWord_addr_eq i]; apply BitVec.eq_of_toNat_eq; rw [wordAlign32_toNat]
  unfold M0_SEG_LKEY_MEM; have := i.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
private theorem boot0_writeLists_align (log : List (MmioEvent 32)) :
    (Boot0.RrcSecModeInit log ↔
      Boot0.HasMmioEvent log (.write M0_RRC_BASE BOOT0_RRC_SECURITY_MODE 32)) ∧
    (Boot0.ClockInit350Mhz log ↔
      Boot0.HasOrderedMmio log (writesToMmioEvents sysctrlClock350Writes) ∧
      ∃ v, v &&& 1#32 = 1#32 ∧
        Boot0.HasMmioEvent log (.read (M0_SYSCTRL_BASE + 0x010#32) v 32)) ∧
    (writesToMmioEvents sensorcInitWrites =
      [ .write (Boot0.HW_SENSORC_BASE + 0x00c#32) 0x3f#32 32
      , .write (Boot0.HW_SENSORC_BASE + 0x000#32) 0#32 32
      , .write (Boot0.HW_SENSORC_BASE + 0x04c#32) 0x1ff#32 32
      , .write (Boot0.HW_SENSORC_BASE + 0x018#32) 0xc#32 32
      , .write (Boot0.HW_SENSORC_BASE + 0x010#32) 0#32 32 ]) ∧
    (writesToMmioEvents meshInitWrites =
      [ .write (Boot0.HW_MESH_BASE + 0x010#32) 0#32 32
      , .write (Boot0.HW_MESH_BASE + 0x014#32) 0#32 32
      , .write (Boot0.HW_MESH_BASE + 0x000#32) 0xa5a5_a5a5#32 32
      , .write (Boot0.HW_MESH_BASE + 0x004#32) 0x5a5a_5a5a#32 32 ]) ∧
    (writesToMmioEvents combohashInitWrites =
      [ .write (Boot0.HW_COMBOHASH_BASE + 0x018#32) 0#32 32
      , .write (Boot0.HW_COMBOHASH_BASE + 0x000#32) 0xff#32 32
      , .write (Boot0.HW_COMBOHASH_BASE + 0x00c#32) 0xf#32 32
      , .write (Boot0.HW_COMBOHASH_BASE + 0x004#32) 0x5a#32 32 ]) :=
  ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl⟩

/-! ### 3a. Chronological M0 Log ↔ Physical `p_axi_*` Pins & `ExtSocPeriphs` Transfer -/
public section
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
structure EarlyInitM0LogExt (log : List (MmioEvent 32)) : Prop where
  duartInit   : Boot0.HasOrderedMmio log (writesToMmioEvents duart350Writes)
  sramTrimOrd : Boot0.HasOrderedMmio log (writesToMmioEvents sramTrimWrites)
/-- Event-level refinement between a Kraken ISA M0 `MmioEvent 32` (recording architectural access
width `8`/`16`/`32` and zero-extended lane-extracted read data) and an AXI4-Lite M0
`ExtSocPeriphsState.m0Log` event (writes already carry strobe-decoded `m0WriteEvent`, whereas
AXI4-Lite reads lack an `arsize` channel and always log the full 32-bit `rdata` word). Admits
real `v0.10.0` `bao1x-boot0.img` 8-bit `LBU` M0 reads (including the 256 `LBU` reads at
`0x6000_340e` from `0x5000_0000..0x5000_00ff`), 16-bit aligned `LH`/`LHU`, and 32-bit aligned
`LW`. -/
@[expose] def M0EventRefines (krEv busEv : MmioEvent 32) : Prop :=
  match krEv, busEv with
  | .write a d w, .write a' d' w' => a = a' ∧ d = d' ∧ w = w'
  | .read a v bits, .read a' rd32 bits' =>
      a = a' ∧ bits' = 32 ∧
      ((bits = 8 ∨ (bits = 16 ∧ a &&& 1#32 = 0#32)) ∨ (bits = 32 ∧ a &&& 3#32 = 0#32)) ∧
      v = (extractLaneBits rd32 a bits).zeroExtend 32
  | _, _ => False
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Pointwise refinement between Kraken's M0 log (`m0EventsOf st.mmioLog`) and the AXI4-Lite M0
bus log (`ext.m0Log`) under `M0EventRefines`. -/
inductive M0LogRefines : List (MmioEvent 32) → List (MmioEvent 32) → Prop where
  | nil : M0LogRefines [] []
  | cons {krEv busEv : MmioEvent 32} {krRest busRest : List (MmioEvent 32)} :
      M0EventRefines krEv busEv → M0LogRefines krRest busRest →
      M0LogRefines (krEv :: krRest) (busEv :: busRest)
/-- Exact AXI4-Lite strobe + lane-shifted write word matching an M0 write `(addr, data, w)` for
ALL RISC-V write widths (`8`-bit `SB`, `16`-bit `SH`, and `32`-bit `SW`) with strict address-lane
alignment (`ValidRiscvWriteLane`). -/
@[expose] def m0WritePinMatches (addr data : BitVec 32) (w : Nat)
    (busData : BitVec 32) (strb : BitVec 4) : Prop :=
  ValidRiscvWriteLane addr strb ∧ m0WriteEvent addr busData strb = .write addr data w
/-- Exact AXI4-Lite 32-bit read word matching an M0 read `(addr, val, w)` (direct equality for
bus-level 32-bit reads, or `M0EventRefines` lane extraction for 8/16/32-bit ISA reads). -/
@[expose] def m0ReadPinMatches (addr val : BitVec 32) (w : Nat) (rd32 : BitVec 32) : Prop :=
  (w = 32 ∧ val = rd32) ∨ M0EventRefines (.read addr val w) (.read addr rd32 32)
/-- Chronological backing of EVERY external M0 event (8-bit `SB`, 16-bit `SH`, and 32-bit `SW`
writes, plus 8/16/32-bit reads) in a newest-at-head `Kraken.RISCV.MmioEvent` log by drained
physical M0 `p_axi_*` handshakes inside `[lo, hi)`. Stepping across complete 9-cycle
`MmioFabricBridge` round-trips preserves `ExtPeriphsDrained` (`bValid = 0#1 ∧ rValid = 0#1`). -/
@[expose] def M0LogBackedByPins (inps : Nat → Baochip1xSiliconWrapIn.interp)
    (outs : Nat → BitVec 2319) (lo hi : Nat) : List (MmioEvent 32) → Prop
  | [] => lo ≤ hi
  | .write addr data w :: rest =>
      if inM0AddrBool addr = true then
        ∃ mid tAw tW tB busData strb, lo ≤ mid ∧ mid ≤ tAw ∧ mid ≤ tW ∧ tB < hi ∧
          m0WritePinMatches addr data w busData strb ∧
          pAxiWriteHandshakeAt inps outs tAw tW tB addr busData strb 0#2 ∧
          M0LogBackedByPins inps outs lo mid rest
      else M0LogBackedByPins inps outs lo hi rest
  | .read addr val w :: rest =>
      if inM0AddrBool addr = true then
        ∃ mid tAr tR rd32, lo ≤ mid ∧ mid ≤ tAr ∧ tR < hi ∧
          m0ReadPinMatches addr val w rd32 ∧
          pAxiReadHandshakeAt inps outs tAr tR addr rd32 0#2 ∧
          M0LogBackedByPins inps outs lo mid rest
      else M0LogBackedByPins inps outs lo hi rest
@[expose] def ExtPeriphsDrained (e : ExtSocPeriphsState) : Prop :=
  e.awPending = false ∧ e.wPending = false ∧ e.bValid = 0#1 ∧ e.rValid = 0#1
@[expose] def applyM0LogWrites (regs0 : BitVec 32 → BitVec 32) :
    List (MmioEvent 32) → (BitVec 32 → BitVec 32)
  | [] => regs0
  | .write addr data w :: rest =>
      if (w == 32 && inM0AddrBool addr) = true then
        let prev := applyM0LogWrites regs0 rest
        fun a => if a == wordAlign32 addr then data else prev a
      else applyM0LogWrites regs0 rest
  | .read _ _ _ :: rest => applyM0LogWrites regs0 rest
@[expose] def LatestM0Write (log : List (MmioEvent 32)) (addr val : BitVec 32) : Prop :=
  ∃ pfx sfx, log = pfx ++ .write addr val 32 :: sfx ∧
    ∀ a d w, MmioEvent.write a d w ∈ pfx → InM0Addr a →
      wordAlign32 a = wordAlign32 addr → w = 32 ∧ d = val
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- No-clobber condition on the `17` un-overwritten M0 peripheral registers in `EarlyInitComplete`
(excluding `udmaCtrl`, `sceramTables`, and `combohashFunc`, which `bao1x-boot0.img` genuinely
overwrites during SHA-512 KAT and post-KAT UART setup before `0x6000_44b4` and which
`ExtSocPeriphsInitialized` checks in `e.m0Log`). -/
structure M0NoClobberAfterInit (log : List (MmioEvent 32)) : Prop where
  rrcSecMode     : LatestM0Write log M0_RRC_BASE BOOT0_RRC_SECURITY_MODE
  sysctrlCguSel0 : LatestM0Write log (M0_SYSCTRL_BASE + 0x010#32) 0x0001#32
  sysctrlPllMn   : LatestM0Write log (M0_SYSCTRL_BASE + 0x0a0#32) 0x3057#32
  sysctrlPllF    : LatestM0Write log (M0_SYSCTRL_BASE + 0x0a4#32) 0x0080_0000#32
  sysctrlPllQ    : LatestM0Write log (M0_SYSCTRL_BASE + 0x0a8#32) 0x3311#32
  sysctrlPllCtl  : LatestM0Write log (M0_SYSCTRL_BASE + 0x0ac#32) 0x0053#32
  aoSysctrlPmu0  : LatestM0Write log (M0_AO_SYSCTRL_BASE + 0x020#32) 0x0842_0420#32
  aoSysctrlPmu1  : LatestM0Write log (M0_AO_SYSCTRL_BASE + 0x024#32) 0x0000_0002#32
  duartDiv       : LatestM0Write log (M0_DUART_BASE + 0x0c#32) 48#32
  duartCtrl      : LatestM0Write log (M0_DUART_BASE + 0x04#32) 1#32
  sram0Wait      : LatestM0Write log (M0_CORESUB_SRAMTRM_BASE + 0x00c#32) 0x8#32
  ramSecParity   : LatestM0Write log (M0_CORESUB_SRAMTRM_BASE + 0x030#32) 0xf#32
  sensorcCtrl    : LatestM0Write log (M0_SENSORC_BASE + 0x00c#32) 0x3f#32
  sensorcMask    : LatestM0Write log (M0_SENSORC_BASE + 0x04c#32) 0x1ff#32
  meshKey0       : LatestM0Write log (M0_MESH_BASE + 0x000#32) 0xa5a5_a5a5#32
  meshKey1       : LatestM0Write log (M0_MESH_BASE + 0x004#32) 0x5a5a_5a5a#32
  combohashAr    : LatestM0Write log (M0_COMBOHASH_BASE + 0x004#32) 0x5a#32
/-- Boolean classifier selecting external M0 (`0x4000_0000..0x5FFF_FFFF`) MMIO events. -/
@[expose] def isM0Event : MmioEvent 32 → Bool
  | .read a _ _  => Boot0.boot0Aperture a == .m0
  | .write a _ _ => Boot0.boot0Aperture a == .m0
/-- Filter an ISA `MmioEvent 32` log to external M0 (`p_axi_*`) events. -/
@[expose] def m0EventsOf (log : List (MmioEvent 32)) : List (MmioEvent 32) :=
  log.filter isM0Event
end
private theorem M0EventRefines.write_left_iff {a d : BitVec 32} {w : Nat} {busEv : MmioEvent 32} :
    M0EventRefines (.write a d w) busEv ↔ busEv = .write a d w := by
  cases busEv with
  | write a' d' w' =>
    exact ⟨fun ⟨h1, h2, h3⟩ => by subst h1; subst h2; subst h3; rfl,
      fun h => by injection h with h1 h2 h3; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩
  | read _ _ _ => exact ⟨False.elim, fun h => by cases h⟩
private theorem M0EventRefines.write_right_iff {a d : BitVec 32} {w : Nat} {krEv : MmioEvent 32} :
    M0EventRefines krEv (.write a d w) ↔ krEv = .write a d w := by
  cases krEv with
  | write a' d' w' =>
    exact ⟨fun ⟨h1, h2, h3⟩ => by subst h1; subst h2; subst h3; rfl,
      fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
  | read _ _ _ => exact ⟨False.elim, fun h => by cases h⟩
private theorem M0EventRefines.read32_eq {a v : BitVec 32} {busEv : MmioEvent 32}
    (h : M0EventRefines (.read a v 32) busEv) : busEv = .read a v 32 := by
  cases busEv with
  | write _ _ _ => exact False.elim h
  | read a' rd32 bits' =>
    rcases h with ⟨rfl, rfl, hW, hV⟩
    rcases hW with (h8 | ⟨h16, _⟩) | ⟨_, hAl⟩
    · cases h8
    · cases h16
    · rw [extractLaneBits_aligned32 rd32 a hAl] at hV
      have hZe : rd32.zeroExtend 32 = rd32 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt rd32.isLt])
      rw [hZe] at hV; subst hV; rfl
private theorem m0WritePinMatches_w32 {addr data busData : BitVec 32} {strb : BitVec 4}
    (h : m0WritePinMatches addr data 32 busData strb) :
    strb = 0xF#4 ∧ busData = data ∧ addr &&& 3#32 = 0#32 := by
  rcases h with ⟨hLane, hEv⟩
  have ⟨hFull, hAl⟩ := (m0WriteEvent_bits32_lane_iff hLane).mp ⟨addr, data, hEv⟩
  rw [hFull, m0WriteEvent_full] at hEv
  injection hEv with _ hD _
  exact ⟨hFull, hD, hAl⟩
private theorem m0ReadPinMatches_w32 {addr val rd32 : BitVec 32}
    (h : m0ReadPinMatches addr val 32 rd32) : val = rd32 := by
  rcases h with ⟨_, hEq⟩ | hRef
  · exact hEq
  · have hEq := M0EventRefines.read32_eq hRef; injection hEq with _ hV _; exact hV.symm
private theorem M0EventRefines.refl_write (a d : BitVec 32) (w : Nat) :
    M0EventRefines (.write a d w) (.write a d w) := ⟨rfl, rfl, rfl⟩
private theorem M0EventRefines.refl_read32 {a v : BitVec 32} (hAl : a &&& 3#32 = 0#32) :
    M0EventRefines (.read a v 32) (.read a v 32) := by
  refine ⟨rfl, rfl, Or.inr ⟨rfl, hAl⟩, ?_⟩
  rw [extractLaneBits_aligned32 v a hAl]
  exact (BitVec.eq_of_toNat_eq (by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt v.isLt])).symm
/-- Non-vacuity of sub-word `LBU` M0 read refinement at `0x5000_0001` (`bao1x-boot0.img`
`0x6000_340e` scans `0x5000_0000..0x5000_00ff` with 8-bit `LBU` over 32-bit AXI4-Lite M0 reads). -/
public theorem m0EventRefines_lbu_nonvacuous :
    M0EventRefines (.read 0x5000_0001#32 0xab#32 8) (.read 0x5000_0001#32 0x0000_ab00#32 32) :=
  ⟨rfl, rfl, Or.inl (Or.inl rfl), by decide⟩
private theorem m0EventRefines_of_extSocRead (addr rd32 : BitVec 32) (bits : Nat)
    (hW : (bits = 8 ∨ (bits = 16 ∧ addr &&& 1#32 = 0#32)) ∨ (bits = 32 ∧ addr &&& 3#32 = 0#32)) :
    M0EventRefines (.read addr ((extractLaneBits rd32 addr bits).zeroExtend 32) bits)
      (.read addr rd32 32) :=
  ⟨rfl, rfl, hW, rfl⟩
private theorem m0LogRefines_self {l : List (MmioEvent 32)}
    (h : l.all (fun e => match e with
      | .write _ _ _ => true
      | .read a _ w => w == 32 && ((a &&& 3#32) == 0#32)) = true) :
    M0LogRefines l l := by
  induction l with
  | nil => exact .nil
  | cons ev rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine .cons ?_ (ih h.2)
    cases ev with
    | write a d w => exact M0EventRefines.refl_write a d w
    | read a v w =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h.1 with ⟨rfl, hAl⟩
      exact M0EventRefines.refl_read32 hAl
private theorem m0LogRefines_split_write_left {krLog busLog pfx sfx : List (MmioEvent 32)}
    {a d : BitVec 32} {w : Nat} (hRef : M0LogRefines krLog busLog)
    (hEq : krLog = pfx ++ .write a d w :: sfx) :
    ∃ pfx' sfx', busLog = pfx' ++ .write a d w :: sfx' ∧
      M0LogRefines pfx pfx' ∧ M0LogRefines sfx sfx' := by
  induction pfx generalizing krLog busLog with
  | nil =>
    cases hRef with
    | nil => cases hEq
    | cons hEv hRest =>
      injection hEq with hHd hTl; subst hHd; subst hTl
      exact ⟨[], _, by rw [M0EventRefines.write_left_iff.mp hEv]; rfl, .nil, hRest⟩
  | cons hd tl ih =>
    cases hRef with
    | nil => cases hEq
    | cons hEv hRest =>
      injection hEq with hHd hTl; subst hHd
      obtain ⟨p', s', hB, hP, hS⟩ := ih hRest hTl
      exact ⟨_ :: p', s', by rw [hB]; rfl, .cons hEv hP, hS⟩
private theorem m0LogRefines_split_write_right {krLog busLog pfx sfx : List (MmioEvent 32)}
    {a d : BitVec 32} {w : Nat} (hRef : M0LogRefines krLog busLog)
    (hEq : busLog = pfx ++ .write a d w :: sfx) :
    ∃ pfx' sfx', krLog = pfx' ++ .write a d w :: sfx' ∧
      M0LogRefines pfx' pfx ∧ M0LogRefines sfx' sfx := by
  induction pfx generalizing krLog busLog with
  | nil =>
    cases hRef with
    | nil => cases hEq
    | cons hEv hRest =>
      injection hEq with hHd hTl; subst hHd; subst hTl
      exact ⟨[], _, by rw [M0EventRefines.write_right_iff.mp hEv]; rfl, .nil, hRest⟩
  | cons hd tl ih =>
    cases hRef with
    | nil => cases hEq
    | cons hEv hRest =>
      injection hEq with hHd hTl; subst hHd
      obtain ⟨p', s', hK, hP, hS⟩ := ih hRest hTl
      exact ⟨_ :: p', s', by rw [hK]; rfl, .cons hEv hP, hS⟩
/-- **Write-Preservation Theorem (`m0Writes_preserved_of_refines`, `<= std3`):**
Every M0 `.write` event (`SB`/`SH`/`SW`) is preserved 1:1 between Kraken's M0 log and
`ExtSocPeriphsState.m0Log` under `M0LogRefines` (supporting `EarlyInitComplete` and
`SecretsWipedSpec` write checks alongside 8-bit `LBU` / 16-bit `LHU` M0 reads). -/
public theorem m0Writes_preserved_of_refines {krLog busLog : List (MmioEvent 32)}
    (hRef : M0LogRefines krLog busLog) (a d : BitVec 32) (w : Nat) :
    MmioEvent.write a d w ∈ krLog ↔ MmioEvent.write a d w ∈ busLog := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨p, s, hEq⟩ := List.append_of_mem hm
    obtain ⟨p', s', hB, _, _⟩ := m0LogRefines_split_write_left hRef hEq
    rw [hB]; exact List.mem_append_right p' (List.mem_cons_self ..)
  · obtain ⟨p, s, hEq⟩ := List.append_of_mem hm
    obtain ⟨p', s', hK, _, _⟩ := m0LogRefines_split_write_right hRef hEq
    rw [hK]; exact List.mem_append_right p' (List.mem_cons_self ..)
public theorem latestM0Write_iff_of_refines {krLog busLog : List (MmioEvent 32)}
    (hRef : M0LogRefines krLog busLog) (a v : BitVec 32) :
    LatestM0Write krLog a v ↔ LatestM0Write busLog a v := by
  refine ⟨fun ⟨p, s, hEq, hNc⟩ => ?_, fun ⟨p, s, hEq, hNc⟩ => ?_⟩
  · obtain ⟨p', s', hB, hP, _⟩ := m0LogRefines_split_write_left hRef hEq
    exact ⟨p', s', hB, fun x y w hm => hNc x y w ((m0Writes_preserved_of_refines hP x y w).mpr hm)⟩
  · obtain ⟨p', s', hK, hP, _⟩ := m0LogRefines_split_write_right hRef hEq
    exact ⟨p', s', hK, fun x y w hm => hNc x y w ((m0Writes_preserved_of_refines hP x y w).mp hm)⟩
public theorem m0NoClobberAfterInit_iff_of_refines {krLog busLog : List (MmioEvent 32)}
    (hRef : M0LogRefines krLog busLog) :
    M0NoClobberAfterInit krLog ↔ M0NoClobberAfterInit busLog :=
  ⟨fun h =>
    { rrcSecMode := (latestM0Write_iff_of_refines hRef _ _).mp h.rrcSecMode
    , sysctrlCguSel0 := (latestM0Write_iff_of_refines hRef _ _).mp h.sysctrlCguSel0
    , sysctrlPllMn := (latestM0Write_iff_of_refines hRef _ _).mp h.sysctrlPllMn
    , sysctrlPllF := (latestM0Write_iff_of_refines hRef _ _).mp h.sysctrlPllF
    , sysctrlPllQ := (latestM0Write_iff_of_refines hRef _ _).mp h.sysctrlPllQ
    , sysctrlPllCtl := (latestM0Write_iff_of_refines hRef _ _).mp h.sysctrlPllCtl
    , aoSysctrlPmu0 := (latestM0Write_iff_of_refines hRef _ _).mp h.aoSysctrlPmu0
    , aoSysctrlPmu1 := (latestM0Write_iff_of_refines hRef _ _).mp h.aoSysctrlPmu1
    , duartDiv := (latestM0Write_iff_of_refines hRef _ _).mp h.duartDiv
    , duartCtrl := (latestM0Write_iff_of_refines hRef _ _).mp h.duartCtrl
    , sram0Wait := (latestM0Write_iff_of_refines hRef _ _).mp h.sram0Wait
    , ramSecParity := (latestM0Write_iff_of_refines hRef _ _).mp h.ramSecParity
    , sensorcCtrl := (latestM0Write_iff_of_refines hRef _ _).mp h.sensorcCtrl
    , sensorcMask := (latestM0Write_iff_of_refines hRef _ _).mp h.sensorcMask
    , meshKey0 := (latestM0Write_iff_of_refines hRef _ _).mp h.meshKey0
    , meshKey1 := (latestM0Write_iff_of_refines hRef _ _).mp h.meshKey1
    , combohashAr := (latestM0Write_iff_of_refines hRef _ _).mp h.combohashAr },
   fun h =>
    { rrcSecMode := (latestM0Write_iff_of_refines hRef _ _).mpr h.rrcSecMode
    , sysctrlCguSel0 := (latestM0Write_iff_of_refines hRef _ _).mpr h.sysctrlCguSel0
    , sysctrlPllMn := (latestM0Write_iff_of_refines hRef _ _).mpr h.sysctrlPllMn
    , sysctrlPllF := (latestM0Write_iff_of_refines hRef _ _).mpr h.sysctrlPllF
    , sysctrlPllQ := (latestM0Write_iff_of_refines hRef _ _).mpr h.sysctrlPllQ
    , sysctrlPllCtl := (latestM0Write_iff_of_refines hRef _ _).mpr h.sysctrlPllCtl
    , aoSysctrlPmu0 := (latestM0Write_iff_of_refines hRef _ _).mpr h.aoSysctrlPmu0
    , aoSysctrlPmu1 := (latestM0Write_iff_of_refines hRef _ _).mpr h.aoSysctrlPmu1
    , duartDiv := (latestM0Write_iff_of_refines hRef _ _).mpr h.duartDiv
    , duartCtrl := (latestM0Write_iff_of_refines hRef _ _).mpr h.duartCtrl
    , sram0Wait := (latestM0Write_iff_of_refines hRef _ _).mpr h.sram0Wait
    , ramSecParity := (latestM0Write_iff_of_refines hRef _ _).mpr h.ramSecParity
    , sensorcCtrl := (latestM0Write_iff_of_refines hRef _ _).mpr h.sensorcCtrl
    , sensorcMask := (latestM0Write_iff_of_refines hRef _ _).mpr h.sensorcMask
    , meshKey0 := (latestM0Write_iff_of_refines hRef _ _).mpr h.meshKey0
    , meshKey1 := (latestM0Write_iff_of_refines hRef _ _).mpr h.meshKey1
    , combohashAr := (latestM0Write_iff_of_refines hRef _ _).mpr h.combohashAr }⟩
private theorem hasOrderedMmio_writes_iff_of_refines {krLog busLog evs : List (MmioEvent 32)}
    (hRef : M0LogRefines krLog busLog)
    (hW : ∀ e ∈ evs, ∃ a d w, e = .write a d w) :
    Boot0.HasOrderedMmio krLog evs ↔ Boot0.HasOrderedMmio busLog evs := by
  induction evs generalizing krLog busLog with
  | nil => exact Iff.rfl
  | cons hd tl ih =>
    obtain ⟨a, d, w, rfl⟩ := hW hd (List.mem_cons_self ..)
    cases tl with
    | nil => exact m0Writes_preserved_of_refines hRef a d w
    | cons hd2 tl2 =>
      have hTlW : ∀ e ∈ hd2 :: tl2, ∃ a' d' w', e = .write a' d' w' :=
        fun e he => hW e (List.mem_cons_of_mem _ he)
      refine ⟨fun ⟨p, s, hEq, hRest⟩ => ?_, fun ⟨p, s, hEq, hRest⟩ => ?_⟩
      · obtain ⟨p', s', hB, hP, _⟩ := m0LogRefines_split_write_left hRef hEq
        exact ⟨p', s', hB, (ih hP hTlW).mp hRest⟩
      · obtain ⟨p', s', hK, hP, _⟩ := m0LogRefines_split_write_right hRef hEq
        exact ⟨p', s', hK, (ih hP hTlW).mpr hRest⟩
public theorem isM0Event_eq_inM0AddrBool (ev : MmioEvent 32) :
    isM0Event ev =
      match ev with | .read a _ _ | .write a _ _ => inM0AddrBool a := by
  cases ev with
  | read a _ _ | write a _ _ =>
    dsimp only [isM0Event]
    cases h : inM0AddrBool a
    · have hNot : ¬ InM0Addr a := fun hm => by
        rw [(inM0AddrBool_eq_true_iff a).mpr hm] at h; cases h
      exact beq_eq_false_iff_ne.mpr (fun ha => hNot ((inM0Addr_iff_boot0Aperture a).mpr ha))
    · exact beq_iff_eq.mpr ((inM0Addr_iff_boot0Aperture a).mp ((inM0AddrBool_eq_true_iff a).mp h))
public theorem mem_m0EventsOf_of_inM0 {log : List (MmioEvent 32)} {a v : BitVec 32} {w : Nat}
    (hM0 : InM0Addr a) (hMem : MmioEvent.write a v w ∈ log) :
    MmioEvent.write a v w ∈ m0EventsOf log :=
  List.mem_filter.mpr
    ⟨hMem, by rw [isM0Event_eq_inM0AddrBool]; exact (inM0AddrBool_eq_true_iff a).mpr hM0⟩
public theorem m0LogBackedByPins_m0EventsOf {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo hi : Nat} {log : List (MmioEvent 32)} :
    M0LogBackedByPins inps outs lo hi (m0EventsOf log) ↔
      M0LogBackedByPins inps outs lo hi log := by
  induction log generalizing lo hi with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | write a d w =>
      dsimp only [m0EventsOf, List.filter]
      rw [isM0Event_eq_inM0AddrBool]
      cases hM : inM0AddrBool a
      · dsimp only; conv => rhs; unfold M0LogBackedByPins
        simp only [hM, Bool.false_eq_true, ↓reduceIte]; exact ih
      · unfold M0LogBackedByPins; simp only [hM, ↓reduceIte]
        exact ⟨fun ⟨m, tAw, tW, tB, bD, st, h1, h2, h3, h4, h5, h6, h7⟩ =>
            ⟨m, tAw, tW, tB, bD, st, h1, h2, h3, h4, h5, h6, ih.mp h7⟩,
          fun ⟨m, tAw, tW, tB, bD, st, h1, h2, h3, h4, h5, h6, h7⟩ =>
            ⟨m, tAw, tW, tB, bD, st, h1, h2, h3, h4, h5, h6, ih.mpr h7⟩⟩
    | read a v w =>
      dsimp only [m0EventsOf, List.filter]
      rw [isM0Event_eq_inM0AddrBool]
      cases hM : inM0AddrBool a
      · dsimp only; conv => rhs; unfold M0LogBackedByPins
        simp only [hM, Bool.false_eq_true, ↓reduceIte]; exact ih
      · unfold M0LogBackedByPins; simp only [hM, ↓reduceIte]
        exact ⟨fun ⟨m, tAr, tR, r32, h1, h2, h3, h4, h5, h6⟩ =>
            ⟨m, tAr, tR, r32, h1, h2, h3, h4, h5, ih.mp h6⟩,
          fun ⟨m, tAr, tR, r32, h1, h2, h3, h4, h5, h6⟩ =>
            ⟨m, tAr, tR, r32, h1, h2, h3, h4, h5, ih.mpr h6⟩⟩
private theorem applyM0LogWrites_m0EventsOf (regs0 : BitVec 32 → BitVec 32)
    (log : List (MmioEvent 32)) :
    applyM0LogWrites regs0 (m0EventsOf log) = applyM0LogWrites regs0 log := by
  induction log with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | write a d w =>
      dsimp only [m0EventsOf, List.filter]
      rw [isM0Event_eq_inM0AddrBool]; dsimp only
      cases hM : inM0AddrBool a
      · conv => rhs; unfold applyM0LogWrites
        simp only [hM, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      · unfold applyM0LogWrites; simp only [hM, Bool.and_true]
        change (if (w == 32) = true then
            fun x => if x == wordAlign32 a then d else applyM0LogWrites regs0 (m0EventsOf rest) x
          else applyM0LogWrites regs0 (m0EventsOf rest)) = _
        rw [ih]
    | read a v w =>
      dsimp only [m0EventsOf, List.filter]
      rw [isM0Event_eq_inM0AddrBool]; dsimp only
      cases hM : inM0AddrBool a <;> exact ih
public theorem latestM0Write_m0EventsOf {log : List (MmioEvent 32)} {a v : BitVec 32}
    (hM0 : InM0Addr a) (hLat : LatestM0Write log a v) :
    LatestM0Write (m0EventsOf log) a v := by
  rcases hLat with ⟨pfx, sfx, rfl, hNoClob⟩
  refine ⟨m0EventsOf pfx, m0EventsOf sfx, ?_, fun x y w hx =>
    hNoClob x y w (List.mem_filter.mp hx).1⟩
  have hEv : isM0Event (MmioEvent.write a v 32) = true := by
    rw [isM0Event_eq_inM0AddrBool]; exact (inM0AddrBool_eq_true_iff a).mpr hM0
  unfold m0EventsOf
  rw [List.filter_append, List.filter_cons, hEv]; rfl
private theorem m0NoClobberAfterInit_m0EventsOf {log : List (MmioEvent 32)}
    (h : M0NoClobberAfterInit log) : M0NoClobberAfterInit (m0EventsOf log) :=
  let f {a v} (hm : inM0AddrBool a = true) (hl : LatestM0Write log a v) :=
    latestM0Write_m0EventsOf ((inM0AddrBool_eq_true_iff a).mp hm) hl
  { rrcSecMode := f (by decide) h.rrcSecMode, sysctrlCguSel0 := f (by decide) h.sysctrlCguSel0
  , sysctrlPllMn := f (by decide) h.sysctrlPllMn, sysctrlPllF := f (by decide) h.sysctrlPllF
  , sysctrlPllQ := f (by decide) h.sysctrlPllQ, sysctrlPllCtl := f (by decide) h.sysctrlPllCtl
  , aoSysctrlPmu0 := f (by decide) h.aoSysctrlPmu0, aoSysctrlPmu1 := f (by decide) h.aoSysctrlPmu1
  , duartDiv := f (by decide) h.duartDiv, duartCtrl := f (by decide) h.duartCtrl
  , sram0Wait := f (by decide) h.sram0Wait, ramSecParity := f (by decide) h.ramSecParity
  , sensorcCtrl := f (by decide) h.sensorcCtrl, sensorcMask := f (by decide) h.sensorcMask
  , meshKey0 := f (by decide) h.meshKey0, meshKey1 := f (by decide) h.meshKey1
  , combohashAr := f (by decide) h.combohashAr }
private theorem M0LogBackedByPins.le_bounds {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo hi : Nat} {log : List (MmioEvent 32)}
    (h : M0LogBackedByPins inps outs lo hi log) : lo ≤ hi := by
  induction log generalizing lo hi with
  | nil => exact h
  | cons ev rest ih =>
    cases ev with
    | write _ _ _ =>
      dsimp only [M0LogBackedByPins] at h; split at h
      · rcases h with ⟨_, _, _, _, _, _, hLM, hMA, _, hBH, _, hWr, _⟩; have := hWr.1; omega
      · exact ih h
    | read _ _ _ =>
      dsimp only [M0LogBackedByPins] at h; split at h
      · rcases h with ⟨_, _, _, _, hLM, hMA, hRH, _, hRd, _⟩; have := hRd.1; omega
      · exact ih h
public theorem M0LogBackedByPins.mono {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo lo' hi hi' : Nat} {log : List (MmioEvent 32)}
    (hLo : lo' ≤ lo) (hHi : hi ≤ hi') (h : M0LogBackedByPins inps outs lo hi log) :
    M0LogBackedByPins inps outs lo' hi' log := by
  induction log generalizing lo lo' hi hi' with
  | nil => exact Nat.le_trans hLo (Nat.le_trans h hHi)
  | cons ev rest ih =>
    cases ev with
    | write addr _ _ =>
      dsimp only [M0LogBackedByPins] at h ⊢
      by_cases hc : inM0AddrBool addr = true
      · simp only [hc, ↓reduceIte] at h ⊢
        rcases h with ⟨mid, tAw, tW, tB, bD, st, hLM, hMAw, hMW, hBH, hMt, hWr, hR⟩
        exact ⟨mid, tAw, tW, tB, bD, st, Nat.le_trans hLo hLM, hMAw, hMW,
          Nat.lt_of_lt_of_le hBH hHi, hMt, hWr, ih hLo (Nat.le_refl mid) hR⟩
      · simp only [hc] at h ⊢; exact ih hLo hHi h
    | read addr _ _ =>
      dsimp only [M0LogBackedByPins] at h ⊢
      by_cases hc : inM0AddrBool addr = true
      · simp only [hc, ↓reduceIte] at h ⊢
        rcases h with ⟨mid, tAr, tR, r32, hLM, hMAr, hRH, hMt, hRd, hR⟩
        exact ⟨mid, tAr, tR, r32, Nat.le_trans hLo hLM, hMAr,
          Nat.lt_of_lt_of_le hRH hHi, hMt, hRd, ih hLo (Nat.le_refl mid) hR⟩
      · simp only [hc] at h ⊢; exact ih hLo hHi h
public theorem m0LogBackedByPins_of_refines {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo hi : Nat} {krLog busLog : List (MmioEvent 32)}
    (hRef : M0LogRefines krLog busLog)
    (hBack : M0LogBackedByPins inps outs lo hi busLog) :
    M0LogBackedByPins inps outs lo hi krLog := by
  induction hRef generalizing lo hi with
  | nil => exact hBack
  | @cons krEv busEv krRest busRest hEv _ ih =>
    cases krEv with
    | write a d w =>
      have hEq := M0EventRefines.write_left_iff.mp hEv; subst hEq
      dsimp only [M0LogBackedByPins] at hBack ⊢
      by_cases hc : inM0AddrBool a = true
      · simp only [hc, ↓reduceIte] at hBack ⊢
        rcases hBack with ⟨mid, tAw, tW, tB, bD, st, hLM, hMAw, hMW, hBH, hMt, hWr, hR⟩
        exact ⟨mid, tAw, tW, tB, bD, st, hLM, hMAw, hMW, hBH, hMt, hWr, ih hR⟩
      · simp only [hc] at hBack ⊢; exact ih hBack
    | read a v bits =>
      cases busEv with
      | write _ _ _ => exact False.elim hEv
      | read a' rd32 bits' =>
        have hA : a = a' := hEv.1
        have hB : bits' = 32 := hEv.2.1
        subst hA; subst hB
        dsimp only [M0LogBackedByPins] at hBack ⊢
        by_cases hc : inM0AddrBool a = true
        · simp only [hc, ↓reduceIte] at hBack ⊢
          rcases hBack with ⟨mid, tAr, tR, r32, hLM, hMAr, hRH, hMt, hRd, hR⟩
          have hEq := m0ReadPinMatches_w32 hMt
          exact ⟨mid, tAr, tR, r32, hLM, hMAr, hRH, Or.inr (by rwa [← hEq]), hRd, ih hR⟩
        · simp only [hc] at hBack ⊢; exact ih hBack
public theorem M0LogBackedByPins.split_append {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo hi : Nat} {pfx sfx : List (MmioEvent 32)}
    (h : M0LogBackedByPins inps outs lo hi (pfx ++ sfx)) :
    ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧
      M0LogBackedByPins inps outs lo mid sfx ∧ M0LogBackedByPins inps outs mid hi pfx := by
  induction pfx generalizing hi with
  | nil => exact ⟨hi, h.le_bounds, Nat.le_refl hi, h, Nat.le_refl hi⟩
  | cons ev pfx' ih =>
    simp only [List.cons_append] at h
    cases ev with
    | write addr _ _ =>
      dsimp only [M0LogBackedByPins] at h
      by_cases hc : inM0AddrBool addr = true
      · simp only [hc, ↓reduceIte] at h
        rcases h with ⟨mid1, tAw, tW, tB, bD, st, _, hM1Aw, hM1W, hBHi, hMt, hWr, hRest⟩
        obtain ⟨mid2, hLM2, hM21, hSfx, hPfx'⟩ := ih hRest
        refine ⟨mid2, hLM2, Nat.le_trans hM21 (by have := hWr.1; omega), hSfx, ?_⟩
        dsimp only [M0LogBackedByPins]; simp only [hc, ↓reduceIte]
        exact ⟨mid1, tAw, tW, tB, bD, st, hM21, hM1Aw, hM1W, hBHi, hMt, hWr, hPfx'⟩
      · simp only [hc] at h; obtain ⟨mid2, hLM2, hM2H, hSfx, hPfx'⟩ := ih h
        refine ⟨mid2, hLM2, hM2H, hSfx, ?_⟩
        dsimp only [M0LogBackedByPins]; simp only [hc]; exact hPfx'
    | read addr _ _ =>
      dsimp only [M0LogBackedByPins] at h
      by_cases hc : inM0AddrBool addr = true
      · simp only [hc, ↓reduceIte] at h
        rcases h with ⟨mid1, tAr, tR, r32, _, hM1Ar, hRHi, hMt, hRd, hRest⟩
        obtain ⟨mid2, hLM2, hM21, hSfx, hPfx'⟩ := ih hRest
        refine ⟨mid2, hLM2, Nat.le_trans hM21 (by have := hRd.1; omega), hSfx, ?_⟩
        dsimp only [M0LogBackedByPins]; simp only [hc, ↓reduceIte]
        exact ⟨mid1, tAr, tR, r32, hM21, hM1Ar, hRHi, hMt, hRd, hPfx'⟩
      · simp only [hc] at h; obtain ⟨mid2, hLM2, hM2H, hSfx, hPfx'⟩ := ih h
        refine ⟨mid2, hLM2, hM2H, hSfx, ?_⟩
        dsimp only [M0LogBackedByPins]; simp only [hc]; exact hPfx'
private theorem cond32_of_inM0 {addr : BitVec 32} (hM0 : InM0Addr addr) :
    ((32 == 32) && inM0AddrBool addr) = true := by simp [(inM0AddrBool_eq_true_iff addr).mpr hM0]
private theorem hasPinWrite_of_m0Log {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {k : Nat} {log : List (MmioEvent 32)} {addr data : BitVec 32}
    (hBack : M0LogBackedByPins inps outs 0 k log)
    (hMem : Boot0.HasMmioEvent log (.write addr data 32)) (hM0 : InM0Addr addr) :
    HasPinWrite inps outs k addr data := by
  obtain ⟨pfx, sfx, hEq⟩ := List.append_of_mem hMem; subst hEq
  obtain ⟨mid, _, hMidK, hSfx, _⟩ := hBack.split_append
  dsimp only [M0LogBackedByPins] at hSfx
  simp only [(inM0AddrBool_eq_true_iff addr).mpr hM0, ↓reduceIte] at hSfx
  rcases hSfx with ⟨_, tAw, tW, tB, bD, st, _, _, _, hBM, hMt, hWr, _⟩
  obtain ⟨rfl, rfl, _⟩ := m0WritePinMatches_w32 hMt
  exact ⟨tAw, tW, tB, Nat.lt_of_le_of_lt hWr.1 (Nat.lt_of_lt_of_le hBM hMidK),
    Nat.lt_of_le_of_lt hWr.2.1 (Nat.lt_of_lt_of_le hBM hMidK), Nat.lt_of_lt_of_le hBM hMidK, hWr⟩
private theorem hasPinReadWhere_of_m0Log {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {k : Nat} {log : List (MmioEvent 32)} {addr val : BitVec 32}
    {pred : BitVec 32 → Prop} (hBack : M0LogBackedByPins inps outs 0 k log)
    (hMem : Boot0.HasMmioEvent log (.read addr val 32)) (hM0 : InM0Addr addr) (hPred : pred val) :
    HasPinReadWhere inps outs k addr pred := by
  obtain ⟨pfx, sfx, hEq⟩ := List.append_of_mem hMem; subst hEq
  obtain ⟨mid, _, hMidK, hSfx, _⟩ := hBack.split_append
  dsimp only [M0LogBackedByPins] at hSfx
  simp only [(inM0AddrBool_eq_true_iff addr).mpr hM0, ↓reduceIte] at hSfx
  rcases hSfx with ⟨_, tAr, tR, r32, _, _, hRM, hMt, hRd, _⟩
  have hEq := m0ReadPinMatches_w32 hMt; subst hEq
  exact ⟨tAr, tR, val, Nat.lt_of_le_of_lt hRd.1 (Nat.lt_of_lt_of_le hRM hMidK),
    Nat.lt_of_lt_of_le hRM hMidK, hRd, hPred⟩
private theorem hasOrderedPinWritesFrom_of_m0Log {inps : Nat → Baochip1xSiliconWrapIn.interp}
    {outs : Nat → BitVec 2319} {lo hi : Nat} {log : List (MmioEvent 32)}
    {ws : List (BitVec 32 × BitVec 32)} (hBack : M0LogBackedByPins inps outs lo hi log)
    (hM0 : ∀ p ∈ ws, InM0Addr p.1) (hOrd : Boot0.HasOrderedMmio log (writesToMmioEvents ws)) :
    HasOrderedPinWritesFrom inps outs lo hi ws := by
  induction ws generalizing lo log with
  | nil => trivial
  | cons hd tl ih =>
    cases tl with
    | nil =>
      dsimp only [writesToMmioEvents, List.map, Boot0.HasOrderedMmio] at hOrd
      obtain ⟨pfx, sfx, hEq⟩ := List.append_of_mem hOrd; subst hEq
      obtain ⟨mid, _, hMidH, hSfx, _⟩ := hBack.split_append
      dsimp only [M0LogBackedByPins] at hSfx
      simp only [(inM0AddrBool_eq_true_iff hd.1).mpr (hM0 hd (by simp)), ↓reduceIte] at hSfx
      rcases hSfx with ⟨m0, tAw, tW, tB, bD, st, hLoM0, hM0Aw, hM0W, hBM, hMt, hWr, _⟩
      obtain ⟨rfl, rfl, _⟩ := m0WritePinMatches_w32 hMt
      exact ⟨tAw, tW, tB, Nat.le_trans hLoM0 hM0Aw, Nat.le_trans hLoM0 hM0W,
        Nat.lt_of_lt_of_le hBM hMidH, hWr, trivial⟩
    | cons hd2 tl2 =>
      dsimp only [writesToMmioEvents, List.map, Boot0.HasOrderedMmio] at hOrd
      rcases hOrd with ⟨pfx, sfx, hEq, hRest⟩; subst hEq
      obtain ⟨mid, _, hMidH, hSfx, hPfx⟩ := hBack.split_append
      dsimp only [M0LogBackedByPins] at hSfx
      simp only [(inM0AddrBool_eq_true_iff hd.1).mpr (hM0 hd (by simp)), ↓reduceIte] at hSfx
      rcases hSfx with ⟨m0, tAw, tW, tB, bD, st, hLoM0, hM0Aw, hM0W, hBM, hMt, hWr, _⟩
      obtain ⟨rfl, rfl, _⟩ := m0WritePinMatches_w32 hMt
      exact ⟨tAw, tW, tB, Nat.le_trans hLoM0 hM0Aw, Nat.le_trans hLoM0 hM0W,
        Nat.lt_of_lt_of_le hBM hMidH, hWr,
        ih (hPfx.mono (Nat.succ_le_of_lt hBM) (Nat.le_refl hi))
          (fun p hp => hM0 p (List.mem_cons_of_mem hd hp)) hRest⟩
private theorem extPeriphs_pAxiRsp_resp (e : ExtSocPeriphsState) :
    qget((e.pAxiRsp) .b.resp) = 0#2 ∧ qget((e.pAxiRsp) .r.resp) = 0#2 := ⟨rfl, rfl⟩
/-- Direct M0 32-bit write round-trip → pin handshake, log extension, & `ExtPeriphsDrained`. -/
public theorem m0_write_roundtrip_to_pins_and_log
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (p1 p2 : AxiMasterWrIn.qtype.interp) (t : Nat) (regs0 : BitVec 32 → BitVec 32)
    (hCb : CrossbarWrM2IdleInv wr0) (hAd : AdapterWrIdleInv ad0) (hExt : ExtPeriphsDrained ext0)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8) (hM0 : InM0Addr qget(sAw.addr))
    (hAl : qget(sAw.addr) &&& 3#32 = 0#32)
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hStrb : qget(sW.payload.strb) = 0xF#4) (hP1 : qget(p1.bvalid) = 0#1)
    (hP2 : qget(p2.bvalid) = 0#1) (hBack0 : M0LogBackedByPins inps outs 0 t ext0.m0Log)
    (hRegs0 : ext0.regs = applyM0LogWrites regs0 ext0.m0Log) :
    let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
    let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
    let c0 := stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0)
    let c1 := stepM0WrSys p1 p2 sAw sW c0.1; let c2 := stepM0WrSys p1 p2 sAw sW c1.1
    let c3 := stepM0WrSys p1 p2 sAw sW c2.1; let c4 := stepM0WrSys p1 p2 sAwI sWI c3.1
    let c5 := stepM0WrSys p1 p2 sAwI sWI c4.1; let c6 := stepM0WrSys p1 p2 sAwI sWI c5.1
    let c7 := stepM0WrSys p1 p2 sAwI sWI c6.1; let c8 := stepM0WrSys p1 p2 sAwI sWI c7.1
    (siliconOutPAxiAw (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAw) ∧
     qget((inps (t + 4)) .func.pAxiRsp.awready) = qget((c3.1.2.2.pAxiRsp) .awready) ∧
     siliconOutPAxiW (outs (t + 5)) = qget(c4.1.2.1 .mW) ∧
     qget((inps (t + 5)) .func.pAxiRsp.wready) = qget((c4.1.2.2.pAxiRsp) .wready) ∧
     siliconOutPAxiBready (outs (t + 6)) = qget(c5.1.2.1 .mBready) ∧
     qget((inps (t + 6)) .func.pAxiRsp.b) = qget((c5.1.2.2.pAxiRsp) .b)) →
    pAxiWriteHandshakeAt inps outs (t + 4) (t + 5) (t + 6)
      qget(sAw.addr) qget(sW.payload.data) 0xF#4 0#2 ∧
    M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧
    c8.1.2.2.regs = applyM0LogWrites regs0 c8.1.2.2.m0Log ∧ ExtPeriphsDrained c8.1.2.2 := by
  have hRt := qAxiCrossbar_m0_axilite_write_roundtrip wr0 ad0 ext0 sAw sW p1 p2
    hCb hAd hExt hAwV hLen hM0 hWV hWL hP1 hP2
  dsimp only at hRt ⊢
  let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  generalize stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0) = k0 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k0.1 = k1 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k1.1 = k2 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k2.1 = k3 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k3.1 = k4 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k4.1 = k5 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k5.1 = k6 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k6.1 = k7 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k7.1 = k8 at hRt ⊢
  rintro ⟨hP1', hP2', hP3', hP4', hP5', hP6'⟩
  obtain ⟨_, _, hAwV3, hAwA3, hAwR3, hWV4, hWD4, hWS4, hWR4, hBr5, hBV5,
    _, _, _, hRegs8, hAwP8, hWP8, hBV8, hRV8, hLog8, _, _, _⟩ := hRt
  have hWrHs : pAxiWriteHandshakeAt inps outs (t + 4) (t + 5) (t + 6)
      qget(sAw.addr) qget(sW.payload.data) 0xF#4 0#2 := by
    unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
    rw [hP1', hP2', hP3', hP4', hP5']
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt] at hAwV3 hAwA3 hWV4 hWD4 hWS4
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨by omega, by omega, ⟨hAwV3, hAwR3, hAwA3⟩, ⟨hWV4, hWR4, hWD4, hWS4.trans hStrb⟩,
      ⟨hBr5, (congrArg (fun b : AxiLiteB.qtype.interp => b.2.1) hP6').trans hBV5,
       (congrArg (fun b : AxiLiteB.qtype.interp => b.1) hP6').trans
         (extPeriphs_pAxiRsp_resp k5.1.2.2).1⟩⟩
  refine ⟨hWrHs, ?_, ?_, hAwP8, hWP8, hBV8, hRV8⟩
  · rw [hLog8, hStrb, m0WriteEvent_full]
    dsimp only [M0LogBackedByPins]
    simp only [(inM0AddrBool_eq_true_iff qget(sAw.addr)).mpr hM0, ↓reduceIte]
    exact ⟨t, t + 4, t + 5, t + 6, qget(sW.payload.data), 0xF#4, Nat.zero_le t, by omega,
      by omega, by omega, ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hAl⟩))))), rfl⟩,
      hWrHs, hBack0⟩
  · rw [hRegs8, hLog8, hStrb, m0WriteEvent_full, hRegs0]
    dsimp only [applyM0LogWrites]; simp only [cond32_of_inM0 hM0, ↓reduceIte]; funext a
    by_cases ha : (a == wordAlign32 qget(sAw.addr)) = true
    · simp only [ha, ↓reduceIte, applyStrb32_full]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
/-- Direct M0 write round-trip for ANY valid RISC-V lane (`8`-bit `SB`, `16`-bit `SH`, `32`-bit
`SW`) → physical pin handshake, `M0LogBackedByPins` extension, and `ExtPeriphsDrained`. -/
private theorem m0_anyWidth_write_roundtrip_to_pins_and_log
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (p1 p2 : AxiMasterWrIn.qtype.interp) (t : Nat)
    (hCb : CrossbarWrM2IdleInv wr0) (hAd : AdapterWrIdleInv ad0) (hExt : ExtPeriphsDrained ext0)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8) (hM0 : InM0Addr qget(sAw.addr))
    (hLane : ValidRiscvWriteLane qget(sAw.addr) qget(sW.payload.strb))
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hP1 : qget(p1.bvalid) = 0#1) (hP2 : qget(p2.bvalid) = 0#1)
    (hBack0 : M0LogBackedByPins inps outs 0 t ext0.m0Log) :
    let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
    let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
    let c0 := stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0)
    let c1 := stepM0WrSys p1 p2 sAw sW c0.1; let c2 := stepM0WrSys p1 p2 sAw sW c1.1
    let c3 := stepM0WrSys p1 p2 sAw sW c2.1; let c4 := stepM0WrSys p1 p2 sAwI sWI c3.1
    let c5 := stepM0WrSys p1 p2 sAwI sWI c4.1; let c6 := stepM0WrSys p1 p2 sAwI sWI c5.1
    let c7 := stepM0WrSys p1 p2 sAwI sWI c6.1; let c8 := stepM0WrSys p1 p2 sAwI sWI c7.1
    (siliconOutPAxiAw (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAw) ∧
     qget((inps (t + 4)) .func.pAxiRsp.awready) = qget((c3.1.2.2.pAxiRsp) .awready) ∧
     siliconOutPAxiW (outs (t + 5)) = qget(c4.1.2.1 .mW) ∧
     qget((inps (t + 5)) .func.pAxiRsp.wready) = qget((c4.1.2.2.pAxiRsp) .wready) ∧
     siliconOutPAxiBready (outs (t + 6)) = qget(c5.1.2.1 .mBready) ∧
     qget((inps (t + 6)) .func.pAxiRsp.b) = qget((c5.1.2.2.pAxiRsp) .b)) →
    pAxiWriteHandshakeAt inps outs (t + 4) (t + 5) (t + 6)
      qget(sAw.addr) qget(sW.payload.data) qget(sW.payload.strb) 0#2 ∧
    M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧ ExtPeriphsDrained c8.1.2.2 := by
  have hRt := qAxiCrossbar_m0_axilite_write_roundtrip wr0 ad0 ext0 sAw sW p1 p2
    hCb hAd hExt hAwV hLen hM0 hWV hWL hP1 hP2
  dsimp only at hRt ⊢
  let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  generalize stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0) = k0 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k0.1 = k1 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k1.1 = k2 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAw sW k2.1 = k3 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k3.1 = k4 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k4.1 = k5 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k5.1 = k6 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k6.1 = k7 at hRt ⊢
  generalize stepM0WrSys p1 p2 sAwI sWI k7.1 = k8 at hRt ⊢
  rintro ⟨hP1', hP2', hP3', hP4', hP5', hP6'⟩
  obtain ⟨_, _, hAwV3, hAwA3, hAwR3, hWV4, hWD4, hWS4, hWR4, hBr5, hBV5,
    _, _, _, _, hAwP8, hWP8, hBV8, hRV8, hLog8, _, _, _⟩ := hRt
  have hWrHs : pAxiWriteHandshakeAt inps outs (t + 4) (t + 5) (t + 6)
      qget(sAw.addr) qget(sW.payload.data) qget(sW.payload.strb) 0#2 := by
    unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
    rw [hP1', hP2', hP3', hP4', hP5']
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt] at hAwV3 hAwA3 hWV4 hWD4 hWS4
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨by omega, by omega, ⟨hAwV3, hAwR3, hAwA3⟩, ⟨hWV4, hWR4, hWD4, hWS4⟩,
      ⟨hBr5, (congrArg (fun b : AxiLiteB.qtype.interp => b.2.1) hP6').trans hBV5,
       (congrArg (fun b : AxiLiteB.qtype.interp => b.1) hP6').trans
         (extPeriphs_pAxiRsp_resp k5.1.2.2).1⟩⟩
  refine ⟨hWrHs, ?_, hAwP8, hWP8, hBV8, hRV8⟩
  obtain ⟨v, w, hEv⟩ := m0WriteEvent_is_write qget(sAw.addr) qget(sW.payload.data)
    qget(sW.payload.strb)
  rw [hLog8, hEv]; dsimp only [M0LogBackedByPins]
  simp only [(inM0AddrBool_eq_true_iff qget(sAw.addr)).mpr hM0, ↓reduceIte]
  exact ⟨t, t + 4, t + 5, t + 6, qget(sW.payload.data), qget(sW.payload.strb),
    Nat.zero_le t, by omega, by omega, by omega, ⟨hLane, hEv⟩, hWrHs, hBack0⟩
/-- Direct M0 read round-trip → pin handshake, log extension, & `rValid = 0#1` (`<= std3`). -/
private theorem m0_read_roundtrip_to_pins_and_log
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAr : AxiSlaveAddrChan.qtype.interp)
    (p1 p2 : AxiMasterRdIn.qtype.interp) (t : Nat) (hCb : CrossbarRdM2IdleInv rd0)
    (hAd : AdapterRdIdleInv ad0) (hExt : ExtPeriphsDrained ext0) (hVal : qget(sAr.valid) = 1#1)
    (hLen : qget(sAr.len) = 0#8) (hM0 : InM0Addr qget(sAr.addr)) (hP1 : qget(p1.rvalid) = 0#1)
    (hP2 : qget(p2.rvalid) = 0#1) (hBack0 : M0LogBackedByPins inps outs 0 t ext0.m0Log) :
    let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
    let c0 := stepM0RdSys p1 p2 sAr (rd0, ad0, ext0)
    let c1 := stepM0RdSys p1 p2 sAr c0.1; let c2 := stepM0RdSys p1 p2 sAr c1.1
    let c3 := stepM0RdSys p1 p2 sAr c2.1; let c4 := stepM0RdSys p1 p2 sI  c3.1
    let c5 := stepM0RdSys p1 p2 sI  c4.1; let c6 := stepM0RdSys p1 p2 sI  c5.1
    let c7 := stepM0RdSys p1 p2 sI  c6.1; let c8 := stepM0RdSys p1 p2 sI  c7.1
    let rv := ext0.readResp ext0.regs qget(sAr.addr)
    (siliconOutPAxiAr (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAr) ∧
     qget((inps (t + 4)) .func.pAxiRsp.arready) = qget((c3.1.2.2.pAxiRsp) .arready) ∧
     siliconOutPAxiRready (outs (t + 6)) = qget(c5.1.2.1 .mRready) ∧
     qget((inps (t + 6)) .func.pAxiRsp.r) = qget((c5.1.2.2.pAxiRsp) .r)) →
    pAxiReadHandshakeAt inps outs (t + 4) (t + 6) qget(sAr.addr) rv 0#2 ∧
    M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧ c8.1.2.2.rValid = 0#1 := by
  have hRt := qAxiCrossbar_m0_axilite_read_roundtrip rd0 ad0 ext0 sAr p1 p2
    hCb hAd hExt hVal hLen hM0 hP1 hP2
  dsimp only at hRt ⊢
  let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
  generalize stepM0RdSys p1 p2 sAr (rd0, ad0, ext0) = k0 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k0.1 = k1 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k1.1 = k2 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k2.1 = k3 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI k3.1 = k4 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI k4.1 = k5 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI k5.1 = k6 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI k6.1 = k7 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI k7.1 = k8 at hRt ⊢
  rintro ⟨hP1', hP2', hP3', hP4'⟩
  obtain ⟨_, hArV3, hArA3, hArR3, hRr5, hRV5, hRD5, _, _, _, _, _, _, hRV8, hLog8, _, _, _⟩ := hRt
  have hRdHs : pAxiReadHandshakeAt inps outs (t + 4) (t + 6) qget(sAr.addr)
      (ext0.readResp ext0.regs qget(sAr.addr)) 0#2 := by
    unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt
    rw [hP1', hP2', hP3']
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt] at hArV3 hArA3 ⊢
    exact ⟨by omega, ⟨hArV3, hArR3, hArA3⟩,
      ⟨hRr5, (congrArg (fun r : AxiLiteR.qtype.interp => r.2.2.1) hP4').trans hRV5,
       (congrArg (fun r : AxiLiteR.qtype.interp => r.1) hP4').trans hRD5,
       (congrArg (fun r : AxiLiteR.qtype.interp => r.2.1) hP4').trans
         (extPeriphs_pAxiRsp_resp k5.1.2.2).2⟩⟩
  refine ⟨hRdHs, ?_, hRV8⟩
  rw [hLog8]; dsimp only [M0LogBackedByPins]
  simp only [(inM0AddrBool_eq_true_iff qget(sAr.addr)).mpr hM0, ↓reduceIte]
  exact ⟨t, t + 4, t + 6, ext0.readResp ext0.regs qget(sAr.addr),
    Nat.zero_le t, by omega, by omega, Or.inl ⟨rfl, rfl⟩, hRdHs, hBack0⟩
private theorem applyM0LogWrites_of_latest (regs0 : BitVec 32 → BitVec 32)
    {log : List (MmioEvent 32)} {addr val : BitVec 32}
    (hM0 : InM0Addr addr) (hLat : LatestM0Write log addr val) :
    applyM0LogWrites regs0 log (wordAlign32 addr) = val := by
  rcases hLat with ⟨pfx, sfx, rfl, hNoClob⟩
  induction pfx with
  | nil =>
    dsimp only [List.nil_append, applyM0LogWrites]; simp [(inM0AddrBool_eq_true_iff addr).mpr hM0]
  | cons ev tl ih =>
    simp only [List.cons_append]
    have hTail := ih (fun a d w hm => hNoClob a d w (List.mem_cons_of_mem ev hm))
    cases ev with
    | read _ _ _ => exact hTail
    | write a d w =>
      dsimp only [applyM0LogWrites]
      by_cases hc : (w == 32 && inM0AddrBool a) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hM0B⟩
        by_cases hEq : (wordAlign32 addr == wordAlign32 a) = true
        · simp only [hEq, ↓reduceIte]
          exact (hNoClob a d 32 (List.mem_cons_self ..) ((inM0AddrBool_eq_true_iff a).mp hM0B)
            (beq_iff_eq.mp hEq).symm).2
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hTail
      · simp only [hc]; exact hTail
private theorem mem_of_hasOrderedMmio {log evs : List (MmioEvent 32)} {e : MmioEvent 32}
    (hOrd : Boot0.HasOrderedMmio log evs) (hIn : e ∈ evs) : e ∈ log := by
  induction evs generalizing log with
  | nil => cases hIn
  | cons hd tl ih =>
    cases tl with
    | nil => rcases List.mem_singleton.mp hIn with rfl; exact hOrd
    | cons hd2 tl2 =>
      rcases hOrd with ⟨pfx, sfx, hEq, hTail⟩
      rcases List.mem_cons.mp hIn with rfl | hTl
      · rw [hEq]; exact List.mem_append_right pfx (List.mem_cons_self ..)
      · rw [hEq]; exact List.mem_append_left _ (ih hTail hTl)
/-- **Headline Alignment Theorem 1 (`extHwInitOnPins_of_earlyInitComplete`, `<= std3`).** -/
public theorem extHwInitOnPins_of_earlyInitComplete
    {csrs : Kraken.RISCV.CsrFile 32} {log : List (MmioEvent 32)}
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs : Nat → BitVec 2319} {k : Nat}
    (hEarly : Boot0.EarlyInitComplete csrs log) (hExtLog : EarlyInitM0LogExt log)
    (hBack : M0LogBackedByPins inps outs 0 k log) :
    ExtHwInitOnPins boot0SceramWord inps outs k := by
  have hAll : ∀ l : List (BitVec 32 × BitVec 32),
      l.all (fun p => inM0AddrBool p.1) = true → ∀ p ∈ l, InM0Addr p.1 := fun l h p hp =>
    (inM0AddrBool_eq_true_iff p.1).mp (List.all_eq_true.mp h p hp)
  obtain ⟨vPll, hPllBit, hPllMem⟩ := hEarly.clock350Mhz.2
  obtain ⟨vHash, hHashBit, hHashMem⟩ := hEarly.hashEngine.2.2
  exact
    { rrcSecMode := hasPinWrite_of_m0Log hBack hEarly.rrcSecMode
        (by unfold InM0Addr M0_RRC_BASE; decide)
    , clock350Writes := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide))
        hEarly.clock350Mhz.1
    , pllLockRead := hasPinReadWhere_of_m0Log hBack hPllMem
        (by unfold InM0Addr M0_SYSCTRL_BASE; decide) hPllBit
    , duartInit := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide)) hExtLog.duartInit
    , sramTrim := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide)) hExtLog.sramTrimOrd
    , sensorcInit := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide))
        hEarly.irqAndSensor.2.2.2.2.1
    , meshInit := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide))
        hEarly.irqAndSensor.2.2.2.2.2
    , sceramTables := fun i => hasPinWrite_of_m0Log hBack
        (boot0SceramWord_of_hashEngineInit hEarly.hashEngine i) (boot0SceramWord_inM0 i)
    , combohashInit := hasOrderedPinWritesFrom_of_m0Log hBack (hAll _ (by decide))
        hEarly.hashEngine.2.1
    , combohashDoneRd := hasPinReadWhere_of_m0Log hBack hHashMem
        (by unfold InM0Addr M0_COMBOHASH_BASE; decide) hHashBit }
/-- **Headline Alignment Theorem 2 (`extHwInit_and_periphs_of_earlyInit`, `<= std3`):**
Derives `ExtHwInitOnPins` and `ExtSocPeriphsInitialized` (17 un-overwritten registers in `ext.regs`
+ 3 KAT/UART-overwritten regions `udmaCtrl`, `428` `sceramTables`, `combohashFunc` in `ext.m0Log`)
directly from `Boot0.EarlyInitComplete` + `EarlyInitM0LogExt` + `M0NoClobberAfterInit`! -/
public theorem extHwInit_and_periphs_of_earlyInit
    {csrs : Kraken.RISCV.CsrFile 32} {log : List (MmioEvent 32)}
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs : Nat → BitVec 2319} {k : Nat}
    {ext : ExtSocPeriphsState}
    (hEarly : Boot0.EarlyInitComplete csrs log) (hExtLog : EarlyInitM0LogExt log)
    (hBack : M0LogBackedByPins inps outs 0 k log)
    (hRegAt : ∀ a v, InM0Addr a → LatestM0Write log a v → ext.regs (wordAlign32 a) = v)
    (hLogMem : ∀ a v, InM0Addr a → MmioEvent.write a v 32 ∈ log →
      MmioEvent.write a v 32 ∈ ext.m0Log)
    (hNoClob : M0NoClobberAfterInit log) :
    ExtHwInitOnPins boot0SceramWord inps outs k ∧ ExtSocPeriphsInitialized boot0SceramWord ext := by
  have hD : ∀ {a v}, (inM0AddrBool a && (wordAlign32 a == a)) = true →
      LatestM0Write log a v → ext.regs a = v := fun {a v} h hLat => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hEq := hRegAt a v ((inM0AddrBool_eq_true_iff a).mp h.1) hLat
    rwa [h.2] at hEq
  have hUdmaLog : MmioEvent.write M0_UDMA_CTRL_BASE 0#32 32 ∈ log :=
    mem_of_hasOrderedMmio hEarly.clock350Mhz.1
      (by simp [Boot0.HW_UDMA_CTRL_BASE, M0_UDMA_CTRL_BASE])
  have hChLog : MmioEvent.write (M0_COMBOHASH_BASE + 0x000#32) 0xff#32 32 ∈ log :=
    mem_of_hasOrderedMmio hEarly.hashEngine.2.1
      (by simp [Boot0.HW_COMBOHASH_BASE, M0_COMBOHASH_BASE])
  refine ⟨extHwInitOnPins_of_earlyInitComplete hEarly hExtLog hBack,
    { rrcSecMode := hD (by decide) hNoClob.rrcSecMode
    , sysctrlCguSel0 := hD (by decide) hNoClob.sysctrlCguSel0
    , sysctrlPllMn := hD (by decide) hNoClob.sysctrlPllMn
    , sysctrlPllF := hD (by decide) hNoClob.sysctrlPllF
    , sysctrlPllQ := hD (by decide) hNoClob.sysctrlPllQ
    , sysctrlPllCtl := hD (by decide) hNoClob.sysctrlPllCtl
    , aoSysctrlPmu0 := hD (by decide) hNoClob.aoSysctrlPmu0
    , aoSysctrlPmu1 := hD (by decide) hNoClob.aoSysctrlPmu1
    , udmaCtrl := hLogMem _ _ (by unfold InM0Addr M0_UDMA_CTRL_BASE; decide) hUdmaLog
    , duartDiv := hD (by decide) hNoClob.duartDiv
    , duartCtrl := hD (by decide) hNoClob.duartCtrl, sram0Wait := hD (by decide) hNoClob.sram0Wait
    , ramSecParity := hD (by decide) hNoClob.ramSecParity
    , sensorcCtrl := hD (by decide) hNoClob.sensorcCtrl
    , sensorcMask := hD (by decide) hNoClob.sensorcMask
    , meshKey0 := hD (by decide) hNoClob.meshKey0, meshKey1 := hD (by decide) hNoClob.meshKey1
    , sceramTables := fun i =>
        hLogMem _ _ (boot0SceramWord_inM0 i) (boot0SceramWord_of_hashEngineInit hEarly.hashEngine i)
    , combohashFunc := hLogMem _ _ (by unfold InM0Addr M0_COMBOHASH_BASE; decide) hChLog
    , combohashAr := hD (by decide) hNoClob.combohashAr }⟩

/-! ## 4. Standalone Bus-Model Pin-Replay & `SocStepView` Non-Vacuity (`<= std3`)
Note: `mkPinInpOfEvent`/`mkPinOutOfEvent` and `boot0EarlyInit_witness_bundle` construct a
**standalone synthetic `ExtSocPeriphsState` bus-model pin-replay witness** (NOT produced by
`qBaochip1xSiliconWrap.outAt`), proving simultaneous satisfiability of the `EarlyInitComplete`,
`EarlyInitM0LogExt`, `M0NoClobberAfterInit`, `M0LogBackedByPins`, `ExtHwInitOnPins`,
`ExtSocPeriphsInitialized`, and `ExtPeriphsDrained` interfaces. -/
private def mkOutPAxi (req : CramAxiSoc.AxiLiteReq.qtype.interp) : Baochip1xOut.interp :=
  qupd(Baochip1xOut.default with pAxiReq := req)
private def mkInPAxi (rsp : CramAxiSoc.AxiLiteRsp.qtype.interp) : Baochip1xSiliconWrapIn.interp :=
  qupd(Baochip1xSiliconWrapIn.default with func.pAxiRsp := rsp)
private def mkPinInpOfEvent : MmioEvent 32 → Baochip1xSiliconWrapIn.interp
  | .write _ _ _ => mkInPAxi (1#1, 1#1, (0#2, 1#1, ()), 0#1, (0#32, 0#2, 0#1, ()), ())
  | .read _ val _ => mkInPAxi (0#1, 0#1, (0#2, 0#1, ()), 1#1, (val, 0#2, 1#1, ()), ())
private def mkPinOutOfEvent : MmioEvent 32 → BitVec 2319
  | .write a d _ => projSiliconOut (mkOutPAxi ((a, 0#3, 1#1, ()), (d, 0xF#4, 1#1, ()), 1#1,
      (0#32, 0#3, 0#1, ()), 0#1, ()))
  | .read a _ _ => projSiliconOut (mkOutPAxi ((0#32, 0#3, 0#1, ()), (0#32, 0#4, 0#1, ()), 0#1,
      (a, 0#3, 1#1, ()), 1#1, ()))
private theorem pAxiReq_mkOut_fields (aw : AxiLiteAddr.qtype.interp) (w : AxiLiteW.qtype.interp)
    (bRdy : BitVec 1) (ar : AxiLiteAddr.qtype.interp) (rRdy : BitVec 1) :
    let _o := mkOutPAxi (aw, w, bRdy, ar, rRdy, ())
    qget(_o.pAxiReq.aw) = aw ∧ qget(_o.pAxiReq.w) = w ∧ qget(_o.pAxiReq.bready) = bRdy ∧
    qget(_o.pAxiReq.ar) = ar ∧ qget(_o.pAxiReq.rready) = rRdy := by
  dsimp only [mkOutPAxi]; generalize Baochip1xOut.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  dsimp only [QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem pAxiRsp_mkIn_fields (awR wR bV arR rV : BitVec 1) (bRp rRp : BitVec 2)
    (rD : BitVec 32) :
    let _i := mkInPAxi (awR, wR, (bRp, bV, ()), arR, (rD, rRp, rV, ()), ())
    qget(_i.func.pAxiRsp.awready) = awR ∧ qget(_i.func.pAxiRsp.wready) = wR ∧
    qget(_i.func.pAxiRsp.b.valid) = bV ∧ qget(_i.func.pAxiRsp.b.resp) = bRp ∧
    qget(_i.func.pAxiRsp.arready) = arR ∧ qget(_i.func.pAxiRsp.r.valid) = rV ∧
    qget(_i.func.pAxiRsp.r.data) = rD ∧ qget(_i.func.pAxiRsp.r.resp) = rRp := by
  dsimp only [mkInPAxi]; generalize Baochip1xSiliconWrapIn.default = d
  rcases d with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem m0LogBackedByPins_mkPinTrace (log : List (MmioEvent 32))
    (hW32 : ∀ e ∈ log, match e with
      | .write a _ w => inM0AddrBool a = true → w = 32 ∧ a &&& 3#32 = 0#32
      | .read a _ w => inM0AddrBool a = true → w = 32) :
    M0LogBackedByPins
      (fun t => (log.reverse[t]?).elim Baochip1xSiliconWrapIn.default mkPinInpOfEvent)
      (fun t => (log.reverse[t]?).elim 0#2319 mkPinOutOfEvent) 0 log.length log := by
  have hPin : ∀ (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319) (t : Nat),
      (∀ a d, inps t = mkPinInpOfEvent (.write a d 32) → outs t = mkPinOutOfEvent (.write a d 32) →
        pAxiWriteHandshakeAt inps outs t t t a d 0xF#4 0#2) ∧
      (∀ a v, inps t = mkPinInpOfEvent (.read a v 32) → outs t = mkPinOutOfEvent (.read a v 32) →
        pAxiReadHandshakeAt inps outs t t a v 0#2) := fun inps outs t => by
    refine ⟨fun a d hI hO => ?_, fun a v hI hO => ?_⟩
    · have hReq := pAxiReq_mkOut_fields (a, 0#3, 1#1, ()) (d, 0xF#4, 1#1, ()) 1#1
        (0#32, 0#3, 0#1, ()) 0#1
      have hRsp := pAxiRsp_mkIn_fields 1#1 1#1 1#1 0#1 0#1 0#2 0#2 0#32
      unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
      dsimp only; rw [hO, hI]; dsimp only [mkPinOutOfEvent, mkPinInpOfEvent]
      rw [siliconOutPAxiAw_projSiliconOut, siliconOutPAxiW_projSiliconOut,
          siliconOutPAxiBready_projSiliconOut, hReq.1, hReq.2.1, hReq.2.2.1]
      exact ⟨Nat.le_refl t, Nat.le_refl t, ⟨rfl, hRsp.1, rfl⟩, ⟨rfl, hRsp.2.1, rfl, rfl⟩,
        ⟨rfl, hRsp.2.2.1, hRsp.2.2.2.1⟩⟩
    · have hReq := pAxiReq_mkOut_fields (0#32, 0#3, 0#1, ()) (0#32, 0#4, 0#1, ()) 0#1
        (a, 0#3, 1#1, ()) 1#1
      have hRsp := pAxiRsp_mkIn_fields 0#1 0#1 0#1 1#1 1#1 0#2 0#2 v
      unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt
      dsimp only; rw [hO, hI]; dsimp only [mkPinOutOfEvent, mkPinInpOfEvent]
      rw [siliconOutPAxiAr_projSiliconOut, siliconOutPAxiRready_projSiliconOut,
          hReq.2.2.2.1, hReq.2.2.2.2]
      exact ⟨Nat.le_refl t, ⟨rfl, hRsp.2.2.2.2.1, rfl⟩,
        ⟨rfl, hRsp.2.2.2.2.2.1, hRsp.2.2.2.2.2.2.1, hRsp.2.2.2.2.2.2.2⟩⟩
  have hGen : ∀ (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
      (l : List (MmioEvent 32)),
      (∀ e ∈ l, match e with
        | .write a _ w => inM0AddrBool a = true → w = 32 ∧ a &&& 3#32 = 0#32
        | .read a _ w => inM0AddrBool a = true → w = 32) →
      (∀ t (ht : t < l.length),
        inps t = mkPinInpOfEvent (l.reverse[t]'(by rw [List.length_reverse]; exact ht)) ∧
        outs t = mkPinOutOfEvent (l.reverse[t]'(by rw [List.length_reverse]; exact ht))) →
      M0LogBackedByPins inps outs 0 l.length l := by
    intro inps outs l; induction l with
    | nil => intro _ _; exact Nat.le_refl 0
    | cons ev rest ih =>
      intro hAl hAt
      have hRest := ih (fun e he => hAl e (List.mem_cons_of_mem ev he)) fun t ht => by
        have hT := hAt t (Nat.lt_succ_of_lt ht)
        have hGet : (ev :: rest).reverse[t]'(by
            rw [List.length_reverse]; exact Nat.lt_succ_of_lt ht) =
            rest.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by rw [List.length_reverse]; exact ht)]
        rwa [hGet] at hT
      have hLast := hAt rest.length (Nat.lt_succ_self rest.length)
      have hLastEv : (ev :: rest).reverse[rest.length]'(by
          rw [List.length_reverse]; exact Nat.lt_succ_self rest.length) = ev := by
        simp [List.reverse_cons]
      rw [hLastEv] at hLast
      have hEvAl := hAl ev (List.mem_cons_self ..)
      cases ev with
      | write addr data w =>
        dsimp only [M0LogBackedByPins]
        by_cases hc : inM0AddrBool addr = true
        · simp only [hc, ↓reduceIte]
          obtain ⟨rfl, hA4⟩ := hEvAl hc
          exact ⟨rest.length, rest.length, rest.length, rest.length, data, 0xF#4, Nat.zero_le _,
            Nat.le_refl _, Nat.le_refl _, Nat.lt_succ_self _,
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hA4⟩))))), rfl⟩,
            (hPin inps outs rest.length).1 addr data hLast.1 hLast.2, hRest⟩
        · simp only [hc]; exact hRest.mono (Nat.le_refl 0) (Nat.le_succ _)
      | read addr val w =>
        dsimp only [M0LogBackedByPins]
        by_cases hc : inM0AddrBool addr = true
        · simp only [hc, ↓reduceIte]
          have hw : w = 32 := hEvAl hc; subst hw
          exact ⟨rest.length, rest.length, rest.length, val, Nat.zero_le _, Nat.le_refl _,
            Nat.lt_succ_self _, Or.inl ⟨rfl, rfl⟩,
            (hPin inps outs rest.length).2 addr val hLast.1 hLast.2, hRest⟩
        · simp only [hc]; exact hRest.mono (Nat.le_refl 0) (Nat.le_succ _)
  exact hGen _ _ log hW32 fun t ht => by
    have htR : t < log.reverse.length := by rw [List.length_reverse]; exact ht
    rw [List.getElem?_eq_getElem htR]; exact ⟨rfl, rfl⟩
private theorem hasOrderedMmio_of_sub {log pfx sfx es : List (MmioEvent 32)}
    (hEq : log = pfx ++ es.reverse ++ sfx) : Boot0.HasOrderedMmio log es := by
  have hRev : ∀ l : List (MmioEvent 32), Boot0.HasOrderedMmio l.reverse l := fun l => by
    induction l with
    | nil => trivial
    | cons x xs ih =>
      cases xs with
      | nil => simp [Boot0.HasOrderedMmio]
      | cons y ys => exact ⟨(y :: ys).reverse, [], by simp [List.reverse_cons], ih⟩
  have hL : ∀ p l e, Boot0.HasOrderedMmio l e → Boot0.HasOrderedMmio (p ++ l) e := fun p l e => by
    induction e generalizing l with
    | nil => intro _; trivial
    | cons x xs ih =>
      cases xs with
      | nil => intro h; exact List.mem_append_right p h
      | cons y ys =>
        rintro ⟨a, b, rfl, hr⟩; exact ⟨p ++ a, b, by simp [List.append_assoc], ih a hr⟩
  have hR : ∀ l s e, Boot0.HasOrderedMmio l e → Boot0.HasOrderedMmio (l ++ s) e := fun l s e h => by
    cases e with
    | nil => trivial
    | cons x xs =>
      cases xs with
      | nil => exact List.mem_append_left s h
      | cons y ys =>
        rcases h with ⟨a, b, rfl, hr⟩; exact ⟨a, b ++ s, by simp [List.append_assoc], hr⟩
  rw [hEq]; exact hR _ sfx es (hL pfx es.reverse es (hRev es))
private def wCoreU : List (MmioEvent 32) :=
  [ .write (M1_COREUSER_BASE + 0x10#32) 0#32 32
  , .write (M1_COREUSER_BASE + 0x08#32) boot0CoreUserMapLo 32
  , .write (M1_COREUSER_BASE + 0x0c#32) boot0CoreUserMapHi 32, .write M1_COREUSER_BASE 1#32 32 ]
private def wIrq13 : List (MmioEvent 32) :=
  [ .write (M1_IRQARRAY13_BASE + 0x004#32) 0xffff_ffff#32 32
  , .write (M1_IRQARRAY13_BASE + 0x008#32) 0xffff_ffff#32 32
  , .write (M1_IRQARRAY13_BASE + 0x010#32) 0xffff_ffff#32 32
  , .write (M1_IRQARRAY13_BASE + 0x014#32) 0xffff_ffff#32 32 ]
private def wTim0 : List (MmioEvent 32) :=
  [ .write (M1_TIMER0_BASE + 0x01c#32) 0#32 32, .write (M1_TIMER0_BASE + 0x018#32) 1#32 32
  , .write (M1_TIMER0_BASE + 0x008#32) 0#32 32, .write (M1_TIMER0_BASE + 0x000#32) 0#32 32
  , .write (M1_TIMER0_BASE + 0x004#32) BOOT0_TIMER0_RELOAD 32
  , .write (M1_TIMER0_BASE + 0x008#32) 1#32 32 ]
private def witnessM0Head : List (MmioEvent 32) :=
  [.read (M0_COMBOHASH_BASE + 0x00c#32) 1#32 32] ++
  (writesToMmioEvents combohashInitWrites).reverse ++ (writesToMmioEvents meshInitWrites).reverse ++
  (writesToMmioEvents sensorcInitWrites).reverse ++ (writesToMmioEvents sramTrimWrites).reverse ++
  (writesToMmioEvents duart350Writes).reverse ++ [.read (M0_SYSCTRL_BASE + 0x010#32) 1#32 32] ++
  (writesToMmioEvents sysctrlClock350Writes).reverse ++
  [.write M0_RRC_BASE BOOT0_RRC_SECURITY_MODE 32]
private def witnessM1Tail : List (MmioEvent 32) :=
  wCoreU.reverse ++ wIrq13.reverse ++ wTim0.reverse
private def witnessLog : List (MmioEvent 32) :=
  witnessM0Head ++ (writesToMmioEvents boot0SceramList).reverse ++ witnessM1Tail
private def witnessCsrs : Kraken.RISCV.CsrFile 32 :=
  { mstatus := 0x8#32, mie := 0x800#32, mtvec := BOOT0_MTVEC_ADDR, mim := BOOT0_IRQARRAY13_BIT }
private def latestEqDec (log : List (MmioEvent 32)) (addr val : BitVec 32) : Bool :=
  match log with
  | [] => false
  | .write a d w :: rest =>
      if (w == 32 && a == addr) = true then d == val else latestEqDec rest addr val
  | .read _ _ _ :: rest => latestEqDec rest addr val
private theorem wordAlign32_of_mod4 (a : BitVec 32) (h : a.toNat % 4 = 0) : wordAlign32 a = a := by
  apply BitVec.eq_of_toNat_eq; rw [wordAlign32_toNat]; omega
private theorem witness_head_latest (addr val : BitVec 32) (hAl : addr.toNat % 4 = 0)
    (hDec : latestEqDec witnessM0Head addr val = true) : LatestM0Write witnessLog addr val := by
  have hLogAl : witnessM0Head.all
      (fun ev => match ev with | .write a _ w => w == 32 && a.toNat % 4 == 0 | _ => true) = true :=
    by decide
  have hSub : ∀ l : List (MmioEvent 32),
      l.all (fun ev => match ev with | .write a _ w => w == 32 && a.toNat % 4 == 0 | _ => true) =
        true →
      latestEqDec l addr val = true → LatestM0Write l addr val := fun l => by
    induction l with
    | nil => intro _ h; cases h
    | cons ev rest ih =>
      intro hA h; simp only [List.all_cons, Bool.and_eq_true] at hA
      cases ev with
      | read a v w =>
        rcases ih hA.2 h with ⟨p, s, hEq, hNc⟩
        exact ⟨.read a v w :: p, s, by rw [hEq]; rfl, fun x y w' hm =>
          hNc x y w' (by rcases List.mem_cons.mp hm with hc | ht; cases hc; exact ht)⟩
      | write a d w =>
        dsimp only [latestEqDec] at h
        have hW32 : w = 32 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hA.1).1
        have hA4 : a.toNat % 4 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hA.1).2
        by_cases hHit : (w == 32 && a == addr) = true
        · simp only [hHit, ↓reduceIte] at h; simp only [Bool.and_eq_true, beq_iff_eq] at hHit h
          rcases hHit with ⟨rfl, rfl⟩; subst h
          exact ⟨[], rest, rfl, fun _ _ _ hm => by cases hm⟩
        · simp only [hHit] at h; rcases ih hA.2 h with ⟨p, s, hEq, hNc⟩
          refine ⟨.write a d w :: p, s, by rw [hEq]; rfl, fun x y w' hm hM0 hWa => ?_⟩
          rcases List.mem_cons.mp hm with hc | ht
          · injection hc with hax _ hwx; subst hax; subst hwx; subst hW32
            rw [wordAlign32_of_mod4 x hA4, wordAlign32_of_mod4 addr hAl] at hWa
            subst hWa; simp at hHit
          · exact hNc x y w' ht hM0 hWa
  rcases hSub witnessM0Head hLogAl hDec with ⟨p, s, hEq, hNc⟩
  exact ⟨p, s ++ (writesToMmioEvents boot0SceramList).reverse ++ witnessM1Tail,
    by unfold witnessLog; rw [hEq]; simp [List.append_assoc], hNc⟩
private theorem witness_earlyInit_and_ext :
    Boot0.EarlyInitComplete witnessCsrs witnessLog ∧
    EarlyInitM0LogExt witnessLog ∧ M0NoClobberAfterInit witnessLog := by
  have hHM : ∀ ev, ev ∈ witnessM0Head → ev ∈ witnessLog := fun _ h => by
    unfold witnessLog; simp only [List.append_assoc]; exact List.mem_append_left _ h
  have hTM : ∀ ev, ev ∈ witnessM1Tail → ev ∈ witnessLog := fun _ h => by
    unfold witnessLog; exact List.mem_append_right _ h
  let wCh := (writesToMmioEvents combohashInitWrites).reverse
  let wMe := (writesToMmioEvents meshInitWrites).reverse
  let wSe := (writesToMmioEvents sensorcInitWrites).reverse
  let wSr := (writesToMmioEvents sramTrimWrites).reverse
  let wDu := (writesToMmioEvents duart350Writes).reverse
  let wCl := (writesToMmioEvents sysctrlClock350Writes).reverse
  let wSc := (writesToMmioEvents boot0SceramList).reverse
  let eChD : MmioEvent 32 := .read (M0_COMBOHASH_BASE + 0x00c#32) 1#32 32
  let ePll : MmioEvent 32 := .read (M0_SYSCTRL_BASE + 0x010#32) 1#32 32
  let eRrc : MmioEvent 32 := .write M0_RRC_BASE BOOT0_RRC_SECURITY_MODE 32
  have hEarly : Boot0.EarlyInitComplete witnessCsrs witnessLog :=
    { rrcSecMode := hHM _ (by unfold witnessM0Head; simp [Boot0.HW_RRC_BASE, M0_RRC_BASE,
        Boot0.RRC_SECURITY_MODE, BOOT0_RRC_SECURITY_MODE])
    , coreUser :=
        let hU (ev : MmioEvent 32) (h : ev ∈ wCoreU) : ev ∈ witnessLog :=
          hTM _ (by unfold witnessM1Tail; simp [List.mem_reverse, h])
        ⟨hU _ (by unfold wCoreU; simp [Boot0.HW_COREUSER_BASE, M1_COREUSER_BASE]),
         ⟨boot0CoreUserMapLo, hU _ (by unfold wCoreU; simp [Boot0.HW_COREUSER_BASE,
            M1_COREUSER_BASE])⟩,
         ⟨boot0CoreUserMapHi, hU _ (by unfold wCoreU; simp [Boot0.HW_COREUSER_BASE,
            M1_COREUSER_BASE])⟩,
         ⟨1#32, by decide, hU _ (by unfold wCoreU; simp [Boot0.HW_COREUSER_BASE,
            M1_COREUSER_BASE])⟩⟩
    , clock350Mhz :=
        ⟨hasOrderedMmio_of_sub (pfx := [eChD] ++ wCh ++ wMe ++ wSe ++ wSr ++ wDu ++ [ePll])
           (sfx := [eRrc] ++ wSc ++ witnessM1Tail)
           (by unfold witnessLog witnessM0Head; simp only [eChD, wCh, wMe, wSe, wSr, wDu, ePll,
               eRrc, wSc, List.append_assoc]; rfl),
         ⟨1#32, by decide, hHM _ (by unfold witnessM0Head; simp [Boot0.HW_SYSCTRL_BASE,
            M0_SYSCTRL_BASE])⟩⟩
    , sramTrim :=
        ⟨hHM _ (by unfold witnessM0Head sramTrimWrites writesToMmioEvents; simp [
            Boot0.HW_CORESUB_SRAMTRM_BASE, M0_CORESUB_SRAMTRM_BASE]),
         hHM _ (by unfold witnessM0Head sramTrimWrites writesToMmioEvents; simp [
            Boot0.HW_CORESUB_SRAMTRM_BASE, M0_CORESUB_SRAMTRM_BASE])⟩
    , irqAndSensor :=
        ⟨by decide, by decide, by decide
         , hasOrderedMmio_of_sub (pfx := witnessM0Head ++ wSc ++ wCoreU.reverse)
             (sfx := wTim0.reverse)
             (by unfold witnessLog witnessM1Tail; simp only [wSc, List.append_assoc]; rfl)
         , hasOrderedMmio_of_sub (pfx := [eChD] ++ wCh ++ wMe)
             (sfx := wSr ++ wDu ++ [ePll] ++ wCl ++ [eRrc] ++ wSc ++ witnessM1Tail)
             (by unfold witnessLog witnessM0Head; simp only [eChD, wCh, wMe, wSr, wDu, ePll, wCl,
                 eRrc, wSc, List.append_assoc]; rfl)
         , hasOrderedMmio_of_sub (pfx := [eChD] ++ wCh)
             (sfx := wSe ++ wSr ++ wDu ++ [ePll] ++ wCl ++ [eRrc] ++ wSc ++ witnessM1Tail)
             (by unfold witnessLog witnessM0Head; simp only [eChD, wCh, wSe, wSr, wDu, ePll, wCl,
                 eRrc, wSc, List.append_assoc]; rfl)⟩
    , timer0 := hasOrderedMmio_of_sub (pfx := witnessM0Head ++ wSc ++ wCoreU.reverse ++
        wIrq13.reverse) (sfx := [])
        (by unfold witnessLog witnessM1Tail; simp only [wSc, List.append_nil, List.append_assoc]
            rfl)
    , hashEngine :=
        ⟨fun t ht j hj => by
            unfold Boot0.HasMmioEvent witnessLog
            apply List.mem_append_left; apply List.mem_append_right
            rw [List.mem_reverse, writesToMmioEvents, List.mem_map]
            exact ⟨(Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * j),
                    Boot0.boot0U32At (t.rodataOff + 4 * j)),
              by unfold boot0SceramList; rw [List.mem_flatMap]
                 exact ⟨t, ht, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩, rfl⟩
         , hasOrderedMmio_of_sub (pfx := [eChD])
             (sfx := wMe ++ wSe ++ wSr ++ wDu ++ [ePll] ++ wCl ++ [eRrc] ++ wSc ++ witnessM1Tail)
             (by unfold witnessLog witnessM0Head; simp only [eChD, wMe, wSe, wSr, wDu, ePll, wCl,
                 eRrc, wSc, List.append_assoc]; rfl)
         , ⟨1#32, by decide, hHM _ (by unfold witnessM0Head; simp [Boot0.HW_COMBOHASH_BASE,
              M0_COMBOHASH_BASE])⟩⟩ }
  have hExtLog : EarlyInitM0LogExt witnessLog :=
    { duartInit := hasOrderedMmio_of_sub (pfx := [eChD] ++ wCh ++ wMe ++ wSe ++ wSr)
        (sfx := [ePll] ++ wCl ++ [eRrc] ++ wSc ++ witnessM1Tail)
        (by unfold witnessLog witnessM0Head
            simp only [eChD, wCh, wMe, wSe, wSr, ePll, wCl, eRrc, wSc, List.append_assoc])
    , sramTrimOrd := hasOrderedMmio_of_sub (pfx := [eChD] ++ wCh ++ wMe ++ wSe)
        (sfx := wDu ++ [ePll] ++ wCl ++ [eRrc] ++ wSc ++ witnessM1Tail)
        (by unfold witnessLog witnessM0Head
            simp only [eChD, wCh, wMe, wSe, wDu, ePll, wCl, eRrc, wSc, List.append_assoc]) }
  have hNoClob : M0NoClobberAfterInit witnessLog :=
    let w := witness_head_latest
    { rrcSecMode := w _ _ (by decide) (by decide), sysctrlCguSel0 := w _ _ (by decide) (by decide)
    , sysctrlPllMn := w _ _ (by decide) (by decide), sysctrlPllF := w _ _ (by decide) (by decide)
    , sysctrlPllQ := w _ _ (by decide) (by decide), sysctrlPllCtl := w _ _ (by decide) (by decide)
    , aoSysctrlPmu0 := w _ _ (by decide) (by decide), aoSysctrlPmu1 := w _ _ (by decide) (by decide)
    , duartDiv := w _ _ (by decide) (by decide), duartCtrl := w _ _ (by decide) (by decide)
    , sram0Wait := w _ _ (by decide) (by decide), ramSecParity := w _ _ (by decide) (by decide)
    , sensorcCtrl := w _ _ (by decide) (by decide), sensorcMask := w _ _ (by decide) (by decide)
    , meshKey0 := w _ _ (by decide) (by decide), meshKey1 := w _ _ (by decide) (by decide)
    , combohashAr := w _ _ (by decide) (by decide) }
  exact ⟨hEarly, hExtLog, hNoClob⟩
/-- Shared standalone synthetic `ExtSocPeriphsState` bus-model pin-replay witness (NOT driven by
`qBaochip1xSiliconWrap.outAt`) simultaneously inhabiting `EarlyInitComplete`, `EarlyInitM0LogExt`,
`M0NoClobberAfterInit`, `M0LogBackedByPins`, `ExtHwInitOnPins`, `ExtSocPeriphsInitialized`,
`ExtPeriphsDrained`, and `List.Forall₂ M0EventRefines` (opaque in public `.olean`). -/
public theorem boot0EarlyInit_witness_bundle :
    ∃ (log : List (MmioEvent 32)) (inps : Nat → Baochip1xSiliconWrapIn.interp)
      (outs : Nat → BitVec 2319) (k : Nat),
      Boot0.EarlyInitComplete
        { mstatus := 0x8#32, mie := 0x800#32, mtvec := BOOT0_MTVEC_ADDR,
          mim := BOOT0_IRQARRAY13_BIT } log ∧
      EarlyInitM0LogExt log ∧ M0NoClobberAfterInit (m0EventsOf log) ∧
      M0LogBackedByPins inps outs 0 k (m0EventsOf log) ∧
      ExtHwInitOnPins boot0SceramWord inps outs k ∧
      ExtSocPeriphsInitialized boot0SceramWord
        { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log } ∧
      ExtPeriphsDrained
        { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log } ∧
      M0LogRefines (m0EventsOf log) (m0EventsOf log) := by
  obtain ⟨hEarly, hExtLog, hNoClob⟩ := witness_earlyInit_and_ext
  let inps : Nat → Baochip1xSiliconWrapIn.interp := fun t =>
    (witnessLog.reverse[t]?).elim Baochip1xSiliconWrapIn.default mkPinInpOfEvent
  let outs : Nat → BitVec 2319 := fun t =>
    (witnessLog.reverse[t]?).elim 0#2319 mkPinOutOfEvent
  let m0L := m0EventsOf witnessLog
  let ext : ExtSocPeriphsState :=
    { regs := applyM0LogWrites (fun _ => 0#32) m0L, m0Log := m0L }
  have hWitnessAl : ∀ e ∈ witnessLog, match e with
      | .write a _ w => inM0AddrBool a = true → w = 32 ∧ a &&& 3#32 = 0#32
      | .read a _ w => inM0AddrBool a = true → w = 32 := by
    intro e he
    unfold witnessLog at he
    rcases List.mem_append.mp he with hL | hM1
    · rcases List.mem_append.mp hL with hHead | hSc
      · have hAll : witnessM0Head.all (fun ev => match ev with
            | .write a _ w => w == 32 && ((a &&& 3#32) == 0#32)
            | .read _ _ w => w == 32) = true := by decide
        have hEv := List.all_eq_true.mp hAll e hHead
        cases e with
        | write a d w =>
          intro _; simp only [Bool.and_eq_true, beq_iff_eq] at hEv; exact hEv
        | read a v w => intro _; exact beq_iff_eq.mp hEv
      · rw [List.mem_reverse, writesToMmioEvents, List.mem_map] at hSc
        rcases hSc with ⟨p, hp, rfl⟩
        intro _; refine ⟨rfl, ?_⟩
        unfold boot0SceramList at hp
        rcases List.mem_flatMap.mp hp with ⟨t, ht, hj⟩
        rcases List.mem_map.mp hj with ⟨j, _, hEq⟩
        have hP1 : p.1 = Boot0.HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * j) :=
          congrArg Prod.fst hEq.symm
        have hDstAl : Boot0.combohashConstTables.all (fun d => d.dstOff % 4 == 0) = true := by
          decide
        have hT4 : t.dstOff % 4 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hDstAl t ht)
        rw [hP1]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (Boot0.HW_SEG_LKEY_MEM : BitVec 32).toNat = 0x40020000 from rfl,
          show (3#32 : BitVec 32).toNat = 3 from rfl, show (0#32 : BitVec 32).toNat = 0 from rfl,
          show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
    · have hAll : witnessM1Tail.all (fun ev => match ev with
          | .write a _ _ => !inM0AddrBool a | .read a _ _ => !inM0AddrBool a) = true := by decide
      have hEv := List.all_eq_true.mp hAll e hM1
      cases e with
      | write a d w => intro hM; dsimp only at hEv; rw [hM] at hEv; cases hEv
      | read a v w => intro hM; dsimp only at hEv; rw [hM] at hEv; cases hEv
  have hBack := m0LogBackedByPins_mkPinTrace witnessLog hWitnessAl
  have hBackM0 : M0LogBackedByPins inps outs 0 witnessLog.length m0L :=
    m0LogBackedByPins_m0EventsOf.mpr hBack
  have hNoClobM0 : M0NoClobberAfterInit m0L := m0NoClobberAfterInit_m0EventsOf hNoClob
  have hBoth := extHwInit_and_periphs_of_earlyInit (ext := ext)
    hEarly hExtLog hBack
    (fun a v hM0 hLat => by
      change applyM0LogWrites (fun _ => 0#32) m0L (wordAlign32 a) = v
      rw [applyM0LogWrites_m0EventsOf]
      exact applyM0LogWrites_of_latest _ hM0 hLat)
    (fun a v hM0 hMem => mem_m0EventsOf_of_inM0 hM0 hMem) hNoClob
  have hRef : M0LogRefines m0L m0L := by
    have hOfMem : ∀ l : List (MmioEvent 32),
        (∀ e ∈ l, M0EventRefines e e) → M0LogRefines l l := by
      intro l; induction l with
      | nil => intro _; exact .nil
      | cons hd tl ih =>
        intro h; exact .cons (h hd (List.mem_cons_self ..))
          (ih fun e he => h e (List.mem_cons_of_mem hd he))
    apply hOfMem
    intro e he
    have hInW : e ∈ witnessLog := (List.mem_filter.mp he).1
    unfold witnessLog at hInW
    rcases List.mem_append.mp hInW with hL | hM1
    · rcases List.mem_append.mp hL with hHead | hSc
      · have hAll : witnessM0Head.all (fun ev => match ev with
            | .write _ _ _ => true
            | .read a _ w => w == 32 && ((a &&& 3#32) == 0#32)) = true := by decide
        have hEv := List.all_eq_true.mp hAll e hHead
        cases e with
        | write a d w => exact M0EventRefines.refl_write a d w
        | read a v w =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hEv
          rcases hEv with ⟨rfl, hAl⟩; exact M0EventRefines.refl_read32 hAl
      · rw [List.mem_reverse, writesToMmioEvents, List.mem_map] at hSc
        rcases hSc with ⟨p, _, rfl⟩; exact M0EventRefines.refl_write p.1 p.2 32
    · have hAll : witnessM1Tail.all (fun ev => match ev with
          | .write _ _ _ => true | .read _ _ _ => false) = true := by decide
      have hEv := List.all_eq_true.mp hAll e hM1
      cases e with
      | write a d w => exact M0EventRefines.refl_write a d w
      | read _ _ _ => cases hEv
  exact ⟨witnessLog, inps, outs, witnessLog.length, hEarly, hExtLog, hNoClobM0, hBackM0,
    hBoth.1, hBoth.2, ⟨rfl, rfl, rfl, rfl⟩, hRef⟩
/-- **Zero-Hypothesis Non-Vacuity Witness (`socStepView_nonvacuous`, `<= std3`):**
Constructs concrete inhabitants (ZERO assumptions) for `SocStepView`, `externalResetVector =
BOOT0_RESET_PC`, sub-word 8-bit `LBU` `M0EventRefines`, and the standalone bus-model pin-replay
witness (`ExtHwInitOnPins`, `ExtSocPeriphsInitialized`, `ExtPeriphsDrained`). -/
public theorem socStepView_nonvacuous :
    Nonempty (SocStepView CramAxiSocState.default CramAxiSocIn.default) ∧
    qget((qCramAxiSoc.stepFn CramAxiSocState.default CramAxiSocIn.default).2 .externalResetVector) =
      BOOT0_RESET_PC ∧
    M0EventRefines (.read 0x5000_0001#32 0xab#32 8) (.read 0x5000_0001#32 0x0000_ab00#32 32) ∧
    ∃ (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
      (k : Nat) (ext : ExtSocPeriphsState),
      ExtHwInitOnPins boot0SceramWord inps outs k ∧
      ExtSocPeriphsInitialized boot0SceramWord ext ∧ ExtPeriphsDrained ext := by
  have hView := qCramAxiSoc_step_view CramAxiSocState.default CramAxiSocIn.default
  have hRstV := qCramAxiSoc_step_reset_vector CramAxiSocState.default CramAxiSocIn.default rfl
  obtain ⟨log, inps, outs, k, _, _, _, _, hPins, hExtInit, hDr, _⟩ := boot0EarlyInit_witness_bundle
  exact ⟨hView, hRstV, m0EventRefines_lbu_nonvacuous, inps, outs, k,
    { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log },
    hPins, hExtInit, hDr⟩

/-! ## 4b. Active-Clock (`aclk = 1, aon = 0`) Idle `qCsrSubsys` Preservation (`<= std3`) -/
private theorem csrBridge_activeIdle_step (st : CsrBridgeState.qtype.interp)
    (bus : CsrBusCore.qtype.interp) (datR : BitVec 32)
    (hIdle : (CsrBridgeState.ofQ st).axiliteState = .idle)
    (hAwC : (CsrBridgeState.ofQ st).awReqCnt = 0#8)
    (hArC : (CsrBridgeState.ofQ st).arReqCnt = 0#8)
    (hAw0 : qget(bus.awValid) = 0#1) (hW0 : qget(bus.wValid) = 0#1)
    (hAr0 : qget(bus.arValid) = 0#1) :
    let o := (csrBridgeFn QType.interp QType.interpFn).interp (0#1, st, bus, datR, ())
    (CsrBridgeState.ofQ o.1).axiliteState = .idle ∧
    (CsrBridgeState.ofQ o.1).awReqCnt = 0#8 ∧
    (CsrBridgeState.ofQ o.1).arReqCnt = 0#8 ∧
    qget(o.txn.we) = 0#1 ∧ qget(o.rsp.bValid) = 0#1 ∧ qget(o.rsp.rValid) = 0#1 := by
  rcases st with ⟨axSt, lastRd, awSel, arSel, awCnt, arCnt, ⟨⟩⟩
  rcases bus with ⟨awV, wV, bR, arV, rR, awA, arA, wS, wD, ⟨⟩⟩
  dsimp only [CsrBridgeState.ofQ, QPath.get, QType.structGetAt] at hIdle hAwC hArC hAw0 hW0 hAr0
  have hAx0 : axSt = 0#2 := by
    rcases bv2_cases axSt with h | h | h | h
    · exact h
    · rw [h] at hIdle; cases hIdle
    · rw [h] at hIdle; cases hIdle
    · rw [h] at hIdle; cases hIdle
  subst hAx0; subst hAwC; subst hArC; subst hAw0; subst hW0; subst hAr0
  dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeState.ofQ, CsrBridgeFsm.ofQ,
    CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
    CsrBridgeFsm.toQ, CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  generalize BitVec.ofBool (BitVec.extractLsb' 16 14 awA == csrBaseTag) = awH
  generalize BitVec.ofBool (BitVec.extractLsb' 16 14 arA == csrBaseTag) = arH
  rcases bv1_cases awH with rfl | rfl <;> rcases bv1_cases arH with rfl | rfl <;>
    rcases bv1_cases lastRd with rfl | rfl <;> simp [quartz_simp]
private theorem irqBankStepFn_aonPending0 (st : IrqBankState.interp)
    (inp : IrqBankStepIn.qtype.interp) (hP0 : qget(st.aon.pending) = 0#16) :
    QType.structGetAt [] (((irqBankStepFn QType.interp QType.interpFn).interp (st, inp)).2) =
      0#1 := by
  rcases st with ⟨⟨⟨sS, eT, pol, pW, en, ⟨⟩⟩, rb, ⟨⟩⟩, ⟨pend, trigD, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hP0; subst hP0
  dsimp only [irqBankStepFn, irqBankIrqOut, eventMgrIrqOut, eventIrqOut,
    IrqBankState, IrqBankStateRec.qtype, IrqBankAclkState, IrqBankAclkStateRec.qtype,
    EventMgrCsrState, EventFlexState, IrqBankOut.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  simp only [BitVec.zero_and]; rfl
private theorem qvec_getD_modify_aon0 (arr : QVec IrqBankState.interp 20) (idx : Nat)
    (nxt : IrqBankState.interp)
    (hAll : ∀ i : Fin 20, qget((arr.getD IrqBankState.default i.val) .aon.pending) = 0#16)
    (hNxt : qget(nxt.aon.pending) = 0#16) :
    ∀ i : Fin 20, qget(((arr.modify idx (fun _ => nxt)).getD IrqBankState.default i.val)
      .aon.pending) = 0#16 := by
  have hGen : ∀ {n : Nat} (v : QVec IrqBankState.interp n) (k j : Nat), j < n →
      (∀ m < n, qget((v.getD IrqBankState.default m) .aon.pending) = 0#16) →
      qget(((v.modify k (fun _ => nxt)).getD IrqBankState.default j) .aon.pending) = 0#16 := by
    intro n v; induction v with
    | nil => intro _ _ hj; omega
    | cons hd tl ih =>
      intro k j hj hA
      cases k with
      | zero => cases j with | zero => exact hNxt | succ j' => exact hA (j' + 1) hj
      | succ k' =>
        cases j with
        | zero => exact hA 0 (Nat.zero_lt_succ _)
        | succ j' =>
          exact ih k' j' (Nat.lt_of_succ_lt_succ hj) (fun m hm => hA (m + 1) (by omega))
  intro ⟨j, hj⟩; exact hGen arr idx j hj (fun m hm => hAll ⟨m, hm⟩)
private theorem irqCluster_aonPending0 (tkAclk rst : BitVec 1) (txn : CsrTxn.qtype.interp)
    (irqBs : QVec (BitVec 16) 20) (banks : QVec IrqBankState.interp 20)
    (hAll : ∀ i : Fin 20, qget((banks.getD IrqBankState.default i.val) .aon.pending) = 0#16) :
    let o := (irqClusterFn QType.interp QType.interpFn).interp
      ((tkAclk, 0#1, ()), rst, txn, irqBs, banks, ())
    qget(o.irq20) = 0#20 ∧
    ∀ i : Fin 20, qget((o.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
  have hOne : ∀ (entry : IrqArrayEntry)
      (eTkA eTkO eRst : QExpr QType.interp QType.interpFn (QType.bits 1))
      (eTxn : QExpr QType.interp QType.interpFn CsrTxn.qtype)
      (eRaw : QExpr QType.interp QType.interpFn (QType.bits 16))
      (eArr : QExpr QType.interp QType.interpFn (IrqBankState.array 20)),
      eTkO.interp = 0#1 →
      (∀ i : Fin 20, qget((eArr.interp.getD IrqBankState.default i.val) .aon.pending) = 0#16) →
      entry.idx < 20 →
      let r := (stepOneIrqBankInArr (irqBankStepFn QType.interp QType.interpFn).interp entry
        eTkA eTkO eRst eTxn eRaw eArr).interp
      r.2 = 0#1 ∧
      ∀ i : Fin 20, qget((r.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    intro entry eTkA eTkO eRst eTxn eRaw eArr hTkO hA hLt
    dsimp only [stepOneIrqBankInArr, qClockGate, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
    rw [hTkO]
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hIdx : (BitVec.ofNat 5 entry.idx).toNat = entry.idx := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hCur : qget((eArr.interp.getD IrqBankState.default (BitVec.ofNat 5 entry.idx).toNat)
        .aon.pending) = 0#16 := by rw [hIdx]; exact hA ⟨entry.idx, hLt⟩
    refine ⟨?_, qvec_getD_modify_aon0 eArr.interp (BitVec.ofNat 5 entry.idx).toNat _ hA hCur⟩
    exact irqBankStepFn_aonPending0 _ _ hCur
  have hGrp : ∀ (e0 e1 e2 e3 : IrqArrayEntry)
      (eTkA eTkO eRst : QExpr QType.interp QType.interpFn (QType.bits 1))
      (eTxn : QExpr QType.interp QType.interpFn CsrTxn.qtype)
      (q0 q1 q2 q3 : QExpr QType.interp QType.interpFn (QType.bits 16))
      (eArr : QExpr QType.interp QType.interpFn (IrqBankState.array 20)),
      eTkO.interp = 0#1 →
      (∀ i : Fin 20, qget((eArr.interp.getD IrqBankState.default i.val) .aon.pending) = 0#16) →
      e0.idx < 20 → e1.idx < 20 → e2.idx < 20 → e3.idx < 20 →
      let r := (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp e0 e1 e2 e3
        eTkA eTkO eRst eTxn q0 q1 q2 q3 eArr).interp
      r.2 = 0#4 ∧
      ∀ i : Fin 20, qget((r.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    intro e0 e1 e2 e3 eTkA eTkO eRst eTxn q0 q1 q2 q3 eArr hTkO hA h0 h1 h2 h3
    dsimp only [stepIrqBankGroup4, QEExpr.interp, QExpr.interp, QPath.get, QBinop.interp]
    generalize hP0 : (stepOneIrqBankInArr (irqBankStepFn QType.interp QType.interpFn).interp e0
      (.var eTkA.interp) (.var eTkO.interp) (.var eRst.interp) (.var eTxn.interp)
      (.var q0.interp) (.var eArr.interp)).interp = p0
    have ⟨hi0, ha0⟩ : p0.2 = 0#1 ∧
        ∀ i : Fin 20, qget((p0.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
      rw [← hP0]; exact hOne _ _ _ _ _ _ _ hTkO hA h0
    generalize hP1 : (stepOneIrqBankInArr (irqBankStepFn QType.interp QType.interpFn).interp e1
      (.var eTkA.interp) (.var eTkO.interp) (.var eRst.interp) (.var eTxn.interp)
      (.var q1.interp) (.var p0.1)).interp = p1
    have ⟨hi1, ha1⟩ : p1.2 = 0#1 ∧
        ∀ i : Fin 20, qget((p1.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
      rw [← hP1]; exact hOne _ _ _ _ _ _ _ hTkO ha0 h1
    generalize hP2 : (stepOneIrqBankInArr (irqBankStepFn QType.interp QType.interpFn).interp e2
      (.var eTkA.interp) (.var eTkO.interp) (.var eRst.interp) (.var eTxn.interp)
      (.var q2.interp) (.var p1.1)).interp = p2
    have ⟨hi2, ha2⟩ : p2.2 = 0#1 ∧
        ∀ i : Fin 20, qget((p2.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
      rw [← hP2]; exact hOne _ _ _ _ _ _ _ hTkO ha1 h2
    generalize hP3 : (stepOneIrqBankInArr (irqBankStepFn QType.interp QType.interpFn).interp e3
      (.var eTkA.interp) (.var eTkO.interp) (.var eRst.interp) (.var eTxn.interp)
      (.var q3.interp) (.var p2.1)).interp = p3
    have ⟨hi3, ha3⟩ : p3.2 = 0#1 ∧
        ∀ i : Fin 20, qget((p3.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
      rw [← hP3]; exact hOne _ _ _ _ _ _ _ hTkO ha2 h3
    refine ⟨?_, ha3⟩
    rw [hi0, hi1, hi2, hi3]; decide
  dsimp only [irqClusterFn]
  erw [FastWf.bindQFns_interp]
  dsimp only [IrqClusterOut, IrqClusterOutRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  generalize hG0 : (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp
    irqArrayTable[0] irqArrayTable[1] irqArrayTable[2] irqArrayTable[3]
    _ _ _ _ _ _ _ _ _).interp = g0
  have ⟨hg0, hs1⟩ : g0.2 = 0#4 ∧
      ∀ i : Fin 20, qget((g0.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    rw [← hG0]; exact hGrp _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hAll
      (by decide) (by decide) (by decide) (by decide)
  generalize hG1 : (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp
    irqArrayTable[4] irqArrayTable[5] irqArrayTable[6] irqArrayTable[7]
    _ _ _ _ _ _ _ _ _).interp = g1
  have ⟨hg1, hs2⟩ : g1.2 = 0#4 ∧
      ∀ i : Fin 20, qget((g1.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    rw [← hG1]; exact hGrp _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hs1
      (by decide) (by decide) (by decide) (by decide)
  generalize hG2 : (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp
    irqArrayTable[8] irqArrayTable[9] irqArrayTable[10] irqArrayTable[11]
    _ _ _ _ _ _ _ _ _).interp = g2
  have ⟨hg2, hs3⟩ : g2.2 = 0#4 ∧
      ∀ i : Fin 20, qget((g2.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    rw [← hG2]; exact hGrp _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hs2
      (by decide) (by decide) (by decide) (by decide)
  generalize hG3 : (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp
    irqArrayTable[12] irqArrayTable[13] irqArrayTable[14] irqArrayTable[15]
    _ _ _ _ _ _ _ _ _).interp = g3
  have ⟨hg3, hs4⟩ : g3.2 = 0#4 ∧
      ∀ i : Fin 20, qget((g3.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    rw [← hG3]; exact hGrp _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hs3
      (by decide) (by decide) (by decide) (by decide)
  generalize hG4 : (stepIrqBankGroup4 (irqBankStepFn QType.interp QType.interpFn).interp
    irqArrayTable[16] irqArrayTable[17] irqArrayTable[18] irqArrayTable[19]
    _ _ _ _ _ _ _ _ _).interp = g4
  have ⟨hg4, hs5⟩ : g4.2 = 0#4 ∧
      ∀ i : Fin 20, qget((g4.1.getD IrqBankState.default i.val) .aon.pending) = 0#16 := by
    rw [← hG4]; exact hGrp _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hs4
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, hs5⟩
  dsimp only [QBinop.interp]; rw [hg4, hg3, hg2, hg1, hg0]; decide
private theorem mailboxSubsys_en0_step (st : MailboxSubsysState.interp)
    (txn : CsrTxn.qtype.interp) (side : MailboxSideIn.qtype.interp)
    (hWe0 : qget(txn.we) = 0#1) (hEn0 : qget(st.mailbox.endpoint.csr.enable) = 0#4)
    (hEn1 : qget(st.mbClient.endpoint.csr.enable) = 0#4) :
    let r := (mailboxSubsysFn QType.interp QType.interpFn).interp (st, (0#1, txn, side, ()))
    qget(r.2 .mailboxIrq) = 0#1 ∧ qget(r.2 .mbClientIrq) = 0#1 ∧
    qget(r.1 .mailbox.endpoint.csr.enable) = 0#4 ∧
    qget(r.1 .mbClient.endpoint.csr.enable) = 0#4 := by
  rcases st with ⟨⟨⟨⟨w1, p1, en1, c1, d1, ⟨⟩⟩, ev1, fsm1, ⟨⟩⟩, lb, tf, rf, rb1, ⟨⟩⟩,
    ⟨⟨⟨w2, p2, en2, c2, d2, ⟨⟩⟩, ev2, fsm2, ⟨⟩⟩, wp, rb2, ⟨⟩⟩, ⟨⟩⟩
  rcases txn with ⟨tWe, tRe, tAdr, tWdat, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hWe0 hEn0 hEn1
  subst hWe0; subst hEn0; subst hEn1
  dsimp only [mailboxSubsysFn, withAbortFsm, withSyncFifo, QFns.interp,
    stepMailboxSubsysBody, stepMboxEndpoint, csrStorage, csrHit,
    MailboxSubsysState, MailboxSubsysStateRec.qtype, MailboxState, MailboxStateRec.qtype,
    MbClientState, MbClientStateRec.qtype, MboxEndpointState, MboxEndpointStateRec.qtype,
    MboxEndCsrState, MboxEndCsrStateRec.qtype, MailboxOut.qtype, CsrTxn.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide,
    BitVec.and_zero, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, trivial, trivial⟩
private theorem ticktimerSusres_en0_step (st : TicktimerSusresState.interp)
    (txn : CsrTxn.qtype.interp) (hWe0 : qget(txn.we) = 0#1)
    (hSr0 : qget(st.aclk.susres.enable) = 0#1)
    (hTt0 : qget(st.aclk.ticktimer.enable) = 0#1) :
    let r := (ticktimerSusresStepFn QType.interp QType.interpFn).interp (st, (0#1, txn, ()))
    qget(r.2 .susresIrq) = 0#1 ∧ qget(r.2 .ticktimerIrq) = 0#1 ∧
    qget(r.1 .aclk.susres.enable) = 0#1 ∧ qget(r.1 .aclk.ticktimer.enable) = 0#1 := by
  rcases st with ⟨⟨⟨sc, sr, ss, si, sp, sEn, ⟨⟩⟩, ⟨tc, tm, tr, tEn, tp, ⟨⟩⟩, r26, r27, ⟨⟩⟩,
    ⟨⟨aPend, aTrig, ⟨⟩⟩, aTt, aCdc, ⟨⟩⟩, ⟨⟩⟩
  rcases txn with ⟨tWe, tRe, tAdr, tWdat, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hWe0 hSr0 hTt0
  subst hWe0; subst hSr0; subst hTt0
  dsimp only [ticktimerSusresStepFn, withTicktimerCdcFns, QFns.interp,
    stepTicktimerSusresAclk, stepSusresCsr, stepTicktimerCsr, csrStorage, csrHit,
    TicktimerSusresState, TicktimerSusresStateRec.qtype,
    TicktimerSusresAclkState, TicktimerSusresAclkStateRec.qtype,
    SusresCsrState, SusresCsrStateRec.qtype, TicktimerCsrState, TicktimerCsrStateRec.qtype,
    TicktimerSusresOut.qtype, CsrTxn.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [BitVec.and_zero, show ¬(0#1 = 1#1) by decide, ↓reduceIte, quartz_simp]
  exact ⟨trivial, trivial, trivial, trivial⟩
private theorem cramsocTimer_en0_step (st : CramsocTimerState.qtype.interp)
    (txn : CsrTxn.qtype.interp) (hWe0 : qget(txn.we) = 0#1)
    (hEn0 : (CramsocTimerState.ofQ st).csr.enable = 0#1) :
    let r := qCramsocTimer.stepFn st (0#1, txn, ())
    qget(r.2 .irq) = 0#1 ∧ (CramsocTimerState.ofQ r.1).csr.enable = 0#1 := by
  rcases st with ⟨⟨cLd, cRl, cEn, cUv, cVl, cSt, cPw, cIrqEn, ⟨⟩⟩,
    ⟨cVs, cZp, cZt, cVal, ⟨⟩⟩, rb, ⟨⟩⟩
  rcases txn with ⟨tWe, tRe, tAdr, tWdat, ⟨⟩⟩
  dsimp only [CramsocTimerState.ofQ, CramsocTimerCsrState.ofQ,
    QPath.get, QType.structGetAt] at hWe0 hEn0
  subst hWe0; subst hEn0
  dsimp only [QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer, csrStorage, csrHit,
    CramsocTimerState.ofQ, CramsocTimerCsrState.ofQ, CramsocTimerState.qtype,
    CramsocTimerCsrState.qtype, CramsocTimerOut.qtype, CsrTxn.qtype, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  simp only [BitVec.and_zero, show ¬(0#1 = 1#1) by decide, ↓reduceIte, quartz_simp]
  exact ⟨trivial, trivial⟩
public section
set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Quiescent active-clock (`aclk = 1, aon = 0`) invariant for `qCsrSubsys` (`4,424` FF). -/
structure CsrSubsysActiveIdleInv (st : CsrSubsysState.interp) : Prop where
  brIdle  : (CsrBridgeState.ofQ qget(st.bridge)).axiliteState = .idle
  brAwC0  : (CsrBridgeState.ofQ qget(st.bridge)).awReqCnt = 0#8
  brArC0  : (CsrBridgeState.ofQ qget(st.bridge)).arReqCnt = 0#8
  irqAon0 : ∀ i : Fin 20, qget((qget(st.irqBanks).getD IrqBankState.default i.val)
              .aon.pending) = 0#16
  mbEn0   : qget(st.mailbox.mailbox.endpoint.csr.enable) = 0#4
  mcEn0   : qget(st.mailbox.mbClient.endpoint.csr.enable) = 0#4
  srEn0   : qget(st.ticktimerSusres.aclk.susres.enable) = 0#1
  ttEn0   : qget(st.ticktimerSusres.aclk.ticktimer.enable) = 0#1
  tmEn0   : (CramsocTimerState.ofQ qget(st.cramsocTimer)).csr.enable = 0#1
  rstVec  : (ResetStatusState.ofQ qget(st.resetStatus)).latchedValue = BOOT0_RESET_PC
  dbgZero : DebugResetSyncState.ofQ qget(st.debugResetSync) =
              { debugReset := 0#1, resetDebugLogic := 0#1 }
theorem CsrSubsysActiveIdleInv.bridgeHwInv {st : CsrSubsysState.interp}
    (h : CsrSubsysActiveIdleInv st) : CsrBridgeHwInv (CsrBridgeState.ofQ qget(st.bridge)) := by
  have hI := h.brIdle; have hA := h.brAwC0; have hR := h.brArC0
  rcases hB : CsrBridgeState.ofQ qget(st.bridge) with ⟨axSt, lR, awS, arS, awC, arC⟩
  rw [hB] at hI hA hR; dsimp only at hI hA hR; subst hI; subst hA; subst hR
  exact ⟨trivial, rfl, rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩
/-- Active-clock (`tickAclk = 1, tickAon = 0, rst = 0`) quiescent step of `qCsrSubsys` (`<= std3`),
preserving `CsrSubsysActiveIdleInv` and proving `vexReset = 0`, `extIrq23_0 = 0`, `extIrq30 = 0`. -/
theorem qCsrSubsys_activeIdle_step (st : CsrSubsysState.interp)
    (inp : CsrSubsysIn.qtype.interp) (hInv : CsrSubsysActiveIdleInv st)
    (hTicks : qget(inp.ticks) = (1#1, 0#1, ())) (hRst : qget(inp.rst) = 0#1)
    (hDbgOut : qget(inp.debugResetOut) = 0#1) (hAw0 : qget(inp.csrBus.awValid) = 0#1)
    (hW0 : qget(inp.csrBus.wValid) = 0#1) (hAr0 : qget(inp.csrBus.arValid) = 0#1) :
    let res := qCsrSubsys.stepFn st inp
    CsrSubsysActiveIdleInv res.1 ∧ qget(res.2 .vexReset) = 0#1 ∧
    qget(res.2 .extIrq23_0) = 0#24 ∧ qget(res.2 .extIrq30) = 0#1 ∧
    qget(res.2 .csrRsp.bValid) = 0#1 ∧ qget(res.2 .csrRsp.rValid) = 0#1 := by
  rcases st with ⟨sBr, sIrq, sMb, sTt, sTm, sD11, sCu, sId, sRs, sDr, sWt, ⟨⟩⟩
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut, im, ⟨⟩⟩
  rcases hInv with ⟨hBrI, hBrAw, hBrAr, hIrqAon0, hMbEn0, hMcEn0, hSrEn0, hTtEn0, hTmEn0,
    hRstVec, hDbgZ⟩
  dsimp only [QPath.get, QType.structGetAt] at hTicks hRst hDbgOut hAw0 hW0 hAr0 hBrI hBrAw
  dsimp only [QPath.get, QType.structGetAt] at hBrAr hIrqAon0 hMbEn0 hMcEn0 hSrEn0 hTtEn0 hTmEn0
  dsimp only [QPath.get, QType.structGetAt] at hRstVec hDbgZ
  injection hTicks with hTk1 hTkT; injection hTkT with hTk0 _
  subst hTk1; subst hTk0; subst hRst; subst hDbgOut
  have hDr0 : DebugResetSyncState.ofQ
      ((qDebugResetSync.step QType.interp QType.interpFn).interp (sDr, (0#1, 0#1, ()))).1 =
      { debugReset := 0#1, resetDebugLogic := 0#1 } := by
    rcases sDr with ⟨d1, d2, ⟨⟩⟩
    dsimp only [DebugResetSyncState.ofQ] at hDbgZ
    injection hDbgZ with h1 h2; subst h1; subst h2; rfl
  have hVexRst : (0#1 ||| sDr.1) = 0#1 := by
    have h0 : sDr.1 = 0#1 := congrArg DebugResetSyncState.debugReset hDbgZ
    rw [h0]; rfl
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize hBrF : (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize hIrF : (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize hMbF : (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize hTtF : (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize hTmF : (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize hRsF : (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize hDrF : (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  have hBr := csrBridge_activeIdle_step sBr bus datR hBrI hBrAw hBrAr hAw0 hW0 hAr0
  rw [hBrF] at hBr
  let txn0 := qget((bridgeFn (0#1, sBr, bus, datR, ())) .txn)
  have hIrq := irqCluster_aonPending0 1#1 0#1 txn0 irqBs sIrq hIrqAon0
  rw [hIrF] at hIrq
  have hMb := mailboxSubsys_en0_step sMb txn0 mbS hBr.2.2.2.1 hMbEn0 hMcEn0
  rw [hMbF] at hMb
  have hTt := ticktimerSusres_en0_step sTt txn0 hBr.2.2.2.1 hSrEn0 hTtEn0
  rw [hTtF] at hTt
  have hTm := cramsocTimer_en0_step sTm txn0 hBr.2.2.2.1 hTmEn0
  dsimp only [QSeqModule.stepFn] at hTm; rw [hTmF] at hTm
  have hRs : (ResetStatusState.ofQ (rstStatFn (sRs, (0#1, txn0, trim, ()))).1).latchedValue =
      BOOT0_RESET_PC := by rw [← hRsF]; exact hRstVec
  rw [hDrF] at hDr0
  have hIrq24 : BitVec.cast (by decide : 1 + (1 + (1 + (1 + 20))) = 24)
      (qget((mboxFn (sMb, (0#1, txn0, mbS, ()))).2 .mbClientIrq) ++
        BitVec.cast (by decide : 1 + (1 + (1 + 20)) = 23)
          (qget((mboxFn (sMb, (0#1, txn0, mbS, ()))).2 .mailboxIrq) ++
            BitVec.cast (by decide : 1 + (1 + 20) = 22)
              (qget((ttSrFn (sTt, (0#1, txn0, ()))).2 .susresIrq) ++
                BitVec.cast (by decide : 1 + 20 = 21)
                  (qget((ttSrFn (sTt, (0#1, txn0, ()))).2 .ticktimerIrq) ++
                    qget((irqClustFn ((1#1, 0#1, ()), 0#1, txn0, irqBs, sIrq, ())) .irq20))))) =
      0#24 := by
    rw [hMb.2.1, hMb.1, hTt.1, hTt.2.1, hIrq.1]; decide
  have h1ne0 : (1#1 != 0#1) = true := by decide
  refine ⟨⟨?_, ?_, ?_, hIrq.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hVexRst, hIrq24, hTm.1, hBr.2.2.2.2.1, hBr.2.2.2.2.2⟩
  · change (CsrBridgeState.ofQ
      (if (1#1 != 0#1) = true then (bridgeFn (0#1, sBr, bus, datR, ())).1 else sBr)).axiliteState
      = .idle
    simp only [h1ne0, ↓reduceIte]; exact hBr.1
  · change (CsrBridgeState.ofQ
      (if (1#1 != 0#1) = true then (bridgeFn (0#1, sBr, bus, datR, ())).1 else sBr)).awReqCnt = 0#8
    simp only [h1ne0, ↓reduceIte]; exact hBr.2.1
  · change (CsrBridgeState.ofQ
      (if (1#1 != 0#1) = true then (bridgeFn (0#1, sBr, bus, datR, ())).1 else sBr)).arReqCnt = 0#8
    simp only [h1ne0, ↓reduceIte]; exact hBr.2.2.1
  · change qget((if (1#1 != 0#1) = true then (mboxFn (sMb, (0#1, txn0, mbS, ()))).1 else sMb)
      .mailbox.endpoint.csr.enable) = 0#4
    simp only [h1ne0, ↓reduceIte]; exact hMb.2.2.1
  · change qget((if (1#1 != 0#1) = true then (mboxFn (sMb, (0#1, txn0, mbS, ()))).1 else sMb)
      .mbClient.endpoint.csr.enable) = 0#4
    simp only [h1ne0, ↓reduceIte]; exact hMb.2.2.2
  · change qget((if (1#1 != 0#1) = true then qget((ttSrFn (sTt, (0#1, txn0, ()))).1 .aclk)
      else qget(sTt.aclk)) .susres.enable) = 0#1
    simp only [h1ne0, ↓reduceIte]; exact hTt.2.2.1
  · change qget((if (1#1 != 0#1) = true then qget((ttSrFn (sTt, (0#1, txn0, ()))).1 .aclk)
      else qget(sTt.aclk)) .ticktimer.enable) = 0#1
    simp only [h1ne0, ↓reduceIte]; exact hTt.2.2.2
  · change (CramsocTimerState.ofQ
      (if (1#1 != 0#1) = true then (timerFn (sTm, (0#1, txn0, ()))).1 else sTm)).csr.enable = 0#1
    simp only [h1ne0, ↓reduceIte]; exact hTm.2
  · let rsN := if (1#1 != 0#1) = true then (rstStatFn (sRs, (0#1, txn0, trim, ()))).1 else sRs
    change (ResetStatusState.ofQ rsN).latchedValue = BOOT0_RESET_PC
    dsimp only [rsN]; simp only [h1ne0, ↓reduceIte]; exact hRs
  · change DebugResetSyncState.ofQ
      (if (1#1 != 0#1) = true then (dbgRstFn (sDr, (0#1, 0#1, ()))).1 else sDr)
      = { debugReset := 0#1, resetDebugLogic := 0#1 }
    simp only [h1ne0, ↓reduceIte]; exact hDr0
end

/-! ## 5. Strict `<= std3` Axiom Hygiene Audit -/
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qCramAxiSoc_step_view'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qCramAxiSoc_step_view
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0_silicon_pAxi_handshakes_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0_silicon_pAxi_handshakes_iff
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.m0_write_roundtrip_to_pins_and_log'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms m0_write_roundtrip_to_pins_and_log
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.extHwInitOnPins_of_earlyInitComplete'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extHwInitOnPins_of_earlyInitComplete
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.extHwInit_and_periphs_of_earlyInit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extHwInit_and_periphs_of_earlyInit
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.socStepView_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms socStepView_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
