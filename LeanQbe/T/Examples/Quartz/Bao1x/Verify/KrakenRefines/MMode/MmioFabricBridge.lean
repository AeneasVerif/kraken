/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.MmioFabricBridgeBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
/-! # Baochip-1x M0 (`p_axi_*`) & M1 (`CsrSubsys`) MMIO Fabric Round-Trips (`<= std3`) -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open Kraken.RISCV LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
  LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
public noncomputable def stepM0WrSys (p1 p2 : AxiMasterWrIn.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (st : CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × ExtSocPeriphsState) :
    (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × ExtSocPeriphsState) ×
    CrossbarWrOut.qtype.interp :=
  let (cb, ad, ext) := st
  let cbRes := stepCrossbarWrFn cb 0#1 sAw sW 1#1 (qv3 (adWrToCb ad) p1 p2, ())
  let adNext := stepAdWrFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAw.ports) ⟨0, by decide⟩))
    (cbWToAd (qvec3Get qget(cbRes.2 .mWb.w) ⟨0, by decide⟩))
    (qvec3Get qget(cbRes.2 .mWb.bready) ⟨0, by decide⟩)
    qget((ext.pAxiRsp) .awready) qget((ext.pAxiRsp) .wready) qget((ext.pAxiRsp) .b) ad
  ((cbRes.1, adNext, ext.step (m0WrCmd ad)), cbRes.2)
public noncomputable def stepM1RdSys (p0 p2 : AxiMasterRdIn.qtype.interp)
    (sAr : AxiSlaveAddrChan.qtype.interp) (datR : BitVec 32)
    (st : CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × CsrBridgeState) :
    (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × CsrBridgeState) ×
    CrossbarRdOut.qtype.interp × CsrTxn :=
  let (cb, ad, br) := st; let cbRes := stepCrossbarRdFn cb 0#1 sAr 1#1 (qv3 p0 (adRdToCb ad) p2, ())
  let brOut := stepCsrBr br
    { awValid := 0#1, wValid := 0#1, bReady := 0#1, arValid := qget(ad.mAr.valid)
    , rReady := qget(ad.mRready), awAddr := 0#30, arAddr := qget(ad.mAr.addr).extractLsb' 2 30
    , wStrb := 0#4, wData := 0#32 } datR
  let adNext := stepAdRdFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAr.ports) ⟨1, by decide⟩))
    (qvec3Get qget(cbRes.2 .mRready) ⟨1, by decide⟩)
    brOut.rsp.arReady (brOut.rsp.rData, brOut.rsp.rResp, brOut.rsp.rValid, ()) ad
  ((cbRes.1, adNext, brOut.next), cbRes.2, brOut.txn)
public noncomputable def stepM1WrSys (p0 p2 : AxiMasterWrIn.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (st : CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × CsrBridgeState) :
    (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × CsrBridgeState) ×
    CrossbarWrOut.qtype.interp × CsrTxn :=
  let (cb, ad, br) := st
  let cbRes := stepCrossbarWrFn cb 0#1 sAw sW 1#1 (qv3 p0 (adWrToCb ad) p2, ())
  let brOut := stepCsrBr br
    { awValid := qget(ad.mAw.valid), wValid := qget(ad.mW.valid), bReady := qget(ad.mBready)
    , arValid := 0#1, rReady := 0#1, awAddr := qget(ad.mAw.addr).extractLsb' 2 30, arAddr := 0#30
    , wStrb := qget(ad.mW.strb), wData := qget(ad.mW.data) } 0#32
  let adNext := stepAdWrFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAw.ports) ⟨1, by decide⟩))
    (cbWToAd (qvec3Get qget(cbRes.2 .mWb.w) ⟨1, by decide⟩))
    (qvec3Get qget(cbRes.2 .mWb.bready) ⟨1, by decide⟩)
    brOut.rsp.awReady brOut.rsp.wReady (brOut.rsp.bResp, brOut.rsp.bValid, ()) ad
  ((cbRes.1, adNext, brOut.next), cbRes.2, brOut.txn)
private theorem qvec3Get_m3vA {p : AxiAddrPayload.qtype.interp} (b : Bool) :
    qvec3Get (if b then mkM3v1 p else mkM3v0 p) (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) =
      (p, 0#1, 1#1, ()) := by cases b <;> rfl
private theorem qvec3Get_m3vW {p : AxiWPayload.qtype.interp} (b : Bool) :
    qvec3Get (if b then mkM3v1 p else mkM3v0 p) (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) =
      (p, 0#1, 1#1, ()) := by cases b <;> rfl
private def CbWrTrace (isM1 : Bool) (wr0 : CrossbarWrState.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (pOth p2 : AxiMasterWrIn.qtype.interp)
    (cb1 cb2 cb3 cb4 cb5 cb6 cb7 : CrossbarWrState.qtype.interp) : Prop :=
  let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  let ps (pA : AxiMasterWrIn.qtype.interp) := if isM1 then qv3 pOth pA p2 else qv3 pA pOth p2
  let idx : Fin 3 := if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  CrossbarWrM2IdleInv cb7 ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.wready) = 0#1 → qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn wr0 0#1 sAw sW 1#1 (ps pA, ()) =
      (cb1, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb1 0#1 sAw sW 1#1 (ps pA, ()) =
      (cb2, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb2 0#1 sAw sW 1#1 (ps pA, ()) =
      (cb3, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.awready) = 1#1 → qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb3 0#1 sAw sW 1#1 (ps pA, ()) =
      (cb4, (1#1, 1#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qvec3Get aps idx = (mkAddrPay sAw qget(sAw.id), 0#1, 1#1, ())) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.wready) = 1#1 → qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb4 0#1 sI sWI 1#1 (ps pA, ()) =
      (cb5, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qvec3Get wps idx = (qget(sW.payload), 0#1, 1#1, ())) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb5 0#1 sI sWI 1#1 (ps pA, ()) =
      (cb5, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 1#1 →
    ∃ sB aps wps br, stepCrossbarWrFn cb5 0#1 sI sWI 1#1 (ps pA, ()) =
      (cb6, (0#1, 0#1, sB, (aps, ()), (wps, br, ()), ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1 ∧ qvec3Get br idx = 0#1) ∧
  (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 1#1 → qget(pA.bid) = qget(sAw.id) →
    ∃ aps wps br, stepCrossbarWrFn cb6 0#1 sI sWI 1#1 (ps pA, ()) =
      (cb7, (0#1, 0#1, (qget(sAw.id), AxiResp.okay.toQ, 0#1, 1#1, ()), (aps, ()), (wps, br, ()),
        ())) ∧
      qget((cbAddrToAd (qvec3Get aps idx)) .valid) = 0#1 ∧ qvec3Get br idx = 1#1)
private theorem cbWr_abstract_trace (isM1 : Bool) (wr0 : CrossbarWrState.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (pOth p2 : AxiMasterWrIn.qtype.interp) (hCb : CrossbarWrM2IdleInv wr0)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8)
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hDec : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (qget(sAw.addr).extractLsb' 28 4))).interp =
      (1#1, if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ))
    (hPO : qget(pOth.bvalid) = 0#1) (hP2 : qget(p2.bvalid) = 0#1) :
    ∃ cb1 cb2 cb3 cb4 cb5 cb6 cb7,
      CbWrTrace isM1 wr0 sAw sW pOth p2 cb1 cb2 cb3 cb4 cb5 cb6 cb7 := by
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases sW with ⟨⟨wData, wStrb, wLast, ⟨⟩⟩, wU, wVal, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hAwV hLen hWV hWL hDec
  subst hAwV hLen hWV hWL
  have hWr0 : ∃ cMSel t0id t0m t1id t1m s0Ws bGe bMk s0Bid
      ws0 ge0 sr0 wsr0 p0a mp0 tp0 ws1 ge1 sr1 wsr1 p1a mp1 tp1 ws2 ge2 sr2 wsr2 p2a mp2 tp2,
      wr0 = mkWrSt (mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5)
        0#1 (mkArb4 0#4 0#1 bGe bMk) (mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1)
        (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
        (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
        (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1) := by
    let _t0 := qvec2Get qget(wr0.addr.track.threads) ⟨0, by decide⟩
    let _t1 := qvec2Get qget(wr0.addr.track.threads) ⟨1, by decide⟩
    let _m0 := qvec3Get qget(wr0.masters) ⟨0, by decide⟩
    let _m1 := qvec3Get qget(wr0.masters) ⟨1, by decide⟩
    let _m2 := qvec3Get qget(wr0.masters) ⟨2, by decide⟩
    refine ⟨qget(wr0.addr.ctrl.mSelect), qget(_t0.id), qget(_t0.m), qget(_t1.id), qget(_t1.m),
      qget(wr0.s0.wSelect), qget(wr0.bArb.grantEncoded), qget(wr0.bArb.mask),
      qget(wr0.s0.decerrBid),
      qget(_m0.own.wSelect), qget(_m0.arb.grantEncoded), qget(_m0.aw.sReady), qget(_m0.w.sReady),
      qget(_m0.aw.payload), qget(_m0.w.main.payload), qget(_m0.w.temp.payload),
      qget(_m1.own.wSelect), qget(_m1.arb.grantEncoded), qget(_m1.aw.sReady), qget(_m1.w.sReady),
      qget(_m1.aw.payload), qget(_m1.w.main.payload), qget(_m1.w.temp.payload),
      qget(_m2.own.wSelect), qget(_m2.arb.grantEncoded), qget(_m2.aw.sReady), qget(_m2.w.sReady),
      qget(_m2.aw.payload), qget(_m2.w.main.payload), qget(_m2.w.temp.payload), ?_⟩
    rcases hCb with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hmWc, hbGr, hbGv,
                     hs0Wd, hs0Wv, hs0Bv, hMs⟩
    change ((qget(wr0.addr.ctrl), (qget(wr0.addr.track.transCount), qget(wr0.addr.track.threads),
        ()), ()), qget(wr0.mWcValid), qget(wr0.bArb), qget(wr0.s0), qget(wr0.masters), ()) = _
    rw [qvec2_eta_l qget(wr0.addr.track.threads), qvec3_eta_l qget(wr0.masters)]
    have hM : ∀ m : CrossbarWrMasterState.qtype.interp, qget(m.own.transCount) = 0#3 ∧
        qget(m.own.wSelectNew) = 1#1 ∧ qget(m.own.wSelectValid) = 0#1 ∧ qget(m.arb.grant) = 0#1 ∧
        qget(m.arb.grantValid) = 0#1 ∧ qget(m.aw.mValid) = 0#1 ∧ qget(m.w.main.valid) = 0#1 ∧
        qget(m.w.temp.valid) = 0#1 →
        m = mkWrM 0#3 1#1 qget(m.own.wSelect) 0#1 0#1 0#1 qget(m.arb.grantEncoded)
          qget(m.aw.payload) 0#1 qget(m.aw.sReady) qget(m.w.main.payload) 0#1 qget(m.w.sReady)
          qget(m.w.temp.payload) 0#1 := fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      Prod.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext rfl (Prod.ext h3 rfl))))
        (Prod.ext (Prod.ext h4 (Prod.ext h5 rfl)) (Prod.ext (Prod.ext rfl (Prod.ext h6 rfl))
          (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext h7 rfl))
            (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext h8 rfl)) rfl))) rfl)))
    refine Prod.ext (Prod.ext (Prod.ext hcSt (Prod.ext hcSAr (Prod.ext hcMAv (Prod.ext rfl
      (Prod.ext hcDec (Prod.ext hcRc rfl)))))) (Prod.ext (Prod.ext htCnt (Prod.ext ?_ rfl)) rfl))
      (Prod.ext hmWc (Prod.ext (Prod.ext hbGr (Prod.ext hbGv rfl))
        (Prod.ext
          (Prod.ext rfl (Prod.ext hs0Wd (Prod.ext hs0Wv (Prod.ext rfl (Prod.ext hs0Bv rfl)))))
        (Prod.ext ?_ rfl))))
    · have hTh (t : AxiThreadSlot.qtype.interp) (h : qget(t.count) = 0#5) :
          t = (qget(t.id), qget(t.m), 0#5, ()) := Prod.ext rfl (Prod.ext rfl (Prod.ext h rfl))
      rw [hTh _ ht0c, hTh _ ht1c]; rfl
    · rw [hM _ (hMs ⟨0, by decide⟩), hM _ (hMs ⟨1, by decide⟩), hM _ (hMs ⟨2, by decide⟩)]; rfl
  rcases hWr0 with ⟨cMSel, t0id, t0m, t1id, t1m, s0Ws, bGe, bMk, s0Bid,
    ws0, ge0, sr0, wsr0, p0a, mp0, tp0, ws1, ge1, sr1, wsr1, p1a, mp1, tp1,
    ws2, ge2, sr2, wsr2, p2a, mp2, tp2, rfl⟩
  have hPh := cbWr_phases isM1 aId aL aU wU t0id t1id ws0 ws1 ws2 ge0 ge1 ge2 sr0 sr1 sr2
    wsr0 wsr1 wsr2 aAddr wData aSz aB aC aQ wStrb aP hDec cMSel t0m t1m s0Ws bGe bMk s0Bid
    p0a p1a p2a mp0 mp1 mp2 tp0 tp1 tp2 pOth p2 hPO hP2
  exact ⟨_, _, _, _, _, _, _,
    wr_m2IdleInv_if isM1 t1m aId t1id s0Bid ws0 ws1 ws2
      (mkAddrPay (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ()) aId)
      (wData, wStrb, 1#1, ()) tp0 tp1 tp2,
    fun pA h1 h2 => (hPh.1 pA h1 h2).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_mkM3d_valid isM1⟩,
    fun pA h1 => (hPh.2.1 pA h1).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_mkM3d_valid isM1⟩,
    fun pA h1 => (hPh.2.2.1 pA h1).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_mkM3d_valid isM1⟩,
    fun pA h1 h2 => (hPh.2.2.2.1 pA h1 h2).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_m3vA isM1⟩,
    fun pA h1 h2 => (hPh.2.2.2.2.1 pA h1 h2).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_m3vW isM1⟩,
    fun pA h1 => (hPh.2.2.2.2.2.1 pA h1).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_mkM3d_valid isM1⟩,
    fun pA h1 => (hPh.2.2.2.2.2.2.1 pA h1).elim fun sB h =>
      ⟨sB, _, _, _, h.1, qvec3Get_mkM3d_valid isM1, qvec3Get_z3_eq isM1⟩,
    fun pA h1 h2 => ⟨_, _, _, hPh.2.2.2.2.2.2.2 pA h1 h2,
      qvec3Get_mkM3d_valid isM1, qvec3Get_sel1_eq isM1⟩⟩
private def AdWrTrace (isM1 : Bool) (ad0 : AdapterWrState.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (adA1 : AdapterWrState.qtype.interp) : Prop :=
  let adB := mkAdWr 1#2 qget(sAw.id) qget(sAw.addr) 0#8 qget(sAw.size) 1#1 1#1 0#1 1#1
    qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 qget(sAw.addr) qget(sAw.prot) 1#1
    qget(ad0.mW.data) qget(ad0.mW.strb) 0#1 0#1
  let adW (st fX awR bid br bV awV wV mBr) := mkAdWr st qget(sAw.id)
    (qget(sAw.addr) + burstInc qget(sAw.size)) 0xFF#8 qget(sAw.size) 0#1 fX awR 0#1 bid br bV
    qget(sAw.addr) qget(sAw.prot) awV qget(sW.payload.data) qget(sW.payload.strb) wV mBr
  let adC := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1
    (if isM1 then 1#1 else 0#1) 1#1 0#1
  let adD0 := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 0#1 0#1 0#1
  let adE := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 0#1 0#1 1#1
  let adF := adW 0#2 0#1 1#1 qget(sAw.id) 0#2 1#1 0#1 0#1 0#1
  let adG := adW 0#2 1#1 1#1 qget(sAw.id) 0#2 1#1 0#1 0#1 0#1
  let adH := adW 0#2 1#1 1#1 qget(sAw.id) 0#2 0#1 0#1 0#1 0#1
  (qget(adA1.mAw) = qget(ad0.mAw) ∧ qget(adA1.mW) = qget(ad0.mW) ∧ qget(adA1.mBready) = 0#1) ∧
  (qget((adWrToCb ad0) .wready) = 0#1 ∧ qget((adWrToCb ad0) .bvalid) = 0#1 ∧
   qget((adWrToCb adA1) .awready) = 1#1 ∧ qget((adWrToCb adA1) .bvalid) = 0#1 ∧
   qget((adWrToCb adB) .wready) = 1#1 ∧ qget((adWrToCb adB) .bvalid) = 0#1 ∧
   qget((adWrToCb adC) .bvalid) = 0#1 ∧ qget((adWrToCb adD0) .bvalid) = 0#1 ∧
   qget((adWrToCb adE) .bvalid) = 0#1 ∧ qget((adWrToCb adF) .bvalid) = 1#1 ∧
   qget((adWrToCb adG) .bvalid) = 1#1 ∧ qget((adWrToCb adG) .bid) = qget(sAw.id)) ∧
  (∀ {sA' : AxiAdapterAddrChan.qtype.interp} {sW' sB mA mW mB}, qget(sA'.valid) = 0#1 →
    stepAdWrFn 0#1 sA' sW' sB mA mW mB ad0 = adA1 ∧
    stepAdWrFn 0#1 sA' sW' sB mA mW mB adA1 = adA1) ∧
  (∀ {sW' sB mA mW mB},
    stepAdWrFn 0#1 (cbAddrToAd (mkAddrPay sAw qget(sAw.id), 0#1, 1#1, ())) sW' sB mA mW mB adA1 =
      adB) ∧
  (∀ {sA' sB mW mB},
    stepAdWrFn 0#1 sA' (cbWToAd (qget(sW.payload), 0#1, 1#1, ())) sB
      (if isM1 then 0#1 else 1#1) mW mB adB = adC) ∧
  (∀ (sA' : AxiAdapterAddrChan.qtype.interp) (sW' : AxiAdapterWChan.qtype.interp) (sB mA : BitVec 1)
      (mB : AxiLiteB.qtype.interp), isM1 = false →
    stepAdWrFn 0#1 sA' sW' sB mA 1#1 mB adC = adE) ∧
  (∀ (sA' : AxiAdapterAddrChan.qtype.interp) (sW' : AxiAdapterWChan.qtype.interp) (sB : BitVec 1)
      (mB : AxiLiteB.qtype.interp), isM1 = true →
    stepAdWrFn 0#1 sA' sW' sB 1#1 1#1 mB adC = adD0) ∧
  (∀ (sA' : AxiAdapterAddrChan.qtype.interp) (sW' : AxiAdapterWChan.qtype.interp)
      (sB mA mW : BitVec 1) (mB : AxiLiteB.qtype.interp),
    stepAdWrFn 0#1 sA' sW' sB mA mW mB adD0 = adE) ∧
  (∀ {sA' sW' sB mA mW},
    stepAdWrFn 0#1 sA' sW' sB mA mW (0#2, 1#1, ()) adE = adF) ∧
  (∀ {sA' : AxiAdapterAddrChan.qtype.interp} {sW' mA mW mB}, qget(sA'.valid) = 0#1 →
    stepAdWrFn 0#1 sA' sW' 0#1 mA mW mB adF = adG ∧
    stepAdWrFn 0#1 sA' sW' 1#1 mA mW mB adG = adH) ∧
  (AdapterWrIdleInv adH ∧ qget(adB.mAw.valid) = 1#1 ∧ qget(adB.mAw.addr) = qget(sAw.addr) ∧
   qget(adC.mW.valid) = 1#1 ∧ qget(adC.mW.data) = qget(sW.payload.data) ∧
   qget(adC.mW.strb) = qget(sW.payload.strb) ∧ qget(adE.mBready) = 1#1)
private theorem adapterWr_idle_steps (isM1 : Bool) (ad0 : AdapterWrState.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (hAd : AdapterWrIdleInv ad0) (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8)
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1) :
    ∃ adA1, AdWrTrace isM1 ad0 sAw sW adA1 := by
  rcases ad0 with ⟨aSt, id0, addr0, b0, bSz0, bA0, fX0, ⟨awR0, wR0, bid0, br0, bV0, ⟨⟩⟩,
                   ⟨awA0, awP0, awV0, ⟨⟩⟩, ⟨wD0, wS0, wV0, ⟨⟩⟩, mBr0, ⟨⟩⟩
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases sW with ⟨⟨wData, wStrb, wLast, ⟨⟩⟩, wU, wVal, ⟨⟩⟩
  rcases hAd with ⟨haSt, hawR0, hwR0, hbV0, hawV0, hwV0, hmBr0⟩
  dsimp only [AdapterWrFsm.toQ, AdapterWrFsm.idle, QPath.get, QPath.plug,
    QType.structGetAt] at haSt hawR0 hwR0 hbV0 hawV0 hwV0 hmBr0 hAwV hLen hWV hWL
  subst haSt hawR0 hwR0 hbV0 hawV0 hwV0 hmBr0 hAwV hLen hWV hWL
  let adA1 := mkAdWr 0#2 id0 addr0 b0 bSz0 bA0 1#1 1#1 0#1 bid0 br0 0#1 awA0 awP0 0#1
    wD0 wS0 0#1 0#1
  refine ⟨adA1, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => ⟨adapterWr_steps.1 rfl h, adapterWr_steps.1 rfl h⟩,
    adapterWr_steps.2.1 rfl,
    (adapterWr_steps.2.2.1 rfl).trans
      (congrArg (fun x => mkAdWr 3#2 aId (aAddr + burstInc aSz) 0xFF#8 aSz 0#1 1#1 0#1 0#1
        bid0 br0 0#1 aAddr aP x wData wStrb 1#1 0#1) (ofBool_if_isM1 isM1)),
    fun _ _ _ _ _ hm => by subst hm; exact adapterWr_steps.2.2.2.1 rfl,
    fun _ _ _ _ hm => by subst hm; exact adapterWr_steps.2.2.2.2.1 rfl,
    fun _ _ _ _ _ _ => adapterWr_steps.2.2.2.2.2.1 rfl,
    adapterWr_steps.2.2.2.2.2.2.1 rfl,
    fun h => ⟨adapterWr_steps.2.2.2.2.2.2.2 rfl h, adapterWr_steps.2.2.2.2.2.2.2 rfl h⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
private noncomputable def stepAxilWrGen {S T : Type} (isM1 : Bool)
    (pOth p2 : AxiMasterWrIn.qtype.interp)
    (slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (st : CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) :
    (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) ×
    CrossbarWrOut.qtype.interp × T :=
  let (cb, ad, sl) := st
  let ps := if isM1 then qv3 pOth (adWrToCb ad) p2 else qv3 (adWrToCb ad) pOth p2
  let cbRes := stepCrossbarWrFn cb 0#1 sAw sW 1#1 (ps, ())
  let slOut := slaveStep ad sl; let idx : Fin 3 := if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let adNext := stepAdWrFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAw.ports) idx))
    (cbWToAd (qvec3Get qget(cbRes.2 .mWb.w) idx)) (qvec3Get qget(cbRes.2 .mWb.bready) idx)
    slOut.2.1 slOut.2.2.1 slOut.2.2.2.1 ad
  ((cbRes.1, adNext, slOut.1), cbRes.2, slOut.2.2.2.2)
private theorem stepAxilWrGen_step {S T O : Type} {isM1 : Bool}
    {pOth p2 : AxiMasterWrIn.qtype.interp}
    {slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T}
    {mkO : CrossbarWrOut.qtype.interp → T → O} {outOf : O → CrossbarWrOut.qtype.interp}
    {txnOf : O → T} (hOut : ∀ o t, outOf (mkO o t) = o) (hTxn : ∀ o t, txnOf (mkO o t) = t)
    {sAw : AxiSlaveAddrChan.qtype.interp} {sW : AxiWChan.qtype.interp}
    {f : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) →
         (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O}
    (hf : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sAw sW st
                f st = (r.1, mkO r.2.1 r.2.2))
    {cPrev cCur : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O}
    {cb cb' ad ad' sl sl' awr wr sB aps wps br mAwr mWr mB t}
    (hPrev : cPrev.1 = (cb, ad, sl)) (hCur : cCur = f cPrev.1)
    (hCb : stepCrossbarWrFn cb 0#1 sAw sW 1#1
      (if isM1 then qv3 pOth (adWrToCb ad) p2 else qv3 (adWrToCb ad) pOth p2, ()) =
      (cb', (awr, wr, sB, (aps, ()), (wps, br, ()), ())))
    (hSl : slaveStep ad sl = (sl', mAwr, mWr, mB, t))
    (hAd : stepAdWrFn 0#1
      (cbAddrToAd (qvec3Get aps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (cbWToAd (qvec3Get wps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (qvec3Get br (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) mAwr mWr mB ad = ad') :
    cCur.1 = (cb', ad', sl') ∧ txnOf cCur.2 = t ∧
    outOf cCur.2 = (awr, wr, sB, (aps, ()), (wps, br, ()), ()) := by
  have heq : cCur = ((cb', ad', sl'), mkO (awr, wr, sB, (aps, ()), (wps, br, ()), ()) t) := by
    rw [hCur, hPrev, hf]; dsimp only [stepAxilWrGen]; rw [hCb, hSl]
    exact congrArg (fun x => ((cb', x, sl'), mkO (awr, wr, sB, (aps, ()), (wps, br, ()), ()) t)) hAd
  rw [heq]; exact ⟨rfl, hTxn _ _, hOut _ _⟩
private def WrEngineRes {S T O : Type} (isM1 : Bool)
    (outOf : O → CrossbarWrOut.qtype.interp) (txnOf : O → T)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (s4 s5 s6 s9 : S) (t0 t1 t2 t3 t4 t5 t5b t6 t7 t8 : T)
    (c0 c1 c2 c3 c4 c5 cm cb0 cb1 cb2 :
      (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O) : Prop :=
  (txnOf c0.2 = t0 ∧ txnOf c1.2 = t1 ∧ txnOf c2.2 = t2 ∧ txnOf c3.2 = t3 ∧
   txnOf c4.2 = t4 ∧ txnOf c5.2 = t5 ∧
   (isM1 = true → txnOf cm.2 = t5b) ∧ txnOf cb0.2 = t6 ∧ txnOf cb1.2 = t7 ∧ txnOf cb2.2 = t8) ∧
  (qget((outOf c3.2) .sAwready) = 1#1 ∧ qget((outOf c3.2) .sWready) = 1#1 ∧
   qget(c3.1.2.1 .mAw.valid) = 1#1 ∧ qget(c3.1.2.1 .mAw.addr) = qget(sAw.addr) ∧ c3.1.2.2 = s4 ∧
   qget(c4.1.2.1 .mW.valid) = 1#1 ∧ qget(c4.1.2.1 .mW.data) = qget(sW.payload.data) ∧
   qget(c4.1.2.1 .mW.strb) = qget(sW.payload.strb) ∧ c4.1.2.2 = s5 ∧
   qget(cm.1.2.1 .mBready) = 1#1 ∧ cm.1.2.2 = s6) ∧
  (qget((outOf cb2.2) .sB.valid) = 1#1 ∧ qget((outOf cb2.2) .sB.resp) = AxiResp.okay.toQ ∧
   qget((outOf cb2.2) .sB.id) = qget(sAw.id) ∧ cb2.1.2.2 = s9 ∧
   CrossbarWrM2IdleInv cb2.1.1 ∧ AdapterWrIdleInv cb2.1.2.1 ∧ AdapterWrStateIsArch cb2.1.2.1)
private theorem stepAxilWrGen_step_ex {S T O : Type} {isM1 : Bool}
    {pOth p2 : AxiMasterWrIn.qtype.interp}
    {slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T}
    {mkO : CrossbarWrOut.qtype.interp → T → O} {outOf : O → CrossbarWrOut.qtype.interp}
    {txnOf : O → T} (hOut : ∀ o t, outOf (mkO o t) = o) (hTxn : ∀ o t, txnOf (mkO o t) = t)
    {sAw : AxiSlaveAddrChan.qtype.interp} {sW : AxiWChan.qtype.interp}
    {f : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) →
         (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O}
    (hf : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sAw sW st
                f st = (r.1, mkO r.2.1 r.2.2))
    {cPrev cCur : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O}
    {cb cb' ad ad' sl sl' awr wr t}
    {P : (AxiAddrChan.qtype.array 3).interp → (AxiWChan.qtype.array 3).interp →
      ((QType.bits 1).array 3).interp → Prop}
    {Q : BitVec 1 → BitVec 1 → AxiLiteB.qtype.interp → Prop}
    (hPrev : cPrev.1 = (cb, ad, sl)) (hCur : cCur = f cPrev.1)
    (hCb : ∃ sB aps wps br, stepCrossbarWrFn cb 0#1 sAw sW 1#1
      (if isM1 then qv3 pOth (adWrToCb ad) p2 else qv3 (adWrToCb ad) pOth p2, ()) =
      (cb', (awr, wr, sB, (aps, ()), (wps, br, ()), ())) ∧ P aps wps br)
    (hSl : ∃ mAwr mWr mB, slaveStep ad sl = (sl', mAwr, mWr, mB, t) ∧ Q mAwr mWr mB)
    (hAd : ∀ aps wps br mAwr mWr mB, P aps wps br → Q mAwr mWr mB → stepAdWrFn 0#1
      (cbAddrToAd (qvec3Get aps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (cbWToAd (qvec3Get wps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (qvec3Get br (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) mAwr mWr mB ad = ad') :
    cCur.1 = (cb', ad', sl') ∧ txnOf cCur.2 = t ∧
    qget((outOf cCur.2) .sAwready) = awr ∧ qget((outOf cCur.2) .sWready) = wr := by
  rcases hCb with ⟨sB, aps, wps, br, hCbE, hP⟩
  rcases hSl with ⟨mAwr, mWr, mB, hSlE, hQ⟩
  have h := stepAxilWrGen_step hOut hTxn hf hPrev hCur hCbE hSlE (hAd aps wps br mAwr mWr mB hP hQ)
  exact ⟨h.1, h.2.1, congrArg (fun _x : CrossbarWrOut.qtype.interp => qget(_x.sAwready)) h.2.2,
    congrArg (fun _x : CrossbarWrOut.qtype.interp => qget(_x.sWready)) h.2.2⟩
private theorem axilite_wr_engine {S T O : Type} (isM1 : Bool)
    (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (pOth p2 : AxiMasterWrIn.qtype.interp)
    (slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T)
    (mkO : CrossbarWrOut.qtype.interp → T → O) (outOf : O → CrossbarWrOut.qtype.interp)
    (txnOf : O → T) (hOut : ∀ o t, outOf (mkO o t) = o) (hTxn : ∀ o t, txnOf (mkO o t) = t)
    (fA fI : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) →
             (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O)
    (hfA : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sAw sW st
                 fA st = (r.1, mkO r.2.1 r.2.2))
    (hfI : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep
                   (qupd(sAw with valid := 0#1)) (qupd(sW with valid := 0#1)) st
                 fI st = (r.1, mkO r.2.1 r.2.2))
    (s0 s1 s2 s3 s4 s5 s5b s6 s7 s8 s9 : S) (t0 t1 t2 t3 t4 t5 t5b t6 t7 t8 : T)
    (hCb : CrossbarWrM2IdleInv wr0) (hAd : AdapterWrIdleInv ad0)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8)
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hDec : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (qget(sAw.addr).extractLsb' 28 4))).interp =
      (1#1, if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ))
    (hPO : qget(pOth.bvalid) = 0#1) (hP2 : qget(p2.bvalid) = 0#1) :
    let same0 (ad : AdapterWrState.qtype.interp) (s s' : S) (t : T) :=
      qget(ad.mAw) = qget(ad0.mAw) → qget(ad.mW) = qget(ad0.mW) → qget(ad.mBready) = 0#1 →
        ∃ a w b, slaveStep ad s = (s', a, w, b, t)
    let adW (st fX awR bid br bV awV wV mBr) := mkAdWr st qget(sAw.id)
      (qget(sAw.addr) + burstInc qget(sAw.size)) 0xFF#8 qget(sAw.size) 0#1 fX awR 0#1 bid br bV
      qget(sAw.addr) qget(sAw.prot) awV qget(sW.payload.data) qget(sW.payload.strb) wV mBr
    (∃ a w b, slaveStep ad0 s0 = (s1, a, w, b, t0)) →
    (∀ ad, same0 ad s1 s2 t1) → (∀ ad, same0 ad s2 s3 t2) → (∀ ad, same0 ad s3 s4 t3) →
    (∃ w b, slaveStep (mkAdWr 1#2 qget(sAw.id) qget(sAw.addr) 0#8 qget(sAw.size) 1#1 1#1 0#1 1#1
      qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 qget(sAw.addr) qget(sAw.prot) 1#1
      qget(ad0.mW.data) qget(ad0.mW.strb) 0#1 0#1) s4 = (s5, if isM1 then 0#1 else 1#1, w, b, t4)) →
    (let adC := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1
       (if isM1 then 1#1 else 0#1) 1#1 0#1
     if isM1 then ∃ b, slaveStep adC s5 = (s5b, 1#1, 1#1, b, t5)
     else ∃ a b, slaveStep adC s5 = (s6, a, 1#1, b, t5)) →
    (isM1 = true → ∃ a w b, slaveStep (adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp)
      0#1 0#1 0#1 0#1) s5b = (s6, a, w, b, t5b)) →
    (∃ a w, slaveStep (adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 0#1 0#1 1#1)
      s6 = (s7, a, w, (0#2, 1#1, ()), t6)) →
    (∀ fX, let adF := adW 0#2 fX 1#1 qget(sAw.id) 0#2 1#1 0#1 0#1 0#1
      (fX = 0#1 → ∃ a w b, slaveStep adF s7 = (s8, a, w, b, t7)) ∧
      (fX = 1#1 → ∃ a w b, slaveStep adF s8 = (s9, a, w, b, t8))) →
    ∀ (c0 c1 c2 c3 c4 c5 cm cb0 cb1 cb2 :
        (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O),
    c0 = fA (wr0, ad0, s0) → c1 = fA c0.1 → c2 = fA c1.1 → c3 = fA c2.1 →
    c4 = fI c3.1 → c5 = fI c4.1 → cm = (if isM1 then fI c5.1 else c5) →
    cb0 = fI cm.1 → cb1 = fI cb0.1 → cb2 = fI cb1.1 →
    WrEngineRes isM1 outOf txnOf sAw sW s4 s5 s6 s9 t0 t1 t2 t3 t4 t5 t5b t6 t7 t8
      c0 c1 c2 c3 c4 c5 cm cb0 cb1 cb2 := by
  intro same0 adW hS0 hS1 hS2 hS3 hS4 hS5 hS5b hS6 hS7 c0 c1 c2 c3 c4 c5 cm cb0 cb1 cb2
    ec0 ec1 ec2 ec3 ec4 ec5 ecm ecb0 ecb1 ecb2
  rcases cbWr_abstract_trace isM1 wr0 sAw sW pOth p2 hCb hAwV hLen hWV hWL hDec hPO hP2 with
    ⟨x1, x2, x3, x4, x5, x6, x7, tr⟩
  rcases adapterWr_idle_steps isM1 ad0 sAw sW hAd hAwV hLen hWV hWL with ⟨adA1, adT⟩
  let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  let adB := mkAdWr 1#2 qget(sAw.id) qget(sAw.addr) 0#8 qget(sAw.size) 1#1 1#1 0#1 1#1
    qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 qget(sAw.addr) qget(sAw.prot) 1#1
    qget(ad0.mW.data) qget(ad0.mW.strb) 0#1 0#1
  let adC := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1
    (if isM1 then 1#1 else 0#1) 1#1 0#1
  let adD0 := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 0#1 0#1 0#1
  let adE := adW 3#2 1#1 0#1 qget(ad0.sOut.bid) qget(ad0.sOut.bresp) 0#1 0#1 0#1 1#1
  let adF := adW 0#2 0#1 1#1 qget(sAw.id) 0#2 1#1 0#1 0#1 0#1
  let adG := adW 0#2 1#1 1#1 qget(sAw.id) 0#2 1#1 0#1 0#1 0#1
  let adH := adW 0#2 1#1 1#1 qget(sAw.id) 0#2 0#1 0#1 0#1 0#1
  have stA := @stepAxilWrGen_step_ex _ _ _ isM1 pOth p2 slaveStep mkO outOf txnOf hOut hTxn
    sAw sW fA hfA
  have stI := @stepAxilWrGen_step_ex _ _ _ isM1 pOth p2 slaveStep mkO outOf txnOf hOut hTxn
    sI sWI fI hfI
  have ex3 : ∀ {s s' t ad}, (∃ a w b, slaveStep ad s = (s', a, w, b, t)) →
      ∃ a w b, slaveStep ad s = (s', a, w, b, t) ∧ True :=
    fun h => h.elim fun a ha => ha.elim fun w hw => hw.elim fun b hb => ⟨a, w, b, hb, trivial⟩
  have hCbP := adT.2.1; have hAdS := adT.2.2
  have hc0 := stA (cPrev := ((wr0, ad0, s0), c0.2)) rfl ec0
    (tr.2.1 (adWrToCb ad0) hCbP.1 hCbP.2.1) (ex3 hS0)
    (fun _ _ _ _ _ _ hv _ => (hAdS.1 hv).1)
  have hc1 := stA hc0.1 ec1 (tr.2.2.1 (adWrToCb adA1) hCbP.2.2.2.1)
    (ex3 (hS1 adA1 adT.1.1 adT.1.2.1 adT.1.2.2)) (fun _ _ _ _ _ _ hv _ => (hAdS.1 hv).2)
  have hc2 := stA hc1.1 ec2 (tr.2.2.2.1 (adWrToCb adA1) hCbP.2.2.2.1)
    (ex3 (hS2 adA1 adT.1.1 adT.1.2.1 adT.1.2.2)) (fun _ _ _ _ _ _ hv _ => (hAdS.1 hv).2)
  have hc3 := stA (ad' := adB) hc2.1 ec3
    (tr.2.2.2.2.1 (adWrToCb adA1) hCbP.2.2.1 hCbP.2.2.2.1)
    (ex3 (hS3 adA1 adT.1.1 adT.1.2.1 adT.1.2.2))
    (fun _ _ _ _ _ _ hv _ => by rw [hv]; exact hAdS.2.1)
  have hc4 := stI (ad' := adC) (Q := fun a _ _ => a = if isM1 then 0#1 else 1#1)
    hc3.1 ec4 (tr.2.2.2.2.2.1 (adWrToCb adB) hCbP.2.2.2.2.1 hCbP.2.2.2.2.2.1)
    (hS4.elim fun w hw => hw.elim fun b hb => ⟨_, w, b, hb, rfl⟩)
    (fun _ _ _ _ _ _ hv ha => by rw [hv, ha]; exact hAdS.2.2.1)
  have hMid : txnOf c5.2 = t5 ∧ (isM1 = true → txnOf cm.2 = t5b) ∧ cm.1 = (x5, adE, s6) := by
    have h4st := hc4.1; have h5c := tr.2.2.2.2.2.2.1 (adWrToCb adC) hCbP.2.2.2.2.2.2.1
    have h5d := tr.2.2.2.2.2.2.1 (adWrToCb adD0) hCbP.2.2.2.2.2.2.2.1
    have hM0 := hAdS.2.2.2.1; have hM1 := hAdS.2.2.2.2.1; have hM1b := hAdS.2.2.2.2.2.1
    clear tr adT hCbP hAdS hc0 hc1 hc2 hc3 hc4 ec0 ec1 ec2 ec3 ec4 ecb0 ecb1 ecb2 hS0 hS1 hS2
      hS3 hS4 hS6 hS7 hCb hAd hAwV hLen hWV hWL hDec hPO hP2
    cases isM1
    · dsimp only [Bool.false_eq_true, ↓reduceIte] at hS5 hfI ecm adC h4st h5c hM0
      have hc5 := stepAxilWrGen_step_ex (Q := fun _ w _ => w = 1#1) hOut hTxn hfI h4st ec5 h5c
        (hS5.elim fun a ha => ha.elim fun b hb => ⟨a, 1#1, b, hb, rfl⟩)
        (fun _ _ _ _ _ _ _ hw => by rw [hw]; exact hM0 _ _ _ _ _ rfl)
      exact ⟨hc5.2.1, (fun h => by cases h), ecm.symm ▸ hc5.1⟩
    · dsimp only [↓reduceIte] at hS5 hfI ecm adC h4st h5c h5d hM1
      have hc5 := stepAxilWrGen_step_ex (Q := fun a w _ => a = 1#1 ∧ w = 1#1) hOut hTxn hfI h4st
        ec5 h5c (hS5.elim fun b hb => ⟨1#1, 1#1, b, hb, rfl, rfl⟩)
        (fun _ _ _ _ _ _ _ h => by rw [h.1, h.2]; exact hM1 _ _ _ _ rfl)
      have hcm := stepAxilWrGen_step_ex hOut hTxn hfI hc5.1 ecm h5d (ex3 (hS5b rfl))
        (fun _ _ _ _ _ _ _ _ => hM1b _ _ _ _ _ _)
      exact ⟨hc5.2.1, fun _ => hcm.2.1, hcm.1⟩
  have hcb0 := stI (ad' := adF) (Q := fun _ _ b => b = (0#2, 1#1, ()))
    hMid.2.2 ecb0 (tr.2.2.2.2.2.2.1 (adWrToCb adE) hCbP.2.2.2.2.2.2.2.2.1)
    (hS6.elim fun a ha => ha.elim fun w hw => ⟨a, w, (0#2, 1#1, ()), hw, rfl⟩)
    (fun _ _ _ _ _ _ _ hb => by rw [hb]; exact hAdS.2.2.2.2.2.2.1)
  have hcb1 := stI (ad' := adG) hcb0.1 ecb1
    (tr.2.2.2.2.2.2.2.1 (adWrToCb adF) hCbP.2.2.2.2.2.2.2.2.2.1) (ex3 ((hS7 0#1).1 rfl))
    (fun _ _ _ _ _ _ h _ => by rw [h.2]; exact (hAdS.2.2.2.2.2.2.2.1 h.1).1)
  have hcb2 : cb2.1 = (x7, adH, s9) ∧ txnOf cb2.2 = t8 ∧
      qget((outOf cb2.2) .sB.valid) = 1#1 ∧ qget((outOf cb2.2) .sB.resp) = AxiResp.okay.toQ ∧
      qget((outOf cb2.2) .sB.id) = qget(sAw.id) := by
    rcases tr.2.2.2.2.2.2.2.2 (adWrToCb adG) hCbP.2.2.2.2.2.2.2.2.2.2.1
      hCbP.2.2.2.2.2.2.2.2.2.2.2 with ⟨aps, wps, br, h8g, hv8, hb8⟩
    rcases (hS7 1#1).2 rfl with ⟨mA8, mW8, mB8, hs8⟩
    have h := stepAxilWrGen_step (ad' := adH) hOut hTxn hfI hcb1.1 ecb2 h8g hs8
      (by rw [hb8]; exact (hAdS.2.2.2.2.2.2.2.1 hv8).2)
    exact ⟨h.1, h.2.1, congrArg (fun _x : CrossbarWrOut.qtype.interp => qget(_x.sB.valid)) h.2.2,
      congrArg (fun _x : CrossbarWrOut.qtype.interp => qget(_x.sB.resp)) h.2.2,
      congrArg (fun _x : CrossbarWrOut.qtype.interp => qget(_x.sB.id)) h.2.2⟩
  have hEnd := hAdS.2.2.2.2.2.2.2.2
  have hbc := congrArg Prod.fst hcb2.1
  have h3a := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hc3.1
  have h4a := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hc4.1
  have hma := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hMid.2.2
  have hba := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hcb2.1
  have cA := fun {β} (f : AdapterWrState.qtype.interp → β) {x y} (h : x = y) => congrArg f h
  exact ⟨⟨hc0.2.1, hc1.2.1, hc2.2.1, hc3.2.1, hc4.2.1, hMid.1, hMid.2.1, hcb0.2.1, hcb1.2.1,
    hcb2.2.1⟩,
    ⟨hc3.2.2.1, hc3.2.2.2,
     (cA (fun _x => qget(_x.mAw.valid)) h3a).trans hEnd.2.1,
     (cA (fun _x => qget(_x.mAw.addr)) h3a).trans hEnd.2.2.1,
     congrArg (fun x => x.2.2) hc3.1,
     (cA (fun _x => qget(_x.mW.valid)) h4a).trans hEnd.2.2.2.1,
     (cA (fun _x => qget(_x.mW.data)) h4a).trans hEnd.2.2.2.2.1,
     (cA (fun _x => qget(_x.mW.strb)) h4a).trans hEnd.2.2.2.2.2.1,
     congrArg (fun x => x.2.2) hc4.1,
     (cA (fun _x => qget(_x.mBready)) hma).trans hEnd.2.2.2.2.2.2,
     congrArg (fun x => x.2.2) hMid.2.2⟩,
    ⟨hcb2.2.2.1, hcb2.2.2.2.1, hcb2.2.2.2.2, congrArg (fun x => x.2.2) hcb2.1, hbc ▸ tr.1,
     Eq.mp (congrArg AdapterWrIdleInv hba.symm) hEnd.1,
     Eq.mp (congrArg AdapterWrStateIsArch hba.symm) hEnd.1.to_isArch⟩⟩
/-- **Exact 9-Cycle M0 (`p_axi_*`) AXI4-Lite Write Round-Trip (`<= std3`):** Cycle 3 accepts AW+W,
Cycle 4 handshakes `p_axi_aw`, Cycle 5 commits `applyStrb32`, Cycle 6 `p_axi_b`, Cycle 8 `sB`. -/
public theorem qAxiCrossbar_m0_axilite_write_roundtrip
    (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sW : AxiWChan.qtype.interp) (p1 p2 : AxiMasterWrIn.qtype.interp)
    (hCb : CrossbarWrM2IdleInv wr0) (hAd : AdapterWrIdleInv ad0)
    (hExt : ext0.awPending = false ∧ ext0.wPending = false ∧ ext0.bValid = 0#1 ∧ ext0.rValid = 0#1)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8) (hM0 : InM0Addr qget(sAw.addr))
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hP1 : qget(p1.bvalid) = 0#1) (hP2 : qget(p2.bvalid) = 0#1) :
    let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
    let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
    let c0 := stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0); let c1 := stepM0WrSys p1 p2 sAw sW c0.1
    let c2 := stepM0WrSys p1 p2 sAw sW c1.1; let c3 := stepM0WrSys p1 p2 sAw sW c2.1
    let c4 := stepM0WrSys p1 p2 sAwI sWI c3.1; let c5 := stepM0WrSys p1 p2 sAwI sWI c4.1
    let c6 := stepM0WrSys p1 p2 sAwI sWI c5.1; let c7 := stepM0WrSys p1 p2 sAwI sWI c6.1
    let c8 := stepM0WrSys p1 p2 sAwI sWI c7.1
    qget(c3.2 .sAwready) = 1#1 ∧ qget(c3.2 .sWready) = 1#1 ∧
    qget(c3.1.2.1 .mAw.valid) = 1#1 ∧ qget(c3.1.2.1 .mAw.addr) = qget(sAw.addr) ∧
    qget((c3.1.2.2.pAxiRsp) .awready) = 1#1 ∧
    qget(c4.1.2.1 .mW.valid) = 1#1 ∧ qget(c4.1.2.1 .mW.data) = qget(sW.payload.data) ∧
    qget(c4.1.2.1 .mW.strb) = qget(sW.payload.strb) ∧ qget((c4.1.2.2.pAxiRsp) .wready) = 1#1 ∧
    qget(c5.1.2.1 .mBready) = 1#1 ∧ qget((c5.1.2.2.pAxiRsp) .b.valid) = 1#1 ∧
    qget(c8.2 .sB.valid) = 1#1 ∧ qget(c8.2 .sB.resp) = AxiResp.okay.toQ ∧
    qget(c8.2 .sB.id) = qget(sAw.id) ∧ c8.1.2.2.regs = (fun a => if a == wordAlign32 qget(sAw.addr)
      then applyStrb32 (ext0.regs a) qget(sW.payload.data) qget(sW.payload.strb) else ext0.regs a) ∧
    c8.1.2.2.awPending = false ∧ c8.1.2.2.wPending = false ∧
    c8.1.2.2.bValid = 0#1 ∧ c8.1.2.2.rValid = 0#1 ∧ c8.1.2.2.m0Log =
      m0WriteEvent qget(sAw.addr) qget(sW.payload.data) qget(sW.payload.strb) :: ext0.m0Log ∧
    CrossbarWrM2IdleInv c8.1.1 ∧ AdapterWrIdleInv c8.1.2.1 ∧ AdapterWrStateIsArch c8.1.2.1 := by
  let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  suffices hMain : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 k8 :
      (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × ExtSocPeriphsState) ×
        CrossbarWrOut.qtype.interp),
      k0 = stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0) → k1 = stepM0WrSys p1 p2 sAw sW k0.1 →
      k2 = stepM0WrSys p1 p2 sAw sW k1.1 → k3 = stepM0WrSys p1 p2 sAw sW k2.1 →
      k4 = stepM0WrSys p1 p2 sAwI sWI k3.1 → k5 = stepM0WrSys p1 p2 sAwI sWI k4.1 →
      k6 = stepM0WrSys p1 p2 sAwI sWI k5.1 → k7 = stepM0WrSys p1 p2 sAwI sWI k6.1 →
      k8 = stepM0WrSys p1 p2 sAwI sWI k7.1 →
      qget(k3.2 .sAwready) = 1#1 ∧ qget(k3.2 .sWready) = 1#1 ∧
      qget(k3.1.2.1 .mAw.valid) = 1#1 ∧ qget(k3.1.2.1 .mAw.addr) = qget(sAw.addr) ∧
      qget((k3.1.2.2.pAxiRsp) .awready) = 1#1 ∧
      qget(k4.1.2.1 .mW.valid) = 1#1 ∧ qget(k4.1.2.1 .mW.data) = qget(sW.payload.data) ∧
      qget(k4.1.2.1 .mW.strb) = qget(sW.payload.strb) ∧ qget((k4.1.2.2.pAxiRsp) .wready) = 1#1 ∧
      qget(k5.1.2.1 .mBready) = 1#1 ∧ qget((k5.1.2.2.pAxiRsp) .b.valid) = 1#1 ∧
      qget(k8.2 .sB.valid) = 1#1 ∧ qget(k8.2 .sB.resp) = AxiResp.okay.toQ ∧
      qget(k8.2 .sB.id) = qget(sAw.id) ∧
      k8.1.2.2.regs = (fun a => if a == wordAlign32 qget(sAw.addr)
        then applyStrb32 (ext0.regs a) qget(sW.payload.data) qget(sW.payload.strb)
        else ext0.regs a) ∧
      k8.1.2.2.awPending = false ∧ k8.1.2.2.wPending = false ∧
      k8.1.2.2.bValid = 0#1 ∧ k8.1.2.2.rValid = 0#1 ∧ k8.1.2.2.m0Log =
        m0WriteEvent qget(sAw.addr) qget(sW.payload.data) qget(sW.payload.strb) :: ext0.m0Log ∧
      CrossbarWrM2IdleInv k8.1.1 ∧ AdapterWrIdleInv k8.1.2.1 ∧ AdapterWrStateIsArch k8.1.2.1 from
    hMain _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro k0 k1 k2 k3 k4 k5 k6 k7 k8 hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8
  let aAddr := qget(sAw.addr); let wData := qget(sW.payload.data)
  let wStrb := qget(sW.payload.strb)
  obtain ⟨_, _, hE0Idle, hE0Aw⟩ := (extStep_m0_cases ext0).1 hExt.1 hExt.2.1 hExt.2.2.1 hExt.2.2.2
  have hAwRdy0 : qget((ext0.pAxiRsp) .awready) = 1#1 := by
    dsimp only [ExtSocPeriphsState.pAxiRsp, QPath.get, QType.structGetAt]
    rw [hExt.1, hExt.2.2.1]; rfl
  let ext1 : ExtSocPeriphsState := { ext0 with awPending := true, awAddr := aAddr }
  let ext2 : ExtSocPeriphsState := { ext1 with
    regs := fun a => if a == wordAlign32 aAddr then applyStrb32 (ext0.regs a) wData wStrb
                     else ext0.regs a,
    awPending := false, wPending := false, wData := wData, wStrb := wStrb, bValid := 1#1,
    m0Log := m0WriteEvent aAddr wData wStrb :: ext0.m0Log }
  let ext3 : ExtSocPeriphsState := { ext2 with bValid := 0#1 }
  have hWRdy1 : qget((ext1.pAxiRsp) .wready) = 1#1 := by
    dsimp only [ext1, ExtSocPeriphsState.pAxiRsp, QPath.get, QType.structGetAt]
    rw [hExt.2.1, hExt.2.2.1]; rfl
  have hE1W := (extStep_m0_cases ext1).2.2.1 rfl hExt.2.1 hExt.2.2.1 hExt.2.2.2
  have hE2B := (extStep_m0_cases ext2).2.2.2 rfl rfl rfl hExt.2.2.2
  obtain ⟨_, _, hE3Idle, _⟩ := (extStep_m0_cases ext3).1 rfl rfl rfl hExt.2.2.2
  let slStep (ad : AdapterWrState.qtype.interp) (e : ExtSocPeriphsState) :=
    (e.step (m0WrCmd ad), qget((e.pAxiRsp) .awready), qget((e.pAxiRsp) .wready),
     qget((e.pAxiRsp) .b), ())
  have hIdleAd : ∀ (ad : AdapterWrState.qtype.interp), qget(ad.mAw.valid) = 0#1 →
      qget(ad.mW.valid) = 0#1 → ∃ a w b, slStep ad ext0 = (ext0, a, w, b, ()) := fun ad h1 h2 =>
    ⟨_, _, _, by
      have hCmd : m0WrCmd ad = mkExtCmd 0#1 qget(ad.mAw.addr) 0#1 qget(ad.mW.data) qget(ad.mW.strb)
          qget(ad.mBready) 0#1 0#32 0#1 := by dsimp only [m0WrCmd, mkExtCmd]; rw [h1, h2]
      dsimp only [slStep]; rw [hCmd, hE0Idle]⟩
  have hId3 (ad : AdapterWrState.qtype.interp) (hA : qget(ad.mAw) = qget(ad0.mAw))
      (hW : qget(ad.mW) = qget(ad0.mW)) (_ : qget(ad.mBready) = 0#1) :=
    hIdleAd ad ((congrArg (fun x : AxiLiteAddr.qtype.interp => qget(x.valid)) hA).trans
      hAd.2.2.2.2.1) ((congrArg (fun x : AxiLiteW.qtype.interp => qget(x.valid)) hW).trans
      hAd.2.2.2.2.2.1)
  have h3i : ∃ a w b, (ext3.step (mkExtCmd 0#1 aAddr 0#1 wData wStrb 0#1 0#1 0#32 0#1),
      qget((ext3.pAxiRsp) .awready), qget((ext3.pAxiRsp) .wready), qget((ext3.pAxiRsp) .b), ()) =
      (ext3, a, w, b, ()) := by rw [hE3Idle]; exact ⟨_, _, _, rfl⟩
  have hR :=
    axilite_wr_engine false wr0 ad0 sAw sW p1 p2 slStep
      (fun o (_ : Unit) => o) id (fun _ => ()) (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM0WrSys p1 p2 sAw sW) (stepM0WrSys p1 p2 sAwI sWI)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM0WrSys, stepAxilWrGen, slStep]; rfl)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM0WrSys, stepAxilWrGen, slStep]; rfl)
      ext0 ext0 ext0 ext0 ext0 ext1 ext1 ext2 ext3 ext3 ext3 () () () () () () () () () ()
      hCb hAd hAwV hLen hWV hWL (m0_top4_dec aAddr hM0) hP1 hP2
      (hIdleAd ad0 hAd.2.2.2.2.1 hAd.2.2.2.2.2.1) hId3 hId3 hId3
      (by change ∃ w b, (ext0.step (mkExtCmd 1#1 aAddr 0#1 qget(ad0.mW.data) qget(ad0.mW.strb) 0#1
            0#1 0#32 0#1), qget((ext0.pAxiRsp) .awready), _, _, ()) = (ext1, 1#1, w, b, ())
          rw [hAwRdy0, hE0Aw]; exact ⟨_, _, rfl⟩)
      (by intro _; change ∃ a b, (ext1.step (mkExtCmd 0#1 aAddr 1#1 wData wStrb 0#1 0#1 0#32 0#1),
            _, qget((ext1.pAxiRsp) .wready), _, ()) = (ext2, a, 1#1, b, _)
          rw [hWRdy1, hE1W]; exact ⟨_, _, rfl⟩)
      (fun h => by cases h)
      (by have hb : qget((ext2.pAxiRsp) .b) = (0#2, 1#1, ()) := rfl
          change ∃ a w, (ext2.step (mkExtCmd 0#1 aAddr 0#1 wData wStrb 1#1 0#1 0#32 0#1), _, _,
            qget((ext2.pAxiRsp) .b), ()) = (ext3, a, w, (0#2, 1#1, ()), ())
          rw [hb, hE2B]; exact ⟨_, _, rfl⟩)
      (fun _ => ⟨fun _ => h3i, fun _ => h3i⟩)
      k0 k1 k2 k3 k4 k5 k5 k6 k7 k8 hk0 hk1 hk2 hk3 hk4 hk5 rfl hk6 hk7 hk8
  exact ⟨hR.2.1.1, hR.2.1.2.1, hR.2.1.2.2.1, hR.2.1.2.2.2.1,
    (congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .awready)) hR.2.1.2.2.2.2.1).trans
      hAwRdy0,
    hR.2.1.2.2.2.2.2.1, hR.2.1.2.2.2.2.2.2.1, hR.2.1.2.2.2.2.2.2.2.1,
    (congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .wready))
      hR.2.1.2.2.2.2.2.2.2.2.1).trans hWRdy1,
    hR.2.1.2.2.2.2.2.2.2.2.2.1,
    congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .b.valid)) hR.2.1.2.2.2.2.2.2.2.2.2.2,
    hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
    congrArg ExtSocPeriphsState.regs hR.2.2.2.2.2.1,
    congrArg ExtSocPeriphsState.awPending hR.2.2.2.2.2.1,
    congrArg ExtSocPeriphsState.wPending hR.2.2.2.2.2.1,
    congrArg ExtSocPeriphsState.bValid hR.2.2.2.2.2.1,
    (congrArg ExtSocPeriphsState.rValid hR.2.2.2.2.2.1).trans hExt.2.2.2,
    congrArg ExtSocPeriphsState.m0Log hR.2.2.2.2.2.1,
    hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2⟩
private theorem br_idle_step (br : CsrBridgeState) (awV : BitVec 1) (awA arA : BitVec 30)
    (wS : BitVec 4) (wD datR : BitVec 32) (h : CsrBridgeIdleInv br) :
    let o := stepCsrBr br (mkCsrBus awV 0#1 0#1 0#1 0#1 awA arA wS wD) datR
    CsrBridgeIdleInv o.next ∧ o.rsp.awReady = 0#1 ∧ o.txn.we = 0#1 := by
  rcases br with ⟨st, lr, a0, a1, c0', c1'⟩; rcases h with ⟨h1, h2, h3⟩; subst h1 h2 h3
  obtain ⟨hn1, hn2, hn3, hawR, _, _, _, _, hwe⟩ :=
    (@csrBridge_m1_steps .idle lr a0 a1 0#8 0#8 awV 0#1 0#1 0#1 0#1 awA arA wS wD datR).1 rfl
  exact ⟨⟨hn1, hn2, hn3⟩, hawR, hwe⟩
private theorem br_idle_eta {br : CsrBridgeState} (h : CsrBridgeIdleInv br) :
    br = mkBrSt .idle br.lastWasRead br.awSel br.arSel 0#8 0#8 := by
  rcases br with ⟨_, _, _, _, _, _⟩; rcases h with ⟨h1, h2, h3⟩; subst h1 h2 h3; rfl
/-- **Exact 9-Cycle M1 (`CsrBridge`) CSR Read Round-Trip (`<= std3`):** Cycle 3 accepts AR, Cycle 6
emits `re = 1, adr = sAr.addr[17:2]`, Cycles `0..8` keep `we = 0#1`, Cycle 8 returns `datR`. -/
public theorem qAxiCrossbar_m1_csr_read_roundtrip
    (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
    (br0 : CsrBridgeState) (sAr : AxiSlaveAddrChan.qtype.interp)
    (p0 p2 : AxiMasterRdIn.qtype.interp) (datR : BitVec 32) (hCb : CrossbarRdM2IdleInv rd0)
    (hAd : AdapterRdIdleInv ad0) (hBr : CsrBridgeIdleInv br0) (hVal : qget(sAr.valid) = 1#1)
    (hLen : qget(sAr.len) = 0#8) (hM1 : InM1CsrAddr qget(sAr.addr))
    (hP0 : qget(p0.rvalid) = 0#1) (hP2 : qget(p2.rvalid) = 0#1) :
    let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
    let c0 := stepM1RdSys p0 p2 sAr datR (rd0, ad0, br0); let c1 := stepM1RdSys p0 p2 sAr datR c0.1
    let c2 := stepM1RdSys p0 p2 sAr datR c1.1; let c3 := stepM1RdSys p0 p2 sAr datR c2.1
    let c4 := stepM1RdSys p0 p2 sI  datR c3.1; let c5 := stepM1RdSys p0 p2 sI  datR c4.1
    let c6 := stepM1RdSys p0 p2 sI  datR c5.1; let c7 := stepM1RdSys p0 p2 sI  datR c6.1
    let c8 := stepM1RdSys p0 p2 sI  datR c7.1
    qget(c3.2.1 .sArready) = 1#1 ∧ c6.2.2.we = 0#1 ∧ c6.2.2.re = 1#1 ∧
    c6.2.2.adr = qget(sAr.addr).extractLsb' 2 16 ∧
    (c0.2.2.we = 0#1 ∧ c1.2.2.we = 0#1 ∧ c2.2.2.we = 0#1 ∧ c3.2.2.we = 0#1 ∧
     c4.2.2.we = 0#1 ∧ c5.2.2.we = 0#1 ∧ c7.2.2.we = 0#1 ∧ c8.2.2.we = 0#1) ∧
    qget(c8.2.1 .sR.valid) = 1#1 ∧ qget(c8.2.1 .sR.data) = datR ∧ qget(c8.2.1 .sR.resp) = 0#2 ∧
    qget(c8.2.1 .sR.last) = 1#1 ∧ qget(c8.2.1 .sR.id) = qget(sAr.id) ∧
    CrossbarRdM2IdleInv c8.1.1 ∧ AdapterRdIdleInv c8.1.2.1 ∧
    AdapterRdMRreadyInv c8.1.2.1 ∧ CsrBridgeIdleInv c8.1.2.2 ∧ CsrBridgeHwInv c8.1.2.2 := by
  let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
  suffices hMain : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 k8 :
      (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × CsrBridgeState) ×
        CrossbarRdOut.qtype.interp × CsrTxn),
      k0 = stepM1RdSys p0 p2 sAr datR (rd0, ad0, br0) → k1 = stepM1RdSys p0 p2 sAr datR k0.1 →
      k2 = stepM1RdSys p0 p2 sAr datR k1.1 → k3 = stepM1RdSys p0 p2 sAr datR k2.1 →
      k4 = stepM1RdSys p0 p2 sI datR k3.1 → k5 = stepM1RdSys p0 p2 sI datR k4.1 →
      k6 = stepM1RdSys p0 p2 sI datR k5.1 → k7 = stepM1RdSys p0 p2 sI datR k6.1 →
      k8 = stepM1RdSys p0 p2 sI datR k7.1 →
      qget(k3.2.1 .sArready) = 1#1 ∧ k6.2.2.we = 0#1 ∧ k6.2.2.re = 1#1 ∧
      k6.2.2.adr = qget(sAr.addr).extractLsb' 2 16 ∧
      (k0.2.2.we = 0#1 ∧ k1.2.2.we = 0#1 ∧ k2.2.2.we = 0#1 ∧ k3.2.2.we = 0#1 ∧
       k4.2.2.we = 0#1 ∧ k5.2.2.we = 0#1 ∧ k7.2.2.we = 0#1 ∧ k8.2.2.we = 0#1) ∧
      qget(k8.2.1 .sR.valid) = 1#1 ∧ qget(k8.2.1 .sR.data) = datR ∧ qget(k8.2.1 .sR.resp) = 0#2 ∧
      qget(k8.2.1 .sR.last) = 1#1 ∧ qget(k8.2.1 .sR.id) = qget(sAr.id) ∧
      CrossbarRdM2IdleInv k8.1.1 ∧ AdapterRdIdleInv k8.1.2.1 ∧
      AdapterRdMRreadyInv k8.1.2.1 ∧ CsrBridgeIdleInv k8.1.2.2 ∧ CsrBridgeHwInv k8.1.2.2 from
    hMain _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro k0 k1 k2 k3 k4 k5 k6 k7 k8 hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8
  let aAddr := qget(sAr.addr); let a30 := aAddr.extractLsb' 2 30
  have hTag := (m1CsrAperture_extract aAddr hM1).2
  let slStep := fun (ad : AdapterRdState.qtype.interp) (br : CsrBridgeState) =>
    let o := stepCsrBr br (mkCsrBus 0#1 0#1 0#1 qget(ad.mAr.valid) qget(ad.mRready) 0#30
      (qget(ad.mAr.addr).extractLsb' 2 30) 0#4 0#32) datR
    (o.next, o.rsp.arReady, (o.rsp.rData, o.rsp.rResp, o.rsp.rValid, ()), o.txn)
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 a30 0#4 0#32
  let o0 := stepCsrBr br0 bIdle0 datR; let o1 := stepCsrBr o0.next bIdle0 datR
  let o2 := stepCsrBr o1.next bIdle0 datR; let o3 := stepCsrBr o2.next bIdle0 datR
  obtain ⟨hBr1, _, hWe0⟩ := br_idle_step br0 0#1 0#30 _ 0#4 0#32 datR hBr
  obtain ⟨hBr2, _, hWe1⟩ := br_idle_step o0.next 0#1 0#30 _ 0#4 0#32 datR hBr1
  obtain ⟨hBr3, _, hWe2⟩ := br_idle_step o1.next 0#1 0#30 _ 0#4 0#32 datR hBr2
  obtain ⟨hBr4, _, hWe3⟩ := br_idle_step o2.next 0#1 0#30 _ 0#4 0#32 datR hBr3
  have hAd0Bus : mkCsrBus 0#1 0#1 0#1 qget(ad0.mAr.valid) qget(ad0.mRready) 0#30
      (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32 = bIdle0 := by
    dsimp only [bIdle0, mkCsrBus]; rw [hAd.2.2.2.1, hAd.2.2.2.2]
  let lr4 := o3.next.lastWasRead
  let o4 := stepCsrBr o3.next (mkCsrBus 0#1 0#1 0#1 1#1 0#1 0#30 a30 0#4 0#32) datR
  obtain ⟨hB4N, hB4Ar, _, hWe4, _⟩ : o4.next = mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8 ∧
      o4.rsp.arReady = 1#1 ∧ o4.rsp.rValid = 0#1 ∧ o4.txn.we = 0#1 ∧
      o4.txn.adr = a30.extractLsb' 0 16 := by
    dsimp only [o4]; rw [br_idle_eta hBr4]; exact csrBridge_m1_steps.2.1 rfl hTag
  let s5 := mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8; let o5 := stepCsrBr s5 bIdleA datR
  obtain ⟨hB5N, hWe5, _⟩ :=
    (@csrBridge_m1_steps .readRsp lr4 0#1 1#1 0#8 1#8 0#1 0#1 0#1 0#1 0#1 0#30 a30 0#4 0#32
      datR).2.2.1 rfl |>.1 rfl
  let s6 := mkBrSt .readRsp 1#1 0#1 1#1 0#8 1#8
  let o6 := stepCsrBr s6 (mkCsrBus 0#1 0#1 0#1 0#1 1#1 0#30 a30 0#4 0#32) datR
  obtain ⟨hB6N, hB6Rv, hB6Rr, hB6Rd, hWe6, hRe6, hAdr6⟩ :=
    (@csrBridge_m1_steps .readRsp 1#1 0#1 1#1 0#8 1#8 0#1 0#1 0#1 0#1 1#1 0#30 a30 0#4 0#32
      datR).2.2.1 rfl |>.2 rfl
  let brE := mkBrSt .idle 1#1 0#1 1#1 0#8 0#8; let o7 := stepCsrBr brE bIdleA datR
  let o8 := stepCsrBr o7.next bIdleA datR
  obtain ⟨hBr8, _, hWe7⟩ := br_idle_step brE 0#1 0#30 _ 0#4 0#32 datR ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr9, _, hWe8⟩ := br_idle_step o7.next 0#1 0#30 _ 0#4 0#32 datR hBr8
  have hSlOf {ad : AdapterRdState.qtype.interp} {b bus o} (ho : stepCsrBr b bus datR = o)
      (hb : mkCsrBus 0#1 0#1 0#1 qget(ad.mAr.valid) qget(ad.mRready) 0#30
        (qget(ad.mAr.addr).extractLsb' 2 30) 0#4 0#32 = bus) :
      slStep ad b = (o.next, o.rsp.arReady, (o.rsp.rData, o.rsp.rResp, o.rsp.rValid, ()), o.txn)
    := by dsimp only [slStep]; rw [hb, ho]
  have hR :=
    axilite_rd_9cycle true rd0 ad0 sAr p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1RdSys p0 p2 sAr datR) (stepM1RdSys p0 p2 sI datR)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1RdSys, stepAxilRdGen, slStep]; rfl)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1RdSys, stepAxilRdGen, slStep]; rfl)
      br0 o0.next o1.next o2.next o3.next s5 s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o6.txn o7.txn o8.txn datR
      hCb hAd hVal hLen (m1_top4_dec aAddr hM1) hP0 hP2
      ⟨_, _, hSlOf (o := o0) rfl hAd0Bus⟩ ⟨_, _, hSlOf (o := o1) rfl hAd0Bus⟩
      ⟨_, _, hSlOf (o := o2) rfl hAd0Bus⟩ ⟨_, _, hSlOf (o := o3) rfl hAd0Bus⟩
      ⟨_, by rw [hSlOf (o := o4) rfl rfl, hB4N, hB4Ar]; rfl⟩
      ⟨_, _, by rw [hSlOf (o := o5) rfl rfl, hB5N]; rfl⟩
      ⟨_, by rw [hSlOf (o := o6) rfl rfl, hB6N, hB6Rd, hB6Rr, hB6Rv]⟩
      ⟨_, _, hSlOf (o := o7) rfl rfl⟩ ⟨_, _, hSlOf (o := o8) rfl rfl⟩ k0 k1 k2 k3 k4 k5 k6 k7 k8
      hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8
  have hT := hR.2.2.2.2.2.2.2.2.2
  have hTail := hT.2.2.2.2.2.2
  have cw := fun {a b} (h1 : a = b) (h2 : b.we = 0#1) => (congrArg CsrTxn.we h1).trans h2
  exact ⟨hT.1, cw hR.2.2.2.2.2.2.1 hWe6, (congrArg CsrTxn.re hR.2.2.2.2.2.2.1).trans hRe6,
    (congrArg CsrTxn.adr hR.2.2.2.2.2.2.1).trans (hAdr6.trans (m1_extract_csrAdr aAddr)),
    ⟨cw hR.1 hWe0, cw hR.2.1 hWe1, cw hR.2.2.1 hWe2, cw hR.2.2.2.1 hWe3,
     cw hR.2.2.2.2.1 hWe4, cw hR.2.2.2.2.2.1 hWe5, cw hR.2.2.2.2.2.2.2.1 hWe7,
     cw hR.2.2.2.2.2.2.2.2.1 hWe8⟩,
    hTail.1, hTail.2.1, hTail.2.2.1, hTail.2.2.2.1, hTail.2.2.2.2.1,
    hTail.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.2,
    hTail.2.2.2.2.2.1 ▸ hBr9, hTail.2.2.2.2.2.1 ▸ hBr9.to_hwInv⟩
/-- **Exact 10-Cycle M1 (`CsrBridge`) CSR Write Round-Trip (`<= std3`):** Cycle 3 accepts AW+W,
Cycle 5 fires the unique `we = 1#1` pulse, Cycles `0..4, 6..9` keep `we = 0#1`, Cycle 9 `sB`. -/
public theorem qAxiCrossbar_m1_csr_write_roundtrip
    (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
    (br0 : CsrBridgeState) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sW : AxiWChan.qtype.interp) (p0 p2 : AxiMasterWrIn.qtype.interp)
    (hCb : CrossbarWrM2IdleInv wr0) (hAd : AdapterWrIdleInv ad0) (hBr : CsrBridgeIdleInv br0)
    (hAwV : qget(sAw.valid) = 1#1) (hLen : qget(sAw.len) = 0#8) (hM1 : InM1CsrAddr qget(sAw.addr))
    (hWV : qget(sW.valid) = 1#1) (hWL : qget(sW.payload.last) = 1#1)
    (hStrb : qget(sW.payload.strb) ≠ 0#4) (hP0 : qget(p0.bvalid) = 0#1)
    (hP2 : qget(p2.bvalid) = 0#1) :
    let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
    let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
    let c0 := stepM1WrSys p0 p2 sAw sW (wr0, ad0, br0); let c1 := stepM1WrSys p0 p2 sAw sW c0.1
    let c2 := stepM1WrSys p0 p2 sAw sW c1.1; let c3 := stepM1WrSys p0 p2 sAw sW c2.1
    let c4 := stepM1WrSys p0 p2 sAwI sWI c3.1; let c5 := stepM1WrSys p0 p2 sAwI sWI c4.1
    let c6 := stepM1WrSys p0 p2 sAwI sWI c5.1; let c7 := stepM1WrSys p0 p2 sAwI sWI c6.1
    let c8 := stepM1WrSys p0 p2 sAwI sWI c7.1; let c9 := stepM1WrSys p0 p2 sAwI sWI c8.1
    qget(c3.2.1 .sAwready) = 1#1 ∧ qget(c3.2.1 .sWready) = 1#1 ∧
    c5.2.2 = { we := 1#1, re := 0#1, adr := qget(sAw.addr).extractLsb' 2 16,
               wdata := qget(sW.payload.data) } ∧
    (c0.2.2.we = 0#1 ∧ c1.2.2.we = 0#1 ∧ c2.2.2.we = 0#1 ∧ c3.2.2.we = 0#1 ∧
     c4.2.2.we = 0#1 ∧ c6.2.2.we = 0#1 ∧ c7.2.2.we = 0#1 ∧ c8.2.2.we = 0#1 ∧ c9.2.2.we = 0#1) ∧
    qget(c9.2.1 .sB.valid) = 1#1 ∧ qget(c9.2.1 .sB.resp) = AxiResp.okay.toQ ∧
    qget(c9.2.1 .sB.id) = qget(sAw.id) ∧ CrossbarWrM2IdleInv c9.1.1 ∧ AdapterWrIdleInv c9.1.2.1 ∧
    AdapterWrStateIsArch c9.1.2.1 ∧ CsrBridgeIdleInv c9.1.2.2 ∧ CsrBridgeHwInv c9.1.2.2 := by
  let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  suffices hMain : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 :
      (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × CsrBridgeState) ×
        CrossbarWrOut.qtype.interp × CsrTxn),
      k0 = stepM1WrSys p0 p2 sAw sW (wr0, ad0, br0) → k1 = stepM1WrSys p0 p2 sAw sW k0.1 →
      k2 = stepM1WrSys p0 p2 sAw sW k1.1 → k3 = stepM1WrSys p0 p2 sAw sW k2.1 →
      k4 = stepM1WrSys p0 p2 sAwI sWI k3.1 → k5 = stepM1WrSys p0 p2 sAwI sWI k4.1 →
      k6 = stepM1WrSys p0 p2 sAwI sWI k5.1 → k7 = stepM1WrSys p0 p2 sAwI sWI k6.1 →
      k8 = stepM1WrSys p0 p2 sAwI sWI k7.1 → k9 = stepM1WrSys p0 p2 sAwI sWI k8.1 →
      qget(k3.2.1 .sAwready) = 1#1 ∧ qget(k3.2.1 .sWready) = 1#1 ∧
      k5.2.2 = { we := 1#1, re := 0#1, adr := qget(sAw.addr).extractLsb' 2 16,
                 wdata := qget(sW.payload.data) } ∧
      (k0.2.2.we = 0#1 ∧ k1.2.2.we = 0#1 ∧ k2.2.2.we = 0#1 ∧ k3.2.2.we = 0#1 ∧
       k4.2.2.we = 0#1 ∧ k6.2.2.we = 0#1 ∧ k7.2.2.we = 0#1 ∧ k8.2.2.we = 0#1 ∧ k9.2.2.we = 0#1) ∧
      qget(k9.2.1 .sB.valid) = 1#1 ∧ qget(k9.2.1 .sB.resp) = AxiResp.okay.toQ ∧
      qget(k9.2.1 .sB.id) = qget(sAw.id) ∧ CrossbarWrM2IdleInv k9.1.1 ∧ AdapterWrIdleInv k9.1.2.1 ∧
      AdapterWrStateIsArch k9.1.2.1 ∧ CsrBridgeIdleInv k9.1.2.2 ∧ CsrBridgeHwInv k9.1.2.2 from
    hMain _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9
  let aAddr := qget(sAw.addr); let wData := qget(sW.payload.data); let a30 := aAddr.extractLsb' 2 30
  let wStrb := qget(sW.payload.strb); have hTag := (m1CsrAperture_extract aAddr hM1).2
  let slStep := fun (ad : AdapterWrState.qtype.interp) (br : CsrBridgeState) =>
    let o := stepCsrBr br (mkCsrBus qget(ad.mAw.valid) qget(ad.mW.valid) qget(ad.mBready) 0#1 0#1
      (qget(ad.mAw.addr).extractLsb' 2 30) 0#30 qget(ad.mW.strb) qget(ad.mW.data)) 0#32
    (o.next, o.rsp.awReady, o.rsp.wReady, (o.rsp.bResp, o.rsp.bValid, ()), o.txn)
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 (qget(ad0.mAw.addr).extractLsb' 2 30) 0#30
    qget(ad0.mW.strb) qget(ad0.mW.data)
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 a30 0#30 wStrb wData
  let o0 := stepCsrBr br0 bIdle0 0#32; let o1 := stepCsrBr o0.next bIdle0 0#32
  let o2 := stepCsrBr o1.next bIdle0 0#32; let o3 := stepCsrBr o2.next bIdle0 0#32
  let o4 := stepCsrBr o3.next
    (mkCsrBus 1#1 0#1 0#1 0#1 0#1 a30 0#30 qget(ad0.mW.strb) qget(ad0.mW.data)) 0#32
  obtain ⟨hBr1, _, hWe0⟩ := br_idle_step br0 0#1 _ 0#30 _ _ 0#32 hBr
  obtain ⟨hBr2, _, hWe1⟩ := br_idle_step o0.next 0#1 _ 0#30 _ _ 0#32 hBr1
  obtain ⟨hBr3, _, hWe2⟩ := br_idle_step o1.next 0#1 _ 0#30 _ _ 0#32 hBr2
  obtain ⟨hBr4, _, hWe3⟩ := br_idle_step o2.next 0#1 _ 0#30 _ _ 0#32 hBr3
  obtain ⟨hBr5, hAwR4, hWe4⟩ := br_idle_step o3.next 1#1 _ 0#30 _ _ 0#32 hBr4
  have hBusOf : ∀ (ad : AdapterWrState.qtype.interp), qget(ad.mAw) = qget(ad0.mAw) →
      qget(ad.mW) = qget(ad0.mW) → qget(ad.mBready) = 0#1 →
      mkCsrBus qget(ad.mAw.valid) qget(ad.mW.valid) qget(ad.mBready) 0#1 0#1
        (qget(ad.mAw.addr).extractLsb' 2 30) 0#30 qget(ad.mW.strb) qget(ad.mW.data) = bIdle0 := by
    intro ad hA hW hB; dsimp only [bIdle0, mkCsrBus]
    rw [hB, show qget(ad.mAw.valid) = 0#1 from
          (congrArg (fun x : AxiLiteAddr.qtype.interp => qget(x.valid)) hA).trans hAd.2.2.2.2.1,
        show qget(ad.mW.valid) = 0#1 from
          (congrArg (fun x : AxiLiteW.qtype.interp => qget(x.valid)) hW).trans hAd.2.2.2.2.2.1,
        show qget(ad.mAw.addr) = qget(ad0.mAw.addr) from
          congrArg (fun x : AxiLiteAddr.qtype.interp => qget(x.addr)) hA,
        show qget(ad.mW.strb) = qget(ad0.mW.strb) from
          congrArg (fun x : AxiLiteW.qtype.interp => qget(x.strb)) hW,
        show qget(ad.mW.data) = qget(ad0.mW.data) from
          congrArg (fun x : AxiLiteW.qtype.interp => qget(x.data)) hW]
  let lr5 := o4.next.lastWasRead
  let o5 := stepCsrBr o4.next (mkCsrBus 1#1 1#1 0#1 0#1 0#1 a30 0#30 wStrb wData) 0#32
  obtain ⟨hB5N, hB5AwR, hB5WR, _, hTxn5⟩ : o5.next = mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8 ∧
      o5.rsp.awReady = 1#1 ∧ o5.rsp.wReady = 1#1 ∧ o5.rsp.bValid = 0#1 ∧
      o5.txn = { we := 1#1, re := 0#1, adr := a30.extractLsb' 0 16, wdata := wData } := by
    dsimp only [o5]; rw [br_idle_eta hBr5]; exact csrBridge_m1_steps.2.2.2.1 rfl hTag hStrb
  let s5b := mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8; let o5b := stepCsrBr s5b bIdleA 0#32
  obtain ⟨hB5bN, hWe6⟩ :=
    (@csrBridge_m1_steps .writeRsp lr5 1#1 0#1 1#8 0#8 0#1 0#1 0#1 0#1 0#1 a30 0#30 wStrb wData
      0#32).2.2.2.2 rfl |>.1 rfl
  let s6 := mkBrSt .writeRsp 0#1 1#1 0#1 1#8 0#8
  let o6 := stepCsrBr s6 (mkCsrBus 0#1 0#1 1#1 0#1 0#1 a30 0#30 wStrb wData) 0#32
  obtain ⟨hB6N, hB6Bv, hB6Br, hTxn7⟩ :=
    (@csrBridge_m1_steps .writeRsp 0#1 1#1 0#1 1#8 0#8 0#1 0#1 1#1 0#1 0#1 a30 0#30 wStrb wData
      0#32).2.2.2.2 rfl |>.2 rfl
  have hWe7 : o6.txn.we = 0#1 := congrArg CsrTxn.we hTxn7
  let brE := mkBrSt .idle 0#1 1#1 0#1 0#8 0#8; let o7 := stepCsrBr brE bIdleA 0#32
  let o8 := stepCsrBr o7.next bIdleA 0#32
  obtain ⟨hBr9, _, hWe8⟩ := br_idle_step brE 0#1 _ 0#30 _ _ 0#32 ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr10, _, hWe9⟩ := br_idle_step o7.next 0#1 _ 0#30 _ _ 0#32 hBr9
  have hSlOf {ad : AdapterWrState.qtype.interp} {b bus o} (ho : stepCsrBr b bus 0#32 = o)
      (hb : mkCsrBus qget(ad.mAw.valid) qget(ad.mW.valid) qget(ad.mBready) 0#1 0#1
        (qget(ad.mAw.addr).extractLsb' 2 30) 0#30 qget(ad.mW.strb) qget(ad.mW.data) = bus) :
      slStep ad b = (o.next, o.rsp.awReady, o.rsp.wReady, (o.rsp.bResp, o.rsp.bValid, ()), o.txn)
    := by dsimp only [slStep]; rw [hb, ho]
  have hIdS {b} (ad : AdapterWrState.qtype.interp)
      (hA : qget(ad.mAw) = qget(ad0.mAw)) (hW : qget(ad.mW) = qget(ad0.mW))
      (hB : qget(ad.mBready) = 0#1) :
      let o := stepCsrBr b bIdle0 0#32
      ∃ a w b', slStep ad b = (o.next, a, w, b', o.txn) :=
    ⟨_, _, _, hSlOf rfl (hBusOf ad hA hW hB)⟩
  have hR :=
    axilite_wr_engine true wr0 ad0 sAw sW p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1WrSys p0 p2 sAw sW) (stepM1WrSys p0 p2 sAwI sWI)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1WrSys, stepAxilWrGen, slStep]; rfl)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1WrSys, stepAxilWrGen, slStep]; rfl)
      br0 o0.next o1.next o2.next o3.next o4.next s5b s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o5b.txn o6.txn o7.txn o8.txn
      hCb hAd hAwV hLen hWV hWL (m1_top4_dec aAddr hM1) hP0 hP2
      (hIdS ad0 rfl rfl hAd.2.2.2.2.2.2) (fun ad => hIdS ad)
      (fun ad => hIdS ad) (fun ad => hIdS ad)
      ⟨_, _, by rw [hSlOf (o := o4) rfl rfl, hAwR4]; rfl⟩
      (by dsimp only [↓reduceIte]
          exact ⟨_, by rw [hSlOf (o := o5) rfl rfl, hB5N, hB5AwR, hB5WR]; rfl⟩)
      (fun _ => ⟨_, _, _, by rw [hSlOf (o := o5b) rfl rfl, hB5bN]; rfl⟩)
      ⟨_, _, by rw [hSlOf (o := o6) rfl rfl, hB6N, hB6Br, hB6Bv]⟩
      (fun _ => ⟨fun _ => ⟨_, _, _, hSlOf (o := o7) rfl rfl⟩,
        fun _ => ⟨_, _, _, hSlOf (o := o8) rfl rfl⟩⟩)
      k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9
  have hT := hR.1; have hM := hR.2.1; have hE := hR.2.2
  have cw := fun {a b} (h1 : a = b) (h2 : b.we = 0#1) => (congrArg CsrTxn.we h1).trans h2
  exact ⟨hM.1, hM.2.1, hT.2.2.2.2.2.1.trans (hTxn5.trans (by rw [m1_extract_csrAdr aAddr])),
    ⟨cw hT.1 hWe0, cw hT.2.1 hWe1, cw hT.2.2.1 hWe2, cw hT.2.2.2.1 hWe3, cw hT.2.2.2.2.1 hWe4,
     cw (hT.2.2.2.2.2.2.1 rfl) hWe6, cw hT.2.2.2.2.2.2.2.1 hWe7, cw hT.2.2.2.2.2.2.2.2.1 hWe8,
     cw hT.2.2.2.2.2.2.2.2.2 hWe9⟩,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2,
    hE.2.2.2.1 ▸ hBr10, hE.2.2.2.1 ▸ hBr10.to_hwInv⟩
/-! ## 4. Live `qCsrSubsys` M1 Bank-Update Theorems (`CoreUser`, `IrqArray13`, `Timer0`) -/
public noncomputable def m1WriteCsrBus (pa wdata : BitVec 32) : CsrBusCore :=
  mkCsrBus 1#1 1#1 0#1 0#1 0#1 (pa.extractLsb' 2 30) 0#30 0xF#4 wdata
private noncomputable def m1BAckCsrBus : CsrBusCore :=
  mkCsrBus 0#1 0#1 1#1 0#1 0#1 0#30 0#30 0#4 0#32
public noncomputable def m1IdleCsrBus : CsrBusCore :=
  mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 0#30 0#4 0#32
public noncomputable def stepCsrSubsysM1Wr (baseIn : CsrSubsysIn.qtype.interp)
    (st : CsrSubsysState.interp) (pa wdata : BitVec 32) : CsrSubsysState.interp :=
  let st1 := (qCsrSubsys.stepFn st qupd(baseIn with csrBus := (m1WriteCsrBus pa wdata).toQ)).1
  (qCsrSubsys.stepFn st1 qupd(baseIn with csrBus := m1BAckCsrBus.toQ)).1
private theorem qvec_getD_modify_ne {α : Type} {n : Nat} (d : α) (v : QVec α n) (i j : Nat)
    (f : α → α) (hne : i ≠ j) : QVec.getD d (QVec.modify v j f) i = QVec.getD d v i := by
  induction v generalizing i j with | nil => rfl | cons _ _ ih =>
    cases i <;> cases j <;> simp_all [QVec.getD, QVec.modify]
private theorem qvec_getD_modify_eq {α : Type} {n : Nat} (d : α) (v : QVec α n) (i : Nat)
    (hi : i < n) (f : α → α) : QVec.getD d (QVec.modify v i f) i = f (QVec.getD d v i) := by
  induction v generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons _ _ ih => cases i with | zero => rfl | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)
private theorem qCsrSubsys_step_irqBanks_decompose
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp) :
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (qget(inp.rst), st.1, qget(inp.csrBus), csrDatR, ())
      let _irqOut := (irqClusterFn QType.interp QType.interpFn).interp
        (qget(inp.ticks), qget(inp.rst), qget(_brOut.txn), qget(inp.irqBanks), st.2.1, ())
      (qCsrSubsys.stepFn st inp).1.1 =
        (if qget(inp.ticks.tickAclk) != 0#1 then qget(_brOut.next) else st.1) ∧
      (qCsrSubsys.stepFn st inp).1.2.1 = qget(_irqOut.state) := by
  rcases inp with ⟨⟨_, _, ⟨⟩⟩, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]; repeat rw [FastWf.bindQFns_interp]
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
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn; dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]; generalize (QExpr.binop QBinop.or _ _).interp = datR; exact ⟨datR, rfl, rfl⟩
private abbrev IrqBFn := (QType.pair IrqBankState IrqBankStepIn.qtype).interp →
  (QType.pair IrqBankState IrqBankOut.qtype).interp
private abbrev step1Irq (f : IrqBFn) (e : IrqArrayEntry) (tkAon : BitVec 1)
    (txn : CsrTxn.qtype.interp) (raw : BitVec 16) (arr : QVec IrqBankState.interp 20) :=
  (stepOneIrqBankInArr (var := QType.interp) (fn := QType.interpFn) f e
    (.var 1#1) (.var tkAon) (.var 0#1) (.var txn) (.var raw) (.var arr)).interp.1
private abbrev step4Irq (f : IrqBFn) (e0 e1 e2 e3 : IrqArrayEntry) (tkAon : BitVec 1)
    (txn : CsrTxn.qtype.interp) (q0 q1 q2 q3 : BitVec 16) (arr : QVec IrqBankState.interp 20) :=
  (stepIrqBankGroup4 (var := QType.interp) (fn := QType.interpFn) f e0 e1 e2 e3 (.var 1#1)
    (.var tkAon) (.var 0#1) (.var txn) (.var q0) (.var q1) (.var q2) (.var q3) (.var arr)).interp.1
private theorem stepOneIrqBankInArr_interp (f : IrqBFn) (e : IrqArrayEntry) (tkAon : BitVec 1)
    (txn : CsrTxn.qtype.interp) (raw : BitVec 16) (arr : QVec IrqBankState.interp 20) :
    step1Irq f e tkAon txn raw arr = QVec.modify arr (BitVec.ofNat 5 e.idx).toNat (fun _ =>
      let cur := QVec.getD IrqBankState.default arr (BitVec.ofNat 5 e.idx).toNat
      let r := f (cur, (0#1, BitVec.ofNat 6 e.bankId, BitVec.ofNat 16 e.zeroMask.toNat,
        txn, raw, ()))
      (r.1.1, if (tkAon != 0#1) = true then r.1.2.1 else cur.2.1, ())) := by
  dsimp only [step1Irq, stepOneIrqBankInArr, qClockGate, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt,
    QType.structUpdAt, IrqBankState, IrqBankStateRec.qtype, IrqBankStepIn.qtype,
    IrqBankOut.qtype, QType.default, QType.defaultStruct]
  simp only [show ((1#1 : BitVec 1) != 0#1) = true by decide, ↓reduceIte]; rfl
private theorem stepOneIrqBankInArr_getD_ne {f e tkAon txn raw arr}
    (hne : 13 ≠ (BitVec.ofNat 5 e.idx).toNat) :
    QVec.getD IrqBankState.default (step1Irq f e tkAon txn raw arr) 13 =
      QVec.getD IrqBankState.default arr 13 := by
  rw [stepOneIrqBankInArr_interp]; erw [qvec_getD_modify_ne _ _ 13 _ _ hne]
private theorem stepOneIrqBankInArr_getD_13 {f e tkAon txn raw arr}
    (heq : (BitVec.ofNat 5 e.idx).toNat = 13) :
    (QVec.getD IrqBankState.default (step1Irq f e tkAon txn raw arr) 13).1 =
      (f (QVec.getD IrqBankState.default arr 13,
        (0#1, BitVec.ofNat 6 e.bankId, BitVec.ofNat 16 e.zeroMask.toNat, txn, raw, ()))).1.1 := by
  rw [stepOneIrqBankInArr_interp, heq]; erw [qvec_getD_modify_eq _ _ 13 (by decide)]
private theorem stepIrqBankGroup4_get13_ne {f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr}
    (h0 : 13 ≠ (BitVec.ofNat 5 e0.idx).toNat) (h1 : 13 ≠ (BitVec.ofNat 5 e1.idx).toNat)
    (h2 : 13 ≠ (BitVec.ofNat 5 e2.idx).toNat) (h3 : 13 ≠ (BitVec.ofNat 5 e3.idx).toNat) :
    QVec.getD IrqBankState.default (step4Irq f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr) 13 =
      QVec.getD IrqBankState.default arr 13 := by
  dsimp only [step4Irq, stepIrqBankGroup4, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get]
  rw [stepOneIrqBankInArr_getD_ne h3, stepOneIrqBankInArr_getD_ne h2,
      stepOneIrqBankInArr_getD_ne h1, stepOneIrqBankInArr_getD_ne h0]
private theorem stepIrqBankGroup4_get13_e1 {f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr}
    (h0 : 13 ≠ (BitVec.ofNat 5 e0.idx).toNat) (h1 : (BitVec.ofNat 5 e1.idx).toNat = 13)
    (h2 : 13 ≠ (BitVec.ofNat 5 e2.idx).toNat) (h3 : 13 ≠ (BitVec.ofNat 5 e3.idx).toNat) :
    (QVec.getD IrqBankState.default (step4Irq f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr) 13).1 =
      (f (QVec.getD IrqBankState.default arr 13,
        (0#1, BitVec.ofNat 6 e1.bankId, BitVec.ofNat 16 e1.zeroMask.toNat, txn, q1, ()))).1.1 := by
  dsimp only [step4Irq, stepIrqBankGroup4, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get]
  rw [stepOneIrqBankInArr_getD_ne h3, stepOneIrqBankInArr_getD_ne h2,
      stepOneIrqBankInArr_getD_13 h1, stepOneIrqBankInArr_getD_ne h0]
private theorem irqClusterFn_bank13_eq (tkAon : BitVec 1) (txn : CsrTxn.qtype.interp)
    (bs : QVec (BitVec 16) 20) (arr : QVec IrqBankState.interp 20) :
    let _out := (irqClusterFn QType.interp QType.interpFn).interp
      ((1#1, tkAon, ()), 0#1, txn, bs, arr, ())
    (QVec.getD IrqBankState.default qget(_out.state) 13).1 =
      ((irqBankStepFn QType.interp QType.interpFn).interp (QVec.getD IrqBankState.default arr 13,
        (0#1, 9#6, 0#16, txn, QVec.getD 0#16 bs 13, ()))).1.1 := by
  let inp : IrqClusterIn.interp := ((1#1, tkAon, ()), 0#1, txn, bs, arr, ())
  let out' := (irqClusterFn QType.interp QType.interpFn).interp inp
  change (QVec.getD IrqBankState.default qget(out'.state) 13).1 = _
  dsimp only [out', irqClusterFn]; rw [FastWf.bindQFns_interp]
  generalize (irqBankStepFn QType.interp QType.interpFn).interp = bankFn
  dsimp only [QFns.interp, QEExpr.interp, inp, IrqClusterIn, IrqClusterOut, IrqClusterInRec.qtype,
    IrqClusterOutRec.qtype, QExpr.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt,
    QType.structUpdAt, QType.default, QType.defaultStruct]
  rw [stepIrqBankGroup4_get13_ne (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_e1 (by decide) rfl (by decide) (by decide),
      stepIrqBankGroup4_get13_ne (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_ne (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_ne (by decide) (by decide) (by decide) (by decide)]; rfl
private theorem csrBridgeFn_eq_stepCsrBr (st : CsrBridgeState) (bus : CsrBusCore) (d : BitVec 32) :
    (csrBridgeFn QType.interp QType.interpFn).interp (0#1, st.toQ, bus.toQ, d, ()) =
      CsrBridgeStepOut.toQ (stepCsrBr st bus d) := (CsrBridgeStepOut.toQ_ofQ _).symm
private theorem qCsrSubsys_step_br_cu_tm (st : CsrSubsysState.interp)
    (inp : CsrSubsysIn.qtype.interp) :
    ∃ csrDatR : BitVec 32,
      let _brOut := (csrBridgeFn QType.interp QType.interpFn).interp
        (qget(inp.rst), st.1, qget(inp.csrBus), csrDatR, ())
      let txn := qget(_brOut.txn)
      (qCsrSubsys.stepFn st inp).1.1 =
        (if qget(inp.ticks.tickAclk) != 0#1 then qget(_brOut.next) else st.1) ∧
      (qCsrSubsys.stepFn st inp).1.2.2.2.2.2.2.1 =
        (if qget(inp.ticks.tickAclk) != 0#1 then
          (qCoreUser.stepFn st.2.2.2.2.2.2.1 (qget(inp.rst), txn, qget(inp.coreUserSide), ())).1
         else st.2.2.2.2.2.2.1) ∧
      (qCsrSubsys.stepFn st inp).1.2.2.2.2.1 =
        (if qget(inp.ticks.tickAclk) != 0#1 then
          (qCramsocTimer.stepFn st.2.2.2.2.1 (qget(inp.rst), txn, ())).1
         else st.2.2.2.2.1) := by
  rcases qCsrSubsys_step_decompose st inp with ⟨d, _, _, h⟩
  exact ⟨d, h.1, h.2.2.1, h.2.2.2.2.2.2.1⟩
private def M1WrStepsRes (baseIn : CsrSubsysIn.qtype.interp)
    (st st1 st2 : CsrSubsysState.interp) (pa wdata : BitVec 32) : Prop :=
  CsrBridgeIdleInv (CsrBridgeState.ofQ st2.1) ∧
  (st1.2.2.2.2.2.2.1 = (qCoreUser.stepFn st.2.2.2.2.2.2.1
    (0#1, CsrTxn.toQ { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata },
     qget(baseIn.coreUserSide), ())).1 ∧
   st2.2.2.2.2.2.2.1 = (qCoreUser.stepFn st1.2.2.2.2.2.2.1
    (0#1, CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 },
     qget(baseIn.coreUserSide), ())).1) ∧
  (st1.2.2.2.2.1 = (qCramsocTimer.stepFn st.2.2.2.2.1
    (0#1, CsrTxn.toQ { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata }, ())).1 ∧
   st2.2.2.2.2.1 = (qCramsocTimer.stepFn st1.2.2.2.2.1
    (0#1, CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 }, ())).1) ∧
  ((QVec.getD IrqBankState.default st1.2.1 13).1 =
    ((irqBankStepFn QType.interp QType.interpFn).interp (QVec.getD IrqBankState.default st.2.1 13,
      (0#1, 9#6, 0#16,
       CsrTxn.toQ { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata },
       QVec.getD 0#16 qget(baseIn.irqBanks) 13, ()))).1.1 ∧
   (QVec.getD IrqBankState.default st2.2.1 13).1 =
    ((irqBankStepFn QType.interp QType.interpFn).interp (QVec.getD IrqBankState.default st1.2.1 13,
      (0#1, 9#6, 0#16, CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 },
       QVec.getD 0#16 qget(baseIn.irqBanks) 13, ()))).1.1)
private theorem csrSubsys_m1Wr_steps (baseIn : CsrSubsysIn.qtype.interp)
    (st st1 st2 : CsrSubsysState.interp) (pa wdata : BitVec 32)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1)
    (hBr : CsrBridgeIdleInv (CsrBridgeState.ofQ st.1)) (hM1 : InM1CsrAddr pa)
    (hSt1Eq : st1 =
      (qCsrSubsys.stepFn st qupd(baseIn with csrBus := (m1WriteCsrBus pa wdata).toQ)).1)
    (hSt2Eq : st2 = stepCsrSubsysM1Wr baseIn st pa wdata) :
    M1WrStepsRes baseIn st st1 st2 pa wdata := by
  rcases baseIn with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut, im, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hRst hAclk; subst hRst hAclk
  let in1 : CsrSubsysIn.qtype.interp :=
    ((1#1, tkAon, ()), 0#1, (m1WriteCsrBus pa wdata).toQ, irqBs, mbS, cuS, trim, dbgOut, im, ())
  let in2 : CsrSubsysIn.qtype.interp :=
    ((1#1, tkAon, ()), 0#1, m1BAckCsrBus.toQ, irqBs, mbS, cuS, trim, dbgOut, im, ())
  dsimp only [QPath.upd, QPath.plug, QType.structUpdAt] at hSt1Eq
  dsimp only [stepCsrSubsysM1Wr, QPath.upd, QPath.plug, QType.structUpdAt] at hSt2Eq
  have hSt1 : (qCsrSubsys.stepFn st in1).1 = st1 := hSt1Eq.symm
  have hSt2 : (qCsrSubsys.stepFn st1 in2).1 = st2 := by
    rw [← hSt1]; exact hSt2Eq.symm
  have hBrEq : st.1 = (CsrBridgeState.ofQ st.1).toQ := (CsrBridgeState.toQ_ofQ st.1).symm
  rcases hBrOf : CsrBridgeState.ofQ st.1 with ⟨bSt, bLr, bAs0, bAs1, bAwc, bArc⟩
  rw [hBrOf] at hBr hBrEq; rcases hBr with ⟨h1, h2, h3⟩; subst h1 h2 h3
  let br0S := mkBrSt .idle bLr bAs0 bAs1 0#8 0#8; let br1S := mkBrSt .writeRsp bLr 1#1 0#1 1#8 0#8
  have hTag := (m1CsrAperture_extract pa hM1).2; have hStrb : (0xF#4 : BitVec 4) ≠ 0#4 := by decide
  have hIn1P : qget(in1.rst) = 0#1 ∧ qget(in1.ticks) = (1#1, tkAon, ()) ∧
      qget(in1.ticks.tickAclk) = 1#1 ∧ qget(in1.csrBus) = (m1WriteCsrBus pa wdata).toQ ∧
      qget(in1.coreUserSide) = cuS ∧ qget(in1.irqBanks) = irqBs := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hIn2P : qget(in2.rst) = 0#1 ∧ qget(in2.ticks) = (1#1, tkAon, ()) ∧
      qget(in2.ticks.tickAclk) = 1#1 ∧ qget(in2.csrBus) = m1BAckCsrBus.toQ ∧
      qget(in2.coreUserSide) = cuS ∧ qget(in2.irqBanks) = irqBs := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBr1Out : ∀ d : BitVec 32,
      let bo := (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, st.1, (m1WriteCsrBus pa wdata).toQ, d, ())
      qget(bo.next) = br1S.toQ ∧ qget(bo.txn) = CsrTxn.toQ
        { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata } := fun d => by
    dsimp only; rw [hBrEq, csrBridgeFn_eq_stepCsrBr]
    generalize ho : stepCsrBr br0S (m1WriteCsrBus pa wdata) d = o
    have h0 := ho ▸ (@csrBridge_m1_steps .idle bLr bAs0 bAs1 0#8 0#8 1#1 1#1 0#1 0#1 0#1
      (pa.extractLsb' 2 30) 0#30 0xF#4 wdata d).2.2.2.1 rfl hTag hStrb
    rw [CsrBridgeStepOut.toQ]; dsimp only [QPath.get, QType.structGetAt]
    exact ⟨congrArg CsrBridgeState.toQ h0.1, m1_extract_csrAdr pa ▸ congrArg CsrTxn.toQ h0.2.2.2.2⟩
  have hTk : ((1#1 : BitVec 1) != 0#1) = true := by decide
  obtain ⟨d1, h1Br, h1Cu, h1Tm⟩ := qCsrSubsys_step_br_cu_tm st in1
  obtain ⟨d1', _, h1Irq⟩ := qCsrSubsys_step_irqBanks_decompose st in1
  rw [hSt1] at h1Br h1Cu h1Tm h1Irq; have h1BrSt : st1.1 = br1S.toQ := by
    rw [h1Br, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, ite_eq_left hTk]; exact (hBr1Out d1).1
  obtain ⟨d2, h2Br, h2Cu, h2Tm⟩ := qCsrSubsys_step_br_cu_tm st1 in2
  obtain ⟨d2', _, h2Irq⟩ := qCsrSubsys_step_irqBanks_decompose st1 in2
  rw [hSt2] at h2Br h2Cu h2Tm h2Irq; have hBr2Out : ∀ d : BitVec 32,
      let bo := (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, st1.1, m1BAckCsrBus.toQ, d, ())
      qget(bo.next) = (mkBrSt .idle 0#1 1#1 0#1 0#8 0#8).toQ ∧
      qget(bo.txn) = CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 } := fun d => by
    dsimp only; rw [h1BrSt, csrBridgeFn_eq_stepCsrBr]
    generalize ho : stepCsrBr br1S m1BAckCsrBus d = o
    have h0 := ho ▸ ((@csrBridge_m1_steps .writeRsp bLr 1#1 0#1 1#8 0#8 0#1 0#1 1#1 0#1 0#1
      0#30 0#30 0#4 0#32 d).2.2.2.2 rfl).2 rfl
    rw [CsrBridgeStepOut.toQ]; dsimp only [QPath.get, QType.structGetAt]
    exact ⟨congrArg CsrBridgeState.toQ h0.1, congrArg CsrTxn.toQ h0.2.2.2⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h2Br, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).1, ite_eq_left hTk]
    exact ⟨rfl, rfl, rfl⟩
  · dsimp only [QPath.get, QType.structGetAt]
    rw [h1Cu, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · dsimp only [QPath.get, QType.structGetAt]
    rw [h2Cu, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.1, (hBr2Out d2).2, ite_eq_left hTk]
  · rw [h1Tm, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · rw [h2Tm, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).2, ite_eq_left hTk]
  · rw [h1Irq, hIn1P.1, hIn1P.2.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.2, (hBr1Out d1').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
  · rw [h2Irq, hIn2P.1, hIn2P.2.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.2, (hBr2Out d2').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
private theorem csrSubsys_in_idle_projs (baseIn : CsrSubsysIn.qtype.interp)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1) :
    let _in5 : CsrSubsysIn.qtype.interp := qupd(baseIn with csrBus := m1IdleCsrBus.toQ)
    qget(_in5.rst) = 0#1 ∧ qget(_in5.ticks.tickAclk) = 1#1 ∧
    qget(_in5.coreUserSide) = qget(baseIn.coreUserSide) ∧ qget(_in5.csrBus) = m1IdleCsrBus.toQ := by
  rcases baseIn with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut, im, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hRst hAclk; subst hRst hAclk
  exact ⟨rfl, rfl, rfl, rfl⟩
private theorem cu_addr_facts :
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserControl) = 0x0800#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapLo) = 0x0802#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapHi) = 0x0803#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserUserValue) = 0x0804#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem qvec8_eta {α : Type} (v : QVec α 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7,
      v = .cons x0 (.cons x1 (.cons x2 (.cons x3
        (.cons x4 (.cons x5 (.cons x6 (.cons x7 .nil))))))) := by
  cases v with | cons x0 v => cases v with | cons x1 v => cases v with | cons x2 v =>
  cases v with | cons x3 v => cases v with | cons x4 v => cases v with | cons x5 v =>
  cases v with | cons x6 v => cases v with | cons x7 v => cases v with | nil =>
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
private theorem qCoreUser_boot0_cam_step (st : CoreUserState.qtype.interp) (side : CoreUserSideIn)
    {re : BitVec 1} {adr : BitVec 16} {wd : BitVec 32}
    (hp : side.protect = 0#1) (hc : (CoreUserState.ofQ st).csr.control = 1#2)
    (hml : (CoreUserState.ofQ st).csr.mapLo = boot0CoreUserMapLo)
    (hmh : (CoreUserState.ofQ st).csr.mapHi = boot0CoreUserMapHi)
    (huv : (CoreUserState.ofQ st).csr.userValue = boot0CoreUserUserVal) :
    let r := CoreUserState.ofQ (qCoreUser.stepFn st
      (0#1, CsrTxn.toQ { we := 0#1, re := re, adr := adr, wdata := wd }, side.toQ, ())).1
    r.cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
              fallbackUser := boot0CoreUserFallback } ∧
    r.pipe.enable1 = 1#1 ∧ r.pipe.invertPriv1 = 0#1 := by
  rw [← CoreUserState.toQ_ofQ st]; generalize CoreUserState.ofQ st = s at hc hml hmh huv ⊢
  rcases s with ⟨⟨c, ml, mh, uv, pr⟩, ⟨lt, us, fb⟩, ⟨e1, i1, cv, vm, cr, mr⟩, rb⟩
  rcases side with ⟨sp, asid, priv, du, dm⟩
  dsimp only at hp hc hml hmh huv; subst hp hc hml hmh huv
  rcases qvec8_eta lt with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rcases qvec8_eta us with ⟨_, _, _, _, _, _, _, _, rfl⟩
  dsimp only [QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, csrStorage, csrStorageInit,
    csrHit, qLoBits, protNext, qMapArray, qMapArrayGo, arrayIdxWidth, CoreUserState.qtype,
    CoreUserCsrState.qtype, CoreUserCamState.qtype, CoreUserPipeState.qtype, CoreUserIn.qtype,
    CoreUserSideIn.qtype, CoreUserOut.qtype, CoreUserState.toQ, CoreUserState.ofQ,
    CoreUserCsrState.toQ, CoreUserCsrState.ofQ, CoreUserCamState.toQ, CoreUserCamState.ofQ,
    CoreUserPipeState.toQ, CoreUserPipeState.ofQ, CsrTxn.toQ, CoreUserSideIn.toQ, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QVec.getD,
    QVec.modify, boot0CoreUserMapLo, boot0CoreUserMapHi, boot0CoreUserUserVal, boot0CoreUserLut,
    boot0CoreUserUsers, boot0CoreUserFallback]
  exact ⟨rfl, rfl, rfl⟩
private theorem qCoreUser_csr_steps (st : CoreUserState.qtype.interp) (side : CoreUserSideIn)
    {we re : BitVec 1} {adr : BitVec 16} {wd : BitVec 32} :
    let s := CoreUserState.ofQ st
    let r := (CoreUserState.ofQ (qCoreUser.stepFn st
      (0#1, CsrTxn.toQ { we := we, re := re, adr := adr, wdata := wd }, side.toQ, ())).1).csr
    (we = 0#1 → r = s.csr) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0802#16) → r.mapLo = wd ∧ r.mapHi = s.csr.mapHi ∧
      r.userValue = s.csr.userValue ∧ r.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0803#16) → r.mapLo = s.csr.mapLo ∧ r.mapHi = wd ∧
      r.userValue = s.csr.userValue ∧ r.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0804#16) → r.mapLo = s.csr.mapLo ∧ r.mapHi = s.csr.mapHi ∧
      r.userValue = wd.extractLsb' 0 18 ∧ r.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0800#16) → r.mapLo = s.csr.mapLo ∧ r.mapHi = s.csr.mapHi ∧
      r.userValue = s.csr.userValue ∧ r.control = wd.extractLsb' 0 2) := by
  rw [← CoreUserState.toQ_ofQ st]; generalize CoreUserState.ofQ st = s
  simp only [CoreUserState.ofQ_toQ]
  rcases s with ⟨⟨c, ml, mh, uv, pr⟩, cam, pipe, rb⟩
  rcases side with ⟨sp, asid, priv, du, dm⟩; have hA := cu_addr_facts
  let F := fun we re adr => (CoreUserState.ofQ (qCoreUser.stepFn
    (CoreUserState.mk ⟨c, ml, mh, uv, pr⟩ cam pipe rb).toQ
    (0#1, CsrTxn.toQ { we := we, re := re, adr := adr, wdata := wd },
      (⟨sp, asid, priv, du, dm⟩ : CoreUserSideIn).toQ, ())).1).csr
  change (we = 0#1 → F we re adr = _) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0802#16) → (F we re adr).mapLo = wd ∧
      (F we re adr).mapHi = mh ∧ (F we re adr).userValue = uv ∧ (F we re adr).control = c) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0803#16) → (F we re adr).mapLo = ml ∧
      (F we re adr).mapHi = wd ∧ (F we re adr).userValue = uv ∧ (F we re adr).control = c) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0804#16) → (F we re adr).mapLo = ml ∧
      (F we re adr).mapHi = mh ∧ (F we re adr).userValue = wd.extractLsb' 0 18 ∧
      (F we re adr).control = c) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0800#16) → (F we re adr).mapLo = ml ∧
      (F we re adr).mapHi = mh ∧ (F we re adr).userValue = uv ∧
      (F we re adr).control = wd.extractLsb' 0 2)
  generalize hR : F = fn
  dsimp only [F, QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, csrStorage, csrStorageInit,
    csrHit, qLoBits, protNext, CoreUserState.qtype, CoreUserCsrState.qtype,
    CoreUserCamState.qtype, CoreUserPipeState.qtype, CoreUserIn.qtype, CoreUserSideIn.qtype,
    CoreUserOut.qtype, CoreUserState.toQ, CoreUserState.ofQ, CoreUserCsrState.toQ,
    CoreUserCsrState.ofQ, CsrTxn.toQ, CoreUserSideIn.toQ, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct] at hR
  have hNe : (0x0802#16 == 0x0800#16) = false ∧ (0x0802#16 == 0x0803#16) = false ∧
    (0x0802#16 == 0x0804#16) = false ∧ (0x0803#16 == 0x0800#16) = false ∧
    (0x0803#16 == 0x0802#16) = false ∧ (0x0803#16 == 0x0804#16) = false ∧
    (0x0804#16 == 0x0800#16) = false ∧ (0x0804#16 == 0x0802#16) = false ∧
    (0x0804#16 == 0x0803#16) = false ∧ (0x0800#16 == 0x0802#16) = false ∧
    (0x0800#16 == 0x0803#16) = false ∧ (0x0800#16 == 0x0804#16) = false := by decide
  refine ⟨fun hw => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst hw; rw [← hR]; simp only [quartz_simp, hA.2.2.2.2, ↓reduceIte]
  all_goals
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rw [← hR]
    simp only [hA, hNe, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self, ↓reduceIte,
      and_self]
/-- **Live `qCsrSubsys` `CoreUser` Boot0 Init (`<= std3`):** 4 M1 writes + 1 idle CAM-eval cycle. -/
public theorem csrSubsys_m1_write_coreUser
    (baseIn : CsrSubsysIn.qtype.interp) (st0 : CsrSubsysState.interp)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1)
    (hBr : CsrBridgeIdleInv (CsrBridgeState.ofQ st0.1))
    (hProt : qget(baseIn.coreUserSide.protect) = 0#1)
    (hAsid : qget(baseIn.coreUserSide.satpAsid) = 0#9)
    (hPriv : qget(baseIn.coreUserSide.privilege) = PrivMode.machine.toQ) :
    let st1 := stepCsrSubsysM1Wr baseIn st0 (M1_COREUSER_BASE + 0x08#32) boot0CoreUserMapLo
    let st2 := stepCsrSubsysM1Wr baseIn st1 (M1_COREUSER_BASE + 0x0c#32) boot0CoreUserMapHi
    let st3 := stepCsrSubsysM1Wr baseIn st2 (M1_COREUSER_BASE + 0x10#32)
                 (BitVec.setWidth 32 boot0CoreUserUserVal)
    let st4 := stepCsrSubsysM1Wr baseIn st3 M1_COREUSER_BASE 1#32
    let st5 := (qCsrSubsys.stepFn st4 qupd(baseIn with csrBus := m1IdleCsrBus.toQ)).1
    let cu := CoreUserState.ofQ st5.2.2.2.2.2.2.1
    cu.csr.control = 1#2 ∧ cu.csr.mapLo = boot0CoreUserMapLo ∧
    cu.csr.mapHi = boot0CoreUserMapHi ∧ cu.csr.userValue = boot0CoreUserUserVal ∧
    cu.cam.lut = boot0CoreUserLut ∧ cu.cam.users = boot0CoreUserUsers ∧
    cu.cam.fallbackUser = boot0CoreUserFallback ∧
    cu.pipe.enable1 = 1#1 ∧ cu.pipe.invertPriv1 = 0#1 ∧
    cu.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧ cu.pipe.vexMm = 1#1 ∧
    CsrBridgeIdleInv (CsrBridgeState.ofQ st5.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st5.1) := by
  have hInM1 : InM1CsrAddr (M1_COREUSER_BASE + 0x08#32) ∧ InM1CsrAddr (M1_COREUSER_BASE + 0x0c#32) ∧
      InM1CsrAddr (M1_COREUSER_BASE + 0x10#32) ∧ InM1CsrAddr M1_COREUSER_BASE := by
    unfold InM1CsrAddr M1_COREUSER_BASE; decide
  have hAdr : (M1_COREUSER_BASE + 0x08#32).extractLsb' 2 16 = 0x0802#16 ∧
      (M1_COREUSER_BASE + 0x0c#32).extractLsb' 2 16 = 0x0803#16 ∧
      (M1_COREUSER_BASE + 0x10#32).extractLsb' 2 16 = 0x0804#16 ∧
      M1_COREUSER_BASE.extractLsb' 2 16 = 0x0800#16 := by decide
  suffices hMain : ∀ (st1 st2 st3 st4 st5 : CsrSubsysState.interp),
      st1 = stepCsrSubsysM1Wr baseIn st0 (M1_COREUSER_BASE + 0x08#32) boot0CoreUserMapLo →
      st2 = stepCsrSubsysM1Wr baseIn st1 (M1_COREUSER_BASE + 0x0c#32) boot0CoreUserMapHi →
      st3 = stepCsrSubsysM1Wr baseIn st2 (M1_COREUSER_BASE + 0x10#32)
              (BitVec.setWidth 32 boot0CoreUserUserVal) →
      st4 = stepCsrSubsysM1Wr baseIn st3 M1_COREUSER_BASE 1#32 →
      st5 = (qCsrSubsys.stepFn st4 qupd(baseIn with csrBus := m1IdleCsrBus.toQ)).1 →
      let cu := CoreUserState.ofQ st5.2.2.2.2.2.2.1
      cu.csr.control = 1#2 ∧ cu.csr.mapLo = boot0CoreUserMapLo ∧
      cu.csr.mapHi = boot0CoreUserMapHi ∧ cu.csr.userValue = boot0CoreUserUserVal ∧
      cu.cam.lut = boot0CoreUserLut ∧ cu.cam.users = boot0CoreUserUsers ∧
      cu.cam.fallbackUser = boot0CoreUserFallback ∧
      cu.pipe.enable1 = 1#1 ∧ cu.pipe.invertPriv1 = 0#1 ∧
      cu.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧ cu.pipe.vexMm = 1#1 ∧
      CsrBridgeIdleInv (CsrBridgeState.ofQ st5.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st5.1) from
    hMain _ _ _ _ _ rfl rfl rfl rfl rfl
  intro st1 st2 st3 st4 st5 hst1 hst2 hst3 hst4 hst5
  let side := CoreUserSideIn.ofQ qget(baseIn.coreUserSide)
  have hSideRt : side.toQ = qget(baseIn.coreUserSide) := CoreUserSideIn.toQ_ofQ _
  have qCu0 := fun x => (@qCoreUser_csr_steps x side 0#1 0#1 0#16 0#32).1 rfl
  have m1W := csrSubsys_m1Wr_steps baseIn
  have hw1 := m1W st0 _ st1 _ boot0CoreUserMapLo hRst hAclk hBr hInM1.1 rfl hst1
  have hw2 := m1W st1 _ st2 _ boot0CoreUserMapHi hRst hAclk hw1.1 hInM1.2.1 rfl hst2
  have hw3 := m1W st2 _ st3 _ (BitVec.setWidth 32 boot0CoreUserUserVal) hRst hAclk hw2.1 hInM1.2.2.1
    rfl hst3
  have hw4 := m1W st3 _ st4 _ 1#32 hRst hAclk hw3.1 hInM1.2.2.2 rfl hst4
  let c (s : CsrSubsysState.interp) := CoreUserState.ofQ s.2.2.2.2.2.2.1
  have hCu1 : (c st1).csr.mapLo = boot0CoreUserMapLo := by
    dsimp only [c]; rw [hw1.2.1.2, hw1.2.1.1, hAdr.1, ← hSideRt, qCu0 _]
    exact ((qCoreUser_csr_steps _ side).2.1 rfl).1
  have hCu2 : (c st2).csr.mapLo = boot0CoreUserMapLo ∧ (c st2).csr.mapHi = boot0CoreUserMapHi := by
    dsimp only [c]; rw [hw2.2.1.2, hw2.2.1.1, hAdr.2.1, ← hSideRt, qCu0 _]
    exact ⟨((qCoreUser_csr_steps _ side).2.2.1 rfl).1.trans hCu1,
      ((qCoreUser_csr_steps _ side).2.2.1 rfl).2.1⟩
  have hCu3 : (c st3).csr.mapLo = boot0CoreUserMapLo ∧ (c st3).csr.mapHi = boot0CoreUserMapHi ∧
      (c st3).csr.userValue = boot0CoreUserUserVal := by
    have ha := (@qCoreUser_csr_steps st2.2.2.2.2.2.2.1 side 1#1 0#1 0x0804#16
      (BitVec.setWidth 32 boot0CoreUserUserVal)).2.2.2.1 rfl
    dsimp only [c]; rw [hw3.2.1.2, hw3.2.1.1, hAdr.2.2.1, ← hSideRt, qCu0 _]
    exact ⟨ha.1.trans hCu2.1, ha.2.1.trans hCu2.2, ha.2.2.1.trans (by decide)⟩
  have hCu4 : (c st4).csr.control = 1#2 ∧ (c st4).csr.mapLo = boot0CoreUserMapLo ∧
      (c st4).csr.mapHi = boot0CoreUserMapHi ∧ (c st4).csr.userValue = boot0CoreUserUserVal ∧
      (c st4).cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                      fallbackUser := boot0CoreUserFallback } ∧
      (c st4).pipe.enable1 = 1#1 ∧ (c st4).pipe.invertPriv1 = 0#1 := by
    dsimp only [c]; rw [hw4.2.1.2, hw4.2.1.1, hAdr.2.2.2, ← hSideRt]
    let m4 := (qCoreUser.stepFn st3.2.2.2.2.2.2.1
      (0#1, CsrTxn.toQ { we := 1#1, re := 0#1, adr := 0x0800#16, wdata := 1#32 }, side.toQ, ())).1
    have ha := (@qCoreUser_csr_steps st3.2.2.2.2.2.2.1 side 1#1 0#1 0x0800#16 1#32).2.2.2.2 rfl
    have hb1 := (@qCoreUser_csr_steps m4 side 0#1 0#1 0#16 0#32).1 rfl
    have hc4 : (CoreUserState.ofQ m4).csr.control = 1#2 := ha.2.2.2.trans (by decide)
    have hml4 := ha.1.trans hCu3.1; have hmh4 := ha.2.1.trans hCu3.2.1
    have huv4 := ha.2.2.1.trans hCu3.2.2
    have hCam := qCoreUser_boot0_cam_step (re := 0#1) (adr := 0#16) (wd := 0#32) m4 side
      hProt hc4 hml4 hmh4 huv4
    exact ⟨by rw [hb1]; exact hc4, by rw [hb1]; exact hml4, by rw [hb1]; exact hmh4,
           by rw [hb1]; exact huv4, hCam.1, hCam.2.1, hCam.2.2⟩
  let in5 : CsrSubsysIn.qtype.interp := qupd(baseIn with csrBus := m1IdleCsrBus.toQ)
  have hIn5 := csrSubsys_in_idle_projs baseIn hRst hAclk
  obtain ⟨d5, h5Br, h5Cu, _⟩ := qCsrSubsys_step_br_cu_tm st4 in5
  dsimp only [in5] at h5Br h5Cu
  let bo5 := (csrBridgeFn QType.interp QType.interpFn).interp (0#1, st4.1, m1IdleCsrBus.toQ, d5, ())
  have hTk : ((1#1 : BitVec 1) != 0#1) = true := by decide
  have hBr5 : CsrBridgeIdleInv (CsrBridgeState.ofQ st5.1) ∧
      (CsrTxn.ofQ qget(bo5.txn)).we = 0#1 := by
    have hO := br_idle_step (CsrBridgeState.ofQ st4.1) 0#1 0#30 0#30 0#4 0#32 d5 hw4.1
    have hrt : bo5 = CsrBridgeStepOut.toQ (stepCsrBr (CsrBridgeState.ofQ st4.1) m1IdleCsrBus d5) :=
      by dsimp only [bo5]; rw [← csrBridgeFn_eq_stepCsrBr, CsrBridgeState.toQ_ofQ]
    rw [hst5, h5Br, hIn5.2.1, hIn5.1, hIn5.2.2.2]; simp only [hTk, ↓reduceIte]
    change CsrBridgeIdleInv (CsrBridgeState.ofQ qget(bo5.next)) ∧ _
    rw [hrt]; dsimp only [CsrBridgeStepOut.toQ, QPath.get, QType.structGetAt, m1IdleCsrBus]
    rw [CsrBridgeState.ofQ_toQ, CsrTxn.ofQ_toQ]; exact ⟨hO.1, hO.2.2⟩
  have hCu5Eq : CoreUserState.ofQ st5.2.2.2.2.2.2.1 = CoreUserState.ofQ (qCoreUser.stepFn
      st4.2.2.2.2.2.2.1 (0#1, (CsrTxn.ofQ qget(bo5.txn)).toQ, side.toQ, ())).1 := by
    rw [hst5, h5Cu, hIn5.2.1, hIn5.1, hIn5.2.2.2, hIn5.2.2.1, CsrTxn.toQ_ofQ, hSideRt]
    simp only [hTk, ↓reduceIte]; rfl
  let txn5 := CsrTxn.ofQ qget(bo5.txn)
  have hCu5Eq' : CoreUserState.ofQ st5.2.2.2.2.2.2.1 = CoreUserState.ofQ (qCoreUser.stepFn
      (c st4).toQ (0#1, txn5.toQ, side.toQ, ())).1 := by rw [hCu5Eq, CoreUserState.toQ_ofQ]
  have hVex := qCoreUser_boot0_yields_0x18 (c st4) txn5 side hCu4.1 hCu4.2.1 hCu4.2.2.1 hCu4.2.2.2.1
    (by rw [hCu4.2.2.2.2.1]) (by rw [hCu4.2.2.2.2.1]) (by rw [hCu4.2.2.2.2.1])
    hCu4.2.2.2.2.2.1 hCu4.2.2.2.2.2.2 hAsid hPriv
  dsimp only [CoreUserIn.toQ] at hVex; rw [← hCu5Eq'] at hVex
  have hCsrHold : (CoreUserState.ofQ st5.2.2.2.2.2.2.1).csr = (c st4).csr := by
    rw [hCu5Eq]
    change (CoreUserState.ofQ (qCoreUser.stepFn _ (0#1, txn5.toQ, side.toQ, ())).1).csr = _
    rcases hT : txn5 with ⟨w, r, a, d⟩
    have hw : w = 0#1 := by have h := hBr5.2; change txn5.we = 0#1 at h; rw [hT] at h; exact h
    subst hw; exact (@qCoreUser_csr_steps _ side 0#1 r a d).1 rfl
  exact ⟨hCsrHold.symm ▸ hCu4.1, hCsrHold.symm ▸ hCu4.2.1,
    hCsrHold.symm ▸ hCu4.2.2.1, hCsrHold.symm ▸ hCu4.2.2.2.1,
    hVex.2.2.2.1, hVex.2.2.2.2.1, hVex.2.2.2.2.2.1, hVex.2.2.2.2.2.2.1, hVex.2.2.2.2.2.2.2,
    hVex.2.1, hVex.2.2.1, hBr5.1, hBr5.1.to_hwInv⟩
private theorem irq13_addr_facts :
    (BitVec.cast rfl ((9#6 : BitVec 6) ++ (1#10 : BitVec 10)) : BitVec 16) = 0x2401#16 ∧
    (BitVec.cast rfl ((9#6 : BitVec 6) ++ (2#10 : BitVec 10)) : BitVec 16) = 0x2402#16 ∧
    (BitVec.cast rfl ((9#6 : BitVec 6) ++ (4#10 : BitVec 10)) : BitVec 16) = 0x2404#16 ∧
    (BitVec.cast rfl ((9#6 : BitVec 6) ++ (5#10 : BitVec 10)) : BitVec 16) = 0x2405#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem irqBank13_csr_steps (cur : IrqBankState.interp) (raw : BitVec 16)
    {we : BitVec 1} {adr : BitVec 16} {wd : BitVec 32} :
    let r := ((irqBankStepFn QType.interp QType.interpFn).interp
      (cur, (0#1, 9#6, 0#16, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd },
        raw, ()))).1.1
    (we = 0#1 → r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    ((we, adr) = (1#1, 0x2401#16) → r.1.2.1 = wd.extractLsb' 0 16 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    ((we, adr) = (1#1, 0x2402#16) → r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = wd.extractLsb' 0 16 ∧
      r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    ((we, adr) = (1#1, 0x2404#16) → r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.1 = (wd.extractLsb' 0 16, 1#1, ()) ∧ r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    ((we, adr) = (1#1, 0x2405#16) → r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.2.1 = wd.extractLsb' 0 16) := by
  rcases cur with ⟨⟨⟨⟨sS, sR, ⟨⟩⟩, ed, po, ⟨pS, pR, ⟨⟩⟩, en, ⟨⟩⟩, rb, ⟨⟩⟩, aon, ⟨⟩⟩
  have hA := irq13_addr_facts
  let F := fun we adr => ((irqBankStepFn QType.interp QType.interpFn).interp
    (((((sS, sR, ()), ed, po, (pS, pR, ()), en, ()), rb, ()), aon, ()),
      (0#1, 9#6, 0#16, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd }, raw, ()))).1.1
  rw [show ((irqBankStepFn QType.interp QType.interpFn).interp
    (((((sS, sR, ()), ed, po, (pS, pR, ()), en, ()), rb, ()), aon, ()),
      (0#1, 9#6, 0#16, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd }, raw, ()))).1.1 =
    F we adr from rfl]
  generalize hR : F = fn
  dsimp only [F, irqBankStepFn, stepIrqBankAclk, stepEventMgrCsrDyn, stepCsrPulseRegDyn,
    csrStorageDyn, csrHitDyn, qLoBits, CsrTxn.toQ, IrqBankState, IrqBankStateRec.qtype,
    IrqBankAclkState, IrqBankAclkStateRec.qtype, EventMgrCsrState, CsrPulseReg,
    IrqBankStepIn.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct] at hR
  have hNe : (0x2401#16 == 0x2402#16) = false ∧ (0x2401#16 == 0x2405#16) = false ∧
    (0x2402#16 == 0x2401#16) = false ∧ (0x2402#16 == 0x2405#16) = false ∧
    (0x2404#16 == 0x2401#16) = false ∧ (0x2404#16 == 0x2402#16) = false ∧
    (0x2404#16 == 0x2405#16) = false ∧ (0x2405#16 == 0x2401#16) = false ∧
    (0x2405#16 == 0x2402#16) = false := by decide
  refine ⟨fun hw => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst hw; rw [← hR]; simp only [quartz_simp, hA.2.2.2.2, ↓reduceIte, and_self]
  all_goals
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [← hR]
    simp only [hA, hNe, quartz_simp, beq_self_eq_true, ↓reduceIte, and_self]
/-- **Live `qCsrSubsys` `IrqArray13` Boot0 Arming (`<= std3`):** 4 M1 writes to bank 9. -/
public theorem csrSubsys_m1_write_irqArray13
    (baseIn : CsrSubsysIn.qtype.interp) (st0 : CsrSubsysState.interp)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1)
    (hBr : CsrBridgeIdleInv (CsrBridgeState.ofQ st0.1)) :
    let st1 := stepCsrSubsysM1Wr baseIn st0 (M1_IRQARRAY13_BASE + 0x04#32) 0xFFFF_FFFF#32
    let st2 := stepCsrSubsysM1Wr baseIn st1 (M1_IRQARRAY13_BASE + 0x08#32) 0xFFFF_FFFF#32
    let st3w := (qCsrSubsys.stepFn st2 qupd(baseIn with
      csrBus := (m1WriteCsrBus (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32).toQ)).1
    let st3 := stepCsrSubsysM1Wr baseIn st2 (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32
    let st4 := stepCsrSubsysM1Wr baseIn st3 (M1_IRQARRAY13_BASE + 0x14#32) 0xFFFF_FFFF#32
    let b3w := QVec.getD IrqBankState.default st3w.2.1 13
    let b4  := QVec.getD IrqBankState.default st4.2.1 13
    b3w.1.1.2.2.2.1 = (0xFFFF#16, 1#1, ()) ∧
    b4.1.1.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.2.2.1 = 0xFFFF#16 ∧
    CsrBridgeIdleInv (CsrBridgeState.ofQ st4.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st4.1) := by
  have hInM1 : InM1CsrAddr (M1_IRQARRAY13_BASE + 0x04#32) ∧
      InM1CsrAddr (M1_IRQARRAY13_BASE + 0x08#32) ∧ InM1CsrAddr (M1_IRQARRAY13_BASE + 0x10#32) ∧
      InM1CsrAddr (M1_IRQARRAY13_BASE + 0x14#32) := by unfold InM1CsrAddr M1_IRQARRAY13_BASE; decide
  have hAdr : (M1_IRQARRAY13_BASE + 0x04#32).extractLsb' 2 16 = 0x2401#16 ∧
      (M1_IRQARRAY13_BASE + 0x08#32).extractLsb' 2 16 = 0x2402#16 ∧
      (M1_IRQARRAY13_BASE + 0x10#32).extractLsb' 2 16 = 0x2404#16 ∧
      (M1_IRQARRAY13_BASE + 0x14#32).extractLsb' 2 16 = 0x2405#16 := by decide
  suffices hMain : ∀ (st1 st2 st3w st3 st4 : CsrSubsysState.interp),
      st1 = stepCsrSubsysM1Wr baseIn st0 (M1_IRQARRAY13_BASE + 0x04#32) 0xFFFF_FFFF#32 →
      st2 = stepCsrSubsysM1Wr baseIn st1 (M1_IRQARRAY13_BASE + 0x08#32) 0xFFFF_FFFF#32 →
      st3w = (qCsrSubsys.stepFn st2 qupd(baseIn with
        csrBus := (m1WriteCsrBus (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32).toQ)).1 →
      st3 = stepCsrSubsysM1Wr baseIn st2 (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32 →
      st4 = stepCsrSubsysM1Wr baseIn st3 (M1_IRQARRAY13_BASE + 0x14#32) 0xFFFF_FFFF#32 →
      let b3w := QVec.getD IrqBankState.default st3w.2.1 13
      let b4  := QVec.getD IrqBankState.default st4.2.1 13
      b3w.1.1.2.2.2.1 = (0xFFFF#16, 1#1, ()) ∧
      b4.1.1.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.2.2.1 = 0xFFFF#16 ∧
      CsrBridgeIdleInv (CsrBridgeState.ofQ st4.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st4.1) from
    hMain _ _ _ _ _ rfl rfl rfl rfl rfl
  intro st1 st2 st3w st3 st4 hst1 hst2 hst3w hst3 hst4
  let raw := QVec.getD 0#16 qget(baseIn.irqBanks) 13
  let b (s : CsrSubsysState.interp) := (QVec.getD IrqBankState.default s.2.1 13).1.1
  have m1W := csrSubsys_m1Wr_steps baseIn
  have qI := fun c => (@irqBank13_csr_steps c raw 0#1 0#16 0#32).1 rfl
  have hw1 := m1W st0 _ st1 _ 0xFFFF_FFFF#32 hRst hAclk hBr hInM1.1 rfl hst1
  have hw2 := m1W st1 _ st2 _ 0xFFFF_FFFF#32 hRst hAclk hw1.1 hInM1.2.1 rfl hst2
  have hw3 := m1W st2 st3w st3 _ 0xFFFF_FFFF#32 hRst hAclk hw2.1 hInM1.2.2.1 hst3w hst3
  have hw4 := m1W st3 _ st4 _ 0xFFFF_FFFF#32 hRst hAclk hw3.1 hInM1.2.2.2 rfl hst4
  have h1 : (b st1).2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [hw1.2.2.2.2, (qI _).1, hw1.2.2.2.1, hAdr.1]
    exact ((irqBank13_csr_steps _ raw).2.1 rfl).1.trans (by decide)
  have h2 : (b st2).2.1 = 0xFFFF#16 ∧ (b st2).2.2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [hw2.2.2.2.2, (qI _).1, (qI _).2.1, hw2.2.2.2.1, hAdr.2.1]
    exact ⟨((irqBank13_csr_steps _ raw).2.2.1 rfl).1.trans h1,
      ((irqBank13_csr_steps _ raw).2.2.1 rfl).2.1.trans (by decide)⟩
  have h3w : (b st3w).2.2.2.1 = (0xFFFF#16, 1#1, ()) := by
    dsimp only [b]; rw [hw3.2.2.2.1, hAdr.2.2.1]
    exact ((irqBank13_csr_steps _ raw).2.2.2.1 rfl).2.2.1
  have h3 : (b st3).2.1 = 0xFFFF#16 ∧ (b st3).2.2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [hw3.2.2.2.2, (qI _).1, (qI _).2.1, hw3.2.2.2.1, hAdr.2.2.1]
    exact ⟨((irqBank13_csr_steps _ raw).2.2.2.1 rfl).1.trans h2.1,
      ((irqBank13_csr_steps _ raw).2.2.2.1 rfl).2.1.trans h2.2⟩
  have h4 : (b st4).2.1 = 0xFFFF#16 ∧ (b st4).2.2.1 = 0xFFFF#16 ∧
      (b st4).2.2.2.2.1 = 0xFFFF#16 := by
    have hb := (@irqBank13_csr_steps (QVec.getD IrqBankState.default st3.2.1 13) raw
      1#1 0x2405#16 0xFFFF_FFFF#32).2.2.2.2 rfl
    dsimp only [b]; rw [hw4.2.2.2.2, (qI _).1, (qI _).2.1, (qI _).2.2, hw4.2.2.2.1, hAdr.2.2.2]
    exact ⟨hb.1.trans h3.1, hb.2.1.trans h3.2, hb.2.2.trans (by decide)⟩
  exact ⟨h3w, h4.1, h4.2.1, h4.2.2, hw4.1, hw4.1.to_hwInv⟩
private theorem tm_addr_facts :
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerLoad) = 0x7000#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerReload) = 0x7001#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEn) = 0x7002#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEvPending) = 0x7006#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEvEnable) = 0x7007#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem qCramsocTimer_csr_steps (st : CramsocTimerState.qtype.interp)
    {we : BitVec 1} {adr : BitVec 16} {wd : BitVec 32} :
    let s := CramsocTimerState.ofQ st
    let c := (CramsocTimerState.ofQ (qCramsocTimer.stepFn st
      (0#1, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd }, ())).1).csr
    (we = 0#1 → c.load = s.csr.load ∧ c.reload = s.csr.reload ∧ c.en = s.csr.en ∧
      c.enable = s.csr.enable) ∧
    ((we, adr) = (1#1, 0x7007#16) → c.enable = wd.extractLsb' 0 1) ∧
    ((we, adr) = (1#1, 0x7006#16) → c.pendingR = wd.extractLsb' 0 1 ∧ c.pendingRe = 1#1 ∧
      c.enable = s.csr.enable) ∧
    ((we, adr) = (1#1, 0x7002#16) → c.load = s.csr.load ∧ c.reload = s.csr.reload ∧
      c.en = wd.extractLsb' 0 1 ∧ c.enable = s.csr.enable) ∧
    ((we, adr) = (1#1, 0x7000#16) → c.load = wd ∧ c.reload = s.csr.reload ∧ c.en = s.csr.en ∧
      c.enable = s.csr.enable) ∧
    ((we, adr) = (1#1, 0x7001#16) → c.load = s.csr.load ∧ c.reload = wd ∧ c.en = s.csr.en ∧
      c.enable = s.csr.enable) := by
  rw [← CramsocTimerState.toQ_ofQ st]; generalize CramsocTimerState.ofQ st = s
  simp only [CramsocTimerState.ofQ_toQ]
  rcases s with ⟨⟨ld, rl, en, us, ur, pr, pd, ev⟩, core, rb⟩; have hA := tm_addr_facts
  let F := fun we adr => (CramsocTimerState.ofQ (qCramsocTimer.stepFn
    (CramsocTimerState.mk ⟨ld, rl, en, us, ur, pr, pd, ev⟩ core rb).toQ
    (0#1, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd }, ())).1).csr
  rw [show (CramsocTimerState.ofQ (qCramsocTimer.stepFn
    (CramsocTimerState.mk ⟨ld, rl, en, us, ur, pr, pd, ev⟩ core rb).toQ
    (0#1, CsrTxn.toQ { we := we, re := 0#1, adr := adr, wdata := wd }, ())).1).csr =
    F we adr from rfl]
  generalize hR : F = fn
  dsimp only [F, QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer, stepCsrPulseReg,
    csrStorage, csrStorageInit, csrHit, qLoBits, CramsocTimerState.qtype,
    CramsocTimerCsrState.qtype, CramsocTimerCoreState.qtype, CramsocTimerIn.qtype,
    CramsocTimerOut.qtype, CramsocTimerState.toQ, CramsocTimerState.ofQ,
    CramsocTimerCsrState.toQ, CramsocTimerCsrState.ofQ, CsrTxn.toQ, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct] at hR
  have hNe : (0x7006#16 == 0x7007#16) = false ∧ (0x7002#16 == 0x7000#16) = false ∧
    (0x7002#16 == 0x7001#16) = false ∧ (0x7002#16 == 0x7007#16) = false ∧
    (0x7000#16 == 0x7001#16) = false ∧ (0x7000#16 == 0x7002#16) = false ∧
    (0x7000#16 == 0x7007#16) = false ∧ (0x7001#16 == 0x7000#16) = false ∧
    (0x7001#16 == 0x7002#16) = false ∧ (0x7001#16 == 0x7007#16) = false := by decide
  refine ⟨fun hw => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst hw; rw [← hR]; simp only [quartz_simp, hA.2.2.2.2.2, ↓reduceIte, and_self]
  all_goals
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [← hR]
    simp only [hA, hNe, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self, ↓reduceIte,
      and_self]
/-- **Live `qCsrSubsys` `CramsocTimer` 1 ms Init (`<= std3`):** 6 M1 writes to bank 28. -/
public theorem csrSubsys_m1_write_timer0
    (baseIn : CsrSubsysIn.qtype.interp) (st0 : CsrSubsysState.interp)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1)
    (hBr : CsrBridgeIdleInv (CsrBridgeState.ofQ st0.1)) :
    let st1 := stepCsrSubsysM1Wr baseIn st0 (M1_TIMER0_BASE + 0x1c#32) 0#32
    let st2w := (qCsrSubsys.stepFn st1 qupd(baseIn with
      csrBus := (m1WriteCsrBus (M1_TIMER0_BASE + 0x18#32) 1#32).toQ)).1
    let st2 := stepCsrSubsysM1Wr baseIn st1 (M1_TIMER0_BASE + 0x18#32) 1#32
    let st3 := stepCsrSubsysM1Wr baseIn st2 (M1_TIMER0_BASE + 0x08#32) 0#32
    let st4 := stepCsrSubsysM1Wr baseIn st3 M1_TIMER0_BASE 0#32
    let st5 := stepCsrSubsysM1Wr baseIn st4 (M1_TIMER0_BASE + 0x04#32) BOOT0_TIMER0_RELOAD
    let st6 := stepCsrSubsysM1Wr baseIn st5 (M1_TIMER0_BASE + 0x08#32) 1#32
    let t2w := CramsocTimerState.ofQ st2w.2.2.2.2.1
    let t6  := CramsocTimerState.ofQ st6.2.2.2.2.1
    t2w.csr.pendingR = 1#1 ∧ t2w.csr.pendingRe = 1#1 ∧
    t6.csr.load = 0#32 ∧ t6.csr.reload = BOOT0_TIMER0_RELOAD ∧
    t6.csr.en = 1#1 ∧ t6.csr.enable = 0#1 ∧
    CsrBridgeIdleInv (CsrBridgeState.ofQ st6.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st6.1) := by
  have hInM1 : InM1CsrAddr (M1_TIMER0_BASE + 0x1c#32) ∧ InM1CsrAddr (M1_TIMER0_BASE + 0x18#32) ∧
      InM1CsrAddr (M1_TIMER0_BASE + 0x08#32) ∧ InM1CsrAddr M1_TIMER0_BASE ∧
      InM1CsrAddr (M1_TIMER0_BASE + 0x04#32) := by unfold InM1CsrAddr M1_TIMER0_BASE; decide
  have hAdr : (M1_TIMER0_BASE + 0x1c#32).extractLsb' 2 16 = 0x7007#16 ∧
      (M1_TIMER0_BASE + 0x18#32).extractLsb' 2 16 = 0x7006#16 ∧
      (M1_TIMER0_BASE + 0x08#32).extractLsb' 2 16 = 0x7002#16 ∧
      M1_TIMER0_BASE.extractLsb' 2 16 = 0x7000#16 ∧
      (M1_TIMER0_BASE + 0x04#32).extractLsb' 2 16 = 0x7001#16 := by decide
  suffices hMain : ∀ (st1 st2w st2 st3 st4 st5 st6 : CsrSubsysState.interp),
      st1 = stepCsrSubsysM1Wr baseIn st0 (M1_TIMER0_BASE + 0x1c#32) 0#32 →
      st2w = (qCsrSubsys.stepFn st1 qupd(baseIn with
        csrBus := (m1WriteCsrBus (M1_TIMER0_BASE + 0x18#32) 1#32).toQ)).1 →
      st2 = stepCsrSubsysM1Wr baseIn st1 (M1_TIMER0_BASE + 0x18#32) 1#32 →
      st3 = stepCsrSubsysM1Wr baseIn st2 (M1_TIMER0_BASE + 0x08#32) 0#32 →
      st4 = stepCsrSubsysM1Wr baseIn st3 M1_TIMER0_BASE 0#32 →
      st5 = stepCsrSubsysM1Wr baseIn st4 (M1_TIMER0_BASE + 0x04#32) BOOT0_TIMER0_RELOAD →
      st6 = stepCsrSubsysM1Wr baseIn st5 (M1_TIMER0_BASE + 0x08#32) 1#32 →
      let t2w := CramsocTimerState.ofQ st2w.2.2.2.2.1
      let t6  := CramsocTimerState.ofQ st6.2.2.2.2.1
      t2w.csr.pendingR = 1#1 ∧ t2w.csr.pendingRe = 1#1 ∧
      t6.csr.load = 0#32 ∧ t6.csr.reload = BOOT0_TIMER0_RELOAD ∧
      t6.csr.en = 1#1 ∧ t6.csr.enable = 0#1 ∧
      CsrBridgeIdleInv (CsrBridgeState.ofQ st6.1) ∧ CsrBridgeHwInv (CsrBridgeState.ofQ st6.1) from
    hMain _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  intro st1 st2w st2 st3 st4 st5 st6 hst1 hst2w hst2 hst3 hst4 hst5 hst6
  let t (s : CsrSubsysState.interp) := (CramsocTimerState.ofQ s.2.2.2.2.1).csr
  have m1W := csrSubsys_m1Wr_steps baseIn
  have qT := fun s => (@qCramsocTimer_csr_steps s 0#1 0#16 0#32).1 rfl
  have hw1 := m1W st0 _ st1 _ 0#32 hRst hAclk hBr hInM1.1 rfl hst1
  have hw2 := m1W st1 st2w st2 _ 1#32 hRst hAclk hw1.1 hInM1.2.1 hst2w hst2
  have hw3 := m1W st2 _ st3 _ 0#32 hRst hAclk hw2.1 hInM1.2.2.1 rfl hst3
  have hw4 := m1W st3 _ st4 _ 0#32 hRst hAclk hw3.1 hInM1.2.2.2.1 rfl hst4
  have hw5 := m1W st4 _ st5 _ BOOT0_TIMER0_RELOAD hRst hAclk hw4.1 hInM1.2.2.2.2 rfl hst5
  have hw6 := m1W st5 _ st6 _ 1#32 hRst hAclk hw5.1 hInM1.2.2.1 rfl hst6
  have h1 : (t st1).enable = 0#1 := by
    dsimp only [t]; rw [hw1.2.2.1.2, (qT _).2.2.2, hw1.2.2.1.1, hAdr.1]
    exact ((qCramsocTimer_csr_steps _).2.1 rfl).trans (by decide)
  have h2w : (t st2w).pendingR = 1#1 ∧ (t st2w).pendingRe = 1#1 := by
    dsimp only [t]; rw [hw2.2.2.1.1, hAdr.2.1]
    exact ⟨((qCramsocTimer_csr_steps _).2.2.1 rfl).1.trans (by decide),
      ((qCramsocTimer_csr_steps _).2.2.1 rfl).2.1⟩
  have h2 : (t st2).enable = 0#1 := by
    dsimp only [t]; rw [hw2.2.2.1.2, (qT _).2.2.2, hw2.2.2.1.1, hAdr.2.1]
    exact ((qCramsocTimer_csr_steps _).2.2.1 rfl).2.2.trans h1
  have h3 : (t st3).enable = 0#1 := by
    dsimp only [t]; rw [hw3.2.2.1.2, (qT _).2.2.2, hw3.2.2.1.1, hAdr.2.2.1]
    exact ((qCramsocTimer_csr_steps _).2.2.2.1 rfl).2.2.2.trans h2
  have h4 : (t st4).load = 0#32 ∧ (t st4).enable = 0#1 := by
    dsimp only [t]; rw [hw4.2.2.1.2, (qT _).1, (qT _).2.2.2, hw4.2.2.1.1, hAdr.2.2.2.1]
    exact ⟨((qCramsocTimer_csr_steps _).2.2.2.2.1 rfl).1,
      ((qCramsocTimer_csr_steps _).2.2.2.2.1 rfl).2.2.2.trans h3⟩
  have h5 : (t st5).load = 0#32 ∧ (t st5).reload = BOOT0_TIMER0_RELOAD ∧ (t st5).enable = 0#1 := by
    have hb := (@qCramsocTimer_csr_steps st4.2.2.2.2.1 1#1 0x7001#16 BOOT0_TIMER0_RELOAD).2.2.2.2.2
      rfl
    dsimp only [t]; rw [hw5.2.2.1.2, (qT _).1, (qT _).2.1, (qT _).2.2.2, hw5.2.2.1.1, hAdr.2.2.2.2]
    exact ⟨hb.1.trans h4.1, hb.2.1, hb.2.2.2.trans h4.2⟩
  have h6 : (t st6).load = 0#32 ∧ (t st6).reload = BOOT0_TIMER0_RELOAD ∧ (t st6).en = 1#1 ∧
      (t st6).enable = 0#1 := by
    have hb := (@qCramsocTimer_csr_steps st5.2.2.2.2.1 1#1 0x7002#16 1#32).2.2.2.1 rfl
    dsimp only [t]; rw [hw6.2.2.1.2, (qT _).1, (qT _).2.1, (qT _).2.2.1, (qT _).2.2.2, hw6.2.2.1.1,
      hAdr.2.2.1]
    exact ⟨hb.1.trans h5.1, hb.2.1.trans h5.2.1, hb.2.2.1.trans (by decide), hb.2.2.2.trans h5.2.2⟩
  exact ⟨h2w.1, h2w.2, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2, hw6.1, hw6.1.to_hwInv⟩
/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide` / `bv_decide`) -/
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qAxiCrossbar_m0_axilite_read_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m0_axilite_read_roundtrip
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qAxiCrossbar_m0_axilite_write_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m0_axilite_write_roundtrip
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qAxiCrossbar_m1_csr_read_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m1_csr_read_roundtrip
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qAxiCrossbar_m1_csr_write_roundtrip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms qAxiCrossbar_m1_csr_write_roundtrip
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrSubsys_m1_write_coreUser'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrSubsys_m1_write_coreUser
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrSubsys_m1_write_irqArray13'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrSubsys_m1_write_irqArray13
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrSubsys_m1_write_timer0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrSubsys_m1_write_timer0
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
