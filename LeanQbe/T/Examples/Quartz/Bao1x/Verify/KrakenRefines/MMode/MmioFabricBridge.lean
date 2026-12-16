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
private theorem wr_of_m2IdleInv {wr0 : CrossbarWrState.qtype.interp}
    (hCb : CrossbarWrM2IdleInv wr0) :
    ∃ cMSel t0id t0m t1id t1m s0Ws bGe bMk s0Bid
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
    qget(wr0.s0.wSelect), qget(wr0.bArb.grantEncoded), qget(wr0.bArb.mask), qget(wr0.s0.decerrBid),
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
      (Prod.ext (Prod.ext rfl (Prod.ext hs0Wd (Prod.ext hs0Wv (Prod.ext rfl (Prod.ext hs0Bv rfl)))))
      (Prod.ext ?_ rfl))))
  · have hTh (t : AxiThreadSlot.qtype.interp) (h : qget(t.count) = 0#5) :
        t = (qget(t.id), qget(t.m), 0#5, ()) := Prod.ext rfl (Prod.ext rfl (Prod.ext h rfl))
    rw [hTh _ ht0c, hTh _ ht1c]; rfl
  · rw [hM _ (hMs ⟨0, by decide⟩), hM _ (hMs ⟨1, by decide⟩), hM _ (hMs ⟨2, by decide⟩)]; rfl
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
private theorem stepAxilWrGen_eq {S T O : Type} {isM1 : Bool}
    {pOth p2 : AxiMasterWrIn.qtype.interp}
    {slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T}
    {mkO : CrossbarWrOut.qtype.interp → T → O}
    {sAw : AxiSlaveAddrChan.qtype.interp} {sW : AxiWChan.qtype.interp}
    {f : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) →
         (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O}
    (hf : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sAw sW st
                f st = (r.1, mkO r.2.1 r.2.2))
    {cb cb' ad ad' sl sl' awr wr sB aps wps br mAwr mWr mB t}
    (hCb : stepCrossbarWrFn cb 0#1 sAw sW 1#1
      (if isM1 then qv3 pOth (adWrToCb ad) p2 else qv3 (adWrToCb ad) pOth p2, ()) =
      (cb', (awr, wr, sB, (aps, ()), (wps, br, ()), ())))
    (hSl : slaveStep ad sl = (sl', mAwr, mWr, mB, t))
    (hAd : stepAdWrFn 0#1
      (cbAddrToAd (qvec3Get aps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (cbWToAd (qvec3Get wps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (qvec3Get br (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) mAwr mWr mB ad = ad') :
    f (cb, ad, sl) = ((cb', ad', sl'), mkO (awr, wr, sB, (aps, ()), (wps, br, ()), ()) t) := by
  rw [hf]; dsimp only [stepAxilWrGen]; rw [hCb, hSl]
  exact congrArg (fun x => ((cb', x, sl'), mkO (awr, wr, sB, (aps, ()), (wps, br, ()), ()) t)) hAd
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
    txnOf c0.2 = t0 ∧ txnOf c1.2 = t1 ∧ txnOf c2.2 = t2 ∧ txnOf c3.2 = t3 ∧
    txnOf c4.2 = t4 ∧ txnOf c5.2 = t5 ∧
    (isM1 = true → txnOf cm.2 = t5b) ∧ txnOf cb0.2 = t6 ∧ txnOf cb1.2 = t7 ∧ txnOf cb2.2 = t8 ∧
    qget((outOf c3.2) .sAwready) = 1#1 ∧ qget((outOf c3.2) .sWready) = 1#1 ∧
    qget(c3.1.2.1 .mAw.valid) = 1#1 ∧ qget(c3.1.2.1 .mAw.addr) = qget(sAw.addr) ∧ c3.1.2.2 = s4 ∧
    qget(c4.1.2.1 .mW.valid) = 1#1 ∧ qget(c4.1.2.1 .mW.data) = qget(sW.payload.data) ∧
    qget(c4.1.2.1 .mW.strb) = qget(sW.payload.strb) ∧ c4.1.2.2 = s5 ∧
    qget(cm.1.2.1 .mBready) = 1#1 ∧ cm.1.2.2 = s6 ∧
    qget((outOf cb2.2) .sB.valid) = 1#1 ∧ qget((outOf cb2.2) .sB.resp) = AxiResp.okay.toQ ∧
    qget((outOf cb2.2) .sB.id) = qget(sAw.id) ∧ cb2.1.2.2 = s9 ∧
    CrossbarWrM2IdleInv cb2.1.1 ∧ AdapterWrIdleInv cb2.1.2.1 ∧ AdapterWrStateIsArch cb2.1.2.1 := by
  intro same0 adW hS0 hS1 hS2 hS3 hS4 hS5 hS5b hS6 hS7 c0 c1 c2 c3 c4 c5 cm cb0 cb1 cb2
    ec0 ec1 ec2 ec3 ec4 ec5 ecm ecb0 ecb1 ecb2
  obtain ⟨cMSel, t0id, t0m, t1id, t1m, s0Ws, bGe, bMk, s0Bid,
    ws0, ge0, sr0, wsr0, p0a, mp0, tp0, ws1, ge1, sr1, wsr1, p1a, mp1, tp1,
    ws2, ge2, sr2, wsr2, p2a, mp2, tp2, hWr0⟩ := wr_of_m2IdleInv hCb
  rcases ad0 with ⟨aSt, id0, addr0, b0, bSz0, bA0, fX0, ⟨awR0, wR0, bid0, br0, bV0, ⟨⟩⟩,
                   ⟨awA0, awP0, awV0, ⟨⟩⟩, ⟨wD0, wS0, wV0, ⟨⟩⟩, mBr0, ⟨⟩⟩
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases sW with ⟨⟨wData, wStrb, wLast, ⟨⟩⟩, wU, wVal, ⟨⟩⟩
  rcases hAd with ⟨haSt, hawR0, hwR0, hbV0, hawV0, hwV0, hmBr0⟩
  dsimp only [AdapterWrFsm.toQ, AdapterWrFsm.idle, QPath.get, QPath.plug,
    QType.structGetAt] at haSt hawR0 hwR0 hbV0 hawV0 hwV0 hmBr0 hAwV hLen hWV hWL
  subst haSt hawR0 hwR0 hbV0 hawV0 hwV0 hmBr0 hAwV hLen hWV hWL
  let sA : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
  let sWA : AxiWChan.qtype.interp := ((wData, wStrb, 1#1, ()), wU, 1#1, ())
  let sWI : AxiWChan.qtype.interp := ((wData, wStrb, 1#1, ()), wU, 0#1, ())
  have hSAwI : qupd(sA with valid := 0#1) = sI := rfl
  have hSWI : qupd(sWA with valid := 0#1) = sWI := rfl
  have hfI' : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sI sWI st
      fI st = (r.1, mkO r.2.1 r.2.2) := fun st => by rw [← hSAwI, ← hSWI]; exact hfI st
  let aN := aAddr + burstInc aSz
  let mkW0 (fX) := mkAdWr 0#2 id0 addr0 b0 bSz0 bA0 fX 1#1 0#1 bid0 br0 0#1 awA0 awP0 0#1
    wD0 wS0 0#1 0#1
  let adA := mkW0 fX0; let adA1 := mkW0 1#1
  let adB := mkAdWr 1#2 aId aAddr 0#8 aSz 1#1 1#1 0#1 1#1 bid0 br0 0#1 aAddr aP 1#1 wD0 wS0 0#1 0#1
  let mkW (st fX awR wR bid br bV awV wV mBr) :=
    mkAdWr st aId aN 0xFF#8 aSz 0#1 fX awR wR bid br bV aAddr aP awV wData wStrb wV mBr
  let adC := mkW 3#2 1#1 0#1 0#1 bid0 br0 0#1 (if isM1 then 1#1 else 0#1) 1#1 0#1
  let adD0 := mkW 3#2 1#1 0#1 0#1 bid0 br0 0#1 0#1 0#1 0#1
  let adE := mkW 3#2 1#1 0#1 0#1 bid0 br0 0#1 0#1 0#1 1#1
  let adF := mkW 0#2 0#1 1#1 0#1 aId 0#2 1#1 0#1 0#1 0#1
  let adG := mkW 0#2 1#1 1#1 0#1 aId 0#2 1#1 0#1 0#1 0#1
  let adH := mkW 0#2 1#1 1#1 0#1 aId 0#2 0#1 0#1 0#1 0#1
  obtain ⟨hCb0, hCb1, hCb2, hCb3, hCb4, hCb5, hCb7, hCb8⟩ :=
    cbWr_phases isM1 aId aL aU wU t0id t1id ws0 ws1 ws2 ge0 ge1 ge2 sr0 sr1 sr2 wsr0 wsr1 wsr2
      aAddr wData aSz aB aC aQ wStrb aP hDec cMSel t0m t1m s0Ws bGe bMk s0Bid p0a p1a p2a
      mp0 mp1 mp2 tp0 tp1 tp2 pOth p2 hPO hP2
  obtain ⟨mA0, mW0, mB0, hs0⟩ := hS0; obtain ⟨mA1, mW1, mB1, hs1⟩ := hS1 adA1 rfl rfl rfl
  obtain ⟨mA2, mW2, mB2, hs2⟩ := hS2 adA1 rfl rfl rfl
  obtain ⟨mA3, mW3, mB3, hs3⟩ := hS3 adA1 rfl rfl rfl
  obtain ⟨mW4, mB4, hs4⟩ := hS4; obtain ⟨mA6, mW6, hs6⟩ := hS6
  obtain ⟨mA7, mW7, mB7, hs7⟩ := (hS7 0#1).1 rfl; obtain ⟨mA8, mW8, mB8, hs8⟩ := (hS7 1#1).2 rfl
  have hAd1 := fun {sA' : AxiAdapterAddrChan.qtype.interp} {sW' sB mA mW mB fX}
      (h : qget(sA'.valid) = 0#1) =>
    @adapterWr_steps 0#2 id0 addr0 b0 bSz0 bA0 fX 1#1 0#1 bid0 br0 0#1 awA0 awP0 0#1 wD0 wS0
      0#1 0#1 sA' sW' sB mA mW mB |>.1 rfl h
  have hAdB := fun {sA' : AxiAdapterAddrChan.qtype.interp} {sW' mA mW mB fX sB}
      (h : qget(sA'.valid) = 0#1) =>
    @adapterWr_steps 0#2 aId aN 0xFF#8 aSz 0#1 fX 1#1 0#1 aId 0#2 1#1 aAddr aP 0#1 wData wStrb
      0#1 0#1 sA' sW' sB mA mW mB |>.2.2.2.2.2.2.2 rfl h
  obtain ⟨_, h0, _⟩ := hCb0 (adWrToCb adA) rfl rfl
  obtain ⟨_, h1, _⟩ := hCb1 (adWrToCb adA1) rfl; obtain ⟨_, h2, _⟩ := hCb2 (adWrToCb adA1) rfl
  obtain ⟨_, h3, _⟩ := hCb3 (adWrToCb adA1) rfl rfl
  obtain ⟨_, h4, _⟩ := hCb4 (adWrToCb adB) rfl rfl
  obtain ⟨_, h5c, _⟩ := hCb5 (adWrToCb adC) rfl; obtain ⟨_, h5d, _⟩ := hCb5 (adWrToCb adD0) rfl
  obtain ⟨_, h6e, _⟩ := hCb5 (adWrToCb adE) rfl; obtain ⟨_, h7f, _⟩ := hCb7 (adWrToCb adF) rfl
  have h8g := hCb8 (adWrToCb adG) rfl rfl; clear hCb0 hCb1 hCb2 hCb3 hCb4 hCb5 hCb7 hCb8
  obtain ⟨cb0', cb1, cb2', cb3, cb4, cb5, cb6, cb7, hWr0, hSt7,
      h0, h1, h2, h3, h4, h5c, h5d, h6e, h7f, h8g⟩ :
    ∃ cb0' cb1 cb2' cb3 cb4 cb5 cb6 cb7 : CrossbarWrState.qtype.interp,
      let sf := stepCrossbarWrFn
      wr0 = cb0' ∧ CrossbarWrM2IdleInv cb7 ∧ sf cb0' 0#1 sA sWA 1#1 _ = (cb1, _) ∧
      sf cb1 0#1 sA sWA 1#1 _ = (cb2', _) ∧ sf cb2' 0#1 sA sWA 1#1 _ = (cb3, _) ∧
      sf cb3 0#1 sA sWA 1#1 _ = (cb4, _) ∧ sf cb4 0#1 sI sWI 1#1 _ = (cb5, _) ∧
      sf cb5 0#1 sI sWI 1#1 _ = (cb5, _) ∧ sf cb5 0#1 sI sWI 1#1 _ = (cb5, _) ∧
      sf cb5 0#1 sI sWI 1#1 _ = (cb5, _) ∧ sf cb5 0#1 sI sWI 1#1 _ = (cb6, _) ∧
      sf cb6 0#1 sI sWI 1#1 _ = (cb7, _) :=
    ⟨_, _, _, _, _, _, _, _, hWr0,
     wr_m2IdleInv_if isM1 t1m aId t1id s0Bid ws0 ws1 ws2 (mkAddrPay sI aId)
       (wData, wStrb, 1#1, ()) tp0 tp1 tp2,
     h0, h1, h2, h3, h4, h5c, h5d, h6e, h7f, h8g⟩
  let gA := @stepAxilWrGen_eq _ _ _ isM1 pOth p2 slaveStep mkO sA sWA fA hfA
  let gI := @stepAxilWrGen_eq _ _ _ isM1 pOth p2 slaveStep mkO sI sWI fI hfI'
  have hc0 := ec0.trans ((congrArg fA (congrArg (fun x => (x, adA, s0)) hWr0)).trans
    (gA h0 hs0 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc1 := ec1.trans (step_chain fA hc0 (gA h1 hs1 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc2 := ec2.trans (step_chain fA hc1 (gA h2 hs2 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc3 := ec3.trans (step_chain fA hc2
    (gA h3 hs3 (stepAdWr_m3vA.trans (adapterWr_steps.2.1 rfl))))
  have hc4 := ec4.trans (step_chain fI hc3 (gI h4 hs4
    (stepAdWr_m3vW.trans ((adapterWr_steps.2.2.1 rfl).trans
      (congrArg (fun x => mkW 3#2 1#1 0#1 0#1 bid0 br0 0#1 x 1#1 0#1) (ofBool_if_isM1 isM1))))))
  have hc4_1 := congrArg (fun x => x.1.1) hc4
  have hT : ∀ {st o t} {c : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O},
      c = (st, mkO o t) → txnOf c.2 = t := fun h => (congrArg (txnOf ∘ Prod.snd) h).trans (hTxn _ _)
  have hO : ∀ {st} {o : CrossbarWrOut.qtype.interp} {t}
      {c : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O},
      c = (st, mkO o t) → outOf c.2 = o := fun h => (congrArg (outOf ∘ Prod.snd) h).trans (hOut _ _)
  have hMid : txnOf c5.2 = t5 ∧ (isM1 = true → txnOf cm.2 = t5b) ∧
      cm.1 = ((c4.1).1, adE, s6) := by
    have h4st : c4.1 = (cb5, adC, s5) := congrArg Prod.fst hc4
    clear hWr0 hSt7 h0 h1 h2 h3 h4 h6e h7f h8g hc0 hc1 hc2 hc3 hc4 hAd1 hAdB
      ec0 ec1 ec2 ec3 ec4 ecb0 ecb1 ecb2 hs0 hs1 hs2 hs3 hs4 hs6 hs7 hs8
    cases isM1
    · dsimp only [Bool.false_eq_true, ↓reduceIte] at hS5 hfA hfI' ecm adC h4st h5c
      obtain ⟨mA5, mB5, hs5⟩ := hS5
      have hc5 := ec5.trans ((congrArg fI h4st).trans
        (stepAxilWrGen_eq hfI' h5c hs5 (adapterWr_steps.2.2.2.1 rfl)))
      exact ⟨hT hc5, (fun h => by cases h), by rw [ecm, hc5, hc4_1]; rfl⟩
    · dsimp only [↓reduceIte] at hS5 hfA hfI' ecm adC h4st h5c h5d
      obtain ⟨mB5, hs5⟩ := hS5; obtain ⟨mA5b, mW5b, mB5b, hs5b⟩ := hS5b rfl
      have hc5 := ec5.trans ((congrArg fI h4st).trans
        (stepAxilWrGen_eq hfI' h5c hs5 (adapterWr_steps.2.2.2.2.1 rfl)))
      have hcm := ecm.trans (step_chain fI hc5
        (stepAxilWrGen_eq hfI' h5d hs5b (adapterWr_steps.2.2.2.2.2.1 rfl)))
      exact ⟨hT hc5, (fun _ => hT hcm), by rw [hcm, hc4_1]⟩
  have hCm1 := hMid.2.2.trans (congrArg (fun x => (x, adE, s6)) hc4_1)
  have hcb0 := ecb0.trans ((congrArg fI hCm1).trans
    (stepAxilWrGen_eq hfI' h6e hs6 (adapterWr_steps.2.2.2.2.2.2.1 rfl)))
  have hcb1 := ecb1.trans (step_chain fI hcb0 (stepAxilWrGen_eq (ad' := adG) hfI' h7f hs7
    (by rw [qvec3Get_z3_eq isM1]; exact hAdB (qvec3Get_mkM3d_valid isM1))))
  have hcb2 := ecb2.trans (step_chain fI hcb1 (stepAxilWrGen_eq (ad' := adH) hfI' h8g hs8
    (by rw [qvec3Get_sel1_eq isM1]; exact hAdB (qvec3Get_mkM3d_valid isM1))))
  have hAdIdle : AdapterWrIdleInv adH := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3o := hO hc3; have hbo := hO hcb2; have hbc := congrArg (fun x => x.1.1) hcb2
  have h3a := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hc3
  have h4a := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hc4
  have hma := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hCm1
  have hba := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hcb2
  have cO := fun {β} (f : CrossbarWrOut.qtype.interp → β) {x y} (h : x = y) => congrArg f h
  have cA := fun {β} (f : AdapterWrState.qtype.interp → β) {x y} (h : x = y) => congrArg f h
  exact ⟨hT hc0, hT hc1, hT hc2, hT hc3, hT hc4, hMid.1, hMid.2.1, hT hcb0, hT hcb1, hT hcb2,
    cO (fun _x => qget(_x.sAwready)) h3o, cO (fun _x => qget(_x.sWready)) h3o,
    cA (fun _x => qget(_x.mAw.valid)) h3a, cA (fun _x => qget(_x.mAw.addr)) h3a,
    congrArg (fun x => x.1.2.2) hc3, cA (fun _x => qget(_x.mW.valid)) h4a,
    cA (fun _x => qget(_x.mW.data)) h4a, cA (fun _x => qget(_x.mW.strb)) h4a,
    congrArg (fun x => x.1.2.2) hc4, cA (fun _x => qget(_x.mBready)) hma,
    congrArg (fun x => x.2.2) hCm1, cO (fun _x => qget(_x.sB.valid)) hbo,
    cO (fun _x => qget(_x.sB.resp)) hbo, cO (fun _x => qget(_x.sB.id)) hbo,
    congrArg (fun x => x.1.2.2) hcb2, hbc ▸ hSt7,
    Eq.mp (congrArg AdapterWrIdleInv hba.symm) hAdIdle,
    Eq.mp (congrArg AdapterWrStateIsArch hba.symm) hAdIdle.to_isArch⟩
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
  dsimp only; let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  generalize hk0 : stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0) = k0
  generalize hk1 : stepM0WrSys p1 p2 sAw sW k0.1 = k1
  generalize hk2 : stepM0WrSys p1 p2 sAw sW k1.1 = k2
  generalize hk3 : stepM0WrSys p1 p2 sAw sW k2.1 = k3
  generalize hk4 : stepM0WrSys p1 p2 sAwI sWI k3.1 = k4
  generalize hk5 : stepM0WrSys p1 p2 sAwI sWI k4.1 = k5
  generalize hk6 : stepM0WrSys p1 p2 sAwI sWI k5.1 = k6
  generalize hk7 : stepM0WrSys p1 p2 sAwI sWI k6.1 = k7
  generalize hk8 : stepM0WrSys p1 p2 sAwI sWI k7.1 = k8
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h3aw, h3w, h3v, h3a, h3s,
      h4v, h4d, h4st, h4s, h5b, h5s, h8v, h8rp, h8id, h8s, h8cb, h8ad, h8ar⟩ :=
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
      k0 k1 k2 k3 k4 k5 k5 k6 k7 k8
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm rfl hk6.symm hk7.symm hk8.symm
  exact ⟨h3aw, h3w, h3v, h3a,
    (congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .awready)) h3s).trans hAwRdy0,
    h4v, h4d, h4st,
    (congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .wready)) h4s).trans hWRdy1,
    h5b, congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .b.valid)) h5s, h8v, h8rp, h8id,
    congrArg ExtSocPeriphsState.regs h8s, congrArg ExtSocPeriphsState.awPending h8s,
    congrArg ExtSocPeriphsState.wPending h8s, congrArg ExtSocPeriphsState.bValid h8s,
    (congrArg ExtSocPeriphsState.rValid h8s).trans hExt.2.2.2,
    congrArg ExtSocPeriphsState.m0Log h8s, h8cb, h8ad, h8ar⟩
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
  dsimp only; let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
  generalize hk0 : stepM1RdSys p0 p2 sAr datR (rd0, ad0, br0) = k0
  generalize hk1 : stepM1RdSys p0 p2 sAr datR k0.1 = k1
  generalize hk2 : stepM1RdSys p0 p2 sAr datR k1.1 = k2
  generalize hk3 : stepM1RdSys p0 p2 sAr datR k2.1 = k3
  generalize hk4 : stepM1RdSys p0 p2 sI datR k3.1 = k4
  generalize hk5 : stepM1RdSys p0 p2 sI datR k4.1 = k5
  generalize hk6 : stepM1RdSys p0 p2 sI datR k5.1 = k6
  generalize hk7 : stepM1RdSys p0 p2 sI datR k6.1 = k7
  generalize hk8 : stepM1RdSys p0 p2 sI datR k7.1 = k8
  let aAddr := qget(sAr.addr); let a30 := aAddr.extractLsb' 2 30
  have hTag := (m1CsrAperture_extract aAddr hM1).2
  let slStep := fun (ad : AdapterRdState.qtype.interp) (br : CsrBridgeState) =>
    let o := stepCsrBr br (mkCsrBus 0#1 0#1 0#1 qget(ad.mAr.valid) qget(ad.mRready) 0#30
      (qget(ad.mAr.addr).extractLsb' 2 30) 0#4 0#32) datR
    (o.next, o.rsp.arReady, (o.rsp.rData, o.rsp.rResp, o.rsp.rValid, ()), o.txn)
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 a30 0#4 0#32
  generalize ho0 : stepCsrBr br0 bIdle0 datR = o0
  generalize ho1 : stepCsrBr o0.next bIdle0 datR = o1
  generalize ho2 : stepCsrBr o1.next bIdle0 datR = o2
  generalize ho3 : stepCsrBr o2.next bIdle0 datR = o3
  obtain ⟨hBr1, _, hWe0⟩ := ho0 ▸ br_idle_step br0 0#1 0#30 _ 0#4 0#32 datR hBr
  obtain ⟨hBr2, _, hWe1⟩ := ho1 ▸ br_idle_step o0.next 0#1 0#30 _ 0#4 0#32 datR hBr1
  obtain ⟨hBr3, _, hWe2⟩ := ho2 ▸ br_idle_step o1.next 0#1 0#30 _ 0#4 0#32 datR hBr2
  obtain ⟨hBr4, _, hWe3⟩ := ho3 ▸ br_idle_step o2.next 0#1 0#30 _ 0#4 0#32 datR hBr3
  have hAd0Bus : mkCsrBus 0#1 0#1 0#1 qget(ad0.mAr.valid) qget(ad0.mRready) 0#30
      (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32 = bIdle0 := by
    dsimp only [bIdle0, mkCsrBus]; rw [hAd.2.2.2.1, hAd.2.2.2.2]
  let lr4 := o3.next.lastWasRead
  generalize ho4 : stepCsrBr o3.next (mkCsrBus 0#1 0#1 0#1 1#1 0#1 0#30 a30 0#4 0#32) datR = o4
  obtain ⟨hB4N, hB4Ar, _, hWe4, _⟩ : o4.next = mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8 ∧
      o4.rsp.arReady = 1#1 ∧ o4.rsp.rValid = 0#1 ∧ o4.txn.we = 0#1 ∧
      o4.txn.adr = a30.extractLsb' 0 16 := by
    rw [← ho4, br_idle_eta hBr4]; exact csrBridge_m1_steps.2.1 rfl hTag
  let s5 := mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8; generalize ho5 : stepCsrBr s5 bIdleA datR = o5
  obtain ⟨hB5N, hWe5, _⟩ := ho5 ▸ (csrBridge_m1_steps.2.2.1 rfl).1 rfl
  let s6 := mkBrSt .readRsp 1#1 0#1 1#1 0#8 1#8
  generalize ho6 : stepCsrBr s6 (mkCsrBus 0#1 0#1 0#1 0#1 1#1 0#30 a30 0#4 0#32) datR = o6
  obtain ⟨hB6N, hB6Rv, hB6Rr, hB6Rd, hWe6, hRe6, hAdr6⟩ :=
    ho6 ▸ (csrBridge_m1_steps.2.2.1 rfl).2 rfl
  let brE := mkBrSt .idle 1#1 0#1 1#1 0#8 0#8; generalize ho7 : stepCsrBr brE bIdleA datR = o7
  generalize ho8 : stepCsrBr o7.next bIdleA datR = o8
  obtain ⟨hBr8, _, hWe7⟩ := ho7 ▸ br_idle_step brE 0#1 0#30 _ 0#4 0#32 datR ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr9, _, hWe8⟩ := ho8 ▸ br_idle_step o7.next 0#1 0#30 _ 0#4 0#32 datR hBr8
  have hSlOf {ad : AdapterRdState.qtype.interp} {b bus o} (ho : stepCsrBr b bus datR = o)
      (hb : mkCsrBus 0#1 0#1 0#1 qget(ad.mAr.valid) qget(ad.mRready) 0#30
        (qget(ad.mAr.addr).extractLsb' 2 30) 0#4 0#32 = bus) :
      slStep ad b = (o.next, o.rsp.arReady, (o.rsp.rData, o.rsp.rResp, o.rsp.rValid, ()), o.txn)
    := by dsimp only [slStep]; rw [hb, ho]
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, h3rdy, _, _, _, _, _,
      h8v, h8d, h8rp, h8l, h8id, h8s, h8cb, h8ad, h8mr⟩ :=
    axilite_rd_9cycle true rd0 ad0 sAr p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1RdSys p0 p2 sAr datR) (stepM1RdSys p0 p2 sI datR)
      (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)
      br0 o0.next o1.next o2.next o3.next s5 s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o6.txn o7.txn o8.txn datR
      hCb hAd hVal hLen (m1_top4_dec aAddr hM1) hP0 hP2
      ⟨_, _, hSlOf ho0 hAd0Bus⟩ ⟨_, _, hSlOf ho1 hAd0Bus⟩
      ⟨_, _, hSlOf ho2 hAd0Bus⟩ ⟨_, _, hSlOf ho3 hAd0Bus⟩
      ⟨_, by rw [hSlOf ho4 rfl, hB4N, hB4Ar]; rfl⟩ ⟨_, _, by rw [hSlOf ho5 rfl, hB5N]; rfl⟩
      ⟨_, by rw [hSlOf ho6 rfl, hB6N, hB6Rd, hB6Rr, hB6Rv]⟩
      ⟨_, _, hSlOf ho7 rfl⟩ ⟨_, _, hSlOf ho8 rfl⟩ k0 k1 k2 k3 k4 k5 k6 k7 k8
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm hk6.symm hk7.symm hk8.symm
  have cw := fun {a b} (h1 : a = b) (h2 : b.we = 0#1) => (congrArg CsrTxn.we h1).trans h2
  exact ⟨h3rdy, cw ht6 hWe6, (congrArg CsrTxn.re ht6).trans hRe6,
    (congrArg CsrTxn.adr ht6).trans (hAdr6.trans (m1_extract_csrAdr aAddr)),
    ⟨cw ht0 hWe0, cw ht1 hWe1, cw ht2 hWe2, cw ht3 hWe3, cw ht4 hWe4, cw ht5 hWe5,
     cw ht7 hWe7, cw ht8 hWe8⟩,
    h8v, h8d, h8rp, h8l, h8id, h8cb, h8ad, h8mr, h8s ▸ hBr9, h8s ▸ hBr9.to_hwInv⟩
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
  dsimp only; let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
  let sWI : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
  generalize hk0 : stepM1WrSys p0 p2 sAw sW (wr0, ad0, br0) = k0
  generalize hk1 : stepM1WrSys p0 p2 sAw sW k0.1 = k1
  generalize hk2 : stepM1WrSys p0 p2 sAw sW k1.1 = k2
  generalize hk3 : stepM1WrSys p0 p2 sAw sW k2.1 = k3
  generalize hk4 : stepM1WrSys p0 p2 sAwI sWI k3.1 = k4
  generalize hk5 : stepM1WrSys p0 p2 sAwI sWI k4.1 = k5
  generalize hk6 : stepM1WrSys p0 p2 sAwI sWI k5.1 = k6
  generalize hk7 : stepM1WrSys p0 p2 sAwI sWI k6.1 = k7
  generalize hk8 : stepM1WrSys p0 p2 sAwI sWI k7.1 = k8
  generalize hk9 : stepM1WrSys p0 p2 sAwI sWI k8.1 = k9
  let aAddr := qget(sAw.addr); let wData := qget(sW.payload.data); let a30 := aAddr.extractLsb' 2 30
  let wStrb := qget(sW.payload.strb); have hTag := (m1CsrAperture_extract aAddr hM1).2
  let slStep := fun (ad : AdapterWrState.qtype.interp) (br : CsrBridgeState) =>
    let o := stepCsrBr br (mkCsrBus qget(ad.mAw.valid) qget(ad.mW.valid) qget(ad.mBready) 0#1 0#1
      (qget(ad.mAw.addr).extractLsb' 2 30) 0#30 qget(ad.mW.strb) qget(ad.mW.data)) 0#32
    (o.next, o.rsp.awReady, o.rsp.wReady, (o.rsp.bResp, o.rsp.bValid, ()), o.txn)
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 (qget(ad0.mAw.addr).extractLsb' 2 30) 0#30
    qget(ad0.mW.strb) qget(ad0.mW.data)
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 a30 0#30 wStrb wData
  generalize ho0 : stepCsrBr br0 bIdle0 0#32 = o0
  generalize ho1 : stepCsrBr o0.next bIdle0 0#32 = o1
  generalize ho2 : stepCsrBr o1.next bIdle0 0#32 = o2
  generalize ho3 : stepCsrBr o2.next bIdle0 0#32 = o3; generalize ho4 : stepCsrBr o3.next
    (mkCsrBus 1#1 0#1 0#1 0#1 0#1 a30 0#30 qget(ad0.mW.strb) qget(ad0.mW.data)) 0#32 = o4
  obtain ⟨hBr1, _, hWe0⟩ := ho0 ▸ br_idle_step br0 0#1 _ 0#30 _ _ 0#32 hBr
  obtain ⟨hBr2, _, hWe1⟩ := ho1 ▸ br_idle_step o0.next 0#1 _ 0#30 _ _ 0#32 hBr1
  obtain ⟨hBr3, _, hWe2⟩ := ho2 ▸ br_idle_step o1.next 0#1 _ 0#30 _ _ 0#32 hBr2
  obtain ⟨hBr4, _, hWe3⟩ := ho3 ▸ br_idle_step o2.next 0#1 _ 0#30 _ _ 0#32 hBr3
  obtain ⟨hBr5, hAwR4, hWe4⟩ := ho4 ▸ br_idle_step o3.next 1#1 _ 0#30 _ _ 0#32 hBr4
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
  generalize ho5 : stepCsrBr o4.next (mkCsrBus 1#1 1#1 0#1 0#1 0#1 a30 0#30 wStrb wData) 0#32 = o5
  obtain ⟨hB5N, hB5AwR, hB5WR, _, hTxn5⟩ : o5.next = mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8 ∧
      o5.rsp.awReady = 1#1 ∧ o5.rsp.wReady = 1#1 ∧ o5.rsp.bValid = 0#1 ∧
      o5.txn = { we := 1#1, re := 0#1, adr := a30.extractLsb' 0 16, wdata := wData } := by
    rw [← ho5, br_idle_eta hBr5]; exact csrBridge_m1_steps.2.2.2.1 rfl hTag hStrb
  let s5b := mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8; generalize ho5b : stepCsrBr s5b bIdleA 0#32 = o5b
  obtain ⟨hB5bN, hWe6⟩ := ho5b ▸ (csrBridge_m1_steps.2.2.2.2 rfl).1 rfl
  let s6 := mkBrSt .writeRsp 0#1 1#1 0#1 1#8 0#8
  generalize ho6 : stepCsrBr s6 (mkCsrBus 0#1 0#1 1#1 0#1 0#1 a30 0#30 wStrb wData) 0#32 = o6
  obtain ⟨hB6N, hB6Bv, hB6Br, hTxn7⟩ := ho6 ▸ (csrBridge_m1_steps.2.2.2.2 rfl).2 rfl
  have hWe7 : o6.txn.we = 0#1 := congrArg CsrTxn.we hTxn7
  let brE := mkBrSt .idle 0#1 1#1 0#1 0#8 0#8; generalize ho7 : stepCsrBr brE bIdleA 0#32 = o7
  generalize ho8 : stepCsrBr o7.next bIdleA 0#32 = o8
  obtain ⟨hBr9, _, hWe8⟩ := ho7 ▸ br_idle_step brE 0#1 _ 0#30 _ _ 0#32 ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr10, _, hWe9⟩ := ho8 ▸ br_idle_step o7.next 0#1 _ 0#30 _ _ 0#32 hBr9
  have hSlOf {ad : AdapterWrState.qtype.interp} {b bus o} (ho : stepCsrBr b bus 0#32 = o)
      (hb : mkCsrBus qget(ad.mAw.valid) qget(ad.mW.valid) qget(ad.mBready) 0#1 0#1
        (qget(ad.mAw.addr).extractLsb' 2 30) 0#30 qget(ad.mW.strb) qget(ad.mW.data) = bus) :
      slStep ad b = (o.next, o.rsp.awReady, o.rsp.wReady, (o.rsp.bResp, o.rsp.bValid, ()), o.txn)
    := by dsimp only [slStep]; rw [hb, ho]
  have hIdS {b o} (ad : AdapterWrState.qtype.interp) (ho : stepCsrBr b bIdle0 0#32 = o)
      (hA : qget(ad.mAw) = qget(ad0.mAw)) (hW : qget(ad.mW) = qget(ad0.mW))
      (hB : qget(ad.mBready) = 0#1) : ∃ a w b', slStep ad b = (o.next, a, w, b', o.txn) :=
    ⟨_, _, _, hSlOf ho (hBusOf ad hA hW hB)⟩
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, htm, ht7, ht8, ht9, h3aw, h3w, _, _, _, _, _, _, _, _, _,
      h9v, h9rp, h9id, h9s, h9cb, h9ad, h9ar⟩ :=
    axilite_wr_engine true wr0 ad0 sAw sW p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1WrSys p0 p2 sAw sW) (stepM1WrSys p0 p2 sAwI sWI)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1WrSys, stepAxilWrGen, slStep]; rfl)
      (fun ⟨_, _, _⟩ => by dsimp only [stepM1WrSys, stepAxilWrGen, slStep]; rfl)
      br0 o0.next o1.next o2.next o3.next o4.next s5b s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o5b.txn o6.txn o7.txn o8.txn
      hCb hAd hAwV hLen hWV hWL (m1_top4_dec aAddr hM1) hP0 hP2
      (hIdS ad0 ho0 rfl rfl hAd.2.2.2.2.2.2) (fun ad => hIdS ad ho1)
      (fun ad => hIdS ad ho2) (fun ad => hIdS ad ho3)
      ⟨_, _, by rw [hSlOf ho4 rfl, hAwR4]; rfl⟩
      (by dsimp only [↓reduceIte]; exact ⟨_, by rw [hSlOf ho5 rfl, hB5N, hB5AwR, hB5WR]; rfl⟩)
      (fun _ => ⟨_, _, _, by rw [hSlOf ho5b rfl, hB5bN]; rfl⟩)
      ⟨_, _, by rw [hSlOf ho6 rfl, hB6N, hB6Br, hB6Bv]⟩
      (fun _ => ⟨fun _ => ⟨_, _, _, hSlOf ho7 rfl⟩, fun _ => ⟨_, _, _, hSlOf ho8 rfl⟩⟩)
      k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm hk6.symm hk7.symm hk8.symm hk9.symm
  have cw := fun {a b} (h1 : a = b) (h2 : b.we = 0#1) => (congrArg CsrTxn.we h1).trans h2
  exact ⟨h3aw, h3w, ht5.trans (hTxn5.trans (by rw [m1_extract_csrAdr aAddr])),
    ⟨cw ht0 hWe0, cw ht1 hWe1, cw ht2 hWe2, cw ht3 hWe3, cw ht4 hWe4, cw (htm rfl) hWe6,
     cw ht7 hWe7, cw ht8 hWe8, cw ht9 hWe9⟩,
    h9v, h9rp, h9id, h9cb, h9ad, h9ar, h9s ▸ hBr10, h9s ▸ hBr10.to_hwInv⟩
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
  induction v generalizing i with | nil => omega | cons _ _ ih =>
    cases i with | zero => rfl | succ k => exact ih k (by omega)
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
private theorem csrSubsys_m1Wr_steps (baseIn : CsrSubsysIn.qtype.interp)
    (st : CsrSubsysState.interp) (pa wdata : BitVec 32)
    (hRst : qget(baseIn.rst) = 0#1) (hAclk : qget(baseIn.ticks.tickAclk) = 1#1)
    (hBr : CsrBridgeIdleInv (CsrBridgeState.ofQ st.1)) (hM1 : InM1CsrAddr pa) :
    let st1 := (qCsrSubsys.stepFn st qupd(baseIn with csrBus := (m1WriteCsrBus pa wdata).toQ)).1
    let st2 := stepCsrSubsysM1Wr baseIn st pa wdata
    let txn1 := CsrTxn.toQ { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata }
    let txn2 := CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 }
    CsrBridgeIdleInv (CsrBridgeState.ofQ st2.1) ∧
    st1.2.2.2.2.2.2.1 = (qCoreUser.stepFn st.2.2.2.2.2.2.1
      (0#1, txn1, qget(baseIn.coreUserSide), ())).1 ∧
    st2.2.2.2.2.2.2.1 = (qCoreUser.stepFn st1.2.2.2.2.2.2.1
      (0#1, txn2, qget(baseIn.coreUserSide), ())).1 ∧
    st1.2.2.2.2.1 = (qCramsocTimer.stepFn st.2.2.2.2.1 (0#1, txn1, ())).1 ∧
    st2.2.2.2.2.1 = (qCramsocTimer.stepFn st1.2.2.2.2.1 (0#1, txn2, ())).1 ∧
    (QVec.getD IrqBankState.default st1.2.1 13).1 =
      ((irqBankStepFn QType.interp QType.interpFn).interp (QVec.getD IrqBankState.default st.2.1 13,
        (0#1, 9#6, 0#16, txn1, QVec.getD 0#16 qget(baseIn.irqBanks) 13, ()))).1.1 ∧
    (QVec.getD IrqBankState.default st2.2.1 13).1 =
      ((irqBankStepFn QType.interp QType.interpFn).interp
        (QVec.getD IrqBankState.default st1.2.1 13,
         (0#1, 9#6, 0#16, txn2, QVec.getD 0#16 qget(baseIn.irqBanks) 13, ()))).1.1 := by
  rcases baseIn with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut, im, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hRst hAclk; subst hRst hAclk
  let in1 : CsrSubsysIn.qtype.interp :=
    ((1#1, tkAon, ()), 0#1, (m1WriteCsrBus pa wdata).toQ, irqBs, mbS, cuS, trim, dbgOut, im, ())
  let in2 : CsrSubsysIn.qtype.interp :=
    ((1#1, tkAon, ()), 0#1, m1BAckCsrBus.toQ, irqBs, mbS, cuS, trim, dbgOut, im, ())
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
  dsimp only [stepCsrSubsysM1Wr, QPath.upd, QPath.get, QPath.plug, QType.structUpdAt,
    QType.structGetAt]
  generalize hSt1 : (qCsrSubsys.stepFn st in1).1 = st1
  generalize hSt2 : (qCsrSubsys.stepFn st1 in2).1 = st2
  obtain ⟨d1, _, _, h1Br, _, h1Cu, _, _, _, h1Tm, _⟩ := qCsrSubsys_step_decompose st in1
  obtain ⟨d1', _, h1Irq⟩ := qCsrSubsys_step_irqBanks_decompose st in1
  rw [hSt1] at h1Br h1Cu h1Tm h1Irq; have h1BrSt : st1.1 = br1S.toQ := by
    rw [h1Br, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, ite_eq_left hTk]; exact (hBr1Out d1).1
  obtain ⟨d2, _, _, h2Br, _, h2Cu, _, _, _, h2Tm, _⟩ := qCsrSubsys_step_decompose st1 in2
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2Br, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).1, ite_eq_left hTk]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h1Cu, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · rw [h2Cu, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.1, (hBr2Out d2).2, ite_eq_left hTk]
  · rw [h1Tm, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · rw [h2Tm, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).2, ite_eq_left hTk]
  · rw [h1Irq, hIn1P.1, hIn1P.2.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.2, (hBr1Out d1').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
  · rw [h2Irq, hIn2P.1, hIn2P.2.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.2, (hBr2Out d2').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
private theorem cu_addr_facts :
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserControl) = 0x0800#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapLo) = 0x0802#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapHi) = 0x0803#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserUserValue) = 0x0804#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem qCoreUser_csr_steps (st : CoreUserState.qtype.interp) (side : CoreUserSideIn)
    {we re : BitVec 1} {adr : BitVec 16} {wd : BitVec 32} :
    let s := CoreUserState.ofQ st
    let r := CoreUserState.ofQ (qCoreUser.stepFn st
      (0#1, CsrTxn.toQ { we := we, re := re, adr := adr, wdata := wd }, side.toQ, ())).1
    (we = 0#1 → r.csr = s.csr ∧ (side.protect = 0#1 → s.csr.control = 1#2 →
      s.csr.mapLo = boot0CoreUserMapLo → s.csr.mapHi = boot0CoreUserMapHi →
      s.csr.userValue = boot0CoreUserUserVal →
      r.cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                fallbackUser := boot0CoreUserFallback } ∧
      r.pipe.enable1 = 1#1 ∧ r.pipe.invertPriv1 = 0#1)) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0802#16) → r.csr.mapLo = wd ∧ r.csr.mapHi = s.csr.mapHi ∧
      r.csr.userValue = s.csr.userValue ∧ r.csr.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0803#16) → r.csr.mapLo = s.csr.mapLo ∧ r.csr.mapHi = wd ∧
      r.csr.userValue = s.csr.userValue ∧ r.csr.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0804#16) → r.csr.mapLo = s.csr.mapLo ∧ r.csr.mapHi = s.csr.mapHi ∧
      r.csr.userValue = wd.extractLsb' 0 18 ∧ r.csr.control = s.csr.control) ∧
    ((we, re, adr) = (1#1, 0#1, 0x0800#16) → r.csr.mapLo = s.csr.mapLo ∧ r.csr.mapHi = s.csr.mapHi ∧
      r.csr.userValue = s.csr.userValue ∧ r.csr.control = wd.extractLsb' 0 2) := by
  rw [← CoreUserState.toQ_ofQ st]; generalize CoreUserState.ofQ st = s
  simp only [CoreUserState.ofQ_toQ]
  rcases s with ⟨⟨c, ml, mh, uv, pr⟩, ⟨lt, us, fb⟩, ⟨e1, i1, cv, vm, cr, mr⟩, rb⟩
  rcases side with ⟨sp, asid, priv, du, dm⟩; have hA := cu_addr_facts
  let F := fun we re adr sp c ml mh uv => CoreUserState.ofQ (qCoreUser.stepFn
    (CoreUserState.mk ⟨c, ml, mh, uv, pr⟩ ⟨lt, us, fb⟩ ⟨e1, i1, cv, vm, cr, mr⟩ rb).toQ
    (0#1, CsrTxn.toQ { we := we, re := re, adr := adr, wdata := wd },
      (⟨sp, asid, priv, du, dm⟩ : CoreUserSideIn).toQ, ())).1
  rw [show CoreUserState.ofQ (qCoreUser.stepFn
    (CoreUserState.mk ⟨c, ml, mh, uv, pr⟩ ⟨lt, us, fb⟩ ⟨e1, i1, cv, vm, cr, mr⟩ rb).toQ
    (0#1, CsrTxn.toQ { we := we, re := re, adr := adr, wdata := wd },
      (⟨sp, asid, priv, du, dm⟩ : CoreUserSideIn).toQ, ())).1 = F we re adr sp c ml mh uv from rfl]
  generalize hR : F = fn
  dsimp only [F, QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, csrStorage, csrStorageInit,
    csrHit, qLoBits, protNext, qMapArray, qMapArrayGo, arrayIdxWidth, CoreUserState.qtype,
    CoreUserCsrState.qtype, CoreUserCamState.qtype, CoreUserPipeState.qtype, CoreUserIn.qtype,
    CoreUserSideIn.qtype, CoreUserOut.qtype, CoreUserState.toQ, CoreUserState.ofQ,
    CoreUserCsrState.toQ, CoreUserCsrState.ofQ, CoreUserCamState.toQ, CoreUserCamState.ofQ,
    CoreUserPipeState.toQ, CoreUserPipeState.ofQ, CsrTxn.toQ, CoreUserSideIn.toQ, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QVec.getD,
    QVec.modify] at hR
  have hNe : (0x0802#16 == 0x0800#16) = false ∧ (0x0802#16 == 0x0803#16) = false ∧
    (0x0802#16 == 0x0804#16) = false ∧ (0x0803#16 == 0x0800#16) = false ∧
    (0x0803#16 == 0x0802#16) = false ∧ (0x0803#16 == 0x0804#16) = false ∧
    (0x0804#16 == 0x0800#16) = false ∧ (0x0804#16 == 0x0802#16) = false ∧
    (0x0804#16 == 0x0803#16) = false ∧ (0x0800#16 == 0x0802#16) = false ∧
    (0x0800#16 == 0x0803#16) = false ∧ (0x0800#16 == 0x0804#16) = false := by decide
  refine ⟨fun hw => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst hw; refine ⟨by rw [← hR]; simp only [quartz_simp, hA.2.2.2.2, ↓reduceIte], ?_⟩
    intro hp hc hml hmh huv; subst hp hc hml hmh huv; rw [← hR]
    dsimp only [boot0CoreUserMapLo, boot0CoreUserMapHi, boot0CoreUserUserVal, boot0CoreUserLut,
      boot0CoreUserUsers, boot0CoreUserFallback]
    match lt, us with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))),
      .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))) =>
      exact ⟨rfl, rfl, rfl⟩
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
  dsimp only; generalize hst1 : stepCsrSubsysM1Wr baseIn st0 (M1_COREUSER_BASE + 0x08#32)
    boot0CoreUserMapLo = st1
  generalize hst2 : stepCsrSubsysM1Wr baseIn st1 (M1_COREUSER_BASE + 0x0c#32)
    boot0CoreUserMapHi = st2
  generalize hst3 : stepCsrSubsysM1Wr baseIn st2 (M1_COREUSER_BASE + 0x10#32)
    (BitVec.setWidth 32 boot0CoreUserUserVal) = st3
  generalize hst4 : stepCsrSubsysM1Wr baseIn st3 M1_COREUSER_BASE 1#32 = st4
  generalize hst5 : (qCsrSubsys.stepFn st4 qupd(baseIn with csrBus := m1IdleCsrBus.toQ)).1 = st5
  generalize hcu : CoreUserState.ofQ st5.2.2.2.2.2.2.1 = cu
  let side := CoreUserSideIn.ofQ qget(baseIn.coreUserSide)
  have hSideRt : side.toQ = qget(baseIn.coreUserSide) := CoreUserSideIn.toQ_ofQ _
  have qCu0 := fun x => ((@qCoreUser_csr_steps x side 0#1 0#1 0#16 0#32).1 rfl).1
  have m1W := csrSubsys_m1Wr_steps baseIn
  obtain ⟨hBr1, h1a, h1b, _, _, _, _⟩ := hst1 ▸ m1W st0 _ boot0CoreUserMapLo hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, h2a, h2b, _, _, _, _⟩ :=
    hst2 ▸ m1W st1 _ boot0CoreUserMapHi hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, h3a, h3b, _, _, _, _⟩ :=
    hst3 ▸ m1W st2 _ (BitVec.setWidth 32 boot0CoreUserUserVal) hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, h4a, h4b, _, _, _, _⟩ := hst4 ▸ m1W st3 _ 1#32 hRst hAclk hBr3 hInM1.2.2.2
  let c (s : CsrSubsysState.interp) := CoreUserState.ofQ s.2.2.2.2.2.2.1
  have hCu1 : (c st1).csr.mapLo = boot0CoreUserMapLo := by
    dsimp only [c]; rw [h1b, h1a, hAdr.1, ← hSideRt, qCu0 _]
    exact ((qCoreUser_csr_steps _ side).2.1 rfl).1
  have hCu2 : (c st2).csr.mapLo = boot0CoreUserMapLo ∧ (c st2).csr.mapHi = boot0CoreUserMapHi := by
    dsimp only [c]; rw [h2b, h2a, hAdr.2.1, ← hSideRt, qCu0 _]
    exact ⟨((qCoreUser_csr_steps _ side).2.2.1 rfl).1.trans hCu1,
      ((qCoreUser_csr_steps _ side).2.2.1 rfl).2.1⟩
  have hCu3 : (c st3).csr.mapLo = boot0CoreUserMapLo ∧ (c st3).csr.mapHi = boot0CoreUserMapHi ∧
      (c st3).csr.userValue = boot0CoreUserUserVal := by
    have ha := (@qCoreUser_csr_steps st2.2.2.2.2.2.2.1 side 1#1 0#1 0x0804#16
      (BitVec.setWidth 32 boot0CoreUserUserVal)).2.2.2.1 rfl
    dsimp only [c]; rw [h3b, h3a, hAdr.2.2.1, ← hSideRt, qCu0 _]
    exact ⟨ha.1.trans hCu2.1, ha.2.1.trans hCu2.2, ha.2.2.1.trans (by decide)⟩
  have hCu4 : (c st4).csr.control = 1#2 ∧ (c st4).csr.mapLo = boot0CoreUserMapLo ∧
      (c st4).csr.mapHi = boot0CoreUserMapHi ∧ (c st4).csr.userValue = boot0CoreUserUserVal ∧
      (c st4).cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                      fallbackUser := boot0CoreUserFallback } ∧
      (c st4).pipe.enable1 = 1#1 ∧ (c st4).pipe.invertPriv1 = 0#1 := by
    dsimp only [c]; rw [h4b, h4a, hAdr.2.2.2, ← hSideRt]
    let m4 := (qCoreUser.stepFn st3.2.2.2.2.2.2.1
      (0#1, CsrTxn.toQ { we := 1#1, re := 0#1, adr := 0x0800#16, wdata := 1#32 }, side.toQ, ())).1
    have ha := (@qCoreUser_csr_steps st3.2.2.2.2.2.2.1 side 1#1 0#1 0x0800#16 1#32).2.2.2.2 rfl
    have hb := (@qCoreUser_csr_steps m4 side 0#1 0#1 0#16 0#32).1 rfl
    have hc4 : (CoreUserState.ofQ m4).csr.control = 1#2 := ha.2.2.2.trans (by decide)
    have hml4 := ha.1.trans hCu3.1; have hmh4 := ha.2.1.trans hCu3.2.1
    have huv4 := ha.2.2.1.trans hCu3.2.2
    obtain ⟨hCam, hEn1, hInv1⟩ := hb.2 hProt hc4 hml4 hmh4 huv4
    exact ⟨by rw [hb.1]; exact hc4, by rw [hb.1]; exact hml4, by rw [hb.1]; exact hmh4,
           by rw [hb.1]; exact huv4, hCam, hEn1, hInv1⟩
  have hIn5 : ∃ in5 : CsrSubsysIn.qtype.interp, in5 = qupd(baseIn with csrBus := m1IdleCsrBus.toQ) ∧
      qget(in5.rst) = 0#1 ∧ qget(in5.ticks.tickAclk) = 1#1 ∧
      qget(in5.coreUserSide) = qget(baseIn.coreUserSide) ∧ qget(in5.csrBus) = m1IdleCsrBus.toQ := by
    rcases baseIn with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut, im, ⟨⟩⟩
    dsimp only [QPath.get, QType.structGetAt] at hRst hAclk; subst hRst hAclk
    exact ⟨((1#1, tkAon, ()), 0#1, m1IdleCsrBus.toQ, irqBs, mbS, cuS, trim, dbgOut, im, ()),
           rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨in5, hIn5Eq, h5Rst, h5Aclk, h5Side, h5Bus⟩ := hIn5
  obtain ⟨d5, _, _, h5Br, _, h5Cu, _, _, _, _, _⟩ := qCsrSubsys_step_decompose st4 in5
  let bo5 := (csrBridgeFn QType.interp QType.interpFn).interp (0#1, st4.1, m1IdleCsrBus.toQ, d5, ())
  have hTk : ((1#1 : BitVec 1) != 0#1) = true := by decide
  have hBr5 : CsrBridgeIdleInv (CsrBridgeState.ofQ (qCsrSubsys.stepFn st4 in5).1.1) ∧
      (CsrTxn.ofQ qget(bo5.txn)).we = 0#1 := by
    have hO := br_idle_step (CsrBridgeState.ofQ st4.1) 0#1 0#30 0#30 0#4 0#32 d5 hBr4
    have hrt : bo5 = CsrBridgeStepOut.toQ (stepCsrBr (CsrBridgeState.ofQ st4.1) m1IdleCsrBus d5) :=
      by dsimp only [bo5]; rw [← csrBridgeFn_eq_stepCsrBr, CsrBridgeState.toQ_ofQ]
    rw [h5Br, h5Aclk, h5Rst, h5Bus]; simp only [hTk, ↓reduceIte]
    change CsrBridgeIdleInv (CsrBridgeState.ofQ qget(bo5.next)) ∧ _
    rw [hrt]; dsimp only [CsrBridgeStepOut.toQ, QPath.get, QType.structGetAt, m1IdleCsrBus]
    rw [CsrBridgeState.ofQ_toQ, CsrTxn.ofQ_toQ]; exact ⟨hO.1, hO.2.2⟩
  have hSt5Eq : st5 = (qCsrSubsys.stepFn st4 in5).1 := by rw [← hst5, ← hIn5Eq]
  have hCu5Eq : cu = CoreUserState.ofQ (qCoreUser.stepFn st4.2.2.2.2.2.2.1
      (0#1, (CsrTxn.ofQ qget(bo5.txn)).toQ, side.toQ, ())).1 := by
    rw [← hcu, hSt5Eq, h5Cu, h5Aclk, h5Rst, h5Bus, h5Side, CsrTxn.toQ_ofQ, hSideRt]
    simp only [hTk, ↓reduceIte]; rfl
  let txn5 := CsrTxn.ofQ qget(bo5.txn)
  have hCu5Eq' : cu = CoreUserState.ofQ (qCoreUser.stepFn (c st4).toQ
      (0#1, txn5.toQ, side.toQ, ())).1 := by rw [hCu5Eq, CoreUserState.toQ_ofQ]
  have hVex := qCoreUser_boot0_yields_0x18 (c st4) txn5 side hCu4.1 hCu4.2.1 hCu4.2.2.1 hCu4.2.2.2.1
    (by rw [hCu4.2.2.2.2.1]) (by rw [hCu4.2.2.2.2.1]) (by rw [hCu4.2.2.2.2.1])
    hCu4.2.2.2.2.2.1 hCu4.2.2.2.2.2.2 hAsid hPriv
  dsimp only [CoreUserIn.toQ] at hVex; rw [← hCu5Eq'] at hVex
  have hCsrHold : cu.csr = (c st4).csr := by
    rw [hCu5Eq]
    change (CoreUserState.ofQ (qCoreUser.stepFn _ (0#1, txn5.toQ, side.toQ, ())).1).csr = _
    rcases hT : txn5 with ⟨w, r, a, d⟩
    have hw : w = 0#1 := by have h := hBr5.2; change txn5.we = 0#1 at h; rw [hT] at h; exact h
    subst hw; exact ((@qCoreUser_csr_steps _ side 0#1 r a d).1 rfl).1
  rw [hSt5Eq]; exact ⟨hCsrHold.symm ▸ hCu4.1, hCsrHold.symm ▸ hCu4.2.1,
    hCsrHold.symm ▸ hCu4.2.2.1, hCsrHold.symm ▸ hCu4.2.2.2.1,
    hVex.2.2.2.1, hVex.2.2.2.2.1, hVex.2.2.2.2.2.1, hVex.2.2.2.2.2.2.1, hVex.2.2.2.2.2.2.2,
    hVex.2.1, hVex.2.2.1, hBr5.1, hBr5.1.to_hwInv⟩
private theorem irq13_addr_facts :
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (1#10 : BitVec 10)) : BitVec 16) = 0x2401#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (2#10 : BitVec 10)) : BitVec 16) = 0x2402#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (4#10 : BitVec 10)) : BitVec 16) = 0x2404#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (5#10 : BitVec 10)) : BitVec 16) = 0x2405#16 ∧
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
  dsimp only
  generalize hst1 : stepCsrSubsysM1Wr baseIn st0 (M1_IRQARRAY13_BASE + 0x04#32) 0xFFFF_FFFF#32 = st1
  generalize hst2 : stepCsrSubsysM1Wr baseIn st1 (M1_IRQARRAY13_BASE + 0x08#32) 0xFFFF_FFFF#32 = st2
  generalize hst3w : (qCsrSubsys.stepFn st2 qupd(baseIn with
    csrBus := (m1WriteCsrBus (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32).toQ)).1 = st3w
  generalize hst3 : stepCsrSubsysM1Wr baseIn st2 (M1_IRQARRAY13_BASE + 0x10#32) 0xFFFF_FFFF#32 = st3
  generalize hst4 : stepCsrSubsysM1Wr baseIn st3 (M1_IRQARRAY13_BASE + 0x14#32) 0xFFFF_FFFF#32 = st4
  let raw := QVec.getD 0#16 qget(baseIn.irqBanks) 13
  let b (s : CsrSubsysState.interp) := (QVec.getD IrqBankState.default s.2.1 13).1.1
  have m1W := csrSubsys_m1Wr_steps baseIn
  have qI := fun c => (@irqBank13_csr_steps c raw 0#1 0#16 0#32).1 rfl
  obtain ⟨hBr1, _, _, _, _, h1a, h1b⟩ := hst1 ▸ m1W st0 _ 0xFFFF_FFFF#32 hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, _, _, _, _, h2a, h2b⟩ := hst2 ▸ m1W st1 _ 0xFFFF_FFFF#32 hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, _, _, _, _, h3a, h3b⟩ := hst3 ▸ m1W st2 _ 0xFFFF_FFFF#32 hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, _, _, _, _, h4a, h4b⟩ := hst4 ▸ m1W st3 _ 0xFFFF_FFFF#32 hRst hAclk hBr3 hInM1.2.2.2
  have h1 : (b st1).2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [h1b, (qI _).1, h1a, hAdr.1]
    exact ((irqBank13_csr_steps _ raw).2.1 rfl).1.trans (by decide)
  have h2 : (b st2).2.1 = 0xFFFF#16 ∧ (b st2).2.2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [h2b, (qI _).1, (qI _).2.1, h2a, hAdr.2.1]
    exact ⟨((irqBank13_csr_steps _ raw).2.2.1 rfl).1.trans h1,
      ((irqBank13_csr_steps _ raw).2.2.1 rfl).2.1.trans (by decide)⟩
  have h3w : (b st3w).2.2.2.1 = (0xFFFF#16, 1#1, ()) := by
    dsimp only [b]; rw [← hst3w, h3a, hAdr.2.2.1]
    exact ((irqBank13_csr_steps _ raw).2.2.2.1 rfl).2.2.1
  have h3 : (b st3).2.1 = 0xFFFF#16 ∧ (b st3).2.2.1 = 0xFFFF#16 := by
    dsimp only [b]; rw [h3b, (qI _).1, (qI _).2.1, h3a, hAdr.2.2.1]
    exact ⟨((irqBank13_csr_steps _ raw).2.2.2.1 rfl).1.trans h2.1,
      ((irqBank13_csr_steps _ raw).2.2.2.1 rfl).2.1.trans h2.2⟩
  have h4 : (b st4).2.1 = 0xFFFF#16 ∧ (b st4).2.2.1 = 0xFFFF#16 ∧
      (b st4).2.2.2.2.1 = 0xFFFF#16 := by
    have hb := (@irqBank13_csr_steps (QVec.getD IrqBankState.default st3.2.1 13) raw
      1#1 0x2405#16 0xFFFF_FFFF#32).2.2.2.2 rfl
    dsimp only [b]; rw [h4b, (qI _).1, (qI _).2.1, (qI _).2.2, h4a, hAdr.2.2.2]
    exact ⟨hb.1.trans h3.1, hb.2.1.trans h3.2, hb.2.2.trans (by decide)⟩
  exact ⟨h3w, h4.1, h4.2.1, h4.2.2, hBr4, hBr4.to_hwInv⟩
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
  dsimp only; generalize hst1 : stepCsrSubsysM1Wr baseIn st0 (M1_TIMER0_BASE + 0x1c#32) 0#32 = st1
  generalize hst2w : (qCsrSubsys.stepFn st1 qupd(baseIn with
    csrBus := (m1WriteCsrBus (M1_TIMER0_BASE + 0x18#32) 1#32).toQ)).1 = st2w
  generalize hst2 : stepCsrSubsysM1Wr baseIn st1 (M1_TIMER0_BASE + 0x18#32) 1#32 = st2
  generalize hst3 : stepCsrSubsysM1Wr baseIn st2 (M1_TIMER0_BASE + 0x08#32) 0#32 = st3
  generalize hst4 : stepCsrSubsysM1Wr baseIn st3 M1_TIMER0_BASE 0#32 = st4
  generalize hst5 : stepCsrSubsysM1Wr baseIn st4 (M1_TIMER0_BASE + 0x04#32)
    BOOT0_TIMER0_RELOAD = st5
  generalize hst6 : stepCsrSubsysM1Wr baseIn st5 (M1_TIMER0_BASE + 0x08#32) 1#32 = st6
  let t (s : CsrSubsysState.interp) := (CramsocTimerState.ofQ s.2.2.2.2.1).csr
  have m1W := csrSubsys_m1Wr_steps baseIn
  have qT := fun s => (@qCramsocTimer_csr_steps s 0#1 0#16 0#32).1 rfl
  obtain ⟨hBr1, _, _, h1a, h1b, _, _⟩ := hst1 ▸ m1W st0 _ 0#32 hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, _, _, h2a, h2b, _, _⟩ := hst2 ▸ m1W st1 _ 1#32 hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, _, _, h3a, h3b, _, _⟩ := hst3 ▸ m1W st2 _ 0#32 hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, _, _, h4a, h4b, _, _⟩ := hst4 ▸ m1W st3 _ 0#32 hRst hAclk hBr3 hInM1.2.2.2.1
  obtain ⟨hBr5, _, _, h5a, h5b, _, _⟩ :=
    hst5 ▸ m1W st4 _ BOOT0_TIMER0_RELOAD hRst hAclk hBr4 hInM1.2.2.2.2
  obtain ⟨hBr6, _, _, h6a, h6b, _, _⟩ := hst6 ▸ m1W st5 _ 1#32 hRst hAclk hBr5 hInM1.2.2.1
  have h1 : (t st1).enable = 0#1 := by
    dsimp only [t]; rw [h1b, (qT _).2.2.2, h1a, hAdr.1]
    exact ((qCramsocTimer_csr_steps _).2.1 rfl).trans (by decide)
  have h2w : (t st2w).pendingR = 1#1 ∧ (t st2w).pendingRe = 1#1 := by
    dsimp only [t]; rw [← hst2w, h2a, hAdr.2.1]
    exact ⟨((qCramsocTimer_csr_steps _).2.2.1 rfl).1.trans (by decide),
      ((qCramsocTimer_csr_steps _).2.2.1 rfl).2.1⟩
  have h2 : (t st2).enable = 0#1 := by
    dsimp only [t]; rw [h2b, (qT _).2.2.2, h2a, hAdr.2.1]
    exact ((qCramsocTimer_csr_steps _).2.2.1 rfl).2.2.trans h1
  have h3 : (t st3).enable = 0#1 := by
    dsimp only [t]; rw [h3b, (qT _).2.2.2, h3a, hAdr.2.2.1]
    exact ((qCramsocTimer_csr_steps _).2.2.2.1 rfl).2.2.2.trans h2
  have h4 : (t st4).load = 0#32 ∧ (t st4).enable = 0#1 := by
    dsimp only [t]; rw [h4b, (qT _).1, (qT _).2.2.2, h4a, hAdr.2.2.2.1]
    exact ⟨((qCramsocTimer_csr_steps _).2.2.2.2.1 rfl).1,
      ((qCramsocTimer_csr_steps _).2.2.2.2.1 rfl).2.2.2.trans h3⟩
  have h5 : (t st5).load = 0#32 ∧ (t st5).reload = BOOT0_TIMER0_RELOAD ∧ (t st5).enable = 0#1 := by
    have hb := (@qCramsocTimer_csr_steps st4.2.2.2.2.1 1#1 0x7001#16 BOOT0_TIMER0_RELOAD).2.2.2.2.2
      rfl
    dsimp only [t]; rw [h5b, (qT _).1, (qT _).2.1, (qT _).2.2.2, h5a, hAdr.2.2.2.2]
    exact ⟨hb.1.trans h4.1, hb.2.1, hb.2.2.2.trans h4.2⟩
  have h6 : (t st6).load = 0#32 ∧ (t st6).reload = BOOT0_TIMER0_RELOAD ∧ (t st6).en = 1#1 ∧
      (t st6).enable = 0#1 := by
    have hb := (@qCramsocTimer_csr_steps st5.2.2.2.2.1 1#1 0x7002#16 1#32).2.2.2.1 rfl
    dsimp only [t]; rw [h6b, (qT _).1, (qT _).2.1, (qT _).2.2.1, (qT _).2.2.2, h6a, hAdr.2.2.1]
    exact ⟨hb.1.trans h5.1, hb.2.1.trans h5.2.1, hb.2.2.1.trans (by decide), hb.2.2.2.trans h5.2.2⟩
  exact ⟨h2w.1, h2w.2, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2, hBr6, hBr6.to_hwInv⟩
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
